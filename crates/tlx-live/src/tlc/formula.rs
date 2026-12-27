use tlx_base::hash::FxSet;

use super::check_trie::{CheckBudget, LiveLimitError, StateCheckTrie, TrieBuilder, MAX_CHECK_ACTION_BYTES};
use crate::{Bits, Fairness, Ltl};

// ---------------------------------------------------------------------------
// Formulas (TLC's LiveExprNode) and their decomposition.

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum F {
    Bool(bool),
    Lit { action: bool, atom: u32, pos: bool },
    And(Vec<F>),
    Or(Vec<F>),
    All(Box<F>),
    Even(Box<F>),
}

const STATE_LEVEL: u8 = 1;
const ACTION_LEVEL: u8 = 2;
const TEMPORAL_LEVEL: u8 = 3;

impl F {
    fn level(&self) -> u8 {
        match self {
            F::Bool(_) => 0,
            F::Lit { action, .. } => {
                if *action {
                    ACTION_LEVEL
                } else {
                    STATE_LEVEL
                }
            }
            F::And(xs) | F::Or(xs) => xs.iter().map(F::level).max().unwrap_or(0),
            F::All(_) | F::Even(_) => TEMPORAL_LEVEL,
        }
    }

    /// Whether this formula contains any action literal (`LiveExprNode.containAction`).
    pub(super) fn contains_action(&self) -> bool {
        match self {
            F::Lit { action, .. } => *action,
            F::Bool(_) => false,
            F::All(x) | F::Even(x) => x.contains_action(),
            F::And(xs) | F::Or(xs) => xs.iter().any(F::contains_action),
        }
    }

    /// A conjunction (`conj`) or disjunction, flattening nested ones (TLC's
    /// `addConj`/`addDisj`).
    pub(super) fn junction(conj: bool, xs: impl IntoIterator<Item = F>) -> F {
        let mut out = Vec::new();
        for x in xs {
            match x {
                F::And(ys) if conj => out.extend(ys),
                F::Or(ys) if !conj => out.extend(ys),
                x => out.push(x),
            }
        }
        if conj {
            F::And(out)
        } else {
            F::Or(out)
        }
    }

    /// Negation normal form of `f` (negated if `neg`): TLC's `pushNeg`.
    pub(super) fn nnf(f: &Ltl, neg: bool) -> F {
        match f {
            Ltl::True => F::Bool(!neg),
            Ltl::False => F::Bool(neg),
            Ltl::State(a) => F::Lit { action: false, atom: *a, pos: !neg },
            Ltl::Action(a) => F::Lit { action: true, atom: *a, pos: !neg },
            Ltl::Not(g) => F::nnf(g, !neg),
            Ltl::And(gs) => F::junction(!neg, gs.iter().map(|g| F::nnf(g, neg))),
            Ltl::Or(gs) => F::junction(neg, gs.iter().map(|g| F::nnf(g, neg))),
            Ltl::Always(g) => {
                let b = Box::new(F::nnf(g, neg));
                if neg {
                    F::Even(b)
                } else {
                    F::All(b)
                }
            }
            Ltl::Eventually(g) => {
                let b = Box::new(F::nnf(g, neg));
                if neg {
                    F::All(b)
                } else {
                    F::Even(b)
                }
            }
        }
    }

    /// TLC's `simplify`: flattens and folds boolean constants in `And` / `Or`
    /// (`LNConj.simplify` / `LNDisj.simplify`, where empty `And` is `TRUE` and
    /// empty `Or` is `FALSE`) and collapses idempotent `[][]` / `<><>`.
    pub(super) fn simplify(self) -> F {
        match self {
            F::And(xs) => {
                let mut out = Vec::new();
                for x in xs {
                    match x.simplify() {
                        F::Bool(false) => return F::Bool(false),
                        F::Bool(true) => {}
                        y => out.push(y),
                    }
                }
                match out.len() {
                    0 => F::Bool(true),
                    1 => out.pop().unwrap(),
                    _ => F::junction(true, out),
                }
            }
            F::Or(xs) => {
                let mut out = Vec::new();
                for x in xs {
                    match x.simplify() {
                        F::Bool(true) => return F::Bool(true),
                        F::Bool(false) => {}
                        y => out.push(y),
                    }
                }
                match out.len() {
                    0 => F::Bool(false),
                    1 => out.pop().unwrap(),
                    _ => F::junction(false, out),
                }
            }
            F::All(x) => match x.simplify() {
                F::All(y) => F::All(y),
                y => F::All(Box::new(y)),
            },
            F::Even(x) => match x.simplify() {
                F::Even(y) => F::Even(y),
                y => F::Even(Box::new(y)),
            },
            f => f,
        }
    }

    /// Whether this is `[]<>A`.
    fn is_ae(&self) -> bool {
        matches!(self, F::All(x) if matches!(&**x, F::Even(_)))
    }

    /// Take `A` out of `[]<>A`, or return `self` on `Err`.
    fn into_ae_body(self) -> Result<F, F> {
        match self {
            F::All(x) => match *x {
                F::Even(y) => Ok(*y),
                other => Err(F::All(Box::new(other))),
            },
            other => Err(other),
        }
    }

    /// TLC's `toDNF` (which does not look below temporal operators and
    /// merges `[]<>A \/ []<>B` into `[]<>(A \/ B)`). Err when a
    /// conjunction has more disjuncts than TLC's `int` can count
    /// (`LNConj.toDNF`'s `Math.multiplyExact`).
    fn into_dnf(self) -> Result<F, DnfTooLarge> {
        Ok(match self {
            F::And(xs) => {
                let mut nes = Vec::new();
                let mut total = 1usize;
                for x in xs {
                    match x.into_dnf()? {
                        F::Or(ds) => {
                            total = total.checked_mul(ds.len()).filter(|&t| t <= i32::MAX as usize).ok_or(DnfTooLarge)?;
                            nes.push(F::Or(ds));
                        }
                        F::And(cs) => nes.extend(cs),
                        y => nes.push(y),
                    }
                }
                if total == 1 {
                    return Ok(F::And(nes));
                }
                let mut res: Vec<Vec<F>> = vec![Vec::new(); total];
                let add = |c: &mut Vec<F>, e: &F| match e {
                    F::And(ys) => c.extend(ys.iter().cloned()),
                    e => c.push(e.clone()),
                };
                let (mut num, mut rcount) = (1, total);
                for ln in &nes {
                    if let F::Or(ds) = ln {
                        rcount /= ds.len();
                        let mut idx = 0;
                        for _ in 0..num {
                            for e in ds {
                                for _ in 0..rcount {
                                    add(&mut res[idx], e);
                                    idx += 1;
                                }
                            }
                        }
                        num *= ds.len();
                    } else {
                        for c in res.iter_mut() {
                            add(c, ln);
                        }
                    }
                }
                F::Or(res.into_iter().map(F::And).collect())
            }
            F::Or(xs) => {
                let transformed = xs.into_iter().map(F::into_dnf).collect::<Result<Vec<_>, _>>()?;
                F::junction(false, merge_ae_disjuncts(transformed))
            }
            f => f,
        })
    }

    /// TLC's `flattenSingleJunctions`.
    fn flatten_single(self) -> F {
        match self {
            F::And(mut xs) | F::Or(mut xs) if xs.len() == 1 => xs.pop().unwrap().flatten_single(),
            F::And(xs) => F::And(xs.into_iter().map(F::flatten_single).collect()),
            F::Or(xs) => F::Or(xs.into_iter().map(F::flatten_single).collect()),
            F::All(x) => F::All(Box::new(x.flatten_single())),
            F::Even(x) => F::Even(Box::new(x.flatten_single())),
            f => f,
        }
    }

    /// Truth on a step from a state with state-atom bits `s` and
    /// action-atom bits `a` (no temporal operators).
    pub(super) fn eval(&self, s: &Bits, a: &Bits) -> bool {
        match self {
            F::Bool(b) => *b,
            &F::Lit { action, atom, pos } => (if action { a.get(atom) } else { s.get(atom) }) == pos,
            F::And(xs) => xs.iter().all(|x| x.eval(s, a)),
            F::Or(xs) => xs.iter().any(|x| x.eval(s, a)),
            F::All(_) | F::Even(_) => unreachable!("temporal formula in a cycle condition"),
        }
    }
}

/// A possible error model: conditions on a cycle.
#[derive(Debug, Default)]
pub(super) struct Pem {
    /// `[]<>A`, A a state predicate: some state of the cycle satisfies A.
    pub(super) ae_state: Vec<F>,
    /// `[]<>A`, A an action: some step of the cycle satisfies A.
    pub(super) ae_action: Vec<F>,
    /// `<>[]A`: every step of the cycle satisfies A.
    pub(super) ea: Vec<F>,
}

impl Pem {
    /// No condition on cycles: a disjunct of the negated property that a
    /// finite behavior (stuttering at its end) can satisfy.
    pub(super) fn is_empty(&self) -> bool {
        self.ae_state.is_empty() && self.ae_action.is_empty() && self.ea.is_empty()
    }
}

/// TLC's `OrderOfSolution`: a tableau formula (None: no tableau) and the
/// error models checked with it.
#[derive(Debug)]
pub(super) struct Solution {
    pub(super) tf: Option<F>,
    pub(super) pems: Vec<Pem>,
}

fn unwrap_single(mut f: &F) -> &F {
    while let F::And(xs) | F::Or(xs) = f {
        if xs.len() == 1 {
            f = &xs[0];
        } else {
            break;
        }
    }
    f
}

/// Extract `(body, is_action_level)` from a simplified top-level PEM leaf
/// (`<>[]body` or `[]<>body` with `body` free of temporal operators).
pub(super) fn pem_body(c: &F) -> Option<(&F, bool)> {
    match unwrap_single(c) {
        F::Even(x) => match unwrap_single(x) {
            F::All(y) if y.level() < TEMPORAL_LEVEL => Some((y, y.level() == ACTION_LEVEL)),
            _ => None,
        },
        F::All(x) => match unwrap_single(x) {
            F::Even(y) if y.level() <= ACTION_LEVEL => Some((y, y.level() == ACTION_LEVEL)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a simplified top-level conjunct `c` is a cycle condition (`<>[]A`
/// or `[]<>A` with `A` free of temporal operators) rather than a tableau
/// formula (`solutions`).
pub(super) fn is_pem(c: &F) -> bool {
    pem_body(c).is_some()
}

/// Flatten `Or` children, collect `[]<>A` disjuncts by moving their boxed
/// bodies, and append the merged `[]<>(A_1 \/ ... \/ A_k)` at the end as
/// TLC's `LNDisj.toDNF` does.
fn merge_ae_disjuncts(xs: impl IntoIterator<Item = F>) -> Vec<F> {
    let (mut res, mut ae) = (Vec::new(), Vec::new());
    let mut add = |e: F| match e.into_ae_body() {
        Ok(b) => ae.push(b),
        Err(e) => res.push(e),
    };
    for x in xs {
        match x {
            F::Or(ds) => ds.into_iter().for_each(&mut add),
            y => add(y),
        }
    }
    match ae.len() {
        0 => {}
        1 => res.push(F::All(Box::new(F::Even(Box::new(ae.pop().unwrap()))))),
        _ => res.push(F::All(Box::new(F::Even(Box::new(F::junction(false, ae)))))),
    }
    res
}

/// Merge direct `[]<>A \/ []<>B` siblings inside `F::Or` into `[]<>(A \/ B)`
/// as `into_dnf` does, without distributing `F::And` over `F::Or`.
pub(super) fn merge_ae_or(f: F) -> F {
    match f {
        F::And(xs) => F::junction(true, xs.into_iter().map(merge_ae_or)),
        F::Or(xs) => {
            let mut res = merge_ae_disjuncts(xs.into_iter().map(merge_ae_or));
            match res.len() {
                0 => F::Bool(false),
                1 => res.pop().unwrap(),
                _ => F::junction(false, res),
            }
        }
        f => f,
    }
}

/// Replace every top-level cycle condition (`is_pem`) with `FALSE` and fold
/// the enclosing boolean (`And`/`Or`) junctions without descending into
/// retained temporal leaves (matching TLC's `toDNF`, which does not re-run
/// `simplify` inside merged `[]<>` bodies).
pub(super) fn without_pems(f: F) -> F {
    match f {
        F::And(xs) => {
            let mut out = Vec::new();
            for x in xs {
                match without_pems(x) {
                    F::Bool(false) => return F::Bool(false),
                    F::Bool(true) => {}
                    F::And(ys) => out.extend(ys),
                    y => out.push(y),
                }
            }
            match out.len() {
                0 => F::Bool(true),
                1 => out.pop().unwrap(),
                _ => F::And(out),
            }
        }
        F::Or(xs) => {
            let mut out = Vec::new();
            for x in xs {
                match without_pems(x) {
                    F::Bool(true) => return F::Bool(true),
                    F::Bool(false) => {}
                    F::Or(ys) => out.extend(ys),
                    y => out.push(y),
                }
            }
            match out.len() {
                0 => F::Bool(false),
                1 => out.pop().unwrap(),
                _ => F::Or(out),
            }
        }
        c => {
            let c = c.flatten_single();
            if is_pem(&c) {
                F::Bool(false)
            } else {
                c
            }
        }
    }
}

/// Fold top-level cycle conditions (`is_pem`) into `F::Bool(true)` (standing
/// for an empty tableau contribution) in one bottom-up pass on a simplified,
/// `merge_ae_or`-normalized formula that is neither `Bool(true)` nor
/// `Bool(false)`. Pure-PEM conjunctions and disjunctions collapse to a single
/// `F::Bool(true)`, while mixed disjunctions keep the first `F::Bool(true)` in
/// place so the distinct `Solution::tf`s and their first-occurrence order
/// equal those of `solutions`.
fn fold_tableau_pems(f: F) -> F {
    match f {
        F::And(xs) => {
            let mut out = Vec::new();
            for x in xs {
                match fold_tableau_pems(x) {
                    F::Bool(true) => {}
                    F::And(ys) => out.extend(ys),
                    y => out.push(y),
                }
            }
            match out.len() {
                0 => F::Bool(true),
                1 => out.pop().unwrap(),
                _ => F::And(out),
            }
        }
        F::Or(xs) => {
            let mut out = Vec::new();
            let mut seen_empty = false;
            let mut push = |y: F| {
                if y == F::Bool(true) {
                    if seen_empty {
                        return;
                    }
                    seen_empty = true;
                }
                out.push(y);
            };
            for x in xs {
                match fold_tableau_pems(x) {
                    F::Or(ys) => ys.into_iter().for_each(&mut push),
                    y => push(y),
                }
            }
            match out.len() {
                0 => F::Bool(false),
                1 => out.pop().unwrap(),
                _ => F::Or(out),
            }
        }
        c => {
            let c = c.flatten_single();
            if is_pem(&c) {
                F::Bool(true)
            } else {
                c
            }
        }
    }
}

fn classify_f(f: &F) -> crate::normal::Node<'_, F> {
    match f {
        F::And(xs) => crate::normal::Node::And(xs),
        F::Or(xs) => crate::normal::Node::Or(xs),
        _ => crate::normal::Node::Leaf,
    }
}

/// Visit each distinct non-empty ordered conjunct row of a prepared (PEM-folded
/// or PEM-pruned) formula `h` once in TLC's first-occurrence order, using a
/// hash set over borrowed leaf keys. Returning `false` from `visit` stops early.
fn visit_unique_tableau_rows<'a>(h: &'a F, mut visit: impl FnMut(&[&'a F]) -> bool) {
    let mut seen: std::collections::HashSet<Vec<&'a F>> = std::collections::HashSet::new();
    crate::normal::each_cartesian_row(h, classify_f, &mut |row| {
        let key: Vec<&'a F> = row.iter().copied().filter(|c| !matches!(c, F::Bool(true))).collect();
        if key.is_empty() || seen.contains(&key) {
            return true;
        }
        let more = visit(&key);
        seen.insert(key);
        more
    });
}

/// Prepare `prop` under `fairness` for first-occurrence tableau row traversal.
/// Returns `None` when no tableau formulas exist (`Bool(false)` or pure PEMs).
fn prepare_tableau_rows(prop: &Ltl, fairness: &[Fairness]) -> Option<F> {
    let g = F::nnf(prop, true).simplify();
    if g == F::Bool(false) {
        return None;
    }
    if g == F::Bool(true) {
        return fairness.is_empty().then_some(F::Bool(true));
    }
    let h = fold_tableau_pems(merge_ae_or(g));
    (h != F::Bool(true)).then_some(h)
}

/// Propositional short-circuiting check expression for TLC's `OrderOfSolution`
/// `checkState` and `checkAction` schedules (`LNDisj.eval`, `LNConj.eval`,
/// `LNNeg.eval`) and guarded tableau-particle action literals.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CheckExpr {
    Bool(bool),
    State(u32),
    Action(u32),
    Not(Box<CheckExpr>),
    And(Vec<CheckExpr>),
    Or(Vec<CheckExpr>),
}

impl CheckExpr {
    pub(super) fn from_f(f: &F) -> Self {
        match f {
            F::Bool(b) => CheckExpr::Bool(*b),
            &F::Lit { action, atom, pos } => {
                let leaf = if action { CheckExpr::Action(atom) } else { CheckExpr::State(atom) };
                if pos {
                    leaf
                } else {
                    CheckExpr::Not(Box::new(leaf))
                }
            }
            F::And(xs) if xs.len() == 1 => Self::from_f(&xs[0]),
            F::Or(xs) if xs.len() == 1 => Self::from_f(&xs[0]),
            F::And(xs) => CheckExpr::And(xs.iter().map(Self::from_f).collect()),
            F::Or(xs) => CheckExpr::Or(xs.iter().map(Self::from_f).collect()),
            F::All(_) | F::Even(_) => unreachable!("temporal operator in propositional CheckExpr"),
        }
    }

    /// Build a conjunction `And([state_lits..., action_lits...])` for a tableau
    /// particle's guarded action-predicate check.
    pub(super) fn from_particle_lits(state_lits: &[(u32, bool)], action_lits: &[(u32, bool)]) -> Self {
        let lit = |action: bool, atom: u32, pos: bool| {
            let leaf = if action { CheckExpr::Action(atom) } else { CheckExpr::State(atom) };
            if pos {
                leaf
            } else {
                CheckExpr::Not(Box::new(leaf))
            }
        };
        let total = state_lits.len() + action_lits.len();
        debug_assert!(total > 0, "empty particle action check");
        if total == 1 {
            return if let Some(&(atom, pos)) = action_lits.first() {
                lit(true, atom, pos)
            } else {
                let (atom, pos) = state_lits[0];
                lit(false, atom, pos)
            };
        }
        let mut xs = Vec::with_capacity(total);
        for &(atom, pos) in state_lits {
            xs.push(lit(false, atom, pos));
        }
        for &(atom, pos) in action_lits {
            xs.push(lit(true, atom, pos));
        }
        CheckExpr::And(xs)
    }

    /// Evaluate left-to-right with propositional short-circuiting (`And` stops
    /// on `false`, `Or` stops on `true`).
    pub fn eval<E>(
        &self,
        eval_state: &mut impl FnMut(u32) -> Result<bool, E>,
        eval_action: &mut impl FnMut(u32) -> Result<bool, E>,
    ) -> Result<bool, E> {
        match self {
            CheckExpr::Bool(b) => Ok(*b),
            &CheckExpr::State(a) => eval_state(a),
            &CheckExpr::Action(a) => eval_action(a),
            CheckExpr::Not(x) => Ok(!x.eval(eval_state, eval_action)?),
            CheckExpr::And(xs) => {
                for x in xs {
                    if !x.eval(eval_state, eval_action)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            CheckExpr::Or(xs) => {
                for x in xs {
                    if x.eval(eval_state, eval_action)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }

    /// Append every state- and action-atom index referenced in this expression.
    pub fn collect_atoms(&self, states: &mut Vec<u32>, actions: &mut Vec<u32>) {
        match self {
            CheckExpr::Bool(_) => {}
            &CheckExpr::State(a) => states.push(a),
            &CheckExpr::Action(a) => actions.push(a),
            CheckExpr::Not(x) => x.collect_atoms(states, actions),
            CheckExpr::And(xs) | CheckExpr::Or(xs) => {
                for x in xs {
                    x.collect_atoms(states, actions);
                }
            }
        }
    }

    /// Append every action-atom index whose truth value controls whether a
    /// later operand of an enclosing `And` or `Or` is evaluated (any `Action`
    /// atom in a non-tail position of a junction).
    pub fn collect_guard_actions(&self, out: &mut Vec<u32>) {
        self.collect_guard_actions_in(true, out);
    }

    fn collect_guard_actions_in(&self, is_tail: bool, out: &mut Vec<u32>) {
        match self {
            CheckExpr::Bool(_) | CheckExpr::State(_) => {}
            &CheckExpr::Action(a) => {
                if !is_tail {
                    out.push(a);
                }
            }
            CheckExpr::Not(x) => x.collect_guard_actions_in(is_tail, out),
            CheckExpr::And(xs) | CheckExpr::Or(xs) => {
                if let Some((last, init)) = xs.split_last() {
                    for x in init {
                        x.collect_guard_actions_in(false, out);
                    }
                    last.collect_guard_actions_in(is_tail, out);
                }
            }
        }
    }

    /// Remap every state- and action-atom index in place via bijective maps.
    pub fn remap_atoms(&mut self, state_map: &[u32], action_map: &[u32]) {
        match self {
            CheckExpr::Bool(_) => {}
            CheckExpr::State(a) => *a = state_map[*a as usize],
            CheckExpr::Action(a) => *a = action_map[*a as usize],
            CheckExpr::Not(x) => x.remap_atoms(state_map, action_map),
            CheckExpr::And(xs) | CheckExpr::Or(xs) => {
                for x in xs {
                    x.remap_atoms(state_map, action_map);
                }
            }
        }
    }

    /// Whether every stored state- and action-atom index is strictly in bounds.
    pub fn all_atoms_lt(&self, n_states: usize, n_actions: usize) -> bool {
        match self {
            CheckExpr::Bool(_) => true,
            &CheckExpr::State(a) => (a as usize) < n_states,
            &CheckExpr::Action(a) => (a as usize) < n_actions,
            CheckExpr::Not(x) => x.all_atoms_lt(n_states, n_actions),
            CheckExpr::And(xs) | CheckExpr::Or(xs) => xs.iter().all(|x| x.all_atoms_lt(n_states, n_actions)),
        }
    }

    /// Approximate retained footprint in bytes of one [`CheckExpr`] tree
    /// (inline node, boxed `Not` children, and `And`/`Or` `Vec` buffers).
    pub(super) fn retained_bytes(&self) -> usize {
        std::mem::size_of::<Self>().saturating_add(self.heap_bytes())
    }

    fn heap_bytes(&self) -> usize {
        match self {
            CheckExpr::Bool(_) | CheckExpr::State(_) | CheckExpr::Action(_) => 0,
            CheckExpr::Not(x) => std::mem::size_of::<Self>().saturating_add(x.heap_bytes()),
            CheckExpr::And(xs) | CheckExpr::Or(xs) => xs
                .capacity()
                .max(xs.len())
                .saturating_mul(std::mem::size_of::<Self>())
                .saturating_add(xs.iter().fold(0usize, |acc, x| acc.saturating_add(x.heap_bytes()))),
        }
    }
}

/// Deduplicating sink for `check_action` expressions collected from PEMs and
/// reachable static tableau particles, with a cumulative retained-storage
/// allowance across the whole schedule (`CODE-15`).
pub(super) struct ActionCheckSink<'a> {
    check_action: &'a mut Vec<CheckExpr>,
    seen: &'a mut FxSet<CheckExpr>,
    extra_seen: Option<&'a FxSet<CheckExpr>>,
    retained_bytes_left: usize,
}

impl<'a> ActionCheckSink<'a> {
    pub(super) fn new(check_action: &'a mut Vec<CheckExpr>, seen: &'a mut FxSet<CheckExpr>) -> Self {
        Self::with_limit(check_action, seen, MAX_CHECK_ACTION_BYTES)
    }

    pub(super) fn with_limit(check_action: &'a mut Vec<CheckExpr>, seen: &'a mut FxSet<CheckExpr>, retained_bytes_limit: usize) -> Self {
        Self { check_action, seen, extra_seen: None, retained_bytes_left: retained_bytes_limit }
    }

    pub(super) fn with_limit_and_seen(
        check_action: &'a mut Vec<CheckExpr>,
        seen: &'a mut FxSet<CheckExpr>,
        extra_seen: &'a FxSet<CheckExpr>,
        retained_bytes_limit: usize,
    ) -> Self {
        Self { check_action, seen, extra_seen: Some(extra_seen), retained_bytes_left: retained_bytes_limit }
    }

    pub(super) fn retained_bytes_left(&self) -> usize {
        self.retained_bytes_left
    }

    pub(super) fn charge_bytes(&mut self, bytes: usize) -> Result<(), LiveLimitError> {
        if bytes > self.retained_bytes_left {
            self.retained_bytes_left = 0;
            return Err(LiveLimitError);
        }
        self.retained_bytes_left -= bytes;
        Ok(())
    }

    fn contains(&self, expr: &CheckExpr) -> bool {
        self.extra_seen.is_some_and(|s| s.contains(expr)) || self.seen.contains(expr)
    }

    /// Retain a fairness or PEM action check directly (bounded by input spec size).
    pub(super) fn push_unbounded(&mut self, expr: CheckExpr) {
        if matches!(expr, CheckExpr::Bool(_)) || self.contains(&expr) {
            return;
        }
        self.seen.insert(expr.clone());
        self.check_action.push(expr);
    }

    /// Retain a tableau-extracted or per-slot action check, charging its deep
    /// footprint (both `check_action` and `seen` copies, including boxed
    /// children) against the sink's cumulative retained-storage allowance
    /// before retaining it. Duplicates cost nothing.
    pub(super) fn push_tableau(&mut self, expr: CheckExpr) -> Result<(), LiveLimitError> {
        if matches!(expr, CheckExpr::Bool(_)) || self.contains(&expr) {
            return Ok(());
        }
        let bytes = expr.retained_bytes().saturating_mul(2);
        if bytes > self.retained_bytes_left {
            self.retained_bytes_left = 0;
            return Err(LiveLimitError);
        }
        self.retained_bytes_left -= bytes;
        self.seen.insert(expr.clone());
        self.check_action.push(expr);
        Ok(())
    }
}

/// Visit every top-level PEM leaf (`[]<>body` / `<>[]body`) of a
/// `merge_ae_or`-normalized formula `f` in left-to-right order.
fn visit_pem_checks(f: &F, visit: &mut impl FnMut(&F, bool)) {
    if let Some((body, is_action)) = pem_body(f) {
        visit(body, is_action);
        return;
    }
    if let F::And(xs) | F::Or(xs) = f {
        for x in xs {
            visit_pem_checks(x, visit);
        }
    }
}

/// Scheduled state- and action-predicate evaluation plan and exact reachable
/// atom sets matching TLC's `LiveCheck`:
/// - `check_state`: deduplicated propositional [`CheckExpr`] trees evaluated
///   with left-to-right short-circuiting on every expanded state
///   (`OrderOfSolution.checkState` + strong fairness `<>[]~enabled`), in
///   first-occurrence order.
/// - `check_action`: deduplicated propositional [`CheckExpr`] trees evaluated
///   with left-to-right short-circuiting on every outgoing step `(s, t)` and
///   `(s, s)` (`OrderOfSolution.checkAction`, weak/strong fairness, and
///   state-guarded tableau action literals), in first-occurrence order.
/// - `tableau`: prefix-shared [`StateCheckTrie`] over ordered `(atom, positive)`
///   state-literal checks for every reachable static `TBGraphNode` across all
///   properties' tableaux, evaluated depth-first with short-circuiting.
/// - `referenced_states` / `referenced_actions`: deduplicated, sorted state
///   and action atom indices reachable in PEMs, fairness, or static `TBGraph`
///   particles (before `FALSE`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LiveChecks {
    pub check_state: Vec<CheckExpr>,
    pub check_action: Vec<CheckExpr>,
    pub tableau: StateCheckTrie,
    pub referenced_states: Vec<u32>,
    pub referenced_actions: Vec<u32>,
}

impl LiveChecks {
    /// Remap every stored state- and action-atom index in place via bijective
    /// maps.
    pub fn remap_atoms(&mut self, state_map: &[u32], action_map: &[u32]) {
        for expr in &mut self.check_state {
            expr.remap_atoms(state_map, action_map);
        }
        for expr in &mut self.check_action {
            expr.remap_atoms(state_map, action_map);
        }
        self.tableau.remap_atoms(state_map);
        for atom in &mut self.referenced_states {
            *atom = state_map[*atom as usize];
        }
        self.referenced_states.sort_unstable();
        for atom in &mut self.referenced_actions {
            *atom = action_map[*atom as usize];
        }
        self.referenced_actions.sort_unstable();
    }

    /// Whether every stored state- and action-atom index is strictly in bounds.
    pub fn all_atoms_lt(&self, n_states: usize, n_actions: usize) -> bool {
        self.check_state.iter().all(|e| e.all_atoms_lt(n_states, n_actions))
            && self.check_action.iter().all(|e| e.all_atoms_lt(n_states, n_actions))
            && self.tableau.all_atoms_lt(n_states)
    }
}

/// Append deduplicated fairness checks (`SF`: `~enabled` in `check_state`,
/// `taken` in `check_action`; `WF`: `~enabled \/ taken` in `check_action`) in
/// TLC's `OrderOfSolution` order.
pub(super) fn collect_fairness_checks(
    fairness: &[Fairness],
    push_state: &mut impl FnMut(CheckExpr),
    action_sink: &mut ActionCheckSink<'_>,
) {
    for f in fairness {
        if f.strong {
            push_state(CheckExpr::Not(Box::new(CheckExpr::State(f.enabled))));
            action_sink.push_unbounded(CheckExpr::Action(f.taken));
        } else {
            action_sink
                .push_unbounded(CheckExpr::Or(vec![CheckExpr::Not(Box::new(CheckExpr::State(f.enabled))), CheckExpr::Action(f.taken)]));
        }
    }
}

/// Compute TLC's exact state- and action-predicate evaluation schedule and
/// reachable atom sets for `props` under `fairness` in a single traversal.
///
/// State-level PEM cycle conditions (`[]<>P`, `<>[]P`) and strong-fairness
/// `<>[]~enabled` populate `check_state`; action-level PEM cycle conditions
/// (`[]<>A`, `<>[]A`), weak/strong fairness action clauses, and state-guarded
/// tableau action literals populate `check_action`. Tableau formulas
/// (`OrderOfSolution.tf`) populate the prefix-shared `tableau`
/// [`StateCheckTrie`] across every reachable static `TBGraph` particle.
///
/// Returns `Err(LiveLimitError)` if an irreducible formula exceeds the hard
/// startup trie-node or closure-step safety bound, never degrading to unguarded
/// singleton checks (`CODE-04` / `CODE-15`).
pub fn schedule_checks<'a>(props: impl IntoIterator<Item = &'a Ltl>, fairness: &[Fairness]) -> Result<LiveChecks, LiveLimitError> {
    let mut check_state = Vec::new();
    let mut seen_state = FxSet::default();
    let mut check_action = Vec::new();
    let mut seen_action = FxSet::default();
    let mut push_state = |expr: CheckExpr| {
        if !matches!(expr, CheckExpr::Bool(_)) && seen_state.insert(expr.clone()) {
            check_state.push(expr);
        }
    };
    let mut action_sink = ActionCheckSink::new(&mut check_action, &mut seen_action);
    collect_fairness_checks(fairness, &mut push_state, &mut action_sink);
    let mut trie_builder = TrieBuilder::new();
    let mut limit_err: Option<LiveLimitError> = None;
    for prop in props {
        let g = F::nnf(prop, true).simplify();
        if matches!(g, F::Bool(_)) {
            continue;
        }
        let m = merge_ae_or(g);
        visit_pem_checks(&m, &mut |body, is_action| {
            let expr = CheckExpr::from_f(body);
            if is_action {
                action_sink.push_unbounded(expr);
            } else {
                push_state(expr);
            }
        });
        let h = fold_tableau_pems(m);
        if h == F::Bool(true) {
            continue;
        }
        let mut budget = CheckBudget::default();
        visit_unique_tableau_rows(&h, |row| {
            if let Err(err) = super::tableau::collect_row_checks(row, &mut trie_builder, &mut action_sink, &mut budget) {
                limit_err = Some(err);
                return false;
            }
            true
        });
        if let Some(err) = limit_err {
            return Err(err);
        }
    }
    let tableau = trie_builder.finish();
    let mut referenced_states = Vec::new();
    let mut referenced_actions = Vec::new();
    for expr in &check_state {
        expr.collect_atoms(&mut referenced_states, &mut referenced_actions);
    }
    for expr in &check_action {
        expr.collect_atoms(&mut referenced_states, &mut referenced_actions);
    }
    tableau.collect_atoms(&mut referenced_states);
    referenced_states.sort_unstable();
    referenced_states.dedup();
    referenced_actions.sort_unstable();
    referenced_actions.dedup();
    Ok(LiveChecks { check_state, check_action, tableau, referenced_states, referenced_actions })
}

/// State and action atom indices reachable by TLC for `props` under
/// `fairness`, derived from the same exact traversal as [`schedule_checks`].
///
/// Returns deduplicated, sorted `(state_atoms, action_atoms)`.
pub fn referenced_atoms<'a>(
    props: impl IntoIterator<Item = &'a Ltl>,
    fairness: &[Fairness],
) -> Result<(Vec<u32>, Vec<u32>), LiveLimitError> {
    let checks = schedule_checks(props, fairness)?;
    Ok((checks.referenced_states, checks.referenced_actions))
}

/// Prefix-shared ordered state-predicate checks for the initial tableau nodes
/// of `props` under `fairness`, matching TLC's `TBGraphNode.isConsistent`
/// short-circuiting on `0..initNodeCnt`.
pub fn tableau_initial_checks<'a>(
    props: impl IntoIterator<Item = &'a Ltl>,
    fairness: &[Fairness],
) -> Result<StateCheckTrie, LiveLimitError> {
    let mut trie_builder = TrieBuilder::new();
    let mut limit_err: Option<LiveLimitError> = None;
    for prop in props {
        let Some(h) = prepare_tableau_rows(prop, fairness) else {
            continue;
        };
        if h == F::Bool(true) {
            continue;
        }
        let mut budget = CheckBudget::default();
        visit_unique_tableau_rows(&h, |row| {
            if let Err(err) = super::tableau::collect_initial_row_checks(row, &mut trie_builder, &mut budget) {
                limit_err = Some(err);
                return false;
            }
            true
        });
        if let Some(err) = limit_err {
            return Err(err);
        }
    }
    Ok(trie_builder.finish())
}

/// A temporal formula whose disjunctive normal form is too large for TLC.
#[derive(Debug)]
pub(super) struct DnfTooLarge;

/// Negation of `prop` conjoined with `fairness`, simplified before DNF.
fn negated_simplified(prop: &Ltl, fairness: &[Fairness]) -> F {
    let mut conj: Vec<F> = fairness.iter().map(|f| F::nnf(&f.to_ltl(), false)).collect();
    conj.push(F::nnf(prop, true));
    F::junction(true, conj).simplify()
}

/// The disjunctive normal form of the negation of `prop` under `fairness`
/// (see `solutions`).
fn negated_dnf(prop: &Ltl, fairness: &[Fairness]) -> Result<F, DnfTooLarge> {
    negated_simplified(prop, fairness).into_dnf()
}

/// Shape of `f.into_dnf()` without allocating the expanded disjunct vectors.
enum DnfShape {
    /// `into_dnf` returns `F::Or(ds)` with `non_ae` non-`[]<>` elements and
    /// `usize::from(has_ae)` merged `[]<>` element.
    Or { non_ae: usize, has_ae: bool },
    /// `into_dnf` returns a non-`F::Or` node (`is_ae`: `ae_body().is_some()`).
    Single { is_ae: bool },
}

fn check_dnf_size(f: &F) -> Result<DnfShape, DnfTooLarge> {
    Ok(match f {
        F::And(xs) => {
            let mut total = 1usize;
            for x in xs {
                if let DnfShape::Or { non_ae, has_ae } = check_dnf_size(x)? {
                    let len = non_ae.checked_add(usize::from(has_ae)).ok_or(DnfTooLarge)?;
                    total = total.checked_mul(len).filter(|&t| t <= i32::MAX as usize).ok_or(DnfTooLarge)?;
                }
            }
            if total == 1 {
                DnfShape::Single { is_ae: false }
            } else {
                DnfShape::Or { non_ae: total, has_ae: false }
            }
        }
        F::Or(xs) => {
            let (mut non_ae, mut has_ae) = (0usize, false);
            for x in xs {
                match check_dnf_size(x)? {
                    DnfShape::Or { non_ae: n, has_ae: a } => {
                        non_ae = non_ae.checked_add(n).ok_or(DnfTooLarge)?;
                        has_ae |= a;
                    }
                    DnfShape::Single { is_ae } => {
                        if is_ae {
                            has_ae = true;
                        } else {
                            non_ae = non_ae.checked_add(1).ok_or(DnfTooLarge)?;
                        }
                    }
                }
            }
            DnfShape::Or { non_ae, has_ae }
        }
        _ => DnfShape::Single { is_ae: f.is_ae() },
    })
}

const WRONG_ACTION_FORM_ERR: &str = "Temporal formulas containing actions must be of forms <>[]A or []<>A.";

/// Validate TLC's `Liveness.classifyExpr` rule (`EC.TLC_LIVE_WRONG_FORMULA_FORMAT`)
/// in `O(|m|)` over the propositional `And`/`Or` spine of a simplified,
/// `merge_ae_or`-normalized formula without materializing `into_dnf()` (`CODE-15`).
/// Every top-level DNF conjunct `c` that is not a PEM (`<>[]A` / `[]<>A` with
/// non-temporal `A`) must be free of action literals.
fn check_action_forms(m: &F) -> Result<(), &'static str> {
    match m {
        F::And(xs) | F::Or(xs) => {
            for x in xs {
                check_action_forms(x)?;
            }
            Ok(())
        }
        c if !is_pem(c) && c.contains_action() => Err(WRONG_ACTION_FORM_ERR),
        _ => Ok(()),
    }
}

/// Validate a temporal property under `fairness` before exploration, matching
/// TLC's `LNConj.toDNF` size limit (`EC.TLC_LIVE_CANNOT_HANDLE_FORMULA`) and
/// `Liveness.classifyExpr` action-form check (`EC.TLC_LIVE_WRONG_FORMULA_FORMAT`):
/// every non-PEM top-level DNF conjunct must be free of action literals.
pub fn check_size(prop: &Ltl, fairness: &[Fairness]) -> Result<(), String> {
    let g = negated_simplified(prop, fairness);
    check_dnf_size(&g).map_err(|_| {
        "TLC cannot handle the temporal formula because it exceeds the maximum supported size in disjunctive normal form.".to_string()
    })?;
    if !matches!(g, F::Bool(_)) {
        let m = merge_ae_or(g);
        check_action_forms(&m).map_err(str::to_string)?;
    }
    Ok(())
}

/// Decompose an already-computed DNF formula into `OrderOfSolution`s.
pub(super) fn solutions_of_dnf(dnf: F) -> Vec<Solution> {
    if dnf == F::Bool(false) {
        return Vec::new();
    }
    let disjuncts = match dnf {
        F::Or(ds) => ds,
        d => vec![d],
    };
    let mut sols: Vec<Solution> = Vec::new();
    for d in disjuncts {
        let mut pem = Pem::default();
        let mut tfs = Vec::new();
        let conjuncts = match d.flatten_single() {
            F::And(cs) => cs,
            c => vec![c],
        };
        for c in conjuncts {
            match &c {
                F::Even(x) if matches!(&**x, F::All(y) if y.level() < TEMPORAL_LEVEL) => {
                    let F::All(y) = &**x else { unreachable!() };
                    pem.ea.push((**y).clone());
                    continue;
                }
                F::All(x) => {
                    if let F::Even(y) = &**x {
                        match y.level() {
                            l if l <= STATE_LEVEL => {
                                pem.ae_state.push((**y).clone());
                                continue;
                            }
                            ACTION_LEVEL => {
                                pem.ae_action.push((**y).clone());
                                continue;
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
            tfs.push(c);
        }
        let tf = match tfs.len() {
            0 => None,
            1 => tfs.pop(),
            _ => Some(F::junction(true, tfs)),
        };
        match sols.iter_mut().find(|s| s.tf == tf) {
            Some(s) => s.pems.push(pem),
            None => sols.push(Solution { tf, pems: vec![pem] }),
        }
    }
    sols
}

/// The decomposition of the negation of `prop` under `fairness`
/// (`Liveness.processLiveness`). As TLC, fairness is part of the formula:
/// `WF_v(A)` is `[]<>(~ENABLED <<A>>_v \/ <<A>>_v)` (one `[]<>` condition
/// on steps, `ENABLED` evaluated on their first state),
/// `SF_v(A)` is `<>[]~ENABLED <<A>>_v \/ []<><<A>>_v`.
pub(super) fn solutions(prop: &Ltl, fairness: &[Fairness]) -> Vec<Solution> {
    let dnf = negated_dnf(prop, fairness).expect("the size of the formula is checked by check_size");
    solutions_of_dnf(dnf)
}

pub(super) fn has_pem_free_accepting_sink(prop: &Ltl) -> bool {
    let g = F::nnf(prop, true).simplify();
    if let F::Bool(b) = g {
        return b;
    }
    let h = without_pems(merge_ae_or(g));
    if let F::Bool(b) = h {
        return b;
    }
    let mut found = false;
    visit_unique_tableau_rows(&h, |row| {
        if super::tableau::row_has_accepting_sink(row) {
            found = true;
            return false;
        }
        true
    });
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn al(f: Ltl) -> Ltl {
        Ltl::Always(Box::new(f))
    }

    fn not(f: Ltl) -> Ltl {
        Ltl::Not(Box::new(f))
    }

    fn wf(en: u32, taken: u32) -> Ltl {
        Fairness { strong: false, enabled: en, taken }.to_ltl()
    }

    fn sf(en: u32, taken: u32) -> Ltl {
        Fairness { strong: true, enabled: en, taken }.to_ltl()
    }

    #[test]
    fn boxed_weak_fairness_simplifies_to_tableau_free_pem() {
        let base = wf(0, 0);
        let boxed = al(base.clone());
        let nested = al(boxed.clone());
        let want_body = F::And(vec![F::Lit { action: false, atom: 0, pos: true }, F::Lit { action: true, atom: 0, pos: false }]);
        let want_simplified = F::Even(Box::new(F::All(Box::new(want_body.clone()))));

        let want_action_check = CheckExpr::And(vec![CheckExpr::State(0), CheckExpr::Not(Box::new(CheckExpr::Action(0)))]);
        for prop in [&base, &boxed, &nested] {
            assert_eq!(F::nnf(prop, true).simplify(), want_simplified);
            let sols = solutions(prop, &[]);
            assert_eq!(sols.len(), 1);
            assert!(sols[0].tf.is_none());
            assert_eq!(sols[0].pems.len(), 1);
            assert!(sols[0].pems[0].ae_state.is_empty());
            assert!(sols[0].pems[0].ae_action.is_empty());
            assert_eq!(sols[0].pems[0].ea, vec![want_body.clone()]);
            let checks = schedule_checks([prop], &[]).unwrap();
            assert!(checks.check_state.is_empty());
            assert_eq!(checks.check_action, vec![want_action_check.clone()]);
            assert!(checks.tableau.is_empty());
            assert!(tableau_initial_checks([prop], &[]).unwrap().is_empty());
            assert!(!super::super::reports_early(prop, &[]));
            assert_eq!(referenced_atoms([prop], &[]).unwrap(), (vec![0], vec![0]));
        }

        // Conjunction of boxed WFs shares one tableau-free solution with two PEMs.
        let conj = Ltl::And(vec![al(wf(0, 0)), al(wf(1, 1))]);
        let sols = solutions(&conj, &[]);
        assert_eq!(sols.len(), 1);
        assert!(sols[0].tf.is_none());
        assert_eq!(sols[0].pems.len(), 2);
        let conj_checks = schedule_checks([&conj], &[]).unwrap();
        assert!(conj_checks.check_state.is_empty());
        assert_eq!(
            conj_checks.check_action,
            vec![want_action_check.clone(), CheckExpr::And(vec![CheckExpr::State(1), CheckExpr::Not(Box::new(CheckExpr::Action(1)))]),]
        );
        assert!(conj_checks.tableau.is_empty());
        assert!(tableau_initial_checks([&conj], &[]).unwrap().is_empty());

        // Implication `P => [](WF)` keeps only `P` in the tableau, not `WF`'s ENABLED atom.
        let guarded = Ltl::Or(vec![not(Ltl::State(2)), al(wf(0, 0))]);
        let sols = solutions(&guarded, &[]);
        assert_eq!(sols.len(), 1);
        assert_eq!(sols[0].tf, Some(F::Lit { action: false, atom: 2, pos: true }));
        assert_eq!(sols[0].pems.len(), 1);
        assert_eq!(sols[0].pems[0].ea, vec![want_body]);
        let guarded_checks = schedule_checks([&guarded], &[]).unwrap();
        assert!(guarded_checks.check_state.is_empty());
        assert_eq!(guarded_checks.check_action, vec![want_action_check]);
        assert_eq!(guarded_checks.tableau, StateCheckTrie::from_particles([[(2, true)]]));
        assert_eq!(tableau_initial_checks([&guarded], &[]).unwrap(), StateCheckTrie::from_particles([[(2, true)]]));

        // Boxed SF still produces a tableau containing `en`.
        let boxed_sf = al(sf(0, 0));
        let sf_sols = solutions(&boxed_sf, &[]);
        assert_eq!(sf_sols.len(), 1);
        assert!(sf_sols[0].tf.is_some());
        let sf_checks = schedule_checks([&boxed_sf], &[]).unwrap();
        assert!(sf_checks.check_state.is_empty());
        assert_eq!(sf_checks.tableau, StateCheckTrie::from_particles([[(0, true)]]));
        assert!(!tableau_initial_checks([&boxed_sf], &[]).unwrap().is_empty());
    }

    #[test]
    fn schedule_checks_distinguishes_guarded_box_from_beta_eventually_box() {
        let al = |f: Ltl| Ltl::Always(Box::new(f));
        let ev = |f: Ltl| Ltl::Eventually(Box::new(f));
        let leads_to = |a: Ltl, b: Ltl| al(Ltl::Or(vec![not(a), ev(b)]));
        let b = Ltl::State(0);
        let q = Ltl::State(1);

        // `[]b ~> Q`: every particle containing `~Q` checks `(b, true)` first.
        let box_leads = leads_to(al(b.clone()), q.clone());
        let checks = schedule_checks([&box_leads], &[]).unwrap();
        assert!(checks.check_state.is_empty());
        assert_eq!(checks.tableau, StateCheckTrie::from_particles([[(0, true), (1, false)]]));

        // `[]b => <>Q`: same ordered particle `[(b, true), (Q, false)]`.
        let box_imp_ev = Ltl::Or(vec![not(al(b.clone())), ev(q.clone())]);
        let imp_checks = schedule_checks([&box_imp_ev], &[]).unwrap();
        assert!(imp_checks.check_state.is_empty());
        assert_eq!(imp_checks.tableau, StateCheckTrie::from_particles([[(0, true), (1, false)]]));

        // `<>[]b ~> Q`: beta expansion of `<>[]b` creates a particle `[(Q, false)]`
        // unguarded by `b`, so `Q` MUST be evaluated even when `b = FALSE`.
        let ev_box_leads = leads_to(ev(al(b.clone())), q.clone());
        let ev_checks = schedule_checks([&ev_box_leads], &[]).unwrap();
        assert!(ev_checks.check_state.is_empty());
        let mut seen = Vec::new();
        ev_checks
            .tableau
            .eval(|atom, pos| -> Result<bool, ()> {
                seen.push((atom, pos));
                Ok(false)
            })
            .unwrap();
        assert!(seen.contains(&(1, false)), "Q must be evaluated when b=FALSE: {seen:?}");

        // `[]<>b => []<>Q`: pure PEM (`[]<>b /\ <>[]~Q`), both atoms in `check_state`.
        let pem_imp = Ltl::Or(vec![not(al(ev(b))), al(ev(q))]);
        let pem_checks = schedule_checks([&pem_imp], &[]).unwrap();
        assert_eq!(pem_checks.check_state, vec![CheckExpr::State(0), CheckExpr::Not(Box::new(CheckExpr::State(1)))]);
        assert!(pem_checks.check_action.is_empty());
        assert!(pem_checks.tableau.is_empty());
    }

    #[test]
    fn check_expr_collect_guard_actions_keeps_tail_atoms_maskable() {
        let collect = |expr: &CheckExpr| {
            let mut out = Vec::new();
            expr.collect_guard_actions(&mut out);
            out
        };
        let not_expr = |e: CheckExpr| CheckExpr::Not(Box::new(e));

        // Standalone action literals and WF / ~WF keep their action atom in tail position.
        assert!(collect(&CheckExpr::Action(0)).is_empty());
        assert!(collect(&not_expr(CheckExpr::Action(0))).is_empty());
        assert!(collect(&CheckExpr::Or(vec![not_expr(CheckExpr::State(0)), CheckExpr::Action(0)])).is_empty());
        assert!(collect(&CheckExpr::And(vec![CheckExpr::State(0), not_expr(CheckExpr::Action(0))])).is_empty());

        // Non-tail action atoms in disjunctions, tableau particles, nested junctions, and negations are guards.
        assert_eq!(collect(&CheckExpr::Or(vec![CheckExpr::Action(0), CheckExpr::Action(1)])), vec![0]);
        assert_eq!(collect(&CheckExpr::And(vec![CheckExpr::State(0), CheckExpr::Action(1), CheckExpr::Action(2)])), vec![1]);
        assert_eq!(
            collect(&CheckExpr::Or(vec![CheckExpr::And(vec![CheckExpr::State(0), CheckExpr::Action(1)]), CheckExpr::Action(2),])),
            vec![1]
        );
        assert_eq!(collect(&CheckExpr::And(vec![not_expr(CheckExpr::Action(3)), CheckExpr::State(0)])), vec![3]);
    }

    #[test]
    fn empty_junction_simplification_and_schedule_checks() {
        assert_eq!(F::And(vec![]).simplify(), F::Bool(true));
        assert_eq!(F::Or(vec![]).simplify(), F::Bool(false));
        assert_eq!(F::nnf(&Ltl::Or(vec![]), false).simplify(), F::Bool(false));
        assert_eq!(F::nnf(&Ltl::And(vec![]), true).simplify(), F::Bool(false));
        assert_eq!(F::nnf(&Ltl::And(vec![]), false).simplify(), F::Bool(true));
        assert_eq!(F::nnf(&Ltl::Or(vec![]), true).simplify(), F::Bool(true));

        // `(\E q \in {} : ...) ~> Q` with an empty disjunction on the LHS must
        // simplify its negated property to `<>FALSE`, pruning `Q` completely.
        let prop = al(Ltl::Or(vec![not(Ltl::Or(vec![])), Ltl::Eventually(Box::new(Ltl::State(0)))]));
        let checks = schedule_checks([&prop], &[]).unwrap();
        assert!(checks.referenced_states.is_empty());
        assert!(checks.referenced_actions.is_empty());
        assert!(checks.check_state.is_empty());
        assert!(checks.check_action.is_empty());
        assert!(checks.tableau.is_empty());
    }

    #[test]
    fn check_size_rejects_non_pem_action_forms_and_keeps_pems_and_tautologies() {
        let ev = |f: Ltl| Ltl::Eventually(Box::new(f));
        let leads_to = |a: Ltl, b: Ltl| al(Ltl::Or(vec![not(a), ev(b)]));
        let p = Ltl::State(0);
        let a = Ltl::Action(0);

        // Invalid non-PEM action forms (rejected with TLC's exact classifyExpr error).
        let invalid = [
            ("ev_act", ev(a.clone())),
            ("box_box_act", al(al(a.clone()))),
            ("sf_leadsto", leads_to(sf(0, 0), p.clone())),
            ("wf_leadsto", leads_to(wf(0, 0), p.clone())),
            ("ev_sf", ev(sf(0, 0))),
            ("box_sf", al(sf(0, 0))),
            ("ev_box_act_and_ev_p", ev(Ltl::And(vec![al(a.clone()), ev(p.clone())]))),
            ("ae_p_and_ev_act", al(ev(Ltl::And(vec![p.clone(), ev(a.clone())])))),
            // Negated `~([]<>A \/ []<>[]P)` merges into `[]<>(A \/ []P)` in `merge_ae_or`.
            ("merged_ae_act_and_temp", not(Ltl::Or(vec![al(ev(a.clone())), al(ev(al(p.clone())))]))),
        ];
        for (name, prop) in invalid {
            let err = check_size(&prop, &[]).expect_err(&format!("{name} must be rejected"));
            assert_eq!(err, WRONG_ACTION_FORM_ERR, "{name}");
        }

        // Valid PEM action forms and tautologies pass `check_size`.
        let valid = [
            ("ae_act", al(ev(a.clone()))),
            ("ea_act", ev(al(a.clone()))),
            ("wf", wf(0, 0)),
            ("box_wf", al(wf(0, 0))),
            ("sf", sf(0, 0)),
            ("ae_act_or_ae_p", Ltl::Or(vec![al(ev(a.clone())), al(ev(p.clone()))])),
            ("ae_act_or_ae_box_p", Ltl::Or(vec![al(ev(a.clone())), al(ev(al(p.clone())))])),
            ("taut_false_imp", Ltl::Or(vec![not(Ltl::False), ev(a.clone())])),
            ("taut_true_or", Ltl::Or(vec![Ltl::True, ev(a.clone())])),
        ];
        for (name, prop) in valid {
            assert!(check_size(&prop, &[]).is_ok(), "{name} must pass check_size");
        }

        // DNF size overflow runs before action-form validation without materializing DNF.
        let huge_sf: Vec<Fairness> = (0..32).map(|i| Fairness { strong: true, enabled: i, taken: i }).collect();
        let err = check_size(&ev(a), &huge_sf).expect_err("DNF overflow must be rejected");
        assert!(err.contains("disjunctive normal form"), "unexpected error: {err}");
    }
}

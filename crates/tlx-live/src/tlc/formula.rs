mod modal;
mod pem;

use tlx_base::hash::FxSet;

use super::check_trie::{CheckBudget, LiveLimitError, StateCheckTrie, TrieBuilder, MAX_CHECK_ACTION_BYTES};
use crate::{Bits, Fairness, Ltl};
#[cfg(test)]
pub(super) use pem::solutions;
pub(super) use pem::{for_each_solution_slot, is_pem, pem_body, solutions_with_budget, Solution};
pub(crate) use pem::{PemExpr, PemLeaf};

// ---------------------------------------------------------------------------
// Formulas (TLC's LiveExprNode) and their decomposition.

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum F {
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
    pub(crate) fn contains_action(&self) -> bool {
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

    /// TLC's `toDNF` (test-only reference oracle; production uses compact
    /// `Collapsed` + `PemExpr` without eager `2^k` row materialization).
    #[cfg(test)]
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
/// (test-only reference oracle).
#[cfg(test)]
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

#[cfg(test)]
#[derive(Debug, Default)]
pub(super) struct RefPem {
    pub(super) ae_state: Vec<F>,
    pub(super) ae_action: Vec<F>,
    pub(super) ea: Vec<F>,
}

#[cfg(test)]
impl RefPem {
    pub(super) fn is_empty(&self) -> bool {
        self.ae_state.is_empty() && self.ae_action.is_empty() && self.ea.is_empty()
    }
}

#[cfg(test)]
#[derive(Debug)]
pub(super) struct RefSolution {
    pub(super) tf: Option<F>,
    pub(super) pems: Vec<RefPem>,
}

/// Decompose an already-computed DNF formula into `OrderOfSolution`s
/// (test-only reference oracle verified against compact `solutions`).
#[cfg(test)]
pub(super) fn solutions_of_dnf(dnf: F) -> Vec<RefSolution> {
    if dnf == F::Bool(false) {
        return Vec::new();
    }
    let disjuncts = match dnf {
        F::Or(ds) => ds,
        d => vec![d],
    };
    let mut sols: Vec<RefSolution> = Vec::new();
    for d in disjuncts {
        let mut pem = RefPem::default();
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
            None => sols.push(RefSolution { tf, pems: vec![pem] }),
        }
    }
    sols
}

#[cfg(test)]
pub(super) fn ref_solutions(prop: &Ltl, fairness: &[Fairness]) -> Vec<RefSolution> {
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

fn has_all(f: &F) -> bool {
    match f {
        F::All(_) => true,
        F::Even(x) => has_all(x),
        F::And(xs) | F::Or(xs) => xs.iter().any(has_all),
        F::Bool(_) | F::Lit { .. } => false,
    }
}

fn box_in_promise(f: &F) -> bool {
    match f {
        F::Even(x) => has_all(x) || box_in_promise(x),
        F::All(x) => box_in_promise(x),
        F::And(xs) | F::Or(xs) => xs.iter().any(box_in_promise),
        F::Bool(_) | F::Lit { .. } => false,
    }
}

fn spine_has_cycle_condition(f: &F) -> bool {
    match f {
        F::And(xs) | F::Or(xs) => xs.iter().any(spine_has_cycle_condition),
        c => is_pem(c) || box_in_promise(c),
    }
}

/// Negate `prop` into NNF and apply the shared boolean, idempotent, and
/// targeted distributive modal simplification (`F::simplify`).
pub(crate) fn simplify_negated(prop: &Ltl) -> F {
    F::nnf(prop, true).simplify()
}

/// Whether checking `prop` takes cycle conditions (a top-level PEM `[]<>P` /
/// `<>[]P` or a `<>` promise containing a `[]` after [`F::simplify`]), matching
/// TLC's `!OrderOfSolution.hasEmptyPEMAndBoxFreePromises` stuttering warning.
pub(crate) fn has_cycle_conditions(prop: &Ltl) -> bool {
    let g = F::nnf(prop, true).simplify();
    if matches!(g, F::Bool(_)) {
        return false;
    }
    spine_has_cycle_condition(&g)
}

/// Count TLC's distinct `OrderOfSolution` branches for `props` without
/// materializing DNF, sharing the same [`F::simplify`] and `merge_ae_or`
/// normalization used by `check_size`, `schedule_checks`, and `solutions`.
pub(crate) fn count_branches<'a>(props: impl IntoIterator<Item = &'a Ltl>) -> usize {
    let g = F::junction(false, props.into_iter().map(|p| F::nnf(p, true))).simplify();
    if matches!(g, F::Bool(_)) {
        return 1;
    }
    let h = fold_tableau_pems(merge_ae_or(g));
    if h == F::Bool(true) {
        return 1;
    }
    let mut tableaux: std::collections::HashSet<Vec<&F>> = std::collections::HashSet::new();
    crate::normal::each_cartesian_row(&h, classify_f, &mut |row| {
        let key: Vec<&F> = row.iter().copied().filter(|c| !matches!(c, F::Bool(true))).collect();
        tableaux.insert(key);
        true
    });
    tableaux.len().max(1)
}

#[cfg(test)]
pub(crate) fn solutions_count_ref(prop: &Ltl) -> usize {
    ref_solutions(prop, &[]).len().max(1)
}

#[cfg(test)]
mod tests;

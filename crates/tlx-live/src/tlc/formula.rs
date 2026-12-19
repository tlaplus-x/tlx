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
    fn nnf(f: &Ltl, neg: bool) -> F {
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

    /// TLC's `simplify`.
    fn simplify(self) -> F {
        match self {
            F::And(xs) | F::Or(xs) if xs.is_empty() => F::Bool(true),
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

/// Whether a simplified top-level conjunct `c` is a cycle condition (`<>[]A`
/// or `[]<>A` with `A` free of temporal operators) rather than a tableau
/// formula (`solutions`).
pub(super) fn is_pem(c: &F) -> bool {
    match unwrap_single(c) {
        F::Even(x) => matches!(unwrap_single(x), F::All(y) if y.level() < TEMPORAL_LEVEL),
        F::All(x) => matches!(unwrap_single(x), F::Even(y) if y.level() <= ACTION_LEVEL),
        _ => false,
    }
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

/// Assemble a prepared non-empty row of leaf conjuncts into a single `F`.
fn row_to_formula<'a>(row: &[&'a F]) -> std::borrow::Cow<'a, F> {
    if row.len() == 1 {
        std::borrow::Cow::Borrowed(row[0])
    } else {
        std::borrow::Cow::Owned(F::And(row.iter().map(|&f| f.clone()).collect()))
    }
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

/// Visit every literal `(action, atom)` in `f` in pre-order.
fn visit_lits(f: &F, visit: &mut impl FnMut(bool, u32)) {
    match f {
        F::Bool(_) => {}
        &F::Lit { action, atom, .. } => visit(action, atom),
        F::And(xs) | F::Or(xs) => xs.iter().for_each(|x| visit_lits(x, visit)),
        F::All(x) | F::Even(x) => visit_lits(x, visit),
    }
}

/// Visit every literal inside top-level PEM leaves (`[]<>A` / `<>[]A`) of a
/// `merge_ae_or`-normalized formula `f`.
fn visit_pem_lits(f: &F, visit: &mut impl FnMut(bool, u32)) {
    match f {
        F::And(xs) | F::Or(xs) => xs.iter().for_each(|x| visit_pem_lits(x, visit)),
        c if is_pem(c) => visit_lits(c, visit),
        _ => {}
    }
}

/// Visit literals `(action, atom)` of a prepared tableau formula `h`
/// (from `fold_tableau_pems`) that TLC's `TBGraph` can actually evaluate,
/// in TLC's first-occurrence row and syntactic order.
fn visit_tableau_lits(h: &F, visit: &mut impl FnMut(bool, u32)) {
    if *h == F::Bool(true) {
        return;
    }
    let mut budget = super::tableau::ReachabilityBudget::default();
    visit_unique_tableau_rows(h, |row| {
        match super::tableau::reachable_lits_row(row, &mut budget) {
            Some(reachable) => {
                for f in row {
                    visit_lits(f, &mut |action, atom| {
                        if reachable.contains(&(action, atom)) {
                            visit(action, atom);
                        }
                    });
                }
            }
            None => {
                for f in row {
                    visit_lits(f, visit);
                }
            }
        }
        true
    });
}

/// Maximum total deduplicated particles collected across all properties
/// before falling back to flat syntactic state checks for the overflowing
/// property (bounded startup work, `CODE-15`).
const MAX_SCHEDULE_PARTICLES: usize = 4096;

/// Scheduled state-predicate evaluation plan matching TLC's `LiveCheck`:
/// - `check_state`: deduplicated state atoms evaluated unconditionally on
///   every expanded state (`OrderOfSolution.checkState` + fairness `enabled`),
///   in first-occurrence order.
/// - `tableau_particles`: deduplicated, non-empty ordered `(atom, positive)`
///   state-literal lists for every reachable `TBGraphNode` across all
///   properties' tableaux, evaluated with per-particle short-circuiting.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LiveChecks {
    pub check_state: Vec<u32>,
    pub tableau_particles: Vec<Vec<(u32, bool)>>,
}

/// Compute TLC's state-predicate evaluation schedule for `props` under
/// `fairness`.
///
/// For each property, PEM cycle-condition state atoms (`[]<>` / `<>[]`) and
/// fairness `enabled` atoms go into `check_state` (evaluated unconditionally
/// on each expanded state). Tableau formulas (`OrderOfSolution.tf`) emit
/// ordered per-particle `(atom, positive)` checks across all reachable
/// `TBGraph` nodes (matching `TBGraphNode.isConsistent` short-circuiting).
/// If bounded particle construction exceeds its work or particle budget on a
/// property, that property falls back conservatively to singleton syntactic
/// state checks without exhausting memory at startup.
pub fn schedule_checks<'a>(props: impl IntoIterator<Item = &'a Ltl>, fairness: &[Fairness]) -> LiveChecks {
    let mut check_state = Vec::new();
    let mut seen_check = std::collections::HashSet::new();
    for f in fairness {
        if seen_check.insert(f.enabled) {
            check_state.push(f.enabled);
        }
    }
    let mut tableau_particles = Vec::new();
    let mut seen_particles: std::collections::HashSet<Vec<(u32, bool)>> = std::collections::HashSet::new();
    let mut push_particle = |p: Vec<(u32, bool)>| {
        if !p.is_empty() && seen_particles.insert(p.clone()) {
            tableau_particles.push(p);
        }
        tableau_particles.len()
    };
    for prop in props {
        let g = F::nnf(prop, true).simplify();
        if matches!(g, F::Bool(_)) {
            continue;
        }
        let m = merge_ae_or(g);
        visit_pem_lits(&m, &mut |action, atom| {
            if !action && seen_check.insert(atom) {
                check_state.push(atom);
            }
        });
        let h = fold_tableau_pems(m);
        if h == F::Bool(true) {
            continue;
        }
        let mut budget = super::tableau::ReachabilityBudget::default();
        let mut exhausted = false;
        visit_unique_tableau_rows(&h, |row| match super::tableau::row_particle_checks(row, &mut budget) {
            Some(particles) => {
                for p in particles {
                    if push_particle(p) > MAX_SCHEDULE_PARTICLES {
                        exhausted = true;
                        return false;
                    }
                }
                true
            }
            None => {
                exhausted = true;
                false
            }
        });
        if exhausted {
            visit_lits(&h, &mut |action, atom| {
                if !action {
                    push_particle(vec![(atom, true)]);
                }
            });
        }
    }
    LiveChecks { check_state, tableau_particles }
}

/// State and action atom indices reachable by TLC for `props` under
/// `fairness`: atoms appearing in cycle-condition PEMs (`checkState` /
/// `checkAction`) or reachable before `FALSE` in `TBGraph` particles after
/// TLC's `pushNeg(false).simplify()` + DNF decomposition, plus every
/// `f.enabled` (state) and `f.taken` (action) in `fairness` so fairness
/// indices remain valid even when a property simplifies away.
///
/// Returns deduplicated, sorted `(state_atoms, action_atoms)`. Pruning
/// atoms that neither PEMs nor `TBGraph` can evaluate keeps atom evaluation
/// in parity with TLC without eagerly building unbounded tableaux.
pub fn referenced_atoms<'a>(props: impl IntoIterator<Item = &'a Ltl>, fairness: &[Fairness]) -> (Vec<u32>, Vec<u32>) {
    let mut states = Vec::new();
    let mut actions = Vec::new();
    for f in fairness {
        states.push(f.enabled);
        actions.push(f.taken);
    }
    let mut push = |action: bool, atom: u32| {
        if action {
            actions.push(atom);
        } else {
            states.push(atom);
        }
    };
    for prop in props {
        let g = F::nnf(prop, true).simplify();
        if matches!(g, F::Bool(_)) {
            continue;
        }
        let m = merge_ae_or(g);
        visit_pem_lits(&m, &mut push);
        let h = fold_tableau_pems(m);
        if h != F::Bool(true) {
            visit_tableau_lits(&h, &mut push);
        }
    }
    states.sort_unstable();
    states.dedup();
    actions.sort_unstable();
    actions.dedup();
    (states, actions)
}

/// State literals checked, in order, for each initial tableau node.
/// TLC's TBGraphNode.isConsistent short-circuits each node at its first
/// false literal; flattening these lists evaluates predicates TLC skips.
pub fn tableau_initial_checks(prop: &Ltl, fairness: &[Fairness]) -> Vec<Vec<(u32, bool)>> {
    let Some(h) = prepare_tableau_rows(prop, fairness) else {
        return Vec::new();
    };
    if h == F::Bool(true) {
        return super::tableau::initial_checks(&F::Bool(true));
    }
    let mut checks = Vec::new();
    visit_unique_tableau_rows(&h, |row| {
        let tf = row_to_formula(row);
        checks.extend(super::tableau::initial_checks(&tf));
        true
    });
    checks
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

/// TLC's error for a property whose negation under `fairness` has a
/// disjunctive normal form TLC cannot represent (EC.TLC_LIVE_CANNOT_HANDLE_FORMULA
/// from `LNConj.toDNF`), checked before anything else uses the property.
pub fn check_size(prop: &Ltl, fairness: &[Fairness]) -> Result<(), String> {
    check_dnf_size(&negated_simplified(prop, fairness)).map(|_| ()).map_err(|_| {
        "TLC cannot handle the temporal formula because it exceeds the maximum supported size in disjunctive normal form.".to_string()
    })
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
        let tf = row_to_formula(row);
        if super::tableau::particle_tableau(&tf).1.iter().any(|&b| b) {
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

        for prop in [&base, &boxed, &nested] {
            assert_eq!(F::nnf(prop, true).simplify(), want_simplified);
            let sols = solutions(prop, &[]);
            assert_eq!(sols.len(), 1);
            assert!(sols[0].tf.is_none());
            assert_eq!(sols[0].pems.len(), 1);
            assert!(sols[0].pems[0].ae_state.is_empty());
            assert!(sols[0].pems[0].ae_action.is_empty());
            assert_eq!(sols[0].pems[0].ea, vec![want_body.clone()]);
            let checks = schedule_checks([prop], &[]);
            assert_eq!(checks.check_state, vec![0]);
            assert!(checks.tableau_particles.is_empty());
            assert!(tableau_initial_checks(prop, &[]).is_empty());
            assert!(!super::super::reports_early(prop, &[]));
            assert_eq!(referenced_atoms([prop], &[]), (vec![0], vec![0]));
        }

        // Conjunction of boxed WFs shares one tableau-free solution with two PEMs.
        let conj = Ltl::And(vec![al(wf(0, 0)), al(wf(1, 1))]);
        let sols = solutions(&conj, &[]);
        assert_eq!(sols.len(), 1);
        assert!(sols[0].tf.is_none());
        assert_eq!(sols[0].pems.len(), 2);
        let conj_checks = schedule_checks([&conj], &[]);
        assert_eq!(conj_checks.check_state, vec![0, 1]);
        assert!(conj_checks.tableau_particles.is_empty());
        assert!(tableau_initial_checks(&conj, &[]).is_empty());

        // Implication `P => [](WF)` keeps only `P` in the tableau, not `WF`'s ENABLED atom.
        let guarded = Ltl::Or(vec![not(Ltl::State(2)), al(wf(0, 0))]);
        let sols = solutions(&guarded, &[]);
        assert_eq!(sols.len(), 1);
        assert_eq!(sols[0].tf, Some(F::Lit { action: false, atom: 2, pos: true }));
        assert_eq!(sols[0].pems.len(), 1);
        assert_eq!(sols[0].pems[0].ea, vec![want_body]);
        let guarded_checks = schedule_checks([&guarded], &[]);
        assert_eq!(guarded_checks.check_state, vec![0]);
        assert_eq!(guarded_checks.tableau_particles, vec![vec![(2, true)]]);
        assert_eq!(tableau_initial_checks(&guarded, &[]), vec![vec![(2, true)]]);

        // Boxed SF still produces a tableau containing `en`.
        let boxed_sf = al(sf(0, 0));
        let sf_sols = solutions(&boxed_sf, &[]);
        assert_eq!(sf_sols.len(), 1);
        assert!(sf_sols[0].tf.is_some());
        let sf_checks = schedule_checks([&boxed_sf], &[]);
        assert!(sf_checks.check_state.is_empty());
        assert_eq!(sf_checks.tableau_particles, vec![vec![(0, true)]]);
        assert!(!tableau_initial_checks(&boxed_sf, &[]).is_empty());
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
        let checks = schedule_checks([&box_leads], &[]);
        assert!(checks.check_state.is_empty());
        assert_eq!(checks.tableau_particles, vec![vec![(0, true), (1, false)]]);

        // `[]b => <>Q`: same ordered particle `[(b, true), (Q, false)]`.
        let box_imp_ev = Ltl::Or(vec![not(al(b.clone())), ev(q.clone())]);
        let imp_checks = schedule_checks([&box_imp_ev], &[]);
        assert!(imp_checks.check_state.is_empty());
        assert_eq!(imp_checks.tableau_particles, vec![vec![(0, true), (1, false)]]);

        // `<>[]b ~> Q`: beta expansion of `<>[]b` creates a particle `[(Q, false)]`
        // unguarded by `b`, so `Q` MUST be evaluated even when `b = FALSE`.
        let ev_box_leads = leads_to(ev(al(b.clone())), q.clone());
        let ev_checks = schedule_checks([&ev_box_leads], &[]);
        assert!(ev_checks.check_state.is_empty());
        assert!(ev_checks.tableau_particles.contains(&vec![(1, false)]), "particles: {:?}", ev_checks.tableau_particles);

        // `[]<>b => []<>Q`: pure PEM (`[]<>b /\ <>[]~Q`), both atoms in `check_state`.
        let pem_imp = Ltl::Or(vec![not(al(ev(b))), al(ev(q))]);
        let pem_checks = schedule_checks([&pem_imp], &[]);
        assert_eq!(pem_checks.check_state, vec![0, 1]);
        assert!(pem_checks.tableau_particles.is_empty());
    }
}

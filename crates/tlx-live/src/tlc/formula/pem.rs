//! Compact PEM (possible error model) expression trees and pure-PEM collapse
//! shared between [`super::super::schedule`] and [`super::super::ConcreteChecker`].
//!
//! Pure-PEM subtrees (`[]<>A`, `<>[]A`, and their `And`/`Or` combinations,
//! including weak/strong fairness and distributed `[] (WF /\ WF)` groups) stay
//! unexpanded as `O(|F|)` [`PemExpr`] trees instead of being materialized into
//! `2^k` disjunctive-normal-form `Pem` rows (`CODE-15`).

use tlx_base::hash::FxMap;

use super::{merge_ae_or, negated_simplified, unwrap_single, ACTION_LEVEL, F, STATE_LEVEL, TEMPORAL_LEVEL};
use crate::tlc::check_trie::{CheckBudget, LiveLimitError};
use crate::{Fairness, Ltl};

/// Classification of a single PEM cycle condition leaf.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::tlc) enum PemKind {
    /// `[]<>A`, `A` state-level (`<= STATE_LEVEL`): some state of the cycle satisfies `A`.
    AeState,
    /// `[]<>A`, `A` action-level (`ACTION_LEVEL`): some step of the cycle satisfies `A`.
    AeAction,
    /// `<>[]A`, `A` non-temporal (`< TEMPORAL_LEVEL`): every step of the cycle satisfies `A`.
    Ea,
}

/// Extract `(kind, body)` from a simplified top-level PEM leaf (`<>[]body` or
/// `[]<>body` with `body` free of temporal operators).
pub(in crate::tlc) fn pem_parts(c: &F) -> Option<(PemKind, &F)> {
    match unwrap_single(c) {
        F::Even(x) => match unwrap_single(x) {
            F::All(y) if y.level() < TEMPORAL_LEVEL => Some((PemKind::Ea, y)),
            _ => None,
        },
        F::All(x) => match unwrap_single(x) {
            F::Even(y) if y.level() <= STATE_LEVEL => Some((PemKind::AeState, y)),
            F::Even(y) if y.level() == ACTION_LEVEL => Some((PemKind::AeAction, y)),
            _ => None,
        },
        _ => None,
    }
}

/// Extract `(body, is_action_level)` from a simplified top-level PEM leaf.
pub(in crate::tlc) fn pem_body(c: &F) -> Option<(&F, bool)> {
    let (kind, body) = pem_parts(c)?;
    let is_action = match kind {
        PemKind::AeState => false,
        PemKind::AeAction => true,
        PemKind::Ea => body.level() == ACTION_LEVEL,
    };
    Some((body, is_action))
}

/// Whether a simplified top-level conjunct `c` is a cycle condition (`<>[]A`
/// or `[]<>A` with `A` free of temporal operators) rather than a tableau
/// formula.
pub(in crate::tlc) fn is_pem(c: &F) -> bool {
    pem_parts(c).is_some()
}

/// One atomic cycle condition in a compact [`PemExpr`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PemLeaf {
    /// `[]<>A`, `A` state-level: some state of the cycle satisfies `A`.
    AeState(F),
    /// `[]<>A`, `A` action-level: some step of the cycle satisfies `A`.
    AeAction(F),
    /// `<>[]A`: every step of the cycle satisfies `A`.
    Ea(F),
}

/// Compact boolean `And`/`Or` tree of PEM cycle conditions attached to one
/// [`Solution`] (`OrderOfSolution`) or recorded-graph [`crate::recurrence::Disjunct`],
/// semantically equivalent to its DNF set of TLC `PossibleErrorModel`s without
/// eager `2^k` row allocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PemExpr {
    /// Empty PEM (no condition on cycles: any accepting cycle satisfies it).
    True,
    Leaf(PemLeaf),
    And(Vec<PemExpr>),
    Or(Vec<PemExpr>),
}

impl PemExpr {
    /// Whether this expression's DNF contains at least one empty PEM (a cycle
    /// disjunct with no conditions, enabling TLC's early accepting-sink check).
    #[cfg(test)]
    pub(in crate::tlc) fn has_empty_pem(&self) -> bool {
        match self {
            PemExpr::True => true,
            PemExpr::Leaf(_) => false,
            PemExpr::And(xs) => xs.iter().all(PemExpr::has_empty_pem),
            PemExpr::Or(xs) => xs.iter().any(PemExpr::has_empty_pem),
        }
    }

    pub(crate) fn from_and(xs: Vec<PemExpr>) -> PemExpr {
        let mut flat = Vec::with_capacity(xs.len());
        for x in xs {
            match x {
                PemExpr::True => {}
                PemExpr::And(ys) => flat.extend(ys),
                y => flat.push(y),
            }
        }
        match flat.len() {
            0 => PemExpr::True,
            1 => flat.pop().unwrap(),
            _ => PemExpr::And(flat),
        }
    }

    pub(crate) fn from_or(xs: Vec<PemExpr>) -> PemExpr {
        let mut flat = Vec::with_capacity(xs.len());
        for x in xs {
            match x {
                PemExpr::Or(ys) => flat.extend(ys),
                y => flat.push(y),
            }
        }
        match flat.len() {
            0 => PemExpr::True,
            1 => flat.pop().unwrap(),
            _ => PemExpr::Or(flat),
        }
    }

    /// Append `other` as a later disjunct in exact TLC left-to-right order.
    /// If `self` is already `PemExpr::True` (empty PEM tried first), later
    /// disjuncts are subsumed because any cycle failing `True` fails every
    /// stricter PEM too.
    pub(crate) fn push_or(&mut self, other: PemExpr) {
        if matches!(self, PemExpr::True) {
            return;
        }
        match self {
            PemExpr::Or(xs) => match other {
                PemExpr::Or(ys) => xs.extend(ys),
                y => xs.push(y),
            },
            _ => {
                let prev = std::mem::replace(self, PemExpr::True);
                let mut xs = Vec::with_capacity(2);
                xs.push(prev);
                match other {
                    PemExpr::Or(ys) => xs.extend(ys),
                    y => xs.push(y),
                }
                *self = PemExpr::Or(xs);
            }
        }
    }
}

/// Borrowed pure-PEM subtree inside [`Collapsed`], avoiding cloning `F` nodes
/// during check scheduling and charging `CheckBudget` before materializing
/// owned [`PemExpr`] trees for [`Solution`].
pub(in crate::tlc) enum PemRef<'a> {
    Leaf(&'a F),
    And(Vec<PemRef<'a>>),
    Or(Vec<PemRef<'a>>),
}

impl<'a> PemRef<'a> {
    /// Visit every PEM leaf's `(body, is_action)` in left-to-right order.
    pub(in crate::tlc) fn for_each_body(&self, visit: &mut impl FnMut(&'a F, bool)) {
        match self {
            PemRef::Leaf(f) => {
                if let Some((body, is_action)) = pem_body(f) {
                    visit(body, is_action);
                }
            }
            PemRef::And(xs) | PemRef::Or(xs) => {
                for x in xs {
                    x.for_each_body(visit);
                }
            }
        }
    }

    fn push_or(&mut self, other: PemRef<'a>) {
        match self {
            PemRef::Or(xs) => match other {
                PemRef::Or(ys) => xs.extend(ys),
                y => xs.push(y),
            },
            _ => {
                let prev = std::mem::replace(self, PemRef::Or(Vec::new()));
                let PemRef::Or(xs) = self else { unreachable!() };
                xs.push(prev);
                match other {
                    PemRef::Or(ys) => xs.extend(ys),
                    y => xs.push(y),
                }
            }
        }
    }

    fn to_pem_expr(&self, budget: &mut CheckBudget) -> Result<PemExpr, LiveLimitError> {
        match self {
            PemRef::Leaf(f) => {
                let (kind, body) = pem_parts(f).expect("PemRef::Leaf must hold a PEM leaf");
                budget.charge_bytes(std::mem::size_of::<PemExpr>().saturating_add(f_retained_bytes(body)))?;
                let leaf = match kind {
                    PemKind::AeState => PemLeaf::AeState(body.clone()),
                    PemKind::AeAction => PemLeaf::AeAction(body.clone()),
                    PemKind::Ea => PemLeaf::Ea(body.clone()),
                };
                Ok(PemExpr::Leaf(leaf))
            }
            PemRef::And(xs) => {
                budget.charge_bytes(xs.len().saturating_mul(std::mem::size_of::<PemExpr>()))?;
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.to_pem_expr(budget)?);
                }
                Ok(PemExpr::from_and(out))
            }
            PemRef::Or(xs) => {
                budget.charge_bytes(xs.len().saturating_mul(std::mem::size_of::<PemExpr>()))?;
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.to_pem_expr(budget)?);
                }
                Ok(PemExpr::from_or(out))
            }
        }
    }
}

/// Propositional spine of a simplified, `merge_ae_or`-normalized formula with
/// pure-PEM subtrees collapsed so distributing `And` over `Or` never expands
/// `2^k` pure-PEM combinations while preserving the exact first-occurrence
/// order of distinct tableau formulas (`tf`) and each solution's PEM checks.
enum Collapsed<'a> {
    PurePem(PemRef<'a>),
    Leaf(&'a F),
    And(Vec<Collapsed<'a>>),
    Or(Vec<Collapsed<'a>>),
}

impl<'a> Collapsed<'a> {
    fn from_f(f: &'a F) -> Self {
        if is_pem(f) {
            return Collapsed::PurePem(PemRef::Leaf(f));
        }
        match f {
            F::And(xs) => {
                let mut children = Vec::with_capacity(xs.len());
                let mut all_pem = true;
                for x in xs {
                    match Self::from_f(x) {
                        Collapsed::And(ys) => {
                            for y in ys {
                                if !matches!(y, Collapsed::PurePem(_)) {
                                    all_pem = false;
                                }
                                children.push(y);
                            }
                        }
                        y => {
                            if !matches!(y, Collapsed::PurePem(_)) {
                                all_pem = false;
                            }
                            children.push(y);
                        }
                    }
                }
                if all_pem {
                    let mut pems = Vec::with_capacity(children.len());
                    for c in children {
                        if let Collapsed::PurePem(p) = c {
                            match p {
                                PemRef::And(ps) => pems.extend(ps),
                                p => pems.push(p),
                            }
                        }
                    }
                    match pems.len() {
                        0 => Collapsed::Leaf(f),
                        1 => Collapsed::PurePem(pems.pop().unwrap()),
                        _ => Collapsed::PurePem(PemRef::And(pems)),
                    }
                } else {
                    Collapsed::And(children)
                }
            }
            F::Or(xs) => {
                let mut children: Vec<Collapsed<'a>> = Vec::with_capacity(xs.len());
                let mut all_pem = true;
                let mut push_or = |c: Collapsed<'a>| match (children.last_mut(), c) {
                    (Some(Collapsed::PurePem(prev)), Collapsed::PurePem(next)) => prev.push_or(next),
                    (_, c) => {
                        if !matches!(c, Collapsed::PurePem(_)) {
                            all_pem = false;
                        }
                        children.push(c);
                    }
                };
                for x in xs {
                    match Self::from_f(x) {
                        Collapsed::Or(ys) => ys.into_iter().for_each(&mut push_or),
                        y => push_or(y),
                    }
                }
                if all_pem {
                    match children.pop() {
                        Some(p @ Collapsed::PurePem(_)) => p,
                        _ => Collapsed::Leaf(f),
                    }
                } else {
                    Collapsed::Or(children)
                }
            }
            _ => Collapsed::Leaf(f),
        }
    }
}

fn classify_collapsed<'a, 'b>(c: &'b Collapsed<'a>) -> crate::normal::Node<'b, Collapsed<'a>> {
    match c {
        Collapsed::And(xs) => crate::normal::Node::And(xs),
        Collapsed::Or(xs) => crate::normal::Node::Or(xs),
        Collapsed::Leaf(_) | Collapsed::PurePem(_) => crate::normal::Node::Leaf,
    }
}

/// Visits every collapsed Cartesian row of `m` (already `merge_ae_or`-normalized),
/// charging each row step and first-occurrence slot-key allocation against
/// `budget`, splitting borrowed tableau (`&F`) and PEM (`&PemRef`) leaves, and
/// invoking `visit(slot_idx, is_new, tfs, pems, budget)`.
///
/// Both [`solutions_with_budget`] and [`super::super::schedule_solution_checks`]
/// assign replay slots through this single owner (`CODE-08`, `ARCH-06`), so
/// their per-slot indices and ordering match by construction.
pub(in crate::tlc) fn for_each_solution_slot<'a>(
    m: &'a F,
    budget: &mut CheckBudget,
    mut visit: impl FnMut(usize, bool, &[&'a F], &[&PemRef<'a>], &mut CheckBudget) -> Result<(), LiveLimitError>,
) -> Result<(), LiveLimitError> {
    let collapsed = Collapsed::from_f(m);
    let mut sol_idx: FxMap<Vec<&'a F>, usize> = FxMap::default();
    let mut tfs_buf: Vec<&'a F> = Vec::new();
    let mut pems_buf: Vec<&PemRef<'a>> = Vec::new();
    let mut limit_err: Option<LiveLimitError> = None;

    crate::normal::each_cartesian_row(&collapsed, classify_collapsed, &mut |row| {
        if let Err(err) = budget.step() {
            limit_err = Some(err);
            return false;
        }
        tfs_buf.clear();
        pems_buf.clear();
        for leaf in row {
            match leaf {
                Collapsed::Leaf(f) => tfs_buf.push(f),
                Collapsed::PurePem(p) => pems_buf.push(p),
                Collapsed::And(_) | Collapsed::Or(_) => unreachable!("each_cartesian_row only yields leaves"),
            }
        }
        let res = (|| -> Result<(), LiveLimitError> {
            let (idx, is_new) = if let Some(&idx) = sol_idx.get(&tfs_buf) {
                (idx, false)
            } else {
                budget.charge_bytes(tfs_buf.len().saturating_mul(std::mem::size_of::<&F>()))?;
                let idx = sol_idx.len();
                sol_idx.insert(tfs_buf.clone(), idx);
                (idx, true)
            };
            visit(idx, is_new, &tfs_buf, &pems_buf, budget)
        })();
        if let Err(err) = res {
            limit_err = Some(err);
            return false;
        }
        true
    });
    if let Some(err) = limit_err {
        return Err(err);
    }
    Ok(())
}

/// TLC's `OrderOfSolution`: a tableau formula (`None`: no tableau), whether
/// any DNF disjunct of this slot has an empty PEM (enabling early accepting
/// sinks), and the compact PEM cycle-condition expression checked with it.
#[derive(Debug)]
pub(in crate::tlc) struct Solution {
    pub(in crate::tlc) tf: Option<F>,
    pub(in crate::tlc) has_empty_pem: bool,
    pub(in crate::tlc) pem: PemExpr,
}

fn f_retained_bytes(f: &F) -> usize {
    match f {
        F::Bool(_) | F::Lit { .. } => std::mem::size_of::<F>(),
        F::All(x) | F::Even(x) => std::mem::size_of::<F>().saturating_add(f_retained_bytes(x)),
        F::And(xs) | F::Or(xs) => xs.iter().fold(std::mem::size_of::<F>(), |acc, x| acc.saturating_add(f_retained_bytes(x))),
    }
}

fn row_pem_expr(pems: &[&PemRef<'_>], budget: &mut CheckBudget) -> Result<PemExpr, LiveLimitError> {
    if pems.is_empty() {
        return Ok(PemExpr::True);
    }
    if pems.len() == 1 {
        return pems[0].to_pem_expr(budget);
    }
    budget.charge_bytes(pems.len().saturating_mul(std::mem::size_of::<PemExpr>()))?;
    let mut out = Vec::with_capacity(pems.len());
    for p in pems {
        out.push(p.to_pem_expr(budget)?);
    }
    Ok(PemExpr::from_and(out))
}

fn row_tf(tfs: &[&F], budget: &mut CheckBudget) -> Result<Option<F>, LiveLimitError> {
    let bytes: usize = tfs.iter().map(|f| f_retained_bytes(f)).fold(0usize, usize::saturating_add);
    budget.charge_bytes(bytes)?;
    Ok(match tfs.len() {
        0 => None,
        1 => Some(tfs[0].clone()),
        _ => Some(F::junction(true, tfs.iter().map(|&f| f.clone()))),
    })
}

/// Decompose the negation of `prop` under `fairness` into compact
/// [`Solution`]s (`OrderOfSolution`s) aligned 1-to-1 with
/// [`super::super::schedule_solution_checks`], keeping pure-PEM subtrees
/// unexpanded and enforcing `budget` before allocating (`CODE-15`).
///
/// When `retain_pem` is `false` (early accepting-sink replay in `find_error`,
/// which never runs cycle search), only `has_empty_pem` is tracked per slot
/// without cloning `PemExpr` trees.
pub(in crate::tlc) fn solutions_with_budget(
    prop: &Ltl,
    fairness: &[Fairness],
    budget: &mut CheckBudget,
    retain_pem: bool,
) -> Result<Vec<Solution>, LiveLimitError> {
    let g = negated_simplified(prop, fairness);
    if g == F::Bool(false) {
        return Ok(Vec::new());
    }
    if g == F::Bool(true) {
        budget.charge_bytes(std::mem::size_of::<Solution>())?;
        return Ok(vec![Solution { tf: Some(F::Bool(true)), has_empty_pem: true, pem: PemExpr::True }]);
    }
    let m = merge_ae_or(g);
    let mut sols: Vec<Solution> = Vec::new();
    for_each_solution_slot(&m, budget, |idx, is_new, tfs, pems, budget| {
        let row_empty_pem = pems.is_empty();
        if !is_new {
            sols[idx].has_empty_pem |= row_empty_pem;
            if retain_pem && !matches!(sols[idx].pem, PemExpr::True) {
                let pem = row_pem_expr(pems, budget)?;
                sols[idx].pem.push_or(pem);
            }
        } else {
            debug_assert_eq!(idx, sols.len());
            budget.charge_bytes(std::mem::size_of::<Solution>())?;
            let tf = row_tf(tfs, budget)?;
            let pem = if retain_pem { row_pem_expr(pems, budget)? } else { PemExpr::True };
            sols.push(Solution { tf, has_empty_pem: row_empty_pem, pem });
        }
        Ok(())
    })?;
    Ok(sols)
}

/// Decompose `prop` under `fairness` into compact [`Solution`]s with the
/// default startup resource budget (test convenience wrapper).
#[cfg(test)]
pub(in crate::tlc) fn solutions(prop: &Ltl, fairness: &[Fairness]) -> Result<Vec<Solution>, LiveLimitError> {
    let mut budget = CheckBudget::default();
    solutions_with_budget(prop, fairness, &mut budget, true)
}

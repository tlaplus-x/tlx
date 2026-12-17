//! Monotone-growing and coupled-shrinking finite-subset potential components.

use std::sync::Arc;

use super::super::narrow::{guard_proves_nonempty_set, set_lit_contains_empty_set};
use super::super::shape::*;
use super::super::{Shape, TotalityChecker};
use super::branches::{
    branch_proves_in, eval_branch_bool, guards_prove_nonempty_set, guards_prove_not_in, is_syntactic_subset_of, key_in_exact_dom,
    unwrap_branch_if, ActionBranch, VarUpdate,
};
use super::dag::{eval_dag_strict_on_branch, DagComponent};
use super::{MAX_DOM_SIZE, MAX_UNIV_SIZE};
use crate::{builtins::Builtin as B, hir::*};

#[derive(Clone)]
pub(super) struct GrowSetComponent {
    var: usize,
    dom: Option<(Shape, u32)>,
    pub(super) max_potential: u32,
}

#[derive(Clone)]
pub(super) struct ShrinkSetComponent {
    var: usize,
    dom: Option<(Shape, u32)>,
    field: Option<Arc<str>>,
    pub(super) pure: bool,
    pub(super) max_potential: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ShrinkEffect {
    Unchanged,
    Shrink { strict: bool },
    GrowOne,
    Invalid,
}

// ---- Monotone-growing finite-subset components ----

pub(super) fn find_grow_set_components(
    checker: &TotalityChecker<'_>,
    cur_shapes: &[Shape],
    branches: &[ActionBranch],
) -> Vec<GrowSetComponent> {
    let mut out = Vec::new();
    for var in 0..checker.program.vars.len() {
        let (dom, univ) = match &cur_shapes[var] {
            Shape::Set { elem, finite: true, .. } => {
                let Some(u) = shape_universe_size(elem, checker.groups).filter(|u| (1..=MAX_UNIV_SIZE).contains(u)) else {
                    continue;
                };
                (None, u)
            }
            Shape::Func { dom, exact_dom: true, range, max_dom: Some(d) } if *d >= 1 && *d <= MAX_DOM_SIZE => {
                let Shape::Set { elem, finite: true, .. } = &**range else { continue };
                let Some(u) = shape_universe_size(elem, checker.groups).filter(|u| (1..=MAX_UNIV_SIZE).contains(u)) else {
                    continue;
                };
                (Some(((**dom).clone(), *d)), u)
            }
            _ => continue,
        };
        let mut any_grow = false;
        let mut valid = true;
        for b in branches {
            match classify_grow_set_branch(checker, var, dom.as_ref().map(|(d, _)| d), cur_shapes, b) {
                Some(grew) => any_grow |= grew,
                None => {
                    valid = false;
                    break;
                }
            }
        }
        if !valid || !any_grow {
            continue;
        }
        let slots = dom.as_ref().map_or(1, |(_, d)| *d);
        let Some(max_potential) = slots.checked_mul(univ) else { continue };
        out.push(GrowSetComponent { var, dom, max_potential });
    }
    out
}

/// Returns `None` if `branch` may shrink/replace `var`, `Some(false)` if unchanged or unguarded grow,
/// `Some(true)` if strictly grows by adding an element guarded by `e \notin slot`.
fn classify_grow_set_branch(
    checker: &TotalityChecker<'_>,
    var: usize,
    dom: Option<&Shape>,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> Option<bool> {
    match branch.updates[var].as_ref()? {
        VarUpdate::Unchanged => Some(false),
        VarUpdate::Other => None,
        VarUpdate::Expr(rhs) => classify_grow_set_rhs(checker, var, dom, cur_shapes, branch, rhs),
    }
}

fn classify_grow_set_rhs(
    checker: &TotalityChecker<'_>,
    var: usize,
    dom: Option<&Shape>,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
    rhs: &Expr,
) -> Option<bool> {
    let rhs = unwrap_branch_if(checker, &branch.guards, rhs);
    if let ExprKind::If { then, els, .. } = &*rhs.kind {
        let a = classify_grow_set_rhs(checker, var, dom, cur_shapes, branch, then)?;
        let b = classify_grow_set_rhs(checker, var, dom, cur_shapes, branch, els)?;
        return Some(a && b);
    }
    let var_expr = Expr::new(ExprKind::Var(VarId(var as u32)), rhs.span);
    if expr_alpha_eq(rhs, false, &var_expr, false) {
        return Some(false);
    }
    let Some(dom_shape) = dom else {
        return classify_grow_slot_rhs(checker, rhs, &var_expr, false, true, branch);
    };
    let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
    if !expr_alpha_eq(base, false, &var_expr, false) || updates.len() != 1 {
        return None;
    }
    let (path, urhs) = &updates[0];
    let [ExceptKey::Index(ixs)] = path.as_slice() else { return None };
    let [key] = ixs.as_slice() else { return None };
    let slot = Expr::new(ExprKind::FnApp { func: var_expr, args: vec![key.clone()] }, rhs.span);
    let guaranteed = key_in_exact_dom(checker, key, cur_shapes, branch, dom_shape);
    classify_grow_slot_rhs(checker, urhs, &slot, true, guaranteed, branch)
}

fn classify_grow_slot_rhs(
    checker: &TotalityChecker<'_>,
    rhs: &Expr,
    slot: &Expr,
    allow_at: bool,
    guaranteed_slot: bool,
    branch: &ActionBranch,
) -> Option<bool> {
    let rhs = unwrap_branch_if(checker, &branch.guards, rhs);
    if (allow_at && matches!(&*rhs.kind, ExprKind::At)) || expr_alpha_eq(rhs, false, slot, false) {
        return Some(false);
    }
    if let ExprKind::If { then, els, .. } = &*rhs.kind {
        let a = classify_grow_slot_rhs(checker, then, slot, allow_at, guaranteed_slot, branch)?;
        let b = classify_grow_slot_rhs(checker, els, slot, allow_at, guaranteed_slot, branch)?;
        return Some(a && b);
    }
    let added = extract_cup_added(rhs, slot, allow_at)?;
    let strict = guaranteed_slot && extract_singleton_elem(added).is_some_and(|e| guards_prove_not_in(&branch.guards, e, slot));
    Some(strict)
}

pub(super) fn eval_grow_strict_on_branch(
    checker: &TotalityChecker<'_>,
    gc: &GrowSetComponent,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> bool {
    classify_grow_set_branch(checker, gc.var, gc.dom.as_ref().map(|(d, _)| d), cur_shapes, branch) == Some(true)
}

fn extract_cup_added<'a>(rhs: &'a Expr, slot: &Expr, allow_at: bool) -> Option<&'a Expr> {
    let is_slot = |e: &Expr| (allow_at && matches!(&*e.kind, ExprKind::At)) || expr_alpha_eq(e, false, slot, false);
    let ExprKind::Builtin { op: B::Cup, args } = &*rhs.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    if is_slot(a) {
        Some(b)
    } else if is_slot(b) {
        Some(a)
    } else {
        None
    }
}

fn extract_singleton_elem(e: &Expr) -> Option<&Expr> {
    let ExprKind::SetEnum(es) = &*e.kind else { return None };
    let [x] = es.as_slice() else { return None };
    Some(x)
}

// ---- Shrinking / coupled finite-subset components ----

fn init_set_card_bound(init_shape: &Shape, has_dom: bool, field: Option<&str>, elem: &Shape, checker: &TotalityChecker<'_>) -> Option<u32> {
    let init_set = match (init_shape, has_dom, field) {
        (Shape::Set { finite: true, max_card, .. }, false, None) => *max_card,
        (Shape::Func { range, .. }, true, None) => match &**range {
            Shape::Set { finite: true, max_card, .. } => *max_card,
            _ => None,
        },
        (Shape::Func { range, .. }, true, Some(f)) => match &**range {
            Shape::Record(fs) => match fs.get(f) {
                Some(Shape::Set { finite: true, max_card, .. }) => *max_card,
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    init_set
        .filter(|&c| c <= MAX_UNIV_SIZE)
        .or_else(|| shape_universe_size(elem, checker.groups).filter(|u| (1..=MAX_UNIV_SIZE).contains(u)))
}

pub(super) fn find_shrink_set_components(
    checker: &TotalityChecker<'_>,
    init_shapes: &[Shape],
    cur_shapes: &[Shape],
    branches: &[ActionBranch],
    dag_comps: &[DagComponent],
    grow_comps: &[GrowSetComponent],
) -> Vec<ShrinkSetComponent> {
    let mut candidates: Vec<ShrinkSetComponent> = Vec::new();
    for var in 0..checker.program.vars.len() {
        // Do not double-count a variable already tracked as a GrowSet component.
        if grow_comps.iter().any(|g| g.var == var) {
            continue;
        }
        match &cur_shapes[var] {
            Shape::Set { elem, finite: true, .. } => {
                let Some(card) = init_set_card_bound(&init_shapes[var], false, None, elem, checker) else {
                    continue;
                };
                candidates.push(ShrinkSetComponent { var, dom: None, field: None, pure: false, max_potential: card });
            }
            Shape::Func { dom, exact_dom: true, range, max_dom: Some(d) } if *d >= 1 && *d <= MAX_DOM_SIZE => match &**range {
                Shape::Set { elem, finite: true, .. } => {
                    let Some(card) = init_set_card_bound(&init_shapes[var], true, None, elem, checker) else {
                        continue;
                    };
                    let Some(max_potential) = d.checked_mul(card) else { continue };
                    candidates.push(ShrinkSetComponent { var, dom: Some(((**dom).clone(), *d)), field: None, pure: false, max_potential });
                }
                Shape::Record(fs) => {
                    for (fname, fshape) in fs.iter() {
                        let Shape::Set { elem, finite: true, .. } = fshape else { continue };
                        let Some(card) = init_set_card_bound(&init_shapes[var], true, Some(fname), elem, checker) else {
                            continue;
                        };
                        let Some(max_potential) = d.checked_mul(card) else { continue };
                        candidates.push(ShrinkSetComponent {
                            var,
                            dom: Some(((**dom).clone(), *d)),
                            field: Some(fname.clone()),
                            pure: false,
                            max_potential,
                        });
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    // Pass 1: pure-shrinking components (zero `GrowOne` branches).
    let mut pure_comps: Vec<ShrinkSetComponent> = Vec::new();
    let mut coupled_cands: Vec<ShrinkSetComponent> = Vec::new();
    for mut cand in candidates {
        let mut any_strict = false;
        let mut any_grow = false;
        let mut valid = true;
        for b in branches {
            match eval_shrink_on_branch(checker, &cand, cur_shapes, b) {
                ShrinkEffect::Unchanged | ShrinkEffect::Shrink { strict: false } => {}
                ShrinkEffect::Shrink { strict: true } => any_strict = true,
                ShrinkEffect::GrowOne => any_grow = true,
                ShrinkEffect::Invalid => {
                    valid = false;
                    break;
                }
            }
        }
        if !valid || !any_strict {
            continue;
        }
        if !any_grow {
            cand.pure = true;
            pure_comps.push(cand);
        } else {
            coupled_cands.push(cand);
        }
    }

    // Pass 2: coupled-shrinking components whose every `GrowOne` is strictly offset
    // by a `GrowSet`, `Dag`, or Pass-1 pure-shrinking `ShrinkSet` component.
    let mut out = pure_comps.clone();
    for cand in coupled_cands {
        let mut valid = true;
        for b in branches {
            if matches!(eval_shrink_on_branch(checker, &cand, cur_shapes, b), ShrinkEffect::GrowOne) {
                let offset = grow_comps.iter().any(|gc| eval_grow_strict_on_branch(checker, gc, cur_shapes, b))
                    || dag_comps.iter().any(|dc| eval_dag_strict_on_branch(checker, dc, cur_shapes, b))
                    || pure_comps
                        .iter()
                        .any(|pc| matches!(eval_shrink_on_branch(checker, pc, cur_shapes, b), ShrinkEffect::Shrink { strict: true }));
                if !offset {
                    valid = false;
                    break;
                }
            }
        }
        if valid {
            out.push(cand);
        }
    }
    out
}

pub(super) fn eval_shrink_on_branch(
    checker: &TotalityChecker<'_>,
    sc: &ShrinkSetComponent,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> ShrinkEffect {
    let Some(upd) = branch.updates[sc.var].as_ref() else {
        return ShrinkEffect::Invalid;
    };
    match upd {
        VarUpdate::Unchanged => ShrinkEffect::Unchanged,
        VarUpdate::Other => ShrinkEffect::Invalid,
        VarUpdate::Expr(rhs) => eval_shrink_rhs(checker, sc, cur_shapes, branch, rhs),
    }
}

fn eval_shrink_rhs(
    checker: &TotalityChecker<'_>,
    sc: &ShrinkSetComponent,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
    rhs: &Expr,
) -> ShrinkEffect {
    let rhs = unwrap_branch_if(checker, &branch.guards, rhs);
    let var_expr = Expr::new(ExprKind::Var(VarId(sc.var as u32)), rhs.span);
    if expr_alpha_eq(rhs, false, &var_expr, false) {
        return ShrinkEffect::Unchanged;
    }
    let Some((dom_shape, _)) = &sc.dom else {
        return eval_shrink_slot_rhs(checker, rhs, &var_expr, false, true, branch);
    };
    if let ExprKind::If { then, els, .. } = &*rhs.kind {
        return combine_shrink_effects(
            eval_shrink_rhs(checker, sc, cur_shapes, branch, then),
            eval_shrink_rhs(checker, sc, cur_shapes, branch, els),
        );
    }
    let ExprKind::Except { base, updates } = &*rhs.kind else {
        return ShrinkEffect::Invalid;
    };
    if !expr_alpha_eq(base, false, &var_expr, false) || updates.len() != 1 {
        return ShrinkEffect::Invalid;
    }
    let (path, urhs) = &updates[0];
    match (&sc.field, path.as_slice()) {
        (None, [ExceptKey::Index(ixs)]) => {
            let [key] = ixs.as_slice() else {
                return ShrinkEffect::Invalid;
            };
            let slot = Expr::new(ExprKind::FnApp { func: var_expr, args: vec![key.clone()] }, rhs.span);
            let guaranteed = key_in_exact_dom(checker, key, cur_shapes, branch, dom_shape);
            eval_shrink_slot_rhs(checker, urhs, &slot, true, guaranteed, branch)
        }
        (Some(fname), [ExceptKey::Index(ixs), ExceptKey::Field(f)]) => {
            if f != fname {
                return ShrinkEffect::Unchanged;
            }
            let [key] = ixs.as_slice() else {
                return ShrinkEffect::Invalid;
            };
            let rec = Expr::new(ExprKind::FnApp { func: var_expr, args: vec![key.clone()] }, rhs.span);
            let slot = Expr::new(ExprKind::Field { record: rec, field: fname.clone() }, rhs.span);
            let guaranteed = key_in_exact_dom(checker, key, cur_shapes, branch, dom_shape);
            eval_shrink_slot_rhs(checker, urhs, &slot, true, guaranteed, branch)
        }
        _ => ShrinkEffect::Invalid,
    }
}

fn eval_shrink_slot_rhs(
    checker: &TotalityChecker<'_>,
    rhs: &Expr,
    slot: &Expr,
    allow_at: bool,
    guaranteed_slot: bool,
    branch: &ActionBranch,
) -> ShrinkEffect {
    let is_slot = |e: &Expr| (allow_at && matches!(&*e.kind, ExprKind::At)) || expr_alpha_eq(e, false, slot, false);
    if is_slot(rhs) {
        return ShrinkEffect::Unchanged;
    }
    match &*rhs.kind {
        ExprKind::SetEnum(es) if es.is_empty() => {
            ShrinkEffect::Shrink { strict: guaranteed_slot && guards_prove_nonempty_set(checker, &branch.guards, slot) }
        }
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 && is_slot(&args[0]) => {
            let strict = guaranteed_slot && is_nonempty_subset_of(checker, &args[1], slot, branch);
            ShrinkEffect::Shrink { strict }
        }
        ExprKind::Builtin { op: B::Cup, .. } => {
            if let Some(added) = extract_cup_added(rhs, slot, allow_at) {
                if extract_singleton_elem(added).is_some() {
                    return ShrinkEffect::GrowOne;
                }
            }
            ShrinkEffect::Invalid
        }
        ExprKind::If { cond, then, els } => match eval_branch_bool(checker, &branch.guards, cond) {
            Some(true) => eval_shrink_slot_rhs(checker, then, slot, allow_at, guaranteed_slot, branch),
            Some(false) => eval_shrink_slot_rhs(checker, els, slot, allow_at, guaranteed_slot, branch),
            None => combine_shrink_effects(
                eval_shrink_slot_rhs(checker, then, slot, allow_at, guaranteed_slot, branch),
                eval_shrink_slot_rhs(checker, els, slot, allow_at, guaranteed_slot, branch),
            ),
        },
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
            eval_shrink_slot_rhs(checker, &args[0], slot, allow_at, guaranteed_slot, branch)
        }
        _ => ShrinkEffect::Invalid,
    }
}

fn combine_shrink_effects(a: ShrinkEffect, b: ShrinkEffect) -> ShrinkEffect {
    match (a, b) {
        (ShrinkEffect::Invalid, _) | (_, ShrinkEffect::Invalid) => ShrinkEffect::Invalid,
        (ShrinkEffect::GrowOne, _) | (_, ShrinkEffect::GrowOne) => ShrinkEffect::GrowOne,
        (ShrinkEffect::Shrink { strict: true }, ShrinkEffect::Shrink { strict: true }) => ShrinkEffect::Shrink { strict: true },
        (ShrinkEffect::Unchanged, ShrinkEffect::Unchanged) => ShrinkEffect::Unchanged,
        _ => ShrinkEffect::Shrink { strict: false },
    }
}

/// Extract `(base_set, guaranteed_nonempty)` for a powerset-derived domain `bound_set`
/// so that every `B \in bound_set` satisfies `B \subseteq base_set`, and whenever
/// `guaranteed_nonempty` is true, `B # {}` holds directly from the domain.
///
/// Unifies `(SUBSET S) \ {{}}`, `{B \in SUBSET S : B # {}}`, `{B \in SUBSET S : Cardinality(B) >= 1}`,
/// `kSubset(k, S)` (`k >= 1`), and arbitrary combinations with `SetMinus`, `Cap`, and `SetFilter`.
fn subset_domain_info<'a>(checker: &TotalityChecker<'_>, bound_set: &'a Expr) -> Option<(&'a Expr, bool)> {
    match &*bound_set.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => subset_domain_info(checker, &args[0]),
        ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => Some((&args[0], false)),
        ExprKind::Builtin { op: B::KSubset, args } if args.len() == 2 => {
            Some((&args[1], checker.const_exact_i32(&args[0]).is_some_and(|k| k >= 1)))
        }
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
            let (base, ne) = subset_domain_info(checker, &args[0])?;
            Some((base, ne || set_lit_contains_empty_set(&args[1])))
        }
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
            let a = subset_domain_info(checker, &args[0]);
            let b = subset_domain_info(checker, &args[1]);
            match (a, b) {
                (Some((ba, na)), Some((_, nb))) => Some((ba, na || nb)),
                (Some(res), None) | (None, Some(res)) => Some(res),
                (None, None) => None,
            }
        }
        ExprKind::SetFilter { bound, pred } => {
            let (base, ne) = subset_domain_info(checker, &bound.set)?;
            let pred_ne = match &bound.vars {
                BoundVars::Many(ids) => match ids.as_slice() {
                    [fid] => {
                        let target = Expr::new(ExprKind::Local(*fid), bound_set.span);
                        guard_proves_nonempty_set(checker, pred, true, &target, false, false)
                    }
                    _ => false,
                },
                BoundVars::Tuple(_) => false,
            };
            Some((base, ne || pred_ne))
        }
        _ => None,
    }
}

fn is_nonempty_subset_of(checker: &TotalityChecker<'_>, sub: &Expr, target: &Expr, branch: &ActionBranch) -> bool {
    // Case 1: `{e}` with `e \in target` in guards or `\E e \in target` locals.
    if let Some(elem) = extract_singleton_elem(sub) {
        if branch_proves_in(branch, elem, target) {
            return true;
        }
    }
    // Case 2: local `batch` bound in any subset domain over `S \subseteq target` whose domain
    // or branch guards prove `batch` is non-empty.
    if let ExprKind::Local(l) = &*sub.kind {
        if let Some((_, Some(bound_set), _)) = branch.locals.iter().rev().find(|(id, _, _)| id == l) {
            if let Some((base, domain_nonempty)) = subset_domain_info(checker, bound_set) {
                if is_syntactic_subset_of(base, target) && (domain_nonempty || guards_prove_nonempty_set(checker, &branch.guards, sub)) {
                    return true;
                }
            }
        }
    }
    // Case 3: direct subset with non-empty guard.
    is_syntactic_subset_of(sub, target) && guards_prove_nonempty_set(checker, &branch.guards, sub)
}

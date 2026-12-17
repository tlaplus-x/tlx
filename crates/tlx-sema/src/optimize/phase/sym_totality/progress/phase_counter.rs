//! Phase-indexed interval analysis for bounded integer counters guarded by a
//! finite-literal phase variable (e.g. PlusCal `while loopVariant < K do ...`).
//!
//! Strictly conservative: derived exclusively from `Init` and `Next` (never from
//! checked invariants). For a widened scalar or per-slot function counter `c`
//! paired with a finite-literal phase variable `pc`, computes a sound inductive
//! invariant `\A k \in D : c[k] \in bound[pc[k]]` via forward fixed-point
//! iteration with threshold widening over guard constants.

use std::collections::{BTreeMap, BTreeSet};

use super::super::narrow::{flip_cmp, negate_cmp, restrict_int_interval};
use super::super::shape::*;
use super::super::{CheckEnv, Shape, TotalityChecker};
use super::branches::{eval_branch_bool, unwrap_branch_if, ActionBranch, VarUpdate};
use super::dag::{collect_dag_rhs_lits, extract_finite_lit_domain, narrow_lit_set_from_guards, LitVal};
use super::ProgressBound;
use crate::{builtins::Builtin as B, hir::*};

const MAX_PHASE_ROUNDS: usize = 48;
const WIDEN_PHASE_ROUND: usize = 8;

/// Sound `Init`+`Next`-only inductive mapping `(phase_var, lit) -> [(counter_var, lo, hi)]`
/// recording per-phase scalar integer bounds.
pub(in crate::optimize::phase::sym_totality) type PhaseIntMap = BTreeMap<(VarId, LitVal), Vec<(VarId, i32, i32)>>;

/// Infer sound phase-indexed integer bounds for widened scalar or function
/// counters (`Shape::Int(None)` or `Shape::Func { range: Shape::Int(None) }`).
pub(super) fn infer_phase_counter_bounds(
    checker: &TotalityChecker<'_>,
    init_shapes: &[Shape],
    cur_shapes: &[Shape],
    branches: &[ActionBranch],
    out: &mut [Option<ProgressBound>],
) {
    for c_var in 0..checker.program.vars.len() {
        if out[c_var].is_some() {
            continue;
        }
        let (c_dom, init_lo, init_hi) = match (&init_shapes[c_var], &cur_shapes[c_var]) {
            (Shape::Int(Some((lo, hi))), Shape::Int(None)) => (None, *lo, *hi),
            (Shape::Func { range: r_init, .. }, Shape::Func { dom: c_dom, exact_dom: true, range: r_cur, .. }) => {
                match (&**r_init, &**r_cur) {
                    (Shape::Int(Some((lo, hi))), Shape::Int(None)) => (Some((**c_dom).clone()), *lo, *hi),
                    _ => continue,
                }
            }
            _ => continue,
        };

        for p_var in 0..checker.program.vars.len() {
            if p_var == c_var {
                continue;
            }
            let Some((p_values, init_lits)) = match_phase_var(&c_dom, &init_shapes[p_var], &cur_shapes[p_var]) else {
                continue;
            };
            if let Some((lo, hi, _)) =
                solve_phase_counter(checker, c_var, p_var, c_dom.as_ref(), (init_lo, init_hi), &p_values, &init_lits, cur_shapes, branches)
            {
                out[c_var] =
                    Some(if c_dom.is_some() { ProgressBound::FuncIntUpper { lo, hi } } else { ProgressBound::IntUpper { lo, hi } });
                break;
            }
        }
    }
}

/// Infer sound per-phase scalar integer correlations `(p_var = lit => c_var \in [lo, hi])`
/// from verified `Init` and `Next` shapes alone.
pub(in crate::optimize::phase::sym_totality) fn infer_scalar_phase_bounds(
    checker: &TotalityChecker<'_>,
    init: &Expr,
    next: &Expr,
    cur_shapes: &[Shape],
) -> PhaseIntMap {
    let mut out = PhaseIntMap::new();
    let n = checker.program.vars.len();
    if n < 2 {
        return out;
    }
    let Some(init_shapes) = checker.run_init_fixpoint(init, n) else {
        return out;
    };
    let Some(branches) = super::branches::collect_action_branches(checker, next, cur_shapes) else {
        return out;
    };
    if branches.is_empty() {
        return out;
    }
    for c_var in 0..n {
        let (Shape::Int(Some((init_lo, init_hi))), Shape::Int(Some((cur_lo, cur_hi)))) = (&init_shapes[c_var], &cur_shapes[c_var]) else {
            continue;
        };
        if cur_lo == cur_hi {
            continue;
        }
        for p_var in 0..n {
            if p_var == c_var {
                continue;
            }
            let Some((p_values, init_lits)) = match_phase_var(&None, &init_shapes[p_var], &cur_shapes[p_var]) else {
                continue;
            };
            let Some((_, _, per_phase)) =
                solve_phase_counter(checker, c_var, p_var, None, (*init_lo, *init_hi), &p_values, &init_lits, cur_shapes, &branches)
            else {
                continue;
            };
            for (lit, rng_opt) in per_phase {
                if let Some((lo, hi)) = rng_opt {
                    if lo > *cur_lo || hi < *cur_hi {
                        out.entry((VarId(p_var as u32), lit)).or_default().push((VarId(c_var as u32), lo, hi));
                    }
                }
            }
        }
    }
    out
}

pub(in crate::optimize::phase::sym_totality) fn extract_init_lits(s: &Shape) -> Option<BTreeSet<LitVal>> {
    match s {
        Shape::Bool => Some(BTreeSet::from([LitVal::Bool(false), LitVal::Bool(true)])),
        Shape::Str { groups: 0, unmoved: Some(ss) } if !ss.is_empty() && ss.len() <= 16 => {
            Some(ss.iter().cloned().map(LitVal::Str).collect())
        }
        Shape::Model { groups: 0, unmoved: Some(ms), .. } if !ms.is_empty() && ms.len() <= 16 => {
            Some(ms.iter().cloned().map(LitVal::Model).collect())
        }
        Shape::Int(Some((lo, hi))) if *lo <= *hi && (*hi as i128 - *lo as i128 + 1) <= 16 => Some((*lo..=*hi).map(LitVal::Int).collect()),
        _ => None,
    }
}

fn match_phase_var(c_dom: &Option<Shape>, p_init: &Shape, p_cur: &Shape) -> Option<(BTreeSet<LitVal>, BTreeSet<LitVal>)> {
    match c_dom {
        None => {
            let p_vals = extract_finite_lit_domain(p_cur)?;
            let init_lits = extract_init_lits(p_init)?;
            init_lits.is_subset(&p_vals).then_some((p_vals, init_lits))
        }
        Some(cd) => {
            let Shape::Func { dom: p_dom, exact_dom: true, range: p_range, .. } = p_cur else { return None };
            if !shape_leq(cd, p_dom) {
                return None;
            }
            let p_vals = extract_finite_lit_domain(p_range)?;
            let Shape::Func { range: p_init_range, .. } = p_init else { return None };
            let init_lits = extract_init_lits(p_init_range)?;
            init_lits.is_subset(&p_vals).then_some((p_vals, init_lits))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn solve_phase_counter(
    checker: &TotalityChecker<'_>,
    c_var: usize,
    p_var: usize,
    c_dom: Option<&Shape>,
    init_range: (i32, i32),
    p_values: &BTreeSet<LitVal>,
    init_lits: &BTreeSet<LitVal>,
    cur_shapes: &[Shape],
    branches: &[ActionBranch],
) -> Option<(i32, i32, BTreeMap<LitVal, Option<(i32, i32)>>)> {
    let thresholds = collect_guard_thresholds(checker, c_var, branches);
    let mut bounds: BTreeMap<LitVal, Option<(i32, i32)>> =
        p_values.iter().map(|lv| (lv.clone(), if init_lits.contains(lv) { Some(init_range) } else { None })).collect();

    for round in 0..MAX_PHASE_ROUNDS {
        let mut next = bounds.clone();
        for branch in branches {
            step_branch(checker, c_var, p_var, c_dom, p_values, cur_shapes, branch, &bounds, &mut next)?;
        }
        if round >= WIDEN_PHASE_ROUND {
            for (lv, new_opt) in &mut next {
                if let (Some((o_lo, o_hi)), Some((n_lo, n_hi))) = (bounds[lv], *new_opt) {
                    if n_lo < o_lo || n_hi > o_hi {
                        let w_lo = if n_lo < o_lo { widen_lo_threshold(n_lo, &thresholds)? } else { n_lo };
                        let w_hi = if n_hi > o_hi { widen_hi_threshold(n_hi, &thresholds)? } else { n_hi };
                        *new_opt = Some((w_lo, w_hi));
                    }
                }
            }
        }
        if next == bounds {
            let mut overall: Option<(i32, i32)> = None;
            for r in bounds.values().flatten() {
                overall = Some(match overall {
                    None => *r,
                    Some((lo, hi)) => (lo.min(r.0), hi.max(r.1)),
                });
            }
            return overall.map(|(lo, hi)| (lo, hi, bounds));
        }
        bounds = next;
    }
    None
}

fn widen_hi_threshold(hi: i32, thresholds: &BTreeSet<i32>) -> Option<i32> {
    thresholds.range(hi..).next().copied()
}

fn widen_lo_threshold(lo: i32, thresholds: &BTreeSet<i32>) -> Option<i32> {
    thresholds.range(..=lo).next_back().copied()
}

fn collect_guard_thresholds(checker: &TotalityChecker<'_>, c_var: usize, branches: &[ActionBranch]) -> BTreeSet<i32> {
    fn walk(checker: &TotalityChecker<'_>, c_var: usize, e: &Expr, out: &mut BTreeSet<i32>) {
        match &*e.kind {
            ExprKind::And(es) | ExprKind::Or(es) => {
                for item in es {
                    walk(checker, c_var, item, out);
                }
            }
            ExprKind::Builtin { op: B::Not | B::TLCEval, args } if args.len() == 1 => walk(checker, c_var, &args[0], out),
            ExprKind::Builtin { op: B::Lt | B::Le | B::Gt | B::Ge | B::Eq | B::Neq, args } if args.len() == 2 => {
                let k = if mentions_var_slot(&args[0], c_var) {
                    checker.const_exact_i32(&args[1])
                } else if mentions_var_slot(&args[1], c_var) {
                    checker.const_exact_i32(&args[0])
                } else {
                    None
                };
                if let Some(v) = k {
                    out.insert(v);
                    if let Some(m1) = v.checked_sub(1) {
                        out.insert(m1);
                    }
                    if let Some(p1) = v.checked_add(1) {
                        out.insert(p1);
                    }
                }
            }
            _ => {}
        }
    }
    let mut out = BTreeSet::new();
    for b in branches {
        for g in &b.guards {
            walk(checker, c_var, g, &mut out);
        }
    }
    out
}

fn mentions_var_slot(e: &Expr, var: usize) -> bool {
    match &*e.kind {
        ExprKind::Var(v) => v.idx() == var,
        ExprKind::FnApp { func, args } if args.len() == 1 => matches!(&*func.kind, ExprKind::Var(v) if v.idx() == var),
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => mentions_var_slot(&args[0], var),
        _ => false,
    }
}

enum SlotUpd<'a> {
    Unchanged,
    SingleKey { key: Expr, rhs: &'a Expr },
}

fn classify_func_update<'a>(
    checker: &TotalityChecker<'_>,
    var: usize,
    upd: Option<&'a VarUpdate>,
    c_dom: &Shape,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> Option<SlotUpd<'a>> {
    match upd? {
        VarUpdate::Unchanged => Some(SlotUpd::Unchanged),
        VarUpdate::Other => None,
        VarUpdate::Expr(raw) => {
            let rhs = unwrap_branch_if(checker, &branch.guards, raw);
            if matches!(&*rhs.kind, ExprKind::Var(v) if v.idx() == var) {
                return Some(SlotUpd::Unchanged);
            }
            let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
            if !matches!(&*base.kind, ExprKind::Var(v) if v.idx() == var) || updates.len() != 1 {
                return None;
            }
            let (path, urhs) = &updates[0];
            let [ExceptKey::Index(ixs)] = path.as_slice() else { return None };
            let [key] = ixs.as_slice() else { return None };
            let key_shape = infer_key_shape(checker, key, cur_shapes, branch);
            if disjoint_shapes(&key_shape, c_dom) {
                return Some(SlotUpd::Unchanged);
            }
            Some(SlotUpd::SingleKey { key: key.clone(), rhs: urhs })
        }
    }
}

fn infer_key_shape(checker: &TotalityChecker<'_>, key: &Expr, cur_shapes: &[Shape], branch: &ActionBranch) -> Shape {
    let mut env = CheckEnv::default();
    for (id, _, sh) in &branch.locals {
        env.bind_local(*id, sh.clone(), None);
    }
    let mut steps = 2000;
    checker.infer_expr(key, false, cur_shapes, &env, &mut steps)
}

#[allow(clippy::too_many_arguments)]
fn step_branch(
    checker: &TotalityChecker<'_>,
    c_var: usize,
    p_var: usize,
    c_dom: Option<&Shape>,
    p_values: &BTreeSet<LitVal>,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
    bounds: &BTreeMap<LitVal, Option<(i32, i32)>>,
    next: &mut BTreeMap<LitVal, Option<(i32, i32)>>,
) -> Option<()> {
    let span = Span::default();
    let c_expr = Expr::new(ExprKind::Var(VarId(c_var as u32)), span);
    let p_expr = Expr::new(ExprKind::Var(VarId(p_var as u32)), span);

    let Some(cd) = c_dom else {
        let c_upd = branch.updates[c_var].as_ref()?;
        let p_upd = branch.updates[p_var].as_ref()?;
        if matches!(c_upd, VarUpdate::Unchanged) && matches!(p_upd, VarUpdate::Unchanged) {
            return Some(());
        }
        if matches!(c_upd, VarUpdate::Other) || matches!(p_upd, VarUpdate::Other) {
            return None;
        }
        let c_rhs = match c_upd {
            VarUpdate::Unchanged => None,
            VarUpdate::Expr(e) => Some(unwrap_branch_if(checker, &branch.guards, e)),
            VarUpdate::Other => return None,
        };
        let p_rhs = match p_upd {
            VarUpdate::Unchanged => None,
            VarUpdate::Expr(e) => Some(unwrap_branch_if(checker, &branch.guards, e)),
            VarUpdate::Other => return None,
        };
        return apply_slot_transition(checker, &c_expr, &p_expr, c_rhs, p_rhs, false, p_values, &branch.guards, bounds, next);
    };

    let c_slot_upd = classify_func_update(checker, c_var, branch.updates[c_var].as_ref(), cd, cur_shapes, branch)?;
    let p_slot_upd = classify_func_update(checker, p_var, branch.updates[p_var].as_ref(), cd, cur_shapes, branch)?;
    match (c_slot_upd, p_slot_upd) {
        (SlotUpd::Unchanged, SlotUpd::Unchanged) => Some(()),
        (SlotUpd::SingleKey { key: ck, rhs: crhs }, SlotUpd::SingleKey { key: pk, rhs: prhs }) => {
            if expr_alpha_eq(&ck, false, &pk, false) {
                let c_slot = Expr::new(ExprKind::FnApp { func: c_expr, args: vec![ck.clone()] }, span);
                let p_slot = Expr::new(ExprKind::FnApp { func: p_expr, args: vec![pk] }, span);
                apply_slot_transition(checker, &c_slot, &p_slot, Some(crhs), Some(prhs), true, p_values, &branch.guards, bounds, next)
            } else {
                // Only simulate independently when the two keys are statically disjoint;
                // if `ck` and `pk` could alias at runtime, fail closed instead of missing
                // the simultaneous `(c'[k], p'[k])` joint transition.
                let ck_shape = infer_key_shape(checker, &ck, cur_shapes, branch);
                let pk_shape = infer_key_shape(checker, &pk, cur_shapes, branch);
                if !disjoint_shapes(&ck_shape, &pk_shape) {
                    return None;
                }
                let c_slot1 = Expr::new(ExprKind::FnApp { func: c_expr.clone(), args: vec![ck.clone()] }, span);
                let p_slot1 = Expr::new(ExprKind::FnApp { func: p_expr.clone(), args: vec![ck] }, span);
                apply_slot_transition(checker, &c_slot1, &p_slot1, Some(crhs), None, true, p_values, &branch.guards, bounds, next)?;
                let c_slot2 = Expr::new(ExprKind::FnApp { func: c_expr, args: vec![pk.clone()] }, span);
                let p_slot2 = Expr::new(ExprKind::FnApp { func: p_expr, args: vec![pk] }, span);
                apply_slot_transition(checker, &c_slot2, &p_slot2, None, Some(prhs), true, p_values, &branch.guards, bounds, next)
            }
        }
        (SlotUpd::SingleKey { key: ck, rhs: crhs }, SlotUpd::Unchanged) => {
            let c_slot = Expr::new(ExprKind::FnApp { func: c_expr, args: vec![ck.clone()] }, span);
            let p_slot = Expr::new(ExprKind::FnApp { func: p_expr, args: vec![ck] }, span);
            apply_slot_transition(checker, &c_slot, &p_slot, Some(crhs), None, true, p_values, &branch.guards, bounds, next)
        }
        (SlotUpd::Unchanged, SlotUpd::SingleKey { key: pk, rhs: prhs }) => {
            let c_slot = Expr::new(ExprKind::FnApp { func: c_expr, args: vec![pk.clone()] }, span);
            let p_slot = Expr::new(ExprKind::FnApp { func: p_expr, args: vec![pk] }, span);
            apply_slot_transition(checker, &c_slot, &p_slot, None, Some(prhs), true, p_values, &branch.guards, bounds, next)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_slot_transition(
    checker: &TotalityChecker<'_>,
    c_place: &Expr,
    p_place: &Expr,
    c_rhs: Option<&Expr>,
    p_rhs: Option<&Expr>,
    allow_at: bool,
    p_values: &BTreeSet<LitVal>,
    guards: &[Expr],
    bounds: &BTreeMap<LitVal, Option<(i32, i32)>>,
    next: &mut BTreeMap<LitVal, Option<(i32, i32)>>,
) -> Option<()> {
    let pre_phases = narrow_lit_set_from_guards(checker, p_place, p_values, guards);
    let mut pre_range: Option<(i32, i32)> = None;
    for ph in &pre_phases {
        if let Some(r) = bounds.get(ph).copied().flatten() {
            pre_range = Some(match pre_range {
                None => r,
                Some((lo, hi)) => (lo.min(r.0), hi.max(r.1)),
            });
        }
    }
    let Some(pre) = pre_range else {
        return Some(());
    };
    let Some(narrowed) = narrow_int_from_guards(checker, c_place, pre, guards) else {
        return Some(());
    };
    let post_range = match c_rhs {
        None => narrowed,
        Some(rhs) => eval_counter_rhs(checker, guards, c_place, rhs, narrowed, allow_at)?,
    };
    let post_phases = match p_rhs {
        None => pre_phases,
        Some(rhs) => {
            let mut post = BTreeSet::new();
            let mut may_unch = false;
            if collect_dag_rhs_lits(checker, guards, rhs, p_place, allow_at, &mut post, &mut may_unch) {
                if may_unch {
                    post.extend(pre_phases);
                }
                post
            } else if let Some(affine) = eval_int_phase_rhs(checker, p_place, rhs, &pre_phases, allow_at) {
                affine
            } else {
                return None;
            }
        }
    };
    for ph in post_phases {
        if !p_values.contains(&ph) {
            return None;
        }
        let slot = next.entry(ph).or_insert(None);
        *slot = Some(match *slot {
            None => post_range,
            Some((lo, hi)) => (lo.min(post_range.0), hi.max(post_range.1)),
        });
    }
    Some(())
}

fn eval_int_phase_rhs(
    checker: &TotalityChecker<'_>,
    p_place: &Expr,
    rhs: &Expr,
    pre_phases: &BTreeSet<LitVal>,
    allow_at: bool,
) -> Option<BTreeSet<LitVal>> {
    let is_self = |e: &Expr| (allow_at && matches!(&*e.kind, ExprKind::At)) || expr_alpha_eq(e, false, p_place, false);
    let delta = match &*rhs.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
            return eval_int_phase_rhs(checker, p_place, &args[0], pre_phases, allow_at);
        }
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => {
            if is_self(&args[0]) {
                checker.const_exact_i32(&args[1])?
            } else if is_self(&args[1]) {
                checker.const_exact_i32(&args[0])?
            } else {
                return None;
            }
        }
        ExprKind::Builtin { op: B::Minus, args } if args.len() == 2 && is_self(&args[0]) => {
            checker.const_exact_i32(&args[1])?.checked_neg()?
        }
        _ => return None,
    };
    let mut out = BTreeSet::new();
    for ph in pre_phases {
        let LitVal::Int(k) = ph else { return None };
        out.insert(LitVal::Int(k.checked_add(delta)?));
    }
    Some(out)
}

fn narrow_int_from_guards(checker: &TotalityChecker<'_>, place: &Expr, range: (i32, i32), guards: &[Expr]) -> Option<(i32, i32)> {
    let mut cur = range;
    for g in guards {
        cur = narrow_int_from_expr(checker, place, g, true, cur)?;
    }
    Some(cur)
}

fn narrow_int_from_expr(checker: &TotalityChecker<'_>, place: &Expr, g: &Expr, positive: bool, mut cur: (i32, i32)) -> Option<(i32, i32)> {
    match &*g.kind {
        ExprKind::And(es) if positive => {
            for item in es {
                cur = narrow_int_from_expr(checker, place, item, true, cur)?;
            }
            Some(cur)
        }
        ExprKind::Or(es) if !positive => {
            for item in es {
                cur = narrow_int_from_expr(checker, place, item, false, cur)?;
            }
            Some(cur)
        }
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => narrow_int_from_expr(checker, place, &args[0], positive, cur),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => narrow_int_from_expr(checker, place, &args[0], !positive, cur),
        ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge | B::Eq | B::Neq), args } if args.len() == 2 => {
            let eff_op = if positive { *op } else { negate_cmp(*op) };
            let (rel, k) = if expr_alpha_eq(&args[0], false, place, false) {
                let Some(k) = checker.const_exact_i32(&args[1]) else { return Some(cur) };
                (eff_op, k)
            } else if expr_alpha_eq(&args[1], false, place, false) {
                let Some(k) = checker.const_exact_i32(&args[0]) else { return Some(cur) };
                (flip_cmp(eff_op), k)
            } else {
                return Some(cur);
            };
            restrict_int_interval(cur, rel, k)
        }
        _ => Some(cur),
    }
}

fn eval_counter_rhs(
    checker: &TotalityChecker<'_>,
    guards: &[Expr],
    place: &Expr,
    rhs: &Expr,
    pre: (i32, i32),
    allow_at: bool,
) -> Option<(i32, i32)> {
    let is_self = |e: &Expr| (allow_at && matches!(&*e.kind, ExprKind::At)) || expr_alpha_eq(e, false, place, false);
    if is_self(rhs) {
        return Some(pre);
    }
    if let Some(k) = checker.const_exact_i32(rhs) {
        return Some((k, k));
    }
    match &*rhs.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => eval_counter_rhs(checker, guards, place, &args[0], pre, allow_at),
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => {
            let delta = if is_self(&args[0]) {
                checker.const_exact_i32(&args[1])?
            } else if is_self(&args[1]) {
                checker.const_exact_i32(&args[0])?
            } else {
                return None;
            };
            arith_add(pre, (delta, delta))
        }
        ExprKind::Builtin { op: B::Minus, args } if args.len() == 2 && is_self(&args[0]) => {
            let delta = checker.const_exact_i32(&args[1])?;
            arith_sub(pre, (delta, delta))
        }
        ExprKind::If { cond, then, els } => match eval_branch_bool(checker, guards, cond) {
            Some(true) => eval_counter_rhs(checker, guards, place, then, pre, allow_at),
            Some(false) => eval_counter_rhs(checker, guards, place, els, pre, allow_at),
            None => {
                let a = eval_counter_rhs(checker, guards, place, then, pre, allow_at)?;
                let b = eval_counter_rhs(checker, guards, place, els, pre, allow_at)?;
                Some((a.0.min(b.0), a.1.max(b.1)))
            }
        },
        _ => None,
    }
}

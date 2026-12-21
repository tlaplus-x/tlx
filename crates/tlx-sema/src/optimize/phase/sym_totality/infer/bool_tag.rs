//! Inductive boolean-field record correlation analysis (`Init` + `Next` only).
//!
//! For any scalar record variable `v` or fixed-domain record-valued function
//! variable `v[k]` containing a `BOOLEAN` tag field `f` and another field with
//! a `Shape::Union` or widened `Shape::Int(None)`, computes sound polarized
//! record shapes `(when_false, when_true)` such that in every reachable state:
//!   `r.f = FALSE => r \in when_false` and `r.f = TRUE => r \in when_true`.
//!
//! Strictly conservative: derived solely from `Init` and `Next` (never from
//! checked invariants) and fails closed on any unrecognized assignment shape.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::super::progress::branches::{collect_action_branches, unwrap_branch_if, ActionBranch, VarUpdate};
use super::super::shape::*;
use super::super::{CheckEnv, Shape, TotalityChecker};
use crate::{builtins::Builtin as B, hir::*};

/// Map `(var, bool_tag_field) -> (shape_when_false, shape_when_true)`.
pub(in crate::optimize::phase::sym_totality) type BoolTagMap = BTreeMap<(VarId, Arc<str>), (Shape, Shape)>;

const MAX_TAG_ROUNDS: usize = 16;

/// Infer sound boolean-tag record correlations across all candidate `(var, field)`
/// pairs from `Init`, `Next`, and the converged `cur_shapes`.
pub(super) fn infer_bool_tag_shapes(checker: &TotalityChecker<'_>, init: &Expr, next: &Expr, cur_shapes: &[Shape]) -> BoolTagMap {
    let mut out = BoolTagMap::new();
    let mut candidates: Vec<(usize, bool, Arc<str>, Shape)> = Vec::new();
    for (vi, sh) in cur_shapes.iter().enumerate() {
        let (is_func, rec_fields, full_rec) = match sh {
            Shape::Record(fs) => (false, fs, sh.clone()),
            Shape::Func { exact_dom: true, range, .. } => match &**range {
                Shape::Record(fs) => (true, fs, (**range).clone()),
                _ => continue,
            },
            _ => continue,
        };
        if !rec_fields.values().any(|s| matches!(s, Shape::Union(_) | Shape::Int(None))) {
            continue;
        }
        for (fname, fshape) in rec_fields.iter() {
            if matches!(fshape, Shape::Bool) {
                candidates.push((vi, is_func, fname.clone(), full_rec.clone()));
            }
        }
    }
    if candidates.is_empty() {
        return out;
    }
    let Some(branches) = collect_action_branches(checker, next, cur_shapes) else {
        return out;
    };
    if branches.is_empty() {
        return out;
    }
    for (vi, is_func, tag, full_rec) in candidates {
        if let Some((wf, wt)) = solve_bool_tag(checker, vi, is_func, &tag, &full_rec, init, &branches, cur_shapes) {
            if wf != full_rec || wt != full_rec {
                out.insert((VarId(vi as u32), tag), (wf, wt));
            }
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn solve_bool_tag(
    checker: &TotalityChecker<'_>,
    var: usize,
    is_func: bool,
    tag: &str,
    full_rec: &Shape,
    init: &Expr,
    branches: &[ActionBranch],
    cur_shapes: &[Shape],
) -> Option<(Shape, Shape)> {
    let mut pair = (Shape::Bottom, Shape::Bottom);
    let mut saw_init = false;
    if !seed_from_init(checker, init, var, is_func, tag, cur_shapes, &CheckEnv::default(), &mut pair, &mut saw_init) || !saw_init {
        return None;
    }
    if pair.0 == *full_rec && pair.1 == *full_rec {
        return None;
    }
    for _ in 0..MAX_TAG_ROUNDS {
        let mut next = pair.clone();
        for b in branches {
            step_tag_branch(checker, var, is_func, tag, cur_shapes, b, &pair, &mut next)?;
        }
        next.0 = cap_shape(next.0);
        next.1 = cap_shape(next.1);
        if next == pair {
            return Some(pair);
        }
        if next.0 == *full_rec && next.1 == *full_rec {
            return None;
        }
        pair = next;
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn seed_from_init(
    checker: &TotalityChecker<'_>,
    e: &Expr,
    var: usize,
    is_func: bool,
    tag: &str,
    cur_shapes: &[Shape],
    env: &CheckEnv,
    out: &mut (Shape, Shape),
    saw: &mut bool,
) -> bool {
    let _scope = checker.inference_work.enter(super::super::MAX_STEPS);
    if !checker.inference_work.step() {
        return false;
    }
    match &*e.kind {
        ExprKind::And(es) => es.iter().all(|x| seed_from_init(checker, x, var, is_func, tag, cur_shapes, env, out, saw)),
        ExprKind::Or(es) => {
            if es.is_empty() {
                return false;
            }
            for x in es {
                let mut branch_saw = false;
                if !seed_from_init(checker, x, var, is_func, tag, cur_shapes, env, out, &mut branch_saw) || !branch_saw {
                    return false;
                }
            }
            *saw = true;
            true
        }
        ExprKind::If { cond: _, then, els } => {
            let mut t_saw = false;
            let mut e_saw = false;
            if !seed_from_init(checker, then, var, is_func, tag, cur_shapes, env, out, &mut t_saw)
                || !seed_from_init(checker, els, var, is_func, tag, cur_shapes, env, out, &mut e_saw)
                || !t_saw
                || !e_saw
            {
                return false;
            }
            *saw = true;
            true
        }
        ExprKind::Case { .. } => false,
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => {
            let mut local_env = env.clone();
            let mut steps = 2000;
            for b in bounds {
                let elem = checker.infer_set_elem(&b.set, false, cur_shapes, &local_env, &mut steps);
                if checker.bind_bound_vars_checked(&b.vars, &b.set, elem, false, &mut local_env).is_none() {
                    return false;
                }
            }
            seed_from_init(checker, body, var, is_func, tag, cur_shapes, &local_env, out, saw)
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            let rhs = if target_var(&args[0], false) == Some(VarId(var as u32)) {
                &args[1]
            } else if target_var(&args[1], false) == Some(VarId(var as u32)) {
                &args[0]
            } else {
                return true;
            };
            *saw = true;
            seed_init_eq_rhs(checker, rhs, is_func, tag, cur_shapes, env, out)
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            if target_var(&args[0], false) != Some(VarId(var as u32)) {
                return true;
            }
            *saw = true;
            seed_init_in_set(checker, &args[1], is_func, tag, cur_shapes, env, out)
        }
        ExprKind::Builtin { op: B::SubsetEq, args } if args.len() == 2 => target_var(&args[0], false) != Some(VarId(var as u32)),
        _ => true,
    }
}

fn seed_init_eq_rhs(
    checker: &TotalityChecker<'_>,
    rhs: &Expr,
    is_func: bool,
    tag: &str,
    cur_shapes: &[Shape],
    env: &CheckEnv,
    out: &mut (Shape, Shape),
) -> bool {
    let body = if is_func {
        let ExprKind::FnConstruct { bounds, body } = &*rhs.kind else { return false };
        let mut local_env = env.clone();
        let mut steps = 2000;
        for b in bounds {
            let elem = checker.infer_set_elem(&b.set, false, cur_shapes, &local_env, &mut steps);
            if checker.bind_bound_vars_checked(&b.vars, &b.set, elem, false, &mut local_env).is_none() {
                return false;
            }
        }
        return seed_init_record_expr(checker, body, tag, cur_shapes, &local_env, out);
    } else {
        rhs
    };
    seed_init_record_expr(checker, body, tag, cur_shapes, env, out)
}

fn seed_init_record_expr(
    checker: &TotalityChecker<'_>,
    e: &Expr,
    tag: &str,
    cur_shapes: &[Shape],
    env: &CheckEnv,
    out: &mut (Shape, Shape),
) -> bool {
    let ExprKind::Record(fs) = &*e.kind else { return false };
    let mut steps = 2000;
    let rec = checker.infer_expr(e, false, cur_shapes, env, &mut steps);
    if checker.inference_work.exceeded() {
        return false;
    }
    let pol = fs.iter().find(|(n, _)| n.as_ref() == tag).map(|(_, v)| bool_expr_pol(v));
    merge_pol_shape(out, &rec, pol.unwrap_or((true, true)));
    true
}

fn seed_init_in_set(
    checker: &TotalityChecker<'_>,
    set: &Expr,
    is_func: bool,
    tag: &str,
    cur_shapes: &[Shape],
    env: &CheckEnv,
    out: &mut (Shape, Shape),
) -> bool {
    let rec_set = if is_func {
        let ExprKind::FnSet { range, .. } = &*set.kind else { return false };
        range
    } else {
        set
    };
    let ExprKind::RecordSet(fs) = &*rec_set.kind else { return false };
    let mut steps = 2000;
    let rec = checker.infer_set_elem(rec_set, false, cur_shapes, env, &mut steps);
    if checker.inference_work.exceeded() {
        return false;
    }
    let pol = fs.iter().find(|(n, _)| n.as_ref() == tag).map(|(_, v)| bool_set_pol(v));
    merge_pol_shape(out, &rec, pol.unwrap_or((true, true)));
    true
}

fn bool_expr_pol(e: &Expr) -> (bool, bool) {
    match &*e.kind {
        ExprKind::Bool(false) => (true, false),
        ExprKind::Bool(true) => (false, true),
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => bool_expr_pol(&args[0]),
        _ => (true, true),
    }
}

fn bool_set_pol(set: &Expr) -> (bool, bool) {
    match &*set.kind {
        ExprKind::SetEnum(es) if !es.is_empty() => {
            let mut f = false;
            let mut t = false;
            for item in es {
                let (bf, bt) = bool_expr_pol(item);
                f |= bf;
                t |= bt;
            }
            (f, t)
        }
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => bool_set_pol(&args[0]),
        _ => (true, true),
    }
}

fn merge_pol_shape(out: &mut (Shape, Shape), shape: &Shape, (can_f, can_t): (bool, bool)) {
    if can_f {
        out.0 = join_shape(&out.0, shape);
    }
    if can_t {
        out.1 = join_shape(&out.1, shape);
    }
}

#[allow(clippy::too_many_arguments)]
fn step_tag_branch(
    checker: &TotalityChecker<'_>,
    var: usize,
    is_func: bool,
    tag: &str,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
    cur_pair: &(Shape, Shape),
    next_pair: &mut (Shape, Shape),
) -> Option<()> {
    let _scope = checker.inference_work.enter(super::super::MAX_STEPS);
    let upd = branch.updates[var].as_ref()?;
    let VarUpdate::Expr(raw) = upd else {
        return matches!(upd, VarUpdate::Unchanged).then_some(());
    };
    let mut env = CheckEnv::default();
    for (id, _, sh) in &branch.locals {
        env.bind_local(*id, sh.clone(), None);
    }
    let rhs = unwrap_branch_if(checker, &branch.guards, raw);
    let span = rhs.span;
    let var_expr = Expr::new(ExprKind::Var(VarId(var as u32)), span);
    if expr_alpha_eq(rhs, false, &var_expr, false) {
        return Some(());
    }
    if !is_func {
        let pol = guards_tag_pol(&var_expr, tag, &branch.guards);
        let prod = eval_rec_expr(checker, rhs, &var_expr, false, tag, cur_shapes, &env, pol, cur_pair)?;
        next_pair.0 = join_shape(&next_pair.0, &prod.0);
        next_pair.1 = join_shape(&next_pair.1, &prod.1);
        return Some(());
    }
    step_func_update(checker, &var_expr, rhs, tag, cur_shapes, &env, &branch.guards, cur_pair, next_pair)
}

#[allow(clippy::too_many_arguments)]
fn step_func_update(
    checker: &TotalityChecker<'_>,
    var_expr: &Expr,
    rhs: &Expr,
    tag: &str,
    cur_shapes: &[Shape],
    env: &CheckEnv,
    guards: &[Expr],
    cur_pair: &(Shape, Shape),
    next_pair: &mut (Shape, Shape),
) -> Option<()> {
    if !checker.inference_work.step() {
        return None;
    }
    let rhs = unwrap_branch_if(checker, guards, rhs);
    let span = rhs.span;
    if expr_alpha_eq(rhs, false, var_expr, false) {
        return Some(());
    }
    match &*rhs.kind {
        ExprKind::If { then, els, .. } => {
            step_func_update(checker, var_expr, then, tag, cur_shapes, env, guards, cur_pair, next_pair)?;
            step_func_update(checker, var_expr, els, tag, cur_shapes, env, guards, cur_pair, next_pair)
        }
        ExprKind::Except { base, updates } if expr_alpha_eq(base, false, var_expr, false) => {
            let mut running = cur_pair.clone();
            for (idx, (path, urhs)) in updates.iter().enumerate() {
                let (key, field_opt) = match path.as_slice() {
                    [ExceptKey::Index(ixs)] => match ixs.as_slice() {
                        [key] => (key, None),
                        _ => return None,
                    },
                    [ExceptKey::Index(ixs), ExceptKey::Field(f)] => match ixs.as_slice() {
                        [key] => (key, Some(f)),
                        _ => return None,
                    },
                    _ => return None,
                };
                let slot = Expr::new(ExprKind::FnApp { func: var_expr.clone(), args: vec![key.clone()] }, span);
                let pol = if idx == 0 { guards_tag_pol(&slot, tag, guards) } else { (true, true) };
                let base_pair = if idx == 0 { cur_pair } else { &running };
                let prod = match field_opt {
                    None => eval_rec_expr(checker, urhs, &slot, true, tag, cur_shapes, env, pol, base_pair)?,
                    Some(f) => {
                        let base_state = (
                            if pol.0 { base_pair.0.clone() } else { Shape::Bottom },
                            if pol.1 { base_pair.1.clone() } else { Shape::Bottom },
                        );
                        apply_record_field_update(checker, base_state, f, urhs, tag, cur_shapes, env)?
                    }
                };
                next_pair.0 = join_shape(&next_pair.0, &prod.0);
                next_pair.1 = join_shape(&next_pair.1, &prod.1);
                running.0 = join_shape(&running.0, &prod.0);
                running.1 = join_shape(&running.1, &prod.1);
            }
            Some(())
        }
        ExprKind::FnConstruct { bounds, body } if bounds.len() == 1 => {
            let BoundVars::Many(ids) = &bounds[0].vars else { return None };
            let [u] = ids.as_slice() else { return None };
            let mut local_env = env.clone();
            let mut steps = 2000;
            let elem = checker.infer_set_elem(&bounds[0].set, false, cur_shapes, &local_env, &mut steps);
            local_env.bind_local(*u, elem, None);
            let slot = Expr::new(ExprKind::FnApp { func: var_expr.clone(), args: vec![Expr::new(ExprKind::Local(*u), span)] }, span);
            let pol = guards_tag_pol(&slot, tag, guards);
            let prod = eval_rec_expr(checker, body, &slot, false, tag, cur_shapes, &local_env, pol, cur_pair)?;
            next_pair.0 = join_shape(&next_pair.0, &prod.0);
            next_pair.1 = join_shape(&next_pair.1, &prod.1);
            Some(())
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_rec_expr(
    checker: &TotalityChecker<'_>,
    e: &Expr,
    slot: &Expr,
    allow_at: bool,
    tag: &str,
    cur_shapes: &[Shape],
    env: &CheckEnv,
    base_pol: (bool, bool),
    cur_pair: &(Shape, Shape),
) -> Option<(Shape, Shape)> {
    if !checker.inference_work.step() {
        return None;
    }
    let active_base = || -> (Shape, Shape) {
        (if base_pol.0 { cur_pair.0.clone() } else { Shape::Bottom }, if base_pol.1 { cur_pair.1.clone() } else { Shape::Bottom })
    };
    if (allow_at && matches!(&*e.kind, ExprKind::At)) || expr_alpha_eq(e, false, slot, false) {
        return Some(active_base());
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
            eval_rec_expr(checker, &args[0], slot, allow_at, tag, cur_shapes, env, base_pol, cur_pair)
        }
        ExprKind::If { cond, then, els } => {
            let t_pol = refine_pol_by_cond(cond, true, slot, tag, base_pol);
            let e_pol = refine_pol_by_cond(cond, false, slot, tag, base_pol);
            let tp = eval_rec_expr(checker, then, slot, allow_at, tag, cur_shapes, env, t_pol, cur_pair)?;
            let ep = eval_rec_expr(checker, els, slot, allow_at, tag, cur_shapes, env, e_pol, cur_pair)?;
            Some((join_shape(&tp.0, &ep.0), join_shape(&tp.1, &ep.1)))
        }
        ExprKind::Record(fs) => {
            let mut steps = 2000;
            let rec = checker.infer_expr(e, false, cur_shapes, env, &mut steps);
            if checker.inference_work.exceeded() {
                return None;
            }
            let pol = fs.iter().find(|(n, _)| n.as_ref() == tag).map(|(_, v)| bool_expr_pol(v)).unwrap_or((true, true));
            let mut out = (Shape::Bottom, Shape::Bottom);
            merge_pol_shape(&mut out, &rec, pol);
            Some(out)
        }
        ExprKind::Except { base, updates } => {
            let mut state = eval_rec_expr(checker, base, slot, allow_at, tag, cur_shapes, env, base_pol, cur_pair)?;
            for (path, urhs) in updates {
                let [ExceptKey::Field(f)] = path.as_slice() else { return None };
                state = apply_record_field_update(checker, state, f, urhs, tag, cur_shapes, env)?;
            }
            Some(state)
        }
        _ => None,
    }
}

fn apply_record_field_update(
    checker: &TotalityChecker<'_>,
    mut state: (Shape, Shape),
    field: &Arc<str>,
    urhs: &Expr,
    tag: &str,
    cur_shapes: &[Shape],
    env: &CheckEnv,
) -> Option<(Shape, Shape)> {
    let joined_base = join_shape(&state.0, &state.1);
    if matches!(joined_base, Shape::Bottom) {
        return Some(state);
    }
    let mut rhs_env = env.clone();
    rhs_env.enter_except_rhs(field_of_shape(&joined_base, field));
    let mut steps = 2000;
    let val_sh = checker.infer_expr(urhs, false, cur_shapes, &rhs_env, &mut steps);
    if checker.inference_work.exceeded() {
        return None;
    }
    if field.as_ref() == tag {
        let (can_f, can_t) = bool_expr_pol(urhs);
        let updated = update_record_field(&joined_base, field, &val_sh);
        Some((if can_f { updated.clone() } else { Shape::Bottom }, if can_t { updated } else { Shape::Bottom }))
    } else {
        if !matches!(state.0, Shape::Bottom) {
            state.0 = update_record_field(&state.0, field, &val_sh);
        }
        if !matches!(state.1, Shape::Bottom) {
            state.1 = update_record_field(&state.1, field, &val_sh);
        }
        Some(state)
    }
}

fn update_record_field(rec: &Shape, field: &Arc<str>, val: &Shape) -> Shape {
    match rec {
        Shape::Record(fs) => {
            let mut next = (**fs).clone();
            next.insert(field.clone(), val.clone());
            Shape::record(next)
        }
        other => other.clone(),
    }
}

fn guards_tag_pol(slot: &Expr, tag: &str, guards: &[Expr]) -> (bool, bool) {
    let mut pol = (true, true);
    for g in guards {
        pol = refine_pol_by_cond(g, true, slot, tag, pol);
    }
    pol
}

fn refine_pol_by_cond(cond: &Expr, positive: bool, slot: &Expr, tag: &str, mut pol: (bool, bool)) -> (bool, bool) {
    match &*cond.kind {
        ExprKind::And(es) if positive => {
            for item in es {
                pol = refine_pol_by_cond(item, true, slot, tag, pol);
            }
            pol
        }
        ExprKind::Or(es) if !positive => {
            for item in es {
                pol = refine_pol_by_cond(item, false, slot, tag, pol);
            }
            pol
        }
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => refine_pol_by_cond(&args[0], positive, slot, tag, pol),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => refine_pol_by_cond(&args[0], !positive, slot, tag, pol),
        ExprKind::Field { record, field } if field.as_ref() == tag && expr_alpha_eq(record, false, slot, false) => {
            if positive {
                (false, pol.1)
            } else {
                (pol.0, false)
            }
        }
        ExprKind::Builtin { op: op @ (B::Eq | B::Neq), args } if args.len() == 2 => {
            let eq = (*op == B::Eq) == positive;
            let b = if matches!(&*args[0].kind, ExprKind::Field { record, field } if field.as_ref() == tag && expr_alpha_eq(record, false, slot, false))
            {
                match &*args[1].kind {
                    ExprKind::Bool(b) => Some(*b),
                    _ => None,
                }
            } else if matches!(&*args[1].kind, ExprKind::Field { record, field } if field.as_ref() == tag && expr_alpha_eq(record, false, slot, false))
            {
                match &*args[0].kind {
                    ExprKind::Bool(b) => Some(*b),
                    _ => None,
                }
            } else {
                None
            };
            match b.map(|bv| if eq { bv } else { !bv }) {
                Some(true) => (false, pol.1),
                Some(false) => (pol.0, false),
                None => pol,
            }
        }
        // `k \in {q \in S : pred(q)}` (including `k \in F[args]` where `F` is a
        // `FnConstruct` returning a `SetFilter`): positive membership proves `pred(k)`.
        ExprKind::Builtin { op: B::In, args } if positive && args.len() == 2 => {
            if let ExprKind::FnApp { func: slot_fn, args: slot_args } = &*slot.kind {
                if slot_args.len() == 1 && expr_alpha_eq(&args[0], false, &slot_args[0], false) {
                    if let Some((fid, pred)) = extract_set_filter_pred(&args[1]) {
                        let q_slot = Expr::new(
                            ExprKind::FnApp { func: slot_fn.clone(), args: vec![Expr::new(ExprKind::Local(fid), args[1].span)] },
                            args[1].span,
                        );
                        return refine_pol_by_cond(pred, true, &q_slot, tag, pol);
                    }
                }
            }
            pol
        }
        _ => pol,
    }
}

fn extract_set_filter_pred(mut set: &Expr) -> Option<(LocalId, &Expr)> {
    loop {
        match &*set.kind {
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => set = &args[0],
            ExprKind::FnApp { func, .. } => {
                if let ExprKind::FnConstruct { body, .. } = &*func.kind {
                    set = body;
                } else {
                    return None;
                }
            }
            ExprKind::SetFilter { bound, pred } => {
                let BoundVars::Many(ids) = &bound.vars else { return None };
                let [fid] = ids.as_slice() else { return None };
                return Some((*fid, pred));
            }
            _ => return None,
        }
    }
}

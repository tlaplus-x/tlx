//! Finite-literal DAG potential components for finite-progress step bounds.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::super::narrow::{flip_cmp, negate_cmp};
use super::super::shape::*;
use super::super::{CheckEnv, ConstInfo, Shape, TotalityChecker};
use super::branches::{eval_branch_bool, key_in_exact_dom, unwrap_branch_if, ActionBranch, VarUpdate};
use super::MAX_DOM_SIZE;
use crate::{builtins::Builtin as B, hir::*};

const MAX_DAG_VALUES: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase::sym_totality) enum LitVal {
    Str(Arc<str>),
    Model(Arc<str>),
    Int(i32),
    Bool(bool),
}

#[derive(Clone)]
pub(super) struct DagComponent {
    var: usize,
    dom: Option<(Shape, u32)>,
    values: BTreeSet<LitVal>,
    ranks: BTreeMap<LitVal, u32>,
    pub(super) max_potential: u32,
}

// ---- Finite-literal DAG components ----

fn extract_cfg_lit(checker: &TotalityChecker<'_>, v: &tlx_front::cfg::CfgValue) -> Option<LitVal> {
    match v {
        tlx_front::cfg::CfgValue::Str(s) if !checker.all_keys.contains_str(s.as_str()) => Some(LitVal::Str(Arc::from(s.as_str()))),
        tlx_front::cfg::CfgValue::ModelValue(m) if !checker.all_keys.contains_model(m.as_str()) => {
            Some(LitVal::Model(Arc::from(m.as_str())))
        }
        tlx_front::cfg::CfgValue::Bool(b) => Some(LitVal::Bool(*b)),
        tlx_front::cfg::CfgValue::Int(n) => i32::try_from(*n).ok().map(LitVal::Int),
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn extract_lit(checker: &TotalityChecker<'_>, e: &Expr) -> Option<LitVal> {
    match &*e.kind {
        ExprKind::Str(s) if !checker.all_keys.contains_str(s) => Some(LitVal::Str(s.clone())),
        ExprKind::Bool(b) => Some(LitVal::Bool(*b)),
        ExprKind::Num(n) => i32::try_from(*n).ok().map(LitVal::Int),
        ExprKind::CfgLiteral(v) => extract_cfg_lit(checker, v),
        ExprKind::Const(c) => match checker.consts.get(c) {
            Some(ConstInfo::Value(v)) => extract_cfg_lit(checker, v),
            _ => None,
        },
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => extract_lit(checker, &args[0]),
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn extract_finite_lit_domain(s: &Shape) -> Option<BTreeSet<LitVal>> {
    match s {
        Shape::Bool => Some(BTreeSet::from([LitVal::Bool(false), LitVal::Bool(true)])),
        Shape::Str { groups: 0, unmoved: Some(ss) } if (2..=MAX_DAG_VALUES).contains(&ss.len()) => {
            Some(ss.iter().cloned().map(LitVal::Str).collect())
        }
        Shape::Model { groups: 0, unmoved: Some(ms), .. } if (2..=MAX_DAG_VALUES).contains(&ms.len()) => {
            Some(ms.iter().cloned().map(LitVal::Model).collect())
        }
        Shape::Int(Some((lo, hi))) if *lo < *hi && (*hi as i128 - *lo as i128 + 1) <= MAX_DAG_VALUES as i128 => {
            Some((*lo..=*hi).map(LitVal::Int).collect())
        }
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn narrow_lit_set_from_guards(
    checker: &TotalityChecker<'_>,
    place: &Expr,
    base: &BTreeSet<LitVal>,
    guards: &[Expr],
) -> BTreeSet<LitVal> {
    let mut cur = base.clone();
    for g in guards {
        narrow_lit_set_from_expr(checker, place, g, true, &mut cur);
    }
    cur
}

fn narrow_lit_set_from_expr(checker: &TotalityChecker<'_>, place: &Expr, g: &Expr, positive: bool, cur: &mut BTreeSet<LitVal>) {
    match &*g.kind {
        ExprKind::And(es) if positive => {
            for item in es {
                narrow_lit_set_from_expr(checker, place, item, true, cur);
            }
        }
        ExprKind::Or(es) if !positive => {
            for item in es {
                narrow_lit_set_from_expr(checker, place, item, false, cur);
            }
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            narrow_lit_set_from_expr(checker, place, &args[0], !positive, cur);
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            let lit = if expr_alpha_eq(&args[0], false, place, false) {
                extract_lit(checker, &args[1])
            } else if expr_alpha_eq(&args[1], false, place, false) {
                extract_lit(checker, &args[0])
            } else {
                None
            };
            if let Some(lv) = lit {
                if positive {
                    cur.retain(|x| x == &lv);
                } else {
                    cur.remove(&lv);
                }
            }
        }
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            let lit = if expr_alpha_eq(&args[0], false, place, false) {
                extract_lit(checker, &args[1])
            } else if expr_alpha_eq(&args[1], false, place, false) {
                extract_lit(checker, &args[0])
            } else {
                None
            };
            if let Some(lv) = lit {
                if positive {
                    cur.remove(&lv);
                } else {
                    cur.retain(|x| x == &lv);
                }
            }
        }
        ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge), args } if args.len() == 2 => {
            let eff_op = if positive { *op } else { negate_cmp(*op) };
            let (rel, k) = if expr_alpha_eq(&args[0], false, place, false) {
                let Some(k) = checker.const_exact_i32(&args[1]) else { return };
                (eff_op, k)
            } else if expr_alpha_eq(&args[1], false, place, false) {
                let Some(k) = checker.const_exact_i32(&args[0]) else { return };
                (flip_cmp(eff_op), k)
            } else {
                return;
            };
            cur.retain(|x| match x {
                LitVal::Int(n) => match rel {
                    B::Lt => *n < k,
                    B::Le => *n <= k,
                    B::Gt => *n > k,
                    B::Ge => *n >= k,
                    _ => true,
                },
                _ => true,
            });
        }
        ExprKind::Builtin { op: B::In, args } if positive && args.len() == 2 => {
            if expr_alpha_eq(&args[0], false, place, false) {
                if let ExprKind::SetEnum(es) = &*args[1].kind {
                    if let Some(allowed) = es.iter().map(|x| extract_lit(checker, x)).collect::<Option<BTreeSet<_>>>() {
                        cur.retain(|x| allowed.contains(x));
                    }
                }
            }
        }
        ExprKind::Builtin { op: B::NotIn, args } if positive && args.len() == 2 => {
            if expr_alpha_eq(&args[0], false, place, false) {
                if let ExprKind::SetEnum(es) = &*args[1].kind {
                    for x in es {
                        if let Some(lv) = extract_lit(checker, x) {
                            cur.remove(&lv);
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

/// Collect possible literal post-values of a DAG slot RHS; returns `false` if unrecognized.
/// `may_be_unchanged` signals that a branch leaves the slot unchanged (adds no transition edge).
pub(in crate::optimize::phase::sym_totality) fn collect_dag_rhs_lits(
    checker: &TotalityChecker<'_>,
    guards: &[Expr],
    e: &Expr,
    unchanged_place: &Expr,
    allow_at: bool,
    out: &mut BTreeSet<LitVal>,
    may_be_unchanged: &mut bool,
) -> bool {
    if (allow_at && matches!(&*e.kind, ExprKind::At)) || expr_alpha_eq(e, false, unchanged_place, false) {
        *may_be_unchanged = true;
        return true;
    }
    if let Some(lv) = extract_lit(checker, e) {
        out.insert(lv);
        return true;
    }
    match &*e.kind {
        ExprKind::If { cond, then, els } => match eval_branch_bool(checker, guards, cond) {
            Some(true) => collect_dag_rhs_lits(checker, guards, then, unchanged_place, allow_at, out, may_be_unchanged),
            Some(false) => collect_dag_rhs_lits(checker, guards, els, unchanged_place, allow_at, out, may_be_unchanged),
            None => {
                collect_dag_rhs_lits(checker, guards, then, unchanged_place, allow_at, out, may_be_unchanged)
                    && collect_dag_rhs_lits(checker, guards, els, unchanged_place, allow_at, out, may_be_unchanged)
            }
        },
        ExprKind::Case { arms, other } => {
            for (cond, body) in arms {
                match eval_branch_bool(checker, guards, cond) {
                    Some(false) => continue,
                    Some(true) => {
                        return collect_dag_rhs_lits(checker, guards, body, unchanged_place, allow_at, out, may_be_unchanged);
                    }
                    None => {
                        if !collect_dag_rhs_lits(checker, guards, body, unchanged_place, allow_at, out, may_be_unchanged) {
                            return false;
                        }
                    }
                }
            }
            match other {
                Some(o) => collect_dag_rhs_lits(checker, guards, o, unchanged_place, allow_at, out, may_be_unchanged),
                None => !arms.is_empty(),
            }
        }
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
            collect_dag_rhs_lits(checker, guards, &args[0], unchanged_place, allow_at, out, may_be_unchanged)
        }
        _ => false,
    }
}

struct DagSlotTransition {
    pre: BTreeSet<LitVal>,
    post: BTreeSet<LitVal>,
    may_be_unchanged: bool,
    guaranteed_slot: bool,
}

fn collect_dag_branch_transitions(
    checker: &TotalityChecker<'_>,
    var: usize,
    dom: Option<&Shape>,
    values: &BTreeSet<LitVal>,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> Option<Vec<DagSlotTransition>> {
    match branch.updates[var].as_ref()? {
        VarUpdate::Unchanged => Some(Vec::new()),
        VarUpdate::Other => None,
        VarUpdate::Expr(rhs) => {
            let rhs = unwrap_branch_if(checker, &branch.guards, rhs);
            let var_expr = Expr::new(ExprKind::Var(VarId(var as u32)), rhs.span);
            if expr_alpha_eq(rhs, false, &var_expr, false) {
                return Some(Vec::new());
            }
            let Some(dom_shape) = dom else {
                let pre = narrow_lit_set_from_guards(checker, &var_expr, values, &branch.guards);
                let mut post = BTreeSet::new();
                let mut may_unch = false;
                if !collect_dag_rhs_lits(checker, &branch.guards, rhs, &var_expr, false, &mut post, &mut may_unch) {
                    return None;
                }
                return Some(vec![DagSlotTransition { pre, post, may_be_unchanged: may_unch, guaranteed_slot: true }]);
            };
            match &*rhs.kind {
                ExprKind::Except { base, updates } if expr_alpha_eq(base, false, &var_expr, false) && updates.len() == 1 => {
                    let (path, urhs) = &updates[0];
                    let [ExceptKey::Index(ixs)] = path.as_slice() else { return None };
                    let [key] = ixs.as_slice() else { return None };
                    let slot = Expr::new(ExprKind::FnApp { func: var_expr, args: vec![key.clone()] }, rhs.span);
                    let pre = narrow_lit_set_from_guards(checker, &slot, values, &branch.guards);
                    let mut post = BTreeSet::new();
                    let mut may_unch = false;
                    if !collect_dag_rhs_lits(checker, &branch.guards, urhs, &slot, true, &mut post, &mut may_unch) {
                        return None;
                    }
                    let guaranteed = key_in_exact_dom(checker, key, cur_shapes, branch, dom_shape);
                    Some(vec![DagSlotTransition { pre, post, may_be_unchanged: may_unch, guaranteed_slot: guaranteed }])
                }
                ExprKind::FnConstruct { bounds, body } if bounds.len() == 1 => collect_fn_construct_dag_transitions(
                    checker, &var_expr, rhs.span, &bounds[0], body, dom_shape, values, cur_shapes, branch,
                ),
                _ => None,
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_fn_construct_dag_transitions(
    checker: &TotalityChecker<'_>,
    var_expr: &Expr,
    span: crate::hir::Span,
    bound: &Bound,
    body: &Expr,
    dom_shape: &Shape,
    values: &BTreeSet<LitVal>,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> Option<Vec<DagSlotTransition>> {
    let BoundVars::Many(ids) = &bound.vars else { return None };
    let [u] = ids.as_slice() else { return None };
    // Verify constructed domain matches `dom_shape`.
    let mut env = CheckEnv::default();
    for (id, _, sh) in &branch.locals {
        env.bind_local(*id, sh.clone(), None);
    }
    let mut steps = 2000;
    let (elem, finite, _) = checker.infer_set_info(&bound.set, false, cur_shapes, &env, &mut steps);
    if !finite || !checker.is_exact_static_set(&bound.set) || &elem != dom_shape {
        return None;
    }
    let u_expr = Expr::new(ExprKind::Local(*u), span);
    let u_slot = Expr::new(ExprKind::FnApp { func: var_expr.clone(), args: vec![u_expr] }, span);
    let mut transitions = Vec::new();
    let mut cur = body;
    loop {
        match &*cur.kind {
            _ if expr_alpha_eq(cur, false, &u_slot, false) => break,
            ExprKind::If { cond, then, els } => {
                if let Some(b) = eval_branch_bool(checker, &branch.guards, cond) {
                    cur = if b { then } else { els };
                    continue;
                }
                // Check `u = k` / `k = u`:
                if let ExprKind::Builtin { op: B::Eq, args } = &*cond.kind {
                    if args.len() == 2 {
                        let key = if matches!(&*args[0].kind, ExprKind::Local(l) if *l == *u) {
                            Some(&args[1])
                        } else if matches!(&*args[1].kind, ExprKind::Local(l) if *l == *u) {
                            Some(&args[0])
                        } else {
                            None
                        };
                        if let Some(k) = key {
                            if !mentions_local(k, *u) {
                                let slot = Expr::new(ExprKind::FnApp { func: var_expr.clone(), args: vec![k.clone()] }, span);
                                let pre = narrow_lit_set_from_guards(checker, &slot, values, &branch.guards);
                                let mut post = BTreeSet::new();
                                let mut may_unch = false;
                                if !collect_dag_rhs_lits(checker, &branch.guards, then, &u_slot, false, &mut post, &mut may_unch) {
                                    return None;
                                }
                                let guaranteed = transitions.is_empty() && key_in_exact_dom(checker, k, cur_shapes, branch, dom_shape);
                                transitions.push(DagSlotTransition { pre, post, may_be_unchanged: may_unch, guaranteed_slot: guaranteed });
                                cur = els;
                                continue;
                            }
                        }
                    }
                }
                // Check `u \in set_e`:
                if let ExprKind::Builtin { op: B::In, args } = &*cond.kind {
                    if args.len() == 2 && matches!(&*args[0].kind, ExprKind::Local(l) if *l == *u) {
                        let set_e = unwrap_branch_if(checker, &branch.guards, &args[1]);
                        if matches!(&*set_e.kind, ExprKind::SetEnum(es) if es.is_empty()) {
                            cur = els;
                            continue;
                        }
                        let mut pre = values.clone();
                        if let ExprKind::SetFilter { bound: fbound, pred } = &*set_e.kind {
                            if let BoundVars::Many(fids) = &fbound.vars {
                                if fids.len() == 1 {
                                    let f_slot = Expr::new(
                                        ExprKind::FnApp { func: var_expr.clone(), args: vec![Expr::new(ExprKind::Local(fids[0]), span)] },
                                        span,
                                    );
                                    narrow_lit_set_from_expr(checker, &f_slot, pred, true, &mut pre);
                                }
                            }
                        }
                        let mut post = BTreeSet::new();
                        let mut may_unch = false;
                        if !collect_dag_rhs_lits(checker, &branch.guards, then, &u_slot, false, &mut post, &mut may_unch) {
                            return None;
                        }
                        transitions.push(DagSlotTransition { pre, post, may_be_unchanged: may_unch, guaranteed_slot: false });
                        cur = els;
                        continue;
                    }
                }
                // Generic conservative fallback: any value in `values` may transition to `then`.
                let mut post = BTreeSet::new();
                let mut may_unch = false;
                if !collect_dag_rhs_lits(checker, &branch.guards, then, &u_slot, false, &mut post, &mut may_unch) {
                    return None;
                }
                transitions.push(DagSlotTransition { pre: values.clone(), post, may_be_unchanged: may_unch, guaranteed_slot: false });
                cur = els;
            }
            _ => return None,
        }
    }
    Some(transitions)
}

pub(super) fn find_dag_components(checker: &TotalityChecker<'_>, cur_shapes: &[Shape], branches: &[ActionBranch]) -> Vec<DagComponent> {
    let mut out = Vec::new();
    for var in 0..checker.program.vars.len() {
        let (dom, values) = match &cur_shapes[var] {
            Shape::Func { dom, exact_dom: true, range, max_dom: Some(d) } if *d >= 1 && *d <= MAX_DOM_SIZE => {
                let Some(vals) = extract_finite_lit_domain(range) else { continue };
                (Some(((**dom).clone(), *d)), vals)
            }
            other => {
                let Some(vals) = extract_finite_lit_domain(other) else { continue };
                (None, vals)
            }
        };
        let mut edges: BTreeMap<LitVal, BTreeSet<LitVal>> = values.iter().map(|v| (v.clone(), BTreeSet::new())).collect();
        let mut valid = true;
        for b in branches {
            let Some(trans) = collect_dag_branch_transitions(checker, var, dom.as_ref().map(|(d, _)| d), &values, cur_shapes, b) else {
                valid = false;
                break;
            };
            for t in trans {
                for a in &t.pre {
                    for p in &t.post {
                        if a != p {
                            if !values.contains(p) {
                                valid = false;
                                break;
                            }
                            edges.entry(a.clone()).or_default().insert(p.clone());
                        }
                    }
                }
            }
            if !valid {
                break;
            }
        }
        if !valid || edges.values().all(BTreeSet::is_empty) {
            continue;
        }
        let Some(ranks) = compute_dag_ranks(&values, &edges) else { continue };
        let max_rank = ranks.values().copied().max().unwrap_or(0);
        if max_rank == 0 {
            continue;
        }
        let slots = dom.as_ref().map_or(1, |(_, d)| *d);
        let Some(max_potential) = slots.checked_mul(max_rank) else { continue };
        out.push(DagComponent { var, dom, values, ranks, max_potential });
    }
    out
}

/// Topological sort & longest-path-to-sink ranks on `(values, edges)`; returns `None` if cyclic.
fn compute_dag_ranks(values: &BTreeSet<LitVal>, edges: &BTreeMap<LitVal, BTreeSet<LitVal>>) -> Option<BTreeMap<LitVal, u32>> {
    let ordered: Vec<&LitVal> = values.iter().collect();
    let idx_of: BTreeMap<&LitVal, usize> = ordered.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); ordered.len()];
    for (u, targets) in edges {
        if targets.is_empty() {
            continue;
        }
        let &ui = idx_of.get(u)?;
        for t in targets {
            let &ti = idx_of.get(t)?;
            adj[ui].insert(ti);
        }
    }
    let ranks = crate::optimize::phase::compute_dag_ranks(&adj).ok()?;
    ordered.into_iter().zip(ranks).map(|(v, r)| Some((v.clone(), u32::try_from(r).ok()?))).collect()
}

pub(super) fn eval_dag_strict_on_branch(
    checker: &TotalityChecker<'_>,
    dc: &DagComponent,
    cur_shapes: &[Shape],
    branch: &ActionBranch,
) -> bool {
    let Some(trans) = collect_dag_branch_transitions(checker, dc.var, dc.dom.as_ref().map(|(d, _)| d), &dc.values, cur_shapes, branch)
    else {
        return false;
    };
    trans.iter().any(|t| {
        if !t.guaranteed_slot || t.may_be_unchanged || t.pre.is_empty() || t.post.is_empty() {
            return false;
        }
        let min_pre = t.pre.iter().filter_map(|a| dc.ranks.get(a).copied()).min();
        let max_post = t.post.iter().filter_map(|b| dc.ranks.get(b).copied()).max();
        matches!((min_pre, max_post), (Some(a), Some(b)) if b < a)
    })
}

//! Inductive write-once DAG acyclicity proofs for finite-domain map variables,
//! derived strictly from `Init` and `Next` (never from checked invariants).
//!
//! If a finite-domain map `M` (`|DOMAIN M| <= MAX_DAG_FUEL`, either `Var(v)` or
//! `Var(v)[outer]`) starts base-only in `Init` and every transition in `Next`
//! leaves `M` unchanged, copies another acyclic slice of `v`, resets to
//! base-only, or writes a single unallocated slot `h` (`M[h] = sentinel` or
//! `h \notin DOMAIN M`) whose pointer fields `f \in F` either point outside
//! `DOMAIN M` or to already-allocated slots (`M[p] # sentinel` / `p \in DOMAIN M`),
//! then every reachable state's pointer graph over `F` is acyclic and every
//! pointer walk terminates in at most `|DOMAIN M|` calls.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::progress::branches::{collect_action_branches, ActionBranch, VarUpdate};
use super::shape::*;
use super::{CheckEnv, Shape, TotalityChecker};
use crate::{builtins::Builtin as B, hir::*};

pub(super) const MAX_DAG_FUEL: u32 = 32;

/// Verified inductive DAG acyclicity fact for a state variable `var` at nesting
/// depth `depth` (`0` = `Var(var)`, `1` = `Var(var)[outer]`).
#[derive(Clone, Debug)]
pub(super) struct AcyclicMapFact {
    pub(super) var: VarId,
    pub(super) depth: u8,
    pub(super) max_nodes: u32,
    pub(super) dom_shape: Shape,
    pub(super) mode: AllocMode,
    pub(super) fields: BTreeSet<Arc<str>>,
    pub(super) direct_ptr: bool,
    /// Permanent upper bound on `M[r.f]` for every allocated pointer stored in
    /// field `f`, joined across all write-once transitions in `Next`.
    pub(super) field_target_shapes: BTreeMap<Arc<str>, Shape>,
    /// Permanent upper bound on `M[M[k]]` for direct-pointer maps.
    pub(super) direct_target_shape: Option<Shape>,
}

#[derive(Clone, Debug)]
pub(super) enum AllocMode {
    Sentinel(Shape),
    PartialDomain,
}

fn peel_tlc_eval(mut e: &Expr) -> &Expr {
    while let ExprKind::Builtin { op: B::TLCEval, args } = &*e.kind {
        if args.len() == 1 {
            e = &args[0];
        } else {
            break;
        }
    }
    e
}

/// Extract `(map_expr, pointer_fields)` from a k-hop pointer walk (`k >= 1`)
/// starting at `Local(x_var)`:
/// - `M[x]` -> `(M, [])` (direct pointer map)
/// - `M[x].f` -> `(M, [f])` (1-hop record pointer)
/// - `M[M[x].f1].f2` -> `(M, [f1, f2])` (2-hop record pointer), etc.
pub(super) fn extract_map_pointer_step(e: &Expr, x_var: LocalId) -> Option<(Expr, Vec<Arc<str>>)> {
    let e = peel_tlc_eval(e);
    match &*e.kind {
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            if matches!(&*peel_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == x_var) && !mentions_local(func, x_var) {
                return Some((peel_tlc_eval(func).clone(), Vec::new()));
            }
            None
        }
        ExprKind::Field { record, field } => {
            let ExprKind::FnApp { func, args } = &*peel_tlc_eval(record).kind else { return None };
            if args.len() != 1 || mentions_local(func, x_var) {
                return None;
            }
            let map = peel_tlc_eval(func);
            let idx = peel_tlc_eval(&args[0]);
            if matches!(&*idx.kind, ExprKind::Local(l) if *l == x_var) {
                return Some((map.clone(), vec![field.clone()]));
            }
            let (inner_map, mut fields) = extract_map_pointer_step(idx, x_var)?;
            if !fields.is_empty() && expr_alpha_eq(map, false, &inner_map, false) {
                fields.push(field.clone());
                return Some((map.clone(), fields));
            }
            None
        }
        _ => None,
    }
}

/// Identify `(VarId, depth)` for a map expression `Var(v)` (`depth = 0`) or
/// `Var(v)[idx]` (`depth = 1`).
pub(super) fn map_root_of(e: &Expr) -> Option<(VarId, u8)> {
    let e = peel_tlc_eval(e);
    match &*e.kind {
        ExprKind::Var(v) => Some((*v, 0)),
        ExprKind::FnApp { func, args } if args.len() == 1 => match &*peel_tlc_eval(func).kind {
            ExprKind::Var(v) => Some((*v, 1)),
            _ => None,
        },
        _ => None,
    }
}

fn is_singleton_unmoved_atom(s: &Shape) -> bool {
    match s {
        Shape::Model { groups: 0, unmoved: Some(ms), .. } => ms.len() == 1,
        Shape::Str { groups: 0, unmoved: Some(ss) } => ss.len() == 1,
        Shape::Int(Some((lo, hi))) => lo == hi,
        _ => false,
    }
}

fn detect_alloc_mode(dom: &Shape, exact_dom: bool, range: &Shape) -> Option<AllocMode> {
    if !exact_dom {
        return Some(AllocMode::PartialDomain);
    }
    let Shape::Union(members) = range else { return None };
    let mut sentinels: Vec<Shape> = members.iter().filter(|m| is_singleton_unmoved_atom(m) && disjoint_shapes(m, dom)).cloned().collect();
    if sentinels.len() == 1 {
        return Some(AllocMode::Sentinel(sentinels.remove(0)));
    }
    // Also allow a unique non-Record singleton atom when all other members are Records.
    let mut non_rec: Vec<Shape> = members.iter().filter(|m| !matches!(m, Shape::Record(_))).cloned().collect();
    if non_rec.len() == 1 && is_singleton_unmoved_atom(&non_rec[0]) {
        return Some(AllocMode::Sentinel(non_rec.remove(0)));
    }
    None
}

fn collect_candidate_pointers(dom: &Shape, range: &Shape, mode: &AllocMode) -> (BTreeSet<Arc<str>>, bool) {
    let mut fields = BTreeSet::new();
    let mut direct = false;
    let is_sentinel = |s: &Shape| matches!(mode, AllocMode::Sentinel(sent) if s == sent);
    let mut inspect = |member: &Shape| {
        if is_sentinel(member) {
            return;
        }
        match member {
            Shape::Record(fs) => {
                for (name, fsh) in fs {
                    if !disjoint_shapes(fsh, dom) {
                        fields.insert(name.clone());
                    }
                }
            }
            other => {
                if !disjoint_shapes(other, dom) {
                    direct = true;
                }
            }
        }
    };
    match range {
        Shape::Union(ms) => ms.iter().for_each(&mut inspect),
        other => inspect(other),
    }
    (fields, direct)
}

fn expr_has_exact_shape(checker: &TotalityChecker<'_>, e: &Expr, target: &Shape, env: &CheckEnv) -> bool {
    let mut steps = 2000;
    let sh = checker.infer_expr(e, false, &checker.var_shapes, env, &mut steps);
    sh == *target
}

fn expr_disjoint_from(checker: &TotalityChecker<'_>, e: &Expr, dom: &Shape, env: &CheckEnv) -> bool {
    let mut steps = 2000;
    let sh = checker.infer_expr(e, false, &checker.var_shapes, env, &mut steps);
    !matches!(sh, Shape::Top) && disjoint_shapes(&sh, dom)
}

struct DagState {
    valid_fields: BTreeSet<Arc<str>>,
    valid_direct: bool,
    field_targets: BTreeMap<Arc<str>, Shape>,
    direct_target: Option<Shape>,
}

impl DagState {
    fn is_empty(&self) -> bool {
        self.valid_fields.is_empty() && !self.valid_direct
    }
}

/// Check that a single map entry `entry` in an `Init` or reset map has no
/// outgoing edges into `dom` along remaining candidate fields / direct pointer.
fn filter_base_entry(
    checker: &TotalityChecker<'_>,
    entry: &Expr,
    dom: &Shape,
    mode: &AllocMode,
    env: &CheckEnv,
    state: &mut DagState,
) -> bool {
    let entry = peel_tlc_eval(entry);
    if let AllocMode::Sentinel(sent) = mode {
        if expr_has_exact_shape(checker, entry, sent, env) {
            return true;
        }
    }
    match &*entry.kind {
        ExprKind::If { cond: _, then, els } => {
            filter_base_entry(checker, then, dom, mode, env, state) && filter_base_entry(checker, els, dom, mode, env, state)
        }
        ExprKind::Case { arms, other } => {
            let Some(o) = other else { return false };
            arms.iter().all(|(_, b)| filter_base_entry(checker, b, dom, mode, env, state))
                && filter_base_entry(checker, o, dom, mode, env, state)
        }
        ExprKind::Record(fs) => {
            state.valid_direct = false;
            for (name, val) in fs {
                if state.valid_fields.contains(name) && !expr_disjoint_from(checker, val, dom, env) {
                    state.valid_fields.remove(name);
                }
            }
            true
        }
        _ => {
            if expr_disjoint_from(checker, entry, dom, env) {
                return true;
            }
            let mut steps = 2000;
            let sh = checker.infer_expr(entry, false, &checker.var_shapes, env, &mut steps);
            filter_base_shape(&sh, dom, mode, state)
        }
    }
}

fn filter_base_shape(sh: &Shape, dom: &Shape, mode: &AllocMode, state: &mut DagState) -> bool {
    if matches!(sh, Shape::Top) {
        return false;
    }
    if let AllocMode::Sentinel(sent) = mode {
        if sh == sent {
            return true;
        }
    }
    match sh {
        Shape::Bottom => true,
        Shape::Union(ms) => ms.iter().all(|m| filter_base_shape(m, dom, mode, state)),
        Shape::Record(fs) => {
            state.valid_direct = false;
            for (name, fsh) in fs {
                if state.valid_fields.contains(name) && !disjoint_shapes(fsh, dom) {
                    state.valid_fields.remove(name);
                }
            }
            true
        }
        other => {
            if !disjoint_shapes(other, dom) {
                state.valid_direct = false;
            }
            true
        }
    }
}

fn check_base_map_expr(
    checker: &TotalityChecker<'_>,
    e: &Expr,
    depth: u8,
    dom: &Shape,
    mode: &AllocMode,
    env: &CheckEnv,
    state: &mut DagState,
) -> bool {
    let e = peel_tlc_eval(e);
    match &*e.kind {
        ExprKind::FnConstruct { bounds, body } if bounds.len() == 1 => {
            let mut inner_env = env.clone();
            let mut steps = 2000;
            let (elem, _, _) = checker.infer_set_info(&bounds[0].set, false, &checker.var_shapes, env, &mut steps);
            if matches!(elem, Shape::Bottom) {
                // Empty domain `[x \in {} |-> ...]` has zero entries.
                return true;
            }
            if let BoundVars::Many(ids) = &bounds[0].vars {
                for &id in ids {
                    inner_env.bind_local(id, elem.clone(), None);
                }
            }
            if depth == 0 {
                filter_base_entry(checker, body, dom, mode, &inner_env, state)
            } else {
                check_base_map_expr(checker, body, depth - 1, dom, mode, &inner_env, state)
            }
        }
        ExprKind::If { then, els, .. } => {
            check_base_map_expr(checker, then, depth, dom, mode, env, state)
                && check_base_map_expr(checker, els, depth, dom, mode, env, state)
        }
        _ => false,
    }
}

fn check_base_map_set(
    checker: &TotalityChecker<'_>,
    set: &Expr,
    depth: u8,
    dom: &Shape,
    mode: &AllocMode,
    env: &CheckEnv,
    state: &mut DagState,
) -> bool {
    let mut steps = 2000;
    let (elem, _, _) = checker.infer_set_info(set, false, &checker.var_shapes, env, &mut steps);
    let inner = match (depth, elem) {
        (0, Shape::Func { range, .. }) => *range,
        (1, Shape::Func { range, .. }) => match *range {
            Shape::Func { range: r2, .. } => *r2,
            _ => return false,
        },
        _ => return false,
    };
    filter_base_shape(&inner, dom, mode, state)
}

fn check_init_for_var(
    checker: &TotalityChecker<'_>,
    init: &Expr,
    target: (VarId, u8),
    dom: &Shape,
    mode: &AllocMode,
    env: &CheckEnv,
    state: &mut DagState,
) -> Option<bool> {
    let (var, depth) = target;
    let init = peel_tlc_eval(init);
    match &*init.kind {
        ExprKind::And(es) => {
            let mut found = false;
            for item in es {
                if check_init_for_var(checker, item, target, dom, mode, env, state)? {
                    found = true;
                }
            }
            Some(found)
        }
        ExprKind::Or(es) => {
            if es.is_empty() {
                return Some(false);
            }
            let mut all_found = true;
            for item in es {
                if !check_init_for_var(checker, item, target, dom, mode, env, state)? {
                    all_found = false;
                }
            }
            Some(all_found)
        }
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => {
            let mut inner = env.clone();
            let mut steps = 2000;
            for b in bounds {
                let (elem, _, _) = checker.infer_set_info(&b.set, false, &checker.var_shapes, &inner, &mut steps);
                if let BoundVars::Many(ids) = &b.vars {
                    for &id in ids {
                        inner.bind_local(id, elem.clone(), None);
                    }
                }
            }
            check_init_for_var(checker, body, target, dom, mode, &inner, state)
        }
        ExprKind::If { then, els, .. } => {
            let a = check_init_for_var(checker, then, target, dom, mode, env, state)?;
            let b = check_init_for_var(checker, els, target, dom, mode, env, state)?;
            Some(a && b)
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            let rhs = if matches!(&*peel_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == var) {
                &args[1]
            } else if matches!(&*peel_tlc_eval(&args[1]).kind, ExprKind::Var(v) if *v == var) {
                &args[0]
            } else {
                return Some(false);
            };
            check_base_map_expr(checker, rhs, depth, dom, mode, env, state).then_some(true)
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            if !matches!(&*peel_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == var) {
                return Some(false);
            }
            check_base_map_set(checker, &args[1], depth, dom, mode, env, state).then_some(true)
        }
        _ => Some(false),
    }
}

fn subst_local(e: &Expr, from: LocalId, to: &Expr) -> Expr {
    match &*e.kind {
        ExprKind::Local(l) if *l == from => to.clone(),
        _ => {
            let mut out = Expr::new((*e.kind).clone(), e.span);
            crate::visit::children_mut(&mut out, &mut |c| *c = subst_local(c, from, to));
            out
        }
    }
}

fn build_branch_env_and_guards(checker: &TotalityChecker<'_>, branch: &ActionBranch) -> (CheckEnv, Vec<Expr>) {
    let mut env = CheckEnv::default();
    let mut guards = branch.guards.clone();
    for (id, set, sh) in &branch.locals {
        env.bind_local(*id, sh.clone(), None);
        let Some(set) = set else { continue };
        let local_e = Expr::new(ExprKind::Local(*id), set.span);
        match &*peel_tlc_eval(set).kind {
            ExprKind::SetFilter { bound, pred } => {
                if let BoundVars::Many(ids) = &bound.vars {
                    if let [fid] = ids.as_slice() {
                        guards.push(subst_local(pred, *fid, &local_e));
                    }
                }
                if let ExprKind::Builtin { op: B::Domain, args } = &*peel_tlc_eval(&bound.set).kind {
                    if args.len() == 1 {
                        guards.push(Expr::new(ExprKind::Builtin { op: B::In, args: vec![local_e.clone(), bound.set.clone()] }, set.span));
                    }
                }
            }
            ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 => {
                guards.push(Expr::new(ExprKind::Builtin { op: B::In, args: vec![local_e, set.clone()] }, set.span));
            }
            ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
                if matches!(&*peel_tlc_eval(&args[1]).kind, ExprKind::Builtin { op: B::Domain, args: dargs } if dargs.len() == 1) {
                    guards.push(Expr::new(ExprKind::Builtin { op: B::NotIn, args: vec![local_e, args[1].clone()] }, set.span));
                }
            }
            _ => {}
        }
    }
    for g in &guards {
        checker.apply_positive_fact(g, false, &mut env);
    }
    (env, guards)
}

fn guard_matches_eq<'a>(lhs: &'a Expr, rhs: &'a Expr, target: &Expr) -> Option<&'a Expr> {
    if expr_alpha_eq(lhs, false, target, false) {
        Some(rhs)
    } else if expr_alpha_eq(rhs, false, target, false) {
        Some(lhs)
    } else {
        None
    }
}

fn guard_proves_map_eq_sentinel(
    checker: &TotalityChecker<'_>,
    g: &Expr,
    positive: bool,
    slot: &Expr,
    sent: &Shape,
    env: &CheckEnv,
) -> bool {
    let g = peel_tlc_eval(g);
    match &*g.kind {
        ExprKind::And(es) if positive => es.iter().any(|x| guard_proves_map_eq_sentinel(checker, x, true, slot, sent, env)),
        ExprKind::Or(es) if !positive => es.iter().any(|x| guard_proves_map_eq_sentinel(checker, x, false, slot, sent, env)),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            guard_proves_map_eq_sentinel(checker, &args[0], !positive, slot, sent, env)
        }
        ExprKind::Builtin { op: B::Eq, args } if positive && args.len() == 2 => {
            guard_matches_eq(&args[0], &args[1], slot).is_some_and(|other| expr_has_exact_shape(checker, other, sent, env))
        }
        ExprKind::Builtin { op: B::Neq, args } if !positive && args.len() == 2 => {
            guard_matches_eq(&args[0], &args[1], slot).is_some_and(|other| expr_has_exact_shape(checker, other, sent, env))
        }
        _ => false,
    }
}

fn guard_proves_map_neq_sentinel(
    checker: &TotalityChecker<'_>,
    g: &Expr,
    positive: bool,
    slot: &Expr,
    sent: &Shape,
    env: &CheckEnv,
) -> bool {
    let g = peel_tlc_eval(g);
    match &*g.kind {
        ExprKind::And(es) if positive => es.iter().any(|x| guard_proves_map_neq_sentinel(checker, x, true, slot, sent, env)),
        ExprKind::Or(es) if !positive => es.iter().any(|x| guard_proves_map_neq_sentinel(checker, x, false, slot, sent, env)),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            guard_proves_map_neq_sentinel(checker, &args[0], !positive, slot, sent, env)
        }
        ExprKind::Builtin { op: B::Neq, args } if positive && args.len() == 2 => {
            guard_matches_eq(&args[0], &args[1], slot).is_some_and(|other| expr_has_exact_shape(checker, other, sent, env))
        }
        ExprKind::Builtin { op: B::Eq, args } if !positive && args.len() == 2 => {
            guard_matches_eq(&args[0], &args[1], slot).is_some_and(|other| expr_has_exact_shape(checker, other, sent, env))
        }
        ExprKind::Builtin { op: B::In, args } if positive && args.len() == 2 => {
            if !expr_alpha_eq(&args[0], false, slot, false) {
                return false;
            }
            let mut steps = 2000;
            let (elem, _, _) = checker.infer_set_info(&args[1], false, &checker.var_shapes, env, &mut steps);
            !matches!(elem, Shape::Top) && disjoint_shapes(&elem, sent)
        }
        _ => false,
    }
}

fn guard_proves_dom_membership(g: &Expr, positive: bool, key: &Expr, map: &Expr, want_in: bool) -> bool {
    let g = peel_tlc_eval(g);
    match &*g.kind {
        ExprKind::And(es) if positive => es.iter().any(|x| guard_proves_dom_membership(x, true, key, map, want_in)),
        ExprKind::Or(es) if !positive => es.iter().any(|x| guard_proves_dom_membership(x, false, key, map, want_in)),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => guard_proves_dom_membership(&args[0], !positive, key, map, want_in),
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 && positive == want_in => {
            expr_alpha_eq(&args[0], false, key, false)
                && matches!(&*peel_tlc_eval(&args[1]).kind, ExprKind::Builtin { op: B::Domain, args: dargs }
                    if dargs.len() == 1 && expr_alpha_eq(peel_tlc_eval(&dargs[0]), false, map, false))
        }
        ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 && positive != want_in => {
            expr_alpha_eq(&args[0], false, key, false)
                && matches!(&*peel_tlc_eval(&args[1]).kind, ExprKind::Builtin { op: B::Domain, args: dargs }
                    if dargs.len() == 1 && expr_alpha_eq(peel_tlc_eval(&dargs[0]), false, map, false))
        }
        _ => false,
    }
}

fn slot_is_fresh(checker: &TotalityChecker<'_>, map: &Expr, key: &Expr, mode: &AllocMode, env: &CheckEnv, guards: &[Expr]) -> bool {
    match mode {
        AllocMode::Sentinel(sent) => {
            let slot = Expr::new(ExprKind::FnApp { func: map.clone(), args: vec![key.clone()] }, key.span);
            guards.iter().any(|g| guard_proves_map_eq_sentinel(checker, g, true, &slot, sent, env))
        }
        AllocMode::PartialDomain => guards.iter().any(|g| guard_proves_dom_membership(g, true, key, map, false)),
    }
}

fn slot_is_allocated(checker: &TotalityChecker<'_>, map: &Expr, key: &Expr, mode: &AllocMode, env: &CheckEnv, guards: &[Expr]) -> bool {
    match mode {
        AllocMode::Sentinel(sent) => {
            let slot = Expr::new(ExprKind::FnApp { func: map.clone(), args: vec![key.clone()] }, key.span);
            guards.iter().any(|g| guard_proves_map_neq_sentinel(checker, g, true, &slot, sent, env))
        }
        AllocMode::PartialDomain => guards.iter().any(|g| guard_proves_dom_membership(g, true, key, map, true)),
    }
}

/// Extract a single-slot write `(key, value)` applied to `map_expr` (accepting
/// `At` as an alias of `map_expr` when `allow_at` is true).
fn match_single_slot_write<'a>(rhs: &'a Expr, map_expr: &Expr, mode: &AllocMode, allow_at: bool) -> Option<(&'a Expr, &'a Expr)> {
    let is_map = |e: &Expr| {
        let e = peel_tlc_eval(e);
        (allow_at && matches!(&*e.kind, ExprKind::At)) || expr_alpha_eq(e, false, map_expr, false)
    };
    let rhs = peel_tlc_eval(rhs);
    match mode {
        AllocMode::Sentinel(_) => {
            let ExprKind::Except { base, updates } = &*rhs.kind else { return None };
            if !is_map(base) || updates.len() != 1 {
                return None;
            }
            let (path, val) = &updates[0];
            let [ExceptKey::Index(ixs)] = path.as_slice() else { return None };
            let [key] = ixs.as_slice() else { return None };
            Some((key, val))
        }
        AllocMode::PartialDomain => {
            let ExprKind::Builtin { op: B::AtAt, args } = &*rhs.kind else { return None };
            let [a, b] = args.as_slice() else { return None };
            let singleton = if is_map(a) {
                b
            } else if is_map(b) {
                a
            } else {
                return None;
            };
            let ExprKind::Builtin { op: B::ColonGt, args: kv } = &*peel_tlc_eval(singleton).kind else { return None };
            let [k, v] = kv.as_slice() else { return None };
            Some((k, v))
        }
    }
}

fn record_target_shape(checker: &TotalityChecker<'_>, map: &Expr, ptr: &Expr, mode: &AllocMode, env: &CheckEnv, acc: &mut Option<Shape>) {
    let slot = Expr::new(ExprKind::FnApp { func: map.clone(), args: vec![ptr.clone()] }, ptr.span);
    let mut steps = 2000;
    let mut tsh = checker.infer_expr(&slot, false, &checker.var_shapes, env, &mut steps);
    if let AllocMode::Sentinel(sent) = mode {
        if let Some(narrowed) = exclude_single_value(&tsh, sent) {
            tsh = narrowed;
        }
    }
    *acc = Some(match acc.take() {
        Some(prev) => cap_shape(join_shape(&prev, &tsh)),
        None => tsh,
    });
}

fn check_written_value(
    checker: &TotalityChecker<'_>,
    map: &Expr,
    val: &Expr,
    dom: &Shape,
    mode: &AllocMode,
    branch_ctx: (&CheckEnv, &[Expr]),
    state: &mut DagState,
) -> bool {
    let (env, guards) = branch_ctx;
    let val = peel_tlc_eval(val);
    match &*val.kind {
        ExprKind::Record(fs) => {
            state.valid_direct = false;
            for (name, fval) in fs {
                if state.valid_fields.contains(name) && !expr_disjoint_from(checker, fval, dom, env) {
                    if slot_is_allocated(checker, map, fval, mode, env, guards) {
                        let mut slot_acc = state.field_targets.remove(name);
                        record_target_shape(checker, map, fval, mode, env, &mut slot_acc);
                        if let Some(sh) = slot_acc {
                            state.field_targets.insert(name.clone(), sh);
                        }
                    } else {
                        state.valid_fields.remove(name);
                        state.field_targets.remove(name);
                    }
                }
            }
            true
        }
        _ => {
            if state.valid_direct && !expr_disjoint_from(checker, val, dom, env) {
                if slot_is_allocated(checker, map, val, mode, env, guards) {
                    record_target_shape(checker, map, val, mode, env, &mut state.direct_target);
                } else {
                    state.valid_direct = false;
                    state.direct_target = None;
                }
            }
            let mut steps = 2000;
            let sh = checker.infer_expr(val, false, &checker.var_shapes, env, &mut steps);
            if matches!(sh, Shape::Top) {
                state.valid_fields.clear();
                state.field_targets.clear();
                return !state.is_empty();
            }
            let to_check: Vec<Arc<str>> = state.valid_fields.iter().cloned().collect();
            for fname in to_check {
                if !shape_may_have_field_overlapping(&sh, &fname, dom) {
                    continue;
                }
                let fexpr = Expr::new(ExprKind::Field { record: val.clone(), field: fname.clone() }, val.span);
                if slot_is_allocated(checker, map, &fexpr, mode, env, guards) {
                    let mut slot_acc = state.field_targets.remove(&fname);
                    record_target_shape(checker, map, &fexpr, mode, env, &mut slot_acc);
                    if let Some(tsh) = slot_acc {
                        state.field_targets.insert(fname, tsh);
                    }
                } else {
                    state.valid_fields.remove(&fname);
                    state.field_targets.remove(&fname);
                }
            }
            true
        }
    }
}

fn shape_may_have_field_overlapping(sh: &Shape, field: &str, dom: &Shape) -> bool {
    match sh {
        Shape::Record(fs) => fs.get(field).is_some_and(|fsh| !disjoint_shapes(fsh, dom)),
        Shape::Union(ms) => ms.iter().any(|m| shape_may_have_field_overlapping(m, field, dom)),
        _ => false,
    }
}

fn check_next_branch_for_var(
    checker: &TotalityChecker<'_>,
    target: (VarId, u8),
    dom: &Shape,
    mode: &AllocMode,
    branch: &ActionBranch,
    state: &mut DagState,
) -> bool {
    let (var, depth) = target;
    let Some(upd) = branch.updates[var.idx()].as_ref() else { return false };
    match upd {
        VarUpdate::Unchanged => true,
        VarUpdate::Other => false,
        VarUpdate::Expr(rhs) => {
            let var_expr = Expr::new(ExprKind::Var(var), rhs.span);
            let rhs = peel_tlc_eval(rhs);
            if expr_alpha_eq(rhs, false, &var_expr, false) {
                return true;
            }
            let (env, guards) = build_branch_env_and_guards(checker, branch);
            if check_base_map_expr(checker, rhs, depth, dom, mode, &env, state) {
                return true;
            }
            if depth == 0 {
                let Some((key, val)) = match_single_slot_write(rhs, &var_expr, mode, false) else { return false };
                if !slot_is_fresh(checker, &var_expr, key, mode, &env, &guards) {
                    return false;
                }
                return check_written_value(checker, &var_expr, val, dom, mode, (&env, &guards), state);
            }
            // Depth 1: `v' = [v EXCEPT ![n] = ...]` or `v' = [v EXCEPT ![n][h] = b]`.
            let ExprKind::Except { base, updates } = &*rhs.kind else { return false };
            if !expr_alpha_eq(peel_tlc_eval(base), false, &var_expr, false) || updates.len() != 1 {
                return false;
            }
            let (path, urhs) = &updates[0];
            match path.as_slice() {
                [ExceptKey::Index(outer_ixs), ExceptKey::Index(inner_ixs)] if outer_ixs.len() == 1 && inner_ixs.len() == 1 => {
                    if !matches!(mode, AllocMode::Sentinel(_)) {
                        return false;
                    }
                    let slice = Expr::new(ExprKind::FnApp { func: var_expr, args: vec![outer_ixs[0].clone()] }, rhs.span);
                    if !slot_is_fresh(checker, &slice, &inner_ixs[0], mode, &env, &guards) {
                        return false;
                    }
                    check_written_value(checker, &slice, urhs, dom, mode, (&env, &guards), state)
                }
                [ExceptKey::Index(outer_ixs)] if outer_ixs.len() == 1 => {
                    let slice = Expr::new(ExprKind::FnApp { func: var_expr.clone(), args: vec![outer_ixs[0].clone()] }, rhs.span);
                    let urhs = peel_tlc_eval(urhs);
                    // Copying another slice `v[m]` of the same acyclic variable preserves acyclicity.
                    if matches!(&*urhs.kind, ExprKind::FnApp { func, args } if args.len() == 1 && expr_alpha_eq(peel_tlc_eval(func), false, &var_expr, false))
                    {
                        return true;
                    }
                    if check_base_map_expr(checker, urhs, 0, dom, mode, &env, state) {
                        return true;
                    }
                    let Some((key, val)) = match_single_slot_write(urhs, &slice, mode, true) else { return false };
                    if !slot_is_fresh(checker, &slice, key, mode, &env, &guards) {
                        return false;
                    }
                    check_written_value(checker, &slice, val, dom, mode, (&env, &guards), state)
                }
                _ => false,
            }
        }
    }
}

fn shape_finite_upper_bound(sh: &Shape, groups: &[super::super::equiv_sym::GroupInfo]) -> Option<u32> {
    let group_sum = |mask: super::GroupMask| -> Option<u32> {
        let mut total = 0u32;
        for (gi, g) in groups.iter().enumerate() {
            if (mask & (1u16 << gi)) != 0 {
                total = total.checked_add(u32::try_from(g.keys.len()).ok()?)?;
            }
        }
        Some(total)
    };
    match sh {
        Shape::Bottom => Some(0),
        Shape::Bool => Some(2),
        Shape::Int(Some((lo, hi))) if lo <= hi => u32::try_from(i64::from(*hi) - i64::from(*lo) + 1).ok(),
        Shape::IntKey { groups: mask } => group_sum(*mask),
        Shape::Model { groups: mask, unmoved: Some(u), .. } | Shape::Str { groups: mask, unmoved: Some(u) } => {
            group_sum(*mask)?.checked_add(u32::try_from(u.len()).ok()?)
        }
        Shape::Union(ms) => {
            let mut total = 0u32;
            for m in ms {
                total = total.checked_add(shape_finite_upper_bound(m, groups)?)?;
            }
            Some(total)
        }
        _ => None,
    }
}

/// Analyze `Init` and `Next` once to collect all state variables that satisfy
/// the inductive write-once DAG acyclicity invariant.
pub(super) fn analyze_acyclic_maps(checker: &TotalityChecker<'_>, init_norm: &Expr, next_norm: &Expr) -> Vec<AcyclicMapFact> {
    let Some(next_branches) = collect_action_branches(checker, next_norm, &checker.var_shapes) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let empty_env = CheckEnv::default();
    let bound_for = |dom: &Shape, max_dom: Option<u32>| -> Option<u32> {
        let b = match (max_dom, shape_finite_upper_bound(dom, checker.groups)) {
            (Some(a), Some(b)) => a.min(b),
            (Some(a), None) => a,
            (None, Some(b)) => b,
            (None, None) => return None,
        };
        (1..=MAX_DAG_FUEL).contains(&b).then_some(b)
    };
    for (idx, vshape) in checker.var_shapes.iter().enumerate() {
        let var = VarId(idx as u32);
        let mut candidates = Vec::new();
        if let Shape::Func { dom, exact_dom, range, max_dom } = vshape {
            if let Some(d) = bound_for(dom, *max_dom) {
                candidates.push((0u8, dom.as_ref(), *exact_dom, range.as_ref(), d));
            }
        }
        if let Shape::Func { range, .. } = vshape {
            if let Shape::Func { dom, exact_dom, range: inner_range, max_dom } = range.as_ref() {
                if let Some(d) = bound_for(dom, *max_dom) {
                    candidates.push((1u8, dom.as_ref(), *exact_dom, inner_range.as_ref(), d));
                }
            }
        }
        for (depth, dom, exact_dom, range, max_nodes) in candidates {
            let Some(mode) = detect_alloc_mode(dom, exact_dom, range) else { continue };
            let (valid_fields, valid_direct) = collect_candidate_pointers(dom, range, &mode);
            let mut state = DagState { valid_fields, valid_direct, field_targets: BTreeMap::new(), direct_target: None };
            if state.is_empty() {
                continue;
            }
            if check_init_for_var(checker, init_norm, (var, depth), dom, &mode, &empty_env, &mut state) != Some(true) {
                continue;
            }
            let mut ok = true;
            for b in &next_branches {
                if !check_next_branch_for_var(checker, (var, depth), dom, &mode, b, &mut state) || state.is_empty() {
                    ok = false;
                    break;
                }
            }
            if ok && !state.is_empty() {
                state.field_targets.retain(|k, _| state.valid_fields.contains(k));
                if !state.valid_direct {
                    state.direct_target = None;
                }
                out.push(AcyclicMapFact {
                    var,
                    depth,
                    max_nodes,
                    dom_shape: dom.clone(),
                    mode,
                    fields: state.valid_fields,
                    direct_ptr: state.valid_direct,
                    field_target_shapes: state.field_targets,
                    direct_target_shape: state.direct_target,
                });
            }
        }
    }
    out
}

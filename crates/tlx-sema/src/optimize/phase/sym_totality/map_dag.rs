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
const MAX_FIELD_PATH_DEPTH: usize = 3;

/// A non-empty chain of record field accesses (`r.f1.f2...fk`).
pub(super) type FieldPath = Vec<Arc<str>>;

/// Verified inductive DAG acyclicity fact for a state variable `var` at nesting
/// depth `depth` (`0` = `Var(var)`, `1` = `Var(var)[outer]`).
#[derive(Clone, Debug)]
pub(super) struct AcyclicMapFact {
    pub(super) var: VarId,
    pub(super) depth: u8,
    pub(super) max_nodes: u32,
    pub(super) dom_shape: Shape,
    pub(super) mode: AllocMode,
    pub(super) fields: BTreeSet<FieldPath>,
    pub(super) direct_ptr: bool,
    /// Permanent upper bound on `M[r.f1...fk]` for every allocated pointer stored
    /// along field path `p`, joined across all write-once transitions in `Next`.
    pub(super) field_target_shapes: BTreeMap<FieldPath, Shape>,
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

/// Peel a non-empty chain of record field accesses (`base.f1.f2...fk`, depth `1..=3`)
/// from `e`, returning `(base, [f1, ..., fk])`.
pub(super) fn peel_field_chain(e: &Expr) -> Option<(&Expr, FieldPath)> {
    let mut cur = peel_tlc_eval(e);
    let mut rev = Vec::new();
    while let ExprKind::Field { record, field } = &*cur.kind {
        if rev.len() >= MAX_FIELD_PATH_DEPTH {
            return None;
        }
        rev.push(field.clone());
        cur = peel_tlc_eval(record);
    }
    if rev.is_empty() {
        return None;
    }
    rev.reverse();
    Some((cur, rev))
}

/// Extract `(map_expr, pointer_field_paths)` from a k-hop pointer walk (`k >= 1`)
/// starting at `Local(x_var)`:
/// - `M[x]` -> `(M, [])` (direct pointer map)
/// - `M[x].f1.f2` -> `(M, [[f1, f2]])` (1-hop nested record pointer)
/// - `M[M[x].f1.f2].g1.g2` -> `(M, [[f1, f2], [g1, g2]])` (2-hop record pointer)
pub(super) fn extract_map_pointer_step(e: &Expr, x_var: LocalId) -> Option<(Expr, Vec<FieldPath>)> {
    let e = peel_tlc_eval(e);
    if let Some((base, path)) = peel_field_chain(e) {
        let ExprKind::FnApp { func, args } = &*base.kind else { return None };
        if args.len() != 1 || mentions_local(func, x_var) {
            return None;
        }
        let map = peel_tlc_eval(func);
        let idx = peel_tlc_eval(&args[0]);
        if matches!(&*idx.kind, ExprKind::Local(l) if *l == x_var) {
            return Some((map.clone(), vec![path]));
        }
        let (inner_map, mut paths) = extract_map_pointer_step(idx, x_var)?;
        if !paths.is_empty() && expr_alpha_eq(map, false, &inner_map, false) {
            paths.push(path);
            return Some((map.clone(), paths));
        }
        return None;
    }
    match &*e.kind {
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            if matches!(&*peel_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == x_var) && !mentions_local(func, x_var) {
                return Some((peel_tlc_eval(func).clone(), Vec::new()));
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

fn collect_record_pointer_paths(sh: &Shape, dom: &Shape, prefix: &mut FieldPath, out: &mut BTreeSet<FieldPath>) {
    match sh {
        Shape::Union(ms) => {
            for m in ms.iter() {
                collect_record_pointer_paths(m, dom, prefix, out);
            }
        }
        Shape::Record(fs) => {
            if prefix.len() >= MAX_FIELD_PATH_DEPTH {
                return;
            }
            for (name, fsh) in fs.iter() {
                prefix.push(name.clone());
                if !disjoint_shapes(fsh, dom) {
                    out.insert(prefix.clone());
                }
                collect_record_pointer_paths(fsh, dom, prefix, out);
                prefix.pop();
            }
        }
        _ => {}
    }
}

fn collect_candidate_pointers(dom: &Shape, range: &Shape, mode: &AllocMode) -> (BTreeSet<FieldPath>, bool) {
    let mut fields = BTreeSet::new();
    let mut direct = false;
    let is_sentinel = |s: &Shape| matches!(mode, AllocMode::Sentinel(sent) if s == sent);
    let mut inspect = |member: &Shape| {
        if is_sentinel(member) {
            return;
        }
        match member {
            Shape::Record(_) => {
                let mut prefix = Vec::new();
                collect_record_pointer_paths(member, dom, &mut prefix, &mut fields);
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
    valid_fields: BTreeSet<FieldPath>,
    valid_direct: bool,
    field_targets: BTreeMap<FieldPath, Shape>,
    direct_target: Option<Shape>,
}

impl DagState {
    fn is_empty(&self) -> bool {
        self.valid_fields.is_empty() && !self.valid_direct
    }
}

fn apply_field_path_expr(base: &Expr, path: &[Arc<str>]) -> Expr {
    let mut cur = base.clone();
    for f in path {
        cur = Expr::new(ExprKind::Field { record: cur, field: f.clone() }, base.span);
    }
    cur
}

fn extract_literal_path<'a>(e: &'a Expr, path: &[Arc<str>]) -> Option<&'a Expr> {
    let mut cur = peel_tlc_eval(e);
    for f in path {
        let ExprKind::Record(fs) = &*cur.kind else { return None };
        let (_, v) = fs.iter().find(|(k, _)| k == f)?;
        cur = peel_tlc_eval(v);
    }
    Some(cur)
}

fn filter_base_record_expr(
    checker: &TotalityChecker<'_>,
    e: &Expr,
    dom: &Shape,
    env: &CheckEnv,
    prefix: &mut FieldPath,
    state: &mut DagState,
) {
    let e = peel_tlc_eval(e);
    match &*e.kind {
        ExprKind::Record(fs) => {
            for (name, val) in fs {
                prefix.push(name.clone());
                if state.valid_fields.contains(prefix) && !expr_disjoint_from(checker, val, dom, env) {
                    state.valid_fields.remove(prefix);
                }
                if prefix.len() < MAX_FIELD_PATH_DEPTH {
                    filter_base_record_expr(checker, val, dom, env, prefix, state);
                }
                prefix.pop();
            }
        }
        _ => {
            let mut steps = 2000;
            let sh = checker.infer_expr(e, false, &checker.var_shapes, env, &mut steps);
            filter_base_shape_at(&sh, dom, prefix, state);
        }
    }
}

fn filter_base_shape_at(sh: &Shape, dom: &Shape, prefix: &[Arc<str>], state: &mut DagState) {
    let to_drop: Vec<FieldPath> = state
        .valid_fields
        .iter()
        .filter(|p| p.len() > prefix.len() && p.starts_with(prefix) && shape_may_have_path_overlapping(sh, &p[prefix.len()..], dom))
        .cloned()
        .collect();
    for p in to_drop {
        state.valid_fields.remove(&p);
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
    let _scope = checker.inference_work.enter(super::MAX_STEPS);
    if !checker.inference_work.step() {
        return false;
    }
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
        ExprKind::Record(_) => {
            state.valid_direct = false;
            let mut prefix = Vec::new();
            filter_base_record_expr(checker, entry, dom, env, &mut prefix, state);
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
        Shape::Record(_) => {
            state.valid_direct = false;
            filter_base_shape_at(sh, dom, &[], state);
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
    let _scope = checker.inference_work.enter(super::MAX_STEPS);
    if !checker.inference_work.step() {
        return false;
    }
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
    let _scope = checker.inference_work.enter(super::MAX_STEPS);
    if !checker.inference_work.step() {
        return None;
    }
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
    let _scope = checker.inference_work.enter(super::MAX_STEPS);
    for g in &guards {
        checker.apply_positive_fact(g, false, &mut env);
        if checker.inference_work.exceeded() {
            break;
        }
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
    if matches!(&*val.kind, ExprKind::Record(_)) {
        state.valid_direct = false;
        state.direct_target = None;
    } else if state.valid_direct && !expr_disjoint_from(checker, val, dom, env) {
        if slot_is_allocated(checker, map, val, mode, env, guards) {
            record_target_shape(checker, map, val, mode, env, &mut state.direct_target);
        } else {
            state.valid_direct = false;
            state.direct_target = None;
        }
    }
    let mut steps = 2000;
    let sh = checker.infer_expr(val, false, &checker.var_shapes, env, &mut steps);
    if matches!(sh, Shape::Top) && !matches!(&*val.kind, ExprKind::Record(_)) {
        state.valid_fields.clear();
        state.field_targets.clear();
        return !state.is_empty();
    }
    let to_check: Vec<FieldPath> = state.valid_fields.iter().cloned().collect();
    for path in to_check {
        let fexpr = if let Some(lit) = extract_literal_path(val, &path) {
            if expr_disjoint_from(checker, lit, dom, env) {
                continue;
            }
            lit.clone()
        } else if matches!(&*val.kind, ExprKind::Record(_)) {
            // Literal record missing this path (or outer field missing): no edge along `path`.
            if !shape_may_have_path_overlapping(&sh, &path, dom) {
                continue;
            }
            apply_field_path_expr(val, &path)
        } else {
            if !shape_may_have_path_overlapping(&sh, &path, dom) {
                continue;
            }
            apply_field_path_expr(val, &path)
        };
        if slot_is_allocated(checker, map, &fexpr, mode, env, guards) {
            let mut slot_acc = state.field_targets.remove(&path);
            record_target_shape(checker, map, &fexpr, mode, env, &mut slot_acc);
            if let Some(tsh) = slot_acc {
                state.field_targets.insert(path, tsh);
            }
        } else {
            state.valid_fields.remove(&path);
            state.field_targets.remove(&path);
        }
    }
    true
}

fn shape_may_have_path_overlapping(sh: &Shape, path: &[Arc<str>], dom: &Shape) -> bool {
    let Some((first, rest)) = path.split_first() else {
        return !disjoint_shapes(sh, dom);
    };
    match sh {
        Shape::Record(fs) => fs.get(first).is_some_and(|fsh| shape_may_have_path_overlapping(fsh, rest, dom)),
        Shape::Union(ms) => ms.iter().any(|m| shape_may_have_path_overlapping(m, path, dom)),
        _ => false,
    }
}

/// A verified 0-depth monotonic injective memo table `T` (`Init` strictly
/// all-sentinel; every `Next` branch leaves `T` unchanged or writes
/// `[T EXCEPT ![Alloc(T, v)] = v]` with `v` disjoint from `sentinel`).
#[derive(Clone)]
struct MemoTableInfo {
    var: VarId,
    dom: Shape,
    sentinel: Shape,
}

fn check_all_sentinel_map_expr(checker: &TotalityChecker<'_>, e: &Expr, depth: u8, sent: &Shape, env: &CheckEnv) -> bool {
    let _scope = checker.inference_work.enter(super::MAX_STEPS);
    if !checker.inference_work.step() {
        return false;
    }
    let e = peel_tlc_eval(e);
    match &*e.kind {
        ExprKind::FnConstruct { bounds, body } if bounds.len() == 1 => {
            let mut inner_env = env.clone();
            let mut steps = 2000;
            let (elem, _, _) = checker.infer_set_info(&bounds[0].set, false, &checker.var_shapes, env, &mut steps);
            if matches!(elem, Shape::Bottom) {
                return true;
            }
            if let BoundVars::Many(ids) = &bounds[0].vars {
                for &id in ids {
                    inner_env.bind_local(id, elem.clone(), None);
                }
            }
            if depth == 0 {
                expr_has_exact_shape(checker, body, sent, &inner_env)
            } else {
                check_all_sentinel_map_expr(checker, body, depth - 1, sent, &inner_env)
            }
        }
        ExprKind::If { then, els, .. } => {
            check_all_sentinel_map_expr(checker, then, depth, sent, env) && check_all_sentinel_map_expr(checker, els, depth, sent, env)
        }
        _ => false,
    }
}

fn check_all_sentinel_map_set(checker: &TotalityChecker<'_>, set: &Expr, depth: u8, sent: &Shape, env: &CheckEnv) -> bool {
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
    inner == *sent || matches!(inner, Shape::Bottom)
}

/// Strictly require `Init` to initialize `target` to an all-sentinel map (no
/// seeded non-sentinel/terminal entries), establishing base-case agreement with
/// an all-sentinel memo table.
fn check_all_sentinel_init_for_var(
    checker: &TotalityChecker<'_>,
    init: &Expr,
    target: (VarId, u8),
    sent: &Shape,
    env: &CheckEnv,
) -> Option<bool> {
    let _scope = checker.inference_work.enter(super::MAX_STEPS);
    if !checker.inference_work.step() {
        return None;
    }
    let (var, depth) = target;
    let init = peel_tlc_eval(init);
    match &*init.kind {
        ExprKind::And(es) => {
            let mut found = false;
            for item in es {
                if check_all_sentinel_init_for_var(checker, item, target, sent, env)? {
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
                if !check_all_sentinel_init_for_var(checker, item, target, sent, env)? {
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
            check_all_sentinel_init_for_var(checker, body, target, sent, &inner)
        }
        ExprKind::If { then, els, .. } => {
            let a = check_all_sentinel_init_for_var(checker, then, target, sent, env)?;
            let b = check_all_sentinel_init_for_var(checker, els, target, sent, env)?;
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
            check_all_sentinel_map_expr(checker, rhs, depth, sent, env).then_some(true)
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            if !matches!(&*peel_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == var) {
                return Some(false);
            }
            check_all_sentinel_map_set(checker, &args[1], depth, sent, env).then_some(true)
        }
        _ => Some(false),
    }
}

fn match_tbl_eq_local(e: &Expr, tbl_var: VarId, bound_id: LocalId) -> Option<&Expr> {
    let ExprKind::Builtin { op: B::Eq, args } = &*peel_tlc_eval(e).kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let is_tbl_h = |x: &Expr| match &*peel_tlc_eval(x).kind {
        ExprKind::FnApp { func, args: fa } if fa.len() == 1 => {
            matches!(&*peel_tlc_eval(func).kind, ExprKind::Var(v) if *v == tbl_var)
                && matches!(&*peel_tlc_eval(&fa[0]).kind, ExprKind::Local(id) if *id == bound_id)
        }
        _ => false,
    };
    if is_tbl_h(a) {
        Some(b)
    } else if is_tbl_h(b) {
        Some(a)
    } else {
        None
    }
}

/// Match `IF \E h \in dom : T[h] = v THEN CHOOSE h \in dom : T[h] = v ELSE CHOOSE h \in dom : T[h] = sent`
/// (in either branch order) and return `v`.
fn match_memo_alloc<'a>(checker: &TotalityChecker<'_>, e: &'a Expr, memo: &MemoTableInfo, env: &CheckEnv) -> Option<&'a Expr> {
    let ExprKind::If { cond, then, els } = &*peel_tlc_eval(e).kind else { return None };
    let set_matches_dom = |s: &Expr| -> bool {
        let mut steps = 2000;
        let (elem, _, _) = checker.infer_set_info(s, false, &checker.var_shapes, env, &mut steps);
        elem == memo.dom
    };
    let match_exists = |ex: &'a Expr| -> Option<&'a Expr> {
        let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &*peel_tlc_eval(ex).kind else {
            return None;
        };
        if bounds.len() != 1 || !set_matches_dom(&bounds[0].set) {
            return None;
        }
        let BoundVars::Many(ids) = &bounds[0].vars else { return None };
        let [id] = ids.as_slice() else { return None };
        match_tbl_eq_local(body, memo.var, *id)
    };
    let match_choose = |ch: &'a Expr| -> Option<&'a Expr> {
        let ExprKind::Choose { vars: BoundVars::Many(ids), set: Some(s), body } = &*peel_tlc_eval(ch).kind else {
            return None;
        };
        if !set_matches_dom(s) {
            return None;
        }
        let [id] = ids.as_slice() else { return None };
        match_tbl_eq_local(body, memo.var, *id)
    };
    let (v_cond, hit_br, miss_br) = if let Some(v) = match_exists(cond) {
        (v, then, els)
    } else if let ExprKind::Builtin { op: B::Not, args } = &*peel_tlc_eval(cond).kind {
        let [inner] = args.as_slice() else { return None };
        (match_exists(inner)?, els, then)
    } else {
        return None;
    };
    let v_hit = match_choose(hit_br)?;
    let miss_rhs = match_choose(miss_br)?;
    if !expr_alpha_eq(v_cond, false, v_hit, false) || !expr_has_exact_shape(checker, miss_rhs, &memo.sentinel, env) {
        return None;
    }
    Some(v_cond)
}

fn collect_memo_tables(checker: &TotalityChecker<'_>, init_norm: &Expr, next_branches: &[ActionBranch]) -> Vec<MemoTableInfo> {
    let mut out = Vec::new();
    let empty_env = CheckEnv::default();
    for (idx, vshape) in checker.var_shapes.iter().enumerate() {
        let Shape::Func { dom, exact_dom, range, .. } = vshape else { continue };
        let Some(AllocMode::Sentinel(sent)) = detect_alloc_mode(dom, *exact_dom, range) else { continue };
        let var = VarId(idx as u32);
        let memo = MemoTableInfo { var, dom: dom.as_ref().clone(), sentinel: sent.clone() };
        if check_all_sentinel_init_for_var(checker, init_norm, (var, 0), &sent, &empty_env) != Some(true) {
            continue;
        }
        let var_expr = Expr::new(ExprKind::Var(var), init_norm.span);
        let mode = AllocMode::Sentinel(sent);
        let ok = next_branches.iter().all(|b| match b.updates[idx].as_ref() {
            Some(VarUpdate::Unchanged) => true,
            Some(VarUpdate::Expr(rhs)) => {
                let rhs = peel_tlc_eval(rhs);
                if expr_alpha_eq(rhs, false, &var_expr, false) {
                    return true;
                }
                let _scope = checker.inference_work.enter(super::MAX_STEPS);
                let (env, _) = build_branch_env_and_guards(checker, b);
                if checker.inference_work.exceeded() {
                    return false;
                }
                let Some((k, v)) = match_single_slot_write(rhs, &var_expr, &mode, false) else { return false };
                let Some(alloc_v) = match_memo_alloc(checker, k, &memo, &env) else { return false };
                !checker.inference_work.exceeded()
                    && expr_alpha_eq(alloc_v, false, v, false)
                    && expr_disjoint_from(checker, v, &memo.sentinel, &env)
                    && !checker.inference_work.exceeded()
            }
            _ => false,
        });
        if ok {
            out.push(memo);
        }
    }
    out
}

/// True iff branch `b` writes `M'[k] = val` coupled to monotonic memo table
/// `memo` along prefix `proj` (`k = Alloc(T, val.proj)`, `val` non-sentinel in
/// `M`, `val.proj` non-sentinel in `T`, and `T` itself writes
/// `[T EXCEPT ![k] = val.proj]` in `b`).
#[allow(clippy::too_many_arguments)]
fn write_is_memo_coupled(
    checker: &TotalityChecker<'_>,
    key: &Expr,
    val: &Expr,
    target_sent: &Shape,
    branch: &ActionBranch,
    env: &CheckEnv,
    memo: &MemoTableInfo,
    proj: &[Arc<str>],
) -> bool {
    if !expr_disjoint_from(checker, val, target_sent, env) {
        return false;
    }
    let Some(alloc_v) = match_memo_alloc(checker, key, memo, env) else { return false };
    let val_proj = if proj.is_empty() {
        val.clone()
    } else if let Some(lit) = extract_literal_path(val, proj) {
        lit.clone()
    } else {
        apply_field_path_expr(val, proj)
    };
    if !expr_alpha_eq(alloc_v, false, &val_proj, false) || !expr_disjoint_from(checker, &val_proj, &memo.sentinel, env) {
        return false;
    }
    let Some(VarUpdate::Expr(t_rhs)) = branch.updates[memo.var.idx()].as_ref() else { return false };
    let t_var_expr = Expr::new(ExprKind::Var(memo.var), t_rhs.span);
    let t_mode = AllocMode::Sentinel(memo.sentinel.clone());
    let Some((t_key, t_val)) = match_single_slot_write(t_rhs, &t_var_expr, &t_mode, false) else {
        return false;
    };
    expr_alpha_eq(t_key, false, key, false) && expr_alpha_eq(t_val, false, &val_proj, false)
}

#[allow(clippy::too_many_arguments)]
fn check_single_write_with_freshness(
    checker: &TotalityChecker<'_>,
    slice: &Expr,
    key: &Expr,
    val: &Expr,
    dom: &Shape,
    mode: &AllocMode,
    branch: &ActionBranch,
    branch_ctx: (&CheckEnv, &[Expr]),
    memo_coupling: Option<(&MemoTableInfo, &[Arc<str>])>,
    state: &mut DagState,
) -> bool {
    let (env, guards) = branch_ctx;
    let allowed = match memo_coupling {
        Some((memo, proj)) => match mode {
            AllocMode::Sentinel(target_sent) => write_is_memo_coupled(checker, key, val, target_sent, branch, env, memo, proj),
            AllocMode::PartialDomain => false,
        },
        None => slot_is_fresh(checker, slice, key, mode, env, guards),
    };
    if !allowed || checker.inference_work.exceeded() {
        return false;
    }
    check_written_value(checker, slice, val, dom, mode, branch_ctx, state) && !checker.inference_work.exceeded()
}

#[allow(clippy::too_many_arguments)]
fn check_next_branch_for_var(
    checker: &TotalityChecker<'_>,
    target: (VarId, u8),
    dom: &Shape,
    mode: &AllocMode,
    branch: &ActionBranch,
    memo_coupling: Option<(&MemoTableInfo, &[Arc<str>])>,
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
            let _scope = checker.inference_work.enter(super::MAX_STEPS);
            let (env, guards) = build_branch_env_and_guards(checker, branch);
            if checker.inference_work.exceeded() {
                return false;
            }
            if memo_coupling.is_some() {
                if let AllocMode::Sentinel(sent) = mode {
                    if check_all_sentinel_map_expr(checker, rhs, depth, sent, &env) && !checker.inference_work.exceeded() {
                        return true;
                    }
                }
            } else if check_base_map_expr(checker, rhs, depth, dom, mode, &env, state) && !checker.inference_work.exceeded() {
                return true;
            }
            if checker.inference_work.exceeded() {
                return false;
            }
            if depth == 0 {
                let Some((key, val)) = match_single_slot_write(rhs, &var_expr, mode, false) else { return false };
                return check_single_write_with_freshness(
                    checker,
                    &var_expr,
                    key,
                    val,
                    dom,
                    mode,
                    branch,
                    (&env, &guards),
                    memo_coupling,
                    state,
                );
            }
            // Depth 1 broadcast `FnConstruct`: `[n \in Dom |-> [v[n] EXCEPT ![k] = val]]`.
            if let ExprKind::FnConstruct { bounds, body } = &*rhs.kind {
                if bounds.len() == 1 {
                    if let BoundVars::Many(ids) = &bounds[0].vars {
                        if let [o_id] = ids.as_slice() {
                            let mut inner_env = env.clone();
                            let mut steps = 2000;
                            let (o_sh, _, _) = checker.infer_set_info(&bounds[0].set, false, &checker.var_shapes, &env, &mut steps);
                            inner_env.bind_local(*o_id, o_sh, None);
                            let o_local = Expr::new(ExprKind::Local(*o_id), rhs.span);
                            let slice = Expr::new(ExprKind::FnApp { func: var_expr.clone(), args: vec![o_local] }, rhs.span);
                            let Some((key, val)) = match_single_slot_write(body, &slice, mode, false) else { return false };
                            return check_single_write_with_freshness(
                                checker,
                                &slice,
                                key,
                                val,
                                dom,
                                mode,
                                branch,
                                (&inner_env, &guards),
                                memo_coupling,
                                state,
                            );
                        }
                    }
                }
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
                    check_single_write_with_freshness(
                        checker,
                        &slice,
                        &inner_ixs[0],
                        urhs,
                        dom,
                        mode,
                        branch,
                        (&env, &guards),
                        memo_coupling,
                        state,
                    )
                }
                [ExceptKey::Index(outer_ixs)] if outer_ixs.len() == 1 => {
                    let slice = Expr::new(ExprKind::FnApp { func: var_expr.clone(), args: vec![outer_ixs[0].clone()] }, rhs.span);
                    let urhs = peel_tlc_eval(urhs);
                    // Copying another slice `v[m]` of the same acyclic variable preserves acyclicity.
                    if matches!(&*urhs.kind, ExprKind::FnApp { func, args } if args.len() == 1 && expr_alpha_eq(peel_tlc_eval(func), false, &var_expr, false))
                    {
                        return true;
                    }
                    if memo_coupling.is_some() {
                        if let AllocMode::Sentinel(sent) = mode {
                            if check_all_sentinel_map_expr(checker, urhs, 0, sent, &env) {
                                return true;
                            }
                        }
                    } else if check_base_map_expr(checker, urhs, 0, dom, mode, &env, state) {
                        return true;
                    }
                    let Some((key, val)) = match_single_slot_write(urhs, &slice, mode, true) else { return false };
                    check_single_write_with_freshness(checker, &slice, key, val, dom, mode, branch, (&env, &guards), memo_coupling, state)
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
            for m in ms.iter() {
                total = total.checked_add(shape_finite_upper_bound(m, groups)?)?;
            }
            Some(total)
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn try_prove_candidate_dag(
    checker: &TotalityChecker<'_>,
    init_norm: &Expr,
    next_branches: &[ActionBranch],
    target: (VarId, u8),
    dom: &Shape,
    mode: &AllocMode,
    max_nodes: u32,
    init_fields: &BTreeSet<FieldPath>,
    init_direct: bool,
    memo_coupling: Option<(&MemoTableInfo, &[Arc<str>])>,
) -> Option<AcyclicMapFact> {
    let empty_env = CheckEnv::default();
    let mut valid_fields = init_fields.clone();
    let mut valid_direct = init_direct;
    if let Some((memo, proj)) = memo_coupling {
        if memo.dom != *dom {
            return None;
        }
        valid_fields.retain(|p| p.starts_with(proj));
        if !proj.is_empty() {
            valid_direct = false;
        }
    }
    let mut state = DagState { valid_fields, valid_direct, field_targets: BTreeMap::new(), direct_target: None };
    if state.is_empty() {
        return None;
    }
    if memo_coupling.is_some() {
        let AllocMode::Sentinel(sent) = mode else {
            return None;
        };
        if check_all_sentinel_init_for_var(checker, init_norm, target, sent, &empty_env) != Some(true) {
            return None;
        }
    } else if check_init_for_var(checker, init_norm, target, dom, mode, &empty_env, &mut state) != Some(true) {
        return None;
    }
    for b in next_branches {
        if !check_next_branch_for_var(checker, target, dom, mode, b, memo_coupling, &mut state) || state.is_empty() {
            return None;
        }
    }
    state.field_targets.retain(|k, _| state.valid_fields.contains(k));
    if !state.valid_direct {
        state.direct_target = None;
    }
    Some(AcyclicMapFact {
        var: target.0,
        depth: target.1,
        max_nodes,
        dom_shape: dom.clone(),
        mode: mode.clone(),
        fields: state.valid_fields,
        direct_ptr: state.valid_direct,
        field_target_shapes: state.field_targets,
        direct_target_shape: state.direct_target,
    })
}

/// Analyze `Init` and `Next` once to collect all state variables that satisfy
/// the inductive write-once (or memo-coupled idempotent) DAG acyclicity invariant.
pub(super) fn analyze_acyclic_maps(checker: &TotalityChecker<'_>, init_norm: &Expr, next_norm: &Expr) -> Vec<AcyclicMapFact> {
    let Some(next_branches) = collect_action_branches(checker, next_norm, &checker.var_shapes) else {
        return Vec::new();
    };
    let memo_tables = collect_memo_tables(checker, init_norm, &next_branches);
    let mut out = Vec::new();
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
            if valid_fields.is_empty() && !valid_direct {
                continue;
            }
            if let Some(fact) = try_prove_candidate_dag(
                checker,
                init_norm,
                &next_branches,
                (var, depth),
                dom,
                &mode,
                max_nodes,
                &valid_fields,
                valid_direct,
                None,
            ) {
                out.push(fact);
                continue;
            }
            if !matches!(mode, AllocMode::Sentinel(_)) || memo_tables.is_empty() {
                continue;
            }
            // Candidate prefix projections for memo-coupled idempotent writes:
            // empty path (whole entry) plus all proper prefixes of candidate pointer paths.
            let mut prefixes: BTreeSet<FieldPath> = BTreeSet::new();
            prefixes.insert(Vec::new());
            for p in &valid_fields {
                for len in 1..p.len() {
                    prefixes.insert(p[..len].to_vec());
                }
            }
            'memo: for memo in &memo_tables {
                for proj in &prefixes {
                    if let Some(fact) = try_prove_candidate_dag(
                        checker,
                        init_norm,
                        &next_branches,
                        (var, depth),
                        dom,
                        &mode,
                        max_nodes,
                        &valid_fields,
                        valid_direct,
                        Some((memo, proj)),
                    ) {
                        out.push(fact);
                        break 'memo;
                    }
                }
            }
        }
    }
    out
}

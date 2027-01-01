//! Tag-only observation verification, inductive invariant discharge (`R ⊆ B`
//! and `TypeOK`), and recursive fairness-subscript decomposition (reusing
//! `temporal_util::push_prime_to_vars`) for [`super::MsgCountPlan`].

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::ast::QuantKind;

use crate::{builtins::Builtin as B, hir::*};

use super::super::{
    const_eval::is_pure_state_builtin,
    domain::{atoms_mutually_comparable, Atom, Domain, Domains},
    expr_alpha_eq, flatten_conjuncts, mentions_local, mentions_phase_var, mentions_var,
    sym_totality::{CheckEnv, TotalityChecker},
    temporal_util::{action_equiv_next_under_sub, push_prime_to_vars},
    unwrap_tlc_eval, variable, Branch,
};
use super::analyze::{is_empty_set_expr, matches_pool_pre};
use super::shape::{match_buf_set_ref, match_elem_field_access, BufSetRef};
use super::{BufShape, BufSubKind, ElemShape, FieldAccess, PoolSpec};

pub(super) const MAX_OBS_DEPTH: usize = 96;
const MAX_UNION_ARMS: usize = 64;
const MAX_COVER_NODES: usize = 1024;

/// Context shared across observation checks and inductive discharge.
pub(super) struct ObsCtx<'a> {
    pub(super) buf_var: VarId,
    pub(super) buf_shape: &'a BufShape,
    pub(super) pool: &'a PoolSpec,
    pub(super) elem_shape: &'a ElemShape,
    pub(super) domains: &'a Domains,
    pub(super) next_branches: &'a [Branch],
    pub(super) all_steps_preserve_buf_eq: bool,
    pub(super) totality: Option<&'a TotalityChecker<'a>>,
    pub(super) base_env: CheckEnv,
}

/// Scoped local bindings and path-sensitive totality environment for tag-only read checks.
pub(super) struct ReadEnv<'a> {
    pub(super) elem_locals: &'a BTreeMap<LocalId, ElemLocal>,
    pub(super) subset_binder: Option<LocalId>,
    pub(super) subset_disjoint: bool,
    pub(super) check_env: &'a CheckEnv,
}

/// Binding mode for a local element variable drawn from `R` or `pool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ElemLocal {
    /// Whole element variable `m` (may only appear inside field/index projection).
    Whole,
    /// Destructured flat-tuple component `l` at 0-based field index `idx`.
    TupleSlot(usize),
}

/// Result of recursively decomposing a fairness or action subscript `sub`.
#[derive(Clone, Debug)]
pub(super) struct DecomposedSub {
    pub(super) buf_sub: BufSubKind,
    /// Pure computed subscript leaves mentioning `buf_var` (e.g. `Cardinality(R[1])`),
    /// each already verified tag-only and `push_prime_to_vars`-clean.
    pub(super) computed_leaves: Vec<Expr>,
    /// Pure subscript leaves not mentioning `buf_var` (e.g. core variables),
    /// each verified `push_prime_to_vars`-clean.
    pub(super) core_leaves: Vec<Expr>,
}

/// True iff every element of `elem_shape` belongs to `set_expr`, preserving
/// direct `Builtin::Times` arity for flat tuples (refusing nested Cartesian
/// products like `({1, 2} \X {1, 2}) \X {0}`) and proving exact multi-arm
/// coverage across same-schema record-set unions (refusing heterogeneous arms
/// or uncovered correlated field combinations).
pub(super) fn elem_shape_contained_in_set(elem_shape: &ElemShape, set_expr: &Expr, domains: &Domains) -> bool {
    let s = unwrap_tlc_eval(set_expr);
    if elem_shape.is_record {
        let mut map: BTreeMap<Arc<str>, Domain> = BTreeMap::new();
        for f in &elem_shape.fields {
            let FieldAccess::Record(name) = &f.access else { return false };
            map.insert(name.clone(), Domain::Atoms(f.atoms.clone()));
        }
        domains.belongs(&Domain::Record(map), s) || record_elem_shape_covered_by_union(elem_shape, s, domains)
    } else {
        let ExprKind::Builtin { op: B::Times, args } = &*s.kind else { return false };
        if args.len() != elem_shape.fields.len() {
            return false;
        }
        elem_shape.fields.iter().zip(args).all(|(f, arg)| domains.belongs(&Domain::Atoms(f.atoms.clone()), arg))
    }
}

fn flatten_cup_arms<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) -> bool {
    let u = unwrap_tlc_eval(e);
    if let ExprKind::Builtin { op: B::Cup, args } = &*u.kind {
        if args.len() == 2 {
            return flatten_cup_arms(&args[0], out) && flatten_cup_arms(&args[1], out);
        }
    }
    if out.len() >= MAX_UNION_ARMS {
        return false;
    }
    out.push(u);
    true
}

fn record_elem_shape_covered_by_union(elem_shape: &ElemShape, set_expr: &Expr, domains: &Domains) -> bool {
    let mut arms = Vec::new();
    if !flatten_cup_arms(set_expr, &mut arms) || arms.len() < 2 {
        return false;
    }
    let field_names: Vec<&Arc<str>> = match elem_shape
        .fields
        .iter()
        .map(|f| match &f.access {
            FieldAccess::Record(n) => Some(n),
            FieldAccess::Tuple(_) => None,
        })
        .collect::<Option<Vec<_>>>()
    {
        Some(ns) => ns,
        None => return false,
    };
    let mut boxes: Vec<Vec<BTreeSet<Atom>>> = Vec::with_capacity(arms.len());
    for arm in arms {
        let ExprKind::RecordSet(fs) = &*arm.kind else { return false };
        if fs.len() != field_names.len() {
            return false;
        }
        let mut arm_map: BTreeMap<&str, &Expr> = BTreeMap::new();
        for (k, v) in fs {
            if arm_map.insert(k.as_ref(), v).is_some() {
                return false;
            }
        }
        let mut arm_box = Vec::with_capacity(field_names.len());
        for (f, &name) in elem_shape.fields.iter().zip(&field_names) {
            let Some(&fset) = arm_map.get(name.as_ref()) else { return false };
            if let Some(arm_atoms) = domains.exact_set(fset) {
                let mut combined = f.atoms.clone();
                combined.extend(arm_atoms.iter().cloned());
                if !atoms_mutually_comparable(&combined) {
                    return false;
                }
                arm_box.push(f.atoms.intersection(&arm_atoms).cloned().collect());
            } else if domains.belongs(&Domain::Atoms(f.atoms.clone()), fset) {
                arm_box.push(f.atoms.clone());
            } else {
                return false;
            }
        }
        boxes.push(arm_box);
    }
    let rem: Vec<BTreeSet<Atom>> = elem_shape.fields.iter().map(|f| f.atoms.clone()).collect();
    let mut budget = MAX_COVER_NODES;
    box_covered_by_arms(&rem, &boxes, &mut budget)
}

fn box_covered_by_arms(rem: &[BTreeSet<Atom>], arms: &[Vec<BTreeSet<Atom>>], budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    let active: Vec<&Vec<BTreeSet<Atom>>> =
        arms.iter().filter(|arm| rem.iter().zip(arm.iter()).all(|(r, a)| r.iter().any(|x| a.contains(x)))).collect();
    if active.is_empty() {
        return false;
    }
    if active.iter().any(|arm| rem.iter().zip(arm.iter()).all(|(r, a)| r.is_subset(a))) {
        return true;
    }
    let Some(split_coord) = (0..rem.len()).find(|&ci| active.iter().any(|arm| !rem[ci].is_subset(&arm[ci]))) else {
        return false;
    };
    let mut classes: BTreeMap<Vec<bool>, BTreeSet<Atom>> = BTreeMap::new();
    for atom in &rem[split_coord] {
        let sig: Vec<bool> = active.iter().map(|arm| arm[split_coord].contains(atom)).collect();
        if !sig.iter().any(|&b| b) {
            return false;
        }
        classes.entry(sig).or_default().insert(atom.clone());
    }
    let active_owned: Vec<Vec<BTreeSet<Atom>>> = active.into_iter().cloned().collect();
    let mut next_rem = rem.to_vec();
    for cls in classes.into_values() {
        next_rem[split_coord] = cls;
        if !box_covered_by_arms(&next_rem, &active_owned, budget) {
            return false;
        }
    }
    true
}

/// True iff `conj` is inductively guaranteed on every reachable state by
/// `R ⊆ pool`, `DOMAIN R = idx_atoms`, and `elem_shape`.
pub(super) fn is_inductive_buf_conjunct(
    conj: &Expr,
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem_shape: &ElemShape,
    domains: &Domains,
) -> bool {
    let c = unwrap_tlc_eval(conj);
    match &*c.kind {
        ExprKind::Builtin { op, args } if args.len() == 2 => match (buf_shape, op) {
            (BufShape::Scalar, B::SubsetEq) if variable(&args[0], false) == Some(buf_var) => {
                matches_pool_pre(&args[1], pool) || elem_shape_contained_in_set(elem_shape, &args[1], domains)
            }
            (BufShape::Scalar, B::In) if variable(&args[0], false) == Some(buf_var) => {
                matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::Builtin { op: B::Subset, args: sargs }
                    if sargs.len() == 1
                        && (matches_pool_pre(&sargs[0], pool) || elem_shape_contained_in_set(elem_shape, &sargs[0], domains)))
            }
            (BufShape::Indexed { idx_atoms, .. }, B::In) if variable(&args[0], false) == Some(buf_var) => {
                let ExprKind::FnSet { domain, range } = &*unwrap_tlc_eval(&args[1]).kind else {
                    return false;
                };
                if domains.exact_set(domain).as_ref() != Some(idx_atoms) {
                    return false;
                }
                matches!(&*unwrap_tlc_eval(range).kind, ExprKind::Builtin { op: B::Subset, args: sargs }
                    if sargs.len() == 1
                        && (matches_pool_pre(&sargs[0], pool) || elem_shape_contained_in_set(elem_shape, &sargs[0], domains)))
            }
            (BufShape::Indexed { idx_atoms, .. }, B::Eq) => {
                let check_dom = |dom_e: &Expr, set_e: &Expr| {
                    matches!(&*unwrap_tlc_eval(dom_e).kind, ExprKind::Builtin { op: B::Domain, args: dargs }
                        if dargs.len() == 1 && variable(&dargs[0], false) == Some(buf_var))
                        && domains.exact_set(set_e).as_ref() == Some(idx_atoms)
                };
                check_dom(&args[0], &args[1]) || check_dom(&args[1], &args[0])
            }
            _ => false,
        },
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
            let BufShape::Indexed { idx_atoms, .. } = buf_shape else { return false };
            let bnd = &bounds[0];
            let BoundVars::Many(vs) = &bnd.vars else { return false };
            let [i_id] = vs.as_slice() else { return false };
            is_idx_bound_set(&bnd.set, buf_var, idx_atoms, domains)
                && is_indexed_entry_inductive_conjunct(body, buf_var, *i_id, pool, elem_shape, domains)
        }
        _ => false,
    }
}

fn is_idx_bound_set(set: &Expr, buf_var: VarId, idx_atoms: &BTreeSet<Atom>, domains: &Domains) -> bool {
    let s = unwrap_tlc_eval(set);
    match &*s.kind {
        ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 && variable(&args[0], false) == Some(buf_var) => true,
        _ => domains.exact_set(s).is_some_and(|a| a.is_subset(idx_atoms)),
    }
}

fn is_indexed_entry_inductive_conjunct(
    body: &Expr,
    buf_var: VarId,
    i_id: LocalId,
    pool: &PoolSpec,
    elem_shape: &ElemShape,
    domains: &Domains,
) -> bool {
    let u = unwrap_tlc_eval(body);
    let ExprKind::Builtin { op, args } = &*u.kind else { return false };
    if args.len() != 2 {
        return false;
    }
    let is_ri = matches!(
        &*unwrap_tlc_eval(&args[0]).kind,
        ExprKind::FnApp { func, args: fargs }
            if variable(unwrap_tlc_eval(func), false) == Some(buf_var)
                && fargs.len() == 1
                && matches!(&*unwrap_tlc_eval(&fargs[0]).kind, ExprKind::Local(l) if *l == i_id)
    );
    if !is_ri {
        return false;
    }
    match op {
        B::SubsetEq => matches_pool_pre(&args[1], pool) || elem_shape_contained_in_set(elem_shape, &args[1], domains),
        B::In => matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::Builtin { op: B::Subset, args: sargs }
            if sargs.len() == 1
                && (matches_pool_pre(&sargs[0], pool) || elem_shape_contained_in_set(elem_shape, &sargs[0], domains))),
        _ => false,
    }
}

/// Forward-discharge inductively proved `R ⊆ B` and `TypeOK` domain-membership
/// conjuncts from a state predicate, returning the remaining conjuncts that
/// must pass [`verify_tag_only_reads`].
pub(super) fn discharge_state_preds(ctx: &ObsCtx<'_>, pred: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut conjs = Vec::new();
    flatten_conjuncts(pred, &mut conjs);
    for conj in conjs {
        if is_inductive_buf_conjunct(conj, ctx.buf_var, ctx.buf_shape, ctx.pool, ctx.elem_shape, ctx.domains) {
            continue;
        }
        if let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &*unwrap_tlc_eval(conj).kind {
            if let BufShape::Indexed { idx_atoms, .. } = ctx.buf_shape {
                if bounds.len() == 1 {
                    if let BoundVars::Many(vs) = &bounds[0].vars {
                        if vs.len() == 1 && is_idx_bound_set(&bounds[0].set, ctx.buf_var, idx_atoms, ctx.domains) {
                            let i_id = vs[0];
                            let mut body_conjs = Vec::new();
                            flatten_conjuncts(body, &mut body_conjs);
                            let total = body_conjs.len();
                            let rem: Vec<Expr> = body_conjs
                                .into_iter()
                                .filter(|c| {
                                    !is_indexed_entry_inductive_conjunct(c, ctx.buf_var, i_id, ctx.pool, ctx.elem_shape, ctx.domains)
                                })
                                .cloned()
                                .collect();
                            if rem.is_empty() {
                                continue;
                            }
                            if rem.len() < total {
                                let new_body =
                                    if rem.len() == 1 { rem.into_iter().next().unwrap() } else { Expr::new(ExprKind::And(rem), body.span) };
                                out.push(Expr::new(
                                    ExprKind::Quant { kind: QuantKind::Forall, bounds: bounds.clone(), body: new_body },
                                    conj.span,
                                ));
                                continue;
                            }
                        }
                    }
                }
            }
        }
        out.push(conj.clone());
    }
    out
}

/// True iff `action` (under optional subscript `sub_opt`) denotes the exact
/// same non-stuttering steps as `next_norm` AND every dropped action-side
/// stuttering branch satisfies both tag-only observation (recording accessed
/// buffer fields into `observed`) and strict totality (including its bounds).
pub(super) fn verify_step_equiv_next(
    ctx: &ObsCtx<'_>,
    action: &Expr,
    sub_opt: Option<&Expr>,
    next_norm: &Expr,
    check_env: &CheckEnv,
    observed: &mut BTreeSet<usize>,
) -> bool {
    if expr_alpha_eq(action, next_norm) {
        return true;
    }
    let Some(sub) = sub_opt else { return false };
    let Some(dropped) = action_equiv_next_under_sub(action, next_norm, ctx.next_branches, sub) else {
        return false;
    };
    if dropped.is_empty() {
        return true;
    }
    let Some(tc) = ctx.totality else { return false };
    let empty_locals = BTreeMap::new();
    let renv = ReadEnv { elem_locals: &empty_locals, subset_binder: None, subset_disjoint: false, check_env };
    let mut tmp_obs = observed.clone();
    for branch_expr in &dropped {
        if !verify_tag_only_reads(ctx, branch_expr, true, &renv, &mut tmp_obs) {
            return false;
        }
        if !tc.check_form_total(branch_expr, true, false, check_env) {
            return false;
        }
    }
    *observed = tmp_obs;
    true
}

/// Verify an action predicate (`ACTION_CONSTRAINT`, `action_props`, or temporal
/// action/fairness body), decomposing `BoxAction`/`AngleAction` subscripts and
/// checking tag-only reads on the action body.
pub(super) fn verify_action_pred(ctx: &ObsCtx<'_>, expr: &Expr, next_norm: &Expr, observed: &mut BTreeSet<usize>) -> bool {
    verify_action_pred_env(ctx, expr, next_norm, &ctx.base_env, observed)
}

fn verify_action_pred_env(ctx: &ObsCtx<'_>, expr: &Expr, next_norm: &Expr, check_env: &CheckEnv, observed: &mut BTreeSet<usize>) -> bool {
    let e = unwrap_tlc_eval(expr);
    if expr_alpha_eq(e, next_norm) {
        return true;
    }
    match &*e.kind {
        ExprKind::And(es) => {
            let mut env = check_env.clone();
            for x in es {
                if !verify_action_pred_env(ctx, x, next_norm, &env, observed) {
                    return false;
                }
                if !mentions_phase_var(x, true) {
                    if let Some(tc) = ctx.totality {
                        tc.apply_positive_fact(x, false, &mut env);
                    }
                }
            }
            true
        }
        ExprKind::Or(es) => {
            let mut env = check_env.clone();
            for x in es {
                if !verify_action_pred_env(ctx, x, next_norm, &env, observed) {
                    return false;
                }
                if !mentions_phase_var(x, true) {
                    if let Some(tc) = ctx.totality {
                        tc.apply_negative_fact(x, false, &mut env);
                    }
                }
            }
            true
        }
        ExprKind::BoxAction { action, sub } | ExprKind::AngleAction { action, sub } => {
            let Some(decomp) = decompose_fair_subscript(ctx, sub, observed) else { return false };
            if decomp.buf_sub.is_active() && !ctx.all_steps_preserve_buf_eq {
                return false;
            }
            if verify_step_equiv_next(ctx, action, Some(sub), next_norm, check_env, observed) {
                return true;
            }
            verify_action_pred_env(ctx, action, next_norm, check_env, observed)
        }
        _ => {
            let empty = BTreeMap::new();
            let renv = ReadEnv { elem_locals: &empty, subset_binder: None, subset_disjoint: false, check_env };
            verify_tag_only_reads(ctx, e, true, &renv, observed)
        }
    }
}

/// Recursively decompose a fairness or action subscript `sub` (flattening
/// nested tuples), separating bare buffer leaves (`R` or constant `R[c]`) from
/// retained/computed leaves (`Cardinality(R[1])`, core variables, etc.) while
/// checking every retained/computed leaf with `temporal_util::push_prime_to_vars`.
pub(super) fn decompose_fair_subscript(ctx: &ObsCtx<'_>, sub: &Expr, observed: &mut BTreeSet<usize>) -> Option<DecomposedSub> {
    let mut whole = false;
    let mut indices: BTreeSet<usize> = BTreeSet::new();
    let mut computed_leaves: Vec<Expr> = Vec::new();
    let mut core_leaves: Vec<Expr> = Vec::new();
    decompose_sub_rec(ctx, sub, 0, &mut whole, &mut indices, &mut computed_leaves, &mut core_leaves, observed)?;
    let buf_sub = if whole {
        BufSubKind::Whole
    } else if !indices.is_empty() {
        BufSubKind::Indices(indices.into_iter().collect())
    } else {
        BufSubKind::None
    };
    Some(DecomposedSub { buf_sub, computed_leaves, core_leaves })
}

#[allow(clippy::too_many_arguments)]
fn decompose_sub_rec(
    ctx: &ObsCtx<'_>,
    e: &Expr,
    depth: usize,
    whole: &mut bool,
    indices: &mut BTreeSet<usize>,
    computed_leaves: &mut Vec<Expr>,
    core_leaves: &mut Vec<Expr>,
    observed: &mut BTreeSet<usize>,
) -> Option<()> {
    if depth > MAX_OBS_DEPTH {
        return None;
    }
    let u = unwrap_tlc_eval(e);
    if let ExprKind::Tuple(es) = &*u.kind {
        for x in es {
            decompose_sub_rec(ctx, x, depth + 1, whole, indices, computed_leaves, core_leaves, observed)?;
        }
        return Some(());
    }
    if variable(u, false) == Some(ctx.buf_var) {
        *whole = true;
        return Some(());
    }
    if let ExprKind::FnApp { func, args } = &*u.kind {
        if variable(unwrap_tlc_eval(func), false) == Some(ctx.buf_var) && args.len() == 1 {
            if let BufShape::Indexed { .. } = ctx.buf_shape {
                let atom = ctx.domains.atom_value(&args[0])?;
                let pos = ctx.buf_shape.idx_pos(&atom)?;
                indices.insert(pos);
                return Some(());
            }
            return None;
        }
    }
    let _primed = push_prime_to_vars(u)?;
    if mentions_var(u, ctx.buf_var) {
        let empty = BTreeMap::new();
        let renv = ReadEnv { elem_locals: &empty, subset_binder: None, subset_disjoint: false, check_env: &ctx.base_env };
        if !verify_tag_only_reads(ctx, u, false, &renv, observed) {
            return None;
        }
        computed_leaves.push(u.clone());
    } else {
        core_leaves.push(u.clone());
    }
    Some(())
}

struct VerifyScope<'a> {
    ctx: &'a ObsCtx<'a>,
    allow_prime: bool,
    observed: &'a mut BTreeSet<usize>,
}

/// Verify that every occurrence of `ctx.buf_var` (and any `elem_locals` /
/// `subset_binder`) inside `expr` depends solely on per-tag bucket counts,
/// enforcing strict `TotalityChecker` verification on buffer-iterating
/// quantifiers, filters, and maps so concrete iteration order cannot mask
/// runtime errors, and recording accessed field indices into `observed`.
pub(super) fn verify_tag_only_reads(
    ctx: &ObsCtx<'_>,
    expr: &Expr,
    allow_prime: bool,
    env: &ReadEnv<'_>,
    observed: &mut BTreeSet<usize>,
) -> bool {
    let mut scope = VerifyScope { ctx, allow_prime, observed };
    verify_rec(&mut scope, expr, env, 0)
}

/// Verify a top-level buffer-set reference (such as a hoisted `Next` existential
/// guard bound `m \in rcvd[p]`) for tag-only reads and filter totality.
pub(super) fn verify_buf_set_ref_top(
    ctx: &ObsCtx<'_>,
    bsr: &BufSetRef<'_>,
    raw_arg: &Expr,
    allow_prime: bool,
    env: &ReadEnv<'_>,
    observed: &mut BTreeSet<usize>,
) -> bool {
    let mut scope = VerifyScope { ctx, allow_prime, observed };
    verify_buf_set_ref(&mut scope, bsr, raw_arg, env, 0)
}

fn verify_rec(scope: &mut VerifyScope<'_>, expr: &Expr, env: &ReadEnv<'_>, depth: usize) -> bool {
    if depth > MAX_OBS_DEPTH {
        return false;
    }
    let e = unwrap_tlc_eval(expr);
    if let Some((l, fi)) = match_elem_field_access(e, scope.ctx.elem_shape, Some(scope.ctx.domains)) {
        if env.elem_locals.get(&l) == Some(&ElemLocal::Whole) {
            scope.observed.insert(fi);
            return true;
        }
    }
    if let Some(ok) = check_buf_consumer(scope, e, env, depth) {
        return ok;
    }
    let next = depth + 1;
    match &*e.kind {
        ExprKind::Num(_)
        | ExprKind::BigNum(_)
        | ExprKind::Decimal(_)
        | ExprKind::Str(_)
        | ExprKind::Bool(_)
        | ExprKind::Const(_)
        | ExprKind::CfgLiteral(_)
        | ExprKind::At => true,
        ExprKind::Var(v) => *v != scope.ctx.buf_var,
        ExprKind::Local(l) => {
            if env.subset_binder == Some(*l) {
                return false;
            }
            match env.elem_locals.get(l) {
                None => true,
                Some(ElemLocal::TupleSlot(fi)) => {
                    scope.observed.insert(*fi);
                    true
                }
                Some(ElemLocal::Whole) => false,
            }
        }
        ExprKind::InstVar { .. }
        | ExprKind::Apply { .. }
        | ExprKind::OpArg(_)
        | ExprKind::Let { .. }
        | ExprKind::QuantUnbounded { .. }
        | ExprKind::TemporalQuant { .. }
        | ExprKind::BoxAction { .. }
        | ExprKind::AngleAction { .. }
        | ExprKind::Fairness { .. } => false,
        ExprKind::Builtin { op, args } => match op {
            B::Prime if scope.allow_prime && args.len() == 1 => {
                if let ExprKind::Var(v) = &*unwrap_tlc_eval(&args[0]).kind {
                    return *v != scope.ctx.buf_var;
                }
                let Some(pushed) = push_prime_to_vars(&args[0]) else { return false };
                verify_rec(scope, &pushed, env, next)
            }
            B::Enabled if args.len() == 1 => {
                !mentions_var(&args[0], scope.ctx.buf_var)
                    && env.elem_locals.keys().all(|l| !mentions_local(&args[0], *l))
                    && env.subset_binder.is_none_or(|s| !mentions_local(&args[0], s))
            }
            B::Implies if args.len() == 2 => {
                if !verify_rec(scope, &args[0], env, next) {
                    return false;
                }
                let mut rhs_ce = env.check_env.clone();
                if !mentions_phase_var(&args[0], true) {
                    if let Some(tc) = scope.ctx.totality {
                        tc.apply_positive_fact(&args[0], false, &mut rhs_ce);
                    }
                }
                let rhs_env = ReadEnv { check_env: &rhs_ce, ..*env };
                verify_rec(scope, &args[1], &rhs_env, next)
            }
            _ if is_pure_state_builtin(*op) => args.iter().all(|a| verify_rec(scope, a, env, next)),
            _ => false,
        },
        _ => verify_compound(scope, e, env, next),
    }
}

fn verify_compound(scope: &mut VerifyScope<'_>, e: &Expr, env: &ReadEnv<'_>, next: usize) -> bool {
    match &*e.kind {
        ExprKind::And(es) => {
            let mut ce = env.check_env.clone();
            for x in es {
                let cur_env = ReadEnv { check_env: &ce, ..*env };
                if !verify_rec(scope, x, &cur_env, next) {
                    return false;
                }
                if !mentions_phase_var(x, true) {
                    if let Some(tc) = scope.ctx.totality {
                        tc.apply_positive_fact(x, false, &mut ce);
                    }
                }
            }
            true
        }
        ExprKind::Or(es) => {
            let mut ce = env.check_env.clone();
            for x in es {
                let cur_env = ReadEnv { check_env: &ce, ..*env };
                if !verify_rec(scope, x, &cur_env, next) {
                    return false;
                }
                if !mentions_phase_var(x, true) {
                    if let Some(tc) = scope.ctx.totality {
                        tc.apply_negative_fact(x, false, &mut ce);
                    }
                }
            }
            true
        }
        ExprKind::Tuple(es) | ExprKind::SetEnum(es) => es.iter().all(|x| verify_rec(scope, x, env, next)),
        ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.iter().all(|(_, v)| verify_rec(scope, v, env, next)),
        ExprKind::Field { record, .. } => verify_rec(scope, record, env, next),
        ExprKind::FnApp { func, args } => verify_rec(scope, func, env, next) && args.iter().all(|a| verify_rec(scope, a, env, next)),
        ExprKind::FnSet { domain, range } => verify_rec(scope, domain, env, next) && verify_rec(scope, range, env, next),
        ExprKind::If { cond, then, els } => {
            if !verify_rec(scope, cond, env, next) {
                return false;
            }
            let (mut then_ce, mut els_ce) = (env.check_env.clone(), env.check_env.clone());
            if !mentions_phase_var(cond, true) {
                if let Some(tc) = scope.ctx.totality {
                    tc.apply_positive_fact(cond, false, &mut then_ce);
                    tc.apply_negative_fact(cond, false, &mut els_ce);
                }
            }
            verify_rec(scope, then, &ReadEnv { check_env: &then_ce, ..*env }, next)
                && verify_rec(scope, els, &ReadEnv { check_env: &els_ce, ..*env }, next)
        }
        ExprKind::Case { arms, other } => {
            let mut rem_ce = env.check_env.clone();
            for (c, b) in arms {
                if !verify_rec(scope, c, &ReadEnv { check_env: &rem_ce, ..*env }, next) {
                    return false;
                }
                let mut arm_ce = rem_ce.clone();
                if !mentions_phase_var(c, true) {
                    if let Some(tc) = scope.ctx.totality {
                        tc.apply_positive_fact(c, false, &mut arm_ce);
                    }
                }
                if !verify_rec(scope, b, &ReadEnv { check_env: &arm_ce, ..*env }, next) {
                    return false;
                }
                if !mentions_phase_var(c, true) {
                    if let Some(tc) = scope.ctx.totality {
                        tc.apply_negative_fact(c, false, &mut rem_ce);
                    }
                }
            }
            other.as_ref().is_none_or(|o| verify_rec(scope, o, &ReadEnv { check_env: &rem_ce, ..*env }, next))
        }
        ExprKind::Except { base, updates } => {
            if !verify_rec(scope, base, env, next) {
                return false;
            }
            for (path, val) in updates {
                for key in path {
                    if let ExceptKey::Index(ixs) = key {
                        if !ixs.iter().all(|x| verify_rec(scope, x, env, next)) {
                            return false;
                        }
                    }
                }
                if !verify_rec(scope, val, env, next) {
                    return false;
                }
            }
            true
        }
        ExprKind::Lambda { params, body } => {
            let mut inner = env.elem_locals.clone();
            for p in params {
                inner.remove(p);
            }
            let sub_b = env.subset_binder.filter(|s| !params.contains(s));
            verify_rec(scope, body, &ReadEnv { elem_locals: &inner, subset_binder: sub_b, ..*env }, next)
        }
        ExprKind::Choose { vars, set, body } => {
            let Some(s) = set else { return false };
            if !verify_rec(scope, s, env, next) {
                return false;
            }
            let (inner, sub_b) = shadow_locals(env.elem_locals, env.subset_binder, vars);
            let mut inner_ce = env.check_env.clone();
            if let Some(tc) = scope.ctx.totality {
                let bnd = Bound { vars: vars.clone(), set: s.clone() };
                let _ = tc.bind_bound_into_env(&bnd, false, &mut inner_ce);
            }
            verify_rec(scope, body, &ReadEnv { elem_locals: &inner, subset_binder: sub_b, check_env: &inner_ce, ..*env }, next)
        }
        ExprKind::SetFilter { bound, pred } => {
            if !verify_rec(scope, &bound.set, env, next) {
                return false;
            }
            let (inner, sub_b) = shadow_locals(env.elem_locals, env.subset_binder, &bound.vars);
            let mut inner_ce = env.check_env.clone();
            if let Some(tc) = scope.ctx.totality {
                let _ = tc.bind_bound_into_env(bound, false, &mut inner_ce);
            }
            verify_rec(scope, pred, &ReadEnv { elem_locals: &inner, subset_binder: sub_b, check_env: &inner_ce, ..*env }, next)
        }
        ExprKind::FnConstruct { bounds, body } => verify_scoped_bounds(scope, None, bounds, body, env, next),
        ExprKind::Quant { bounds, body, .. } => verify_scoped_bounds(scope, Some((e, true)), bounds, body, env, next),
        ExprKind::SetMap { expr, bounds } => verify_scoped_bounds(scope, Some((e, false)), bounds, expr, env, next),
        _ => false,
    }
}

fn check_buf_consumer(scope: &mut VerifyScope<'_>, e: &Expr, env: &ReadEnv<'_>, depth: usize) -> Option<bool> {
    let next = depth + 1;
    let ExprKind::Builtin { op, args } = &*e.kind else { return None };
    match (op, args.as_slice()) {
        (B::Domain, [arg]) if matches!(scope.ctx.buf_shape, BufShape::Indexed { .. }) => {
            let a = unwrap_tlc_eval(arg);
            if variable(a, false) == Some(scope.ctx.buf_var) || (scope.allow_prime && variable(a, true) == Some(scope.ctx.buf_var)) {
                return Some(true);
            }
            None
        }
        (B::Cardinality | B::IsFiniteSet, [arg]) => {
            let bsr = match_buf_set_ref(scope.ctx.buf_var, scope.ctx.buf_shape, arg, scope.allow_prime)?;
            Some(verify_buf_set_ref(scope, &bsr, arg, env, next))
        }
        (B::Eq | B::Neq, [a, b]) => {
            let (non_empty_side, is_empty_cmp) = if is_empty_set_expr(a) {
                (b, true)
            } else if is_empty_set_expr(b) {
                (a, true)
            } else {
                (a, false)
            };
            if is_empty_cmp {
                if let Some(s_id) = env.subset_binder {
                    if env.subset_disjoint && matches!(&*unwrap_tlc_eval(non_empty_side).kind, ExprKind::Local(l) if *l == s_id) {
                        return Some(true);
                    }
                }
                if let Some(bsr) = match_buf_set_ref(scope.ctx.buf_var, scope.ctx.buf_shape, non_empty_side, scope.allow_prime) {
                    return Some(verify_buf_set_ref(scope, &bsr, non_empty_side, env, next));
                }
            }
            if scope.allow_prime && scope.ctx.all_steps_preserve_buf_eq {
                let a_pre = variable(unwrap_tlc_eval(a), false) == Some(scope.ctx.buf_var);
                let a_post = variable(unwrap_tlc_eval(a), true) == Some(scope.ctx.buf_var);
                let b_pre = variable(unwrap_tlc_eval(b), false) == Some(scope.ctx.buf_var);
                let b_post = variable(unwrap_tlc_eval(b), true) == Some(scope.ctx.buf_var);
                if (a_post && b_pre) || (a_pre && b_post) {
                    return Some(true);
                }
            }
            None
        }
        (B::Unchanged, [arg]) if scope.allow_prime => {
            let mentions_hidden_local =
                env.elem_locals.keys().any(|l| mentions_local(arg, *l)) || env.subset_binder.is_some_and(|s| mentions_local(arg, s));
            if !mentions_var(arg, scope.ctx.buf_var) && !mentions_hidden_local {
                return Some(true);
            }
            if mentions_hidden_local {
                return Some(false);
            }
            let Some(decomp) = decompose_fair_subscript(scope.ctx, arg, scope.observed) else {
                return Some(false);
            };
            Some(!decomp.buf_sub.is_active() || scope.ctx.all_steps_preserve_buf_eq)
        }
        _ => None,
    }
}

fn verify_scoped_bounds(
    scope: &mut VerifyScope<'_>,
    buf_bound_whole: Option<(&Expr, bool)>,
    bounds: &[Bound],
    body: &Expr,
    env: &ReadEnv<'_>,
    depth: usize,
) -> bool {
    let mut inner = env.elem_locals.clone();
    let mut sub_b = env.subset_binder;
    let mut inner_ce = env.check_env.clone();
    let mut has_buf_bound = false;
    for b in bounds {
        let cur_env = ReadEnv { elem_locals: &inner, subset_binder: sub_b, subset_disjoint: env.subset_disjoint, check_env: &inner_ce };
        if buf_bound_whole.is_some() {
            if let Some(bsr) = match_buf_set_ref(scope.ctx.buf_var, scope.ctx.buf_shape, &b.set, scope.allow_prime) {
                has_buf_bound = true;
                if !verify_buf_set_ref(scope, &bsr, &b.set, &cur_env, depth) {
                    return false;
                }
                if !bind_elem_locals(&mut inner, &mut sub_b, &b.vars, scope.ctx.elem_shape) {
                    return false;
                }
                if let Some(tc) = scope.ctx.totality {
                    let _ = tc.bind_bound_into_env(b, false, &mut inner_ce);
                }
                continue;
            }
        }
        if !verify_rec(scope, &b.set, &cur_env, depth) {
            return false;
        }
        let (next_inner, next_sub) = shadow_locals(&inner, sub_b, &b.vars);
        inner = next_inner;
        sub_b = next_sub;
        if let Some(tc) = scope.ctx.totality {
            let _ = tc.bind_bound_into_env(b, false, &mut inner_ce);
        }
    }
    let body_env = ReadEnv { elem_locals: &inner, subset_binder: sub_b, subset_disjoint: env.subset_disjoint, check_env: &inner_ce };
    if !verify_rec(scope, body, &body_env, depth) {
        return false;
    }
    if has_buf_bound {
        let Some(tc) = scope.ctx.totality else { return false };
        if let Some((whole, is_quant)) = buf_bound_whole {
            let total_ok = if is_quant {
                tc.check_form_total(whole, scope.allow_prime, false, env.check_env)
            } else {
                tc.check_expr_total_shape_with_prime(whole, scope.allow_prime, env.check_env).is_some()
            };
            if !total_ok {
                return false;
            }
        }
    }
    true
}

pub(super) fn bind_elem_locals(
    elem_locals: &mut BTreeMap<LocalId, ElemLocal>,
    subset_binder: &mut Option<LocalId>,
    vars: &BoundVars,
    elem_shape: &ElemShape,
) -> bool {
    match vars {
        BoundVars::Many(ids) => {
            for &id in ids {
                if *subset_binder == Some(id) {
                    *subset_binder = None;
                }
                elem_locals.insert(id, ElemLocal::Whole);
            }
            true
        }
        BoundVars::Tuple(ids) => {
            if elem_shape.is_record || ids.len() != elem_shape.fields.len() {
                return false;
            }
            for (slot, &id) in ids.iter().enumerate() {
                if *subset_binder == Some(id) {
                    *subset_binder = None;
                }
                elem_locals.insert(id, ElemLocal::TupleSlot(slot));
            }
            true
        }
    }
}

pub(super) fn shadow_locals(
    elem_locals: &BTreeMap<LocalId, ElemLocal>,
    subset_binder: Option<LocalId>,
    vars: &BoundVars,
) -> (BTreeMap<LocalId, ElemLocal>, Option<LocalId>) {
    let mut inner = elem_locals.clone();
    let mut sub_b = subset_binder;
    for id in vars.locals() {
        inner.remove(id);
        if sub_b == Some(*id) {
            sub_b = None;
        }
    }
    (inner, sub_b)
}

fn verify_buf_set_ref(scope: &mut VerifyScope<'_>, bsr: &BufSetRef<'_>, raw_arg: &Expr, env: &ReadEnv<'_>, depth: usize) -> bool {
    if let Some(ix) = bsr.idx {
        if !verify_rec(scope, ix, env, depth) {
            return false;
        }
    }
    let mut filter_ce = env.check_env.clone();
    let elem_sh = scope.ctx.totality.and_then(|tc| tc.var_buf_elem_shape(scope.ctx.buf_var));
    for &(vars, pred) in bsr.filters.iter().rev() {
        let mut inner = env.elem_locals.clone();
        let mut sub_b = env.subset_binder;
        if !bind_elem_locals(&mut inner, &mut sub_b, vars, scope.ctx.elem_shape) {
            return false;
        }
        if let Some(ref es) = elem_sh {
            bind_elem_shape_into_env(&mut filter_ce, vars, es);
        }
        let fenv = ReadEnv { elem_locals: &inner, subset_binder: sub_b, subset_disjoint: env.subset_disjoint, check_env: &filter_ce };
        if !verify_rec(scope, pred, &fenv, depth) {
            return false;
        }
    }
    if !bsr.filters.is_empty() {
        let Some(tc) = scope.ctx.totality else { return false };
        if tc.check_expr_total_shape_with_prime(raw_arg, scope.allow_prime, env.check_env).is_none() {
            return false;
        }
    }
    let _ = bsr.primed;
    true
}

fn bind_elem_shape_into_env(env: &mut CheckEnv, vars: &BoundVars, elem: &super::super::sym_totality::Shape) {
    match vars {
        BoundVars::Many(ids) => {
            for &id in ids {
                env.bind_local(id, elem.clone(), None);
            }
        }
        BoundVars::Tuple(ids) => {
            if let super::super::sym_totality::Shape::Tuple(ts) = elem {
                for (&id, sh) in ids.iter().zip(ts.iter()) {
                    env.bind_local(id, sh.clone(), None);
                }
            }
        }
    }
}

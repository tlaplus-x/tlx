//! Capture-avoiding state-variable / record-field substitution, totality-gated
//! non-negativity simplification, and post-`DerivedState` residual rewriting.
//!
//! Pure constant folding (`simplify_derived_expr`) is owned by
//! `phase::const_fold`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit, Program};

pub(in crate::optimize::phase) use super::super::const_fold::simplify_derived_expr;
use super::super::{
    collect_free_locals, collect_phase_vars,
    const_fold::{const_int, const_prim, const_set_elems, ConstPrim},
    erasure::record_fields::{decompose_exact_record, is_var_field_read, rewrite_record_domains},
    expr_alpha_eq,
    sym_totality::{CheckEnv, ConstInfo, Shape, TotalityChecker},
    try_subst_local, variable, Branch, CheckSpec, OwnedCheckSpec,
};
use super::{analyze::extract_next_bindings, DerivedPlan, DerivedSlot};

pub(super) const MAX_EVAL_DEPTH: usize = 64;
const MAX_SUBST_NODES: usize = 16_384;

/// Build a [`CheckEnv`] binding every value-bound local from `bounds` whose set
/// expression has a proved finite set shape under `totality`.
pub(super) fn env_from_bounds(totality: &TotalityChecker<'_>, bounds: &[Bound]) -> CheckEnv {
    let mut env = CheckEnv::default();
    for b in bounds {
        if let BoundVars::Many(ids) = &b.vars {
            if let Some(Shape::Set { elem, .. }) = totality.check_expr_total_shape_with_prime(&b.set, false, &env) {
                for &id in ids {
                    env.bind_local(id, (*elem).clone(), None);
                }
            }
        }
    }
    env
}

/// Extract `(local, Some(domain_set))` entries from branch-level `Bound`s for
/// domain-checked beta-reduction at substitution sites.
pub(super) fn domains_from_bounds(bounds: &[Bound]) -> Vec<(LocalId, Option<Expr>)> {
    let mut out = Vec::new();
    for b in bounds {
        match &b.vars {
            BoundVars::Many(ids) => {
                for &id in ids {
                    out.push((id, Some(b.set.clone())));
                }
            }
            BoundVars::Tuple(ids) => {
                for &id in ids {
                    out.push((id, None));
                }
            }
        }
    }
    out
}

/// Like [`simplify_derived_expr`], additionally folding non-negativity
/// identities (`0 > Cardinality(s) -> FALSE`, `Cardinality(s) < 0`,
/// `0 > Len(s)`, `Len(s) < 0`) ONLY when `totality` proves the `Cardinality` /
/// `Len` subexpression total under `env`.
pub(super) fn simplify_total_derived_expr(
    e: &Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    totality: &TotalityChecker<'_>,
    env: &CheckEnv,
) -> Expr {
    let base = simplify_derived_expr(e, const_info);
    simplify_nonneg_cmp(&base, const_info, totality, env, 0)
}

fn is_proved_nonneg_int_expr(
    e: &Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    totality: &TotalityChecker<'_>,
    env: &CheckEnv,
) -> bool {
    if let Some(n) = const_int(e, const_info) {
        return n >= 0;
    }
    matches!(
        &*e.kind,
        ExprKind::Builtin { op: B::Cardinality | B::Len, args } if args.len() == 1
    ) && totality.check_expr_total_shape_with_prime(e, false, env).is_some()
}

fn simplify_nonneg_cmp(
    e: &Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    totality: &TotalityChecker<'_>,
    env: &CheckEnv,
    depth: usize,
) -> Expr {
    if depth >= MAX_EVAL_DEPTH {
        return e.clone();
    }
    let span = e.span;
    let mut rebuilt = Expr::new((*e.kind).clone(), span);
    visit::children_mut(&mut rebuilt, &mut |c| *c = simplify_nonneg_cmp(c, const_info, totality, env, depth + 1));
    match &*rebuilt.kind {
        ExprKind::Builtin { op: B::Gt, args } if args.len() == 2 => {
            if const_int(&args[0], const_info).is_some_and(|n| n <= 0) && is_proved_nonneg_int_expr(&args[1], const_info, totality, env) {
                return Expr::new(ExprKind::Bool(false), span);
            }
        }
        ExprKind::Builtin { op: B::Lt, args } if args.len() == 2 => {
            if is_proved_nonneg_int_expr(&args[0], const_info, totality, env) && const_int(&args[1], const_info).is_some_and(|n| n <= 0) {
                return Expr::new(ExprKind::Bool(false), span);
            }
        }
        ExprKind::Builtin { op: B::Ge, args } if args.len() == 2 => {
            if is_proved_nonneg_int_expr(&args[0], const_info, totality, env) && const_int(&args[1], const_info).is_some_and(|n| n <= 0) {
                return Expr::new(ExprKind::Bool(true), span);
            }
        }
        ExprKind::Builtin { op: B::Le, args } if args.len() == 2 => {
            if const_int(&args[0], const_info).is_some_and(|n| n <= 0) && is_proved_nonneg_int_expr(&args[1], const_info, totality, env) {
                return Expr::new(ExprKind::Bool(true), span);
            }
        }
        _ => {}
    }
    rebuilt
}

/// Whether `arg` is proved total and a member of `domain_set`, either because
/// `arg` is a value-bound local whose innermost enclosing domain alpha-equals
/// `domain_set`, or because `arg` is a constant primitive statically contained
/// in the homogeneous constant set `domain_set`.
fn arg_in_domain(
    arg: &Expr,
    domain_set: &Expr,
    bound_domains: &[(LocalId, Option<Expr>)],
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
) -> bool {
    if let ExprKind::Local(lid) = &*arg.kind {
        if let Some((_, Some(dom))) = bound_domains.iter().rev().find(|(id, _)| *id == *lid) {
            return expr_alpha_eq(&simplify_derived_expr(dom, const_info), &simplify_derived_expr(domain_set, const_info));
        }
        return false;
    }
    let Some(prim) = const_prim(arg, const_info) else {
        return false;
    };
    if let Some(elems) = const_set_elems(domain_set, const_info) {
        return elems.contains(&prim);
    }
    if let (ConstPrim::Int(n), ExprKind::Builtin { op: B::DotDot, args }) = (prim, &*domain_set.kind) {
        if args.len() == 2 {
            if let (Some(lo), Some(hi)) = (const_int(&args[0], const_info), const_int(&args[1], const_info)) {
                return lo <= n && n <= hi;
            }
        }
    }
    false
}

fn no_local_capture(rep: &Expr, shadowed: &[LocalId]) -> bool {
    if shadowed.is_empty() {
        return true;
    }
    let mut free = BTreeSet::new();
    collect_free_locals(rep, &mut free);
    !free.iter().any(|l| shadowed.contains(l))
}

/// Configuration for [`subst_state_vars_with`].
pub(super) struct SubstOpts<'a> {
    pub(super) const_info: &'a BTreeMap<ConstId, ConstInfo<'a>>,
    pub(super) initial_domains: &'a [(LocalId, Option<Expr>)],
    /// Variables whose substituted single-key `[m EXCEPT ![a] = v]` update is
    /// already proved in-domain at `a` (e.g., `same_key_kmaps` in a verified
    /// `KeyedMap` `PointUpdate` or core variables in a proved-total `f(C)`).
    pub(super) verified_except_vars: Option<&'a BTreeSet<VarId>>,
}

/// Plain capture-avoiding substitution without beta-reduction or `EXCEPT`
/// folding.
pub(super) fn subst_state_vars(e: &Expr, unprimed: &BTreeMap<VarId, Expr>, primed: &BTreeMap<VarId, Expr>) -> Option<Expr> {
    let empty_consts = BTreeMap::new();
    let opts = SubstOpts { const_info: &empty_consts, initial_domains: &[], verified_except_vars: None };
    subst_state_vars_with(e, unprimed, primed, &opts)
}

/// Capture-avoiding state-variable substitution with domain-checked
/// beta-reduction at substituted `FnApp(Var(v), [arg])` sites (when `arg` is
/// proved in `S` via `initial_domains` / nested binders / constant membership)
/// and optional in-domain `EXCEPT` folding for `verified_except_vars`.
pub(super) fn subst_state_vars_with(
    e: &Expr,
    unprimed: &BTreeMap<VarId, Expr>,
    primed: &BTreeMap<VarId, Expr>,
    opts: &SubstOpts<'_>,
) -> Option<Expr> {
    let mut budget = MAX_SUBST_NODES;
    let mut domains = opts.initial_domains.to_vec();
    subst_state_vars_rec(e, unprimed, primed, opts, &mut Vec::new(), &mut domains, false, 0, &mut budget)
}

fn push_bound_domains(bounds: &[Bound], domains: &mut Vec<(LocalId, Option<Expr>)>) {
    for b in bounds {
        match &b.vars {
            BoundVars::Many(ids) => {
                for &id in ids {
                    domains.push((id, Some(b.set.clone())));
                }
            }
            BoundVars::Tuple(ids) => {
                for &id in ids {
                    domains.push((id, None));
                }
            }
        }
    }
}

/// Reduce a substituted single-argument `FnApp(Var(v) | Var(v)', [arg])` via
/// domain-checked `FnConstruct` beta-reduction or verified-in-domain `EXCEPT`
/// lookup. Returns `None` on capture/budget failure, `Some(None)` if `func` is
/// not a substituted state variable, and `Some(Some(expr))` on substitution.
#[allow(clippy::too_many_arguments)]
fn try_beta_or_except_reduce_fn_app(
    func: &Expr,
    arg: &Expr,
    span: Span,
    unprimed: &BTreeMap<VarId, Expr>,
    primed: &BTreeMap<VarId, Expr>,
    opts: &SubstOpts<'_>,
    shadowed: &mut Vec<LocalId>,
    domains: &mut Vec<(LocalId, Option<Expr>)>,
    in_prime: bool,
    depth: usize,
    budget: &mut usize,
) -> Option<Option<Expr>> {
    let target_var = match &*func.kind {
        ExprKind::Var(v) => Some((*v, in_prime)),
        ExprKind::Builtin { op: B::Prime, args: pargs } if !in_prime && pargs.len() == 1 => {
            if let ExprKind::Var(v) = &*pargs[0].kind {
                Some((*v, true))
            } else {
                None
            }
        }
        _ => None,
    };
    let Some((v, is_primed)) = target_var else {
        return Some(None);
    };
    let map = if is_primed { primed } else { unprimed };
    let Some(rep) = map.get(&v) else {
        return Some(None);
    };
    if !no_local_capture(rep, shadowed) {
        return None;
    }
    let arg_sub = subst_state_vars_rec(arg, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?;
    if let ExprKind::FnConstruct { bounds, body } = &*rep.kind {
        if let [b] = bounds.as_slice() {
            if let BoundVars::Many(ids) = &b.vars {
                if let [id] = ids.as_slice() {
                    if arg_in_domain(&arg_sub, &b.set, domains, opts.const_info) {
                        if let Some(beta) = try_subst_local(body, *id, &arg_sub) {
                            return Some(Some(beta));
                        }
                    }
                }
            }
        }
    }
    if opts.verified_except_vars.is_some_and(|vs| vs.contains(&v)) {
        if let ExprKind::Except { updates, .. } = &*rep.kind {
            if let [(path, rhs)] = updates.as_slice() {
                if let [ExceptKey::Index(iargs)] = path.as_slice() {
                    if iargs.len() == 1 && expr_alpha_eq(&iargs[0], &arg_sub) && no_local_capture(rhs, shadowed) {
                        return Some(Some(rhs.clone()));
                    }
                }
            }
        }
    }
    Some(Some(Expr::new(ExprKind::FnApp { func: rep.clone(), args: vec![arg_sub] }, span)))
}

#[allow(clippy::too_many_arguments)]
fn subst_bound_list_and_body(
    bounds: &[Bound],
    body: &Expr,
    unprimed: &BTreeMap<VarId, Expr>,
    primed: &BTreeMap<VarId, Expr>,
    opts: &SubstOpts<'_>,
    shadowed: &mut Vec<LocalId>,
    domains: &mut Vec<(LocalId, Option<Expr>)>,
    in_prime: bool,
    depth: usize,
    budget: &mut usize,
) -> Option<(Vec<Bound>, Expr)> {
    let mut new_bounds = Vec::with_capacity(bounds.len());
    for b in bounds {
        let s = subst_state_vars_rec(&b.set, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?;
        new_bounds.push(Bound { vars: b.vars.clone(), set: s });
    }
    let sh_mark = shadowed.len();
    let dm_mark = domains.len();
    for b in &new_bounds {
        shadowed.extend_from_slice(b.vars.locals());
    }
    push_bound_domains(&new_bounds, domains);
    let new_body = subst_state_vars_rec(body, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget);
    shadowed.truncate(sh_mark);
    domains.truncate(dm_mark);
    Some((new_bounds, new_body?))
}

#[allow(clippy::too_many_arguments)]
fn subst_state_vars_rec(
    e: &Expr,
    unprimed: &BTreeMap<VarId, Expr>,
    primed: &BTreeMap<VarId, Expr>,
    opts: &SubstOpts<'_>,
    shadowed: &mut Vec<LocalId>,
    domains: &mut Vec<(LocalId, Option<Expr>)>,
    in_prime: bool,
    depth: usize,
    budget: &mut usize,
) -> Option<Expr> {
    if depth >= MAX_EVAL_DEPTH || *budget == 0 {
        return None;
    }
    *budget -= 1;
    match &*e.kind {
        ExprKind::Var(v) => {
            let map = if in_prime { primed } else { unprimed };
            if let Some(rep) = map.get(v) {
                return no_local_capture(rep, shadowed).then(|| rep.clone());
            }
            Some(e.clone())
        }
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            if let ExprKind::Var(v) = &*args[0].kind {
                if let Some(rep) = primed.get(v) {
                    return no_local_capture(rep, shadowed).then(|| rep.clone());
                }
                return Some(e.clone());
            }
            let inner = subst_state_vars_rec(&args[0], unprimed, primed, opts, shadowed, domains, true, depth + 1, budget)?;
            Some(Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![inner] }, e.span))
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            if let Some(reduced) = try_beta_or_except_reduce_fn_app(
                func, &args[0], e.span, unprimed, primed, opts, shadowed, domains, in_prime, depth, budget,
            )? {
                return Some(reduced);
            }
            let f_sub = subst_state_vars_rec(func, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?;
            let a_sub = subst_state_vars_rec(&args[0], unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?;
            Some(Expr::new(ExprKind::FnApp { func: f_sub, args: vec![a_sub] }, e.span))
        }
        ExprKind::Quant { kind, bounds, body } => {
            let (new_bounds, new_body) =
                subst_bound_list_and_body(bounds, body, unprimed, primed, opts, shadowed, domains, in_prime, depth, budget)?;
            Some(Expr::new(ExprKind::Quant { kind: *kind, bounds: new_bounds, body: new_body }, e.span))
        }
        ExprKind::FnConstruct { bounds, body } => {
            let (new_bounds, new_body) =
                subst_bound_list_and_body(bounds, body, unprimed, primed, opts, shadowed, domains, in_prime, depth, budget)?;
            Some(Expr::new(ExprKind::FnConstruct { bounds: new_bounds, body: new_body }, e.span))
        }
        ExprKind::SetMap { expr, bounds } => {
            let (new_bounds, new_expr) =
                subst_bound_list_and_body(bounds, expr, unprimed, primed, opts, shadowed, domains, in_prime, depth, budget)?;
            Some(Expr::new(ExprKind::SetMap { expr: new_expr, bounds: new_bounds }, e.span))
        }
        ExprKind::SetFilter { bound, pred } => {
            let (mut new_bounds, new_pred) = subst_bound_list_and_body(
                std::slice::from_ref(bound),
                pred,
                unprimed,
                primed,
                opts,
                shadowed,
                domains,
                in_prime,
                depth,
                budget,
            )?;
            Some(Expr::new(ExprKind::SetFilter { bound: new_bounds.pop().unwrap(), pred: new_pred }, e.span))
        }
        ExprKind::Choose { vars, set, body } => {
            let new_set = match set {
                Some(s) => Some(subst_state_vars_rec(s, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?),
                None => None,
            };
            let sh_mark = shadowed.len();
            let dm_mark = domains.len();
            shadowed.extend_from_slice(vars.locals());
            match (vars, &new_set) {
                (BoundVars::Many(ids), Some(s)) => {
                    for &id in ids {
                        domains.push((id, Some(s.clone())));
                    }
                }
                _ => {
                    for &id in vars.locals() {
                        domains.push((id, None));
                    }
                }
            }
            let new_body = subst_state_vars_rec(body, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget);
            shadowed.truncate(sh_mark);
            domains.truncate(dm_mark);
            Some(Expr::new(ExprKind::Choose { vars: vars.clone(), set: new_set, body: new_body? }, e.span))
        }
        _ => {
            let mut out = Expr::new((*e.kind).clone(), e.span);
            let base_sh = shadowed.len();
            let ok = visit::for_each_scoped_child_mut(&mut out, shadowed, &mut |child, sh| {
                let dm_mark = domains.len();
                for &id in &sh[base_sh..] {
                    domains.push((id, None));
                }
                let res = subst_state_vars_rec(child, unprimed, primed, opts, sh, domains, in_prime, depth + 1, budget);
                domains.truncate(dm_mark);
                if let Some(nc) = res {
                    *child = nc;
                    true
                } else {
                    false
                }
            });
            ok.then_some(out)
        }
    }
}

/// Capture-avoiding simultaneous substitution for a `KeyedMap` `PointUpdate`:
/// replaces `km[key_local]` with `kmap_new_vals[km]` (next-state value at the
/// actor) and remaining unshadowed `Local(key_local)` occurrences with
/// `actor_expr` (pre-state key), without ever re-evaluating `actor_expr` in the
/// post-state.
pub(super) fn subst_keyed_point_update(
    e: &Expr,
    key_local: LocalId,
    actor_expr: &Expr,
    kmap_new_vals: &BTreeMap<VarId, Expr>,
) -> Option<Expr> {
    let mut budget = MAX_SUBST_NODES;
    subst_keyed_point_update_rec(e, key_local, actor_expr, kmap_new_vals, &mut Vec::new(), 0, &mut budget)
}

fn subst_keyed_point_update_rec(
    e: &Expr,
    key_local: LocalId,
    actor_expr: &Expr,
    kmap_new_vals: &BTreeMap<VarId, Expr>,
    shadowed: &mut Vec<LocalId>,
    depth: usize,
    budget: &mut usize,
) -> Option<Expr> {
    if depth >= MAX_EVAL_DEPTH || *budget == 0 {
        return None;
    }
    *budget -= 1;
    let key_shadowed = shadowed.contains(&key_local);
    if !key_shadowed {
        if let ExprKind::FnApp { func, args } = &*e.kind {
            if args.len() == 1 && matches!(&*args[0].kind, ExprKind::Local(l) if *l == key_local) {
                if let Some(km) = variable(func, false) {
                    if let Some(new_km_val) = kmap_new_vals.get(&km) {
                        return no_local_capture(new_km_val, shadowed).then(|| new_km_val.clone());
                    }
                }
            }
        }
        if let ExprKind::Local(l) = &*e.kind {
            if *l == key_local {
                return no_local_capture(actor_expr, shadowed).then(|| actor_expr.clone());
            }
        }
    }
    let mut out = Expr::new((*e.kind).clone(), e.span);
    let ok = visit::for_each_scoped_child_mut(&mut out, shadowed, &mut |child, sh| {
        if let Some(nc) = subst_keyed_point_update_rec(child, key_local, actor_expr, kmap_new_vals, sh, depth + 1, budget) {
            *child = nc;
            true
        } else {
            false
        }
    });
    ok.then_some(out)
}

/// Match an unprimed or primed record-field read (`var.field` / `var["field"]`)
/// and return its capture-checked replacement if present.
/// Returns `None` on capture failure, `Some(None)` if `e` does not match, and
/// `Some(Some(rep))` on a matched replacement.
fn try_reduce_record_field(
    e: &Expr,
    var: VarId,
    field: &str,
    unprimed_rep: Option<&Expr>,
    primed_rep: Option<&Expr>,
    shadowed: &[LocalId],
    in_prime: bool,
) -> Option<Option<Expr>> {
    if !in_prime {
        if is_var_field_read(e, Some(var), field) {
            if let Some(rep) = unprimed_rep {
                return no_local_capture(rep, shadowed).then(|| Some(rep.clone()));
            }
        }
        match &*e.kind {
            ExprKind::Field { record, field: f } if &**f == field && variable(record, true) == Some(var) => {
                if let Some(rep) = primed_rep {
                    return no_local_capture(rep, shadowed).then(|| Some(rep.clone()));
                }
            }
            ExprKind::FnApp { func, args }
                if args.len() == 1 && variable(func, true) == Some(var) && matches!(&*args[0].kind, ExprKind::Str(f) if &**f == field) =>
            {
                if let Some(rep) = primed_rep {
                    return no_local_capture(rep, shadowed).then(|| Some(rep.clone()));
                }
            }
            _ => {}
        }
    } else if is_var_field_read(e, Some(var), field) {
        if let Some(rep) = primed_rep {
            return no_local_capture(rep, shadowed).then(|| Some(rep.clone()));
        }
    }
    Some(None)
}

/// Substitute record field reads `r.f` / `r["f"]` (unprimed or primed) for a
/// specific record field coordinate `(var, field)`.
pub(super) fn subst_record_field(
    e: &Expr,
    var: VarId,
    field: &str,
    unprimed_rep: Option<&Expr>,
    primed_rep: Option<&Expr>,
) -> Option<Expr> {
    let mut budget = MAX_SUBST_NODES;
    subst_record_field_rec(e, var, field, unprimed_rep, primed_rep, &mut Vec::new(), false, 0, &mut budget)
}

#[allow(clippy::too_many_arguments)]
fn subst_record_field_rec(
    e: &Expr,
    var: VarId,
    field: &str,
    unprimed_rep: Option<&Expr>,
    primed_rep: Option<&Expr>,
    shadowed: &mut Vec<LocalId>,
    in_prime: bool,
    depth: usize,
    budget: &mut usize,
) -> Option<Expr> {
    if depth >= MAX_EVAL_DEPTH || *budget == 0 {
        return None;
    }
    *budget -= 1;
    if let Some(rep) = try_reduce_record_field(e, var, field, unprimed_rep, primed_rep, shadowed, in_prime)? {
        return Some(rep);
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            if is_var_field_read(&args[0], Some(var), field) {
                if let Some(rep) = primed_rep {
                    return no_local_capture(rep, shadowed).then(|| rep.clone());
                }
            }
            let inner = subst_record_field_rec(&args[0], var, field, unprimed_rep, primed_rep, shadowed, true, depth + 1, budget)?;
            Some(Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![inner] }, e.span))
        }
        _ => {
            let mut out = Expr::new((*e.kind).clone(), e.span);
            let ok = visit::for_each_scoped_child_mut(&mut out, shadowed, &mut |child, sh| {
                if let Some(nc) = subst_record_field_rec(child, var, field, unprimed_rep, primed_rep, sh, in_prime, depth + 1, budget) {
                    *child = nc;
                    true
                } else {
                    false
                }
            });
            ok.then_some(out)
        }
    }
}

/// Build the total map `u -> next_expr(u)` for evaluating `f(C')` on a `Next`
/// branch: deterministic bindings use their RHS, framed variables map to `u`,
/// and non-deterministically updated variables map to `u'` (NEVER silently left
/// unprimed!).
pub(super) fn build_next_var_map(program: &Program, next_exprs: &BTreeMap<VarId, Expr>, span: Span) -> BTreeMap<VarId, Expr> {
    let mut map = BTreeMap::new();
    for vi in 0..program.vars.len() {
        let v = VarId(vi as u32);
        if let Some(rhs) = next_exprs.get(&v) {
            map.insert(v, rhs.clone());
        } else {
            map.insert(v, Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![Expr::new(ExprKind::Var(v), span)] }, span));
        }
    }
    map
}

fn rewrite_unchanged_omitting(e: &Expr, omitted: &BTreeSet<VarId>) -> Expr {
    match &*e.kind {
        ExprKind::Var(v) if omitted.contains(v) => Expr::new(ExprKind::Tuple(vec![]), e.span),
        ExprKind::Var(_) => e.clone(),
        ExprKind::Tuple(es) => {
            let items: Vec<Expr> = es.iter().map(|x| rewrite_unchanged_omitting(x, omitted)).collect();
            Expr::new(ExprKind::Tuple(items), e.span)
        }
        _ => e.clone(),
    }
}

struct DerivedRewriteSubst<'a> {
    whole_unprimed: BTreeMap<VarId, Expr>,
    field_unprimed: Vec<(VarId, Arc<str>, Expr)>,
    touched_vars: BTreeSet<VarId>,
    const_info: &'a BTreeMap<ConstId, ConstInfo<'a>>,
}

impl<'a> DerivedRewriteSubst<'a> {
    fn new(plan: &DerivedPlan, const_info: &'a BTreeMap<ConstId, ConstInfo<'a>>) -> Self {
        let mut whole_unprimed = BTreeMap::new();
        let mut field_unprimed = Vec::new();
        let mut touched_vars = BTreeSet::new();
        for entry in plan.scalar_entries.iter().chain(plan.map_entries.iter()) {
            let rep = entry.kind.as_expr();
            match &entry.slot {
                DerivedSlot::WholeVar(v) => {
                    whole_unprimed.insert(*v, rep);
                    touched_vars.insert(*v);
                }
                DerivedSlot::RecordField(v, f) => {
                    field_unprimed.push((*v, f.clone(), rep));
                    touched_vars.insert(*v);
                }
            }
        }
        Self { whole_unprimed, field_unprimed, touched_vars, const_info }
    }

    fn subst_expr(&self, e: &Expr, next_var_map: Option<&BTreeMap<VarId, Expr>>, domains: &[(LocalId, Option<Expr>)]) -> Option<Expr> {
        let mut unprimed_vars = BTreeSet::new();
        let mut primed_vars = BTreeSet::new();
        collect_phase_vars(e, false, &mut unprimed_vars);
        collect_phase_vars(e, true, &mut primed_vars);
        if !self.touched_vars.iter().any(|v| unprimed_vars.contains(v) || primed_vars.contains(v)) {
            return Some(e.clone());
        }
        let mut cur = e.clone();
        let opts = SubstOpts { const_info: self.const_info, initial_domains: domains, verified_except_vars: None };
        if !self.whole_unprimed.is_empty() {
            let mut whole_primed = BTreeMap::new();
            if let Some(nmap) = next_var_map {
                for (&v, rep) in &self.whole_unprimed {
                    if primed_vars.contains(&v) {
                        let p_rep = subst_state_vars_with(rep, nmap, &BTreeMap::new(), &opts)?;
                        whole_primed.insert(v, simplify_derived_expr(&p_rep, self.const_info));
                    }
                }
            }
            cur = subst_state_vars_with(&cur, &self.whole_unprimed, &whole_primed, &opts)?;
        }
        for (v, f, rep) in &self.field_unprimed {
            let p_rep = if let Some(nmap) = next_var_map.filter(|_| primed_vars.contains(v)) {
                Some(simplify_derived_expr(&subst_state_vars_with(rep, nmap, &BTreeMap::new(), &opts)?, self.const_info))
            } else {
                None
            };
            cur = subst_record_field(&cur, *v, f, Some(rep), p_rep.as_ref())?;
        }
        Some(simplify_derived_expr(&cur, self.const_info))
    }
}

fn rewrite_derived_branch(
    program: &Program,
    plan: &DerivedPlan,
    subst: &DerivedRewriteSubst<'_>,
    b: &Branch,
    primed: bool,
) -> Option<Branch> {
    let span = b.terms.first().map(|t| t.span).unwrap_or_default();
    let nmap = primed.then(|| {
        let nb = extract_next_bindings(program, b, &plan.schemas);
        build_next_var_map(program, &nb.next_exprs, span)
    });
    let mut new_bounds = Vec::with_capacity(b.bounds.len());
    let mut bnd_domains = Vec::new();
    for bnd in &b.bounds {
        let new_set = subst.subst_expr(&bnd.set, nmap.as_ref(), &bnd_domains)?;
        let nb = Bound { vars: bnd.vars.clone(), set: new_set };
        push_bound_domains(std::slice::from_ref(&nb), &mut bnd_domains);
        new_bounds.push(nb);
    }
    let mut new_terms = Vec::with_capacity(b.terms.len());
    for term in &b.terms {
        match &*term.kind {
            ExprKind::Builtin { op: B::Eq, args }
                if args.len() == 2
                    && (variable(&args[0], primed).is_some_and(|v| plan.derived_whole_vars.contains(&v))
                        || variable(&args[1], primed)
                            .is_some_and(|v| plan.derived_whole_vars.contains(&v) && variable(&args[0], primed).is_none())) =>
            {
                continue;
            }
            ExprKind::Builtin { op: B::Eq, args }
                if args.len() == 2 && variable(&args[0], primed).is_some_and(|v| plan.partial_records.contains_key(&v)) =>
            {
                let v = variable(&args[0], primed)?;
                let (schema, derived_fs) = &plan.partial_records[&v];
                let dec = decompose_exact_record(&args[1], schema, primed.then_some(v))?;
                if !dec.shadowed.is_empty() {
                    return None;
                }
                let mut live_entries = Vec::new();
                for f in schema {
                    if !derived_fs.contains(f) {
                        live_entries.push((f.clone(), subst.subst_expr(&dec.fields[f], nmap.as_ref(), &bnd_domains)?));
                    }
                }
                let lhs = if primed {
                    Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![Expr::new(ExprKind::Var(v), term.span)] }, term.span)
                } else {
                    Expr::new(ExprKind::Var(v), term.span)
                };
                new_terms.push(Expr::new(
                    ExprKind::Builtin { op: B::Eq, args: vec![lhs, Expr::new(ExprKind::Record(live_entries), term.span)] },
                    term.span,
                ));
            }
            ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                let framed = rewrite_unchanged_omitting(&args[0], &plan.derived_whole_vars);
                new_terms.push(Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![framed] }, term.span));
            }
            _ => {
                let rewritten = subst.subst_expr(term, nmap.as_ref(), &bnd_domains)?;
                new_terms.push(rewrite_record_domains(&rewritten, &plan.schemas));
            }
        }
    }
    Some(Branch { bounds: new_bounds, terms: new_terms })
}

/// Rewrite `(init_branches, step_branches, spec)` into the post-`DerivedState`
/// residual representation (substituting all derived slot reads with `f(C)` /
/// `f(C')`, stripping derived whole-var bindings and `UNCHANGED` entries, and
/// narrowing fixed-schema record updates whose fields were derived).
///
/// Expressions that do not mention any derived variable or partially derived
/// record are preserved verbatim so residual partial lookups cannot be dropped.
pub(in crate::optimize::phase) fn rewrite_after_derived(
    program: &Program,
    plan: &DerivedPlan,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
) -> Option<(Vec<Branch>, Vec<Branch>, OwnedCheckSpec)> {
    let subst = DerivedRewriteSubst::new(plan, const_info);
    let new_init = initial.iter().map(|b| rewrite_derived_branch(program, plan, &subst, b, false)).collect::<Option<_>>()?;
    let new_steps = steps.iter().map(|b| rewrite_derived_branch(program, plan, &subst, b, true)).collect::<Option<_>>()?;
    let rewrite_obs = |e: &Expr| -> Option<Expr> { Some(rewrite_record_domains(&subst.subst_expr(e, None, &[])?, &plan.schemas)) };
    let rewrite_act = |e: &Expr| -> Option<Expr> {
        let mut pvars = BTreeSet::new();
        collect_phase_vars(e, true, &mut pvars);
        if subst.touched_vars.iter().any(|v| pvars.contains(v)) {
            return None;
        }
        Some(rewrite_record_domains(&subst.subst_expr(e, None, &[])?, &plan.schemas))
    };
    let new_spec = OwnedCheckSpec {
        invariants: spec.invariants.iter().map(rewrite_obs).collect::<Option<_>>()?,
        init_props: spec.init_props.iter().map(rewrite_obs).collect::<Option<_>>()?,
        constraints: spec.constraints.iter().map(rewrite_obs).collect::<Option<_>>()?,
        action_constraints: spec.action_constraints.iter().map(rewrite_act).collect::<Option<_>>()?,
        action_props: spec.action_props.iter().map(rewrite_act).collect::<Option<_>>()?,
    };
    Some((new_init, new_steps, new_spec))
}

//! Pure expression simplification, capture-avoiding state-variable / record-field
//! substitution, and post-`DerivedState` residual rewriting.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use crate::{builtins::Builtin as B, hir::*, visit, Program};

use super::super::{
    collect_free_locals, collect_phase_vars,
    erasure::record_fields::{
        decompose_exact_record, is_provably_infallible, is_var_field_read, rewrite_record_domains, simplify_pure_const_with,
    },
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

/// Sound, error-preserving pure constant simplification for derived-state
/// analysis and rewriting: extends `simplify_pure_const_with` with deduplicated
/// homogeneous constant `Cardinality`, infallible-tuple `Len`, `i32`-checked
/// constant integer arithmetic/comparisons, and boolean `IF`/`~` folding.
/// Never eliminates partial function applications or `EXCEPT` lookups.
pub(in crate::optimize::phase) fn simplify_derived_expr(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Expr {
    let base = simplify_pure_const_with(e, const_info);
    let mut bound_locals = Vec::new();
    simplify_derived_rec(&base, const_info, &mut bound_locals, 0)
}

fn const_int(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Option<i32> {
    match &*e.kind {
        ExprKind::Num(n) => i32::try_from(*n).ok(),
        ExprKind::Builtin { op: B::Neg, args } if args.len() == 1 => const_int(&args[0], const_info)?.checked_neg(),
        ExprKind::Const(cid) => match const_info.get(cid) {
            Some(ConstInfo::Value(CfgValue::Int(n))) => i32::try_from(*n).ok(),
            _ => None,
        },
        ExprKind::CfgLiteral(v) => match &**v {
            CfgValue::Int(n) => i32::try_from(*n).ok(),
            _ => None,
        },
        _ => None,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ConstPrim {
    Int(i32),
    Str(Arc<str>),
    Bool(bool),
    Model(Arc<str>),
}

fn const_prim_of_cfg(v: &CfgValue) -> Option<ConstPrim> {
    match v {
        CfgValue::Int(n) => Some(ConstPrim::Int(i32::try_from(*n).ok()?)),
        CfgValue::Str(s) => Some(ConstPrim::Str(Arc::from(s.as_str()))),
        CfgValue::Bool(b) => Some(ConstPrim::Bool(*b)),
        CfgValue::ModelValue(m) => Some(ConstPrim::Model(Arc::from(m.as_str()))),
        _ => None,
    }
}

fn const_prim(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Option<ConstPrim> {
    if let Some(n) = const_int(e, const_info) {
        return Some(ConstPrim::Int(n));
    }
    match &*e.kind {
        ExprKind::Str(s) => Some(ConstPrim::Str(s.clone())),
        ExprKind::Bool(b) => Some(ConstPrim::Bool(*b)),
        ExprKind::Const(cid) => match const_info.get(cid) {
            Some(ConstInfo::Value(v)) => const_prim_of_cfg(v),
            _ => None,
        },
        ExprKind::CfgLiteral(v) => const_prim_of_cfg(v),
        _ => None,
    }
}

fn same_prim_kind(a: &ConstPrim, b: &ConstPrim) -> bool {
    matches!(
        (a, b),
        (ConstPrim::Int(_), ConstPrim::Int(_))
            | (ConstPrim::Str(_), ConstPrim::Str(_))
            | (ConstPrim::Bool(_), ConstPrim::Bool(_))
            | (ConstPrim::Model(_), ConstPrim::Model(_))
    )
}

/// Deduplicated runtime-equivalent cardinality for a configured `.cfg` set
/// (`CfgValue::Set`), failing closed on mixed-kind or compound elements.
fn cfg_set_elems(elems: &[CfgValue]) -> Option<BTreeSet<ConstPrim>> {
    let mut set = BTreeSet::new();
    let mut first: Option<ConstPrim> = None;
    for item in elems {
        let prim = const_prim_of_cfg(item)?;
        if let Some(ref f) = first {
            if !same_prim_kind(f, &prim) {
                return None;
            }
        } else {
            first = Some(prim.clone());
        }
        set.insert(prim);
    }
    Some(set)
}

fn const_set_elems(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Option<BTreeSet<ConstPrim>> {
    match &*e.kind {
        ExprKind::SetEnum(es) => {
            let mut set = BTreeSet::new();
            let mut first: Option<ConstPrim> = None;
            for item in es {
                let prim = const_prim(item, const_info)?;
                if let Some(ref f) = first {
                    if !same_prim_kind(f, &prim) {
                        return None;
                    }
                } else {
                    first = Some(prim.clone());
                }
                set.insert(prim);
            }
            Some(set)
        }
        ExprKind::Const(cid) => match const_info.get(cid) {
            Some(ConstInfo::Value(CfgValue::Set(elems))) => cfg_set_elems(elems),
            _ => None,
        },
        ExprKind::CfgLiteral(v) => match &**v {
            CfgValue::Set(elems) => cfg_set_elems(elems),
            _ => None,
        },
        _ => None,
    }
}

fn const_set_card(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Option<i32> {
    if let Some(set) = const_set_elems(e, const_info) {
        return i32::try_from(set.len()).ok();
    }
    if let ExprKind::Builtin { op: B::DotDot, args } = &*e.kind {
        if args.len() == 2 {
            let lo = const_int(&args[0], const_info)?;
            let hi = const_int(&args[1], const_info)?;
            return if hi < lo { Some(0) } else { hi.checked_sub(lo)?.checked_add(1) };
        }
    }
    None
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

fn simplify_derived_children(
    rebuilt: &mut Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    bound_locals: &mut Vec<LocalId>,
    depth: usize,
) {
    match Arc::make_mut(&mut rebuilt.kind) {
        ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } => {
            for b in bounds.iter_mut() {
                b.set = simplify_derived_rec(&b.set, const_info, bound_locals, depth);
            }
            let mark = bound_locals.len();
            for b in bounds.iter() {
                bound_locals.extend_from_slice(b.vars.locals());
            }
            *body = simplify_derived_rec(body, const_info, bound_locals, depth);
            bound_locals.truncate(mark);
        }
        ExprKind::SetMap { expr, bounds } => {
            for b in bounds.iter_mut() {
                b.set = simplify_derived_rec(&b.set, const_info, bound_locals, depth);
            }
            let mark = bound_locals.len();
            for b in bounds.iter() {
                bound_locals.extend_from_slice(b.vars.locals());
            }
            *expr = simplify_derived_rec(expr, const_info, bound_locals, depth);
            bound_locals.truncate(mark);
        }
        ExprKind::SetFilter { bound, pred } => {
            bound.set = simplify_derived_rec(&bound.set, const_info, bound_locals, depth);
            let mark = bound_locals.len();
            bound_locals.extend_from_slice(bound.vars.locals());
            *pred = simplify_derived_rec(pred, const_info, bound_locals, depth);
            bound_locals.truncate(mark);
        }
        ExprKind::Choose { vars, set, body } => {
            let has_set = if let Some(s) = set {
                *s = simplify_derived_rec(s, const_info, bound_locals, depth);
                true
            } else {
                false
            };
            let mark = bound_locals.len();
            if has_set {
                bound_locals.extend_from_slice(vars.locals());
            }
            *body = simplify_derived_rec(body, const_info, bound_locals, depth);
            bound_locals.truncate(mark);
        }
        _ => {
            visit::children_mut(rebuilt, &mut |c| *c = simplify_derived_rec(c, const_info, bound_locals, depth));
        }
    }
}

fn simplify_derived_rec(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>, bound_locals: &mut Vec<LocalId>, depth: usize) -> Expr {
    if depth >= MAX_EVAL_DEPTH {
        return e.clone();
    }
    let span = e.span;
    let mut rebuilt = Expr::new((*e.kind).clone(), span);
    simplify_derived_children(&mut rebuilt, const_info, bound_locals, depth + 1);

    match &*rebuilt.kind {
        ExprKind::Builtin { op: B::Cardinality, args } if args.len() == 1 => {
            if let Some(n) = const_set_card(&args[0], const_info) {
                return Expr::new(ExprKind::Num(i128::from(n)), span);
            }
        }
        ExprKind::Builtin { op: B::Len, args } if args.len() == 1 => {
            if let ExprKind::Tuple(es) = &*args[0].kind {
                if es.iter().all(|el| is_provably_infallible(el, const_info, bound_locals, 0)) {
                    if let Ok(n) = i32::try_from(es.len()) {
                        return Expr::new(ExprKind::Num(i128::from(n)), span);
                    }
                }
            }
        }
        ExprKind::Builtin { op: op @ (B::Plus | B::Minus | B::Mul), args } if args.len() == 2 => {
            if let (Some(a), Some(b)) = (const_int(&args[0], const_info), const_int(&args[1], const_info)) {
                let res = match op {
                    B::Plus => a.checked_add(b),
                    B::Minus => a.checked_sub(b),
                    B::Mul => a.checked_mul(b),
                    _ => None,
                };
                if let Some(v) = res {
                    return Expr::new(ExprKind::Num(i128::from(v)), span);
                }
            }
        }
        ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge | B::Eq | B::Neq), args } if args.len() == 2 => {
            if let (Some(a), Some(b)) = (const_int(&args[0], const_info), const_int(&args[1], const_info)) {
                let bval = match op {
                    B::Lt => a < b,
                    B::Le => a <= b,
                    B::Gt => a > b,
                    B::Ge => a >= b,
                    B::Eq => a == b,
                    B::Neq => a != b,
                    _ => unreachable!(),
                };
                return Expr::new(ExprKind::Bool(bval), span);
            }
        }
        ExprKind::If { cond, then, els } => match &*cond.kind {
            ExprKind::Bool(true) => return then.clone(),
            ExprKind::Bool(false) => return els.clone(),
            _ => {}
        },
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            if let ExprKind::Bool(b) = &*args[0].kind {
                return Expr::new(ExprKind::Bool(!b), span);
            }
        }
        _ => {}
    }
    simplify_pure_const_with(&rebuilt, const_info)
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
                if !no_local_capture(rep, shadowed) {
                    return None;
                }
                return Some(rep.clone());
            }
            Some(e.clone())
        }
        ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => {
            if let ExprKind::Var(v) = &*args[0].kind {
                if let Some(rep) = primed.get(v) {
                    if !no_local_capture(rep, shadowed) {
                        return None;
                    }
                    return Some(rep.clone());
                }
                return Some(e.clone());
            }
            let inner = subst_state_vars_rec(&args[0], unprimed, primed, opts, shadowed, domains, true, depth + 1, budget)?;
            Some(Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![inner] }, e.span))
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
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
            if let Some((v, is_primed)) = target_var {
                let map = if is_primed { primed } else { unprimed };
                if let Some(rep) = map.get(&v) {
                    if !no_local_capture(rep, shadowed) {
                        return None;
                    }
                    let arg_sub = subst_state_vars_rec(&args[0], unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?;
                    if let ExprKind::FnConstruct { bounds, body } = &*rep.kind {
                        if let [b] = bounds.as_slice() {
                            if let BoundVars::Many(ids) = &b.vars {
                                if let [id] = ids.as_slice() {
                                    if arg_in_domain(&arg_sub, &b.set, domains, opts.const_info) {
                                        if let Some(beta) = try_subst_local(body, *id, &arg_sub) {
                                            return Some(beta);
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
                                        return Some(rhs.clone());
                                    }
                                }
                            }
                        }
                    }
                    return Some(Expr::new(ExprKind::FnApp { func: rep.clone(), args: vec![arg_sub] }, e.span));
                }
            }
            let f_sub = subst_state_vars_rec(func, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?;
            let a_sub = subst_state_vars_rec(&args[0], unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?;
            Some(Expr::new(ExprKind::FnApp { func: f_sub, args: vec![a_sub] }, e.span))
        }
        ExprKind::Quant { kind, bounds, body } => {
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
            Some(Expr::new(ExprKind::Quant { kind: *kind, bounds: new_bounds, body: new_body? }, e.span))
        }
        ExprKind::FnConstruct { bounds, body } => {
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
            Some(Expr::new(ExprKind::FnConstruct { bounds: new_bounds, body: new_body? }, e.span))
        }
        ExprKind::SetMap { expr, bounds } => {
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
            let new_expr = subst_state_vars_rec(expr, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget);
            shadowed.truncate(sh_mark);
            domains.truncate(dm_mark);
            Some(Expr::new(ExprKind::SetMap { expr: new_expr?, bounds: new_bounds }, e.span))
        }
        ExprKind::SetFilter { bound, pred } => {
            let s = subst_state_vars_rec(&bound.set, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget)?;
            let new_bound = Bound { vars: bound.vars.clone(), set: s };
            let sh_mark = shadowed.len();
            let dm_mark = domains.len();
            shadowed.extend_from_slice(new_bound.vars.locals());
            push_bound_domains(std::slice::from_ref(&new_bound), domains);
            let new_pred = subst_state_vars_rec(pred, unprimed, primed, opts, shadowed, domains, in_prime, depth + 1, budget);
            shadowed.truncate(sh_mark);
            domains.truncate(dm_mark);
            Some(Expr::new(ExprKind::SetFilter { bound: new_bound, pred: new_pred? }, e.span))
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
    if !in_prime {
        if is_var_field_read(e, Some(var), field) {
            if let Some(rep) = unprimed_rep {
                return no_local_capture(rep, shadowed).then(|| rep.clone());
            }
        }
        match &*e.kind {
            ExprKind::Field { record, field: f } if &**f == field && variable(record, true) == Some(var) => {
                if let Some(rep) = primed_rep {
                    return no_local_capture(rep, shadowed).then(|| rep.clone());
                }
            }
            ExprKind::FnApp { func, args }
                if args.len() == 1 && variable(func, true) == Some(var) && matches!(&*args[0].kind, ExprKind::Str(f) if &**f == field) =>
            {
                if let Some(rep) = primed_rep {
                    return no_local_capture(rep, shadowed).then(|| rep.clone());
                }
            }
            _ => {}
        }
    } else if is_var_field_read(e, Some(var), field) {
        if let Some(rep) = primed_rep {
            return no_local_capture(rep, shadowed).then(|| rep.clone());
        }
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
    let mut whole_unprimed: BTreeMap<VarId, Expr> = BTreeMap::new();
    let mut field_unprimed: Vec<(VarId, Arc<str>, Expr)> = Vec::new();
    let mut touched_vars: BTreeSet<VarId> = BTreeSet::new();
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

    let subst_expr = |e: &Expr, next_var_map: Option<&BTreeMap<VarId, Expr>>, domains: &[(LocalId, Option<Expr>)]| -> Option<Expr> {
        let mut unprimed_vars = BTreeSet::new();
        let mut primed_vars = BTreeSet::new();
        collect_phase_vars(e, false, &mut unprimed_vars);
        collect_phase_vars(e, true, &mut primed_vars);
        if !touched_vars.iter().any(|v| unprimed_vars.contains(v) || primed_vars.contains(v)) {
            return Some(e.clone());
        }
        let mut cur = e.clone();
        let opts = SubstOpts { const_info, initial_domains: domains, verified_except_vars: None };
        if !whole_unprimed.is_empty() {
            let mut whole_primed = BTreeMap::new();
            if let Some(nmap) = next_var_map {
                for (&v, rep) in &whole_unprimed {
                    if primed_vars.contains(&v) {
                        let p_rep = subst_state_vars_with(rep, nmap, &BTreeMap::new(), &opts)?;
                        whole_primed.insert(v, simplify_derived_expr(&p_rep, const_info));
                    }
                }
            }
            cur = subst_state_vars_with(&cur, &whole_unprimed, &whole_primed, &opts)?;
        }
        for (v, f, rep) in &field_unprimed {
            let p_rep = if let Some(nmap) = next_var_map.filter(|_| primed_vars.contains(v)) {
                Some(simplify_derived_expr(&subst_state_vars_with(rep, nmap, &BTreeMap::new(), &opts)?, const_info))
            } else {
                None
            };
            cur = subst_record_field(&cur, *v, f, Some(rep), p_rep.as_ref())?;
        }
        Some(simplify_derived_expr(&cur, const_info))
    };

    let rewrite_branches = |branches: &[Branch], primed: bool| -> Option<Vec<Branch>> {
        let mut out = Vec::with_capacity(branches.len());
        for b in branches {
            let span = b.terms.first().map(|t| t.span).unwrap_or_default();
            let nmap = primed.then(|| {
                let nb = extract_next_bindings(program, b, &plan.schemas);
                build_next_var_map(program, &nb.next_exprs, span)
            });
            let mut new_bounds = Vec::with_capacity(b.bounds.len());
            let mut bnd_domains = Vec::new();
            for bnd in &b.bounds {
                let new_set = subst_expr(&bnd.set, nmap.as_ref(), &bnd_domains)?;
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
                                live_entries.push((f.clone(), subst_expr(&dec.fields[f], nmap.as_ref(), &bnd_domains)?));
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
                        let rewritten = subst_expr(term, nmap.as_ref(), &bnd_domains)?;
                        new_terms.push(rewrite_record_domains(&rewritten, &plan.schemas));
                    }
                }
            }
            out.push(Branch { bounds: new_bounds, terms: new_terms });
        }
        Some(out)
    };

    let new_init = rewrite_branches(initial, false)?;
    let new_steps = rewrite_branches(steps, true)?;
    let rewrite_obs = |e: &Expr| -> Option<Expr> { Some(rewrite_record_domains(&subst_expr(e, None, &[])?, &plan.schemas)) };
    let rewrite_act = |e: &Expr| -> Option<Expr> {
        let mut pvars = BTreeSet::new();
        collect_phase_vars(e, true, &mut pvars);
        for entry in plan.scalar_entries.iter().chain(plan.map_entries.iter()) {
            let v = match &entry.slot {
                DerivedSlot::WholeVar(v) | DerivedSlot::RecordField(v, _) => *v,
            };
            if pvars.contains(&v) {
                return None;
            }
        }
        Some(rewrite_record_domains(&subst_expr(e, None, &[])?, &plan.schemas))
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

//! Single-pass binder-tracking pure constant simplification shared by
//! `Erasure`, `DerivedState`, `EquivSym`, and sequential composition.
//!
//! Parameterized by [`ConstFoldPolicy`]:
//! - [`ConstFoldPolicy::Basic`]: pure literal equalities, static record
//!   `DOMAIN` checks, `IF`/`CASE` on boolean literals, and infallible-sibling
//!   tuple/record projections, gated on `.cfg`-assigned constants and
//!   in-scope value-bound locals.
//! - [`ConstFoldPolicy::DerivedCheckedArith`]: extends `Basic` in the same
//!   $O(|E|)$ bottom-up traversal with deduplicated homogeneous constant
//!   `Cardinality`, infallible-tuple `Len`, and `i32`-checked constant integer
//!   arithmetic and comparisons.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use crate::{builtins::Builtin as B, hir::*, visit};

use super::{
    erasure::record_fields::{decompose_fixed_record, MAX_SCHEMA_FIELDS},
    sym_totality::ConstInfo,
};

const MAX_SIMPLIFY_DEPTH: usize = 96;

/// Folding policy for [`simplify_const_with`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum ConstFoldPolicy {
    /// Record/tuple projections, static `DOMAIN` membership, literal
    /// equalities, and boolean simplification (`simplify_pure_const_with`).
    Basic,
    /// Extends [`Self::Basic`] with deduplicated homogeneous constant
    /// `Cardinality`, infallible-tuple `Len`, and `i32`-checked constant
    /// integer arithmetic and comparisons (`simplify_derived_expr`).
    DerivedCheckedArith,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum ConstPrim {
    Int(i32),
    Str(Arc<str>),
    Bool(bool),
    Model(Arc<str>),
}

/// Extract an `i32`-representable constant integer from `e`, checking literal
/// numbers, checked unary negation, `.cfg`-assigned integer constants, and
/// `CfgLiteral(Int)`.
pub(in crate::optimize::phase) fn const_int(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Option<i32> {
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

fn const_prim_of_cfg(v: &CfgValue) -> Option<ConstPrim> {
    match v {
        CfgValue::Int(n) => Some(ConstPrim::Int(i32::try_from(*n).ok()?)),
        CfgValue::Str(s) => Some(ConstPrim::Str(Arc::from(s.as_str()))),
        CfgValue::Bool(b) => Some(ConstPrim::Bool(*b)),
        CfgValue::ModelValue(m) => Some(ConstPrim::Model(Arc::from(m.as_str()))),
        _ => None,
    }
}

/// Extract a constant primitive value (`Int`, `Str`, `Bool`, or `Model`) from
/// `e` using `.cfg` bindings in `const_info`.
pub(in crate::optimize::phase) fn const_prim(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Option<ConstPrim> {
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

/// Deduplicated runtime-equivalent element set for a configured `.cfg` set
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

/// Extract a deduplicated homogeneous constant primitive set from a `SetEnum`,
/// `.cfg` constant set, or `CfgLiteral(Set)`, failing closed on mixed-kind or
/// non-primitive elements.
pub(in crate::optimize::phase) fn const_set_elems(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Option<BTreeSet<ConstPrim>> {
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

/// Exact `i32` cardinality of a homogeneous constant set or `lo..hi` interval.
pub(in crate::optimize::phase) fn const_set_card(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Option<i32> {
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

fn is_local_value_bound(bound_locals: &[(LocalId, bool)], lid: LocalId) -> bool {
    bound_locals.iter().rev().find(|(id, _)| *id == lid).is_some_and(|(_, is_value)| *is_value)
}

fn is_homogeneous_scalar_set(es: &[Expr], const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> bool {
    if es.len() <= 1 {
        return false;
    }
    let all_int = es.iter().all(|x| const_int(x, const_info).is_some());
    let all_str = es.iter().all(|x| match &*x.kind {
        ExprKind::Str(_) => true,
        ExprKind::Const(cid) => matches!(const_info.get(cid), Some(ConstInfo::Value(CfgValue::Str(_)))),
        _ => false,
    });
    let all_bool = es.iter().all(|x| match &*x.kind {
        ExprKind::Bool(_) => true,
        ExprKind::Const(cid) => matches!(const_info.get(cid), Some(ConstInfo::Value(CfgValue::Bool(_)))),
        _ => false,
    });
    all_int || all_str || all_bool
}

fn const_string_set_keys(e: &Expr) -> Option<BTreeSet<Arc<str>>> {
    let ExprKind::SetEnum(es) = &*e.kind else { return None };
    if es.len() > MAX_SCHEMA_FIELDS {
        return None;
    }
    let mut keys = BTreeSet::new();
    for item in es {
        let ExprKind::Str(s) = &*item.kind else { return None };
        keys.insert(s.clone());
    }
    Some(keys)
}

/// Whether `e` is statically guaranteed to evaluate without runtime error in
/// any well-scoped state (so dropping it when selecting a sibling tuple/record
/// element, checking `k \in DOMAIN rec`, or folding `Len(<<...>>)` cannot
/// suppress an evaluation error).
///
/// Rejects `Var(_)` (may be unassigned during `Init`), unassigned or
/// operator-substituted `Const(_)` (only `.cfg` value-bound constants are
/// infallible), unbound or non-value-shadowed `Local(_)` (only in-scope
/// value-bound quantifier / comprehension / function / bounded-`CHOOSE` locals
/// are infallible), and `SetEnum` with `>= 2` non-homogeneous elements.
fn is_provably_infallible(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>, bound_locals: &[(LocalId, bool)], depth: usize) -> bool {
    if depth >= MAX_SIMPLIFY_DEPTH {
        return false;
    }
    match &*e.kind {
        ExprKind::Bool(_) | ExprKind::Str(_) | ExprKind::CfgLiteral(_) => true,
        ExprKind::Local(lid) => is_local_value_bound(bound_locals, *lid),
        ExprKind::Const(cid) => matches!(const_info.get(cid), Some(ConstInfo::Value(_))),
        ExprKind::Num(n) => i32::try_from(*n).is_ok(),
        ExprKind::Tuple(es) => es.iter().all(|x| is_provably_infallible(x, const_info, bound_locals, depth + 1)),
        ExprKind::SetEnum(es) => {
            (es.len() <= 1 && es.iter().all(|x| is_provably_infallible(x, const_info, bound_locals, depth + 1)))
                || is_homogeneous_scalar_set(es, const_info)
        }
        ExprKind::Record(fs) => fs.iter().all(|(_, v)| is_provably_infallible(v, const_info, bound_locals, depth + 1)),
        ExprKind::Builtin { op: B::DotDot, args } if args.len() == 2 => {
            matches!(
                (const_int(&args[0], const_info), const_int(&args[1], const_info)),
                (Some(lo), Some(hi)) if hi.saturating_sub(lo) <= 10_000
            )
        }
        ExprKind::Builtin { op: B::ColonGt, args } if args.len() == 2 => {
            is_provably_infallible(&args[0], const_info, bound_locals, depth + 1)
                && is_provably_infallible(&args[1], const_info, bound_locals, depth + 1)
        }
        ExprKind::Builtin { op: B::AtAt, args } if args.len() == 2 => decompose_fixed_record(e).is_some_and(|dec| {
            dec.conds.is_empty()
                && dec
                    .top_fields(e.span)
                    .is_some_and(|fs| fs.values().all(|v| is_provably_infallible(v, const_info, bound_locals, depth + 1)))
                && dec.shadowed.iter().all(|v| is_provably_infallible(v, const_info, bound_locals, depth + 1))
        }),
        ExprKind::Except { .. } => decompose_fixed_record(e).is_some_and(|dec| {
            dec.conds.is_empty()
                && dec
                    .top_fields(e.span)
                    .is_some_and(|fs| fs.values().all(|v| is_provably_infallible(v, const_info, bound_locals, depth + 1)))
                && dec.shadowed.iter().all(|v| is_provably_infallible(v, const_info, bound_locals, depth + 1))
        }),
        ExprKind::FnConstruct { bounds, body } if bounds.len() == 1 => {
            if let BoundVars::Many(ids) = &bounds[0].vars {
                if ids.len() == 1 && const_string_set_keys(&bounds[0].set).is_some() {
                    let mut extended = bound_locals.to_vec();
                    extended.push((ids[0], true));
                    return is_provably_infallible(body, const_info, &extended, depth + 1);
                }
            }
            false
        }
        _ => false,
    }
}

fn constant_record_domain_keys(
    rec: &Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    bound_locals: &[(LocalId, bool)],
) -> Option<BTreeSet<Arc<str>>> {
    if let Some(dec) = decompose_fixed_record(rec) {
        if dec.conds.is_empty() && dec.shadowed.iter().all(|v| is_provably_infallible(v, const_info, bound_locals, 0)) {
            if let Some(fields) = dec.top_fields(rec.span) {
                if fields.values().all(|v| is_provably_infallible(v, const_info, bound_locals, 0)) {
                    return Some(fields.into_keys().collect());
                }
            }
        }
    }
    if let ExprKind::FnConstruct { bounds, body } = &*rec.kind {
        if bounds.len() == 1 {
            if let BoundVars::Many(ids) = &bounds[0].vars {
                if ids.len() == 1 {
                    if let Some(keys) = const_string_set_keys(&bounds[0].set) {
                        let mut extended = bound_locals.to_vec();
                        extended.push((ids[0], true));
                        if is_provably_infallible(body, const_info, &extended, 0) {
                            return Some(keys);
                        }
                    }
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn fold_constant_record_field(
    rec: &Expr,
    field: &str,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    policy: ConstFoldPolicy,
    bound_locals: &mut Vec<(LocalId, bool)>,
    depth: usize,
    visits: &mut usize,
) -> Option<Expr> {
    let dec = decompose_fixed_record(rec)?;
    if !dec.conds.is_empty() {
        return None;
    }
    let fields = dec.top_fields(rec.span)?;
    let val = fields.get(field)?.clone();
    let others_ok = fields.iter().all(|(f, v)| &**f == field || is_provably_infallible(v, const_info, bound_locals, 0));
    let shadowed_ok = dec.shadowed.iter().all(|v| is_provably_infallible(v, const_info, bound_locals, 0));
    if !(others_ok && shadowed_ok) {
        return None;
    }
    if dec.top_field_substituted_at(field) && policy == ConstFoldPolicy::DerivedCheckedArith {
        return Some(simplify_const_rec(&val, const_info, policy, bound_locals, depth + 1, visits));
    }
    Some(val)
}

/// Whether `e` is syntactically guaranteed to yield a boolean whenever it
/// evaluates without error, so stripping a redundant `TRUE` conjunct from
/// `e /\ TRUE` cannot suppress a TLC non-boolean runtime error.
fn is_syntactically_boolean(e: &Expr, depth: usize) -> bool {
    if depth >= MAX_SIMPLIFY_DEPTH {
        return false;
    }
    match &*e.kind {
        ExprKind::Bool(_) | ExprKind::And(_) | ExprKind::Or(_) | ExprKind::Quant { .. } => true,
        ExprKind::Builtin { op, .. } => matches!(
            op,
            B::Eq
                | B::Neq
                | B::Lt
                | B::Le
                | B::Gt
                | B::Ge
                | B::In
                | B::NotIn
                | B::SubsetEq
                | B::Not
                | B::Implies
                | B::Equiv
                | B::Unchanged
                | B::Enabled
        ),
        ExprKind::If { then, els, .. } => is_syntactically_boolean(then, depth + 1) && is_syntactically_boolean(els, depth + 1),
        _ => false,
    }
}

/// Single-pass binder-tracking pure constant simplification parameterized by
/// [`ConstFoldPolicy`].
pub(in crate::optimize::phase) fn simplify_const_with(
    e: &Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    policy: ConstFoldPolicy,
) -> Expr {
    let mut bound_locals = Vec::new();
    let mut visits = 0usize;
    simplify_const_rec(e, const_info, policy, &mut bound_locals, 0, &mut visits)
}

#[cfg(test)]
fn simplify_const_with_visits(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>, policy: ConstFoldPolicy) -> (Expr, usize) {
    let mut bound_locals = Vec::new();
    let mut visits = 0usize;
    let out = simplify_const_rec(e, const_info, policy, &mut bound_locals, 0, &mut visits);
    (out, visits)
}

/// Sound, error-preserving constant simplification for pure literal
/// equalities, static record `DOMAIN` checks, `IF`/`CASE` on boolean literals,
/// and infallible-sibling tuple/record projections, gated on `.cfg`-assigned
/// constants in `const_info` and value-bound locals in scope.
pub(in crate::optimize::phase) fn simplify_pure_const_with(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Expr {
    simplify_const_with(e, const_info, ConstFoldPolicy::Basic)
}

/// Sound, error-preserving single-pass pure constant simplification for
/// derived-state analysis and rewriting: extends [`simplify_pure_const_with`]
/// with deduplicated homogeneous constant `Cardinality`, infallible-tuple
/// `Len`, and `i32`-checked constant integer arithmetic/comparisons.
pub(in crate::optimize::phase) fn simplify_derived_expr(e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>) -> Expr {
    simplify_const_with(e, const_info, ConstFoldPolicy::DerivedCheckedArith)
}

/// Recursively simplify every child of `rebuilt`, pushing value-bound locals
/// as `(id, true)` while descending into their scopes and non-value-bound
/// locals (`LAMBDA`, unbounded `CHOOSE`, unbounded/temporal quantifiers) as
/// `(id, false)` so inner non-value binders shadow any outer value-bound local
/// of the same `LocalId`.
fn simplify_const_children(
    rebuilt: &mut Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    policy: ConstFoldPolicy,
    bound_locals: &mut Vec<(LocalId, bool)>,
    depth: usize,
    visits: &mut usize,
) {
    match Arc::make_mut(&mut rebuilt.kind) {
        ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } => {
            for b in bounds.iter_mut() {
                b.set = simplify_const_rec(&b.set, const_info, policy, bound_locals, depth, visits);
            }
            let mark = bound_locals.len();
            for b in bounds.iter() {
                bound_locals.extend(b.vars.locals().iter().map(|&id| (id, true)));
            }
            *body = simplify_const_rec(body, const_info, policy, bound_locals, depth, visits);
            bound_locals.truncate(mark);
        }
        ExprKind::SetMap { expr, bounds } => {
            for b in bounds.iter_mut() {
                b.set = simplify_const_rec(&b.set, const_info, policy, bound_locals, depth, visits);
            }
            let mark = bound_locals.len();
            for b in bounds.iter() {
                bound_locals.extend(b.vars.locals().iter().map(|&id| (id, true)));
            }
            *expr = simplify_const_rec(expr, const_info, policy, bound_locals, depth, visits);
            bound_locals.truncate(mark);
        }
        ExprKind::SetFilter { bound, pred } => {
            bound.set = simplify_const_rec(&bound.set, const_info, policy, bound_locals, depth, visits);
            let mark = bound_locals.len();
            bound_locals.extend(bound.vars.locals().iter().map(|&id| (id, true)));
            *pred = simplify_const_rec(pred, const_info, policy, bound_locals, depth, visits);
            bound_locals.truncate(mark);
        }
        ExprKind::Choose { vars, set, body } => {
            let has_set = if let Some(s) = set {
                *s = simplify_const_rec(s, const_info, policy, bound_locals, depth, visits);
                true
            } else {
                false
            };
            let mark = bound_locals.len();
            bound_locals.extend(vars.locals().iter().map(|&id| (id, has_set)));
            *body = simplify_const_rec(body, const_info, policy, bound_locals, depth, visits);
            bound_locals.truncate(mark);
        }
        ExprKind::Lambda { params: vars, body }
        | ExprKind::QuantUnbounded { vars, body, .. }
        | ExprKind::TemporalQuant { vars, body, .. } => {
            let mark = bound_locals.len();
            bound_locals.extend(vars.iter().map(|&id| (id, false)));
            *body = simplify_const_rec(body, const_info, policy, bound_locals, depth, visits);
            bound_locals.truncate(mark);
        }
        _ => {
            visit::children_mut(rebuilt, &mut |c| *c = simplify_const_rec(c, const_info, policy, bound_locals, depth, visits));
        }
    }
}

fn try_fold_derived_node(
    rebuilt: &Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    bound_locals: &[(LocalId, bool)],
    span: Span,
) -> Option<Expr> {
    match &*rebuilt.kind {
        ExprKind::Builtin { op: B::Cardinality, args } if args.len() == 1 => {
            const_set_card(&args[0], const_info).map(|n| Expr::new(ExprKind::Num(i128::from(n)), span))
        }
        ExprKind::Builtin { op: B::Len, args } if args.len() == 1 => {
            if let ExprKind::Tuple(es) = &*args[0].kind {
                if es.iter().all(|el| is_provably_infallible(el, const_info, bound_locals, 0)) {
                    return i32::try_from(es.len()).ok().map(|n| Expr::new(ExprKind::Num(i128::from(n)), span));
                }
            }
            None
        }
        ExprKind::Builtin { op: op @ (B::Plus | B::Minus | B::Mul), args } if args.len() == 2 => {
            let (a, b) = (const_int(&args[0], const_info)?, const_int(&args[1], const_info)?);
            let res = match op {
                B::Plus => a.checked_add(b),
                B::Minus => a.checked_sub(b),
                B::Mul => a.checked_mul(b),
                _ => None,
            };
            res.map(|v| Expr::new(ExprKind::Num(i128::from(v)), span))
        }
        ExprKind::Builtin { op: op @ (B::Lt | B::Le | B::Gt | B::Ge | B::Eq | B::Neq), args } if args.len() == 2 => {
            let (a, b) = (const_int(&args[0], const_info)?, const_int(&args[1], const_info)?);
            let bval = match op {
                B::Lt => a < b,
                B::Le => a <= b,
                B::Gt => a > b,
                B::Ge => a >= b,
                B::Eq => a == b,
                B::Neq => a != b,
                _ => unreachable!(),
            };
            Some(Expr::new(ExprKind::Bool(bval), span))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn try_fold_basic_node(
    rebuilt: &Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    policy: ConstFoldPolicy,
    bound_locals: &mut Vec<(LocalId, bool)>,
    depth: usize,
    span: Span,
    visits: &mut usize,
) -> Option<Expr> {
    match &*rebuilt.kind {
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            if let ExprKind::Bool(b) = &*args[0].kind {
                return Some(Expr::new(ExprKind::Bool(!b), span));
            }
        }
        ExprKind::Builtin { op: op @ (B::Eq | B::Neq), args } if args.len() == 2 => {
            let eq = match (&*args[0].kind, &*args[1].kind) {
                (ExprKind::Str(a), ExprKind::Str(b)) => Some(a == b),
                (ExprKind::Bool(a), ExprKind::Bool(b)) => Some(a == b),
                (ExprKind::Num(a), ExprKind::Num(b)) if i32::try_from(*a).is_ok() && i32::try_from(*b).is_ok() => Some(a == b),
                _ => None,
            };
            if let Some(eq) = eq {
                return Some(Expr::new(ExprKind::Bool(if *op == B::Eq { eq } else { !eq }), span));
            }
        }
        ExprKind::Builtin { op: op @ (B::In | B::NotIn), args } if args.len() == 2 => {
            if let (ExprKind::Str(key), ExprKind::Builtin { op: B::Domain, args: dargs }) = (&*args[0].kind, &*args[1].kind) {
                if let [rec] = dargs.as_slice() {
                    if let Some(keys) = constant_record_domain_keys(rec, const_info, bound_locals) {
                        let member = keys.contains(key);
                        return Some(Expr::new(ExprKind::Bool(if *op == B::In { member } else { !member }), span));
                    }
                }
            }
        }
        ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => match &*args[0].kind {
            ExprKind::Bool(false) => return Some(Expr::new(ExprKind::Bool(true), span)),
            ExprKind::Bool(true) if is_syntactically_boolean(&args[1], 0) => return Some(args[1].clone()),
            _ => {}
        },
        ExprKind::Builtin { op: B::Equiv, args } if args.len() == 2 => match (&*args[0].kind, &*args[1].kind) {
            (ExprKind::Bool(true), _) if is_syntactically_boolean(&args[1], 0) => return Some(args[1].clone()),
            (_, ExprKind::Bool(true)) if is_syntactically_boolean(&args[0], 0) => return Some(args[0].clone()),
            (ExprKind::Bool(false), ExprKind::Bool(b)) => return Some(Expr::new(ExprKind::Bool(!b), span)),
            (ExprKind::Bool(false), _) if is_syntactically_boolean(&args[1], 0) => {
                return Some(Expr::new(ExprKind::Builtin { op: B::Not, args: vec![args[1].clone()] }, span));
            }
            (_, ExprKind::Bool(false)) if is_syntactically_boolean(&args[0], 0) => {
                return Some(Expr::new(ExprKind::Builtin { op: B::Not, args: vec![args[0].clone()] }, span));
            }
            _ => {}
        },
        ExprKind::If { cond, then, els } => match &*cond.kind {
            ExprKind::Bool(true) => return Some(then.clone()),
            ExprKind::Bool(false) => return Some(els.clone()),
            _ => {}
        },
        ExprKind::Case { arms, other } => {
            let mut kept = Vec::with_capacity(arms.len());
            for (g, b) in arms {
                match &*g.kind {
                    ExprKind::Bool(false) => continue,
                    ExprKind::Bool(true) if kept.is_empty() => return Some(b.clone()),
                    _ => kept.push((g.clone(), b.clone())),
                }
            }
            if kept.is_empty() {
                if let Some(o) = other {
                    return Some(o.clone());
                }
            } else if kept.len() != arms.len() {
                return Some(Expr::new(ExprKind::Case { arms: kept, other: other.clone() }, span));
            }
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => match (&*func.kind, &*args[0].kind) {
            (ExprKind::Tuple(es), ExprKind::Num(n)) => {
                if let Ok(idx) = usize::try_from(*n) {
                    if (1..=es.len()).contains(&idx)
                        && es.iter().enumerate().all(|(i, x)| i + 1 == idx || is_provably_infallible(x, const_info, bound_locals, 0))
                    {
                        return Some(es[idx - 1].clone());
                    }
                }
            }
            (_, ExprKind::Str(field)) => {
                if let Some(val) = fold_constant_record_field(func, field, const_info, policy, bound_locals, depth, visits) {
                    return Some(val);
                }
            }
            _ => {}
        },
        ExprKind::Field { record, field } => {
            if let Some(val) = fold_constant_record_field(record, field, const_info, policy, bound_locals, depth, visits) {
                return Some(val);
            }
        }
        ExprKind::And(es) if !es.is_empty() => {
            let kept: Vec<Expr> = es.iter().filter(|x| !matches!(&*x.kind, ExprKind::Bool(true))).cloned().collect();
            if kept.is_empty() {
                return Some(Expr::new(ExprKind::Bool(true), span));
            }
            if matches!(&*kept[0].kind, ExprKind::Bool(false)) {
                return Some(Expr::new(ExprKind::Bool(false), span));
            }
            if kept.len() == 1 {
                if is_syntactically_boolean(&kept[0], 0) {
                    return kept.into_iter().next();
                }
                return None;
            }
            if kept.len() != es.len() {
                return Some(Expr::new(ExprKind::And(kept), span));
            }
        }
        ExprKind::Or(es) if !es.is_empty() => {
            let kept: Vec<Expr> = es.iter().filter(|x| !matches!(&*x.kind, ExprKind::Bool(false))).cloned().collect();
            if kept.is_empty() {
                return Some(Expr::new(ExprKind::Bool(false), span));
            }
            if matches!(&*kept[0].kind, ExprKind::Bool(true)) {
                return Some(Expr::new(ExprKind::Bool(true), span));
            }
            if kept.len() == 1 {
                if is_syntactically_boolean(&kept[0], 0) {
                    return kept.into_iter().next();
                }
                return None;
            }
            if kept.len() != es.len() {
                return Some(Expr::new(ExprKind::Or(kept), span));
            }
        }
        _ => {}
    }
    None
}

fn simplify_const_rec(
    e: &Expr,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    policy: ConstFoldPolicy,
    bound_locals: &mut Vec<(LocalId, bool)>,
    depth: usize,
    visits: &mut usize,
) -> Expr {
    *visits += 1;
    if depth >= MAX_SIMPLIFY_DEPTH {
        return e.clone();
    }
    let span = e.span;
    let mut rebuilt = Expr::new((*e.kind).clone(), span);
    simplify_const_children(&mut rebuilt, const_info, policy, bound_locals, depth + 1, visits);

    if policy == ConstFoldPolicy::DerivedCheckedArith {
        if let Some(folded) = try_fold_derived_node(&rebuilt, const_info, bound_locals, span) {
            return folded;
        }
    }
    if let Some(folded) = try_fold_basic_node(&rebuilt, const_info, policy, bound_locals, depth, span, visits) {
        return folded;
    }
    rebuilt
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sp() -> Span {
        Span::default()
    }

    fn num(n: i128) -> Expr {
        Expr::new(ExprKind::Num(n), sp())
    }

    fn str_e(s: &str) -> Expr {
        Expr::new(ExprKind::Str(Arc::from(s)), sp())
    }

    fn rec_field_proj(a_val: Expr) -> Expr {
        let rec = Expr::new(ExprKind::Record(vec![(Arc::from("a"), a_val), (Arc::from("b"), num(2))]), sp());
        Expr::new(ExprKind::Field { record: rec, field: Arc::from("b") }, sp())
    }

    fn rec_domain_check(a_val: Expr) -> Expr {
        let rec = Expr::new(ExprKind::Record(vec![(Arc::from("a"), a_val), (Arc::from("b"), num(2))]), sp());
        let dom = Expr::new(ExprKind::Builtin { op: B::Domain, args: vec![rec] }, sp());
        Expr::new(ExprKind::Builtin { op: B::In, args: vec![str_e("b"), dom] }, sp())
    }

    fn tuple_proj(first: Expr) -> Expr {
        let tup = Expr::new(ExprKind::Tuple(vec![first, num(2)]), sp());
        Expr::new(ExprKind::FnApp { func: tup, args: vec![num(2)] }, sp())
    }

    fn simplify_pure_const(e: &Expr) -> Expr {
        simplify_pure_const_with(e, &BTreeMap::new())
    }

    #[test]
    fn simplify_gates_consts_on_cfg_value_bindings() {
        let c = ConstId(0);
        let c_expr = Expr::new(ExprKind::Const(c), sp());

        // Empty const_info rejects all Const(_) expressions.
        for e in [rec_field_proj(c_expr.clone()), rec_domain_check(c_expr.clone()), tuple_proj(c_expr.clone())] {
            let out = simplify_pure_const(&e);
            assert!(!matches!(&*out.kind, ExprKind::Num(2) | ExprKind::Bool(true)), "must not simplify unassigned const: {out:?}");
        }

        // ConstInfo::Subst and ConstInfo::Builtin must NOT be treated as infallible values.
        for bad_info in [ConstInfo::Subst(DefId(0)), ConstInfo::Builtin(B::Nat)] {
            let map = BTreeMap::from([(c, bad_info)]);
            let out = simplify_pure_const_with(&rec_field_proj(c_expr.clone()), &map);
            assert!(matches!(&*out.kind, ExprKind::Field { .. }), "must not simplify non-value const: {out:?}");
        }

        // ConstInfo::Value simplifies record projections, DOMAIN checks, and tuple projections.
        let val = CfgValue::Int(5);
        let assigned = BTreeMap::from([(c, ConstInfo::Value(&val))]);
        assert!(matches!(&*simplify_pure_const_with(&rec_field_proj(c_expr.clone()), &assigned).kind, ExprKind::Num(2)));
        assert!(matches!(&*simplify_pure_const_with(&rec_domain_check(c_expr.clone()), &assigned).kind, ExprKind::Bool(true)));
        assert!(matches!(&*simplify_pure_const_with(&tuple_proj(c_expr), &assigned).kind, ExprKind::Num(2)));
    }

    #[test]
    fn simplify_gates_locals_on_in_scope_value_binders() {
        let k = LocalId(0);
        let k_expr = Expr::new(ExprKind::Local(k), sp());
        let set_12 = Expr::new(ExprKind::SetEnum(vec![num(1), num(2)]), sp());
        let bound = Bound { vars: BoundVars::Many(vec![k]), set: set_12.clone() };

        // Unbound local is NOT simplified.
        assert!(matches!(&*simplify_pure_const(&rec_field_proj(k_expr.clone())).kind, ExprKind::Field { .. }));

        // Value-bound locals inside Quant, FnConstruct, SetMap, SetFilter, and bounded Choose simplify.
        let quant =
            Expr::new(ExprKind::Quant { kind: QuantKind::Forall, bounds: vec![bound.clone()], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::Quant { body, .. } = &*simplify_pure_const(&quant).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Num(2)));

        let fnc = Expr::new(ExprKind::FnConstruct { bounds: vec![bound.clone()], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::FnConstruct { body, .. } = &*simplify_pure_const(&fnc).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Num(2)));

        let smap = Expr::new(ExprKind::SetMap { expr: rec_field_proj(k_expr.clone()), bounds: vec![bound.clone()] }, sp());
        let ExprKind::SetMap { expr, .. } = &*simplify_pure_const(&smap).kind else { panic!() };
        assert!(matches!(&*expr.kind, ExprKind::Num(2)));

        let sfilt = Expr::new(ExprKind::SetFilter { bound: bound.clone(), pred: rec_domain_check(k_expr.clone()) }, sp());
        let ExprKind::SetFilter { pred, .. } = &*simplify_pure_const(&sfilt).kind else { panic!() };
        assert!(matches!(&*pred.kind, ExprKind::Bool(true)));

        let bchoose =
            Expr::new(ExprKind::Choose { vars: BoundVars::Many(vec![k]), set: Some(set_12), body: rec_domain_check(k_expr.clone()) }, sp());
        let ExprKind::Choose { body, .. } = &*simplify_pure_const(&bchoose).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Bool(true)));

        // Non-value binders (Lambda, unbounded Choose, QuantUnbounded, TemporalQuant) and
        // references inside a bound's own set expression must NOT treat the local as infallible.
        let lam = Expr::new(ExprKind::Lambda { params: vec![k], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::Lambda { body, .. } = &*simplify_pure_const(&lam).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Field { .. }));

        let uchoose = Expr::new(ExprKind::Choose { vars: BoundVars::Many(vec![k]), set: None, body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::Choose { body, .. } = &*simplify_pure_const(&uchoose).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Field { .. }));

        let uquant =
            Expr::new(ExprKind::QuantUnbounded { kind: QuantKind::Forall, vars: vec![k], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::QuantUnbounded { body, .. } = &*simplify_pure_const(&uquant).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Field { .. }));

        let tquant =
            Expr::new(ExprKind::TemporalQuant { kind: QuantKind::Exists, vars: vec![k], body: rec_field_proj(k_expr.clone()) }, sp());
        let ExprKind::TemporalQuant { body, .. } = &*simplify_pure_const(&tquant).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Field { .. }));

        let sibling_set = Expr::new(
            ExprKind::Quant {
                kind: QuantKind::Forall,
                bounds: vec![bound, Bound { vars: BoundVars::Many(vec![LocalId(1)]), set: rec_field_proj(k_expr) }],
                body: Expr::new(ExprKind::Bool(true), sp()),
            },
            sp(),
        );
        let ExprKind::Quant { bounds, .. } = &*simplify_pure_const(&sibling_set).kind else { panic!() };
        assert!(matches!(&*bounds[1].set.kind, ExprKind::Field { .. }));
    }

    #[test]
    fn basic_vs_derived_policy_parity_shadowing_cardinality_overflow_and_linear_depth() {
        let k = LocalId(0);
        let k_expr = Expr::new(ExprKind::Local(k), sp());
        let set_12 = Expr::new(ExprKind::SetEnum(vec![num(1), num(2)]), sp());
        let bound = Bound { vars: BoundVars::Many(vec![k]), set: set_12 };

        // 1. Binder shadowing: a call-by-name LAMBDA shadowing an outer value-bound
        // local must prevent both `Basic` and `DerivedCheckedArith` from treating `k`
        // as infallible (blocking record projection and `Len(<<k, 1>>)`).
        let len_tup =
            Expr::new(ExprKind::Builtin { op: B::Len, args: vec![Expr::new(ExprKind::Tuple(vec![k_expr.clone(), num(1)]), sp())] }, sp());
        let shadowed_rec = Expr::new(
            ExprKind::Quant {
                kind: QuantKind::Forall,
                bounds: vec![bound.clone()],
                body: Expr::new(ExprKind::Lambda { params: vec![k], body: rec_field_proj(k_expr.clone()) }, sp()),
            },
            sp(),
        );
        let shadowed_len = Expr::new(
            ExprKind::Quant {
                kind: QuantKind::Forall,
                bounds: vec![bound.clone()],
                body: Expr::new(ExprKind::Lambda { params: vec![k], body: len_tup.clone() }, sp()),
            },
            sp(),
        );
        let unshadowed_len = Expr::new(ExprKind::Quant { kind: QuantKind::Forall, bounds: vec![bound], body: len_tup }, sp());
        for policy in [ConstFoldPolicy::Basic, ConstFoldPolicy::DerivedCheckedArith] {
            let ExprKind::Quant { body, .. } = &*simplify_const_with(&shadowed_rec, &BTreeMap::new(), policy).kind else { panic!() };
            let ExprKind::Lambda { body: inner, .. } = &*body.kind else { panic!() };
            assert!(matches!(&*inner.kind, ExprKind::Field { .. }), "shadowed LAMBDA param must not fold under {policy:?}");
        }
        let ExprKind::Quant { body, .. } = &*simplify_derived_expr(&shadowed_len, &BTreeMap::new()).kind else { panic!() };
        let ExprKind::Lambda { body: inner, .. } = &*body.kind else { panic!() };
        assert!(matches!(&*inner.kind, ExprKind::Builtin { op: B::Len, .. }), "shadowed LAMBDA param must not fold Len");
        let ExprKind::Quant { body, .. } = &*simplify_derived_expr(&unshadowed_len, &BTreeMap::new()).kind else { panic!() };
        assert!(matches!(&*body.kind, ExprKind::Num(2)), "value-bound local in Len(<<k, 1>>) must fold to 2");

        // 2. Homogeneous vs inhomogeneous `.cfg` set `Cardinality`.
        let c_hom = ConstId(0);
        let c_inhom = ConstId(1);
        let hom_val = CfgValue::Set(vec![CfgValue::Str("a".into()), CfgValue::Str("b".into()), CfgValue::Str("a".into())]);
        let inhom_val = CfgValue::Set(vec![CfgValue::Int(1), CfgValue::Str("a".into())]);
        let const_info = BTreeMap::from([(c_hom, ConstInfo::Value(&hom_val)), (c_inhom, ConstInfo::Value(&inhom_val))]);
        let card_hom = Expr::new(ExprKind::Builtin { op: B::Cardinality, args: vec![Expr::new(ExprKind::Const(c_hom), sp())] }, sp());
        let card_inhom = Expr::new(ExprKind::Builtin { op: B::Cardinality, args: vec![Expr::new(ExprKind::Const(c_inhom), sp())] }, sp());
        // Basic leaves Cardinality untouched; DerivedCheckedArith folds deduplicated homogeneous set only.
        assert!(matches!(&*simplify_pure_const_with(&card_hom, &const_info).kind, ExprKind::Builtin { op: B::Cardinality, .. }));
        assert!(matches!(&*simplify_derived_expr(&card_hom, &const_info).kind, ExprKind::Num(2)));
        assert!(matches!(&*simplify_derived_expr(&card_inhom, &const_info).kind, ExprKind::Builtin { op: B::Cardinality, .. }));

        // 3. `i32::MAX + 1` overflow must NOT fold.
        let overflow_add = Expr::new(ExprKind::Builtin { op: B::Plus, args: vec![num(i128::from(i32::MAX)), num(1)] }, sp());
        assert!(matches!(&*simplify_derived_expr(&overflow_add, &BTreeMap::new()).kind, ExprKind::Builtin { op: B::Plus, .. }));
        let ok_add = Expr::new(ExprKind::Builtin { op: B::Plus, args: vec![num(i128::from(i32::MAX) - 1), num(1)] }, sp());
        assert!(matches!(&*simplify_derived_expr(&ok_add, &BTreeMap::new()).kind, ExprKind::Num(n) if *n == i128::from(i32::MAX)));

        // 4. Deeply nested arithmetic tree (depth 80) folds in a single linear pass
        // without quadratic re-walking or hitting the old 64-depth cliff.
        let mut chain = num(0);
        for _ in 0..80 {
            chain = Expr::new(ExprKind::Builtin { op: B::Plus, args: vec![chain, num(1)] }, sp());
        }
        assert!(matches!(&*simplify_derived_expr(&chain, &BTreeMap::new()).kind, ExprKind::Num(80)));

        // Also exercise a non-folding deep binary tree (2^13 - 1 = 8,191 nodes) where
        // an O(depth * |E|) re-walk would waste >100k visits.
        let mut tree = Expr::new(ExprKind::Var(VarId(0)), sp());
        for _ in 0..12 {
            tree = Expr::new(ExprKind::Builtin { op: B::Plus, args: vec![tree.clone(), tree] }, sp());
        }
        let folded_tree = simplify_derived_expr(&tree, &BTreeMap::new());
        assert!(matches!(&*folded_tree.kind, ExprKind::Builtin { op: B::Plus, .. }));

        // 5. Leading identities before a short-circuiting literal fold to the
        // short-circuit result, while any earlier non-literal operand blocks
        // short-circuiting so its evaluation/errors are preserved.
        let v0 = Expr::new(ExprKind::Var(VarId(0)), sp());
        let v1 = Expr::new(ExprKind::Var(VarId(1)), sp());
        let b_true = Expr::new(ExprKind::Bool(true), sp());
        let b_false = Expr::new(ExprKind::Bool(false), sp());
        let and_lead_id = Expr::new(ExprKind::And(vec![b_true.clone(), b_false.clone(), v0.clone()]), sp());
        let or_lead_id = Expr::new(ExprKind::Or(vec![b_false.clone(), b_true.clone(), v0.clone()]), sp());
        let and_partial_prefix = Expr::new(ExprKind::And(vec![b_true.clone(), v1.clone(), b_false.clone(), v0.clone()]), sp());
        let or_partial_prefix = Expr::new(ExprKind::Or(vec![b_false, v1, b_true, v0]), sp());
        for policy in [ConstFoldPolicy::Basic, ConstFoldPolicy::DerivedCheckedArith] {
            assert!(matches!(&*simplify_const_with(&and_lead_id, &BTreeMap::new(), policy).kind, ExprKind::Bool(false)));
            assert!(matches!(&*simplify_const_with(&or_lead_id, &BTreeMap::new(), policy).kind, ExprKind::Bool(true)));
            let ExprKind::And(es) = &*simplify_const_with(&and_partial_prefix, &BTreeMap::new(), policy).kind else {
                panic!("partial prefix before FALSE must not short-circuit under {policy:?}");
            };
            assert_eq!(es.len(), 3);
            let ExprKind::Or(es) = &*simplify_const_with(&or_partial_prefix, &BTreeMap::new(), policy).kind else {
                panic!("partial prefix before TRUE must not short-circuit under {policy:?}");
            };
            assert_eq!(es.len(), 3);
        }
    }

    #[test]
    fn nested_record_except_projections_are_linear_on_untouched_payload_and_fold_real_at() {
        let empty = BTreeMap::new();
        // Non-folding payload of 2^10 - 1 = 1,023 AST nodes.
        let mut payload = Expr::new(ExprKind::Var(VarId(0)), sp());
        for _ in 0..9 {
            payload = Expr::new(ExprKind::Builtin { op: B::Plus, args: vec![payload.clone(), payload] }, sp());
        }
        let (_, payload_visits) = simplify_const_with_visits(&payload, &empty, ConstFoldPolicy::DerivedCheckedArith);
        assert_eq!(payload_visits, 1023);

        // 1. Wrap `payload` in 20 nested record projections updating unrelated field `b`
        // (alternating literal `1` and infallible `@`-using `<<@, 1>>`, and alternating
        // `.a` and `["a"]`). Untouched field `a` must never be re-folded: total visits
        // stay O(N + D) instead of O(D * N).
        let mut wrapped = payload.clone();
        for i in 0..20 {
            let rec = Expr::new(ExprKind::Record(vec![(Arc::from("a"), wrapped), (Arc::from("b"), num(0))]), sp());
            let rhs = if i % 2 == 0 { num(1) } else { Expr::new(ExprKind::Tuple(vec![Expr::new(ExprKind::At, sp()), num(1)]), sp()) };
            let exc = Expr::new(ExprKind::Except { base: rec, updates: vec![(vec![ExceptKey::Field(Arc::from("b"))], rhs)] }, sp());
            wrapped = if i % 2 == 0 {
                Expr::new(ExprKind::Field { record: exc, field: Arc::from("a") }, sp())
            } else {
                Expr::new(ExprKind::FnApp { func: exc, args: vec![str_e("a")] }, sp())
            };
        }
        let (folded_wrapped, wrapped_visits) = simplify_const_with_visits(&wrapped, &empty, ConstFoldPolicy::DerivedCheckedArith);
        assert!(matches!(&*folded_wrapped.kind, ExprKind::Builtin { op: B::Plus, .. }));
        assert!(
            wrapped_visits < payload_visits + 300,
            "nested projections of untouched payload must stay linear (got {wrapped_visits}, payload={payload_visits})"
        );

        // 2. `@`-free overwrite of the SAME field `a` (`[r EXCEPT !.a = payload].a`)
        // and `@@` left-override of an `@`-updated field must NOT re-walk `payload`.
        let base_ab = Expr::new(ExprKind::Record(vec![(Arc::from("a"), num(0)), (Arc::from("b"), num(0))]), sp());
        let same_field_no_at = Expr::new(
            ExprKind::Field {
                record: Expr::new(
                    ExprKind::Except { base: base_ab.clone(), updates: vec![(vec![ExceptKey::Field(Arc::from("a"))], payload.clone())] },
                    sp(),
                ),
                field: Arc::from("a"),
            },
            sp(),
        );
        let (_, no_at_visits) = simplify_const_with_visits(&same_field_no_at, &empty, ConstFoldPolicy::DerivedCheckedArith);
        assert!(no_at_visits < payload_visits + 30, "`@`-free EXCEPT overwrite must not re-walk payload (got {no_at_visits})");

        let at_plus_one = Expr::new(ExprKind::Builtin { op: B::Plus, args: vec![Expr::new(ExprKind::At, sp()), num(1)] }, sp());
        let at_exc = Expr::new(
            ExprKind::Except { base: base_ab, updates: vec![(vec![ExceptKey::Field(Arc::from("a"))], at_plus_one.clone())] },
            sp(),
        );
        let left_override = Expr::new(
            ExprKind::Field {
                record: Expr::new(
                    ExprKind::Builtin {
                        op: B::AtAt,
                        args: vec![Expr::new(ExprKind::Record(vec![(Arc::from("a"), payload)]), sp()), at_exc.clone()],
                    },
                    sp(),
                ),
                field: Arc::from("a"),
            },
            sp(),
        );
        let (_, override_visits) = simplify_const_with_visits(&left_override, &empty, ConstFoldPolicy::DerivedCheckedArith);
        assert!(
            override_visits < payload_visits + 40,
            "`@@` left-override must clear substituted_at flag for overridden field (got {override_visits})"
        );

        // 3. Real free-`@` substitution on the selected field MUST fold under
        // `DerivedCheckedArith` for both `.a`, `["a"]`, and surviving `@@` fields.
        let real_at_field = Expr::new(ExprKind::Field { record: at_exc.clone(), field: Arc::from("a") }, sp());
        let real_at_fnapp = Expr::new(ExprKind::FnApp { func: at_exc.clone(), args: vec![str_e("a")] }, sp());
        let real_at_atat = Expr::new(
            ExprKind::Field {
                record: Expr::new(
                    ExprKind::Builtin {
                        op: B::AtAt,
                        args: vec![Expr::new(ExprKind::Record(vec![(Arc::from("c"), num(9))]), sp()), at_exc],
                    },
                    sp(),
                ),
                field: Arc::from("a"),
            },
            sp(),
        );
        for expr in [&real_at_field, &real_at_fnapp, &real_at_atat] {
            let out = simplify_derived_expr(expr, &empty);
            assert!(matches!(&*out.kind, ExprKind::Num(1)), "expected real `@` update `0 + 1` to fold to 1, got {out:?}");
        }
        // Under `Basic`, `0 + 1` stays unfolded (`Plus`).
        assert!(matches!(&*simplify_pure_const_with(&real_at_field, &empty).kind, ExprKind::Builtin { op: B::Plus, .. }));
    }
}

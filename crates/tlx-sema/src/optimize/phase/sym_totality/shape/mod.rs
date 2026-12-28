//! Checked 32-bit interval arithmetic, shape lattice operations, and place helpers.

mod domain_prove;
mod layout;
mod queries;

use std::sync::Arc;

use super::{CheckEnv, MvType, PlaceKey, Shape, MAX_SHAPE_DEPTH, MAX_SHAPE_NODES, MAX_STR_SET, MAX_UNION_MEMBERS, MAX_UNMOVED_SET};
use crate::{builtins::Builtin as B, hir::*};

pub(super) use super::super::hir_util::mentions_local;
pub(crate) use layout::shape_is_key_free;
pub(super) use layout::{shape_has_int_key, shape_has_unbounded_str, shape_to_scalarset_layout};
pub(super) use queries::*;

pub(super) fn expr_alpha_eq(a: &Expr, ap: bool, b: &Expr, bp: bool) -> bool {
    super::super::hir_util::expr_alpha_eq_primed(a, ap, b, bp, &[])
}

pub(super) fn expr_alpha_eq_with_map(a: &Expr, ap: bool, b: &Expr, bp: bool, initial_map: &[(LocalId, LocalId)]) -> bool {
    super::super::hir_util::expr_alpha_eq_primed(a, ap, b, bp, initial_map)
}

/// Peel `TLCEval` wrappers and 1-element bulleted `And([single])` / `Or([single])`
/// connectives without altering Boolean semantics.
pub(in crate::optimize::phase::sym_totality) fn peel_singleton_connectives(mut e: &Expr) -> &Expr {
    loop {
        match &*e.kind {
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => e = &args[0],
            ExprKind::And(es) | ExprKind::Or(es) if es.len() == 1 => e = &es[0],
            _ => return e,
        }
    }
}

/// True iff enumerating `e` always yields materialized `Value::Set` elements
/// (never a `LazySet`), as for `SUBSET S`, `kSubset(k, S)`, and filters/subtractions
/// over such domains.
pub(in crate::optimize::phase::sym_totality) fn domain_yields_materialized_sets(e: &Expr) -> bool {
    match &*peel_singleton_connectives(e).kind {
        ExprKind::Builtin { op: B::Subset | B::KSubset, .. } => true,
        ExprKind::SetFilter { bound, .. } => domain_yields_materialized_sets(&bound.set),
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => domain_yields_materialized_sets(&args[0]),
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
            domain_yields_materialized_sets(&args[0]) && domain_yields_materialized_sets(&args[1])
        }
        _ => false,
    }
}

const MAX_NEGATE_FACT_DEPTH: usize = 32;

/// Construct a semantically equivalent negation of a total Boolean formula body
/// for De Morgan fact propagation (e.g., `~(\A x \in S : ~P(x))` -> `\E x \in S : P(x)`).
pub(in crate::optimize::phase::sym_totality) fn negate_fact_body(e: &Expr, depth: usize) -> Expr {
    let inner = peel_singleton_connectives(e);
    if depth >= MAX_NEGATE_FACT_DEPTH {
        return Expr::new(ExprKind::Builtin { op: B::Not, args: vec![inner.clone()] }, inner.span);
    }
    match &*inner.kind {
        ExprKind::Bool(b) => Expr::new(ExprKind::Bool(!*b), inner.span),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => peel_singleton_connectives(&args[0]).clone(),
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            Expr::new(ExprKind::Builtin { op: B::Neq, args: args.clone() }, inner.span)
        }
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            Expr::new(ExprKind::Builtin { op: B::Eq, args: args.clone() }, inner.span)
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            Expr::new(ExprKind::Builtin { op: B::NotIn, args: args.clone() }, inner.span)
        }
        ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
            Expr::new(ExprKind::Builtin { op: B::In, args: args.clone() }, inner.span)
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if !bounds.is_empty() => Expr::new(
            ExprKind::Quant { kind: QuantKind::Exists, bounds: bounds.clone(), body: negate_fact_body(body, depth + 1) },
            inner.span,
        ),
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } if !bounds.is_empty() => Expr::new(
            ExprKind::Quant { kind: QuantKind::Forall, bounds: bounds.clone(), body: negate_fact_body(body, depth + 1) },
            inner.span,
        ),
        _ => Expr::new(ExprKind::Builtin { op: B::Not, args: vec![inner.clone()] }, inner.span),
    }
}

// ---- Checked 32-bit interval arithmetic ----

pub(super) fn arith_add((al, ah): (i32, i32), (bl, bh): (i32, i32)) -> Option<(i32, i32)> {
    let lo = i32::try_from(al as i128 + bl as i128).ok()?;
    let hi = i32::try_from(ah as i128 + bh as i128).ok()?;
    Some((lo, hi))
}

pub(super) fn arith_sub((al, ah): (i32, i32), (bl, bh): (i32, i32)) -> Option<(i32, i32)> {
    let lo = i32::try_from(al as i128 - bh as i128).ok()?;
    let hi = i32::try_from(ah as i128 - bl as i128).ok()?;
    Some((lo, hi))
}

pub(super) fn arith_mul((al, ah): (i32, i32), (bl, bh): (i32, i32)) -> Option<(i32, i32)> {
    let corners = [al as i128 * bl as i128, al as i128 * bh as i128, ah as i128 * bl as i128, ah as i128 * bh as i128];
    let lo = i32::try_from(*corners.iter().min()?).ok()?;
    let hi = i32::try_from(*corners.iter().max()?).ok()?;
    Some((lo, hi))
}

pub(super) fn arith_neg(lo: i32, hi: i32) -> Option<(i32, i32)> {
    let nlo = i32::try_from(-(hi as i128)).ok()?;
    let nhi = i32::try_from(-(lo as i128)).ok()?;
    Some((nlo, nhi))
}

/// Conservative positive-divisor `\div` covering BOTH `Integers` (floor) and `Naturals` (quirky trunc).
pub(super) fn arith_div_pos((al, ah): (i32, i32), (bl, bh): (i32, i32)) -> Option<(i32, i32)> {
    if bl <= 0 {
        return None;
    }
    let mut lo = i32::MAX;
    let mut hi = i32::MIN;
    for a in [al, ah] {
        for b in [bl, bh] {
            let floor = a.div_euclid(b);
            let mut nat = a.wrapping_div(b);
            if nat < 0 && nat.wrapping_mul(b) != a {
                nat -= 1;
            }
            lo = lo.min(floor).min(nat);
            hi = hi.max(floor).max(nat);
        }
    }
    Some((lo, hi))
}

pub(super) fn arith_mod_pos(_: (i32, i32), (bl, bh): (i32, i32)) -> Option<(i32, i32)> {
    if bl <= 0 {
        return None;
    }
    Some((0, bh - 1))
}

pub(super) fn arith_pow((al, ah): (i32, i32), (bl, bh): (i32, i32)) -> Option<(i32, i32)> {
    if al < 0 || bl < 0 || (al == 0 && bl == 0) {
        return None;
    }
    let lo = if bl == 0 {
        1
    } else if al == 0 {
        0
    } else {
        i32::try_from((al as i128).checked_pow(bl as u32)?).ok()?
    };
    let hi = i32::try_from((ah as i128).checked_pow(bh as u32)?).ok()?;
    Some((lo.min(hi), lo.max(hi)))
}

pub(super) fn arith_bin_shape(a: Shape, b: Shape, op: fn((i32, i32), (i32, i32)) -> Option<(i32, i32)>) -> Shape {
    match (a, b) {
        (Shape::Bottom, _) | (_, Shape::Bottom) => Shape::Bottom,
        (Shape::Int(Some(ba)), Shape::Int(Some(bb))) => op(ba, bb).map_or(Shape::Int(None), |r| Shape::Int(Some(r))),
        (Shape::Int(_), Shape::Int(_)) => Shape::Int(None),
        _ => Shape::Top,
    }
}

// ---- Place & variable frame helpers ----

pub(super) fn place_key_of(e: &Expr, in_prime: bool) -> Option<PlaceKey> {
    match &*e.kind {
        ExprKind::Local(l) => Some(PlaceKey::Local(*l)),
        ExprKind::Var(v) => Some(PlaceKey::Var(*v, in_prime)),
        ExprKind::Builtin { op: B::Prime, args } if !in_prime && args.len() == 1 => match &*args[0].kind {
            ExprKind::Var(v) => Some(PlaceKey::Var(*v, true)),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn fn_app_place(func: &Expr, args: &[Expr], in_prime: bool) -> Option<(VarId, bool, Vec<PlaceKey>)> {
    if args.len() != 1 {
        return None;
    }
    let last_key = place_key_of(&args[0], in_prime)?;
    let mut keys = vec![last_key];
    let mut cur = func;
    for _ in 0..8 {
        match &*cur.kind {
            ExprKind::Var(v) => {
                keys.reverse();
                return Some((*v, in_prime, keys));
            }
            ExprKind::Builtin { op: B::Prime, args: pa } if !in_prime && pa.len() == 1 => match &*pa[0].kind {
                ExprKind::Var(v) => {
                    keys.reverse();
                    return Some((*v, true, keys));
                }
                _ => return None,
            },
            ExprKind::FnApp { func: inner, args: iargs } if iargs.len() == 1 => {
                keys.push(place_key_of(&iargs[0], in_prime)?);
                cur = inner;
            }
            _ => return None,
        }
    }
    None
}

/// Resolve the `@` shape for an `EXCEPT` update, consulting `env.fn_app_overrides` when the base
/// variable has not yet been modified by an earlier update in the same `EXCEPT`.
pub(super) fn except_old_at_shape(base: &Expr, cur: &Shape, path: &[ExceptKey], in_prime: bool, env: &CheckEnv, unmodified: bool) -> Shape {
    if unmodified {
        let base_var = match &*base.kind {
            ExprKind::Var(v) => Some((*v, in_prime)),
            ExprKind::Builtin { op: B::Prime, args: pa } if !in_prime && pa.len() == 1 => match &*pa[0].kind {
                ExprKind::Var(v) => Some((*v, true)),
                _ => None,
            },
            _ => None,
        };
        if let Some((v, primed)) = base_var {
            let mut prefix_keys = Vec::new();
            for step in path {
                let ExceptKey::Index(ixs) = step else { break };
                if ixs.len() != 1 {
                    break;
                }
                let Some(pk) = place_key_of(&ixs[0], in_prime) else { break };
                prefix_keys.push(pk);
            }
            for len in (1..=prefix_keys.len()).rev() {
                if let Some(ov) = env.fn_app_overrides.get(&(v, primed, prefix_keys[..len].to_vec())) {
                    return lookup_except_path(ov, &path[len..]);
                }
            }
        }
    }
    lookup_except_path(cur, path)
}

pub(super) fn target_var(e: &Expr, primed: bool) -> Option<VarId> {
    if primed {
        let ExprKind::Builtin { op: B::Prime, args } = &*e.kind else { return None };
        if args.len() != 1 {
            return None;
        }
        match &*args[0].kind {
            ExprKind::Var(v) => Some(*v),
            _ => None,
        }
    } else {
        match &*e.kind {
            ExprKind::Var(v) => Some(*v),
            _ => None,
        }
    }
}

pub(super) fn collect_var_frame(e: &Expr, out: &mut std::collections::BTreeSet<VarId>) {
    match &*e.kind {
        ExprKind::Var(v) => {
            out.insert(*v);
        }
        ExprKind::Tuple(es) => {
            for item in es {
                collect_var_frame(item, out);
            }
        }
        _ => {}
    }
}

// ---- Shape lattice & algebra ----

pub(in crate::optimize::phase) fn join_shape(a: &Shape, b: &Shape) -> Shape {
    if a == b {
        return a.clone();
    }
    match (a, b) {
        (Shape::Bottom, x) | (x, Shape::Bottom) => x.clone(),
        (Shape::Top, _) | (_, Shape::Top) => Shape::Top,
        (Shape::Int(Some((al, ah))), Shape::Int(Some((bl, bh)))) => Shape::Int(Some(((*al).min(*bl), (*ah).max(*bh)))),
        (Shape::Int(_), Shape::Int(_)) => Shape::Int(None),
        (Shape::IntKey { groups: g1 }, Shape::IntKey { groups: g2 }) => {
            if g1 == g2 {
                Shape::IntKey { groups: *g1 }
            } else {
                Shape::Top
            }
        }
        (Shape::IntKey { .. }, Shape::Int(_)) | (Shape::Int(_), Shape::IntKey { .. }) => Shape::Top,
        (Shape::Str { groups: g1, unmoved: u1 }, Shape::Str { groups: g2, unmoved: u2 }) => {
            let unmoved = match (u1, u2) {
                (Some(s1), Some(s2)) => {
                    if s2.is_empty() || Arc::ptr_eq(s1, s2) {
                        Some(Arc::clone(s1))
                    } else if s1.is_empty() {
                        Some(Arc::clone(s2))
                    } else {
                        let mut m = (**s1).clone();
                        m.extend(s2.iter().cloned());
                        (m.len() <= MAX_STR_SET).then(|| Arc::new(m))
                    }
                }
                _ => None,
            };
            Shape::Str { groups: g1 | g2, unmoved }
        }
        (Shape::Model { groups: g1, mv_type: t1, unmoved: u1 }, Shape::Model { groups: g2, mv_type: t2, unmoved: u2 }) => {
            let unmoved = match (u1, u2) {
                (Some(a), Some(b)) => {
                    if b.is_empty() || Arc::ptr_eq(a, b) {
                        Some(Arc::clone(a))
                    } else if a.is_empty() {
                        Some(Arc::clone(b))
                    } else {
                        let mut m = (**a).clone();
                        m.extend(b.iter().cloned());
                        (m.len() <= MAX_UNMOVED_SET).then(|| Arc::new(m))
                    }
                }
                _ => None,
            };
            Shape::Model { groups: g1 | g2, mv_type: t1.join(*t2), unmoved }
        }
        (Shape::Set { elem: e1, finite: f1, max_card: c1 }, Shape::Set { elem: e2, finite: f2, max_card: c2 }) => {
            let max_card = match (c1, c2) {
                (Some(x), Some(y)) => Some((*x).max(*y)),
                _ => None,
            };
            Shape::Set { elem: Box::new(join_shape(e1, e2)), finite: *f1 && *f2, max_card }
        }
        (Shape::Tuple(t1), Shape::Tuple(t2)) if t1.len() == t2.len() => {
            Shape::tuple(t1.iter().zip(t2.iter()).map(|(x, y)| join_shape(x, y)).collect())
        }
        (Shape::Tuple(t1), Shape::Tuple(t2)) => {
            let mut e = Shape::Bottom;
            for x in t1.iter().chain(t2.iter()) {
                e = join_shape(&e, x);
            }
            Shape::Seq { elem: Box::new(e), min_len: t1.len().min(t2.len()) as u32, max_len: u32::try_from(t1.len().max(t2.len())).ok() }
        }
        (Shape::Seq { elem: e1, min_len: lo1, max_len: hi1 }, Shape::Seq { elem: e2, min_len: lo2, max_len: hi2 }) => {
            Shape::Seq { elem: Box::new(join_shape(e1, e2)), min_len: (*lo1).min(*lo2), max_len: hi1.and_then(|x| hi2.map(|y| x.max(y))) }
        }
        (Shape::Seq { elem, min_len, max_len }, Shape::Tuple(ts)) | (Shape::Tuple(ts), Shape::Seq { elem, min_len, max_len }) => {
            let mut e = (**elem).clone();
            for x in ts.iter() {
                e = join_shape(&e, x);
            }
            let len = ts.len() as u32;
            Shape::Seq { elem: Box::new(e), min_len: (*min_len).min(len), max_len: max_len.map(|h| h.max(len)) }
        }
        (Shape::Record(r1), Shape::Record(r2)) if r1.len() == r2.len() && r1.keys().eq(r2.keys()) => {
            Shape::record(r1.iter().map(|(k, v)| (k.clone(), join_shape(v, &r2[k]))).collect())
        }
        (
            Shape::Func { dom: d1, exact_dom: ed1, range: r1, max_dom: c1 },
            Shape::Func { dom: d2, exact_dom: ed2, range: r2, max_dom: c2 },
        ) => Shape::Func {
            dom: Box::new(join_shape(d1, d2)),
            exact_dom: *ed1 && *ed2 && d1 == d2,
            range: Box::new(join_shape(r1, r2)),
            max_dom: c1.and_then(|x| c2.map(|y| x.max(y))),
        },
        _ => {
            let mut members = Vec::new();
            let mut push = |s: &Shape| match s {
                Shape::Union(us) => members.extend(us.iter().cloned()),
                other => members.push(other.clone()),
            };
            push(a);
            push(b);
            let mut merged: Vec<Shape> = Vec::new();
            for m in members {
                if let Some(slot) = merged.iter_mut().find(|x| same_variant_family(x, &m)) {
                    *slot = join_shape(slot, &m);
                } else {
                    merged.push(m);
                }
            }
            if merged.iter().any(|m| matches!(m, Shape::Top))
                || (merged.iter().any(|m| matches!(m, Shape::Int(_))) && merged.iter().any(|m| matches!(m, Shape::IntKey { .. })))
            {
                return Shape::Top;
            }
            if merged.len() == 1 {
                merged.pop().unwrap()
            } else if merged.len() <= MAX_UNION_MEMBERS {
                merged.sort();
                Shape::union(merged)
            } else {
                Shape::Top
            }
        }
    }
}

pub(super) fn same_variant_family(a: &Shape, b: &Shape) -> bool {
    matches!(
        (a, b),
        (Shape::Bool, Shape::Bool)
            | (Shape::Int(_), Shape::Int(_))
            | (Shape::IntKey { .. }, Shape::IntKey { .. })
            | (Shape::Str { .. }, Shape::Str { .. })
            | (Shape::Model { .. }, Shape::Model { .. })
            | (Shape::Set { .. }, Shape::Set { .. })
            | (Shape::Seq { .. }, Shape::Seq { .. })
            | (Shape::Func { .. }, Shape::Func { .. })
    ) || matches!((a, b), (Shape::Tuple(x), Shape::Tuple(y)) if x.len() == y.len())
        || matches!((a, b), (Shape::Record(x), Shape::Record(y)) if x.len() == y.len() && x.keys().eq(y.keys()))
}

/// Pairwise widening: only widens sub-shapes that actually grew between `old` and `new`,
/// preserving already-converged bounds (e.g. bounded integer fields inside growing sets).
pub(super) fn widen_diff(old: &Shape, new: &Shape) -> Shape {
    widen_diff_with_thresholds(old, new, &[])
}

/// Pairwise widening with optional sorted integer thresholds: when an integer
/// interval grows on one endpoint, jumps that endpoint to the nearest threshold
/// in `thresholds` while preserving any unchanged endpoint, falling back to
/// `Shape::Int(None)` if no threshold covers the growing direction.
pub(super) fn widen_diff_with_thresholds(old: &Shape, new: &Shape, thresholds: &[i32]) -> Shape {
    if old == new {
        return new.clone();
    }
    match (old, new) {
        (Shape::Int(Some((o_lo, o_hi))), Shape::Int(Some((n_lo, n_hi)))) if !thresholds.is_empty() => {
            let w_lo = if *n_lo < *o_lo {
                let Some(&t) = thresholds.iter().rev().find(|&&t| t <= *n_lo) else {
                    return Shape::Int(None);
                };
                t
            } else {
                *o_lo
            };
            let w_hi = if *n_hi > *o_hi {
                let Some(&t) = thresholds.iter().find(|&&t| t >= *n_hi) else {
                    return Shape::Int(None);
                };
                t
            } else {
                *o_hi
            };
            Shape::Int(Some((w_lo, w_hi)))
        }
        (Shape::Int(_), Shape::Int(_)) => Shape::Int(None),
        (Shape::Set { elem: e1, max_card: c1, .. }, Shape::Set { elem: e2, finite, max_card: c2 }) => Shape::Set {
            elem: Box::new(widen_diff_with_thresholds(e1, e2, thresholds)),
            finite: *finite,
            max_card: if c1 == c2 { *c2 } else { None },
        },
        (Shape::Seq { elem: e1, min_len: lo1, max_len: hi1 }, Shape::Seq { elem: e2, min_len: lo2, max_len: hi2 }) => Shape::Seq {
            elem: Box::new(widen_diff_with_thresholds(e1, e2, thresholds)),
            min_len: if lo1 == lo2 { *lo2 } else { 0 },
            max_len: if hi1 == hi2 { *hi2 } else { None },
        },
        (Shape::Tuple(t1), Shape::Tuple(t2)) if t1.len() == t2.len() => {
            Shape::tuple(t1.iter().zip(t2.iter()).map(|(a, b)| widen_diff_with_thresholds(a, b, thresholds)).collect())
        }
        (Shape::Record(r1), Shape::Record(r2)) if r1.len() == r2.len() && r1.keys().eq(r2.keys()) => {
            Shape::record(r1.iter().map(|(k, v)| (k.clone(), widen_diff_with_thresholds(v, &r2[k], thresholds))).collect())
        }
        (Shape::Func { dom: d1, range: r1, max_dom: c1, .. }, Shape::Func { dom: d2, exact_dom, range: r2, max_dom: c2 }) => {
            let wdom = widen_diff_with_thresholds(d1, d2, thresholds);
            let exact = *exact_dom && wdom == **d2;
            Shape::Func {
                dom: Box::new(wdom),
                exact_dom: exact,
                range: Box::new(widen_diff_with_thresholds(r1, r2, thresholds)),
                max_dom: if c1 == c2 { *c2 } else { None },
            }
        }
        (Shape::Union(u1), Shape::Union(u2)) if u1.len() == u2.len() => {
            let mut next: Vec<Shape> = u1.iter().zip(u2.iter()).map(|(a, b)| widen_diff_with_thresholds(a, b, thresholds)).collect();
            next.sort();
            Shape::union(next)
        }
        _ => widen_shape(new),
    }
}

pub(super) fn widen_shape(s: &Shape) -> Shape {
    match s {
        Shape::Int(_) => Shape::Int(None),
        Shape::Set { elem, finite, .. } => Shape::Set { elem: Box::new(widen_shape(elem)), finite: *finite, max_card: None },
        Shape::Seq { elem, .. } => Shape::Seq { elem: Box::new(widen_shape(elem)), min_len: 0, max_len: None },
        Shape::Tuple(ts) => Shape::tuple(ts.iter().map(widen_shape).collect()),
        Shape::Record(fs) => Shape::record(fs.iter().map(|(k, v)| (k.clone(), widen_shape(v))).collect()),
        Shape::Func { dom, exact_dom, range, max_dom } => {
            let wdom = widen_shape(dom);
            let exact = *exact_dom && wdom == **dom;
            Shape::Func { dom: Box::new(wdom), exact_dom: exact, range: Box::new(widen_shape(range)), max_dom: *max_dom }
        }
        Shape::Union(us) => {
            let mut next: Vec<Shape> = us.iter().map(widen_shape).collect();
            next.sort();
            Shape::union(next)
        }
        other => other.clone(),
    }
}

/// Sound narrowing of a single `Record` or tagged `Union` of `Record`s under
/// `m.field = lit` or `m.field /= lit`.
pub(super) fn narrow_record_field_eq(cur: &Shape, field: &str, other: &Shape, eq: bool) -> Option<Shape> {
    if let Shape::Record(fs) = cur {
        let fval = fs.get(field)?;
        let updated = if eq {
            if matches!(other, Shape::Top | Shape::Bottom) {
                return None;
            }
            narrow_shape(fval, other)
        } else {
            exclude_single_value(fval, other)?
        };
        if matches!(updated, Shape::Bottom) {
            return Some(Shape::Bottom);
        }
        if &updated == fval {
            return None;
        }
        let mut next = (**fs).clone();
        next.insert(Arc::from(field), updated);
        return Some(Shape::record(next));
    }
    let Shape::Union(us) = cur else { return None };
    let mut kept = Vec::new();
    let mut changed = false;
    for u in us.iter() {
        let Shape::Record(fs) = u else {
            kept.push(u.clone());
            continue;
        };
        let Some(fval) = fs.get(field) else {
            if eq {
                changed = true;
            } else {
                kept.push(u.clone());
            }
            continue;
        };
        if eq {
            if disjoint_shapes(fval, other) {
                changed = true;
            } else {
                kept.push(u.clone());
            }
        } else if is_singleton_equal(fval, other) {
            changed = true;
        } else {
            kept.push(u.clone());
        }
    }
    if !changed {
        return None;
    }
    match kept.len() {
        0 => Some(Shape::Bottom),
        1 => Some(kept.pop().unwrap()),
        _ => {
            kept.sort();
            Some(Shape::union(kept))
        }
    }
}

pub(super) fn shape_leq(a: &Shape, b: &Shape) -> bool {
    &join_shape(a, b) == b
}

pub(super) fn min_opt_u32(a: Option<u32>, b: Option<u32>) -> Option<u32> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

/// Lattice meet (`cur ⊓ fact`): refines `cur` with `fact` without ever widening `cur`.
pub(super) fn narrow_shape(cur: &Shape, fact: &Shape) -> Shape {
    match (cur, fact) {
        (Shape::Bottom, _) | (_, Shape::Bottom) => Shape::Bottom,
        (Shape::Top, x) => x.clone(),
        (x, Shape::Top) => x.clone(),
        (Shape::Union(us), f) => {
            let mut kept: Vec<_> =
                us.iter().filter(|u| !disjoint_shapes(u, f)).map(|u| narrow_shape(u, f)).filter(|u| !matches!(u, Shape::Bottom)).collect();
            match kept.len() {
                0 => Shape::Bottom,
                1 => kept.pop().unwrap(),
                _ => {
                    kept.sort();
                    Shape::union(kept)
                }
            }
        }
        (Shape::Int(Some((al, ah))), Shape::Int(Some((bl, bh)))) => {
            let lo = (*al).max(*bl);
            let hi = (*ah).min(*bh);
            if lo <= hi {
                Shape::Int(Some((lo, hi)))
            } else {
                Shape::Bottom
            }
        }
        (Shape::Int(None), Shape::Int(Some(b))) => Shape::Int(Some(*b)),
        (Shape::Int(Some(a)), Shape::Int(None)) => Shape::Int(Some(*a)),
        (Shape::IntKey { groups: g1 }, Shape::IntKey { groups: g2 }) => {
            let g = g1 & g2;
            if g == 0 {
                Shape::Bottom
            } else {
                Shape::IntKey { groups: g }
            }
        }
        (Shape::Str { groups: g1, unmoved: u1 }, Shape::Str { groups: g2, unmoved: u2 }) => {
            let g = g1 & g2;
            let u = match (u1, u2) {
                (Some(a), Some(b)) => Some(Arc::new(a.intersection(b).cloned().collect::<std::collections::BTreeSet<_>>())),
                (Some(a), None) | (None, Some(a)) => Some(Arc::clone(a)),
                (None, None) => None,
            };
            if g == 0 && u.as_deref().is_some_and(std::collections::BTreeSet::is_empty) {
                Shape::Bottom
            } else {
                Shape::Str { groups: g, unmoved: u }
            }
        }
        (Shape::Model { groups: g1, mv_type: t1, unmoved: u1 }, Shape::Model { groups: g2, mv_type: t2, unmoved: u2 }) => {
            let g = g1 & g2;
            let u = match (u1, u2) {
                (Some(a), Some(b)) => Some(Arc::new(a.intersection(b).cloned().collect::<std::collections::BTreeSet<_>>())),
                (Some(a), None) | (None, Some(a)) => Some(Arc::clone(a)),
                (None, None) => None,
            };
            if g == 0 && u.as_deref().is_some_and(std::collections::BTreeSet::is_empty) {
                Shape::Bottom
            } else {
                let mv_type = if *t1 == MvType::Unknown { *t2 } else { *t1 };
                Shape::Model { groups: g, mv_type, unmoved: u }
            }
        }
        (Shape::Set { elem: e1, finite: f1, max_card: c1 }, Shape::Set { elem: e2, finite: f2, max_card: c2 }) => {
            Shape::Set { elem: Box::new(narrow_shape(e1, e2)), finite: *f1 || *f2, max_card: min_opt_u32(*c1, *c2) }
        }
        (Shape::Seq { elem: e1, min_len: lo1, max_len: hi1 }, Shape::Seq { elem: e2, min_len: lo2, max_len: hi2 }) => {
            Shape::Seq { elem: Box::new(narrow_shape(e1, e2)), min_len: (*lo1).max(*lo2), max_len: min_opt_u32(*hi1, *hi2) }
        }
        (Shape::Seq { elem, min_len, max_len }, Shape::Tuple(ts)) => {
            let len = ts.len() as u32;
            if len < *min_len || max_len.is_some_and(|hi| len > hi) {
                Shape::Bottom
            } else {
                let narrowed: Vec<Shape> = ts.iter().map(|t| narrow_shape(elem, t)).collect();
                if narrowed.iter().any(|s| matches!(s, Shape::Bottom)) {
                    Shape::Bottom
                } else {
                    Shape::tuple(narrowed)
                }
            }
        }
        (Shape::Tuple(ts), Shape::Seq { elem, min_len, max_len }) => {
            let len = ts.len() as u32;
            if len < *min_len || max_len.is_some_and(|hi| len > hi) {
                Shape::Bottom
            } else {
                let narrowed: Vec<Shape> = ts.iter().map(|t| narrow_shape(t, elem)).collect();
                if narrowed.iter().any(|s| matches!(s, Shape::Bottom)) {
                    Shape::Bottom
                } else {
                    Shape::tuple(narrowed)
                }
            }
        }
        (Shape::Tuple(t1), Shape::Tuple(t2)) => {
            if t1.len() != t2.len() {
                Shape::Bottom
            } else {
                let narrowed: Vec<Shape> = t1.iter().zip(t2.iter()).map(|(a, b)| narrow_shape(a, b)).collect();
                if narrowed.iter().any(|s| matches!(s, Shape::Bottom)) {
                    Shape::Bottom
                } else {
                    Shape::tuple(narrowed)
                }
            }
        }
        (Shape::Record(r1), Shape::Record(r2)) if r1.len() == r2.len() && r1.keys().eq(r2.keys()) => {
            Shape::record(r1.iter().map(|(k, v)| (k.clone(), narrow_shape(v, &r2[k]))).collect())
        }
        (
            Shape::Func { dom: d1, exact_dom: ed1, range: r1, max_dom: c1 },
            Shape::Func { dom: d2, exact_dom: ed2, range: r2, max_dom: c2 },
        ) => {
            let (dom, exact_dom) = if *ed1 {
                ((**d1).clone(), true)
            } else if *ed2 {
                ((**d2).clone(), true)
            } else {
                (narrow_shape(d1, d2), false)
            };
            Shape::Func { dom: Box::new(dom), exact_dom, range: Box::new(narrow_shape(r1, r2)), max_dom: min_opt_u32(*c1, *c2) }
        }
        _ if disjoint_shapes(cur, fact) => Shape::Bottom,
        _ => cur.clone(),
    }
}

pub(in crate::optimize::phase) fn disjoint_shapes(a: &Shape, b: &Shape) -> bool {
    match (a, b) {
        (Shape::Bottom, _) | (_, Shape::Bottom) => true,
        (Shape::Top, _) | (_, Shape::Top) => false,
        (Shape::Union(us), other) | (other, Shape::Union(us)) => us.iter().all(|u| disjoint_shapes(u, other)),
        (Shape::Bool, Shape::Bool)
        | (Shape::IntKey { .. }, Shape::Int(_))
        | (Shape::Int(_), Shape::IntKey { .. })
        | (Shape::Set { .. }, Shape::Set { .. })
        // In TLA+, Func, Tuple, Seq, and Record are all extensionally equal function values
        // (e.g. `<<0>> = [i \in 1..1 |-> 0]`, `[a |-> 1] = ("a" :> 1)`, `<<>> = [x \in {} |-> 0]`).
        | (Shape::Func { .. }, Shape::Func { .. } | Shape::Tuple(_) | Shape::Seq { .. } | Shape::Record(_))
        | (Shape::Tuple(_) | Shape::Seq { .. } | Shape::Record(_), Shape::Func { .. })
        | (Shape::Seq { .. }, Shape::Seq { .. } | Shape::Tuple(_) | Shape::Record(_))
        | (Shape::Tuple(_) | Shape::Record(_), Shape::Seq { .. }) => false,
        (Shape::Int(Some((a1, b1))), Shape::Int(Some((a2, b2)))) => b1 < a2 || b2 < a1,
        (Shape::Int(_), Shape::Int(_)) => false,
        (Shape::Str { groups: g1, unmoved: Some(u1) }, Shape::Str { groups: g2, unmoved: Some(u2) }) => {
            (g1 & g2) == 0 && u1.is_disjoint(u2)
        }
        (Shape::Str { .. }, Shape::Str { .. }) => false,
        (Shape::Model { groups: g1, unmoved: Some(u1), .. }, Shape::Model { groups: g2, unmoved: Some(u2), .. }) => {
            (g1 & g2) == 0 && u1.is_disjoint(u2)
        }
        (Shape::Model { .. }, Shape::Model { .. }) => false,
        (Shape::IntKey { groups: g1 }, Shape::IntKey { groups: g2 }) => (g1 & g2) == 0,
        (Shape::Tuple(t1), Shape::Tuple(t2)) => t1.len() != t2.len(),
        (Shape::Tuple(ts), Shape::Record(r)) | (Shape::Record(r), Shape::Tuple(ts)) => !(ts.is_empty() && r.is_empty()),
        (Shape::Record(r1), Shape::Record(r2)) => !(r1.len() == r2.len() && r1.keys().eq(r2.keys())),
        _ => true,
    }
}

/// Exact single-value exclusion for `x # lit` (NEVER drops other unmoved values!).
pub(super) fn exclude_single_value(cur: &Shape, lit: &Shape) -> Option<Shape> {
    match (cur, lit) {
        (Shape::Model { groups, mv_type, unmoved: Some(set) }, Shape::Model { groups: 0, unmoved: Some(ex), .. }) if ex.len() == 1 => {
            let removed = ex.iter().next().unwrap();
            if !set.contains(removed) {
                return None;
            }
            let mut next = (**set).clone();
            next.remove(removed);
            if *groups == 0 && next.is_empty() {
                Some(Shape::Bottom)
            } else {
                Some(Shape::Model { groups: *groups, mv_type: *mv_type, unmoved: Some(Arc::new(next)) })
            }
        }
        (Shape::Union(us), ex) => {
            let mut changed = false;
            let mut kept = Vec::new();
            for u in us.iter() {
                if let Some(n) = exclude_single_value(u, ex) {
                    changed = true;
                    if !matches!(n, Shape::Bottom) {
                        kept.push(n);
                    }
                } else if is_singleton_equal(u, ex) {
                    changed = true;
                } else {
                    kept.push(u.clone());
                }
            }
            if !changed {
                return None;
            }
            match kept.len() {
                0 => Some(Shape::Bottom),
                1 => Some(kept.pop().unwrap()),
                _ => Some(Shape::union(kept)),
            }
        }
        (Shape::Str { groups, unmoved: Some(set) }, Shape::Str { groups: 0, unmoved: Some(ex) }) if ex.len() == 1 => {
            let s = ex.iter().next().unwrap();
            if !set.contains(s) {
                return None;
            }
            let mut next = (**set).clone();
            next.remove(s);
            if *groups == 0 && next.is_empty() {
                Some(Shape::Bottom)
            } else {
                Some(Shape::Str { groups: *groups, unmoved: Some(Arc::new(next)) })
            }
        }
        (Shape::Int(Some((lo, hi))), Shape::Int(Some((k, k2)))) if k == k2 => {
            if lo == k && hi == k {
                Some(Shape::Bottom)
            } else if lo == k {
                Some(Shape::Int(Some((lo + 1, *hi))))
            } else if hi == k {
                Some(Shape::Int(Some((*lo, hi - 1))))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn is_singleton_equal(a: &Shape, b: &Shape) -> bool {
    match (a, b) {
        (Shape::Str { groups: 0, unmoved: Some(s1) }, Shape::Str { groups: 0, unmoved: Some(s2) }) => s1.len() == 1 && s1 == s2,
        (Shape::Int(Some((a1, a2))), Shape::Int(Some((b1, b2)))) => a1 == a2 && a1 == b1 && b1 == b2,
        (Shape::Model { groups: 0, unmoved: Some(u1), .. }, Shape::Model { groups: 0, unmoved: Some(u2), .. }) => u1.len() == 1 && u1 == u2,
        (Shape::Tuple(t1), Shape::Tuple(t2)) => t1.is_empty() && t2.is_empty(),
        (Shape::Record(r1), Shape::Record(r2)) => {
            r1.len() == r2.len() && r1.iter().all(|(k, v)| r2.get(k).is_some_and(|w| is_singleton_equal(v, w)))
        }
        _ => false,
    }
}

pub(super) fn cap_shape(s: Shape) -> Shape {
    let mut budget = MAX_SHAPE_NODES;
    if shape_within_bounds(&s, MAX_SHAPE_DEPTH, &mut budget) {
        s
    } else {
        Shape::Top
    }
}

pub(super) fn shape_within_bounds(s: &Shape, depth: usize, budget: &mut usize) -> bool {
    if depth == 0 || *budget == 0 {
        return false;
    }
    *budget -= 1;
    match s {
        Shape::Set { elem, .. } | Shape::Seq { elem, .. } => shape_within_bounds(elem, depth - 1, budget),
        Shape::Tuple(ts) | Shape::Union(ts) => ts.iter().all(|t| shape_within_bounds(t, depth - 1, budget)),
        Shape::Record(fs) => fs.values().all(|v| shape_within_bounds(v, depth - 1, budget)),
        Shape::Func { dom, range, .. } => shape_within_bounds(dom, depth - 1, budget) && shape_within_bounds(range, depth - 1, budget),
        _ => true,
    }
}

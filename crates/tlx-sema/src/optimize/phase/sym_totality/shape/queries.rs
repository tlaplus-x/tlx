//! Shape comparability, lazy-membership safety, universe-size bounds, and container projection helpers.

use std::collections::BTreeSet;
use std::sync::Arc;

use super::super::super::equiv_sym::GroupInfo;
use super::super::{GroupMask, MvType, Shape, MAX_I32_U32};
use super::join_shape;
use crate::hir::*;

pub(in crate::optimize::phase::sym_totality) fn shapes_comparable(a: &Shape, b: &Shape) -> bool {
    match (a, b) {
        (Shape::Top, _) | (_, Shape::Top) => false,
        (Shape::Bottom, _) | (_, Shape::Bottom) => true,
        (Shape::Union(us), x) | (x, Shape::Union(us)) => us.iter().all(|u| shapes_comparable(u, x)),
        (Shape::IntKey { groups: g1 }, Shape::IntKey { groups: g2 }) => *g1 != 0 && g1 == g2 && g1.count_ones() == 1,
        (Shape::IntKey { .. }, _) | (_, Shape::IntKey { .. }) => false,
        (Shape::Model { mv_type: MvType::Untyped, .. }, _) | (_, Shape::Model { mv_type: MvType::Untyped, .. }) => true,
        (Shape::Model { mv_type: MvType::Typed(c1), .. }, Shape::Model { mv_type: MvType::Typed(c2), .. }) => c1 == c2,
        (Shape::Model { .. }, _) | (_, Shape::Model { .. }) => false,
        (Shape::Bool, Shape::Bool) | (Shape::Int(_), Shape::Int(_)) | (Shape::Str { .. }, Shape::Str { .. }) => true,
        (Shape::Set { elem: e1, .. }, Shape::Set { elem: e2, .. }) => shapes_comparable(e1, e2),
        (Shape::Tuple(t1), Shape::Tuple(t2)) => t1.len() != t2.len() || t1.iter().zip(t2.iter()).all(|(x, y)| shapes_comparable(x, y)),
        (Shape::Seq { elem: e1, .. }, Shape::Seq { elem: e2, .. }) => shapes_comparable(e1, e2),
        (Shape::Seq { elem, .. }, Shape::Tuple(ts)) | (Shape::Tuple(ts), Shape::Seq { elem, .. }) => {
            ts.iter().all(|t| shapes_comparable(elem, t))
        }
        (Shape::Record(r1), Shape::Record(r2)) => {
            r1.len() != r2.len() || !r1.keys().eq(r2.keys()) || r1.iter().all(|(k, v)| shapes_comparable(v, &r2[k]))
        }
        (Shape::Func { dom: d1, range: r1, .. }, Shape::Func { dom: d2, range: r2, .. }) => {
            shapes_comparable(d1, d2) && shapes_comparable(r1, r2)
        }
        (Shape::Func { dom, range, .. }, Shape::Tuple(ts)) | (Shape::Tuple(ts), Shape::Func { dom, range, .. }) => {
            ts.is_empty() || (shapes_comparable(dom, &Shape::Int(None)) && ts.iter().all(|t| shapes_comparable(range, t)))
        }
        (Shape::Func { dom, range, .. }, Shape::Seq { elem, .. }) | (Shape::Seq { elem, .. }, Shape::Func { dom, range, .. }) => {
            shapes_comparable(dom, &Shape::Int(None)) && shapes_comparable(range, elem)
        }
        (Shape::Func { dom, range, .. }, Shape::Record(r)) | (Shape::Record(r), Shape::Func { dom, range, .. }) => {
            shapes_comparable(dom, &Shape::str_unmoved(r.keys().cloned().collect())) && r.values().all(|v| shapes_comparable(range, v))
        }
        (Shape::Tuple(ts), Shape::Record(_)) | (Shape::Record(_), Shape::Tuple(ts)) => ts.is_empty(),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn shape_self_comparable(s: &Shape) -> bool {
    shapes_comparable(s, s)
}

pub(in crate::optimize::phase::sym_totality) fn shape_may_contain_lazy_strict(s: &Shape) -> bool {
    match s {
        Shape::Set { .. } | Shape::Record(_) | Shape::Top => true,
        Shape::Seq { elem, .. } => shape_may_contain_lazy_strict(elem),
        Shape::Tuple(ts) | Shape::Union(ts) => ts.iter().any(shape_may_contain_lazy_strict),
        Shape::Func { dom, range, .. } => shape_may_contain_lazy_strict(dom) || shape_may_contain_lazy_strict(range),
        _ => false,
    }
}

/// True iff `val \in S` cannot fail on a nested lazy `SUBSET`, `KSubset`, `RecordSet`,
/// `Product`, `FcnSet`, or `Seq` check when `S` is a non-materialized set whose element shape is `elem`.
pub(in crate::optimize::phase::sym_totality) fn shape_safe_for_lazy_membership(val: &Shape, elem: &Shape, groups: &[GroupInfo]) -> bool {
    match val {
        Shape::Bottom => true,
        Shape::Union(us) => !us.is_empty() && us.iter().all(|u| shape_safe_for_lazy_membership(u, elem, groups)),
        _ => match elem {
            Shape::Bottom => true,
            Shape::Union(es) => !es.is_empty() && es.iter().all(|e| shape_safe_for_lazy_membership(val, e, groups)),
            Shape::Set { elem: ee, .. } => match val {
                Shape::Set { elem: ve, finite: true, .. } => {
                    shape_has_safe_set_cards(val, groups) && shape_safe_for_lazy_membership(ve, ee, groups)
                }
                _ => false,
            },
            Shape::Func { dom: ed, range: er, .. } => match val {
                Shape::Model { mv_type: MvType::Untyped, .. } => true,
                _ => match fn_dom_range(val) {
                    Some((vd, vr, _)) => {
                        shapes_comparable(&vd, ed)
                            && shape_has_safe_set_cards(&vd, groups)
                            && shape_has_safe_set_cards(ed, groups)
                            && shape_safe_for_lazy_membership(&vr, er, groups)
                    }
                    None => false,
                },
            },
            Shape::Seq { elem: ee, .. } => match val {
                Shape::Model { mv_type: MvType::Untyped, .. } => true,
                Shape::Seq { elem: ve, .. } => shape_safe_for_lazy_membership(ve, ee, groups),
                Shape::Tuple(ts) => ts.iter().all(|t| shape_safe_for_lazy_membership(t, ee, groups)),
                _ => false,
            },
            Shape::Tuple(es) => match val {
                Shape::Model { mv_type: MvType::Untyped, .. } => true,
                Shape::Tuple(ts) => {
                    ts.len() != es.len() || ts.iter().zip(es.iter()).all(|(t, e)| shape_safe_for_lazy_membership(t, e, groups))
                }
                Shape::Seq { elem: ve, .. } => es.iter().all(|e| shape_safe_for_lazy_membership(ve, e, groups)),
                Shape::Func { dom, range: vr, .. } => is_int_shape(dom) && es.iter().all(|e| shape_safe_for_lazy_membership(vr, e, groups)),
                _ => false,
            },
            Shape::Record(ef) => match val {
                Shape::Model { mv_type: MvType::Untyped, .. } => true,
                Shape::Tuple(ts) => ts.is_empty(),
                // Lazy `RecordSet` membership compares shared fields in `Sym` intern order before
                // noticing a differing field name, so every shared field must be comparable and safe.
                Shape::Record(vf) => {
                    vf.len() != ef.len()
                        || vf.iter().all(|(k, v)| match ef.get(k) {
                            Some(e) => shapes_comparable(v, e) && shape_safe_for_lazy_membership(v, e, groups),
                            None => true,
                        })
                }
                Shape::Func { dom, range: vr, .. } => {
                    matches!(&**dom, Shape::Str { .. } | Shape::Bottom)
                        && ef.values().all(|e| shapes_comparable(vr, e) && shape_safe_for_lazy_membership(vr, e, groups))
                }
                _ => false,
            },
            Shape::Top => false,
            _ => true,
        },
    }
}

pub(in crate::optimize::phase::sym_totality) fn shape_contains_top(s: &Shape) -> bool {
    match s {
        Shape::Top => true,
        Shape::Set { elem, .. } | Shape::Seq { elem, .. } => shape_contains_top(elem),
        Shape::Tuple(ts) | Shape::Union(ts) => ts.iter().any(shape_contains_top),
        Shape::Record(fs) => fs.values().any(shape_contains_top),
        Shape::Func { dom, range, .. } => shape_contains_top(dom) || shape_contains_top(range),
        _ => false,
    }
}

/// True iff every `Shape::Set` appearing in `s` has a verified `<= i32::MAX` cardinality bound,
/// preventing `eq_tlc` from overflowing 32-bit cardinality checks (e.g. `[1..32 -> BOOLEAN] = {}`).
pub(in crate::optimize::phase::sym_totality) fn shape_has_safe_set_cards(s: &Shape, groups: &[GroupInfo]) -> bool {
    match s {
        Shape::Set { elem, finite, max_card } => {
            *finite
                && max_card.or_else(|| shape_universe_size(elem, groups)).is_some_and(|c| c <= MAX_I32_U32)
                && shape_has_safe_set_cards(elem, groups)
        }
        Shape::Seq { elem, .. } => shape_has_safe_set_cards(elem, groups),
        Shape::Tuple(ts) | Shape::Union(ts) => ts.iter().all(|t| shape_has_safe_set_cards(t, groups)),
        Shape::Record(fs) => fs.values().all(|v| shape_has_safe_set_cards(v, groups)),
        Shape::Func { dom, range, .. } => shape_has_safe_set_cards(dom, groups) && shape_has_safe_set_cards(range, groups),
        _ => true,
    }
}

pub(in crate::optimize::phase::sym_totality) fn is_bool_shape(s: &Shape) -> bool {
    matches!(s, Shape::Bool | Shape::Bottom)
}

pub(in crate::optimize::phase::sym_totality) fn is_int_shape(s: &Shape) -> bool {
    matches!(s, Shape::Int(_) | Shape::Bottom)
}

pub(in crate::optimize::phase::sym_totality) fn is_finite_set_arg(s: &Shape) -> bool {
    match s {
        Shape::Set { finite: true, .. } | Shape::Func { .. } | Shape::Record(_) | Shape::Tuple(_) | Shape::Seq { .. } | Shape::Bottom => {
            true
        }
        Shape::Union(us) if !us.is_empty() => us.iter().all(is_finite_set_arg),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn is_seq_shape(s: &Shape) -> bool {
    match s {
        Shape::Tuple(_) | Shape::Seq { .. } | Shape::Bottom => true,
        Shape::Union(us) if !us.is_empty() => us.iter().all(is_seq_shape),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn shape_is_exact_cup_scalar(s: &Shape) -> bool {
    match s {
        Shape::Bottom
        | Shape::Bool
        | Shape::IntKey { .. }
        | Shape::Str { unmoved: Some(_), .. }
        | Shape::Model { unmoved: Some(_), .. } => true,
        Shape::Union(us) => us.iter().all(shape_is_exact_cup_scalar),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn except_field_valid_for(s: &Shape) -> bool {
    match s {
        Shape::Record(_) | Shape::Bottom => true,
        Shape::Union(us) if !us.is_empty() => us.iter().all(except_field_valid_for),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn fnapp_index_valid_for(container: &Shape, key: &Shape, groups: &[GroupInfo]) -> bool {
    match container {
        Shape::Bottom => true,
        Shape::Tuple(_) | Shape::Seq { .. } => is_int_shape(key),
        Shape::Record(_) => matches!(key, Shape::Str { .. } | Shape::Bottom),
        Shape::Func { dom, exact_dom, .. } => key_inhabits_domain_kind(key, dom, *exact_dom, groups),
        Shape::Union(us) if !us.is_empty() => us.iter().all(|u| fnapp_index_valid_for(u, key, groups)),
        _ => false,
    }
}

fn shape_disjoint_from_model_dom(key: &Shape, dom_groups: GroupMask, dom_unmoved: Option<&BTreeSet<Arc<str>>>) -> bool {
    match key {
        Shape::Bottom => true,
        Shape::Bool
        | Shape::Int(_)
        | Shape::Str { .. }
        | Shape::Set { finite: true, .. }
        | Shape::Seq { .. }
        | Shape::Tuple(_)
        | Shape::Record(_)
        | Shape::Func { .. } => true,
        Shape::Model { groups: kg, unmoved: Some(ku), .. } => (*kg & dom_groups) == 0 && dom_unmoved.is_some_and(|du| ku.is_disjoint(du)),
        Shape::Union(ks) => !ks.is_empty() && ks.iter().all(|k| shape_disjoint_from_model_dom(k, dom_groups, dom_unmoved)),
        _ => false,
    }
}

/// True iff every runtime set matching exact domain shape `s` has at least one element,
/// guaranteeing a function with `exact_dom: true` is never materialized as empty `<<>>`.
pub(in crate::optimize::phase::sym_totality) fn shape_provably_nonempty(s: &Shape, groups: &[GroupInfo]) -> bool {
    match s {
        Shape::Bool => true,
        Shape::Int(Some((lo, hi))) => lo <= hi,
        Shape::IntKey { groups: mask } => groups.iter().enumerate().any(|(gi, g)| (*mask & (1u16 << gi)) != 0 && !g.int_keys.is_empty()),
        Shape::Str { groups: mask, unmoved } => {
            unmoved.as_ref().is_some_and(|u| !u.is_empty())
                || groups.iter().enumerate().any(|(gi, g)| (*mask & (1u16 << gi)) != 0 && !g.keys.is_empty())
        }
        Shape::Model { groups: mask, unmoved, .. } => {
            unmoved.as_ref().is_some_and(|u| !u.is_empty())
                || groups.iter().enumerate().any(|(gi, g)| (*mask & (1u16 << gi)) != 0 && !g.keys.is_empty())
        }
        Shape::Tuple(ts) => ts.iter().all(|t| shape_provably_nonempty(t, groups)),
        Shape::Record(fs) => fs.values().all(|v| shape_provably_nonempty(v, groups)),
        Shape::Union(us) => !us.is_empty() && us.iter().all(|u| shape_provably_nonempty(u, groups)),
        _ => false,
    }
}

/// True iff `key` is guaranteed to miss `container`'s domain without raising a lookup error
/// in either the interpreter or the compiled tier (`ops::select` returns `Ok(None)`).
pub(in crate::optimize::phase::sym_totality) fn except_key_provably_absent(container: &Shape, key: &Shape, groups: &[GroupInfo]) -> bool {
    if matches!(container, Shape::Bottom) || matches!(key, Shape::Bottom) {
        return true;
    }
    if let Shape::Union(cs) = container {
        return !cs.is_empty() && cs.iter().all(|c| except_key_provably_absent(c, key, groups));
    }
    if let Shape::Union(ks) = key {
        return !ks.is_empty() && ks.iter().all(|k| except_key_provably_absent(container, k, groups));
    }
    match container {
        Shape::Tuple(ts) => matches!(key, Shape::Int(Some((lo, hi))) if (*hi as i128) < 1 || (*lo as i128) > ts.len() as i128),
        Shape::Record(fs) => matches!(
            key,
            Shape::Str { groups: kg, unmoved: Some(ks) }
                if ks.iter().all(|k| !fs.contains_key(k))
                    && groups.iter().enumerate().all(|(gi, g)| (*kg & (1u16 << gi)) == 0 || g.keys.iter().all(|k| !fs.contains_key(k)))
        ),
        // A non-empty exact untyped model-value domain is always materialized as an enumerated
        // `Value::Fcn` (never `Value::Tuple([])`), whose untyped model-value keys compare safely
        // with any well-formed finite value and return `Ok(None)` on any provably disjoint key.
        Shape::Func { dom, exact_dom: true, .. } if shape_provably_nonempty(dom, groups) => match &**dom {
            Shape::Model { groups: dg, mv_type: MvType::Untyped, unmoved } => {
                !shape_contains_top(key)
                    && shape_self_comparable(key)
                    && shape_has_safe_set_cards(key, groups)
                    && shape_disjoint_from_model_dom(key, *dg, unmoved.as_deref())
            }
            _ => false,
        },
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn except_index_valid_for_with_dom_proof(
    container: &Shape,
    key: &Shape,
    dom_nonempty: bool,
    groups: &[GroupInfo],
) -> bool {
    match container {
        Shape::Bottom => true,
        Shape::Union(us) if !us.is_empty() => us.iter().all(|u| except_index_valid_for_with_dom_proof(u, key, dom_nonempty, groups)),
        Shape::Func { dom, exact_dom, .. } => {
            if is_int_shape(dom) {
                // Integer keys safely return `Ok(None)` on empty `<<>>`, out-of-range `Tuple`,
                // and missing `Value::Fcn` integer entries alike.
                is_int_shape(key)
            } else if (*exact_dom && shape_provably_nonempty(dom, groups)) || dom_nonempty {
                fnapp_index_valid_for(container, key, groups) || except_key_provably_absent(container, key, groups)
            } else {
                // `container` may decode to empty `Value::Tuple([])` (`<<>>`), where `ops::select`
                // errors on any non-integer key while non-empty states reject integer keys on
                // string/typed-model domains.
                matches!(key, Shape::Bottom)
            }
        }
        _ => fnapp_index_valid_for(container, key, groups) || except_key_provably_absent(container, key, groups),
    }
}

/// True iff `key` inhabits the runtime domain representation of `dom` (preventing untyped
/// model values from indexing integer-interval functions, tuples, or records, while preserving
/// exact heterogeneous enumerated domains such as `Proc \cup {"fixed"}`).
fn key_inhabits_domain_kind(key: &Shape, dom: &Shape, exact_dom: bool, groups: &[GroupInfo]) -> bool {
    if matches!(key, Shape::Bottom) {
        return true;
    }
    if let Shape::Union(ks) = key {
        return !ks.is_empty() && ks.iter().all(|k| key_inhabits_domain_kind(k, dom, exact_dom, groups));
    }
    match dom {
        Shape::Bottom | Shape::Top => false,
        Shape::Int(_) => is_int_shape(key),
        Shape::IntKey { groups: dg } => {
            matches!(key, Shape::IntKey { groups: kg } if *kg != 0 && kg == dg && dg.count_ones() == 1)
        }
        Shape::Str { .. } => matches!(key, Shape::Str { .. }),
        Shape::Bool => matches!(key, Shape::Bool),
        Shape::Model { .. } => matches!(key, Shape::Model { .. }) && shapes_comparable(key, dom),
        Shape::Set { elem: de, finite: true, .. } => match key {
            Shape::Set { elem: ke, finite: true, .. } => {
                key_inhabits_domain_kind(ke, de, false, groups)
                    && shape_has_safe_set_cards(key, groups)
                    && shape_has_safe_set_cards(dom, groups)
            }
            _ => false,
        },
        Shape::Set { finite: false, .. } => false,
        Shape::Tuple(ds) => match key {
            Shape::Tuple(ks) => {
                ks.len() != ds.len() || ks.iter().zip(ds.iter()).all(|(k, d)| key_inhabits_domain_kind(k, d, false, groups))
            }
            _ => false,
        },
        Shape::Seq { elem: de, .. } => match key {
            Shape::Tuple(ks) => ks.iter().all(|k| key_inhabits_domain_kind(k, de, false, groups)),
            Shape::Seq { elem: ke, .. } => key_inhabits_domain_kind(ke, de, false, groups),
            _ => false,
        },
        Shape::Record(df) => match key {
            Shape::Record(kf) => {
                kf.len() != df.len()
                    || kf.iter().all(|(name, kv)| match df.get(name) {
                        Some(dv) => key_inhabits_domain_kind(kv, dv, false, groups),
                        None => true,
                    })
            }
            _ => false,
        },
        Shape::Func { dom: dd, range: dr, .. } => match key {
            Shape::Func { dom: kd, range: kr, .. } => {
                key_inhabits_domain_kind(kd, dd, false, groups)
                    && key_inhabits_domain_kind(kr, dr, false, groups)
                    && shape_has_safe_set_cards(key, groups)
                    && shape_has_safe_set_cards(dom, groups)
            }
            _ => false,
        },
        Shape::Union(ds) if !ds.is_empty() => {
            let forced_enumerated = exact_dom
                && shape_self_comparable(dom)
                && ds.iter().any(|d| {
                    matches!(
                        d,
                        Shape::Model { groups: g, unmoved, .. } if *g != 0 || unmoved.as_ref().is_some_and(|u| !u.is_empty())
                    )
                });
            if forced_enumerated {
                shapes_comparable(key, dom) && ds.iter().any(|d| key_inhabits_domain_kind(key, d, false, groups))
            } else {
                ds.iter().all(|d| key_inhabits_domain_kind(key, d, false, groups))
            }
        }
        Shape::Union(_) => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn set_elem_of_shape_strict(s: &Shape) -> Option<Shape> {
    match s {
        Shape::Set { elem, finite: true, .. } => Some((**elem).clone()),
        Shape::Bottom => Some(Shape::Bottom),
        Shape::Union(us) if !us.is_empty() => {
            let mut acc = Shape::Bottom;
            for u in us.iter() {
                acc = join_shape(&acc, &set_elem_of_shape_strict(u)?);
            }
            Some(acc)
        }
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn is_seq_or_untyped_model(s: &Shape) -> bool {
    match s {
        Shape::Tuple(_) | Shape::Seq { .. } | Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
        Shape::Union(us) if !us.is_empty() => us.iter().all(is_seq_or_untyped_model),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn is_tuple_or_untyped_model(s: &Shape) -> bool {
    match s {
        Shape::Tuple(_) | Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
        Shape::Union(us) if !us.is_empty() => us.iter().all(is_tuple_or_untyped_model),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn is_record_or_empty_tuple_or_untyped_model(s: &Shape) -> bool {
    match s {
        Shape::Record(_) | Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
        Shape::Tuple(ts) => ts.is_empty(),
        Shape::Union(us) if !us.is_empty() => us.iter().all(is_record_or_empty_tuple_or_untyped_model),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn is_fn_like_or_untyped_model(s: &Shape) -> bool {
    match s {
        Shape::Func { .. }
        | Shape::Tuple(_)
        | Shape::Seq { .. }
        | Shape::Record(_)
        | Shape::Bottom
        | Shape::Model { mv_type: MvType::Untyped, .. } => true,
        Shape::Union(us) if !us.is_empty() => us.iter().all(is_fn_like_or_untyped_model),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn set_elem_of_shape(s: &Shape) -> Option<Shape> {
    set_elem_of_shape_strict(s)
}

pub(in crate::optimize::phase::sym_totality) fn field_of_shape(s: &Shape, field: &str) -> Shape {
    match s {
        Shape::Bottom => Shape::Bottom,
        Shape::Record(fs) => fs.get(field).cloned().unwrap_or(Shape::Top),
        Shape::Union(us) => {
            let mut acc = Shape::Bottom;
            for u in us.iter() {
                acc = join_shape(&acc, &field_of_shape(u, field));
            }
            acc
        }
        _ => Shape::Top,
    }
}

pub(in crate::optimize::phase::sym_totality) fn except_field_error_equiv(container: &Shape) -> bool {
    if shape_contains_top(container) {
        return false;
    }
    match container {
        Shape::Bottom
        | Shape::Record(_)
        | Shape::Bool
        | Shape::Int(_)
        | Shape::Str { .. }
        | Shape::Set { .. }
        | Shape::Model { mv_type: MvType::Untyped, .. } => true,
        Shape::Union(us) if !us.is_empty() => us.iter().all(except_field_error_equiv),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn except_index_error_equiv(
    container: &Shape,
    key: &Shape,
    dom_nonempty: bool,
    groups: &[GroupInfo],
) -> bool {
    if shape_contains_top(container) || shape_contains_top(key) || !shape_has_safe_set_cards(key, groups) {
        return false;
    }
    match container {
        Shape::Bottom => true,
        Shape::Union(us) => !us.is_empty() && us.iter().all(|u| except_index_error_equiv(u, key, dom_nonempty, groups)),
        Shape::Func { dom, exact_dom, .. } => {
            if is_int_shape(dom) {
                is_int_shape(key)
            } else if (*exact_dom && shape_provably_nonempty(dom, groups)) || dom_nonempty {
                key_inhabits_domain_kind(key, dom, *exact_dom, groups)
            } else {
                matches!(key, Shape::Bottom)
            }
        }
        Shape::Tuple(_) | Shape::Seq { .. } => is_int_shape(key),
        Shape::Record(_) => matches!(key, Shape::Str { .. } | Shape::Bottom),
        // Non-function arms (e.g. untyped sentinel `NIL`) fail deterministically and equivariantly.
        Shape::Model { mv_type: MvType::Untyped, .. } => true,
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn field_of_shape_partial(s: &Shape, field: &str) -> Option<Shape> {
    if shape_contains_top(s) {
        return None;
    }
    match s {
        Shape::Bottom => Some(Shape::Bottom),
        Shape::Record(fs) => Some(fs.get(field).cloned().unwrap_or(Shape::Bottom)),
        Shape::Union(us) if !us.is_empty() => {
            let mut acc = Shape::Bottom;
            let mut saw_record = false;
            for u in us.iter() {
                match u {
                    Shape::Record(_) => {
                        saw_record = true;
                        acc = join_shape(&acc, &field_of_shape_partial(u, field)?);
                    }
                    Shape::Bottom => {}
                    Shape::Model { mv_type: MvType::Untyped, .. } => {}
                    _ => return None,
                }
            }
            saw_record.then_some(acc)
        }
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn field_of_shape_total(s: &Shape, field: &str) -> Option<Shape> {
    match s {
        Shape::Record(fs) => fs.get(field).cloned(),
        Shape::Union(us) if !us.is_empty() => {
            let mut acc = Shape::Bottom;
            for u in us.iter() {
                acc = join_shape(&acc, &field_of_shape_total(u, field)?);
            }
            Some(acc)
        }
        Shape::Bottom => Some(Shape::Bottom),
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn fn_app_range(s: &Shape) -> Shape {
    match s {
        Shape::Bottom => Shape::Bottom,
        Shape::Func { range, .. } => (**range).clone(),
        Shape::Seq { elem, .. } => (**elem).clone(),
        Shape::Tuple(ts) => ts.iter().fold(Shape::Bottom, |acc, x| join_shape(&acc, x)),
        Shape::Record(fs) => fs.values().fold(Shape::Bottom, |acc, x| join_shape(&acc, x)),
        _ => Shape::Top,
    }
}

pub(in crate::optimize::phase::sym_totality) fn fn_dom_range(s: &Shape) -> Option<(Shape, Shape, Option<u32>)> {
    match s {
        Shape::Func { dom, range, max_dom, .. } => Some(((**dom).clone(), (**range).clone(), *max_dom)),
        Shape::Tuple(ts) => {
            let range = ts.iter().fold(Shape::Bottom, |acc, x| join_shape(&acc, x));
            let dom = if ts.is_empty() { Shape::Bottom } else { Shape::Int(Some((1, ts.len() as i32))) };
            Some((dom, range, u32::try_from(ts.len()).ok()))
        }
        Shape::Seq { elem, max_len, .. } => Some((Shape::Int(None), (**elem).clone(), *max_len)),
        Shape::Record(fs) => {
            let keys: BTreeSet<Arc<str>> = fs.keys().cloned().collect();
            let range = fs.values().fold(Shape::Bottom, |acc, x| join_shape(&acc, x));
            Some((Shape::str_unmoved(keys), range, u32::try_from(fs.len()).ok()))
        }
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn domain_of_shape(s: &Shape) -> Shape {
    match fn_dom_range(s) {
        Some((dom, _, max_dom)) => Shape::Set { elem: Box::new(dom), finite: true, max_card: max_dom },
        None => Shape::Top,
    }
}

pub(in crate::optimize::phase::sym_totality) fn seq_elem_bounds(s: &Shape) -> Option<(Shape, u32, Option<u32>)> {
    match s {
        Shape::Seq { elem, min_len, max_len } => Some(((**elem).clone(), *min_len, *max_len)),
        Shape::Tuple(ts) => {
            let elem = ts.iter().fold(Shape::Bottom, |acc, x| join_shape(&acc, x));
            Some((elem, ts.len() as u32, u32::try_from(ts.len()).ok()))
        }
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn extract_exact_tuple_arity(s: &Shape, arity: usize) -> Option<Vec<Shape>> {
    match s {
        Shape::Tuple(ts) if ts.len() == arity => Some((**ts).clone()),
        Shape::Bottom => Some(vec![Shape::Bottom; arity]),
        Shape::Union(us) if !us.is_empty() => {
            let mut acc = vec![Shape::Bottom; arity];
            for u in us.iter() {
                let parts = extract_exact_tuple_arity(u, arity)?;
                for (a, p) in acc.iter_mut().zip(parts) {
                    *a = join_shape(a, &p);
                }
            }
            Some(acc)
        }
        _ => None,
    }
}

/// Sound check that every value in `key` is guaranteed to belong to exact finite domain `dom`.
pub(in crate::optimize::phase::sym_totality) fn shape_in_exact_domain(key: &Shape, dom: &Shape) -> bool {
    match (key, dom) {
        (Shape::Bottom, _) => true,
        (Shape::Union(us), d) => us.iter().all(|u| shape_in_exact_domain(u, d)),
        (Shape::Bool, Shape::Bool) => true,
        (Shape::Int(Some((kl, kh))), Shape::Int(Some((dl, dh)))) => kl >= dl && kh <= dh,
        (Shape::IntKey { groups: kg }, Shape::IntKey { groups: dg }) => *kg != 0 && (*kg & !dg) == 0,
        (Shape::Str { groups: kg, unmoved: Some(ku) }, Shape::Str { groups: dg, unmoved: Some(du) }) => (kg & !dg) == 0 && ku.is_subset(du),
        (Shape::Model { groups: kg, unmoved: Some(ku), .. }, Shape::Model { groups: dg, unmoved: Some(du), .. }) => {
            (kg & !dg) == 0 && ku.is_subset(du)
        }
        (Shape::Tuple(ks), Shape::Tuple(ds)) if ks.len() == ds.len() => ks.iter().zip(ds.iter()).all(|(k, d)| shape_in_exact_domain(k, d)),
        (Shape::Record(ks), Shape::Record(ds)) if ks.len() == ds.len() => {
            ks.iter().all(|(name, k)| ds.get(name).is_some_and(|d| shape_in_exact_domain(k, d)))
        }
        (k, Shape::Union(ds)) => ds.iter().any(|d| shape_in_exact_domain(k, d)),
        _ => false,
    }
}

/// Tighten a static finite-set cardinality upper bound with the element shape's
/// finite universe size: a set cannot contain more distinct elements than its
/// element universe.
pub(in crate::optimize::phase::sym_totality) fn tighten_card(card: Option<u32>, universe: Option<u32>) -> Option<u32> {
    match (card, universe) {
        (Some(c), Some(u)) => Some(c.min(u)),
        (c, u) => c.or(u),
    }
}

/// Sound static upper bound on the finite universe size of `s` (if `<= i32::MAX`).
pub(in crate::optimize::phase::sym_totality) fn shape_universe_size(s: &Shape, groups: &[GroupInfo]) -> Option<u32> {
    match s {
        Shape::Bottom => Some(0),
        Shape::Bool => Some(2),
        Shape::Int(Some((lo, hi))) => u32::try_from(*hi as i128 - *lo as i128 + 1).ok().filter(|&v| v <= MAX_I32_U32),
        Shape::IntKey { groups: mask } => {
            let mut total: u32 = 0;
            for (gi, g) in groups.iter().enumerate() {
                if (mask & (1u16 << gi)) != 0 {
                    total = total.checked_add(u32::try_from(g.int_keys.len()).ok()?).filter(|&v| v <= MAX_I32_U32)?;
                }
            }
            Some(total)
        }
        Shape::Str { groups: mask, unmoved: Some(u) } | Shape::Model { groups: mask, unmoved: Some(u), .. } => {
            let mut total = u32::try_from(u.len()).ok()?;
            for (gi, g) in groups.iter().enumerate() {
                if (mask & (1u16 << gi)) != 0 {
                    total = total.checked_add(u32::try_from(g.keys.len()).ok()?).filter(|&v| v <= MAX_I32_U32)?;
                }
            }
            Some(total)
        }
        Shape::Tuple(ts) => {
            let mut prod: u32 = 1;
            for t in ts.iter() {
                prod = prod.checked_mul(shape_universe_size(t, groups)?).filter(|&v| v <= MAX_I32_U32)?;
            }
            Some(prod)
        }
        Shape::Record(fs) => {
            let mut prod: u32 = 1;
            for v in fs.values() {
                prod = prod.checked_mul(shape_universe_size(v, groups)?).filter(|&v| v <= MAX_I32_U32)?;
            }
            Some(prod)
        }
        Shape::Set { elem, .. } => {
            let u = shape_universe_size(elem, groups)?;
            (u <= 30).then(|| 1u32 << u)
        }
        Shape::Union(us) => {
            let mut sum: u32 = 0;
            for u in us.iter() {
                sum = sum.checked_add(shape_universe_size(u, groups)?).filter(|&v| v <= MAX_I32_U32)?;
            }
            Some(sum)
        }
        _ => None,
    }
}

pub(in crate::optimize::phase::sym_totality) fn lookup_except_path(base: &Shape, path: &[ExceptKey]) -> Shape {
    let mut cur = base.clone();
    for k in path {
        cur = match (k, &cur) {
            (ExceptKey::Field(f), _) => field_of_shape(&cur, f),
            (ExceptKey::Index(ixs), Shape::Record(_)) if ixs.len() == 1 => {
                if let ExprKind::Str(f) = &*ixs[0].kind {
                    field_of_shape(&cur, f)
                } else {
                    fn_app_range(&cur)
                }
            }
            (ExceptKey::Index(ixs), Shape::Tuple(ts)) if ixs.len() == 1 => {
                if let ExprKind::Num(n) = &*ixs[0].kind {
                    if let Some(u) = usize::try_from(*n).ok().filter(|&u| (1..=ts.len()).contains(&u)) {
                        ts[u - 1].clone()
                    } else {
                        Shape::Top
                    }
                } else {
                    fn_app_range(&cur)
                }
            }
            (ExceptKey::Index(_), _) => fn_app_range(&cur),
        };
    }
    cur
}

/// Sound record/function/tuple `EXCEPT` shape update (handles `!["n"]` identically to `!.n`
/// and widens all record fields on dynamic string indices!).
pub(in crate::optimize::phase::sym_totality) fn apply_except_shape(base: &Shape, path: &[ExceptKey], val: &Shape) -> Shape {
    if matches!(base, Shape::Bottom) {
        return Shape::Bottom;
    }
    if path.is_empty() {
        return val.clone();
    }
    let rest = &path[1..];
    match (&path[0], base) {
        (ExceptKey::Field(f), Shape::Record(fs)) => {
            let mut next = (**fs).clone();
            if let Some(old) = next.get(f).cloned() {
                let updated = apply_except_shape(&old, rest, val);
                next.insert(f.clone(), updated);
            }
            Shape::record(next)
        }
        (ExceptKey::Index(ixs), Shape::Record(fs)) if ixs.len() == 1 => {
            let mut next = (**fs).clone();
            if let ExprKind::Str(f) = &*ixs[0].kind {
                if let Some(old) = next.get(f).cloned() {
                    let updated = apply_except_shape(&old, rest, val);
                    next.insert(f.clone(), updated);
                }
            } else {
                // Dynamic index on record: soundly join updated shape into EVERY field!
                for (k, old) in fs.iter() {
                    let updated = apply_except_shape(old, rest, val);
                    next.insert(k.clone(), join_shape(old, &updated));
                }
            }
            Shape::record(next)
        }
        (ExceptKey::Index(ixs), Shape::Tuple(ts)) if ixs.len() == 1 => {
            let mut next = (**ts).clone();
            if let ExprKind::Num(n) = &*ixs[0].kind {
                if let Some(u) = usize::try_from(*n).ok().filter(|&u| (1..=next.len()).contains(&u)) {
                    let i = u - 1;
                    next[i] = apply_except_shape(&next[i], rest, val);
                }
            } else {
                for slot in &mut next {
                    let updated = apply_except_shape(slot, rest, val);
                    *slot = join_shape(slot, &updated);
                }
            }
            Shape::tuple(next)
        }
        (ExceptKey::Index(_), Shape::Seq { elem, min_len, max_len }) => {
            let updated = apply_except_shape(elem, rest, val);
            Shape::Seq { elem: Box::new(join_shape(elem, &updated)), min_len: *min_len, max_len: *max_len }
        }
        (ExceptKey::Index(_), Shape::Func { dom, exact_dom, range, max_dom }) => {
            let updated = apply_except_shape(range, rest, val);
            Shape::Func { dom: dom.clone(), exact_dom: *exact_dom, range: Box::new(join_shape(range, &updated)), max_dom: *max_dom }
        }
        (_, Shape::Union(us)) => {
            let mut acc = Shape::Bottom;
            for u in us.iter() {
                let s = apply_except_shape(u, path, val);
                acc = join_shape(&acc, &s);
            }
            acc
        }
        _ => Shape::Top,
    }
}

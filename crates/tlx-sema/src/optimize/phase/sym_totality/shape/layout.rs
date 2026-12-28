//! Scalarset key presence predicates and `Shape -> ScalarsetLayout` conversion.

use super::super::super::ScalarsetLayout;
use super::super::Shape;
use super::queries::shape_contains_top;

/// True iff every value described by `s` contains zero moved symmetry keys and no `Top`.
pub(crate) fn shape_is_key_free(s: &Shape) -> bool {
    match s {
        Shape::Bottom | Shape::Bool | Shape::Int(_) => true,
        Shape::Top => false,
        Shape::IntKey { groups } => *groups == 0,
        Shape::Str { groups, .. } => *groups == 0,
        Shape::Model { groups, .. } => *groups == 0,
        Shape::Set { elem, .. } | Shape::Seq { elem, .. } => shape_is_key_free(elem),
        Shape::Tuple(ts) | Shape::Union(ts) => ts.iter().all(shape_is_key_free),
        Shape::Record(fs) => fs.values().all(shape_is_key_free),
        Shape::Func { dom, range, .. } => shape_is_key_free(dom) && shape_is_key_free(range),
    }
}

pub(in crate::optimize::phase::sym_totality) fn shape_has_int_key(s: &Shape) -> bool {
    match s {
        Shape::IntKey { groups } => *groups != 0,
        Shape::Set { elem, .. } | Shape::Seq { elem, .. } => shape_has_int_key(elem),
        Shape::Tuple(ts) | Shape::Union(ts) => ts.iter().any(shape_has_int_key),
        Shape::Record(fs) => fs.values().any(shape_has_int_key),
        Shape::Func { dom, range, .. } => shape_has_int_key(dom) || shape_has_int_key(range),
        _ => false,
    }
}

pub(in crate::optimize::phase::sym_totality) fn shape_to_scalarset_layout(s: &Shape) -> Option<ScalarsetLayout> {
    match s {
        Shape::Top => None,
        Shape::Bottom | Shape::Bool | Shape::Int(_) | Shape::Str { .. } | Shape::Model { .. } => Some(ScalarsetLayout::Plain),
        Shape::IntKey { groups } => {
            if groups.count_ones() != 1 {
                return None;
            }
            Some(ScalarsetLayout::IntKey(groups.trailing_zeros() as u16))
        }
        Shape::Set { elem, .. } => {
            let e = shape_to_scalarset_layout(elem)?;
            Some(if e.has_int_key() { ScalarsetLayout::Set(Box::new(e)) } else { ScalarsetLayout::Plain })
        }
        Shape::Seq { elem, .. } => {
            let e = shape_to_scalarset_layout(elem)?;
            Some(if e.has_int_key() { ScalarsetLayout::Seq(Box::new(e)) } else { ScalarsetLayout::Plain })
        }
        Shape::Tuple(ts) => {
            let parts: Vec<_> = ts.iter().map(shape_to_scalarset_layout).collect::<Option<_>>()?;
            Some(if parts.iter().any(ScalarsetLayout::has_int_key) { ScalarsetLayout::Tuple(parts) } else { ScalarsetLayout::Plain })
        }
        Shape::Record(fs) => {
            let mut map = std::collections::BTreeMap::new();
            let mut any_int_key = false;
            for (k, v) in fs.iter() {
                let l = shape_to_scalarset_layout(v)?;
                any_int_key |= l.has_int_key();
                map.insert(k.clone(), l);
            }
            Some(if any_int_key { ScalarsetLayout::Record(map) } else { ScalarsetLayout::Plain })
        }
        Shape::Func { dom, range, .. } => {
            let d = shape_to_scalarset_layout(dom)?;
            let r = shape_to_scalarset_layout(range)?;
            Some(if d.has_int_key() || r.has_int_key() {
                ScalarsetLayout::Func { dom: Box::new(d), range: Box::new(r) }
            } else {
                ScalarsetLayout::Plain
            })
        }
        Shape::Union(us) => {
            if us.iter().any(shape_contains_top) {
                return None;
            }
            if !us.iter().any(shape_has_int_key) {
                return Some(ScalarsetLayout::Plain);
            }
            // Allow tag-disjoint unions (e.g. `Bool ∪ [IntKey -> Record]`) where
            // every runtime `Value` matches at most one arm and plain `Int`
            // never coexists with `IntKey`.
            let mut has_plain_int = false;
            let mut has_int_key = false;
            let mut set_count = 0usize;
            let mut seq_or_tuple_or_func = 0usize;
            let mut rec_schemas: Vec<std::collections::BTreeSet<&str>> = Vec::new();
            let mut arms = Vec::with_capacity(us.len());
            for u in us.iter() {
                match u {
                    Shape::Bottom => continue,
                    Shape::Bool | Shape::Str { .. } | Shape::Model { .. } => {
                        arms.push(ScalarsetLayout::Plain);
                    }
                    Shape::Int(_) => {
                        has_plain_int = true;
                        arms.push(ScalarsetLayout::Plain);
                    }
                    Shape::IntKey { .. } => {
                        if has_int_key {
                            return None;
                        }
                        has_int_key = true;
                        arms.push(shape_to_scalarset_layout(u)?);
                    }
                    Shape::Set { .. } => {
                        set_count += 1;
                        if set_count > 1 {
                            return None;
                        }
                        arms.push(shape_to_scalarset_layout(u)?);
                    }
                    Shape::Seq { .. } | Shape::Tuple(_) | Shape::Func { .. } => {
                        seq_or_tuple_or_func += 1;
                        if seq_or_tuple_or_func > 1 {
                            return None;
                        }
                        arms.push(shape_to_scalarset_layout(u)?);
                    }
                    Shape::Record(fs) => {
                        let keys: std::collections::BTreeSet<&str> = fs.keys().map(|k| k.as_ref()).collect();
                        if rec_schemas.contains(&keys) {
                            return None;
                        }
                        rec_schemas.push(keys);
                        arms.push(shape_to_scalarset_layout(u)?);
                    }
                    Shape::Top | Shape::Union(_) => return None,
                }
            }
            if has_plain_int && has_int_key {
                return None;
            }
            Some(ScalarsetLayout::Union(arms))
        }
    }
}

/// True iff `s` contains any widened/unbounded `Shape::Str { unmoved: None, .. }`.
/// Whenever a `SymGroupKind::Str` group is active, such strings cannot be proved
/// disjoint from moved `Str` keys and must fail closed outside pure `x \in STRING`.
pub(in crate::optimize::phase::sym_totality) fn shape_has_unbounded_str(s: &Shape) -> bool {
    match s {
        Shape::Str { unmoved: None, .. } => true,
        Shape::Set { elem, .. } | Shape::Seq { elem, .. } => shape_has_unbounded_str(elem),
        Shape::Tuple(ts) | Shape::Union(ts) => ts.iter().any(shape_has_unbounded_str),
        Shape::Record(fs) => fs.values().any(shape_has_unbounded_str),
        Shape::Func { dom, range, .. } => shape_has_unbounded_str(dom) || shape_has_unbounded_str(range),
        _ => false,
    }
}

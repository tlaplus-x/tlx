//! Cardinality arithmetic, membership predicates, and union arm dispatch.

use std::borrow::Cow;

use tlx_value::Value;

use super::witness::{fit_shape, force};
use super::{fcn_dom_matches_exact, fcn_dom_matches_record, fcn_dom_matches_tuple, same_field_names, FcnWitness, SetWitness, Shape};

/// Number of distinct `Value::Interval` values over an integer range of size
/// `n` with length at most `max_card`: `1` empty interval plus
/// `sum_{k=1..=m} (n - k + 1)` where `m = min(max_card, n)`.
pub fn interval_cardinality(n: u64, max_card: usize) -> Option<u64> {
    let m = (max_card as u64).min(n) as u128;
    let n = n as u128;
    let total = 1u128 + m * (2 * n - m + 1) / 2;
    u64::try_from(total).ok()
}

/// Whether `v` is an empty set or a contiguous integer set (so it equals some
/// `Value::Interval`).
#[inline]
pub(crate) fn is_contiguous_int_set(v: &Value) -> bool {
    match v {
        Value::Interval(..) => true,
        Value::Set(es) => {
            es.is_empty()
                || (matches!(es[0], Value::Int(_))
                    && es.windows(2).all(|w| matches!((&w[0], &w[1]), (Value::Int(a), Value::Int(b)) if b.checked_sub(*a) == Some(1))))
        }
        _ => false,
    }
}

/// Binomial coefficient, `None` on u64 overflow.
pub(crate) fn binom(n: u64, k: u64) -> Option<u64> {
    if k > n {
        return Some(0);
    }
    let k = k.min(n - k);
    let mut c: u128 = 1;
    for i in 0..k {
        c = c * (n - i) as u128 / (i + 1) as u128;
        if c > u64::MAX as u128 {
            return None;
        }
    }
    Some(c as u64)
}

/// Elements of a (normalized) set value; `None` if `v` is not an enumerated
/// set or interval.
pub(crate) fn set_elems(v: &Value) -> Option<Cow<'_, [Value]>> {
    match v {
        Value::Set(es) => Some(Cow::Borrowed(&es[..])),
        Value::Interval(lo, hi) => Some(Cow::Owned((*lo..=*hi).map(Value::Int).collect())),
        _ => None,
    }
}

/// Number of elements of a set value without materializing intervals.
pub(crate) fn set_len(v: &Value) -> Option<u64> {
    match v {
        Value::Set(es) => Some(es.len() as u64),
        Value::Interval(lo, hi) => Some(if hi < lo { 0 } else { u64::try_from((*hi as i128) - (*lo as i128) + 1).unwrap_or(u64::MAX) }),
        _ => None,
    }
}

/// The (key, value) pairs of a function value (tuples and records are
/// functions too); `None` if `v` is not a function.
fn fcn_pairs(v: &Value) -> Option<Vec<(Value, Value)>> {
    match v {
        Value::Fcn(ps, _) => Some(ps.to_vec()),
        Value::Tuple(es) => Some(es.iter().enumerate().map(|(i, x)| (Value::Int(i as i64 + 1), x.clone())).collect()),
        Value::Record(fs) => Some(fs.iter().map(|(k, x)| (Value::Str(*k), x.clone())).collect()),
        _ => None,
    }
}

fn checked_pow(base: u64, exp: usize) -> Option<u64> {
    base.checked_pow(u32::try_from(exp).ok()?)
}

impl Shape {
    /// Number of distinct values of this shape, if finite and representable
    /// in u64 (`None` = infinite/too large).
    pub fn cardinality(&self) -> Option<u64> {
        match self {
            Shape::Never => Some(0),
            Shape::Bool => Some(2),
            Shape::Int { lo, hi } => {
                let n = (*hi as i128) - (*lo as i128) + 1;
                u64::try_from(n.max(0)).ok()
            }
            Shape::Atom(u) => Some(u.len() as u64),
            Shape::Set { elem, max_card, witness } => match witness {
                SetWitness::Dynamic => None,
                SetWitness::Interval => match &**elem {
                    Shape::Never => Some(1),
                    Shape::Int { .. } => interval_cardinality(elem.cardinality()?, *max_card),
                    _ => None,
                },
                SetWitness::Enumerated => {
                    let n = elem.cardinality()?;
                    let m = *max_card as u64;
                    if m >= n {
                        return if n < 64 { Some(1u64 << n) } else { None };
                    }
                    let mut total: u64 = 0;
                    for j in 0..=m {
                        total = total.checked_add(binom(n, j)?)?;
                    }
                    Some(total)
                }
            },
            Shape::Fcn { dom, range, witness, key_variants } => {
                if *witness == FcnWitness::Dynamic || !key_variants.is_empty() {
                    return None;
                }
                checked_pow(range.cardinality()?, dom.len())
            }
            // Sum over domains D of |range|^|D| = (|range| + 1)^|universe|
            // (dense maps admitting every subset of their finite key universe).
            Shape::Map { key, range, max_card, witness } => {
                if *witness == FcnWitness::Dynamic || crate::layout::dense_map_dims(key, range, *witness).is_none() {
                    return None;
                }
                let u = key.cardinality()?;
                if (*max_card as u64) < u {
                    return None;
                }
                checked_pow(range.cardinality()?.checked_add(1)?, usize::try_from(u).ok()?)
            }
            Shape::Record(fs) => fs.iter().try_fold(1u64, |acc, f| acc.checked_mul(f.1.cardinality()?)),
            Shape::Tuple(es) => es.iter().try_fold(1u64, |acc, e| acc.checked_mul(e.cardinality()?)),
            Shape::Seq { elem, max_len } => {
                let c = elem.cardinality()?;
                match c {
                    0 => Some(1),
                    1 => (*max_len as u64).checked_add(1),
                    _ => {
                        let mut total: u64 = 0;
                        for l in 0..=*max_len {
                            total = total.checked_add(checked_pow(c, l)?)?;
                        }
                        Some(total)
                    }
                }
            }
            Shape::Union(arms) => arms.iter().try_fold(0u64, |acc, a| acc.checked_add(a.cardinality()?)),
            Shape::Dyn | Shape::Ref(_) => None,
        }
    }

    /// Whether `v` is described by this shape in its exact representation
    /// (encoding would succeed while preserving function-domain witnesses).
    pub fn contains(&self, v: &Value) -> bool {
        self.contains_impl::<false>(v)
    }

    /// Whether some value of this shape is TLA+-equal to `v` (ignoring
    /// function-domain construction witnesses; for equality/membership probes).
    pub fn contains_semantic(&self, v: &Value) -> bool {
        self.contains_impl::<true>(v)
    }

    fn contains_impl<const SEMANTIC: bool>(&self, v: &Value) -> bool {
        if let Shape::Ref(_) = self {
            // Every finite value has a store representation.
            return v.normalize().is_ok_and(|n| n.is_normal());
        }
        let Some(v) = force(v) else { return matches!(self, Shape::Dyn) };
        let v = if SEMANTIC { fit_shape(self, v) } else { v };
        let v = &*v;
        match (self, v) {
            (Shape::Dyn, _) => true,
            (Shape::Bool, Value::Bool(_)) => true,
            (Shape::Int { lo, hi }, Value::Int(n)) => lo <= n && n <= hi,
            (Shape::Atom(u), Value::Str(_) | Value::ModelValue(_)) => u.binary_search(v).is_ok(),
            (Shape::Set { elem, max_card, witness }, Value::Set(_) | Value::Interval(..)) => {
                if !SEMANTIC && !witness.accepts_value(v) {
                    return false;
                }
                if set_len(v).unwrap() > *max_card as u64 {
                    return false;
                }
                if *witness == SetWitness::Interval && !is_contiguous_int_set(v) {
                    return false;
                }
                set_elems(v).unwrap().iter().all(|e| elem.contains_impl::<SEMANTIC>(e))
            }
            (Shape::Fcn { dom, range, witness, key_variants }, Value::Fcn(ps, d)) => {
                let witness_ok = SEMANTIC || witness.accepts_dom(*d);
                let dom_ok = if SEMANTIC { crate::layout::same_domain(ps, dom) } else { fcn_dom_matches_exact(ps, dom, key_variants) };
                witness_ok && dom_ok && ps.iter().all(|p| range.contains_impl::<SEMANTIC>(&p.1))
            }
            (Shape::Fcn { dom, range, witness: FcnWitness::Dynamic, key_variants }, Value::Tuple(vs)) => {
                (SEMANTIC || key_variants.is_empty())
                    && fcn_dom_matches_tuple(dom, vs.len())
                    && vs.iter().all(|x| range.contains_impl::<SEMANTIC>(x))
            }
            (Shape::Fcn { dom, range, witness: FcnWitness::Dynamic, key_variants }, Value::Record(fs)) => {
                (SEMANTIC || key_variants.is_empty())
                    && fcn_dom_matches_record(dom, fs)
                    && fs.iter().all(|(_, x)| range.contains_impl::<SEMANTIC>(x))
            }
            (Shape::Record(fs), Value::Record(vs)) => {
                fs.len() == vs.len() && fs.iter().zip(vs.iter()).all(|(f, x)| f.0 == x.0 && f.1.contains_impl::<SEMANTIC>(&x.1))
            }
            (Shape::Map { key, range, max_card, witness }, _) => {
                if !(SEMANTIC || witness.accepts_map_value(v)) {
                    return false;
                }
                match fcn_pairs(v) {
                    Some(ps) => {
                        ps.len() <= *max_card
                            && ps.iter().all(|(k, x)| key.contains_impl::<SEMANTIC>(k) && range.contains_impl::<SEMANTIC>(x))
                    }
                    None => false,
                }
            }
            (Shape::Tuple(ss), Value::Tuple(vs)) => {
                ss.len() == vs.len() && ss.iter().zip(vs.iter()).all(|(s, x)| s.contains_impl::<SEMANTIC>(x))
            }
            (Shape::Seq { elem, max_len }, Value::Tuple(vs)) => {
                vs.len() <= *max_len && vs.iter().all(|x| elem.contains_impl::<SEMANTIC>(x))
            }
            (Shape::Union(arms), _) => {
                let arm = if SEMANTIC { arm_for_semantic(arms, v) } else { arm_for(arms, v) };
                match arm {
                    Some(i) => arms[i].contains_impl::<SEMANTIC>(v),
                    None => false,
                }
            }
            _ => false,
        }
    }
}

/// Index of the union arm whose kind and function witness match the
/// (normalized) value `v`.
pub(super) fn arm_for(arms: &[Shape], v: &Value) -> Option<usize> {
    arms.iter().position(|a| match (a, v) {
        (Shape::Bool, Value::Bool(_))
        | (Shape::Int { .. }, Value::Int(_))
        | (Shape::Atom(_), Value::Str(_) | Value::ModelValue(_))
        | (Shape::Seq { .. }, Value::Tuple(_)) => true,
        (Shape::Set { witness, .. }, Value::Set(_) | Value::Interval(..)) => witness.accepts_value(v),
        (Shape::Tuple(ss), Value::Tuple(vs)) => ss.len() == vs.len(),
        (Shape::Record(fs), Value::Record(vs)) => same_field_names(fs, vs),
        (Shape::Fcn { dom, witness, key_variants, .. }, Value::Fcn(ps, d)) => {
            witness.accepts_dom(*d) && fcn_dom_matches_exact(ps, dom, key_variants)
        }
        (Shape::Fcn { dom, witness: FcnWitness::Dynamic, key_variants, .. }, Value::Tuple(vs)) => {
            key_variants.is_empty() && fcn_dom_matches_tuple(dom, vs.len())
        }
        (Shape::Fcn { dom, witness: FcnWitness::Dynamic, key_variants, .. }, Value::Record(fs)) => {
            key_variants.is_empty() && fcn_dom_matches_record(dom, fs)
        }
        (Shape::Map { key, witness, .. }, _) if witness.accepts_map_value(v) => match v {
            Value::Tuple(vs) => (1..=vs.len() as i64).all(|i| key.contains_semantic(&Value::Int(i))),
            Value::Record(fs) => fs.iter().all(|(k, _)| key.contains_semantic(&Value::Str(*k))),
            Value::Fcn(..) => true,
            _ => unreachable!(),
        },
        _ => false,
    })
}

/// Index of the union arm that can hold a value TLA+-equal to `v` (ignoring
/// function-domain construction witnesses; for semantic equality/membership).
pub(super) fn arm_for_semantic(arms: &[Shape], v: &Value) -> Option<usize> {
    let direct = arms.iter().position(|a| match (a, v) {
        (Shape::Bool, Value::Bool(_))
        | (Shape::Int { .. }, Value::Int(_))
        | (Shape::Atom(_), Value::Str(_) | Value::ModelValue(_))
        | (Shape::Set { .. }, Value::Set(_) | Value::Interval(..))
        | (Shape::Seq { .. }, Value::Tuple(_)) => true,
        (Shape::Tuple(ss), Value::Tuple(vs)) => ss.len() == vs.len(),
        (Shape::Record(fs), Value::Record(vs)) => same_field_names(fs, vs),
        (Shape::Fcn { dom, .. }, Value::Fcn(ps, _)) => crate::layout::same_domain(ps, dom),
        (Shape::Map { key, .. }, Value::Fcn(ps, _)) => ps.iter().all(|(k, _)| key.contains_semantic(k)),
        _ => false,
    });
    direct.or_else(|| match v {
        Value::Tuple(vs) => arms.iter().position(|a| match a {
            Shape::Map { key, .. } => (1..=vs.len() as i64).all(|i| key.contains_semantic(&Value::Int(i))),
            Shape::Fcn { dom, .. } => fcn_dom_matches_tuple(dom, vs.len()),
            _ => false,
        }),
        Value::Record(fs) => arms.iter().position(|a| match a {
            Shape::Map { key, .. } => fs.iter().all(|(k, _)| key.contains_semantic(&Value::Str(*k))),
            Shape::Fcn { dom, .. } => fcn_dom_matches_record(dom, fs),
            _ => false,
        }),
        Value::Fcn(..) => v.fcn_canonical().and_then(|c| arm_for_semantic(arms, &c)),
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_value::{FcnDom, Sym, Value};

    use super::*;

    #[test]
    fn cardinality_boundary_cases() {
        // `binom` boundaries: k > n, endpoints, symmetry, and u64 overflow.
        assert_eq!(binom(5, 6), Some(0));
        assert_eq!(binom(0, 0), Some(1));
        assert_eq!(binom(10, 0), Some(1));
        assert_eq!(binom(10, 10), Some(1));
        assert_eq!(binom(10, 3), Some(120));
        assert_eq!(binom(10, 7), Some(120));
        assert_eq!(binom(100, 50), None);

        // `interval_cardinality` boundaries: empty range, max_card=0, clamping, and overflow.
        assert_eq!(interval_cardinality(0, 0), Some(1));
        assert_eq!(interval_cardinality(5, 0), Some(1));
        assert_eq!(interval_cardinality(4, 10), interval_cardinality(4, 4));
        assert_eq!(interval_cardinality(4, 4), Some(11));
        assert_eq!(interval_cardinality(4, 2), Some(8)); // 1 + 4 + 3
        assert_eq!(interval_cardinality(u64::MAX, usize::MAX), None);

        // `Shape::cardinality` edge cases across witnesses and map bounds.
        assert_eq!(Shape::Int { lo: 5, hi: 2 }.cardinality(), Some(0));
        assert_eq!(
            Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: SetWitness::Dynamic }.cardinality(),
            None
        );
        assert_eq!(Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: SetWitness::Interval }.cardinality(), Some(1));
        assert_eq!(Shape::Set { elem: Box::new(Shape::Bool), max_card: 2, witness: SetWitness::Interval }.cardinality(), None);
        assert_eq!(
            Shape::Fcn {
                dom: Arc::from([Value::Int(1)]),
                range: Box::new(Shape::Bool),
                witness: FcnWitness::Dynamic,
                key_variants: Arc::from([]),
            }
            .cardinality(),
            None
        );
        let kv = Arc::from([(
            0usize,
            Arc::from([Value::tuple(vec![Value::Int(0)]), Value::fcn_with_dom(vec![(Value::Int(1), Value::Int(0))], FcnDom::Enumerated)]),
        )]);
        assert_eq!(
            Shape::Fcn {
                dom: Arc::from([Value::tuple(vec![Value::Int(0)])]),
                range: Box::new(Shape::Bool),
                witness: FcnWitness::Enumerated,
                key_variants: kv,
            }
            .cardinality(),
            None
        );

        // Dense Map: (|range| + 1)^|key| when max_card >= |key| and static witness; None otherwise.
        let dense_map =
            |max_card, witness| Shape::Map { key: Box::new(Shape::Int { lo: 1, hi: 3 }), range: Box::new(Shape::Bool), max_card, witness };
        assert_eq!(dense_map(3, FcnWitness::Enumerated).cardinality(), Some(27));
        assert_eq!(dense_map(2, FcnWitness::Enumerated).cardinality(), None);
        assert_eq!(dense_map(3, FcnWitness::Dynamic).cardinality(), None);
    }

    #[test]
    fn arm_for_exact_vs_semantic_boundaries() {
        // 1. Set witness boundary: Interval arm rejects Value::Set in exact mode, accepts in semantic mode.
        let iv_set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: SetWitness::Interval };
        let arms_set = [Shape::Bool, iv_set.clone()];
        let enum_val = Value::Set(Arc::from([Value::Int(1), Value::Int(2)]));
        let iv_val = Value::Interval(1, 2);
        assert_eq!(arm_for(&arms_set, &iv_val), Some(1));
        assert_eq!(arm_for(&arms_set, &enum_val), None);
        assert_eq!(arm_for_semantic(&arms_set, &enum_val), Some(1));
        let u_set = Shape::Union(Arc::from(arms_set));
        assert!(u_set.contains(&iv_val));
        assert!(!u_set.contains(&enum_val));
        assert!(u_set.contains_semantic(&enum_val));

        // 2. Fixed-domain Fcn arm vs Tuple/Record in exact vs semantic mode.
        let fcn_enum = Shape::Fcn {
            dom: Arc::from([Value::Int(1), Value::Int(2)]),
            range: Box::new(Shape::Int { lo: 0, hi: 9 }),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let tup = Value::tuple(vec![Value::Int(3), Value::Int(4)]);
        let arms_fcn = [Shape::Bool, fcn_enum];
        assert_eq!(arm_for(&arms_fcn, &tup), None);
        assert_eq!(arm_for_semantic(&arms_fcn, &tup), Some(1));

        // Dynamic witness accepts Tuple/Record when key_variants is empty.
        let fcn_dyn_rec = Shape::Fcn {
            dom: Arc::from([Value::str("a")]),
            range: Box::new(Shape::Int { lo: 0, hi: 9 }),
            witness: FcnWitness::Dynamic,
            key_variants: Arc::from([]),
        };
        let rec = Value::record(vec![(Sym::new("a"), Value::Int(5))]);
        assert_eq!(arm_for(&[Shape::Bool, fcn_dyn_rec], &rec), Some(1));

        // Exact key_variants in Fcn arm: accepts both exact variants and rejects other representations.
        let k_tup = Value::tuple(vec![Value::Int(0)]);
        let k_fcn = Value::fcn_with_dom(vec![(Value::Int(1), Value::Int(0))], FcnDom::Enumerated);
        let fcn_with_kv = Shape::of(&Value::fcn_with_dom(vec![(k_tup.clone(), Value::Int(1))], FcnDom::Enumerated))
            .join(&Shape::of(&Value::fcn_with_dom(vec![(k_fcn.clone(), Value::Int(2))], FcnDom::Enumerated)));
        let arms_kv = [Shape::Bool, fcn_with_kv];
        let v_tup_key = Value::fcn_with_dom(vec![(k_tup, Value::Int(1))], FcnDom::Enumerated);
        let v_fcn_key = Value::fcn_with_dom(vec![(k_fcn, Value::Int(2))], FcnDom::Enumerated);
        let v_iv_dom = Value::fcn_with_dom(vec![(Value::tuple(vec![Value::Int(0)]), Value::Int(1))], FcnDom::Interval);
        assert_eq!(arm_for(&arms_kv, &v_tup_key), Some(1));
        assert_eq!(arm_for(&arms_kv, &v_fcn_key), Some(1));
        assert_eq!(arm_for(&arms_kv, &v_iv_dom), None);
        assert_eq!(arm_for_semantic(&arms_kv, &v_iv_dom), Some(1));

        // 3. Map arm: exact mode checks witness and key domain; semantic mode matches across witnesses.
        let map_enum = Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 2 }),
            range: Box::new(Shape::Bool),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        };
        let map_dyn = Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 2 }),
            range: Box::new(Shape::Bool),
            max_card: 2,
            witness: FcnWitness::Dynamic,
        };
        let tup_ok = Value::tuple(vec![Value::TRUE, Value::FALSE]);
        let tup_oob = Value::tuple(vec![Value::TRUE, Value::FALSE, Value::TRUE]);
        assert_eq!(arm_for(std::slice::from_ref(&map_enum), &tup_ok), None);
        assert_eq!(arm_for_semantic(&[map_enum], &tup_ok), Some(0));
        assert_eq!(arm_for(std::slice::from_ref(&map_dyn), &tup_ok), Some(0));
        assert_eq!(arm_for(std::slice::from_ref(&map_dyn), &tup_oob), None);
        assert_eq!(arm_for_semantic(&[map_dyn], &tup_oob), None);
    }
}

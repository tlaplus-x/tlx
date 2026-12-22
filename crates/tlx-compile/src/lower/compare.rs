//! Static TLC comparability and value-disjointness proofs over `Shape` and
//! `Value`.
//!
//! Two distinct properties are kept separate here:
//! - **Error-free comparison** (`shapes_comparable`, `pair_comparable`,
//!   `comparable`, `eq_comparable`): every inhabitant of `a` compares with
//!   every inhabitant of `b` (or `v`) under `tlx_value::order::eq_tlc` without
//!   raising an incomparable-value error.
//! - **Representation / value disjointness** (`no_common_value`): no TLA+ value
//!   inhabits both `a` and `b`, so any layout conversion between them is a
//!   layout miss (`coerce_enc`). Disjointness alone does *not* imply error-free
//!   comparison (a string or typed model value against a composite holds no
//!   common value, yet `eq_tlc` raises an incomparable-value error).

use tlx_layout::Shape;
use tlx_value::Value;

/// Whether TLC compares (`equals`, or `compareTo` in a set membership test)
/// every value of shape `a` with every value of shape `b` without an error,
/// so that comparing their encodings is exact. Conservative: `Dyn` and
/// pairs of different kinds (except untyped model values, which compare
/// with anything) are not. TLC fails on two values of different kinds
/// (`V/*Value.equals`), on a typed model value (`x_1`) and a value that is
/// not a model value of its type (`V/ModelValue.java:183-249`), and
/// compares sets of one size, records with the same fields and tuples of
/// one length elementwise.
pub(super) fn shapes_comparable(a: &Shape, b: &Shape) -> bool {
    pair_comparable(a, b, false)
}

/// `shapes_comparable`, and — with `unequal` — the distinct function-like
/// kinds (`comparable_unequal_kinds`) that `tlx_value::order::eq_tlc` always
/// answers `Ok(false)` on without error: comparing them as encodings is still
/// exact, they answer `false`. Equality wants this (`typed_eq`): a record
/// against a tuple or a sequence is such a pair, and its absence from
/// `shapes_comparable` turned every comparison of a union of records and
/// tuples into `or(word equality, boxed equality)`, whose boxed half becomes a
/// host region. The other consumers of `shapes_comparable` decide whether an
/// operand may be *re-encoded* into another shape's encoding, where a pair
/// that is never equal but has no conversion is not the same permission, so
/// they keep the strict form.
///
/// This proves error-free comparison only; representation disjointness
/// (`no_common_value`) is strictly weaker and must never imply comparability.
pub(super) fn pair_comparable(a: &Shape, b: &Shape, unequal: bool) -> bool {
    use Shape as S;
    let untyped_mv = |x: &Value| matches!(x, Value::ModelValue(m) if m.model_value_type().is_none());
    let mv_only = |s: &Shape| match s {
        S::Never => true,
        S::Atom(u) => u.iter().all(untyped_mv),
        _ => false,
    };
    let atoms = |x: &Value, y: &Value| {
        x == y
            || untyped_mv(x)
            || untyped_mv(y)
            || match (x, y) {
                (Value::Str(_), Value::Str(_)) => true,
                (Value::ModelValue(m), Value::ModelValue(n)) => m.model_value_type() == n.model_value_type(),
                _ => false,
            }
    };
    match (a, b) {
        _ if mv_only(a) || mv_only(b) => true,
        (S::Union(arms), _) => arms.iter().all(|x| pair_comparable(x, b, unequal)),
        (_, S::Union(arms)) => arms.iter().all(|y| pair_comparable(a, y, unequal)),
        (S::Bool, S::Bool) | (S::Int { .. }, S::Int { .. }) => true,
        (S::Atom(u), S::Atom(v)) => u.iter().all(|x| v.iter().all(|y| atoms(x, y))),
        (S::Set { elem: x, .. }, S::Set { elem: y, .. }) | (S::Seq { elem: x, .. }, S::Seq { elem: y, .. }) => {
            pair_comparable(x, y, unequal)
        }
        (S::Record(fs), S::Record(gs)) => {
            fs.len() != gs.len()
                || fs.iter().zip(gs.iter()).any(|(f, g)| f.0 != g.0)
                || fs.iter().zip(gs.iter()).all(|(f, g)| pair_comparable(&f.1, &g.1, unequal))
        }
        (S::Tuple(xs), S::Tuple(ys)) => xs.len() != ys.len() || xs.iter().zip(ys.iter()).all(|(x, y)| pair_comparable(x, y, unequal)),
        (S::Tuple(xs), S::Seq { elem, .. }) | (S::Seq { elem, .. }, S::Tuple(xs)) => xs.iter().all(|x| pair_comparable(x, elem, unequal)),
        (S::Fcn { dom: d, range: r, .. }, S::Fcn { dom: e, range: s, .. }) if d == e => pair_comparable(r, s, unequal),
        (S::Map { key: k, range: r, .. }, S::Map { key: l, range: s, .. }) if pair_comparable(k, l, unequal) => {
            pair_comparable(r, s, unequal)
        }
        _ if unequal && comparable_unequal_kinds(a, b) => true,
        _ => match (shape_fcn_like(a), shape_fcn_like(b)) {
            (Some(x), Some(y)) => x.comparable_with(&y, |r, s| pair_comparable(r, s, unequal)),
            _ => false,
        },
    }
}

/// Distinct function-like kinds (`Record` against `Tuple` or `Seq`) whose
/// domain sizes are statically guaranteed to differ, so
/// `tlx_value::order::eq_tlc` always answers `Ok(false)` without inspecting
/// domain keys or raising an incomparable-value error (D-18/D-31).
fn comparable_unequal_kinds(a: &Shape, b: &Shape) -> bool {
    use Shape as S;
    match (a, b) {
        (S::Record(fs), S::Tuple(es)) | (S::Tuple(es), S::Record(fs)) => fs.len() != es.len(),
        (S::Record(fs), S::Seq { max_len, .. }) | (S::Seq { max_len, .. }, S::Record(fs)) => fs.len() > *max_len,
        _ => false,
    }
}

/// Distinct function-like kinds (`Record` against `Tuple` or `Seq`) that share
/// no common TLA+ value because at least one side is non-empty (so they cannot
/// both represent `<<>>`), even when their equal non-zero lengths raise a TLC
/// comparison error.
fn disjoint_record_seq(a: &Shape, b: &Shape) -> bool {
    use Shape as S;
    match (a, b) {
        (S::Record(fs), S::Tuple(es)) | (S::Tuple(es), S::Record(fs)) => !fs.is_empty() || !es.is_empty(),
        (S::Record(fs), S::Seq { .. }) | (S::Seq { .. }, S::Record(fs)) => !fs.is_empty(),
        _ => false,
    }
}

/// Coarse TLA+ value family: inhabitants of distinct families never compare
/// equal under `tlx_value::order::eq_tlc`, so no layout conversion between
/// them can succeed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ValueFamily {
    Bool,
    Int,
    Atom,
    Set,
    Fcn,
}

fn value_family(s: &Shape) -> Option<ValueFamily> {
    use Shape as S;
    Some(match s {
        S::Bool => ValueFamily::Bool,
        S::Int { .. } => ValueFamily::Int,
        S::Atom(_) => ValueFamily::Atom,
        S::Set { .. } => ValueFamily::Set,
        S::Fcn { .. } | S::Map { .. } | S::Record(_) | S::Tuple(_) | S::Seq { .. } => ValueFamily::Fcn,
        S::Never | S::Union(_) | S::Dyn | S::Ref(_) => return None,
    })
}

/// Shapes that hold no common TLA+ value: no inhabitant of `a` equals any
/// inhabitant of `b`, so any layout conversion between them is a layout miss
/// (`coerce_enc`), and an equality/lookup between them answers `false`/absent
/// *only* when error-free comparison (`pair_comparable` / `shapes_comparable`)
/// has been proved separately. On its own this says nothing about TLC
/// comparison errors. Conservative: `false` wherever one value could be in
/// both shapes (a tuple and a sequence, two records of one field set, two sets
/// of other element encodings) and for the two empty function values, which
/// TLC compares as equal whatever their kind.
pub(super) fn no_common_value(a: &Shape, b: &Shape) -> bool {
    use Shape as S;
    match (a, b) {
        (S::Union(arms), _) => arms.iter().all(|x| no_common_value(x, b)),
        (_, S::Union(arms)) => arms.iter().all(|y| no_common_value(a, y)),
        (S::Record(fs), S::Record(gs)) => fs.len() != gs.len() || fs.iter().zip(gs.iter()).any(|(f, g)| f.0 != g.0),
        (S::Tuple(xs), S::Tuple(ys)) => xs.len() != ys.len(),
        _ if disjoint_record_seq(a, b) => true,
        _ => matches!((value_family(a), value_family(b)), (Some(x), Some(y)) if x != y),
    }
}

/// Domain keys of a function-like value, as far as TLC's function
/// comparison needs them.
#[derive(Clone, Copy, PartialEq)]
enum FcnKeys {
    Int,
    Str,
    Other,
}

/// A function-like shape or value (tuple, sequence, function; not a
/// record) seen by TLC's function comparison: its possible domain sizes,
/// the kind of its domain elements and its range shapes or values.
struct FcnLike<R> {
    min: usize,
    max: usize,
    keys: FcnKeys,
    ranges: Vec<R>,
}

impl<R> FcnLike<R> {
    /// Whether TLC compares any two such values without an error
    /// (`V/FcnRcdValue.equals` and `compareTo`, which tuples reach through
    /// `toFcnRcd`): domains of different sizes are unequal without looking
    /// at them; for one size the domain elements are compared first (an
    /// integer with a string is an error), then the values. Empty domains
    /// compare nothing. Records are left out: `V/RecordValue.equals` fails
    /// on any function whose domain is not all strings, whatever its size.
    fn comparable_with<S>(&self, other: &FcnLike<S>, range: impl Fn(&R, &S) -> bool) -> bool {
        let overlap = self.min.max(other.min).max(1) <= self.max.min(other.max);
        !overlap
            || (self.keys == other.keys
                && self.keys != FcnKeys::Other
                && self.ranges.iter().all(|r| other.ranges.iter().all(|s| range(r, s))))
    }
}

fn keys_of_values<'a>(mut ks: impl Iterator<Item = &'a Value>) -> FcnKeys {
    let mut keys = None;
    let all = ks.all(|k| {
        let kind = match k {
            Value::Int(_) => FcnKeys::Int,
            Value::Str(_) => FcnKeys::Str,
            _ => return false,
        };
        *keys.get_or_insert(kind) == kind
    });
    match keys {
        Some(k) if all => k,
        _ => FcnKeys::Other,
    }
}

fn shape_fcn_like(s: &Shape) -> Option<FcnLike<&Shape>> {
    Some(match s {
        Shape::Tuple(es) => FcnLike { min: es.len(), max: es.len(), keys: FcnKeys::Int, ranges: es.iter().collect() },
        Shape::Seq { elem, max_len } => FcnLike { min: 0, max: *max_len, keys: FcnKeys::Int, ranges: vec![&**elem] },
        Shape::Fcn { dom, range, .. } => {
            FcnLike { min: dom.len(), max: dom.len(), keys: keys_of_values(dom.iter()), ranges: vec![&**range] }
        }
        Shape::Map { key, range, max_card, .. } => {
            let keys = match &**key {
                Shape::Int { .. } => FcnKeys::Int,
                Shape::Atom(u) => keys_of_values(u.iter()),
                _ => FcnKeys::Other,
            };
            let max = key.cardinality().and_then(|n| usize::try_from(n).ok()).map_or(*max_card, |n| n.min(*max_card));
            FcnLike { min: 0, max, keys, ranges: vec![&**range] }
        }
        _ => return None,
    })
}

fn value_fcn_like(v: &Value) -> Option<FcnLike<&Value>> {
    Some(match v {
        Value::Tuple(vs) => FcnLike { min: vs.len(), max: vs.len(), keys: FcnKeys::Int, ranges: vs.iter().collect() },
        Value::Fcn(ps, _) => FcnLike {
            min: ps.len(),
            max: ps.len(),
            keys: keys_of_values(ps.iter().map(|p| &p.0)),
            ranges: ps.iter().map(|p| &p.1).collect(),
        },
        _ => return None,
    })
}

/// Whether TLC compares every value of shape `s` with `v` without an error.
pub(super) fn comparable(s: &Shape, v: &Value) -> bool {
    let untyped_mv = |x: &Value| matches!(x, Value::ModelValue(m) if m.model_value_type().is_none());
    match (s, v) {
        _ if untyped_mv(v) => true,
        (Shape::Int { .. }, Value::Int(_)) | (Shape::Bool, Value::Bool(_)) => true,
        (Shape::Atom(_), Value::Str(_) | Value::ModelValue(_)) => shapes_comparable(s, &Shape::of(v)),
        (Shape::Atom(u), _) => u.iter().all(untyped_mv),
        (Shape::Set { elem, .. }, Value::Set(es)) => es.iter().all(|e| comparable(elem, e)),
        (Shape::Set { elem, .. }, Value::Interval(lo, hi)) => {
            tlx_value::ops::cardinality(v).is_ok() && (hi < lo || comparable(elem, &Value::Int(*lo)))
        }
        (Shape::Record(fs), Value::Record(vs)) => {
            fs.len() != vs.len()
                || fs.iter().zip(vs.iter()).any(|(f, x)| f.0 != x.0)
                || fs.iter().zip(vs.iter()).all(|(f, x)| comparable(&f.1, &x.1))
        }
        // Tuples of different lengths are unequal (no error).
        (Shape::Tuple(ss), Value::Tuple(vs)) => ss.len() != vs.len() || ss.iter().zip(vs.iter()).all(|(s, x)| comparable(s, x)),
        (Shape::Seq { elem, .. }, Value::Tuple(vs)) => vs.iter().all(|x| comparable(elem, x)),
        (Shape::Union(arms), _) => arms.iter().all(|a| comparable(a, v)),
        _ => match (shape_fcn_like(s), value_fcn_like(v)) {
            (Some(x), Some(y)) => x.comparable_with(&y, |r, x| comparable(r, x)),
            _ => false,
        },
    }
}

/// Whether TLC tests equality between every inhabitant of `s` and every
/// element of normalized set `elems` without an incomparable-value error.
pub(super) fn eq_comparable(s: &Shape, elems: &[Value]) -> bool {
    match s {
        Shape::Atom(u) => u.iter().all(|a| elems.iter().all(|e| tlx_value::order::eq_tlc(a, e).is_ok())),
        Shape::Union(arms) => arms.iter().all(|a| eq_comparable(a, elems)),
        _ => elems.iter().all(|e| comparable(s, e)),
    }
}

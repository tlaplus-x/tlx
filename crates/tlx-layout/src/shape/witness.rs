//! Witness schemas and value-to-shape representation fitting.

use std::borrow::Cow;

use tlx_value::{FcnDom, Value};

use super::Shape;

/// How a function shape (`Shape::Fcn` or `Shape::Map`) records TLC's
/// construction witness (`tlx_value::plan::Witness`).
///
/// - `Enumerated` and `Interval` are statically fixed: zero extra words and
///   canonical encoding (`encode(a) == encode(b)` iff `a == b`).
/// - `Dynamic` is chosen only when values with different witnesses share one
///   shape (for example `<<1, 2>>` and `[i \in {1, 2} |-> i]`, or `<<>>` and
///   `[x \in {} |-> ""]`): one trailing word records `0` for the structured /
///   canonical witness (`Tuple`, `Record`, or `Interval` for the domain) and
///   `1` for `Enumerated`. Semantic fingerprints, equality and symmetry orbit
///   comparisons ignore that trailing word.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FcnWitness {
    /// Every value is `Value::Fcn(_, FcnDom::Enumerated)`.
    Enumerated,
    /// Every value was built over an integer interval: `Value::Tuple` for
    /// empty / `1..n`, `Value::Fcn(_, FcnDom::Interval)` for `lo..hi` (`lo # 1`).
    Interval,
    /// Values with different witnesses share this shape; one trailing word
    /// records `0` (canonical `Tuple`/`Record`/`Interval`) or `1` (`Enumerated`).
    Dynamic,
}

impl FcnWitness {
    #[inline]
    pub fn from_dom(dom: FcnDom) -> Self {
        match dom {
            FcnDom::Enumerated => Self::Enumerated,
            FcnDom::Interval => Self::Interval,
        }
    }

    #[inline]
    pub fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else {
            Self::Dynamic
        }
    }

    #[inline]
    pub fn extra_words(self) -> usize {
        usize::from(self == Self::Dynamic)
    }

    #[inline]
    pub(crate) fn accepts_dom(self, dom: FcnDom) -> bool {
        self == Self::Dynamic || self == Self::from_dom(dom)
    }

    #[inline]
    pub(crate) fn accepts_map_value(self, v: &Value) -> bool {
        matches!(
            (self, v),
            (Self::Enumerated, Value::Fcn(_, FcnDom::Enumerated))
                | (Self::Interval, Value::Tuple(_) | Value::Fcn(_, FcnDom::Interval))
                | (Self::Dynamic, Value::Fcn(..) | Value::Tuple(_) | Value::Record(_))
        )
    }

    pub fn decode_fcn(self, pairs: Vec<(Value, Value)>, dyn_word: impl FnOnce() -> u64) -> Value {
        match self {
            Self::Enumerated => Value::fcn_with_dom(pairs, FcnDom::Enumerated),
            Self::Interval => Value::fcn_with_dom(pairs, FcnDom::Interval),
            Self::Dynamic if dyn_word() == 0 => Value::fcn_canonical_sorted(pairs),
            Self::Dynamic => Value::fcn_with_dom(pairs, FcnDom::Enumerated),
        }
    }

    pub fn decode_map(self, pairs: Vec<(Value, Value)>, dyn_word: impl FnOnce() -> u64) -> Value {
        match self {
            Self::Enumerated => Value::fcn_with_dom(pairs, FcnDom::Enumerated),
            Self::Interval => Value::fcn_over_interval_sorted(pairs),
            Self::Dynamic if dyn_word() == 0 => Value::fcn_canonical_sorted(pairs),
            Self::Dynamic => Value::fcn_with_dom(pairs, FcnDom::Enumerated),
        }
    }
}

/// How an integer set shape (`Shape::Set`) records TLC's `Value::Set` vs.
/// `Value::Interval` construction witness.
///
/// - `Enumerated` (every non-integer set and every enumerated integer set) and
///   `Interval` (integer intervals `a..b`) are statically fixed: zero extra
///   words and canonical encoding (`encode(a) == encode(b)` iff `a == b`).
/// - `Dynamic` is chosen only when `Value::Set` and `Value::Interval` values
///   share one integer set slot: one trailing word records `0` for `Value::Set`
///   and `1` for `Value::Interval`. Semantic fingerprints, equality and
///   symmetry orbit comparisons ignore that trailing word.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SetWitness {
    /// Every value is `Value::Set`.
    Enumerated,
    /// Every value is `Value::Interval` (empty `1..0` or contiguous `lo..hi`).
    Interval,
    /// Values of both `Value::Set` and `Value::Interval` share this shape;
    /// one trailing word records `0` (`Value::Set`) or `1` (`Value::Interval`).
    Dynamic,
}

impl SetWitness {
    /// Trailing tag word for `Value::Set` in a `SetWitness::Dynamic` encoding.
    pub const TAG_ENUMERATED: u64 = 0;
    /// Trailing tag word for `Value::Interval` in a `SetWitness::Dynamic` encoding.
    pub const TAG_INTERVAL: u64 = 1;

    /// Trailing tag word for a fixed (`Enumerated` or `Interval`) witness inside
    /// a `SetWitness::Dynamic` encoding (`None` for `Dynamic`).
    #[inline]
    pub const fn dynamic_tag(self) -> Option<u64> {
        match self {
            Self::Enumerated => Some(Self::TAG_ENUMERATED),
            Self::Interval => Some(Self::TAG_INTERVAL),
            Self::Dynamic => None,
        }
    }

    /// Decode a `SetWitness::Dynamic` trailing tag word into its fixed witness
    /// (`None` if out of range).
    #[inline]
    pub const fn from_dynamic_tag(tag: u64) -> Option<Self> {
        match tag {
            Self::TAG_ENUMERATED => Some(Self::Enumerated),
            Self::TAG_INTERVAL => Some(Self::Interval),
            _ => None,
        }
    }

    #[inline]
    pub fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else {
            Self::Dynamic
        }
    }

    #[inline]
    pub fn extra_words(self) -> usize {
        usize::from(self == Self::Dynamic)
    }

    #[inline]
    pub fn accepts(self, other: Self) -> bool {
        self == Self::Dynamic || self == other
    }

    #[inline]
    pub fn accepts_value(self, v: &Value) -> bool {
        matches!(
            (self, v),
            (Self::Enumerated, Value::Set(_))
                | (Self::Interval, Value::Interval(..))
                | (Self::Dynamic, Value::Set(_) | Value::Interval(..))
        )
    }

    pub fn decode_set(self, es: Vec<Value>, dyn_word: impl FnOnce() -> u64) -> Value {
        match self {
            Self::Enumerated => crate::layout::sorted_set(es),
            Self::Interval => interval_from_values(es),
            Self::Dynamic if dyn_word() == Self::TAG_ENUMERATED => crate::layout::sorted_set(es),
            Self::Dynamic => interval_from_values(es),
        }
    }
}

fn interval_from_values(mut es: Vec<Value>) -> Value {
    if es.is_empty() {
        return Value::Interval(1, 0);
    }
    if !es.windows(2).all(|w| w[0] < w[1]) {
        es.sort_unstable();
        es.dedup();
    }
    match (es.first(), es.last()) {
        (Some(Value::Int(lo)), Some(Value::Int(hi))) => Value::Interval(*lo, *hi),
        _ => panic!("decode: Interval witness on non-integer set"),
    }
}

/// `v` in the function representation of a shape that holds functions
/// (`to_fcn`: `Shape::Fcn`) or tuples / sequences / records: a function
/// built over an enumerated domain `1..n` or set of strings (a `Value::Fcn`,
/// see `tlx_value::FcnKind`) equals the `Tuple` / `Record` with the same
/// pairs, so it is encoded as one in a tuple, sequence or record shape, and
/// a `Tuple` / `Record` as such an `Fcn` in a function shape. (Decoding gives
/// the shape's representation.)
pub(crate) fn fit_repr(to_fcn: bool, v: Cow<'_, Value>) -> Cow<'_, Value> {
    match &*v {
        Value::Fcn(..) if !to_fcn => match v.fcn_canonical() {
            Some(c) => Cow::Owned(c),
            None => v,
        },
        Value::Tuple(_) | Value::Record(_) if to_fcn => Cow::Owned(v.into_owned().into_fcn_rcd()),
        _ => v,
    }
}

/// `fit_repr` for a value encoded in shape `s`.
pub(super) fn fit_shape<'a>(s: &Shape, v: Cow<'a, Value>) -> Cow<'a, Value> {
    match s {
        Shape::Fcn { .. } => fit_repr(true, v),
        Shape::Tuple(_) | Shape::Seq { .. } | Shape::Record(_) => fit_repr(false, v),
        _ => v,
    }
}

/// Normalize a lazy value (`None` if it cannot be normalized); non-lazy
/// values are returned as is.
pub(crate) fn force(v: &Value) -> Option<Cow<'_, Value>> {
    match v {
        Value::LazySet(_) | Value::LazyFcn(_) => {
            v.normalize().ok().filter(|n| !matches!(n, Value::LazySet(_) | Value::LazyFcn(_))).map(Cow::Owned)
        }
        _ => Some(Cow::Borrowed(v)),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_value::{FcnDom, LazySet, Sym, Value};

    use super::*;

    #[test]
    fn fcn_witness_join_accepts_and_decode() {
        assert_eq!(FcnWitness::from_dom(FcnDom::Enumerated), FcnWitness::Enumerated);
        assert_eq!(FcnWitness::from_dom(FcnDom::Interval), FcnWitness::Interval);
        assert_eq!(FcnWitness::Enumerated.join(FcnWitness::Enumerated), FcnWitness::Enumerated);
        assert_eq!(FcnWitness::Interval.join(FcnWitness::Interval), FcnWitness::Interval);
        assert_eq!(FcnWitness::Enumerated.join(FcnWitness::Interval), FcnWitness::Dynamic);
        assert_eq!(FcnWitness::Interval.join(FcnWitness::Enumerated), FcnWitness::Dynamic);
        assert_eq!(FcnWitness::Enumerated.extra_words(), 0);
        assert_eq!(FcnWitness::Interval.extra_words(), 0);
        assert_eq!(FcnWitness::Dynamic.extra_words(), 1);

        let enum_fcn = Value::fcn_with_dom(vec![(Value::Int(1), Value::Int(10))], FcnDom::Enumerated);
        let iv_fcn = Value::fcn_with_dom(vec![(Value::Int(0), Value::Int(10))], FcnDom::Interval);
        let tup = Value::tuple(vec![Value::Int(10)]);
        let rec = Value::record(vec![(Sym::new("a"), Value::Int(10))]);

        assert!(FcnWitness::Enumerated.accepts_dom(FcnDom::Enumerated));
        assert!(!FcnWitness::Enumerated.accepts_dom(FcnDom::Interval));
        assert!(FcnWitness::Dynamic.accepts_dom(FcnDom::Interval));

        assert!(FcnWitness::Enumerated.accepts_map_value(&enum_fcn));
        assert!(!FcnWitness::Enumerated.accepts_map_value(&tup));
        assert!(!FcnWitness::Enumerated.accepts_map_value(&rec));
        assert!(FcnWitness::Interval.accepts_map_value(&tup));
        assert!(FcnWitness::Interval.accepts_map_value(&iv_fcn));
        assert!(!FcnWitness::Interval.accepts_map_value(&enum_fcn));
        assert!(!FcnWitness::Interval.accepts_map_value(&rec));
        assert!(FcnWitness::Dynamic.accepts_map_value(&enum_fcn));
        assert!(FcnWitness::Dynamic.accepts_map_value(&tup));
        assert!(FcnWitness::Dynamic.accepts_map_value(&rec));

        // Equal payload (`1 |-> 10`) decodes to distinct witnesses under Dynamic tag 0 vs 1.
        let pairs = || vec![(Value::Int(1), Value::Int(10))];
        assert!(FcnWitness::Enumerated.decode_fcn(pairs(), || unreachable!()).exact_eq(&enum_fcn));
        assert!(FcnWitness::Dynamic.decode_fcn(pairs(), || 0).exact_eq(&tup));
        assert!(FcnWitness::Dynamic.decode_fcn(pairs(), || 1).exact_eq(&enum_fcn));
        assert!(FcnWitness::Interval.decode_map(pairs(), || unreachable!()).exact_eq(&tup));
        assert!(FcnWitness::Dynamic.decode_map(pairs(), || 0).exact_eq(&tup));
        assert!(FcnWitness::Dynamic.decode_map(pairs(), || 1).exact_eq(&enum_fcn));
    }

    #[test]
    fn set_witness_tags_join_and_decode() {
        assert_eq!(SetWitness::Enumerated.dynamic_tag(), Some(SetWitness::TAG_ENUMERATED));
        assert_eq!(SetWitness::Interval.dynamic_tag(), Some(SetWitness::TAG_INTERVAL));
        assert_eq!(SetWitness::Dynamic.dynamic_tag(), None);
        assert_eq!(SetWitness::from_dynamic_tag(SetWitness::TAG_ENUMERATED), Some(SetWitness::Enumerated));
        assert_eq!(SetWitness::from_dynamic_tag(SetWitness::TAG_INTERVAL), Some(SetWitness::Interval));
        assert_eq!(SetWitness::from_dynamic_tag(2), None);

        assert_eq!(SetWitness::Enumerated.join(SetWitness::Interval), SetWitness::Dynamic);
        assert_eq!(SetWitness::Interval.join(SetWitness::Interval), SetWitness::Interval);
        assert_eq!(SetWitness::Enumerated.extra_words(), 0);
        assert_eq!(SetWitness::Dynamic.extra_words(), 1);
        assert!(SetWitness::Dynamic.accepts(SetWitness::Enumerated));
        assert!(SetWitness::Dynamic.accepts(SetWitness::Interval));
        assert!(!SetWitness::Interval.accepts(SetWitness::Enumerated));

        let s = Value::Set(Arc::from([Value::Int(1), Value::Int(2)]));
        let iv = Value::Interval(1, 2);
        assert!(SetWitness::Enumerated.accepts_value(&s));
        assert!(!SetWitness::Enumerated.accepts_value(&iv));
        assert!(SetWitness::Interval.accepts_value(&iv));
        assert!(!SetWitness::Interval.accepts_value(&s));
        assert!(SetWitness::Dynamic.accepts_value(&s));
        assert!(SetWitness::Dynamic.accepts_value(&iv));

        // Equal payload decodes to exact witness for both empty and non-empty sets.
        let elems = || vec![Value::Int(2), Value::Int(1)];
        assert!(SetWitness::Dynamic.decode_set(elems(), || SetWitness::TAG_ENUMERATED).exact_eq(&s));
        assert!(SetWitness::Dynamic.decode_set(elems(), || SetWitness::TAG_INTERVAL).exact_eq(&iv));
        assert!(SetWitness::Dynamic.decode_set(vec![], || SetWitness::TAG_ENUMERATED).exact_eq(&Value::empty_set()));
        assert!(SetWitness::Dynamic.decode_set(vec![], || SetWitness::TAG_INTERVAL).exact_eq(&Value::Interval(1, 0)));
    }

    #[test]
    fn fit_repr_fit_shape_and_force() {
        let tup = Value::tuple(vec![Value::Int(7)]);
        let enum_tup = Value::fcn_with_dom(vec![(Value::Int(1), Value::Int(7))], FcnDom::Enumerated);
        let rec = Value::record(vec![(Sym::new("a"), Value::Int(7))]);
        let enum_rec = Value::fcn_with_dom(vec![(Value::str("a"), Value::Int(7))], FcnDom::Enumerated);
        let mv_fcn = Value::fcn_with_dom(vec![(Value::model_value("m"), Value::Int(7))], FcnDom::Enumerated);

        assert!(fit_repr(false, Cow::Borrowed(&enum_tup)).exact_eq(&tup));
        assert!(fit_repr(false, Cow::Borrowed(&enum_rec)).exact_eq(&rec));
        assert!(fit_repr(false, Cow::Borrowed(&mv_fcn)).exact_eq(&mv_fcn));
        assert!(matches!(&*fit_repr(true, Cow::Borrowed(&tup)), Value::Fcn(..)));
        assert!(matches!(&*fit_repr(true, Cow::Borrowed(&rec)), Value::Fcn(..)));

        let fcn_shape = Shape::of(&enum_tup);
        let tup_shape = Shape::of(&tup);
        assert!(matches!(&*fit_shape(&fcn_shape, Cow::Borrowed(&tup)), Value::Fcn(..)));
        assert!(fit_shape(&tup_shape, Cow::Borrowed(&enum_tup)).exact_eq(&tup));
        assert!(fit_shape(&Shape::Bool, Cow::Borrowed(&Value::TRUE)).exact_eq(&Value::TRUE));

        // Lazy finite set forces to a normalized value; infinite Nat returns None.
        let finite_lazy = Value::LazySet(Arc::new(LazySet::Subset(Value::Interval(1, 2))));
        assert!(matches!(force(&finite_lazy).as_deref(), Some(Value::Set(es)) if es.len() == 4));
        assert!(force(&Value::LazySet(Arc::new(LazySet::Nat))).is_none());
    }
}

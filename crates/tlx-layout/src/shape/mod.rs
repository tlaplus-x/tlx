//! Shapes: static descriptions of the set of values a variable (or
//! sub-value) can take, precise enough to give it a fixed-width encoding.

mod join;
mod query;
mod witness;

use std::sync::Arc;

use tlx_value::{Sym, Value};

pub use join::join_all;
pub use query::interval_cardinality;
pub use witness::{FcnWitness, SetWitness};

pub(crate) use query::{binom, is_contiguous_int_set, set_elems, set_len};
pub(crate) use witness::{fit_repr, force};

/// Universes up to this many elements are encoded as bitsets.
pub const MAX_BITSET_UNIVERSE: u64 = 4096;
/// Unions with more alternatives than this collapse to `Dyn`.
pub const MAX_UNION_ARMS: usize = 8;
/// Most tuple arms (of different lengths) kept apart in a union; more
/// become one `Seq`.
pub const MAX_TUPLE_ARMS: usize = 4;
/// Largest encoding of a dense `Map` (presence bitset and slots), in words.
pub const MAX_MAP_WORDS: usize = 4096;
/// Largest encoding of a sorted-entries `Map`, in words.
pub const MAX_SORTED_MAP_WORDS: usize = 1024;

#[derive(Clone, Debug)]
pub enum Shape {
    /// No value observed yet (bottom of the lattice).
    Never,
    Bool,
    /// Integers in `lo..=hi`.
    Int {
        lo: i64,
        hi: i64,
    },
    /// Atomic values (model values, strings) from a finite universe, sorted in
    /// TLC order (`Value::cmp`), without duplicates.
    Atom(Arc<[Value]>),
    /// Sets of `elem` with at most `max_card` elements, and construction
    /// witness `witness` (`Enumerated`, `Interval`, or `Dynamic` for integer
    /// sets; always `Enumerated` for non-integer sets).
    Set {
        elem: Box<Shape>,
        max_card: usize,
        witness: SetWitness,
    },
    /// Functions with the fixed finite domain `dom` (sorted, canonical),
    /// construction witness `witness` (`Enumerated`, `Interval`, or `Dynamic`),
    /// and optional per-position exact key variants `key_variants` when
    /// TLA+-equal domain keys with different construction representations
    /// (such as `<<0>>` and `[i \in {1} |-> 0]`) share one domain slot.
    Fcn {
        dom: Arc<[Value]>,
        range: Box<Shape>,
        witness: FcnWitness,
        /// Sorted by domain index `pos`; each entry lists `>= 2` exact key
        /// representations (sorted by `Value::exact_cmp`, deduplicated by
        /// `Value::exact_eq`), with `dom[pos]` equal to `variants[0]`.
        /// Empty in the common case (zero extra words).
        key_variants: Arc<[(usize, Arc<[Value]>)]>,
    },
    /// Functions whose domain varies over subsets of `key` (bags, functions on
    /// `0..n` with a variable `n`, sparse message maps, ...) with at most
    /// `max_card` entries:
    /// - when `key` has a compact finite universe in TLC order (`dense_map_dims`),
    ///   encoded as a presence bitset plus one `range` slot per key rank;
    /// - otherwise, encoded as a length word plus `max_card` entries sorted
    ///   lexicographically by canonical `key` words (`SortedMapDims`),
    ///   zero-padded past `len`.
    ///
    /// Followed by one trailing witness word when `witness == FcnWitness::Dynamic`.
    Map {
        key: Box<Shape>,
        range: Box<Shape>,
        max_card: usize,
        witness: FcnWitness,
    },
    /// Records with a fixed set of fields (sorted by `Sym` order).
    Record(Arc<[(Sym, Shape)]>),
    /// Tuples / functions on `1..n` with a fixed length `n` (one shape per position).
    Tuple(Arc<[Shape]>),
    /// Sequences of varying length up to `max_len`.
    Seq {
        elem: Box<Shape>,
        max_len: usize,
    },
    /// Alternatives of different kinds (e.g. records with different field
    /// sets); each arm has a distinct kind key (see `kind_key`).
    Union(Arc<[Shape]>),
    /// Anything: stored as an interned `Value` handle.
    Dyn,
    /// Any finite value: a handle into the run's value store
    /// (`crate::store`, `TLX_VALUE_STORE`). Layouts use it where shape
    /// inference chose `Dyn`; inference itself never produces it. All `Ref`
    /// shapes of a run share one store (and compare equal).
    Ref(crate::store::StoreRef),
}

impl PartialEq for Shape {
    fn eq(&self, other: &Shape) -> bool {
        match (self, other) {
            (Shape::Never, Shape::Never) | (Shape::Bool, Shape::Bool) | (Shape::Dyn, Shape::Dyn) => true,
            (Shape::Int { lo: l1, hi: h1 }, Shape::Int { lo: l2, hi: h2 }) => l1 == l2 && h1 == h2,
            (Shape::Atom(a), Shape::Atom(b)) => a == b,
            (Shape::Set { elem: e1, max_card: m1, witness: w1 }, Shape::Set { elem: e2, max_card: m2, witness: w2 }) => {
                m1 == m2 && w1 == w2 && e1 == e2
            }
            (
                Shape::Fcn { dom: d1, range: r1, witness: w1, key_variants: kv1 },
                Shape::Fcn { dom: d2, range: r2, witness: w2, key_variants: kv2 },
            ) => w1 == w2 && r1 == r2 && fcn_dom_exact_eq(d1, kv1, d2, kv2),
            (
                Shape::Map { key: k1, range: r1, max_card: m1, witness: w1 },
                Shape::Map { key: k2, range: r2, max_card: m2, witness: w2 },
            ) => m1 == m2 && w1 == w2 && k1 == k2 && r1 == r2,
            (Shape::Record(a), Shape::Record(b)) => a == b,
            (Shape::Tuple(a), Shape::Tuple(b)) | (Shape::Union(a), Shape::Union(b)) => a == b,
            (Shape::Seq { elem: e1, max_len: m1 }, Shape::Seq { elem: e2, max_len: m2 }) => m1 == m2 && e1 == e2,
            (Shape::Ref(a), Shape::Ref(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Shape {}

impl std::hash::Hash for Shape {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Shape::Never | Shape::Bool | Shape::Dyn => {}
            Shape::Int { lo, hi } => {
                lo.hash(state);
                hi.hash(state);
            }
            Shape::Atom(u) => u.hash(state),
            Shape::Set { elem, max_card, witness } => {
                elem.hash(state);
                max_card.hash(state);
                witness.hash(state);
            }
            Shape::Fcn { dom, range, witness, key_variants } => {
                dom.len().hash(state);
                for d in dom.iter() {
                    d.exact_hash(state);
                }
                range.hash(state);
                witness.hash(state);
                key_variants.len().hash(state);
                for (pos, vs) in key_variants.iter() {
                    pos.hash(state);
                    vs.len().hash(state);
                    for v in vs.iter() {
                        v.exact_hash(state);
                    }
                }
            }
            Shape::Map { key, range, max_card, witness } => {
                key.hash(state);
                range.hash(state);
                max_card.hash(state);
                witness.hash(state);
            }
            Shape::Record(fs) => fs.hash(state),
            Shape::Tuple(es) | Shape::Union(es) => es.hash(state),
            Shape::Seq { elem, max_len } => {
                elem.hash(state);
                max_len.hash(state);
            }
            Shape::Ref(s) => s.hash(state),
        }
    }
}

/// Discriminates union arms: two shapes with the same key are joined into
/// one arm, different keys become separate arms.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum KindKey {
    Bool,
    Int,
    Atom,
    Set,
    Fcn(Arc<[Value]>),
    Map,
    /// Field count first, then names: records sort like TLC compares them
    /// (so a union of record arms is in TLC order).
    Record(usize, Vec<Sym>),
    Tuple(usize),
    Seq,
}

impl Shape {
    /// The most precise shape of a single (normalized) value.
    pub fn of(v: &Value) -> Shape {
        match v {
            Value::Bool(_) => Shape::Bool,
            Value::Int(n) => Shape::Int { lo: *n, hi: *n },
            Value::Str(_) | Value::ModelValue(_) => Shape::Atom(Arc::from(vec![v.clone()])),
            Value::Set(es) => set_shape(join_all(es.iter().map(Shape::of)), es.len()),
            Value::Interval(lo, hi) => interval_shape(*lo, *hi),
            Value::Tuple(es) => Shape::Tuple(es.iter().map(Shape::of).collect()),
            Value::Record(fs) => Shape::Record(fs.iter().map(|(k, x)| (*k, Shape::of(x))).collect()),
            Value::Fcn(ps, dom_kind) => {
                if ps.iter().any(|(k, _)| !tlx_value::order::self_comparison_is_inert(k)) {
                    Shape::Dyn
                } else {
                    Shape::Fcn {
                        dom: ps.iter().map(|p| p.0.clone()).collect(),
                        range: Box::new(join_all(ps.iter().map(|p| Shape::of(&p.1)))),
                        witness: FcnWitness::from_dom(*dom_kind),
                        key_variants: Arc::from([]),
                    }
                }
            }
            Value::LazySet(_) | Value::LazyFcn(_) => match force(v) {
                Some(n) => Shape::of(&n),
                None => Shape::Dyn,
            },
        }
    }

    /// Whether this shape or any nested shape carries non-canonical witness
    /// state that must be canonicalized before hashing (`Shape::Dyn`,
    /// `SetWitness::Dynamic`, `FcnWitness::Dynamic`, or non-empty `key_variants`).
    pub fn has_dynamic_witness(&self) -> bool {
        let mut found = match self {
            Shape::Dyn => true,
            Shape::Set { witness, .. } => *witness == SetWitness::Dynamic,
            Shape::Fcn { witness, key_variants, .. } => *witness == FcnWitness::Dynamic || !key_variants.is_empty(),
            Shape::Map { witness, .. } => *witness == FcnWitness::Dynamic,
            _ => false,
        };
        if !found {
            self.for_each_child(|c| found |= c.has_dynamic_witness());
        }
        found
    }

    /// Scalars (`Int`, `Atom`, `Bool`): encoded in one word, equal to their
    /// rank (see `layout`).
    pub fn is_scalar(&self) -> bool {
        matches!(self, Shape::Int { .. } | Shape::Atom(_) | Shape::Bool)
    }

    /// Call `f` on each directly nested shape, in order: the element of a
    /// set or sequence, the range of a function, the key then the range of
    /// a map, the fields of a record, the components of a tuple, the arms
    /// of a union.
    pub fn for_each_child(&self, mut f: impl FnMut(&Shape)) {
        match self {
            Shape::Set { elem, .. } | Shape::Seq { elem, .. } => f(elem),
            Shape::Fcn { range, .. } => f(range),
            Shape::Map { key, range, .. } => {
                f(key);
                f(range);
            }
            Shape::Record(fs) => fs.iter().for_each(|(_, x)| f(x)),
            Shape::Tuple(es) | Shape::Union(es) => es.iter().for_each(f),
            Shape::Never | Shape::Bool | Shape::Int { .. } | Shape::Atom(_) | Shape::Dyn | Shape::Ref(_) => {}
        }
    }

    pub fn kind_key(&self) -> Option<KindKey> {
        Some(match self {
            Shape::Bool => KindKey::Bool,
            Shape::Int { .. } => KindKey::Int,
            Shape::Atom(_) => KindKey::Atom,
            Shape::Set { .. } => KindKey::Set,
            Shape::Fcn { dom, .. } => KindKey::Fcn(dom.clone()),
            Shape::Map { .. } => KindKey::Map,
            Shape::Record(fs) => KindKey::Record(fs.len(), fs.iter().map(|f| f.0).collect()),
            Shape::Tuple(es) => KindKey::Tuple(es.len()),
            Shape::Seq { .. } => KindKey::Seq,
            Shape::Never | Shape::Union(_) | Shape::Dyn | Shape::Ref(_) => return None,
        })
    }
}

/// Shape of a single `Value::Interval(lo, hi)`, capped at `MAX_BITSET_UNIVERSE`
/// elements so giant intervals stay `Shape::Dyn` rather than allocating huge
/// bitsets (`CODE-15`).
pub fn interval_shape(lo: i64, hi: i64) -> Shape {
    if hi < lo {
        return Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: SetWitness::Interval };
    }
    let span = (hi as i128) - (lo as i128) + 1;
    if span <= MAX_BITSET_UNIVERSE as i128 {
        Shape::Set { elem: Box::new(Shape::Int { lo, hi }), max_card: span as usize, witness: SetWitness::Interval }
    } else {
        Shape::Dyn
    }
}

/// `Set { elem, max_card, witness: Enumerated }` when elements have canonical
/// encodings (or are `Shape::Dyn`, whose compiled set ops already stay boxed),
/// else `Dyn` (a dynamic-witness element cannot be deduplicated by raw encoded
/// words).
pub fn set_shape(elem: Shape, max_card: usize) -> Shape {
    set_shape_with_witness(elem, max_card, SetWitness::Enumerated)
}

/// `Set { elem, max_card, witness }` when elements have canonical encodings and
/// any non-`Enumerated` witness accompanies an integer (or `Never`) element
/// shape, else `Dyn`.
pub fn set_shape_with_witness(elem: Shape, max_card: usize, witness: SetWitness) -> Shape {
    if elem != Shape::Dyn && elem.has_dynamic_witness() {
        crate::decisions::note(|| "Dyn: set elements carry dynamic witnesses".to_string());
        return Shape::Dyn;
    }
    if witness != SetWitness::Enumerated && !matches!(elem, Shape::Never | Shape::Int { .. }) {
        crate::decisions::note(|| "Dyn: non-integer set cannot carry interval witness".to_string());
        return Shape::Dyn;
    }
    Shape::Set { elem: Box::new(elem), max_card, witness }
}

/// Keys whose rank order is TLC's value order (so a dense map's domain is
/// enumerated like TLC's). (`order_safe` in tlx-compile's lowering also
/// accepts unions of tuples, which TLC orders by length first; dense map keys
/// do not, which keeps the choice of dense map shapes as it is.)
pub(crate) fn map_key_ok(s: &Shape) -> bool {
    match s {
        _ if s.is_scalar() => true,
        Shape::Record(fs) => fs.iter().all(|(_, f)| map_key_ok(f)),
        Shape::Tuple(es) => es.iter().all(map_key_ok),
        Shape::Union(arms) => arms.iter().all(|a| matches!(a, Shape::Record(_)) && map_key_ok(a)),
        _ => false,
    }
}

/// Keys accepted by a bounded sorted `Shape::Map`: any non-`Never` shape
/// without `Dyn`, `Ref`, or dynamic witnesses, and without heterogeneous
/// top-level unions (so keys do not mix incomparable TLA+ kinds such as `Int`
/// and `Str`, preserving `Map` witness canonicality).
fn sorted_map_key_ok(s: &Shape) -> bool {
    let shape_ok = match s {
        Shape::Never | Shape::Dyn | Shape::Ref(_) => false,
        Shape::Union(arms) => {
            !arms.is_empty() && (arms.iter().all(|a| matches!(a, Shape::Record(_))) || arms.iter().all(|a| matches!(a, Shape::Tuple(_))))
        }
        _ => true,
    };
    shape_ok && !s.has_dynamic_witness() && !crate::layout::has_ref(s)
}

/// `Map { key, range, max_card, witness }` if it has a compact encoding
/// (dense bitset+slots when `dense_map_dims` fits, else bounded sorted
/// key-value entries within `MAX_SORTED_MAP_WORDS`), else `Dyn`.
pub fn map_shape(key: Shape, range: Shape, max_card: usize, witness: FcnWitness) -> Shape {
    use crate::decisions::{note, summary};
    if range == Shape::Dyn || crate::layout::has_ref(&range) {
        note(|| format!("Dyn: function values are Dyn (keys {})", summary(&key)));
        return Shape::Dyn;
    }
    if crate::layout::dense_map_dims(&key, &range, witness).is_some() {
        return Shape::Map { key: Box::new(key), range: Box::new(range), max_card, witness };
    }
    if range == Shape::Never || !sorted_map_key_ok(&key) {
        note(|| {
            if key.has_dynamic_witness() {
                format!("Dyn: function keys {} carry dynamic witnesses", summary(&key))
            } else {
                format!("Dyn: function keys {} have no bounded sorted encoding", summary(&key))
            }
        });
        return Shape::Dyn;
    }
    let kw = crate::layout::words(&key);
    if kw == 0 {
        note(|| format!("Dyn: function keys {} have zero-width encoding", summary(&key)));
        return Shape::Dyn;
    }
    let rw = crate::layout::words(&range);
    let w = crate::layout::SortedMapDims::new(max_card, kw, rw).words().saturating_add(witness.extra_words());
    if w > MAX_SORTED_MAP_WORDS {
        note(|| {
            format!(
                "Dyn: sorted map of up to {max_card} {} keys to {} needs {w} words, more than {MAX_SORTED_MAP_WORDS}",
                summary(&key),
                summary(&range)
            )
        });
        return Shape::Dyn;
    }
    Shape::Map { key: Box::new(key), range: Box::new(range), max_card, witness }
}

/// Elementwise exact equality of two value slices (`Value::exact_eq`).
#[inline]
pub fn values_exact_eq(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.exact_eq(y))
}

/// Representation-exact equality of two `Shape::Fcn` `(dom, key_variants)` pairs.
pub fn fcn_dom_exact_eq(d1: &[Value], kv1: &[(usize, Arc<[Value]>)], d2: &[Value], kv2: &[(usize, Arc<[Value]>)]) -> bool {
    values_exact_eq(d1, d2)
        && kv1.len() == kv2.len()
        && kv1.iter().zip(kv2.iter()).all(|((p1, v1), (p2, v2))| p1 == p2 && values_exact_eq(v1, v2))
}

/// Whether every domain key in `dom` is inert under structural comparison and
/// hashing (`Shape::Fcn` invariant: non-inert/lazy keys must stay `Shape::Dyn`
/// so shape equality, hashing, and fitting never force them during setup).
pub fn fcn_dom_inert(dom: &[Value]) -> bool {
    dom.iter().all(tlx_value::order::self_comparison_is_inert)
}

/// Match `keys` against `(dom, key_variants)` by `Value::exact_eq`, invoking
/// `on_variant(kv_slot, variant_idx)` for each dynamic key-variant position.
pub fn match_fcn_keys_exact<'a>(
    mut keys: impl ExactSizeIterator<Item = &'a Value>,
    dom: &[Value],
    key_variants: &[(usize, Arc<[Value]>)],
    mut on_variant: impl FnMut(usize, usize),
) -> bool {
    if keys.len() != dom.len() {
        return false;
    }
    if key_variants.is_empty() {
        return keys.zip(dom.iter()).all(|(k, d)| tlx_value::order::self_comparison_is_inert(k) && k.exact_eq(d));
    }
    let mut kv_slot = 0usize;
    for (pos, d) in dom.iter().enumerate() {
        let k = keys.next().unwrap();
        if !tlx_value::order::self_comparison_is_inert(k) {
            return false;
        }
        if let Some((kv_pos, variants)) = key_variants.get(kv_slot) {
            if *kv_pos == pos {
                let Some(idx) = variants.iter().position(|v| k.exact_eq(v)) else {
                    return false;
                };
                on_variant(kv_slot, idx);
                kv_slot += 1;
                continue;
            }
        }
        if !k.exact_eq(d) {
            return false;
        }
    }
    true
}

/// Key at domain position `pos`, advancing `kv_slot` and selecting from
/// `variants` via `pick_variant(kv_slot, variants)` when `pos` has variants.
pub fn fcn_key_at<'a>(
    dom: &'a [Value],
    key_variants: &'a [(usize, Arc<[Value]>)],
    kv_slot: &mut usize,
    pos: usize,
    pick_variant: impl FnOnce(usize, &'a [Value]) -> usize,
) -> &'a Value {
    if let Some((kv_pos, variants)) = key_variants.get(*kv_slot) {
        if *kv_pos == pos {
            let slot = *kv_slot;
            *kv_slot += 1;
            return &variants[pick_variant(slot, variants)];
        }
    }
    &dom[pos]
}

/// Whether function pairs `ps` match `dom` and `key_variants` by exact
/// representation (`Value::exact_eq`).
pub fn fcn_dom_matches_exact(ps: &[(Value, Value)], dom: &[Value], key_variants: &[(usize, Arc<[Value]>)]) -> bool {
    match_fcn_keys_exact(ps.iter().map(|(k, _)| k), dom, key_variants, |_, _| {})
}

/// Whether `dom` is the tuple domain `1..=len` (empty when `len == 0`).
#[inline]
pub fn fcn_dom_matches_tuple(dom: &[Value], len: usize) -> bool {
    dom.len() == len && dom.iter().enumerate().all(|(i, d)| *d == Value::Int(i as i64 + 1))
}

/// Whether `dom` is the record domain of fields `fs` (in `Sym` order).
#[inline]
pub fn fcn_dom_matches_record<T>(dom: &[Value], fs: &[(Sym, T)]) -> bool {
    dom.len() == fs.len() && dom.iter().zip(fs.iter()).all(|(d, (k, _))| *d == Value::Str(*k))
}

/// Whether two field lists have the same names in the same order.
#[inline]
pub(crate) fn same_field_names<A, B>(a: &[(Sym, A)], b: &[(Sym, B)]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.0 == y.0)
}

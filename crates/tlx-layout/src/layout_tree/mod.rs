//! Precomputed layout trees: a `Shape` compiled once into a `LayoutNode`
//! that caches word sizes and offsets, cardinalities, bitset universes,
//! ranking tables, and union arm offsets.
//!
//! `LayoutNode` is the single implementation owner of canonical encoding,
//! decoding, validation, and finite ranking/unranking (see the module docs
//! of `layout` for the representation); the free functions in `layout`
//! delegate directly to `LayoutNode::new(s)`. Precomputed nodes are used on
//! the host's hot paths (interpreter fallbacks, VIEW, paranoid checks,
//! trace printing, re-encoding).

use std::borrow::Cow;
use std::sync::{Arc, OnceLock};

mod order;
mod static_order;
mod transcode;

pub use static_order::{atom_all_comparable, cmp_static_union_arms_shape, union_arm_tlc_ranks};
pub use transcode::{transcode, transcode_unchecked, LayoutTranscoder, NodeTranscoder};

use crate::dynval;
use crate::layout::{
    dense_map_dims, same_domain, sort_word_entries, sorted_set, FieldLayout, FieldLoc, MapDims, Miss, SlotLayout, SortedMapDims,
};
use crate::shape::{
    binom, fcn_dom_exact_eq, fcn_dom_matches_exact, fcn_dom_matches_record, fcn_dom_matches_tuple, fcn_key_at, fit_repr, force,
    match_fcn_keys_exact, set_elems, set_len, FcnWitness, Shape, MAX_BITSET_UNIVERSE,
};
use tlx_value::{FcnDom, Sym, Value};

/// A shape with its layout facts precomputed.
#[derive(Clone, Debug)]
pub struct LayoutNode {
    /// Number of words of the encoding (`layout::words`).
    words: usize,
    /// `Shape::cardinality`.
    card: Option<u64>,
    /// Whether this node or any child carries a trailing dynamic witness word.
    has_dynamic_witness: bool,
    /// Precomputed TLC-order and handle-presence facts (`order.rs`).
    order: order::OrderFacts,
    kind: Kind,
    /// All values of a compound shape with a bitset universe, by rank
    /// (built on first use by `universe_value`).
    values: OnceLock<Box<[Value]>>,
}

/// Nodes are equal iff their shapes are (everything else is derived).
impl PartialEq for LayoutNode {
    fn eq(&self, other: &LayoutNode) -> bool {
        self.kind == other.kind
    }
}

impl Eq for LayoutNode {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum MapLayout {
    Dense { universe: u64, dims: MapDims },
    Sorted { dims: SortedMapDims },
}

#[derive(Clone, Debug)]
enum Kind {
    Never,
    Bool,
    Int {
        lo: i64,
        hi: i64,
    },
    Atom(Arc<[Value]>),
    Set {
        elem: Box<LayoutNode>,
        max_card: usize,
        /// Element universe size if encoded as a bitset.
        bitset: Option<u64>,
        rank: SetRank,
    },
    Fcn {
        dom: Arc<[Value]>,
        range: Box<LayoutNode>,
        slot: SlotLayout,
        witness: FcnWitness,
        key_variants: Arc<[(usize, Arc<[Value]>)]>,
    },
    Map {
        key: Box<LayoutNode>,
        range: Box<LayoutNode>,
        max_card: usize,
        layout: MapLayout,
        witness: FcnWitness,
    },
    /// Fields with the storage location of each, plus bitmasks for packed words.
    Record {
        fields: Box<[(Sym, LayoutNode, FieldLoc)]>,
        bit_words: Box<[(usize, u64)]>,
    },
    /// Positions with the storage location of each, plus bitmasks for packed words.
    Tuple {
        elems: Box<[(LayoutNode, FieldLoc)]>,
        bit_words: Box<[(usize, u64)]>,
    },
    Seq {
        elem: Box<LayoutNode>,
        max_len: usize,
        slot: SlotLayout,
        /// `shorter[l]` = number of sequences shorter than `l` (for
        /// `l <= max_len`; only if the shape has a finite cardinality).
        shorter: Option<Box<[u64]>>,
    },
    Union {
        arms: Box<[LayoutNode]>,
        /// `base[i]` = sum of the cardinalities of the arms before `i` (only
        /// if the shape has a finite cardinality).
        base: Option<Box<[u64]>>,
    },
    Dyn,
    Ref(crate::store::StoreRef),
}

impl PartialEq for Kind {
    fn eq(&self, other: &Kind) -> bool {
        match (self, other) {
            (Kind::Never, Kind::Never) | (Kind::Bool, Kind::Bool) | (Kind::Dyn, Kind::Dyn) => true,
            (Kind::Int { lo: l1, hi: h1 }, Kind::Int { lo: l2, hi: h2 }) => l1 == l2 && h1 == h2,
            (Kind::Atom(a), Kind::Atom(b)) => a == b,
            (Kind::Set { elem: e1, max_card: m1, bitset: b1, rank: r1 }, Kind::Set { elem: e2, max_card: m2, bitset: b2, rank: r2 }) => {
                m1 == m2 && b1 == b2 && r1 == r2 && e1 == e2
            }
            (
                Kind::Fcn { dom: d1, range: r1, witness: w1, key_variants: kv1, .. },
                Kind::Fcn { dom: d2, range: r2, witness: w2, key_variants: kv2, .. },
            ) => w1 == w2 && r1 == r2 && fcn_dom_exact_eq(d1, kv1, d2, kv2),
            (
                Kind::Map { key: k1, range: r1, max_card: m1, layout: l1, witness: w1 },
                Kind::Map { key: k2, range: r2, max_card: m2, layout: l2, witness: w2 },
            ) => m1 == m2 && l1 == l2 && w1 == w2 && k1 == k2 && r1 == r2,
            (Kind::Record { fields: a, .. }, Kind::Record { fields: b, .. }) => a == b,
            (Kind::Tuple { elems: a, .. }, Kind::Tuple { elems: b, .. }) => a == b,
            (Kind::Seq { elem: e1, max_len: m1, shorter: s1, .. }, Kind::Seq { elem: e2, max_len: m2, shorter: s2, .. }) => {
                m1 == m2 && s1 == s2 && e1 == e2
            }
            (Kind::Union { arms: a1, base: b1 }, Kind::Union { arms: a2, base: b2 }) => b1 == b2 && a1 == a2,
            (Kind::Ref(a), Kind::Ref(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Kind {}

/// How sets are ranked (see `layout::rank`).
#[derive(Clone, Debug, PartialEq, Eq)]
enum SetRank {
    /// The shape has no finite cardinality.
    None,
    /// Every subset is admitted: the bitmask of the element ranks.
    Mask,
    /// By size, then by the combinatorial number system:
    /// `by_size[k]` = number of subsets with fewer than `k` elements.
    Comb { n: u64, by_size: Box<[u64]> },
}

impl LayoutNode {
    pub fn new(s: &Shape) -> LayoutNode {
        Self::new_impl::<true>(s)
    }

    /// Build a `LayoutNode` for one-shot codec/rank/unrank calls (`layout::*`)
    /// without computing `OrderFacts` (avoids scanning atom universes and
    /// function domains when ordering queries are never called).
    pub(crate) fn new_codec(s: &Shape) -> LayoutNode {
        Self::new_impl::<false>(s)
    }

    fn new_impl<const WITH_ORDER: bool>(s: &Shape) -> LayoutNode {
        let card = s.cardinality();
        let has_dynamic_witness = s.has_dynamic_witness();
        let (words, kind) = match s {
            Shape::Never => (0, Kind::Never),
            Shape::Bool => (1, Kind::Bool),
            Shape::Int { lo, hi } => (1, Kind::Int { lo: *lo, hi: *hi }),
            Shape::Atom(u) => (1, Kind::Atom(u.clone())),
            Shape::Dyn => (1, Kind::Dyn),
            Shape::Ref(store) => (1, Kind::Ref(store.clone())),
            Shape::Set { elem, max_card } => {
                let elem = Box::new(LayoutNode::new_impl::<WITH_ORDER>(elem));
                let bitset = elem.card.filter(|&n| n <= MAX_BITSET_UNIVERSE);
                let words = match bitset {
                    Some(n) => n.div_ceil(64) as usize,
                    None => 1usize.saturating_add(max_card.saturating_mul(elem.words)),
                };
                let rank = match (card, elem.card) {
                    (Some(_), Some(n)) if *max_card as u64 >= n => SetRank::Mask,
                    (Some(_), Some(n)) => SetRank::Comb {
                        n,
                        by_size: (0..=*max_card as u64)
                            .scan(0u64, |acc, k| {
                                let r = *acc;
                                *acc = acc.wrapping_add(binom(n, k).unwrap_or(0));
                                Some(r)
                            })
                            .collect(),
                    },
                    _ => SetRank::None,
                };
                (words, Kind::Set { elem, max_card: *max_card, bitset, rank })
            }
            Shape::Fcn { dom, range: range_shape, witness, key_variants } => {
                let slot = SlotLayout::of(range_shape);
                let range = Box::new(LayoutNode::new_impl::<WITH_ORDER>(range_shape));
                (
                    slot.array_words(dom.len()) + witness.extra_words() + key_variants.len(),
                    Kind::Fcn { dom: dom.clone(), range, slot, witness: *witness, key_variants: key_variants.clone() },
                )
            }
            Shape::Map { key: key_shape, range: range_shape, max_card, witness } => {
                let key = Box::new(LayoutNode::new_impl::<WITH_ORDER>(key_shape));
                let range = Box::new(LayoutNode::new_impl::<WITH_ORDER>(range_shape));
                match dense_map_dims(key_shape, range_shape, *witness) {
                    Some(dims) => {
                        let universe = dims.universe as u64;
                        (
                            dims.words() + witness.extra_words(),
                            Kind::Map { key, range, max_card: *max_card, layout: MapLayout::Dense { universe, dims }, witness: *witness },
                        )
                    }
                    None => {
                        let dims = SortedMapDims::new(*max_card, key.words, range.words);
                        (
                            dims.words() + witness.extra_words(),
                            Kind::Map { key, range, max_card: *max_card, layout: MapLayout::Sorted { dims }, witness: *witness },
                        )
                    }
                }
            }
            Shape::Record(fs) => {
                let fl = FieldLayout::of_shapes(fs.iter().map(|(_, f)| f));
                let fields: Box<[_]> =
                    fs.iter().zip(fl.locs.iter()).map(|((k, f), &loc)| (*k, LayoutNode::new_impl::<WITH_ORDER>(f), loc)).collect();
                (fl.words, Kind::Record { fields, bit_words: fl.bit_words })
            }
            Shape::Tuple(es) => {
                let fl = FieldLayout::of_shapes(es.iter());
                let elems: Box<[_]> = es.iter().zip(fl.locs.iter()).map(|(e, &loc)| (LayoutNode::new_impl::<WITH_ORDER>(e), loc)).collect();
                (fl.words, Kind::Tuple { elems, bit_words: fl.bit_words })
            }
            Shape::Seq { elem: elem_shape, max_len } => {
                let slot = SlotLayout::of(elem_shape);
                let elem = Box::new(LayoutNode::new_impl::<WITH_ORDER>(elem_shape));
                let shorter = card.map(|_| {
                    let c = elem.card.unwrap();
                    let mut acc = 0u64;
                    (0..=*max_len)
                        .map(|l| {
                            let r = acc;
                            if l < *max_len {
                                acc = acc.wrapping_add(c.wrapping_pow(l as u32));
                            }
                            r
                        })
                        .collect()
                });
                (1usize.saturating_add(slot.array_words(*max_len)), Kind::Seq { elem, max_len: *max_len, slot, shorter })
            }
            Shape::Union(arms) => {
                let arms: Box<[LayoutNode]> = arms.iter().map(LayoutNode::new_impl::<WITH_ORDER>).collect();
                let words = 1 + arms.iter().map(|a| a.words).max().unwrap_or(0);
                let base = card.map(|_| {
                    let mut acc = 0u64;
                    arms.iter()
                        .map(|a| {
                            let r = acc;
                            acc += a.card.unwrap();
                            r
                        })
                        .collect()
                });
                (words, Kind::Union { arms, base })
            }
        };
        let order = if WITH_ORDER {
            order::OrderFacts::of(&kind, card)
        } else {
            order::OrderFacts {
                raw_word_order: false,
                rank_in_tlc_order: false,
                orbit_cmp_safe: false,
                orbit_cmp_safe_modulo_ref: false,
                has_dyn: false,
                has_ref: false,
            }
        };
        LayoutNode { words, card, has_dynamic_witness, order, kind, values: OnceLock::new() }
    }

    /// Whether this node or any child carries a trailing dynamic witness word.
    #[inline]
    pub fn has_dynamic_witness(&self) -> bool {
        self.has_dynamic_witness
    }

    /// Zero every trailing dynamic function-domain witness word in `words`
    /// and canonicalize `Dyn` handles so semantically equal encodings agree
    /// bit-for-bit.
    pub fn canonicalize_words(&self, words: &mut [u64]) {
        self.canonicalize_words_impl::<true>(words);
    }

    /// Zero every trailing dynamic function-domain witness / `key_variants`
    /// word and re-sort sorted sets without touching `Dyn` slots (used after
    /// `FactorPlan::apply_orbit_unchecked`, which already replaces `Dyn` slots
    /// with deterministic value digests).
    pub fn canonicalize_orbit_words(&self, words: &mut [u64]) {
        self.canonicalize_words_impl::<false>(words);
    }

    fn canonicalize_words_impl<const CANON_DYN: bool>(&self, words: &mut [u64]) {
        if !self.has_dynamic_witness {
            return;
        }
        match &self.kind {
            Kind::Fcn { dom, range, slot, witness, key_variants } => {
                if range.has_dynamic_witness {
                    if let SlotLayout::Words(rw) = *slot {
                        for i in 0..dom.len() {
                            range.canonicalize_words_impl::<CANON_DYN>(&mut words[i * rw..]);
                        }
                    }
                }
                let base = slot.array_words(dom.len());
                let extra = witness.extra_words() + key_variants.len();
                words[base..base + extra].fill(0);
            }
            Kind::Map { key, range, layout, witness, .. } => match layout {
                MapLayout::Dense { universe, dims } => {
                    if range.has_dynamic_witness {
                        if let SlotLayout::Words(rw) = dims.slot {
                            for r in 0..*universe as usize {
                                if words[r / 64] >> (r % 64) & 1 != 0 {
                                    range.canonicalize_words_impl::<CANON_DYN>(&mut words[dims.bitset_words + r * rw..]);
                                }
                            }
                        }
                    }
                    if *witness == FcnWitness::Dynamic {
                        words[dims.words()] = 0;
                    }
                }
                MapLayout::Sorted { dims } => {
                    let len = words[0] as usize;
                    let ew = dims.entry_words();
                    let kw = dims.key_words;
                    if key.has_dynamic_witness || range.has_dynamic_witness {
                        for i in 0..len {
                            if key.has_dynamic_witness {
                                key.canonicalize_words_impl::<CANON_DYN>(&mut words[dims.key_offset(i)..]);
                            }
                            if range.has_dynamic_witness {
                                range.canonicalize_words_impl::<CANON_DYN>(&mut words[dims.val_offset(i)..]);
                            }
                        }
                        if key.has_dynamic_witness && len > 1 && kw > 0 {
                            let slice = &mut words[1..1 + len * ew];
                            let snap = slice.to_vec();
                            sort_word_entries(&snap, ew, kw, slice);
                        }
                    }
                    if *witness == FcnWitness::Dynamic {
                        words[dims.words()] = 0;
                    }
                }
            },
            Kind::Record { fields: fs, .. } => {
                for (_, n, loc) in fs {
                    if n.has_dynamic_witness {
                        if let FieldLoc::Words(o) = *loc {
                            n.canonicalize_words_impl::<CANON_DYN>(&mut words[o..]);
                        }
                    }
                }
            }
            Kind::Tuple { elems: ss, .. } => {
                for (n, loc) in ss {
                    if n.has_dynamic_witness {
                        if let FieldLoc::Words(o) = *loc {
                            n.canonicalize_words_impl::<CANON_DYN>(&mut words[o..]);
                        }
                    }
                }
            }
            Kind::Seq { elem, slot, .. } => {
                if elem.has_dynamic_witness {
                    if let SlotLayout::Words(ew) = *slot {
                        let len = words[0] as usize;
                        for i in 0..len {
                            elem.canonicalize_words_impl::<CANON_DYN>(&mut words[1 + i * ew..]);
                        }
                    }
                }
            }
            Kind::Union { arms, .. } => {
                let arm = &arms[words[0] as usize];
                if arm.has_dynamic_witness {
                    arm.canonicalize_words_impl::<CANON_DYN>(&mut words[1..]);
                }
            }
            Kind::Set { elem, bitset: None, .. } => {
                if elem.has_dynamic_witness {
                    let len = words[0] as usize;
                    let ew = elem.words;
                    for i in 0..len {
                        elem.canonicalize_words_impl::<CANON_DYN>(&mut words[1 + i * ew..]);
                    }
                    if len > 1 && ew == 1 {
                        words[1..1 + len].sort_unstable();
                    } else if len > 1 && ew > 1 {
                        let slice = &mut words[1..1 + len * ew];
                        let snap = slice.to_vec();
                        crate::layout::sort_word_chunks(&snap, ew, slice);
                    }
                }
            }
            Kind::Dyn => {
                if CANON_DYN {
                    words[0] = dynval::canonical(words[0]);
                }
            }
            _ => {}
        }
    }

    /// Number of words used by values of this shape (`layout::words`).
    #[inline]
    pub fn words(&self) -> usize {
        self.words
    }

    /// Number of values of this shape (`Shape::cardinality`).
    #[inline]
    pub fn cardinality(&self) -> Option<u64> {
        self.card
    }

    /// Size of the element universe if sets of this node's shape (as
    /// elements) are encoded as bitsets (`layout::bitset_universe`).
    #[inline]
    pub fn bitset_universe(&self) -> Option<u64> {
        self.card.filter(|&n| n <= MAX_BITSET_UNIVERSE)
    }

    /// The value of rank `r` of a shape with a bitset universe (bitset
    /// elements, map keys): scalars directly, compound values from a table
    /// of the whole universe.
    #[inline]
    fn universe_value(&self, r: u64) -> Value {
        match &self.kind {
            Kind::Bool | Kind::Int { .. } | Kind::Atom(_) => self.unrank_finite(r),
            _ => self.values.get_or_init(|| (0..self.card.unwrap()).map(|i| self.unrank_finite(i)).collect())[r as usize].clone(),
        }
    }

    /// Decode rank `r` of a bitset/map-key universe: uses the cached table
    /// when `CACHE_UNIVERSE` is set (reusable `LayoutNode::decode`), or unranks
    /// only this rank on demand when false (one-shot `layout::decode`).
    #[inline]
    fn decode_universe_value<const CACHE_UNIVERSE: bool>(&self, r: u64) -> Value {
        if CACHE_UNIVERSE {
            self.universe_value(r)
        } else {
            self.unrank_finite(r)
        }
    }

    #[cfg(test)]
    pub(crate) fn universe_cache_initialized(&self) -> bool {
        self.values.get().is_some()
    }

    /// The element node of a set shape.
    pub fn set_elem(&self) -> Option<&LayoutNode> {
        match &self.kind {
            Kind::Set { elem, .. } => Some(elem),
            _ => None,
        }
    }

    /// The element node of a sequence shape.
    pub fn seq_elem(&self) -> Option<&LayoutNode> {
        match &self.kind {
            Kind::Seq { elem, .. } => Some(elem),
            _ => None,
        }
    }

    /// The range node of a fixed-domain function or map shape.
    pub fn range_node(&self) -> Option<&LayoutNode> {
        match &self.kind {
            Kind::Fcn { range, .. } | Kind::Map { range, .. } => Some(range),
            _ => None,
        }
    }

    /// The key node of a map shape.
    pub fn map_key_node(&self) -> Option<&LayoutNode> {
        match &self.kind {
            Kind::Map { key, .. } => Some(key),
            _ => None,
        }
    }

    /// Whether some value of this node's shape is TLA+-equal to `v`.
    fn contains_semantic(&self, v: &Value) -> bool {
        if self.words == 0 {
            return match (&self.kind, v) {
                (Kind::Record { fields, .. }, Value::Record(vs)) => fields.is_empty() && vs.is_empty(),
                (Kind::Tuple { elems, .. }, Value::Tuple(vs)) => elems.is_empty() && vs.is_empty(),
                _ => false,
            };
        }
        match (&self.kind, v) {
            (Kind::Int { lo, hi }, Value::Int(n)) => lo <= n && n <= hi,
            (Kind::Atom(u), Value::Str(_) | Value::ModelValue(_)) => u.binary_search(v).is_ok(),
            (Kind::Bool, Value::Bool(_)) => true,
            _ => {
                let mut buf = vec![0u64; self.words];
                self.enc_impl::<true, false>(v, &mut buf).is_ok()
            }
        }
    }

    /// The arm node `idx` of a union shape.
    pub fn union_arm(&self, idx: usize) -> Option<&LayoutNode> {
        match &self.kind {
            Kind::Union { arms, .. } => arms.get(idx),
            _ => None,
        }
    }

    /// Child node `idx` of a record or tuple shape.
    pub fn product_child(&self, idx: usize) -> Option<&LayoutNode> {
        match &self.kind {
            Kind::Record { fields, .. } => fields.get(idx).map(|(_, n, _)| n),
            Kind::Tuple { elems, .. } => elems.get(idx).map(|(n, _)| n),
            _ => None,
        }
    }

    /// Encode `v` into `out[..self.words()]` (later words of `out` are
    /// untouched), as `layout::encode`.
    pub fn encode(&self, v: &Value, out: &mut [u64]) -> Result<(), Miss> {
        out[..self.words].fill(0);
        self.enc_impl::<false, false>(v, out)
    }

    /// Encode `v` into `out[..self.words()]` ignoring function-domain
    /// construction witnesses (for semantic fingerprint keys; trailing dynamic
    /// witness words are written as 0).
    pub fn encode_semantic(&self, v: &Value, out: &mut [u64]) -> Result<(), Miss> {
        out[..self.words].fill(0);
        self.enc_impl::<true, false>(v, out)
    }

    /// Encode `v` writing the semantic digest at every `Ref` position instead
    /// of interning the value there. The digest word is the same one a
    /// canonical fingerprint gets from `Store::digest` of the interned image,
    /// so the canonical fingerprint words are unchanged; this only avoids
    /// allocating the image under value-store pressure.
    pub fn encode_ref_digested(&self, v: &Value, out: &mut [u64]) -> Result<(), Miss> {
        out[..self.words].fill(0);
        self.enc_impl::<false, true>(v, out)
    }

    /// `encode` into an already zeroed `out`.
    pub(crate) fn enc(&self, v: &Value, out: &mut [u64]) -> Result<(), Miss> {
        self.enc_impl::<false, false>(v, out)
    }

    fn enc_impl<const SEMANTIC: bool, const DIGEST_REF: bool>(&self, v: &Value, out: &mut [u64]) -> Result<(), Miss> {
        if let Kind::Dyn = self.kind {
            out[0] = if SEMANTIC { dynval::intern(v) } else { dynval::intern_exact(v) };
            return Ok(());
        }
        if let Kind::Ref(store) = &self.kind {
            out[0] = if DIGEST_REF {
                crate::store::digest_of_value(v).map_err(|e| match e {
                    crate::store::StoreError::Full => Miss::store_full(v),
                    _ => Miss::new(v),
                })?
            } else {
                store.freeze(v).map_err(|e| match e {
                    crate::store::StoreError::Full => Miss::store_full(v),
                    _ => Miss::new(v),
                })?
            };
            return Ok(());
        }
        let Some(v) = force(v) else { return Err(Miss::new(v)) };
        let v = if SEMANTIC { fit_kind(&self.kind, v) } else { v };
        let v = &*v;
        match (&self.kind, v) {
            (Kind::Bool, Value::Bool(b)) => out[0] = *b as u64,
            (Kind::Int { lo, hi }, Value::Int(n)) if lo <= n && n <= hi => out[0] = n.wrapping_sub(*lo) as u64,
            (Kind::Atom(u), Value::Str(_) | Value::ModelValue(_)) => match u.binary_search(v) {
                Ok(i) => out[0] = i as u64,
                Err(_) => return Err(Miss::new(v)),
            },
            (Kind::Set { elem, max_card, bitset, .. }, Value::Set(_) | Value::Interval(..)) => {
                if !SEMANTIC && matches!(v, Value::Interval(..)) {
                    return Err(Miss::new(v));
                }
                if set_len(v).unwrap() > *max_card as u64 {
                    return Err(Miss::new(v));
                }
                let es = set_elems(v).unwrap();
                if bitset.is_some() {
                    for e in es.iter() {
                        let r = elem.rank_finite_impl::<SEMANTIC>(e).map_err(|m| m.under("{}"))?;
                        out[(r / 64) as usize] |= 1u64 << (r % 64);
                    }
                } else {
                    let ew = elem.words;
                    out[0] = es.len() as u64;
                    if ew == 0 {
                        // Only possible for the empty set (elements of shape Never).
                        if let Some(e) = es.first() {
                            return Err(Miss::new(e).under("{}"));
                        }
                        return Ok(());
                    }
                    let mut buf = vec![0u64; es.len() * ew];
                    for (i, e) in es.iter().enumerate() {
                        elem.enc_impl::<SEMANTIC, DIGEST_REF>(e, &mut buf[i * ew..]).map_err(|m| m.under("{}"))?;
                    }
                    crate::layout::sort_word_chunks(&buf, ew, &mut out[1..]);
                }
            }
            (Kind::Fcn { dom, range, slot, witness, key_variants }, Value::Fcn(ps, d)) => {
                if !(SEMANTIC || witness.accepts_dom(*d)) {
                    return Err(Miss::new(v));
                }
                let payload_words = slot.array_words(dom.len());
                let kv_base = payload_words + witness.extra_words();
                let dom_ok = if SEMANTIC {
                    same_domain(ps, dom)
                } else {
                    match_fcn_keys_exact(ps.iter().map(|(k, _)| k), dom, key_variants, |slot_i, idx| {
                        out[kv_base + slot_i] = idx as u64;
                    })
                };
                if !dom_ok {
                    return Err(Miss::new(v));
                }
                for (i, (k, x)) in ps.iter().enumerate() {
                    range.enc_loc::<SEMANTIC, DIGEST_REF>(x, out, slot.loc(0, i)).map_err(|m| m.under(format_args!("[{k}]")))?;
                }
                if *witness == FcnWitness::Dynamic {
                    out[payload_words] = u64::from(!SEMANTIC && *d == FcnDom::Enumerated);
                }
            }
            (Kind::Fcn { dom, range, slot, witness: FcnWitness::Dynamic, key_variants }, Value::Tuple(vs)) => {
                if (!SEMANTIC && !key_variants.is_empty()) || !fcn_dom_matches_tuple(dom, vs.len()) {
                    return Err(Miss::new(v));
                }
                let payload_words = slot.array_words(dom.len());
                for (i, x) in vs.iter().enumerate() {
                    range.enc_loc::<SEMANTIC, DIGEST_REF>(x, out, slot.loc(0, i)).map_err(|m| m.under(format_args!("[{}]", i + 1)))?;
                }
                out[payload_words] = 0;
            }
            (Kind::Fcn { dom, range, slot, witness: FcnWitness::Dynamic, key_variants }, Value::Record(fs)) => {
                if (!SEMANTIC && !key_variants.is_empty()) || !fcn_dom_matches_record(dom, fs) {
                    return Err(Miss::new(v));
                }
                let payload_words = slot.array_words(dom.len());
                for (i, (k, x)) in fs.iter().enumerate() {
                    range.enc_loc::<SEMANTIC, DIGEST_REF>(x, out, slot.loc(0, i)).map_err(|m| m.under(format_args!(".{}", k.as_str())))?;
                }
                out[payload_words] = 0;
            }
            (Kind::Map { key, range, max_card, layout, witness }, Value::Fcn(..) | Value::Tuple(_) | Value::Record(_)) => {
                if !(SEMANTIC || witness.accepts_map_value(v)) {
                    return Err(Miss::new(v));
                }
                let len = pair_count(v);
                if len > *max_card {
                    return Err(Miss::new(v));
                }
                match layout {
                    MapLayout::Dense { dims, .. } => {
                        for_each_pair(v, |k, x| {
                            let r = key.rank_finite_impl::<SEMANTIC>(k).map_err(|m| m.under("DOMAIN"))?;
                            out[(r / 64) as usize] |= 1u64 << (r % 64);
                            range
                                .enc_loc::<SEMANTIC, DIGEST_REF>(x, out, dims.slot_loc(r as usize))
                                .map_err(|m| m.under(format_args!("[{k}]")))
                        })?;
                        if *witness == FcnWitness::Dynamic {
                            out[dims.words()] = u64::from(!SEMANTIC && matches!(v, Value::Fcn(_, FcnDom::Enumerated)));
                        }
                    }
                    MapLayout::Sorted { dims } => {
                        out[0] = len as u64;
                        let ew = dims.entry_words();
                        let kw = dims.key_words;
                        if len > 0 {
                            if kw == 0 {
                                for_each_pair(v, |k, _| Err(Miss::new(k).under("DOMAIN")))?;
                            }
                            let mut buf = vec![0u64; len * ew];
                            let mut i = 0usize;
                            for_each_pair(v, |k, x| {
                                key.enc_impl::<SEMANTIC, DIGEST_REF>(k, &mut buf[i * ew..i * ew + kw]).map_err(|m| m.under("DOMAIN"))?;
                                range
                                    .enc_impl::<SEMANTIC, DIGEST_REF>(x, &mut buf[i * ew + kw..(i + 1) * ew])
                                    .map_err(|m| m.under(format_args!("[{k}]")))?;
                                i += 1;
                                Ok(())
                            })?;
                            sort_word_entries(&buf, ew, kw, &mut out[1..]);
                        }
                        if *witness == FcnWitness::Dynamic {
                            out[dims.words()] = u64::from(!SEMANTIC && matches!(v, Value::Fcn(_, FcnDom::Enumerated)));
                        }
                    }
                }
            }
            (Kind::Record { fields: fs, .. }, Value::Record(vs)) => {
                if fs.len() != vs.len() || !fs.iter().zip(vs.iter()).all(|(f, x)| f.0 == x.0) {
                    return Err(Miss::new(v));
                }
                for (f, x) in fs.iter().zip(vs.iter()) {
                    f.1.enc_loc::<SEMANTIC, DIGEST_REF>(&x.1, out, f.2).map_err(|m| m.under(format_args!(".{}", f.0.as_str())))?;
                }
            }
            (Kind::Tuple { elems: ss, .. }, Value::Tuple(vs)) => {
                if ss.len() != vs.len() {
                    return Err(Miss::new(v));
                }
                for (i, (s, x)) in ss.iter().zip(vs.iter()).enumerate() {
                    s.0.enc_loc::<SEMANTIC, DIGEST_REF>(x, out, s.1).map_err(|m| m.under(format_args!("[{}]", i + 1)))?;
                }
            }
            (Kind::Seq { elem, max_len, slot, .. }, Value::Tuple(vs)) => {
                if vs.len() > *max_len {
                    return Err(Miss::new(v));
                }
                out[0] = vs.len() as u64;
                for (i, x) in vs.iter().enumerate() {
                    elem.enc_loc::<SEMANTIC, DIGEST_REF>(x, out, slot.loc(1, i)).map_err(|m| m.under(format_args!("[{}]", i + 1)))?;
                }
            }
            (Kind::Union { arms, .. }, _) => {
                let arm = if SEMANTIC { arm_for_semantic(arms, v) } else { arm_for(arms, v) };
                match arm {
                    Some(i) => {
                        out[0] = i as u64;
                        arms[i].enc_impl::<SEMANTIC, DIGEST_REF>(v, &mut out[1..])?;
                    }
                    None => return Err(Miss::new(v)),
                }
            }
            _ => return Err(Miss::new(v)),
        }
        Ok(())
    }

    #[inline]
    fn enc_loc<const SEMANTIC: bool, const DIGEST_REF: bool>(&self, v: &Value, out: &mut [u64], loc: FieldLoc) -> Result<(), Miss> {
        match loc {
            FieldLoc::Words(w) => self.enc_impl::<SEMANTIC, DIGEST_REF>(v, &mut out[w..]),
            FieldLoc::Bits(pos) => {
                let mut tmp = [0u64];
                self.enc_impl::<SEMANTIC, DIGEST_REF>(v, &mut tmp)?;
                pos.set_zeroed(out, tmp[0]);
                Ok(())
            }
        }
    }

    #[inline]
    fn validate_scalar_raw(&self, raw: u64) -> Result<(), String> {
        match &self.kind {
            Kind::Never => Err("no value has shape Never".into()),
            Kind::Bool if raw <= 1 => Ok(()),
            Kind::Bool => Err("invalid Bool encoding".into()),
            Kind::Int { lo, hi } if lo <= hi && (raw as u128) <= (*hi as i128 - *lo as i128) as u128 => Ok(()),
            Kind::Int { .. } => Err("Int encoding out of range".into()),
            Kind::Atom(u) if raw < u.len() as u64 => Ok(()),
            Kind::Atom(_) => Err("Atom encoding out of range".into()),
            _ => Err("non-scalar in packed bitfield".into()),
        }
    }

    /// Decode raw words, validating every active Dyn handle first.
    /// Panics for an invalid encoding; no invalid symbol can be constructed.
    pub fn decode(&self, words: &[u64]) -> Value {
        self.validate_words(words).unwrap_or_else(|e| panic!("{e}"));
        // SAFETY: validation checks all active Dyn payloads and synchronizes
        // with their writers; other reads use checked Rust indexing.
        unsafe { self.decode_unchecked(words) }
    }

    /// Decode raw words in one shot, validating every active handle first
    /// without materializing reusable compound universe tables (used by
    /// `layout::decode`).
    pub(crate) fn decode_oneshot(&self, words: &[u64]) -> Value {
        self.validate_words(words).unwrap_or_else(|e| panic!("{e}"));
        // SAFETY: validation checks all active Dyn payloads and synchronizes
        // with their writers; other reads use checked Rust indexing.
        unsafe { self.decode_unchecked_oneshot(words) }
    }

    /// Validate the word layout, scalar ranges, bitfield padding and every
    /// active dynamic handle. Word-aligned inactive sequence/map slots are not
    /// values and need not contain valid handles, whereas unused bits in
    /// sub-word packed words must be zero.
    pub fn validate_words(&self, words: &[u64]) -> Result<(), String> {
        self.validate_words_impl::<false>(words)
    }

    /// Strict canonical validation for untrusted external/checkpoint states:
    /// runs all checks of [`Self::validate_words`] and additionally requires
    /// zero words in all inactive word-aligned sequence/set/union tails and
    /// absent map slots.
    pub fn validate_canonical_words(&self, words: &[u64]) -> Result<(), String> {
        self.validate_words_impl::<true>(words)
    }

    fn validate_words_impl<const STRICT: bool>(&self, words: &[u64]) -> Result<(), String> {
        let words = words.get(..self.words).ok_or("short encoded value")?;
        match &self.kind {
            Kind::Never => return Err("no value has shape Never".into()),
            Kind::Bool | Kind::Int { .. } | Kind::Atom(_) => self.validate_scalar_raw(words[0])?,
            Kind::Dyn => {
                dynval::try_lookup(words[0]).ok_or("invalid Dyn handle")?;
            }
            Kind::Ref(store) => {
                if !store.is_valid(words[0]) {
                    return Err("invalid value store handle".into());
                }
            }
            Kind::Set { max_card, bitset: Some(n), .. } => {
                let rem = (*n % 64) as u32;
                if rem != 0 && (words[self.words - 1] >> rem) != 0 {
                    return Err("non-zero padding bits in bitset".into());
                }
                let ones: usize = words.iter().map(|w| w.count_ones() as usize).sum();
                if ones > *max_card {
                    return Err("set cardinality exceeds max_card".into());
                }
            }
            Kind::Set { elem, max_card, bitset: None, .. } => {
                let n = usize::try_from(words[0]).map_err(|_| "invalid set length")?;
                if n > *max_card {
                    return Err("invalid set length".into());
                }
                for i in 0..n {
                    elem.validate_words_impl::<STRICT>(&words[1 + i * elem.words..])?;
                }
                if STRICT && words[1 + n * elem.words..].iter().any(|&w| w != 0) {
                    return Err("non-zero inactive set tail words".into());
                }
            }
            Kind::Seq { elem, max_len, slot, .. } => {
                let n = usize::try_from(words[0]).map_err(|_| "invalid sequence length")?;
                if n > *max_len {
                    return Err("invalid sequence length".into());
                }
                match *slot {
                    SlotLayout::Words(ew) => {
                        for i in 0..n {
                            elem.validate_words_impl::<STRICT>(&words[1 + i * ew..])?;
                        }
                        if STRICT && words[1 + n * ew..].iter().any(|&w| w != 0) {
                            return Err("non-zero inactive sequence tail words".into());
                        }
                    }
                    SlotLayout::Bits(b) => {
                        let data = &words[1..];
                        for (w, &word) in data.iter().enumerate() {
                            if (word & !SlotLayout::word_active_mask(b, n, w)) != 0 {
                                return Err("non-zero padding bits in packed sequence".into());
                            }
                        }
                        for i in 0..n {
                            elem.validate_scalar_raw(SlotLayout::extract(b, data, i))?;
                        }
                    }
                }
            }
            Kind::Fcn { dom, range, slot, witness, key_variants } => {
                let payload_words = slot.array_words(dom.len());
                match *slot {
                    SlotLayout::Words(rw) => {
                        for i in 0..dom.len() {
                            range.validate_words_impl::<STRICT>(&words[i * rw..])?;
                        }
                    }
                    SlotLayout::Bits(b) => {
                        for (w, &word) in words[..payload_words].iter().enumerate() {
                            if (word & !SlotLayout::word_active_mask(b, dom.len(), w)) != 0 {
                                return Err("non-zero padding bits in packed function".into());
                            }
                        }
                        for i in 0..dom.len() {
                            range.validate_scalar_raw(SlotLayout::extract(b, &words[..payload_words], i))?;
                        }
                    }
                }
                if *witness == FcnWitness::Dynamic && words[payload_words] > 1 {
                    return Err("invalid function witness".into());
                }
                let kv_base = payload_words + witness.extra_words();
                for (kv_slot, (_, variants)) in key_variants.iter().enumerate() {
                    if words[kv_base + kv_slot] >= variants.len() as u64 {
                        return Err("invalid function key variant".into());
                    }
                }
            }
            Kind::Map { key, range, max_card, layout, witness } => match layout {
                MapLayout::Dense { universe, dims } => {
                    let rem = (*universe % 64) as u32;
                    if rem != 0 && dims.bitset_words > 0 && (words[dims.bitset_words - 1] >> rem) != 0 {
                        return Err("non-zero padding bits in map domain".into());
                    }
                    let ones: usize = words[..dims.bitset_words].iter().map(|w| w.count_ones() as usize).sum();
                    if ones > *max_card {
                        return Err("map cardinality exceeds max_card".into());
                    }
                    match dims.slot {
                        SlotLayout::Words(rw) => {
                            for r in 0..*universe as usize {
                                let start = dims.bitset_words + r * rw;
                                if words[r / 64] >> (r % 64) & 1 != 0 {
                                    range.validate_words_impl::<STRICT>(&words[start..])?;
                                } else if STRICT && words[start..start + rw].iter().any(|&w| w != 0) {
                                    return Err("non-zero absent map slot words".into());
                                }
                            }
                        }
                        SlotLayout::Bits(b) => {
                            let data = &words[dims.bitset_words..dims.words()];
                            let mut active_masks = vec![0u64; data.len()];
                            for r in 0..*universe as usize {
                                if words[r / 64] >> (r % 64) & 1 != 0 {
                                    let (w, shift) = SlotLayout::bit_pos(b, r);
                                    active_masks[w] |= crate::layout::bit_mask(b) << shift;
                                    range.validate_scalar_raw(SlotLayout::extract(b, data, r))?;
                                }
                            }
                            for (&word, &mask) in data.iter().zip(active_masks.iter()) {
                                if (word & !mask) != 0 {
                                    return Err("non-zero padding or absent-slot bits in packed map".into());
                                }
                            }
                        }
                    }
                    if *witness == FcnWitness::Dynamic && words[dims.words()] > 1 {
                        return Err("invalid function witness".into());
                    }
                }
                MapLayout::Sorted { dims } => {
                    let n = usize::try_from(words[0]).map_err(|_| "invalid map length")?;
                    if n > *max_card {
                        return Err("invalid map length".into());
                    }
                    let kw = dims.key_words;
                    for i in 0..n {
                        let ko = dims.key_offset(i);
                        key.validate_words_impl::<STRICT>(&words[ko..])?;
                        if i > 0 {
                            let prev = dims.key_offset(i - 1);
                            if words[prev..prev + kw] >= words[ko..ko + kw] {
                                return Err("unsorted or duplicate sorted-map keys".into());
                            }
                        }
                        range.validate_words_impl::<STRICT>(&words[dims.val_offset(i)..])?;
                    }
                    if STRICT && words[1 + n * dims.entry_words()..dims.words()].iter().any(|&w| w != 0) {
                        return Err("non-zero inactive map tail words".into());
                    }
                    if *witness == FcnWitness::Dynamic && words[dims.words()] > 1 {
                        return Err("invalid function witness".into());
                    }
                }
            },
            Kind::Record { fields, bit_words } => {
                for &(w, mask) in bit_words.iter() {
                    if (words[w] & !mask) != 0 {
                        return Err("non-zero padding bits in packed record".into());
                    }
                }
                for (_, n, loc) in fields.iter() {
                    match *loc {
                        FieldLoc::Words(o) => n.validate_words_impl::<STRICT>(&words[o..])?,
                        FieldLoc::Bits(pos) => n.validate_scalar_raw(pos.extract(words))?,
                    }
                }
            }
            Kind::Tuple { elems, bit_words } => {
                for &(w, mask) in bit_words.iter() {
                    if (words[w] & !mask) != 0 {
                        return Err("non-zero padding bits in packed tuple".into());
                    }
                }
                for (n, loc) in elems.iter() {
                    match *loc {
                        FieldLoc::Words(o) => n.validate_words_impl::<STRICT>(&words[o..])?,
                        FieldLoc::Bits(pos) => n.validate_scalar_raw(pos.extract(words))?,
                    }
                }
            }
            Kind::Union { arms, .. } => {
                let i = usize::try_from(words[0]).map_err(|_| "invalid union tag")?;
                let arm = arms.get(i).ok_or("invalid union tag")?;
                arm.validate_words_impl::<STRICT>(&words[1..1 + arm.words])?;
                if STRICT && words[1 + arm.words..].iter().any(|&w| w != 0) {
                    return Err("non-zero union padding words".into());
                }
            }
        }
        Ok(())
    }

    #[inline]
    unsafe fn decode_loc_unchecked<const CACHE_UNIVERSE: bool>(&self, words: &[u64], loc: FieldLoc) -> Value {
        // SAFETY: `loc` selects an active child within `words`, upholding `decode_unchecked`'s contract.
        unsafe {
            match loc {
                FieldLoc::Words(o) => self.decode_unchecked_impl::<CACHE_UNIVERSE>(&words[o..]),
                FieldLoc::Bits(pos) => {
                    let tmp = [pos.extract(words)];
                    self.decode_unchecked_impl::<CACHE_UNIVERSE>(&tmp)
                }
            }
        }
    }

    /// Decode the value encoded in `words` (as `layout::decode`).
    ///
    /// # Safety
    /// The words must encode a value of this node's shape. Every Dyn handle
    /// must satisfy `dynval::lookup_unchecked`'s publication contract.
    pub unsafe fn decode_unchecked(&self, words: &[u64]) -> Value {
        // SAFETY: caller upholds `decode_unchecked`'s valid-encoding and Dyn publication contract.
        unsafe { self.decode_unchecked_impl::<true>(words) }
    }

    /// Decode a trusted encoding in one shot without materializing reusable
    /// compound universe tables (used by `layout::decode_unchecked`).
    ///
    /// # Safety
    /// Same contract as [`Self::decode_unchecked`].
    pub(crate) unsafe fn decode_unchecked_oneshot(&self, words: &[u64]) -> Value {
        // SAFETY: caller upholds `decode_unchecked`'s valid-encoding and Dyn publication contract.
        unsafe { self.decode_unchecked_impl::<false>(words) }
    }

    unsafe fn decode_unchecked_impl<const CACHE_UNIVERSE: bool>(&self, words: &[u64]) -> Value {
        // SAFETY: child slices use this node's offsets and the caller
        // guarantees all active payloads, including Dyn handles, are valid.
        unsafe {
            match &self.kind {
                Kind::Never => panic!("decode: no value has shape Never"),
                Kind::Bool => Value::Bool(words[0] != 0),
                Kind::Int { lo, .. } => Value::Int(lo.wrapping_add(words[0] as i64)),
                Kind::Atom(u) => u[words[0] as usize].clone(),
                Kind::Set { elem, bitset, .. } => {
                    let mut es: Vec<Value> = Vec::new();
                    if let Some(n) = bitset {
                        for (wi, &w) in words[..n.div_ceil(64) as usize].iter().enumerate() {
                            let mut bits = w;
                            while bits != 0 {
                                let b = bits.trailing_zeros() as u64;
                                bits &= bits - 1;
                                es.push(elem.decode_universe_value::<CACHE_UNIVERSE>(wi as u64 * 64 + b));
                            }
                        }
                    } else {
                        let ew = elem.words;
                        let len = words[0] as usize;
                        es.extend((0..len).map(|i| elem.decode_unchecked_impl::<CACHE_UNIVERSE>(&words[1 + i * ew..])));
                    }
                    sorted_set(es)
                }
                Kind::Fcn { dom, range, slot, witness, key_variants } => {
                    let payload_words = slot.array_words(dom.len());
                    let kv_base = payload_words + witness.extra_words();
                    let mut kv_slot = 0usize;
                    let pairs: Vec<(Value, Value)> = (0..dom.len())
                        .map(|i| {
                            let key = fcn_key_at(dom, key_variants, &mut kv_slot, i, |slot_i, _| words[kv_base + slot_i] as usize).clone();
                            (key, range.decode_loc_unchecked::<CACHE_UNIVERSE>(words, slot.loc(0, i)))
                        })
                        .collect();
                    witness.decode_fcn(pairs, || words[payload_words])
                }
                Kind::Map { key, range, layout, witness, .. } => match layout {
                    MapLayout::Dense { universe, dims } => {
                        let bw = dims.bitset_words;
                        let mut pairs = Vec::new();
                        for (wi, &word) in words[..bw].iter().enumerate() {
                            let mut m = word;
                            while m != 0 {
                                let r = wi as u64 * 64 + m.trailing_zeros() as u64;
                                m &= m - 1;
                                if r < *universe {
                                    pairs.push((
                                        key.decode_universe_value::<CACHE_UNIVERSE>(r),
                                        range.decode_loc_unchecked::<CACHE_UNIVERSE>(words, dims.slot_loc(r as usize)),
                                    ));
                                }
                            }
                        }
                        witness.decode_map(pairs, || words[dims.words()])
                    }
                    MapLayout::Sorted { dims } => {
                        let len = words[0] as usize;
                        let mut pairs: Vec<(Value, Value)> = (0..len)
                            .map(|i| {
                                (
                                    key.decode_unchecked_impl::<CACHE_UNIVERSE>(&words[dims.key_offset(i)..]),
                                    range.decode_unchecked_impl::<CACHE_UNIVERSE>(&words[dims.val_offset(i)..]),
                                )
                            })
                            .collect();
                        if !pairs.windows(2).all(|w| w[0].0 < w[1].0) {
                            pairs.sort_unstable_by(|a, b| a.0.cmp(&b.0));
                        }
                        witness.decode_map(pairs, || words[dims.words()])
                    }
                },
                Kind::Record { fields: fs, .. } => {
                    Value::Record(fs.iter().map(|f| (f.0, f.1.decode_loc_unchecked::<CACHE_UNIVERSE>(words, f.2))).collect())
                }
                Kind::Tuple { elems: ss, .. } => {
                    Value::Tuple(ss.iter().map(|s| s.0.decode_loc_unchecked::<CACHE_UNIVERSE>(words, s.1)).collect())
                }
                Kind::Seq { elem, slot, .. } => {
                    let len = words[0] as usize;
                    Value::Tuple((0..len).map(|i| elem.decode_loc_unchecked::<CACHE_UNIVERSE>(words, slot.loc(1, i))).collect())
                }
                Kind::Union { arms, .. } => arms[words[0] as usize].decode_unchecked_impl::<CACHE_UNIVERSE>(&words[1..]),
                Kind::Dyn => dynval::lookup_unchecked(words[0]),
                Kind::Ref(store) => store.thaw_slot(words[0]),
            }
        }
    }

    /// Rank of `v` within the finite universe of this shape (see
    /// `layout::rank`).
    pub fn rank(&self, v: &Value) -> Result<u64, Miss> {
        if self.card.is_none() {
            let mut m = Miss::new(v);
            m.path.push_str("<shape has no finite universe>");
            return Err(m);
        }
        self.rank_finite_impl::<false>(v)
    }

    /// Rank of `v` within the finite universe of this shape, ignoring
    /// function-domain construction witnesses (see `layout::rank_semantic`).
    pub fn rank_semantic(&self, v: &Value) -> Result<u64, Miss> {
        if self.card.is_none() {
            let mut m = Miss::new(v);
            m.path.push_str("<shape has no finite universe>");
            return Err(m);
        }
        self.rank_finite_impl::<true>(v)
    }

    fn rank_finite_impl<const SEMANTIC: bool>(&self, v: &Value) -> Result<u64, Miss> {
        // Scalars first (the common case of bitset elements and map keys),
        // without `force`.
        match (&self.kind, v) {
            (Kind::Bool, Value::Bool(b)) => return Ok(*b as u64),
            (Kind::Int { lo, hi }, Value::Int(n)) if lo <= n && n <= hi => return Ok(n.wrapping_sub(*lo) as u64),
            (Kind::Atom(u), Value::Str(_) | Value::ModelValue(_)) => {
                return u.binary_search(v).map(|i| i as u64).map_err(|_| Miss::new(v));
            }
            _ => {}
        }
        let Some(v) = force(v) else { return Err(Miss::new(v)) };
        let v = if SEMANTIC { fit_kind(&self.kind, v) } else { v };
        let v = &*v;
        Ok(match (&self.kind, v) {
            (Kind::Bool, Value::Bool(b)) => *b as u64,
            (Kind::Int { lo, hi }, Value::Int(n)) if lo <= n && n <= hi => n.wrapping_sub(*lo) as u64,
            (Kind::Atom(u), Value::Str(_) | Value::ModelValue(_)) => u.binary_search(v).map_err(|_| Miss::new(v))? as u64,
            (Kind::Set { elem, max_card, rank, .. }, Value::Set(_) | Value::Interval(..)) => {
                if !SEMANTIC && matches!(v, Value::Interval(..)) {
                    return Err(Miss::new(v));
                }
                if set_len(v).unwrap() > *max_card as u64 {
                    return Err(Miss::new(v));
                }
                let es = set_elems(v).unwrap();
                match rank {
                    SetRank::Mask => {
                        let mut r = 0u64;
                        for e in es.iter() {
                            r |= 1u64 << elem.rank_finite_impl::<SEMANTIC>(e).map_err(|m| m.under("{}"))?;
                        }
                        r
                    }
                    SetRank::Comb { by_size, .. } => {
                        let mut ranks = Vec::with_capacity(es.len());
                        for e in es.iter() {
                            ranks.push(elem.rank_finite_impl::<SEMANTIC>(e).map_err(|m| m.under("{}"))?);
                        }
                        ranks.sort_unstable();
                        let mut r = by_size[ranks.len()];
                        for (i, &c) in ranks.iter().enumerate() {
                            r += binom(c, i as u64 + 1).unwrap();
                        }
                        r
                    }
                    SetRank::None => unreachable!("rank: set shape without finite universe"),
                }
            }
            (Kind::Fcn { dom, range, witness, key_variants, .. }, Value::Fcn(ps, d)) => {
                debug_assert!(*witness != FcnWitness::Dynamic && key_variants.is_empty(), "dynamic witness has no finite cardinality");
                let dom_ok = if SEMANTIC { same_domain(ps, dom) } else { fcn_dom_matches_exact(ps, dom, key_variants) };
                if !(SEMANTIC || witness.accepts_dom(*d)) || !dom_ok {
                    return Err(Miss::new(v));
                }
                let c = range.card.unwrap();
                let mut r = 0u64;
                for (k, x) in ps.iter() {
                    r = r * c + range.rank_finite_impl::<SEMANTIC>(x).map_err(|m| m.under(format_args!("[{k}]")))?;
                }
                r
            }
            (
                Kind::Map { key, range, max_card, layout: MapLayout::Dense { universe, .. }, witness },
                Value::Fcn(..) | Value::Tuple(_) | Value::Record(_),
            ) => {
                let witness_ok = SEMANTIC || witness.accepts_map_value(v);
                if !witness_ok || pair_count(v) > *max_card {
                    return Err(Miss::new(v));
                }
                // Mixed radix over the universe: digit 0 = absent, 1 + rank otherwise.
                let c = range.card.unwrap() + 1;
                let mut digits = vec![0u64; *universe as usize];
                for_each_pair(v, |k, x| {
                    let r = key.rank_finite_impl::<SEMANTIC>(k).map_err(|m| m.under("DOMAIN"))?;
                    digits[r as usize] = 1 + range.rank_finite_impl::<SEMANTIC>(x).map_err(|m| m.under(format_args!("[{k}]")))?;
                    Ok(())
                })?;
                digits.iter().fold(0u64, |acc, d| acc * c + d)
            }
            (Kind::Record { fields: fs, .. }, Value::Record(vs)) => {
                if fs.len() != vs.len() || !fs.iter().zip(vs.iter()).all(|(f, x)| f.0 == x.0) {
                    return Err(Miss::new(v));
                }
                let mut r = 0u64;
                for (f, x) in fs.iter().zip(vs.iter()) {
                    r = r * f.1.card.unwrap()
                        + f.1.rank_finite_impl::<SEMANTIC>(&x.1).map_err(|m| m.under(format_args!(".{}", f.0.as_str())))?;
                }
                r
            }
            (Kind::Tuple { elems: ss, .. }, Value::Tuple(vs)) => {
                if ss.len() != vs.len() {
                    return Err(Miss::new(v));
                }
                let mut r = 0u64;
                for (i, (s, x)) in ss.iter().zip(vs.iter()).enumerate() {
                    r = r * s.0.card.unwrap() + s.0.rank_finite_impl::<SEMANTIC>(x).map_err(|m| m.under(format_args!("[{}]", i + 1)))?;
                }
                r
            }
            (Kind::Seq { elem, max_len, shorter, .. }, Value::Tuple(vs)) => {
                if vs.len() > *max_len {
                    return Err(Miss::new(v));
                }
                let c = elem.card.unwrap();
                let mut m = 0u64;
                for (i, x) in vs.iter().enumerate() {
                    m = m * c + elem.rank_finite_impl::<SEMANTIC>(x).map_err(|e| e.under(format_args!("[{}]", i + 1)))?;
                }
                shorter.as_ref().expect("rank: finite sequence shape")[vs.len()] + m
            }
            (Kind::Union { arms, base }, _) => {
                let i = (if SEMANTIC { arm_for_semantic(arms, v) } else { arm_for(arms, v) }).ok_or_else(|| Miss::new(v))?;
                base.as_ref().expect("rank: finite union shape")[i] + arms[i].rank_finite_impl::<SEMANTIC>(v)?
            }
            _ => return Err(Miss::new(v)),
        })
    }

    /// Inverse of `rank` (as `layout::unrank`). Panics if the shape has no
    /// finite universe or `r >= cardinality`.
    pub fn unrank(&self, r: u64) -> Value {
        let card = self.card.expect("unrank: shape without finite universe");
        assert!(r < card, "unrank: rank {r} out of range (cardinality {card})");
        self.unrank_finite(r)
    }

    fn unrank_finite(&self, mut r: u64) -> Value {
        match &self.kind {
            Kind::Bool => Value::Bool(r != 0),
            Kind::Int { lo, .. } => Value::Int(lo.wrapping_add(r as i64)),
            Kind::Atom(u) => u[r as usize].clone(),
            Kind::Set { elem, rank, .. } => {
                let mut ranks = Vec::new();
                match rank {
                    SetRank::Mask => {
                        while r != 0 {
                            ranks.push(r.trailing_zeros() as u64);
                            r &= r - 1;
                        }
                    }
                    SetRank::Comb { n, by_size } => {
                        let n = *n;
                        // The size: the last k with by_size[k] <= r.
                        let k = by_size.partition_point(|&b| b <= r) - 1;
                        r -= by_size[k];
                        // Combinatorial number system: the i-th largest element
                        // rank is the largest c with C(c, i) <= remaining rank.
                        for i in (1..=k as u64).rev() {
                            let (mut lo, mut hi) = (i - 1, n - 1);
                            while lo < hi {
                                let mid = lo + (hi - lo).div_ceil(2);
                                if binom(mid, i).unwrap_or(u64::MAX) <= r {
                                    lo = mid;
                                } else {
                                    hi = mid - 1;
                                }
                            }
                            r -= binom(lo, i).unwrap();
                            ranks.push(lo);
                        }
                    }
                    SetRank::None => unreachable!("unrank: set shape without finite universe"),
                }
                sorted_set(ranks.into_iter().map(|e| elem.unrank_finite(e)).collect())
            }
            Kind::Fcn { dom, range, witness, key_variants, .. } => {
                debug_assert!(key_variants.is_empty(), "unrank: dynamic key variants have no finite universe");
                let c = range.card.unwrap();
                let vals = mixed_radix(r, dom.iter().map(|_| (range.as_ref(), c)));
                let pairs = dom.iter().cloned().zip(vals).collect();
                match witness {
                    FcnWitness::Enumerated => Value::fcn_with_dom(pairs, FcnDom::Enumerated),
                    FcnWitness::Interval => Value::fcn_with_dom(pairs, FcnDom::Interval),
                    FcnWitness::Dynamic => unreachable!("unrank: dynamic witness has no finite universe"),
                }
            }
            Kind::Record { fields: fs, .. } => {
                let vals = mixed_radix(r, fs.iter().map(|f| (&f.1, f.1.card.unwrap())));
                Value::Record(fs.iter().map(|f| f.0).zip(vals).collect())
            }
            Kind::Tuple { elems: ss, .. } => Value::Tuple(mixed_radix(r, ss.iter().map(|s| (&s.0, s.0.card.unwrap()))).into()),
            Kind::Seq { elem, shorter, .. } => {
                let c = elem.card.unwrap();
                let shorter = shorter.as_ref().expect("unrank: finite sequence shape");
                // The length: the last l with shorter[l] <= r.
                let len = shorter.partition_point(|&b| b <= r) - 1;
                r -= shorter[len];
                Value::Tuple(mixed_radix(r, (0..len).map(|_| (elem.as_ref(), c))).into())
            }
            Kind::Union { arms, base } => {
                let base = base.as_ref().expect("unrank: finite union shape");
                // The last arm starting at or before `r` (empty arms share
                // their base with the next arm, which is the one found).
                let i = base.partition_point(|&b| b <= r) - 1;
                arms[i].unrank_finite(r - base[i])
            }
            Kind::Map { key, range, layout: MapLayout::Dense { universe, .. }, witness, .. } => {
                let c = range.card.unwrap() + 1;
                let mut digits = vec![0u64; *universe as usize];
                for d in digits.iter_mut().rev() {
                    *d = r % c;
                    r /= c;
                }
                let pairs = digits
                    .iter()
                    .enumerate()
                    .filter(|(_, d)| **d > 0)
                    .map(|(k, d)| (key.unrank_finite(k as u64), range.unrank_finite(d - 1)))
                    .collect();
                match witness {
                    FcnWitness::Enumerated => Value::fcn_with_dom(pairs, FcnDom::Enumerated),
                    FcnWitness::Interval => Value::fcn_over_interval_sorted(pairs),
                    FcnWitness::Dynamic => unreachable!("unrank: dynamic witness has no finite universe"),
                }
            }
            Kind::Map { layout: MapLayout::Sorted { .. }, .. } | Kind::Never | Kind::Dyn | Kind::Ref(_) => {
                unreachable!("unrank: shape without finite universe")
            }
        }
    }
}

#[inline]
fn pair_count(v: &Value) -> usize {
    match v {
        Value::Fcn(ps, _) => ps.len(),
        Value::Tuple(es) => es.len(),
        Value::Record(fs) => fs.len(),
        _ => panic!("function value expected"),
    }
}

/// Call `f` on the (key, value) pairs of a function value (tuples and
/// records are functions too), in order, without copying them.
fn for_each_pair(v: &Value, mut f: impl FnMut(&Value, &Value) -> Result<(), Miss>) -> Result<(), Miss> {
    match v {
        Value::Fcn(ps, _) => ps.iter().try_for_each(|(k, x)| f(k, x)),
        Value::Tuple(es) => es.iter().enumerate().try_for_each(|(i, x)| f(&Value::Int(i as i64 + 1), x)),
        Value::Record(fs) => fs.iter().try_for_each(|(k, x)| f(&Value::Str(*k), x)),
        _ => panic!("function value expected"),
    }
}

fn fit_kind<'a>(kind: &Kind, v: Cow<'a, Value>) -> Cow<'a, Value> {
    match kind {
        Kind::Fcn { .. } => fit_repr(true, v),
        Kind::Tuple { .. } | Kind::Seq { .. } | Kind::Record { .. } => fit_repr(false, v),
        _ => v,
    }
}

/// Index of the union arm whose kind and function witness match the
/// (normalized) value `v` (as `shape::arm_for`).
fn arm_for(arms: &[LayoutNode], v: &Value) -> Option<usize> {
    arms.iter().position(|a| match (&a.kind, v) {
        (Kind::Bool, Value::Bool(_))
        | (Kind::Int { .. }, Value::Int(_))
        | (Kind::Atom(_), Value::Str(_) | Value::ModelValue(_))
        | (Kind::Set { .. }, Value::Set(_))
        | (Kind::Seq { .. }, Value::Tuple(_)) => true,
        (Kind::Tuple { elems: ss, .. }, Value::Tuple(vs)) => ss.len() == vs.len(),
        (Kind::Record { fields: fs, .. }, Value::Record(vs)) => fs.len() == vs.len() && fs.iter().zip(vs.iter()).all(|(f, x)| f.0 == x.0),
        (Kind::Fcn { dom, witness, key_variants, .. }, Value::Fcn(ps, d)) => {
            witness.accepts_dom(*d) && fcn_dom_matches_exact(ps, dom, key_variants)
        }
        (Kind::Fcn { dom, witness: FcnWitness::Dynamic, key_variants, .. }, Value::Tuple(vs)) => {
            key_variants.is_empty() && fcn_dom_matches_tuple(dom, vs.len())
        }
        (Kind::Fcn { dom, witness: FcnWitness::Dynamic, key_variants, .. }, Value::Record(fs)) => {
            key_variants.is_empty() && fcn_dom_matches_record(dom, fs)
        }
        (Kind::Map { key, witness, .. }, _) if witness.accepts_map_value(v) => match v {
            Value::Tuple(vs) => (1..=vs.len() as i64).all(|i| key.contains_semantic(&Value::Int(i))),
            Value::Record(fs) => fs.iter().all(|(k, _)| key.contains_semantic(&Value::Str(*k))),
            Value::Fcn(..) => true,
            _ => unreachable!(),
        },
        _ => false,
    })
}

/// Index of the union arm that can hold a value TLA+-equal to `v` (ignoring
/// function-domain construction witnesses; as `shape::arm_for_semantic`).
fn arm_for_semantic(arms: &[LayoutNode], v: &Value) -> Option<usize> {
    let direct = arms.iter().position(|a| match (&a.kind, v) {
        (Kind::Bool, Value::Bool(_))
        | (Kind::Int { .. }, Value::Int(_))
        | (Kind::Atom(_), Value::Str(_) | Value::ModelValue(_))
        | (Kind::Set { .. }, Value::Set(_) | Value::Interval(..))
        | (Kind::Seq { .. }, Value::Tuple(_)) => true,
        (Kind::Tuple { elems: ss, .. }, Value::Tuple(vs)) => ss.len() == vs.len(),
        (Kind::Record { fields: fs, .. }, Value::Record(vs)) => fs.len() == vs.len() && fs.iter().zip(vs.iter()).all(|(f, x)| f.0 == x.0),
        (Kind::Fcn { dom, .. }, Value::Fcn(ps, _)) => same_domain(ps, dom),
        (Kind::Map { key, .. }, Value::Fcn(ps, _)) => ps.iter().all(|(k, _)| key.contains_semantic(k)),
        _ => false,
    });
    direct.or_else(|| match v {
        Value::Tuple(vs) => arms.iter().position(|a| match &a.kind {
            Kind::Map { key, .. } => (1..=vs.len() as i64).all(|i| key.contains_semantic(&Value::Int(i))),
            Kind::Fcn { dom, .. } => fcn_dom_matches_tuple(dom, vs.len()),
            _ => false,
        }),
        Value::Record(fs) => arms.iter().position(|a| match &a.kind {
            Kind::Map { key, .. } => fs.iter().all(|(k, _)| key.contains_semantic(&Value::Str(*k))),
            Kind::Fcn { dom, .. } => fcn_dom_matches_record(dom, fs),
            _ => false,
        }),
        Value::Fcn(..) => v.fcn_canonical().and_then(|c| arm_for_semantic(arms, &c)),
        _ => None,
    })
}

/// Decode a mixed-radix number (first digit most significant).
fn mixed_radix<'a>(mut r: u64, digits: impl DoubleEndedIterator<Item = (&'a LayoutNode, u64)>) -> Vec<Value> {
    let mut out: Vec<Value> = digits
        .rev()
        .map(|(s, c)| {
            let d = r % c;
            r /= c;
            s.unrank_finite(d)
        })
        .collect();
    out.reverse();
    out
}

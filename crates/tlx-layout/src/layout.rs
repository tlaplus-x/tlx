//! Fixed-width encoding of values of a given shape into `u64` words.
//!
//! Encodings are canonical: for values `a`, `b` of shape `s`,
//! `encode(a) == encode(b)` iff `a == b`. Unused words (e.g. past the length
//! of a sequence) are zero.
//!
//! Representation per shape (one or more words):
//! - `Bool`: 0/1. `Int{lo,..}`: `v - lo`. `Atom(U)`: index of `v` in `U`.
//! - `Set` whose element universe has at most `MAX_BITSET_UNIVERSE` elements:
//!   a bitset over the element ranks (see `rank`); otherwise `len` followed
//!   by `max_card` element encodings sorted by rank-compatible order
//!   (lexicographic on encodings), zero-padded.
//! - `Fcn{dom, r}`: the encodings of `f[d]` for `d` in `dom` order.
//! - `Map{key, range}`: a presence bitset over the key ranks, then one slot
//!   per key rank (see `MapDims`).
//! - `Record`: field encodings in field order. `Tuple`: element encodings.
//! - `Seq{max_len}`: `len` then `max_len` element slots (zero-padded).
//! - `Union(arms)`: arm index, then the arm's encoding padded to the widest arm.
//! - `Dyn`: a handle from `dynval::intern`.
//! - `Never`: zero words (no value can be encoded).

use std::sync::Arc;

use crate::layout_tree::LayoutNode;
use crate::pack::PackMode;
pub use crate::pack::{bit_mask, extract_bits, pack_bits, top_level_bits, BitPos, FieldGroup, FieldLayout, FieldLoc, SlotLayout};
use crate::shape::{FcnWitness, Shape, MAX_BITSET_UNIVERSE};
use tlx_value::Value;

/// A value does not fit the layout (speculation failed); the host widens the
/// shape and recompiles. When `store_full` is set, encoding failed because a
/// `Shape::Ref` value store hit its byte budget rather than because the value
/// did not fit the shape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Miss {
    /// Path from the variable to the offending sub-value, for diagnostics.
    pub path: String,
    pub value: Value,
    /// True when the miss was caused by `StoreError::Full` on a `Shape::Ref` slot.
    pub store_full: bool,
}

impl Miss {
    pub(crate) fn new(v: &Value) -> Miss {
        Miss { path: String::new(), value: v.clone(), store_full: false }
    }

    pub(crate) fn store_full(v: &Value) -> Miss {
        Miss { path: String::new(), value: v.clone(), store_full: true }
    }

    /// Prepend a path segment (the error travels from the leaf upwards).
    pub(crate) fn under(mut self, seg: impl std::fmt::Display) -> Miss {
        let mut p = seg.to_string();
        p.push_str(&self.path);
        self.path = p;
        self
    }

    /// For misses reported by `Layout::encode_state`: the index of the
    /// variable whose value did not fit (such paths start with `#<index>`).
    pub fn var_index(&self) -> Option<usize> {
        let rest = self.path.strip_prefix('#')?;
        let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
        rest[..end].parse().ok()
    }
}

/// Layout of a whole state: one shape per variable, with narrow top-level
/// scalars and `<= 63`-bit bitsets packed MSB-first into shared `u64` words.
#[derive(Clone, Debug)]
pub struct Layout {
    pub vars: Vec<Shape>,
    /// Physical storage location of each variable (`FieldLoc::Words` or `FieldLoc::Bits`).
    pub locs: Box<[FieldLoc]>,
    /// `(word_index, used_bitmask)` for every word containing `FieldLoc::Bits`
    /// variables. Unused bits (`!used_bitmask`) must be `0`.
    bit_words: Box<[(usize, u64)]>,
    /// Occupied word-aligned groups in physical word order.
    groups: Box<[FieldGroup]>,
    pub words: usize,
    /// Whether any variable's shape carries a dynamic function-domain witness.
    pub has_dynamic_witness: bool,
    /// The precomputed layout tree of each variable's shape.
    nodes: Vec<LayoutNode>,
}

impl Layout {
    pub fn new(vars: Vec<Shape>) -> Layout {
        let nodes: Vec<LayoutNode> = vars.iter().map(LayoutNode::new).collect();
        let has_dynamic_witness = nodes.iter().any(LayoutNode::has_dynamic_witness);
        let entries: Vec<(Option<u8>, usize)> = vars.iter().zip(&nodes).map(|(s, n)| (top_level_bits(s), n.words())).collect();
        let (locs, words, bit_words, groups) = FieldLayout::pack_entries(&entries, PackMode::Grouped).into_parts();
        Layout { vars, locs, bit_words, groups, words, has_dynamic_witness, nodes }
    }

    /// Build a layout whose physical word/bit positions match `Shape::Tuple(vars)`
    /// exactly (`FieldLayout::of_shapes`), used when canonicalizing a projected
    /// tuple value in place without re-packing.
    pub fn from_tuple_parts(vars: Vec<Shape>) -> Layout {
        let nodes: Vec<LayoutNode> = vars.iter().map(LayoutNode::new).collect();
        let has_dynamic_witness = nodes.iter().any(LayoutNode::has_dynamic_witness);
        let (locs, words, bit_words, groups) = FieldLayout::of_shapes(vars.iter()).into_parts();
        Layout { vars, locs, bit_words, groups, words, has_dynamic_witness, nodes }
    }

    /// Append one extra word-aligned variable at `self.words` without altering
    /// any existing variable's [`FieldLoc`] (used by compiled `VIEW` actions).
    pub fn extend_word_aligned(&self, extra: Shape) -> Layout {
        let extra_node = LayoutNode::new(&extra);
        let extra_words = extra_node.words();
        let mut vars = self.vars.clone();
        let extra_idx = vars.len();
        vars.push(extra);
        let mut nodes = self.nodes.clone();
        let has_dynamic_witness = self.has_dynamic_witness || extra_node.has_dynamic_witness();
        nodes.push(extra_node);
        let mut locs = self.locs.to_vec();
        locs.push(FieldLoc::Words(self.words));
        let mut groups = self.groups.to_vec();
        if extra_words > 0 {
            groups.push(FieldGroup::Word { index: extra_idx, offset: self.words, words: extra_words });
        }
        Layout {
            vars,
            locs: locs.into_boxed_slice(),
            bit_words: self.bit_words.clone(),
            groups: groups.into_boxed_slice(),
            words: self.words.saturating_add(extra_words),
            has_dynamic_witness,
            nodes,
        }
    }

    /// Zero every trailing dynamic function-domain witness word in an encoded
    /// state so semantically equal states have identical canonical words.
    pub fn canonicalize_state(&self, words: &mut [u64]) {
        if !self.has_dynamic_witness {
            return;
        }
        for i in 0..self.nodes.len() {
            self.canonicalize_var(i, words);
        }
    }

    /// Zero any trailing dynamic witness words of variable `i` in `state_words`.
    #[inline]
    pub(crate) fn canonicalize_var(&self, i: usize, state_words: &mut [u64]) {
        if !self.nodes[i].has_dynamic_witness() {
            return;
        }
        if let FieldLoc::Words(o) = self.locs[i] {
            self.nodes[i].canonicalize_words(&mut state_words[o..]);
        }
    }

    /// The layout tree of variable `i`.
    #[inline]
    pub fn node(&self, i: usize) -> &LayoutNode {
        &self.nodes[i]
    }

    /// Physical storage location of variable `i`.
    #[inline]
    pub fn var_loc(&self, i: usize) -> FieldLoc {
        self.locs[i]
    }

    /// Word range of word-aligned variable `i` (`None` if bit-packed).
    #[inline]
    pub fn var_word_range(&self, i: usize) -> Option<std::ops::Range<usize>> {
        match self.locs[i] {
            FieldLoc::Words(o) => Some(o..o + self.nodes[i].words()),
            FieldLoc::Bits(_) => None,
        }
    }

    /// `(word_index, used_bitmask)` for every packed word in this layout.
    #[inline]
    pub fn bit_words(&self) -> &[(usize, u64)] {
        &self.bit_words
    }

    /// Occupied bitmask of packed word `word` (`None` if not a packed word).
    #[inline]
    pub fn packed_word_mask(&self, word: usize) -> Option<u64> {
        self.bit_words.iter().find_map(|&(w, mask)| (w == word).then_some(mask))
    }

    /// Occupied word-aligned groups in physical word order.
    #[inline]
    pub fn word_groups(&self) -> &[FieldGroup] {
        &self.groups
    }

    /// Encode a single variable `i` into `state_words`, preserving sibling
    /// bits when `i` shares a packed word. On `Err(Miss)`, bit-packed sibling
    /// bits remain intact.
    pub fn encode_var(&self, i: usize, v: &Value, state_words: &mut [u64]) -> Result<(), Miss> {
        let n = &self.nodes[i];
        match self.locs[i] {
            FieldLoc::Words(o) => {
                let w = n.words();
                let slot = &mut state_words[o..o + w];
                slot.fill(0);
                n.encode(v, slot)
            }
            FieldLoc::Bits(pos) => {
                let mut tmp = [0u64];
                n.encode(v, &mut tmp)?;
                pos.insert(state_words, tmp[0]);
                Ok(())
            }
        }
    }

    /// Encode a single variable `i` semantically (zeroing dynamic witnesses)
    /// into `state_words`, preserving sibling bits on packed words.
    pub fn encode_var_semantic(&self, i: usize, v: &Value, state_words: &mut [u64]) -> Result<(), Miss> {
        let n = &self.nodes[i];
        match self.locs[i] {
            FieldLoc::Words(o) => {
                let w = n.words();
                let slot = &mut state_words[o..o + w];
                slot.fill(0);
                n.encode_semantic(v, slot)
            }
            FieldLoc::Bits(pos) => {
                let mut tmp = [0u64];
                n.encode_semantic(v, &mut tmp)?;
                pos.insert(state_words, tmp[0]);
                Ok(())
            }
        }
    }

    /// Decode variable `i` from `state_words` (checked).
    pub fn decode_var(&self, i: usize, state_words: &[u64]) -> Value {
        let n = &self.nodes[i];
        match self.locs[i] {
            FieldLoc::Words(o) => n.decode(&state_words[o..]),
            FieldLoc::Bits(pos) => {
                let tmp = [pos.extract(state_words)];
                n.decode(&tmp)
            }
        }
    }

    /// Evaluate a compact progress-measure query directly against variable `i`
    /// in `state_words` without decoding unrelated state variables.
    pub fn eval_var_progress(&self, i: usize, state_words: &[u64], query: tlx_value::ProgressQuery<'_>) -> Result<u64, String> {
        let n = &self.nodes[i];
        match self.locs[i] {
            FieldLoc::Words(o) => n.eval_progress(&state_words[o..], query),
            FieldLoc::Bits(pos) => {
                let tmp = [pos.extract(state_words)];
                n.eval_progress(&tmp, query)
            }
        }
    }

    /// Evaluate a certified POR guard atom directly against variable `i` in
    /// `state_words` without decoding unrelated state variables.
    pub fn eval_var_guard(
        &self,
        i: usize,
        state_words: &[u64],
        path: &[tlx_value::GuardStep],
        pred: &tlx_value::GuardLeafPredicate,
    ) -> bool {
        let n = &self.nodes[i];
        match self.locs[i] {
            FieldLoc::Words(o) => n.eval_guard(&state_words[o..], path, pred),
            FieldLoc::Bits(pos) => {
                let tmp = [pos.extract(state_words)];
                n.eval_guard(&tmp, path, pred)
            }
        }
    }

    /// Decode variable `i` from trusted `state_words`.
    ///
    /// # Safety
    /// Variable `i` in `state_words` must satisfy `LayoutNode::decode_unchecked`'s
    /// valid-encoding and Dyn handle publication contract.
    pub unsafe fn decode_var_unchecked(&self, i: usize, state_words: &[u64]) -> Value {
        let n = &self.nodes[i];
        match self.locs[i] {
            // SAFETY: caller upholds `decode_unchecked`'s contract for variable `i`.
            FieldLoc::Words(o) => unsafe { n.decode_unchecked(&state_words[o..]) },
            FieldLoc::Bits(pos) => {
                let tmp = [pos.extract(state_words)];
                // SAFETY: packed variables are witness-free `<= 63`-bit scalars, bitsets, or fixed-width composites (never `Dyn` or `Ref`).
                unsafe { n.decode_unchecked(&tmp) }
            }
        }
    }

    /// Copy variable `i`'s encoded representation from `src_state` into
    /// `dst_state`, preserving sibling bits in shared packed words.
    #[inline]
    pub fn copy_var(&self, i: usize, src_state: &[u64], dst_state: &mut [u64]) {
        match self.locs[i] {
            FieldLoc::Words(o) => {
                let w = self.nodes[i].words();
                if w > 0 {
                    dst_state[o..o + w].copy_from_slice(&src_state[o..o + w]);
                }
            }
            FieldLoc::Bits(pos) => {
                pos.insert(dst_state, pos.extract(src_state));
            }
        }
    }

    /// Clear variable `i`'s bits/words in `state_words` to `0`, preserving
    /// sibling bits in shared packed words.
    #[inline]
    pub(crate) fn zero_var(&self, i: usize, state_words: &mut [u64]) {
        match self.locs[i] {
            FieldLoc::Words(o) => {
                let w = self.nodes[i].words();
                if w > 0 {
                    state_words[o..o + w].fill(0);
                }
            }
            FieldLoc::Bits(pos) => {
                pos.insert(state_words, 0);
            }
        }
    }

    /// Append variable `i`'s standalone encoded words to `out` (1 extracted
    /// word for `FieldLoc::Bits`, or `node.words()` words for `FieldLoc::Words`).
    #[inline]
    pub fn push_var_words(&self, i: usize, state_words: &[u64], out: &mut Vec<u64>) {
        match self.locs[i] {
            FieldLoc::Words(o) => {
                let w = self.nodes[i].words();
                if w > 0 {
                    out.extend_from_slice(&state_words[o..o + w]);
                }
            }
            FieldLoc::Bits(pos) => out.push(pos.extract(state_words)),
        }
    }

    /// Compare variable `i`'s raw encoded representation between two states.
    #[inline]
    pub fn cmp_var_raw(&self, i: usize, a: &[u64], b: &[u64]) -> std::cmp::Ordering {
        match self.locs[i] {
            FieldLoc::Words(o) => {
                let w = self.nodes[i].words();
                a[o..o + w].cmp(&b[o..o + w])
            }
            FieldLoc::Bits(pos) => pos.extract(a).cmp(&pos.extract(b)),
        }
    }

    /// Check that all unused padding bits in packed words of `state_words` are `0`.
    pub(crate) fn validate_bit_padding(&self, state_words: &[u64]) -> Result<(), String> {
        if state_words.len() < self.words {
            return Err("short encoded state".into());
        }
        for &(w, mask) in self.bit_words.iter() {
            if (state_words[w] & !mask) != 0 {
                return Err("non-zero padding bits in packed state word".into());
            }
        }
        Ok(())
    }

    /// Strict canonical validation of a single variable `i` in `state_words`.
    pub(crate) fn validate_var_canonical(&self, i: usize, state_words: &[u64]) -> Result<(), String> {
        let n = &self.nodes[i];
        match self.locs[i] {
            FieldLoc::Words(o) => n.validate_canonical_words(state_words.get(o..o + n.words()).ok_or("short encoded state")?),
            FieldLoc::Bits(pos) => {
                let w = *state_words.get(pos.word).ok_or("short encoded state")?;
                let raw = [extract_bits(w, pos.shift, pos.bits)];
                n.validate_canonical_words(&raw)
            }
        }
    }

    /// Encode a state (values in variable order) into `out` (length `words`).
    ///
    /// On a miss, `Miss::path` starts with `#<variable index>` (see
    /// `Miss::var_index`) and the contents of `out` are unspecified.
    pub fn encode_state(&self, vals: &[Value], out: &mut [u64]) -> Result<(), Miss> {
        assert_eq!(vals.len(), self.vars.len(), "state has the wrong number of variables");
        let out = &mut out[..self.words];
        out.fill(0);
        for (i, (n, v)) in self.nodes.iter().zip(vals).enumerate() {
            match self.locs[i] {
                FieldLoc::Words(o) => {
                    n.enc(v, &mut out[o..]).map_err(|m| m.under(format_args!("#{i}")))?;
                }
                FieldLoc::Bits(pos) => {
                    let mut tmp = [0u64];
                    n.enc(v, &mut tmp).map_err(|m| m.under(format_args!("#{i}")))?;
                    pos.set_zeroed(out, tmp[0]);
                }
            }
        }
        Ok(())
    }

    pub fn decode_state(&self, words: &[u64]) -> Vec<Value> {
        (0..self.nodes.len()).map(|i| self.decode_var(i, words)).collect()
    }

    /// Check active handles and packed padding bits before accepting external
    /// encoded state words.
    pub fn validate_words(&self, words: &[u64]) -> Result<(), String> {
        self.validate_bit_padding(words)?;
        for (i, n) in self.nodes.iter().enumerate() {
            match self.locs[i] {
                FieldLoc::Words(o) => n.validate_words(words.get(o..).ok_or("short encoded state")?)?,
                FieldLoc::Bits(pos) => {
                    let raw = [pos.extract(words)];
                    n.validate_words(&raw)?;
                }
            }
        }
        Ok(())
    }

    /// Strict canonical validation for checkpoint/external state boundaries:
    /// also rejects non-zero inactive tail, absent map slot words, and unused
    /// packed-word padding bits.
    pub fn validate_canonical_words(&self, words: &[u64]) -> Result<(), String> {
        self.validate_bit_padding(words)?;
        for i in 0..self.nodes.len() {
            self.validate_var_canonical(i, words)?;
        }
        Ok(())
    }

    /// Decode state words from the encoder or trusted generated code.
    ///
    /// # Safety
    /// Each variable must satisfy `LayoutNode::decode_unchecked`'s contract
    /// for this layout, including publication of all active Dyn handles.
    pub unsafe fn decode_state_unchecked(&self, words: &[u64]) -> Vec<Value> {
        // SAFETY: `locs` partition the caller's valid state encoding.
        (0..self.nodes.len()).map(|i| unsafe { self.decode_var_unchecked(i, words) }).collect()
    }
}

/// Size of the element universe if sets of `elem` are encoded as bitsets
/// (`None`: sorted-array representation).
pub fn bitset_universe(elem: &Shape) -> Option<u64> {
    elem.cardinality().filter(|&n| n <= MAX_BITSET_UNIVERSE)
}

/// Dense bitset-indexed encoding of a `Shape::Map` using a precomputed range
/// [`SlotLayout`], avoiding redundant range shape traversals.
pub(crate) fn dense_map_dims_with_slot(key: &Shape, range_slot: SlotLayout, witness: FcnWitness) -> Option<MapDims> {
    if !crate::shape::map_key_ok(key) {
        return None;
    }
    let u = bitset_universe(key)? as usize;
    let dims = MapDims::new(u, range_slot);
    if dims.words().saturating_add(witness.extra_words()) > crate::shape::MAX_MAP_WORDS {
        return None;
    }
    Some(dims)
}

/// Dense bitset-indexed encoding of a `Shape::Map` when `key` has a compact
/// finite universe in TLC order and fits within `MAX_MAP_WORDS` (`None`: use
/// [`SortedMapDims`]).
pub fn dense_map_dims(key: &Shape, range: &Shape, witness: FcnWitness) -> Option<MapDims> {
    dense_map_dims_with_slot(key, SlotLayout::of(range), witness)
}

/// The encoding of a dense map (`Shape::Map`): a presence bitset over the key
/// universe (bit `r` set: the key of rank `r` is in the domain), then one
/// slot per key rank (`slot`, packed MSB-first when sub-word), zero for
/// absent keys. Every executor of encoded maps (the layout functions, the IR
/// executors, the JIT and the generated C) follows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MapDims {
    /// Number of keys (the size of the key universe).
    pub universe: usize,
    /// Words of the presence bitset.
    pub bitset_words: usize,
    /// Layout of each value slot.
    pub slot: SlotLayout,
}

impl MapDims {
    pub fn new(universe: usize, slot: SlotLayout) -> MapDims {
        MapDims { universe, bitset_words: universe.div_ceil(64), slot }
    }

    /// The dimensions of a dense map shape `s` (`None`: not a dense map shape).
    pub fn of(s: &Shape) -> Option<MapDims> {
        let Shape::Map { key, range, witness, .. } = s else { return None };
        dense_map_dims(key, range, *witness)
    }

    /// Words of the bitset and slots (excluding any trailing dynamic witness word).
    #[inline]
    pub fn words(&self) -> usize {
        self.bitset_words.saturating_add(self.slot.array_words(self.universe))
    }

    /// Storage location of the value slot for key rank `r`.
    #[inline]
    pub fn slot_loc(&self, r: usize) -> FieldLoc {
        self.slot.loc(self.bitset_words, r)
    }
}

/// The encoding of a bounded sparse/sorted map (`Shape::Map` when
/// [`dense_map_dims`] is `None`): `[len, k_0, v_0, ..., k_{len-1}, v_{len-1}, 0...]`
/// where entries are sorted strictly ascending by canonical key words
/// (`k_i[..key_words]`), unused slots past `len` are zero-padded, and an
/// optional trailing dynamic witness word sits at `self.words()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SortedMapDims {
    /// Maximum number of entries (`Shape::Map::max_card`).
    pub max_card: usize,
    /// Words per encoded key (`layout::words(key)`).
    pub key_words: usize,
    /// Words per encoded range value (`layout::words(range)`).
    pub range_words: usize,
}

impl SortedMapDims {
    #[inline]
    pub fn new(max_card: usize, key_words: usize, range_words: usize) -> Self {
        Self { max_card, key_words, range_words }
    }

    /// The dimensions of a sorted map shape `s` (`None`: not a sorted map shape).
    pub fn of(s: &Shape) -> Option<SortedMapDims> {
        let Shape::Map { key, range, max_card, witness } = s else { return None };
        if dense_map_dims(key, range, *witness).is_some() {
            return None;
        }
        Some(SortedMapDims::new(*max_card, words(key), words(range)))
    }

    /// Words per `(key, value)` entry.
    #[inline]
    pub fn entry_words(&self) -> usize {
        self.key_words.saturating_add(self.range_words)
    }

    /// Words of the length header and `max_card` entry slots (excluding any
    /// trailing dynamic witness word).
    #[inline]
    pub fn words(&self) -> usize {
        1usize.saturating_add(self.max_card.saturating_mul(self.entry_words()))
    }

    /// Word offset of key `i` (from the start of the map encoding).
    #[inline]
    pub(crate) fn key_offset(&self, i: usize) -> usize {
        1 + i * self.entry_words()
    }

    /// Word offset of range value `i` (from the start of the map encoding).
    #[inline]
    pub(crate) fn val_offset(&self, i: usize) -> usize {
        1 + i * self.entry_words() + self.key_words
    }
}

/// Selected physical representation of a `Shape::Map`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapRepr {
    Dense(MapDims),
    Sorted(SortedMapDims),
}

impl MapRepr {
    pub fn of(s: &Shape) -> Option<Self> {
        let Shape::Map { key, range, max_card, witness } = s else { return None };
        Some(match dense_map_dims(key, range, *witness) {
            Some(d) => Self::Dense(d),
            None => Self::Sorted(SortedMapDims::new(*max_card, words(key), words(range))),
        })
    }

    #[inline]
    pub fn words(&self) -> usize {
        match self {
            Self::Dense(d) => d.words(),
            Self::Sorted(d) => d.words(),
        }
    }
}

/// Number of words used by values of this shape.
pub fn words(s: &Shape) -> usize {
    crate::pack::shape_metrics(s).words
}

/// Total packed state word count matching [`Layout::new`] without building
/// full [`LayoutNode`]s.
pub fn state_words(vars: &[Shape]) -> usize {
    let entries: Vec<(Option<u8>, usize)> = vars.iter().map(|s| (top_level_bits(s), words(s))).collect();
    FieldLayout::pack_entries(&entries, PackMode::Grouped).words
}

/// The word offsets (from `base`) of the value store handles in encodings
/// of `s`: a `Ref` at the top or in fixed positions (record fields, tuple
/// components, fixed-domain function slots). None if `s` holds one at a
/// variable position (in a set, sequence, map or union), where encodings
/// would not be canonical; layouts never build such shapes.
pub fn ref_offsets(s: &Shape, base: usize, out: &mut Vec<usize>) -> Option<()> {
    match s {
        Shape::Ref(_) => out.push(base),
        Shape::Record(fs) => {
            let fl = FieldLayout::of_shapes(fs.iter().map(|(_, f)| f));
            for ((_, f), loc) in fs.iter().zip(fl.locs.iter()) {
                if let FieldLoc::Words(w) = loc {
                    ref_offsets(f, base + *w, out)?;
                }
            }
        }
        Shape::Tuple(es) => {
            let fl = FieldLayout::of_shapes(es.iter());
            for (e, loc) in es.iter().zip(fl.locs.iter()) {
                if let FieldLoc::Words(w) = loc {
                    ref_offsets(e, base + *w, out)?;
                }
            }
        }
        Shape::Fcn { dom, range, .. } => {
            if let SlotLayout::Words(w) = SlotLayout::of_fixed(range, dom.len()) {
                for i in 0..dom.len() {
                    ref_offsets(range, base + i * w, out)?;
                }
            }
        }
        Shape::Set { elem: x, .. } | Shape::Seq { elem: x, .. } | Shape::Map { range: x, .. } if has_ref(x) => return None,
        Shape::Map { key, .. } if has_ref(key) => return None,
        Shape::Union(arms) if arms.iter().any(has_ref) => return None,
        _ => {}
    }
    Some(())
}

/// Whether `s` contains a `Ref`.
pub fn has_ref(s: &Shape) -> bool {
    let mut found = matches!(s, Shape::Ref(_));
    s.for_each_child(|c| found |= has_ref(c));
    found
}

/// The value store of the `Ref`s in `shapes`, if any. A run has one store:
/// panics if the shapes hold `Ref`s of two (a layout mixing runs).
pub fn store_of<'a>(shapes: impl IntoIterator<Item = &'a Shape>) -> Option<crate::store::StoreRef> {
    fn walk(s: &Shape, found: &mut Option<crate::store::StoreRef>) {
        if let Shape::Ref(st) = s {
            match found {
                Some(f) => assert!(f == st, "value store handles of two stores in one run ({:?}, {:?})", f.0, st.0),
                None => *found = Some(st.clone()),
            }
        }
        s.for_each_child(|c| walk(c, found));
    }
    let mut found = None;
    for s in shapes {
        walk(s, &mut found);
    }
    found
}

/// Sort fixed-width `ew`-word chunks from `src` into `dst`.
pub(crate) fn sort_word_chunks(src: &[u64], ew: usize, dst: &mut [u64]) {
    sort_word_entries(src, ew, ew, dst);
}

/// Sort fixed-width `ew`-word entries from `src` into `dst` by their leading
/// `kw`-word keys (`kw <= ew`).
pub(crate) fn sort_word_entries(src: &[u64], ew: usize, kw: usize, dst: &mut [u64]) {
    let mut chunks: Vec<&[u64]> = src.chunks_exact(ew).collect();
    chunks.sort_unstable_by(|a, b| a[..kw].cmp(&b[..kw]));
    for (i, c) in chunks.into_iter().enumerate() {
        dst[i * ew..(i + 1) * ew].copy_from_slice(c);
    }
}

/// Encode `v` into `out[..words(s)]` (later words of `out` are untouched),
/// preserving function-domain construction witnesses.
///
/// Convenience wrapper over [`LayoutNode`]; hot paths and loops should reuse a
/// precomputed [`LayoutNode`] (e.g. via [`Layout::node`]).
pub fn encode(s: &Shape, v: &Value, out: &mut [u64]) -> Result<(), Miss> {
    LayoutNode::new_codec(s).encode(v, out)
}

/// Encode `v` into `out[..words(s)]` ignoring function-domain construction
/// witnesses (for semantic equality/membership probes; trailing dynamic witness
/// words are written as 0).
pub fn encode_semantic(s: &Shape, v: &Value, out: &mut [u64]) -> Result<(), Miss> {
    LayoutNode::new_codec(s).encode_semantic(v, out)
}

/// Decode `words` as a value of shape `s`, validating every active handle and
/// scalar range first. Unranks only present bitset elements and dense-map keys
/// without materializing reusable compound universe tables.
pub fn decode(s: &Shape, words: &[u64]) -> Value {
    LayoutNode::new_codec(s).decode_oneshot(words)
}

/// Decode a trusted encoding of `s` without checking Dyn publication or
/// materializing reusable compound universe tables.
///
/// # Safety
/// `words` must encode a value of `s`; every Dyn handle must satisfy
/// `dynval::lookup_unchecked`'s publication contract.
pub unsafe fn decode_unchecked(s: &Shape, words: &[u64]) -> Value {
    // SAFETY: caller upholds `LayoutNode::decode_unchecked`'s valid-encoding and Dyn publication contract.
    unsafe { LayoutNode::new_codec(s).decode_unchecked_oneshot(words) }
}

/// Whether function pairs `ps` have exactly the domain `dom` (in order).
#[inline]
pub(crate) fn same_domain(ps: &[(Value, Value)], dom: &[Value]) -> bool {
    ps.len() == dom.len()
        && ps.iter().zip(dom).all(|(p, d)| {
            tlx_value::order::self_comparison_is_inert(&p.0)
                && tlx_value::order::self_comparison_is_inert(d)
                && tlx_value::order::certainly_equal(&p.0, d)
        })
}

/// Canonical set value from distinct elements in any order.
pub(crate) fn sorted_set(mut es: Vec<Value>) -> Value {
    if !es.windows(2).all(|w| w[0] < w[1]) {
        es.sort_unstable();
        es.dedup();
    }
    Value::Set(Arc::from(es))
}

/// Rank of `v` within the (finite) universe of shape `s`: a bijection onto
/// `0..cardinality(s)`, monotone w.r.t. TLC order for Bool/Int/Atom/Record/
/// Tuple shapes (mixed radix, first field/element most significant).
///
/// Sets: if `max_card` admits every subset of the element universe, the rank
/// is the bitmask of the element ranks; otherwise subsets are ranked by size
/// (all smaller sizes first), then by the combinatorial number system over
/// the element ranks. Sequences: all shorter sequences first, then mixed
/// radix. Functions: mixed radix in domain order. Unions: the ranks of
/// earlier arms first. Fails (with `Miss`) if `v` is not in `s` or `s` has no
/// finite universe of at most `u64::MAX` values (`cardinality() == None`).
pub fn rank(s: &Shape, v: &Value) -> Result<u64, Miss> {
    LayoutNode::new_codec(s).rank(v)
}

/// Rank of `v` within `s` ignoring function-domain construction witnesses
/// (for membership/lookup probes against sets and map domains).
pub fn rank_semantic(s: &Shape, v: &Value) -> Result<u64, Miss> {
    LayoutNode::new_codec(s).rank_semantic(v)
}

/// Inverse of `rank`. Panics if `s` has no finite universe or
/// `r >= cardinality(s)`.
pub fn unrank(s: &Shape, r: u64) -> Value {
    LayoutNode::new_codec(s).unrank(r)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SetWitness;
    use tlx_value::{FcnDom, Sym};

    #[test]
    fn codec_and_ranking_pin_scalars_sets_and_fcns() {
        let mut atoms = vec![Value::model_value("a"), Value::model_value("b")];
        atoms.sort();
        let atom_shape = Shape::Atom(Arc::from(atoms));

        // 1. Scalars: Bool, Int, Atom
        let mut buf = [0u64; 1];
        encode(&Shape::Bool, &Value::TRUE, &mut buf).unwrap();
        assert_eq!(buf, [1]);
        assert_eq!(decode(&Shape::Bool, &buf), Value::TRUE);
        assert_eq!(rank(&Shape::Bool, &Value::TRUE).unwrap(), 1);
        assert_eq!(unrank(&Shape::Bool, 1), Value::TRUE);

        let int_s = Shape::Int { lo: -2, hi: 3 };
        encode(&int_s, &Value::Int(1), &mut buf).unwrap();
        assert_eq!(buf, [3]);
        assert_eq!(decode(&int_s, &buf), Value::Int(1));
        assert_eq!(rank(&int_s, &Value::Int(1)).unwrap(), 3);
        assert_eq!(unrank(&int_s, 3), Value::Int(1));

        encode(&atom_shape, &Value::model_value("b"), &mut buf).unwrap();
        assert_eq!(buf, [1]);
        assert_eq!(decode(&atom_shape, &buf), Value::model_value("b"));
        assert_eq!(rank(&atom_shape, &Value::model_value("b")).unwrap(), 1);
        assert_eq!(unrank(&atom_shape, 1), Value::model_value("b"));

        // 2. Bitset Set & Sorted-array Set (large element universe)
        let bitset_s = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 3 }), max_card: 4, witness: SetWitness::Enumerated };
        let set_val = Value::set_from(vec![Value::Int(0), Value::Int(2)]).unwrap();
        let mut bset = vec![0u64; words(&bitset_s)];
        encode(&bitset_s, &set_val, &mut bset).unwrap();
        assert_eq!(bset, vec![0b0101]);
        assert_eq!(decode(&bitset_s, &bset), set_val);
        assert_eq!(rank(&bitset_s, &set_val).unwrap(), 0b0101);
        assert_eq!(unrank(&bitset_s, 0b0101), set_val);
        // Interval rejected by strict encode/rank, accepted by semantic variants.
        let iv = Value::Interval(0, 2);
        assert!(encode(&bitset_s, &iv, &mut bset).is_err());
        assert!(rank(&bitset_s, &iv).is_err());
        encode_semantic(&bitset_s, &iv, &mut bset).unwrap();
        assert_eq!(bset, vec![0b0111]);
        assert_eq!(rank_semantic(&bitset_s, &iv).unwrap(), 0b0111);

        let sorted_set_s = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 5000 }), max_card: 3, witness: SetWitness::Enumerated };
        let sset_val = Value::set_from(vec![Value::Int(10), Value::Int(200)]).unwrap();
        let mut sset_w = vec![0u64; words(&sorted_set_s)];
        encode(&sorted_set_s, &sset_val, &mut sset_w).unwrap();
        assert_eq!(sset_w, vec![2, 10, 200, 0]);
        assert_eq!(decode(&sorted_set_s, &sset_w), sset_val);

        // 3. Fcn with Dynamic witness (strict vs semantic) & finite Fcn ranking
        let fcn_dyn = Shape::Fcn {
            dom: Arc::from([Value::Int(1), Value::Int(2)]),
            range: Box::new(Shape::Int { lo: 0, hi: 100 }),
            witness: FcnWitness::Dynamic,
            key_variants: Arc::from([]),
        };
        let f_enum = Value::fcn_with_dom(vec![(Value::Int(1), Value::Int(7)), (Value::Int(2), Value::Int(9))], FcnDom::Enumerated);
        let f_tup = Value::tuple(vec![Value::Int(7), Value::Int(9)]);
        let (mut w_enum, mut w_tup, mut w_sem) = (vec![0u64; words(&fcn_dyn)], vec![0u64; words(&fcn_dyn)], vec![0u64; words(&fcn_dyn)]);
        encode(&fcn_dyn, &f_enum, &mut w_enum).unwrap();
        encode(&fcn_dyn, &f_tup, &mut w_tup).unwrap();
        encode_semantic(&fcn_dyn, &f_enum, &mut w_sem).unwrap();
        assert_ne!(w_enum, w_tup, "strict encode preserves dynamic witness");
        assert_eq!(w_sem, w_tup, "semantic encode zeroes dynamic witness");
        assert_eq!(decode(&fcn_dyn, &w_enum), f_enum);
        assert_eq!(decode(&fcn_dyn, &w_tup), f_tup);

        let fcn_fin = Shape::Fcn {
            dom: Arc::from([Value::Int(1), Value::Int(2)]),
            range: Box::new(Shape::Bool),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let f_bool = Value::fcn_with_dom(vec![(Value::Int(1), Value::TRUE), (Value::Int(2), Value::FALSE)], FcnDom::Enumerated);
        assert_eq!(rank(&fcn_fin, &f_bool).unwrap(), 2);
        assert_eq!(unrank(&fcn_fin, 2), f_bool);
        assert_eq!(rank_semantic(&fcn_fin, &Value::tuple(vec![Value::TRUE, Value::FALSE])).unwrap(), 2);
    }

    #[test]
    fn codec_and_ranking_pin_maps_compounds_and_unions() {
        let mut buf = [0u64; 1];

        // 1. MapRepr::Dense & MapRepr::Sorted (plus kw == 0 DOMAIN miss)
        let dense_map = Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 2 }),
            range: Box::new(Shape::Int { lo: 10, hi: 11 }),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        };
        assert!(matches!(MapRepr::of(&dense_map), Some(MapRepr::Dense(_))));
        let dm_val = Value::fcn_with_dom(vec![(Value::Int(2), Value::Int(11))], FcnDom::Enumerated);
        let mut dm_w = vec![0u64; words(&dense_map)];
        encode(&dense_map, &dm_val, &mut dm_w).unwrap();
        assert_eq!(decode(&dense_map, &dm_w), dm_val);
        let dm_r = rank(&dense_map, &dm_val).unwrap();
        assert_eq!(dm_r, 2); // digits [0, 2] in base 3
        assert_eq!(unrank(&dense_map, dm_r), dm_val);

        let sorted_map = Shape::Map {
            key: Box::new(Shape::Int { lo: 0, hi: 5000 }),
            range: Box::new(Shape::Int { lo: 0, hi: 5000 }),
            max_card: 3,
            witness: FcnWitness::Enumerated,
        };
        assert!(matches!(MapRepr::of(&sorted_map), Some(MapRepr::Sorted(_))));
        let sm_val = Value::fcn_rcd_from_pairs(vec![(Value::Int(100), Value::Int(7)), (Value::Int(5), Value::Int(3))]).unwrap();
        let mut sm_w = vec![0u64; words(&sorted_map)];
        encode(&sorted_map, &sm_val, &mut sm_w).unwrap();
        assert_eq!(sm_w, vec![2, 5, 3, 100, 7, 0, 0]);
        assert_eq!(decode(&sorted_map, &sm_w), sm_val);
        assert_eq!(LayoutNode::new(&sorted_map).decode(&sm_w), sm_val);

        let zero_key_sorted_map = Shape::Map {
            key: Box::new(Shape::Never),
            range: Box::new(Shape::Int { lo: 0, hi: 10 }),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        };
        let mut zk_w = vec![0u64; words(&zero_key_sorted_map)];
        let miss = encode(&zero_key_sorted_map, &sm_val, &mut zk_w).unwrap_err();
        assert_eq!(miss.path, "DOMAIN");
        assert_eq!(miss.value, Value::Int(5));

        // 5. Record, Tuple, Seq, Union
        let rec_s = Shape::Record(Arc::from([(Sym::new("a"), Shape::Bool), (Sym::new("b"), Shape::Int { lo: 0, hi: 2 })]));
        let rec_v = Value::record(vec![(Sym::new("a"), Value::TRUE), (Sym::new("b"), Value::Int(2))]);
        let mut rec_w = vec![0u64; words(&rec_s)];
        encode(&rec_s, &rec_v, &mut rec_w).unwrap();
        assert_eq!(decode(&rec_s, &rec_w), rec_v);
        assert_eq!(rank(&rec_s, &rec_v).unwrap(), 5);
        assert_eq!(unrank(&rec_s, 5), rec_v);

        let seq_s = Shape::Seq { elem: Box::new(Shape::Bool), max_len: 2 };
        let seq_v = Value::tuple(vec![Value::TRUE, Value::FALSE]);
        let mut seq_w = vec![0u64; words(&seq_s)];
        encode(&seq_s, &seq_v, &mut seq_w).unwrap();
        assert_eq!(decode(&seq_s, &seq_w), seq_v);
        assert_eq!(rank(&seq_s, &seq_v).unwrap(), 1 + 2 + 2);
        assert_eq!(unrank(&seq_s, 5), seq_v);

        let union_s = Shape::Bool.join(&Shape::Int { lo: 10, hi: 12 }).join(&sorted_map);
        let mut u_w = vec![0u64; words(&union_s)];
        encode(&union_s, &Value::Int(12), &mut u_w).unwrap();
        assert_eq!(u_w[0], 1);
        assert_eq!(u_w[1], 2);
        assert!(u_w[2..].iter().all(|&w| w == 0));
        assert_eq!(decode(&union_s, &u_w), Value::Int(12));
        encode(&union_s, &sm_val, &mut u_w).unwrap();
        assert_eq!(u_w[0], 2);
        assert_eq!(&u_w[1..], sm_w.as_slice());
        assert_eq!(decode(&union_s, &u_w), sm_val);

        let fin_union = Shape::Bool.join(&Shape::Int { lo: 10, hi: 12 });
        assert_eq!(rank(&fin_union, &Value::Int(12)).unwrap(), 4);
        assert_eq!(unrank(&fin_union, 4), Value::Int(12));

        // 6. Dyn & Ref round trip
        let dyn_v = Value::Interval(1, 3);
        encode(&Shape::Dyn, &dyn_v, &mut buf).unwrap();
        assert_eq!(decode(&Shape::Dyn, &buf), dyn_v);

        let store = crate::store::StoreRef::new(usize::MAX);
        let ref_s = Shape::Ref(store);
        encode(&ref_s, &sm_val, &mut buf).unwrap();
        assert_eq!(decode(&ref_s, &buf), sm_val);
    }

    #[test]
    fn oneshot_decode_skips_compound_universe_materialization() {
        // A 1,024-element compound universe (sequences of length 0..=1023 over {1}):
        // a sparse bitset set or dense map holding only rank 0 must decode without
        // materializing the 1,023 absent sequences.
        let seq_elem = Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 1 }), max_len: 1023 };
        let sparse_set = Shape::Set { elem: Box::new(seq_elem), max_card: 1, witness: SetWitness::Enumerated };
        let empty_seq = Value::tuple(vec![]);
        let set_val = Value::set_from(vec![empty_seq]).unwrap();
        let mut set_words = vec![0u64; words(&sparse_set)];
        encode(&sparse_set, &set_val, &mut set_words).unwrap();
        assert_eq!(set_words[0], 1);
        assert!(set_words[1..].iter().all(|&w| w == 0));

        // 1. Direct sparse bitset set: one-shot leaves element universe table uninitialized.
        let set_node = LayoutNode::new(&sparse_set);
        assert_eq!(set_node.decode_oneshot(&set_words), set_val);
        assert!(!set_node.set_elem().unwrap().universe_cache_initialized());
        assert_eq!(decode(&sparse_set, &set_words), set_val);
        // SAFETY: `set_words` was produced by `encode` for `sparse_set`.
        assert_eq!(unsafe { set_node.decode_unchecked_oneshot(&set_words) }, set_val);
        assert!(!set_node.set_elem().unwrap().universe_cache_initialized());
        // Control: reusable `LayoutNode::decode` still populates the cache.
        assert_eq!(set_node.decode(&set_words), set_val);
        assert!(set_node.set_elem().unwrap().universe_cache_initialized());

        // 2. Sparse dense map with compound keys (1,024-element tuple universe)
        //    + nested inside a Tuple: one-shot skips universe materialization recursively.
        let tuple_key = Shape::Tuple(Arc::from([Shape::Int { lo: 1, hi: 32 }, Shape::Int { lo: 1, hi: 32 }]));
        let sparse_map =
            Shape::Map { key: Box::new(tuple_key), range: Box::new(Shape::Bool), max_card: 1, witness: FcnWitness::Enumerated };
        assert!(matches!(MapRepr::of(&sparse_map), Some(MapRepr::Dense(_))));
        let map_val = Value::fcn_with_dom(vec![(Value::tuple(vec![Value::Int(1), Value::Int(1)]), Value::TRUE)], FcnDom::Enumerated);
        let nested = Shape::Tuple(Arc::from([sparse_map, sparse_set]));
        let nested_val = Value::tuple(vec![map_val, set_val]);
        let mut nested_words = vec![0u64; words(&nested)];
        encode(&nested, &nested_val, &mut nested_words).unwrap();

        let nested_node = LayoutNode::new(&nested);
        assert_eq!(nested_node.decode_oneshot(&nested_words), nested_val);
        assert!(!nested_node.product_child(0).unwrap().map_key_node().unwrap().universe_cache_initialized());
        assert!(!nested_node.product_child(1).unwrap().set_elem().unwrap().universe_cache_initialized());
        assert_eq!(decode(&nested, &nested_words), nested_val);
        // SAFETY: `nested_words` was produced by `encode` for `nested`.
        assert_eq!(unsafe { decode_unchecked(&nested, &nested_words) }, nested_val);
    }
}

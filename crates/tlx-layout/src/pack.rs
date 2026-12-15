//! Sub-word bit-packing schema for fixed-width composite encodings (`Record`,
//! `Tuple`, `Fcn`, `Map`, `Seq`) and top-level state [`Layout`](crate::Layout)s.
//!
//! `tlx-layout` is the single authoritative owner of scalar/bitset/composite
//! bit widths, bit shifts, masks, field locations and homogeneous array slot
//! layouts; lowered IR, the closure executor, C codegen and the Cranelift JIT
//! all consume these descriptors directly without recomputing layout rules.
//!
//! **Universal sub-word invariant (`ARCH-07`):** every shape `s` with
//! `pack_bits(s) == Some(B)` (`1 <= B <= 63`) has `words(s) == 1`, stores all
//! `B` canonical bits in LSB-aligned positions `0..B` with bits `B..64` zeroed,
//! and packs fields MSB-first within `0..B`. Consequently, any enclosing
//! `FieldLoc::Bits(pos)` or `SlotLayout::Bits { bits, top }` extracts and inserts
//! scalars, `<= 63`-bit bitsets, and nested `<= 63`-bit `Record`/`Tuple`/`Fcn`
//! values with identical shift-and-mask operations and zero padding bits.
//! Multi-word composites (`words > 1`) and 64-bit packed words pack fields
//! MSB-first from bit 63 downward; top-level [`Layout`](crate::Layout) packs
//! `<= 63`-bit variables MSB-first into shared `u64` words via `PackMode::Grouped`.

use crate::layout::{bitset_universe, dense_map_dims_with_slot, SortedMapDims};
use crate::shape::FcnWitness;
use crate::Shape;

/// Minimum and maximum bit widths for sub-word packed shapes (`ARCH-07`).
pub const MIN_PACK_BITS: u8 = 1;
pub const MAX_PACK_BITS: u8 = 63;

const _: () = {
    assert!(MIN_PACK_BITS == 1);
    assert!(MAX_PACK_BITS == 63);
    assert!((MAX_PACK_BITS as u32) < u64::BITS);
    assert!(bit_mask(MIN_PACK_BITS) == 1);
    assert!(bit_mask(MAX_PACK_BITS) == (1u64 << 63) - 1);
    // Verify that every sub-word fixed array (1 <= len * bits <= 63) fits in
    // one word under `pw = 64 / bits` so `i / pw == 0` and `i % pw == i`.
    let mut b = MIN_PACK_BITS;
    while b <= MAX_PACK_BITS {
        let pw = 64 / (b as usize);
        let max_len = (MAX_PACK_BITS as usize) / (b as usize);
        assert!(max_len >= 1 && max_len <= pw);
        assert!(max_len.div_ceil(pw) == 1);
        assert!((max_len - 1) / pw == 0);
        b += 1;
    }
};

/// Bit mask of `bits` (`1 <= bits <= 63`) low bits.
#[inline]
pub const fn bit_mask(bits: u8) -> u64 {
    debug_assert!(bits >= 1 && bits <= 63);
    (1u64 << bits) - 1
}

/// Extract a `bits`-wide unsigned field at `shift` from `word`.
#[inline]
pub const fn extract_bits(word: u64, shift: u8, bits: u8) -> u64 {
    (word >> shift) & bit_mask(bits)
}

/// Replace the `bits`-wide field at `shift` in `word` with `val` (masked).
#[inline]
pub const fn insert_bits(word: u64, shift: u8, bits: u8, val: u64) -> u64 {
    let m = bit_mask(bits);
    (word & !(m << shift)) | ((val & m) << shift)
}

/// Number of bits (`1..=63`) required to represent unsigned integers `0..=max_val`
/// where `max_val < (1 << 63)`. Singleton ranges (`max_val == 0`) use `1` bit so
/// every inhabited packed scalar has a non-zero width in `1..=63`.
#[inline]
pub const fn bits_for_max(max_val: u64) -> u8 {
    debug_assert!(max_val < (1u64 << 63));
    if max_val <= 1 {
        1
    } else {
        (64 - max_val.leading_zeros()) as u8
    }
}

/// Sub-word bit width (`0..=63`) when `s` is a packable scalar leaf inside a
/// composite shape, or `None` when `s` requires word-aligned storage (`1` full
/// 64-bit word for full-span `Int`, `Dyn`, `Ref`, or `words(s)` words for
/// composites).
pub fn scalar_bits(s: &Shape) -> Option<u8> {
    match s {
        Shape::Never => Some(0),
        Shape::Bool => Some(1),
        Shape::Atom(u) => {
            if u.is_empty() {
                Some(0)
            } else {
                let max_val = (u.len() - 1) as u64;
                (max_val < (1u64 << 63)).then(|| bits_for_max(max_val))
            }
        }
        Shape::Int { lo, hi } => {
            if hi < lo {
                Some(0)
            } else {
                let span = (*hi as i128 - *lo as i128) as u128;
                (span < (1u128 << 63)).then(|| bits_for_max(span as u64))
            }
        }
        _ => None,
    }
}

/// Combined single-pass sizing metrics for a [`Shape`], avoiding repeated
/// recursive traversals between `pack_bits`, `composite_entry_bits`, and `words`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ShapeMetrics {
    /// Sub-word packable width (`1..=63`) for [`pack_bits`].
    pub(crate) pack_bits: Option<u8>,
    /// Composite entry width (`Some(0)` for zero-storage/uninhabited leaves,
    /// `Some(1..=63)` for `pack_bits`, `None` for word-aligned).
    pub(crate) entry_bits: Option<u8>,
    /// Standalone word count (`layout::words(s)`).
    pub(crate) words: usize,
}

#[inline]
fn slot_layout_of_metrics(m: ShapeMetrics) -> SlotLayout {
    match m.entry_bits {
        Some(0) => SlotLayout::Words(0),
        Some(b) => SlotLayout::bits_msb(b),
        None => SlotLayout::Words(m.words),
    }
}

#[inline]
fn slot_layout_of_fixed_metrics(m: ShapeMetrics, len: usize) -> SlotLayout {
    match m.entry_bits {
        Some(0) => SlotLayout::Words(0),
        Some(b) => {
            let top = match len.checked_mul(b as usize) {
                Some(total) if (MIN_PACK_BITS as usize..=MAX_PACK_BITS as usize).contains(&total) => total as u8,
                _ => 64,
            };
            SlotLayout::Bits { bits: b, top }
        }
        None => SlotLayout::Words(m.words),
    }
}

/// Compute `(pack_bits, entry_bits, words)` in a single `O(nodes(s))` bottom-up pass.
pub(crate) fn shape_metrics(s: &Shape) -> ShapeMetrics {
    match s {
        Shape::Never | Shape::Bool | Shape::Atom(_) | Shape::Int { .. } => {
            let eb = scalar_bits(s);
            ShapeMetrics { pack_bits: eb.filter(|&b| b > 0), entry_bits: eb, words: usize::from(!matches!(s, Shape::Never)) }
        }
        Shape::Dyn | Shape::Ref(_) => ShapeMetrics { pack_bits: None, entry_bits: None, words: 1 },
        Shape::Set { elem, max_card, witness } => {
            let extra = witness.extra_words();
            match bitset_universe(elem) {
                Some(n) => {
                    let pb = (extra == 0 && (MIN_PACK_BITS as u64..=MAX_PACK_BITS as u64).contains(&n)).then_some(n as u8);
                    ShapeMetrics { pack_bits: pb, entry_bits: pb, words: (n.div_ceil(64) as usize).saturating_add(extra) }
                }
                None => {
                    let ew = shape_metrics(elem).words;
                    ShapeMetrics {
                        pack_bits: None,
                        entry_bits: None,
                        words: 1usize.saturating_add(max_card.saturating_mul(ew)).saturating_add(extra),
                    }
                }
            }
        }
        Shape::Record(fs) => product_metrics(fs.iter().map(|(_, f)| f)),
        Shape::Tuple(es) => product_metrics(es.iter()),
        Shape::Fcn { dom, range, witness, key_variants } => {
            let rm = shape_metrics(range);
            let slot = slot_layout_of_fixed_metrics(rm, dom.len());
            let words = slot.array_words(dom.len()).saturating_add(witness.extra_words()).saturating_add(key_variants.len());
            let pb = if *witness != FcnWitness::Dynamic && key_variants.is_empty() && !dom.is_empty() {
                rm.pack_bits
                    .and_then(|b| dom.len().checked_mul(b as usize))
                    .filter(|&total| (MIN_PACK_BITS as usize..=MAX_PACK_BITS as usize).contains(&total))
                    .map(|total| total as u8)
            } else {
                None
            };
            ShapeMetrics { pack_bits: pb, entry_bits: pb, words }
        }
        Shape::Seq { elem, max_len } => {
            let slot = slot_layout_of_metrics(shape_metrics(elem));
            ShapeMetrics { pack_bits: None, entry_bits: None, words: 1usize.saturating_add(slot.array_words(*max_len)) }
        }
        Shape::Map { key, range, max_card, witness } => {
            let rm = shape_metrics(range);
            let payload_words = match dense_map_dims_with_slot(key, slot_layout_of_metrics(rm), *witness) {
                Some(d) => d.words(),
                None => SortedMapDims::new(*max_card, shape_metrics(key).words, rm.words).words(),
            };
            ShapeMetrics { pack_bits: None, entry_bits: None, words: payload_words.saturating_add(witness.extra_words()) }
        }
        Shape::Union(arms) => {
            let max_w = arms.iter().map(|a| shape_metrics(a).words).max().unwrap_or(0);
            ShapeMetrics { pack_bits: None, entry_bits: None, words: 1usize.saturating_add(max_w) }
        }
    }
}

/// Packed word count for a product (`Record` / `Tuple`) given each child's
/// `(entry_bits, words)` from [`shape_metrics`], using the same `InOrderPlacer`
/// state machine as `product_metrics`.
pub(crate) fn product_words(entries: &[(Option<u8>, usize)]) -> usize {
    let mut placer = InOrderPlacer::new();
    let mut sink = CountSink;
    for (index, &(bits, w)) in entries.iter().enumerate() {
        placer.push_entry(index, bits, w, &mut sink);
    }
    placer.finish(&mut sink)
}

fn product_metrics<'a>(shapes: impl IntoIterator<Item = &'a Shape>) -> ShapeMetrics {
    let mut pack_sum: Option<usize> = Some(0);
    let mut placer = InOrderPlacer::new();
    let mut sink = CountSink;
    for (index, c) in shapes.into_iter().enumerate() {
        let m = shape_metrics(c);
        if let Some(sum) = pack_sum {
            if let Some(b) = m.pack_bits {
                let next = sum + b as usize;
                pack_sum = (next <= MAX_PACK_BITS as usize).then_some(next);
            } else if m.words != 0 {
                pack_sum = None;
            }
        }
        placer.push_entry(index, m.entry_bits, m.words, &mut sink);
    }
    let words = placer.finish(&mut sink);
    let pb = pack_sum.filter(|&sum| (MIN_PACK_BITS as usize..=MAX_PACK_BITS as usize).contains(&sum)).map(|sum| sum as u8);
    ShapeMetrics { pack_bits: pb, entry_bits: pb, words }
}

/// Sub-word bit width (`1..=63`) when `s` is a witness-free, `Dyn`/`Ref`-free
/// fixed-width shape whose canonical standalone 1-word encoding fits in
/// LSB-aligned bits `0..b` (with bits `b..64` equal to `0`):
/// - inhabited scalars (`Bool`, `Atom(!empty)`, `Int { lo <= hi }`) in `1..=63` bits,
/// - `<= 63`-bit `Set` bitsets (`1 <= bitset_universe(elem) <= 63`),
/// - `Record` / `Tuple` whose children are all zero-storage or `pack_bits` summing
///   to `1..=63` bits,
/// - fixed-domain `Fcn` (`witness != Dynamic`, `key_variants.is_empty()`) with
///   non-empty domain whose `dom.len() * pack_bits(range)` lies in `1..=63` bits.
pub fn pack_bits(s: &Shape) -> Option<u8> {
    shape_metrics(s).pack_bits
}

/// Sub-word bit width (`0..=63`) when `s` is a packable top-level state
/// variable: any `pack_bits(s)` shape (`1..=63` bits: scalars, bitsets, and
/// nested `Record`/`Tuple`/`Fcn` composites), or `0` for `Shape::Never` and
/// empty-universe bitsets.
///
/// Full-64-bit shapes, uninhabited 1-word scalar shapes (empty `Atom` /
/// `Int { lo > hi }`, whose standalone `words(s)` is 1), multi-word shapes,
/// `Dyn`, `Ref`, and shapes with dynamic witnesses return `None` and stay
/// word-aligned.
pub fn top_level_bits(s: &Shape) -> Option<u8> {
    match s {
        Shape::Never => Some(0),
        Shape::Set { elem, .. } if !s.has_dynamic_witness() && bitset_universe(elem) == Some(0) => Some(0),
        _ => pack_bits(s),
    }
}

/// Position of a sub-word scalar field (`1 <= bits <= 63`, `shift + bits <= 64`)
/// inside a composite encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BitPos {
    pub word: usize,
    pub shift: u8,
    pub bits: u8,
}

impl BitPos {
    #[inline]
    pub const fn new(word: usize, shift: u8, bits: u8) -> Self {
        Self { word, shift, bits }
    }

    #[inline]
    pub const fn mask(self) -> u64 {
        bit_mask(self.bits)
    }

    #[inline]
    pub const fn shifted_mask(self) -> u64 {
        bit_mask(self.bits) << self.shift
    }

    #[inline]
    pub const fn clear_mask(self) -> u64 {
        !self.shifted_mask()
    }

    #[inline]
    pub const fn valid_in(self, total_words: usize) -> bool {
        self.bits >= 1 && self.bits <= 63 && (self.shift as u16 + self.bits as u16) <= 64 && self.word < total_words
    }

    #[inline]
    pub const fn offset_words(self, base_word: usize) -> Self {
        Self { word: base_word.saturating_add(self.word), shift: self.shift, bits: self.bits }
    }

    #[inline]
    pub fn extract(self, words: &[u64]) -> u64 {
        extract_bits(words[self.word], self.shift, self.bits)
    }

    #[inline]
    pub fn insert(self, words: &mut [u64], val: u64) {
        let w = &mut words[self.word];
        *w = insert_bits(*w, self.shift, self.bits, val);
    }

    #[inline]
    pub fn set_zeroed(self, words: &mut [u64], val: u64) {
        words[self.word] |= (val & bit_mask(self.bits)) << self.shift;
    }
}

/// Storage location of a field or element inside a composite encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FieldLoc {
    /// Word-aligned child starting at `word` (`words(child)` words long).
    Words(usize),
    /// Sub-word packed scalar at `BitPos` (`1` word when standalone).
    Bits(BitPos),
}

impl FieldLoc {
    #[inline]
    pub const fn offset_words(self, base_word: usize) -> Self {
        match self {
            FieldLoc::Words(w) => FieldLoc::Words(base_word.saturating_add(w)),
            FieldLoc::Bits(pos) => FieldLoc::Bits(pos.offset_words(base_word)),
        }
    }
}

/// One occupied word-aligned group of fields inside a [`FieldLayout`].
///
/// Zero-storage children (such as `Shape::Never` or an empty tuple/record) are
/// omitted; every `FieldLoc::Bits` sharing physical word `word` is yielded
/// together in a single [`FieldGroup::Packed`] even when zero-storage children
/// sit between them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FieldGroup {
    /// A non-empty word-aligned child at field `index`, occupying `offset..offset + words`.
    Word { index: usize, offset: usize, words: usize },
    /// One packed `u64` word at `word` containing `(field_index, pos)` in field order.
    Packed { word: usize, fields: Box<[(usize, BitPos)]> },
}

/// Packing strategy for [`FieldLayout::pack_entries`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackMode {
    /// Preserve declaration order: consecutive sub-word fields share a word,
    /// flushing on word-aligned fields. Required for composites (`Record`,
    /// `Tuple`, `Fcn`) whose word slices must preserve TLC lexicographic order.
    InOrder,
    /// Group all sub-word (`1..=63`-bit) entries into shared MSB-first words
    /// first (promoting any unshared singleton word to `FieldLoc::Words` to
    /// avoid shift/mask overhead), followed by word-aligned entries in
    /// declaration order. Used by top-level state [`Layout`](crate::Layout).
    Grouped,
    /// Place every entry word-aligned in declaration order without sub-word
    /// packing.
    Unpacked,
}

/// Precomputed field layout of a heterogeneous product (`Record`, `Tuple`),
/// fixed-domain `Fcn`, or top-level state [`Layout`](crate::Layout).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FieldLayout {
    pub locs: Box<[FieldLoc]>,
    pub words: usize,
    /// `(word_index, used_bitmask)` for every word containing at least one
    /// `FieldLoc::Bits` entry. Unused bits (`!used_bitmask`) in these words
    /// must be `0` in every valid encoding.
    pub bit_words: Box<[(usize, u64)]>,
    groups: Box<[FieldGroup]>,
}

trait PackSink {
    fn on_flush(&mut self, word: usize);
    fn on_bits(&mut self, index: usize, pos: BitPos);
    fn on_word(&mut self, index: usize, word: usize, words: usize);
}

struct CountSink;

impl PackSink for CountSink {
    #[inline]
    fn on_flush(&mut self, _: usize) {}
    #[inline]
    fn on_bits(&mut self, _: usize, _: BitPos) {}
    #[inline]
    fn on_word(&mut self, _: usize, _: usize, _: usize) {}
}

struct LayoutSink<'a> {
    promote_singletons: bool,
    cur_packed: Vec<(usize, BitPos)>,
    locs: &'a mut [FieldLoc],
    bit_words: &'a mut Vec<(usize, u64)>,
    groups: &'a mut Vec<FieldGroup>,
}

impl PackSink for LayoutSink<'_> {
    fn on_flush(&mut self, word: usize) {
        if self.cur_packed.is_empty() {
            return;
        }
        if self.promote_singletons && self.cur_packed.len() == 1 {
            let (index, _) = self.cur_packed.pop().unwrap();
            self.locs[index] = FieldLoc::Words(word);
            self.groups.push(FieldGroup::Word { index, offset: word, words: 1 });
        } else {
            let mut mask = 0u64;
            for &(index, pos) in &self.cur_packed {
                self.locs[index] = FieldLoc::Bits(pos);
                mask |= pos.shifted_mask();
            }
            self.bit_words.push((word, mask));
            self.groups.push(FieldGroup::Packed { word, fields: std::mem::take(&mut self.cur_packed).into_boxed_slice() });
        }
    }

    #[inline]
    fn on_bits(&mut self, index: usize, pos: BitPos) {
        self.cur_packed.push((index, pos));
    }

    #[inline]
    fn on_word(&mut self, index: usize, word: usize, words: usize) {
        self.locs[index] = FieldLoc::Words(word);
        if words > 0 {
            self.groups.push(FieldGroup::Word { index, offset: word, words });
        }
    }
}

/// Single-source MSB-first bit-packing state machine shared by `product_metrics`
/// (zero-allocation word counts), `PackMode::InOrder`, and `PackMode::Grouped`.
struct InOrderPlacer {
    cur_word: usize,
    used_bits: u8,
}

impl InOrderPlacer {
    #[inline]
    fn new() -> Self {
        Self { cur_word: 0, used_bits: 0 }
    }

    #[inline]
    fn flush(&mut self, sink: &mut impl PackSink) {
        if self.used_bits > 0 {
            sink.on_flush(self.cur_word);
            self.cur_word = self.cur_word.saturating_add(1);
            self.used_bits = 0;
        }
    }

    #[inline]
    fn push_bits(&mut self, index: usize, bits: u8, sink: &mut impl PackSink) {
        debug_assert!((1..=63).contains(&bits));
        if self.used_bits + bits > 64 {
            self.flush(sink);
        }
        let shift = 64 - self.used_bits - bits;
        sink.on_bits(index, BitPos::new(self.cur_word, shift, bits));
        self.used_bits += bits;
        if self.used_bits == 64 {
            self.flush(sink);
        }
    }

    #[inline]
    fn push_entry(&mut self, index: usize, bits: Option<u8>, w: usize, sink: &mut impl PackSink) {
        match bits {
            Some(0) => sink.on_word(index, self.cur_word, 0),
            Some(b) => self.push_bits(index, b, sink),
            None => {
                if w == 0 {
                    sink.on_word(index, self.cur_word, 0);
                } else {
                    self.flush(sink);
                    sink.on_word(index, self.cur_word, w);
                    self.cur_word = self.cur_word.saturating_add(w);
                }
            }
        }
    }

    #[inline]
    fn finish(mut self, sink: &mut impl PackSink) -> usize {
        self.flush(sink);
        self.cur_word
    }
}

impl FieldLayout {
    /// Pack `(subword_bits, word_count)` entries into `FieldLoc`s using one
    /// canonical MSB-first packer.
    pub fn pack_entries(entries: &[(Option<u8>, usize)], mode: PackMode) -> Self {
        let mut locs = vec![FieldLoc::Words(0); entries.len()];
        let mut bit_words: Vec<(usize, u64)> = Vec::new();
        let mut groups: Vec<FieldGroup> = Vec::new();

        let words = match mode {
            PackMode::InOrder => {
                // Keep singleton packed words as `FieldLoc::Bits` (MSB-aligned in multi-word
                // layouts; LSB-aligned by `align_subword_lsb` in single-word <=63-bit layouts)
                // so homogeneous tuples/records/functions match `SlotLayout::of_fixed` on every
                // length including singleton tails (e.g. 65 Booleans).
                let mut placer = InOrderPlacer::new();
                let mut sink = LayoutSink {
                    promote_singletons: false,
                    cur_packed: Vec::new(),
                    locs: &mut locs,
                    bit_words: &mut bit_words,
                    groups: &mut groups,
                };
                for (index, &(bits, w)) in entries.iter().enumerate() {
                    placer.push_entry(index, bits, w, &mut sink);
                }
                placer.finish(&mut sink)
            }
            PackMode::Grouped => {
                let mut placer = InOrderPlacer::new();
                let mut sink = LayoutSink {
                    promote_singletons: true,
                    cur_packed: Vec::new(),
                    locs: &mut locs,
                    bit_words: &mut bit_words,
                    groups: &mut groups,
                };
                for (index, &(bits, _)) in entries.iter().enumerate() {
                    if let Some(b) = bits {
                        if b > 0 {
                            placer.push_bits(index, b, &mut sink);
                        }
                    }
                }
                let mut cur_word = placer.finish(&mut sink);
                for (index, &(bits, w)) in entries.iter().enumerate() {
                    if bits.is_none() && w > 0 {
                        locs[index] = FieldLoc::Words(cur_word);
                        groups.push(FieldGroup::Word { index, offset: cur_word, words: w });
                        cur_word = cur_word.saturating_add(w);
                    }
                }
                cur_word
            }
            PackMode::Unpacked => {
                let mut cur_word = 0usize;
                for (index, &(_, w)) in entries.iter().enumerate() {
                    locs[index] = FieldLoc::Words(cur_word);
                    if w > 0 {
                        groups.push(FieldGroup::Word { index, offset: cur_word, words: w });
                        cur_word = cur_word.saturating_add(w);
                    }
                }
                cur_word
            }
        };
        FieldLayout { locs: locs.into_boxed_slice(), words, bit_words: bit_words.into_boxed_slice(), groups: groups.into_boxed_slice() }
    }

    /// Shift a single-word `1..=63`-bit packed composite to LSB-aligned bits
    /// `0..total` (preserving MSB-first field order within `0..total`) so its
    /// standalone 1-word encoding matches its sub-word representation inside
    /// any enclosing composite or top-level state word (`ARCH-07`).
    fn align_subword_lsb(&mut self) {
        if self.words != 1 || self.groups.len() != 1 {
            return;
        }
        let FieldGroup::Packed { word: 0, fields } = &mut self.groups[0] else {
            return;
        };
        let total: u8 = fields.iter().map(|&(_, pos)| pos.bits).sum();
        if total == 0 || total >= 64 {
            return;
        }
        let delta = 64 - total;
        for loc in self.locs.iter_mut() {
            if let FieldLoc::Bits(pos) = loc {
                debug_assert_eq!(pos.word, 0);
                pos.shift -= delta;
            }
        }
        for (_, pos) in fields.iter_mut() {
            pos.shift -= delta;
        }
        debug_assert_eq!(self.bit_words.len(), 1);
        self.bit_words[0] = (0, bit_mask(total));
    }

    /// Compute the packed layout of a sequence of composite child shapes.
    pub fn of_shapes<'a>(shapes: impl IntoIterator<Item = &'a Shape>) -> Self {
        let entries: Vec<(Option<u8>, usize)> = shapes
            .into_iter()
            .map(|s| {
                let m = shape_metrics(s);
                (m.entry_bits, m.words)
            })
            .collect();
        let mut fl = Self::pack_entries(&entries, PackMode::InOrder);
        fl.align_subword_lsb();
        fl
    }

    /// Occupied word-aligned groups in physical word order, skipping
    /// zero-storage children and yielding each packed word once.
    #[inline]
    pub fn word_groups(&self) -> &[FieldGroup] {
        &self.groups
    }

    /// Consume into `(locs, words, bit_words, groups)`.
    pub(crate) fn into_parts(self) -> (Box<[FieldLoc]>, usize, Box<[(usize, u64)]>, Box<[FieldGroup]>) {
        (self.locs, self.words, self.bit_words, self.groups)
    }

    /// Field layout of a `Record`, `Tuple` or `Fcn` shape.
    pub fn of_shape(s: &Shape) -> Option<Self> {
        match s {
            Shape::Record(fs) => Some(Self::of_shapes(fs.iter().map(|(_, f)| f))),
            Shape::Tuple(es) => Some(Self::of_shapes(es.iter())),
            Shape::Fcn { dom, range, .. } => Some(Self::of_shapes(std::iter::repeat_n(range.as_ref(), dom.len()))),
            _ => None,
        }
    }
}

/// Slot layout of a homogeneous array (`Fcn`, `Map`, `Seq`, or indexed
/// homogeneous `Tuple` / `Record`).
///
/// For `SlotLayout::Bits { bits, top }` (`1 <= bits <= top <= 64`), element `i`
/// sits at `word = i / (64 / bits)`, `shift = top - ((i % (64 / bits)) + 1) * bits`.
/// Variable-length/multi-word/64-bit arrays use `top = 64`; fixed arrays with
/// `1 <= len * bits = total <= 63` use `top = total`, matching
/// `FieldLayout::of_shapes` bit-for-bit with `word == 0` automatically.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SlotLayout {
    /// Word-aligned elements of `words` `u64`s each (`0` for zero-storage shapes).
    Words(usize),
    /// Sub-word elements of `bits` (`1..=63`) bits, packed MSB-first from bit
    /// `top` (`bits <= top <= 64`) with `64 / bits` elements per `u64` word.
    Bits { bits: u8, top: u8 },
}

impl SlotLayout {
    /// Construct an MSB-aligned (`top = 64`) sub-word slot layout.
    #[inline]
    pub const fn bits_msb(bits: u8) -> Self {
        debug_assert!(bits >= MIN_PACK_BITS && bits <= MAX_PACK_BITS);
        SlotLayout::Bits { bits, top: 64 }
    }

    /// Slot layout for variable-length / sparse homogeneous arrays (`Seq`, `Map`).
    pub fn of(elem: &Shape) -> Self {
        slot_layout_of_metrics(shape_metrics(elem))
    }

    /// Slot layout for fixed-length homogeneous arrays (`Fcn`, homogeneous
    /// `Record` / `Tuple`): sets `top = len * bits` when all `len` elements
    /// pack into `1..=63` LSB-aligned bits of word 0, matching
    /// `FieldLayout::of_shapes(repeat_n(elem, len))` bit-for-bit.
    pub fn of_fixed(elem: &Shape, len: usize) -> Self {
        slot_layout_of_fixed_metrics(shape_metrics(elem), len)
    }

    /// Element bit width for sub-word layouts (`Bits`), else `None`.
    #[inline]
    pub const fn elem_bits(self) -> Option<u8> {
        match self {
            SlotLayout::Words(_) => None,
            SlotLayout::Bits { bits, .. } => Some(bits),
        }
    }

    #[inline]
    pub const fn per_word(bits: u8) -> usize {
        64 / (bits as usize)
    }

    /// Total `u64` words required for `len` element slots.
    #[inline]
    pub const fn array_words(self, len: usize) -> usize {
        match self {
            SlotLayout::Words(w) => len.saturating_mul(w),
            SlotLayout::Bits { bits, .. } => {
                if len == 0 {
                    0
                } else {
                    len.div_ceil(Self::per_word(bits))
                }
            }
        }
    }

    /// `(word_offset, bit_shift)` of 0-based element `i` for `Bits { bits, top }`.
    #[inline]
    pub const fn bit_pos_top(bits: u8, top: u8, i: usize) -> (usize, u8) {
        debug_assert!(bits >= MIN_PACK_BITS && bits <= MAX_PACK_BITS && top >= bits && top <= 64);
        let pw = Self::per_word(bits);
        let word = i / pw;
        let slot = i % pw;
        debug_assert!((slot as u8 + 1) * bits <= top);
        let shift = top - ((slot as u8 + 1) * bits);
        (word, shift)
    }

    /// `(word_offset, bit_shift)` of 0-based element `i` for MSB-aligned `Bits { bits, top: 64 }`.
    #[inline]
    pub const fn bit_pos(bits: u8, i: usize) -> (usize, u8) {
        Self::bit_pos_top(bits, 64, i)
    }

    /// Location of 0-based element `i` starting from `base_word`.
    #[inline]
    pub const fn loc(self, base_word: usize, i: usize) -> FieldLoc {
        match self {
            SlotLayout::Words(w) => FieldLoc::Words(base_word.saturating_add(i.saturating_mul(w))),
            SlotLayout::Bits { bits, top } => {
                let (w, shift) = Self::bit_pos_top(bits, top, i);
                FieldLoc::Bits(BitPos::new(base_word.saturating_add(w), shift, bits))
            }
        }
    }

    #[inline]
    pub fn extract(bits: u8, words: &[u64], i: usize) -> u64 {
        Self::bits_msb(bits).extract_at(words, i)
    }

    #[inline]
    pub fn insert(bits: u8, words: &mut [u64], i: usize, val: u64) {
        Self::bits_msb(bits).insert_at(words, i, val);
    }

    #[inline]
    pub fn set_zeroed(bits: u8, words: &mut [u64], i: usize, val: u64) {
        Self::bits_msb(bits).set_zeroed_at(words, i, val);
    }

    /// Extract 0-based element `i` for `SlotLayout::Bits { bits, top }`.
    #[inline]
    pub fn extract_at(self, words: &[u64], i: usize) -> u64 {
        let SlotLayout::Bits { bits, top } = self else { unreachable!("extract_at on word-aligned SlotLayout") };
        let (w, shift) = Self::bit_pos_top(bits, top, i);
        extract_bits(words[w], shift, bits)
    }

    /// Insert 0-based element `i` for `SlotLayout::Bits { bits, top }`.
    #[inline]
    pub fn insert_at(self, words: &mut [u64], i: usize, val: u64) {
        let SlotLayout::Bits { bits, top } = self else { unreachable!("insert_at on word-aligned SlotLayout") };
        let (w, shift) = Self::bit_pos_top(bits, top, i);
        words[w] = insert_bits(words[w], shift, bits, val);
    }

    /// Write 0-based element `i` into zeroed `words` for `SlotLayout::Bits { bits, top }`.
    #[inline]
    pub fn set_zeroed_at(self, words: &mut [u64], i: usize, val: u64) {
        let SlotLayout::Bits { bits, top } = self else { unreachable!("set_zeroed_at on word-aligned SlotLayout") };
        let (w, shift) = Self::bit_pos_top(bits, top, i);
        words[w] |= (val & bit_mask(bits)) << shift;
    }

    /// Bitmask of bits occupied in word `w` (`0..array_words(active_len)`) when
    /// `0..active_len` elements are active (`top = 64`).
    #[inline]
    pub fn word_active_mask(bits: u8, active_len: usize, w: usize) -> u64 {
        Self::bits_msb(bits).active_mask(active_len, w)
    }

    /// Bitmask of bits occupied in word `w` when `0..active_len` elements are active.
    #[inline]
    pub fn active_mask(self, active_len: usize, w: usize) -> u64 {
        let SlotLayout::Bits { bits, top } = self else { return u64::MAX };
        if top < 64 && w > 0 {
            return 0;
        }
        let start = w * Self::per_word(bits);
        if start >= active_len {
            return 0;
        }
        let total_bits = (active_len - start).min((top / bits) as usize) * (bits as usize);
        if total_bits == 64 {
            u64::MAX
        } else if total_bits == 0 {
            0
        } else {
            ((1u64 << total_bits) - 1) << (top as usize - total_bits)
        }
    }
}

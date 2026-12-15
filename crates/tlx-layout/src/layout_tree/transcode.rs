//! Precomputed layout-to-layout state and value transcoders.
//!
//! When a layout-miss restart widens one or more variable shapes, `EncModel`
//! re-encodes millions of archived states from the old layout into the new
//! layout. Building a [`LayoutTranscoder`] once per `(old, new)` pair moves
//! all shape equality checks, union-arm matching, and atom-index remapping
//! out of the per-state loop, coalesces adjacent unchanged variables into
//! contiguous word copies, and transcodes widened `Union` and sorted `Set`
//! slots directly on words without round-tripping through heap `Value` trees.

use std::cell::RefCell;

use super::{Kind, LayoutNode, MapLayout};
use crate::layout::{BitPos, FieldGroup, FieldLoc, Layout, MapDims, SlotLayout, SortedMapDims};
use crate::shape::{values_exact_eq, FcnWitness, SetWitness};

thread_local! {
    /// Reusable scratch buffer for re-sorting multi-word sorted sets after
    /// element-wise transcoding when the element order changes.
    static SORT_BUF: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
}

/// Precomputed transcoder from an entire `old` [`Layout`] to a `new` [`Layout`].
pub struct LayoutTranscoder {
    old_words: usize,
    new_words: usize,
    steps: Box<[LayoutStep]>,
}

enum LayoutStep {
    /// Contiguous span of unchanged words (word-aligned variables or identical
    /// packed words whose occupied bitmasks match).
    Copy { old_off: usize, new_off: usize, words: usize },
    /// Single packed word whose fields kept identical `(shift, bits)` and shapes
    /// from `old_word`, masked to clear bits from variables that widened out.
    CopyMasked { old_word: usize, new_word: usize, mask: u64 },
    /// Single word-aligned (or zero-word) variable whose layout or location changed.
    TranscodeWord { old_loc: FieldLoc, new_off: usize, new_words: usize, node: NodeTranscoder },
    /// Packed word in `new` whose constituent variables come from differing
    /// locations or shapes in `old`.
    TranscodePacked { new_word: usize, fields: Box<[PackedFieldStep]> },
}

enum PackedFieldStep {
    Copy { old_loc: FieldLoc, new_pos: BitPos },
    Transcode { old_loc: FieldLoc, new_pos: BitPos, node: NodeTranscoder },
}

fn push_copy(steps: &mut Vec<LayoutStep>, old_off: usize, new_off: usize, words: usize) {
    if words == 0 {
        return;
    }
    if let Some(LayoutStep::Copy { old_off: prev_old, new_off: prev_new, words: prev_words }) = steps.last_mut() {
        if *prev_old + *prev_words == old_off && *prev_new + *prev_words == new_off {
            *prev_words += words;
            return;
        }
    }
    steps.push(LayoutStep::Copy { old_off, new_off, words });
}

impl LayoutTranscoder {
    /// Build a reusable transcoder from `old` to `new` (same variable count).
    pub fn new(old: &Layout, new: &Layout) -> Self {
        assert_eq!(old.vars.len(), new.vars.len(), "layout variable count mismatch");
        let mut steps: Vec<LayoutStep> = Vec::with_capacity(new.word_groups().len());
        for group in new.word_groups() {
            match group {
                FieldGroup::Word { index, offset: new_off, words: new_words } => {
                    let i = *index;
                    let old_node = old.node(i);
                    let new_node = new.node(i);
                    let old_loc = old.var_loc(i);
                    if old_node == new_node {
                        if let FieldLoc::Words(old_off) = old_loc {
                            push_copy(&mut steps, old_off, *new_off, *new_words);
                            continue;
                        }
                    }
                    steps.push(LayoutStep::TranscodeWord {
                        old_loc,
                        new_off: *new_off,
                        new_words: *new_words,
                        node: NodeTranscoder::new(old_node, new_node),
                    });
                }
                FieldGroup::Packed { word: new_word, fields } => {
                    let mut same_old_word: Option<usize> = None;
                    let mut all_same_bits = true;
                    let mut new_mask = 0u64;
                    for &(i, new_pos) in fields.iter() {
                        new_mask |= new_pos.shifted_mask();
                        match old.var_loc(i) {
                            FieldLoc::Bits(old_pos)
                                if old_pos.shift == new_pos.shift && old_pos.bits == new_pos.bits && old.node(i) == new.node(i) =>
                            {
                                match same_old_word {
                                    None => same_old_word = Some(old_pos.word),
                                    Some(w) if w == old_pos.word => {}
                                    Some(_) => all_same_bits = false,
                                }
                            }
                            _ => all_same_bits = false,
                        }
                    }
                    if all_same_bits {
                        if let Some(old_word) = same_old_word {
                            if old.packed_word_mask(old_word) == Some(new_mask) {
                                push_copy(&mut steps, old_word, *new_word, 1);
                            } else {
                                steps.push(LayoutStep::CopyMasked { old_word, new_word: *new_word, mask: new_mask });
                            }
                            continue;
                        }
                    }
                    let field_steps: Box<[PackedFieldStep]> = fields
                        .iter()
                        .map(|&(i, new_pos)| {
                            let old_loc = old.var_loc(i);
                            if old.node(i) == new.node(i) {
                                PackedFieldStep::Copy { old_loc, new_pos }
                            } else {
                                PackedFieldStep::Transcode { old_loc, new_pos, node: NodeTranscoder::new(old.node(i), new.node(i)) }
                            }
                        })
                        .collect();
                    steps.push(LayoutStep::TranscodePacked { new_word: *new_word, fields: field_steps });
                }
            }
        }
        // Check any zero-word variables in `new` whose shape changed from `old`
        // (e.g., shrinking a non-empty variable to `Shape::Never` or an empty bitset).
        for i in 0..new.vars.len() {
            if new.node(i).words() == 0 && old.node(i) != new.node(i) {
                steps.push(LayoutStep::TranscodeWord {
                    old_loc: old.var_loc(i),
                    new_off: 0,
                    new_words: 0,
                    node: NodeTranscoder::new(old.node(i), new.node(i)),
                });
            }
        }
        Self { old_words: old.words, new_words: new.words, steps: steps.into() }
    }

    /// Re-encode a state from `old` (`src`) into `new` (`dst`). `dst` need not
    /// be pre-zeroed; every word in `dst[..new_words]` is overwritten or zeroed
    /// before writing. Returns `false` if any variable's value does not fit.
    pub fn transcode(&self, src: &[u64], dst: &mut [u64]) -> bool {
        // SAFETY: `TRUSTED = false` checks handles before materializing them.
        unsafe { self.exec::<false>(src, dst) }
    }

    /// Re-encode a trusted state from `old` (`src`) into `new` (`dst`),
    /// preserving valid active `Dyn`/`Ref` handles. `dst` need not be
    /// pre-zeroed.
    ///
    /// # Safety
    /// `src` must satisfy `Layout::decode_state_unchecked`'s valid-encoding
    /// and handle-publication contract for `old`.
    pub unsafe fn transcode_unchecked(&self, src: &[u64], dst: &mut [u64]) -> bool {
        // SAFETY: caller upholds `decode_state_unchecked`'s contract.
        unsafe { self.exec::<true>(src, dst) }
    }

    unsafe fn exec<const TRUSTED: bool>(&self, src: &[u64], dst: &mut [u64]) -> bool {
        debug_assert!(src.len() >= self.old_words);
        debug_assert!(dst.len() >= self.new_words);
        for step in &self.steps {
            match step {
                LayoutStep::Copy { old_off, new_off, words } => {
                    dst[*new_off..*new_off + *words].copy_from_slice(&src[*old_off..*old_off + *words]);
                }
                LayoutStep::CopyMasked { old_word, new_word, mask } => {
                    dst[*new_word] = src[*old_word] & *mask;
                }
                LayoutStep::TranscodeWord { old_loc, new_off, new_words, node } => {
                    let dst_slice = &mut dst[*new_off..*new_off + *new_words];
                    dst_slice.fill(0);
                    let src_tmp;
                    let src_slice = match *old_loc {
                        FieldLoc::Words(o) => &src[o..],
                        FieldLoc::Bits(pos) => {
                            src_tmp = [pos.extract(src)];
                            &src_tmp[..]
                        }
                    };
                    // SAFETY: active variable slice inherits caller's contract.
                    if !unsafe { node.exec::<TRUSTED>(src_slice, dst_slice) } {
                        return false;
                    }
                }
                LayoutStep::TranscodePacked { new_word, fields } => {
                    dst[*new_word] = 0;
                    for f in fields.iter() {
                        match f {
                            PackedFieldStep::Copy { old_loc, new_pos } => {
                                let raw = match *old_loc {
                                    FieldLoc::Words(o) => src[o],
                                    FieldLoc::Bits(pos) => pos.extract(src),
                                };
                                new_pos.set_zeroed(dst, raw);
                            }
                            PackedFieldStep::Transcode { old_loc, new_pos, node } => {
                                let src_tmp;
                                let src_slice = match *old_loc {
                                    FieldLoc::Words(o) => &src[o..],
                                    FieldLoc::Bits(pos) => {
                                        src_tmp = [pos.extract(src)];
                                        &src_tmp[..]
                                    }
                                };
                                let mut d_buf = [0u64];
                                // SAFETY: active variable slice inherits caller's contract.
                                if !unsafe { node.exec::<TRUSTED>(src_slice, &mut d_buf) } {
                                    return false;
                                }
                                new_pos.set_zeroed(dst, d_buf[0]);
                            }
                        }
                    }
                }
            }
        }
        true
    }
}

/// Precomputed transcoder between two [`LayoutNode`] shapes.
pub struct NodeTranscoder {
    op: NodeOp,
}

#[derive(Clone, Copy)]
enum WitnessOut {
    None,
    Copy { src_word: usize, dst_word: usize },
    Const { dst_word: usize, value: u64 },
}

enum UnionArmOp {
    /// Every value encoded in this old arm deterministically maps to `new_tag`.
    Direct { new_tag: u64, child: NodeTranscoder },
    /// Fall back to decoding the old arm and encoding into the target union.
    DecodeEncode { old_arm: Box<LayoutNode>, new_union: Box<LayoutNode> },
}

enum NodeOp {
    Copy(usize),
    IntShift { lo0: i64, lo1: i64, hi1: i64 },
    AtomMap(Box<[Option<u64>]>),
    Fcn { len: usize, s0: SlotLayout, s1: SlotLayout, range: Box<NodeTranscoder>, witness: WitnessOut },
    Record { fields: Box<[(FieldLoc, FieldLoc, NodeTranscoder)]> },
    Tuple { elems: Box<[(FieldLoc, FieldLoc, NodeTranscoder)]> },
    Seq { max_len: usize, s0: SlotLayout, s1: SlotLayout, elem: Box<NodeTranscoder> },
    Map { u0: u64, u1: u64, shift: i64, d0: MapDims, d1: MapDims, max_card: usize, range: Box<NodeTranscoder>, witness: WitnessOut },
    SortedMapCopy { entry_words: usize, max_card: usize, witness: WitnessOut },
    SortedMap { d0: SortedMapDims, d1: SortedMapDims, key: Box<NodeTranscoder>, range: Box<NodeTranscoder>, witness: WitnessOut },
    SetBitset { words: usize, max_card: usize, witness: WitnessOut },
    SetBitsetShift { n0: u64, n1: u64, shift: i64, max_card: usize, witness: WitnessOut },
    SetBitsetAtomMap { n0: u64, map: Box<[Option<u16>]>, max_card: usize, witness: WitnessOut },
    SortedSetCopy { elem_words: usize, max_card: usize, witness: WitnessOut },
    SortedSet { old_elem_words: usize, new_elem_words: usize, max_card: usize, elem: Box<NodeTranscoder>, witness: WitnessOut },
    Union { arms: Box<[UnionArmOp]> },
    DecodeEncode { old: Box<LayoutNode>, new: Box<LayoutNode> },
}

impl NodeTranscoder {
    /// Compile a reusable transcoder from `old` to `new`.
    pub fn new(old: &LayoutNode, new: &LayoutNode) -> Self {
        Self { op: compile_node(old, new) }
    }

    /// Re-encode `src` (valid for `old`) into zeroed `dst` (at least `new.words()` words).
    pub fn transcode(&self, src: &[u64], dst: &mut [u64]) -> bool {
        // SAFETY: `TRUSTED = false` checks handles before materializing them.
        unsafe { self.exec::<false>(src, dst) }
    }

    /// Re-encode trusted `src` into zeroed `dst`, preserving valid `Dyn`/`Ref` handles.
    ///
    /// # Safety
    /// `src` must satisfy `old.decode_unchecked`'s valid-encoding and
    /// handle-publication contract. `dst` must be zeroed and hold at least
    /// `new.words()` words.
    pub unsafe fn transcode_unchecked(&self, src: &[u64], dst: &mut [u64]) -> bool {
        // SAFETY: caller upholds `decode_unchecked`'s contract.
        unsafe { self.exec::<true>(src, dst) }
    }

    unsafe fn exec<const TRUSTED: bool>(&self, src: &[u64], dst: &mut [u64]) -> bool {
        // SAFETY: recursive active slots inherit caller's contract, or the
        // `TRUSTED = false` instantiation uses checked decoding.
        unsafe {
            match &self.op {
                NodeOp::Copy(w) => {
                    if *w > 0 {
                        dst[..*w].copy_from_slice(&src[..*w]);
                    }
                    true
                }
                NodeOp::IntShift { lo0, lo1, hi1 } => {
                    let v = lo0.wrapping_add(src[0] as i64);
                    dst[0] = v.wrapping_sub(*lo1) as u64;
                    *lo1 <= v && v <= *hi1
                }
                NodeOp::AtomMap(map) => {
                    let Some(mapped) = map.get(src[0] as usize).copied().flatten() else {
                        return false;
                    };
                    dst[0] = mapped;
                    true
                }
                NodeOp::Fcn { len, s0, s1, range, witness } => {
                    for i in 0..*len {
                        if !exec_field::<TRUSTED>(range, src, s0.loc(0, i), dst, s1.loc(0, i)) {
                            return false;
                        }
                    }
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::Record { fields } => fields.iter().all(|(l0, l1, child)| exec_field::<TRUSTED>(child, src, *l0, dst, *l1)),
                NodeOp::Tuple { elems } => elems.iter().all(|(l0, l1, child)| exec_field::<TRUSTED>(child, src, *l0, dst, *l1)),
                NodeOp::Seq { max_len, s0, s1, elem } => {
                    let n = src[0] as usize;
                    dst[0] = src[0];
                    n <= *max_len && (0..n).all(|i| exec_field::<TRUSTED>(elem, src, s0.loc(1, i), dst, s1.loc(1, i)))
                }
                NodeOp::Map { u0, u1, shift, d0, d1, max_card, range, witness } => {
                    let mut count = 0usize;
                    for (wi, &word) in src[..d0.bitset_words].iter().enumerate() {
                        let mut bits = word;
                        while bits != 0 {
                            let r = wi * 64 + bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            if (r as u64) >= *u0 {
                                continue;
                            }
                            count += 1;
                            if count > *max_card {
                                return false;
                            }
                            let Some(q) = usize::try_from(r as i64 + *shift).ok().filter(|&q| (q as u64) < *u1) else {
                                return false;
                            };
                            dst[q / 64] |= 1 << (q % 64);
                            if !exec_field::<TRUSTED>(range, src, d0.slot_loc(r), dst, d1.slot_loc(q)) {
                                return false;
                            }
                        }
                    }
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::SortedMapCopy { entry_words, max_card, witness } => {
                    let n = src[0] as usize;
                    if n > *max_card {
                        return false;
                    }
                    let w = 1 + n * *entry_words;
                    dst[..w].copy_from_slice(&src[..w]);
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::SortedMap { d0, d1, key, range, witness } => {
                    let n = src[0] as usize;
                    if n > d1.max_card {
                        return false;
                    }
                    dst[0] = src[0];
                    if n > 0 {
                        if d1.key_words == 0 {
                            return false;
                        }
                        for i in 0..n {
                            let sk = d0.key_offset(i);
                            let dk = d1.key_offset(i);
                            if !key.exec::<TRUSTED>(&src[sk..], &mut dst[dk..dk + d1.key_words]) {
                                return false;
                            }
                            let sv = d0.val_offset(i);
                            let dv = d1.val_offset(i);
                            if !range.exec::<TRUSTED>(&src[sv..], &mut dst[dv..dv + d1.range_words]) {
                                return false;
                            }
                        }
                        if n > 1 {
                            sort_transcoded_entries(&mut dst[1..1 + n * d1.entry_words()], d1.entry_words(), d1.key_words);
                        }
                    }
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::SetBitset { words, max_card, witness } => {
                    if *words > 0 {
                        dst[..*words].copy_from_slice(&src[..*words]);
                        if src[..*words].iter().map(|x| x.count_ones() as usize).sum::<usize>() > *max_card {
                            return false;
                        }
                    }
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::SetBitsetShift { n0, n1, shift, max_card, witness } => {
                    let w0 = n0.div_ceil(64) as usize;
                    let mut count = 0usize;
                    for (wi, &word) in src[..w0].iter().enumerate() {
                        let mut bits = word;
                        while bits != 0 {
                            let r = wi * 64 + bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            if (r as u64) >= *n0 {
                                continue;
                            }
                            count += 1;
                            if count > *max_card {
                                return false;
                            }
                            let Some(q) =
                                (r as i64).checked_add(*shift).and_then(|v| usize::try_from(v).ok()).filter(|&q| (q as u64) < *n1)
                            else {
                                return false;
                            };
                            dst[q / 64] |= 1u64 << (q % 64);
                        }
                    }
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::SetBitsetAtomMap { n0, map, max_card, witness } => {
                    let w0 = n0.div_ceil(64) as usize;
                    let mut count = 0usize;
                    for (wi, &word) in src[..w0].iter().enumerate() {
                        let mut bits = word;
                        while bits != 0 {
                            let r = wi * 64 + bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            if (r as u64) >= *n0 {
                                continue;
                            }
                            count += 1;
                            if count > *max_card {
                                return false;
                            }
                            let Some(q) = map.get(r).copied().flatten() else {
                                return false;
                            };
                            let q = q as usize;
                            dst[q / 64] |= 1u64 << (q % 64);
                        }
                    }
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::SortedSetCopy { elem_words, max_card, witness } => {
                    let n = src[0] as usize;
                    if n > *max_card {
                        return false;
                    }
                    let w = 1 + n * *elem_words;
                    dst[..w].copy_from_slice(&src[..w]);
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::SortedSet { old_elem_words, new_elem_words, max_card, elem, witness } => {
                    let n = src[0] as usize;
                    if n > *max_card {
                        return false;
                    }
                    dst[0] = src[0];
                    if n > 0 {
                        if *new_elem_words == 0 {
                            return false;
                        }
                        for i in 0..n {
                            let s_start = 1 + i * *old_elem_words;
                            let d_start = 1 + i * *new_elem_words;
                            if !elem.exec::<TRUSTED>(&src[s_start..], &mut dst[d_start..d_start + *new_elem_words]) {
                                return false;
                            }
                        }
                        if n > 1 {
                            sort_transcoded_set(&mut dst[1..1 + n * *new_elem_words], *new_elem_words);
                        }
                    }
                    apply_witness(*witness, src, dst);
                    true
                }
                NodeOp::Union { arms } => {
                    let tag = src[0] as usize;
                    let Some(arm) = arms.get(tag) else {
                        return false;
                    };
                    match arm {
                        UnionArmOp::Direct { new_tag, child } => {
                            dst[0] = *new_tag;
                            child.exec::<TRUSTED>(&src[1..], &mut dst[1..])
                        }
                        UnionArmOp::DecodeEncode { old_arm, new_union } => {
                            let v = if TRUSTED { old_arm.decode_unchecked(&src[1..]) } else { old_arm.decode(&src[1..]) };
                            new_union.encode(&v, dst).is_ok()
                        }
                    }
                }
                NodeOp::DecodeEncode { old, new } => {
                    let v = if TRUSTED { old.decode_unchecked(src) } else { old.decode(src) };
                    new.encode(&v, dst).is_ok()
                }
            }
        }
    }
}

#[inline]
fn apply_witness(witness: WitnessOut, src: &[u64], dst: &mut [u64]) {
    match witness {
        WitnessOut::None => {}
        WitnessOut::Copy { src_word, dst_word } => dst[dst_word] = src[src_word],
        WitnessOut::Const { dst_word, value } => dst[dst_word] = value,
    }
}

#[inline]
unsafe fn exec_field<const TRUSTED: bool>(
    child: &NodeTranscoder,
    src: &[u64],
    old_loc: FieldLoc,
    dst: &mut [u64],
    new_loc: FieldLoc,
) -> bool {
    // SAFETY: active child slots inherit caller's contract; packed bitfields
    // are witness-free <=63-bit scalars, bitsets, or fixed-width composites (never Dyn/Ref handles).
    unsafe {
        let src_tmp;
        let src_slice = match old_loc {
            FieldLoc::Words(o0) => &src[o0..],
            FieldLoc::Bits(p0) => {
                src_tmp = [p0.extract(src)];
                &src_tmp[..]
            }
        };
        match new_loc {
            FieldLoc::Words(o1) => child.exec::<TRUSTED>(src_slice, &mut dst[o1..]),
            FieldLoc::Bits(p1) => {
                let mut d_buf = [0u64];
                if !child.exec::<TRUSTED>(src_slice, &mut d_buf) {
                    return false;
                }
                p1.set_zeroed(dst, d_buf[0]);
                true
            }
        }
    }
}

fn sort_transcoded_set(elems: &mut [u64], elem_words: usize) {
    if elem_words == 1 {
        if elems.windows(2).any(|w| w[0] > w[1]) {
            elems.sort_unstable();
        }
        return;
    }
    let n = elems.len() / elem_words;
    let mut sorted = true;
    for i in 1..n {
        if elems[(i - 1) * elem_words..i * elem_words] > elems[i * elem_words..(i + 1) * elem_words] {
            sorted = false;
            break;
        }
    }
    if !sorted {
        SORT_BUF.with(|b| {
            let mut snap = b.borrow_mut();
            snap.clear();
            snap.extend_from_slice(elems);
            crate::layout::sort_word_chunks(&snap, elem_words, elems);
        });
    }
}

fn sort_transcoded_entries(entries: &mut [u64], entry_words: usize, key_words: usize) {
    let n = entries.len() / entry_words;
    let mut sorted = true;
    for i in 1..n {
        let a = (i - 1) * entry_words;
        let b = i * entry_words;
        if entries[a..a + key_words] > entries[b..b + key_words] {
            sorted = false;
            break;
        }
    }
    if !sorted {
        SORT_BUF.with(|b| {
            let mut snap = b.borrow_mut();
            snap.clear();
            snap.extend_from_slice(entries);
            crate::layout::sort_word_entries(&snap, entry_words, key_words, entries);
        });
    }
}

fn compile_witness(w0: FcnWitness, src_word: usize, w1: FcnWitness, dst_word: usize) -> WitnessOut {
    if w1 != FcnWitness::Dynamic {
        return WitnessOut::None;
    }
    match w0 {
        FcnWitness::Dynamic => WitnessOut::Copy { src_word, dst_word },
        FcnWitness::Enumerated => WitnessOut::Const { dst_word, value: 1 },
        FcnWitness::Interval => WitnessOut::Const { dst_word, value: 0 },
    }
}

fn compile_set_witness(w0: SetWitness, src_word: usize, w1: SetWitness, dst_word: usize) -> WitnessOut {
    if w1 != SetWitness::Dynamic {
        return WitnessOut::None;
    }
    match w0.dynamic_tag() {
        Some(value) => WitnessOut::Const { dst_word, value },
        None => WitnessOut::Copy { src_word, dst_word },
    }
}

fn compile_node(old: &LayoutNode, new: &LayoutNode) -> NodeOp {
    if old == new {
        return NodeOp::Copy(new.words);
    }
    match (&old.kind, &new.kind) {
        (Kind::Int { lo: l0, .. }, Kind::Int { lo: l1, hi: h1 }) => NodeOp::IntShift { lo0: *l0, lo1: *l1, hi1: *h1 },
        (Kind::Atom(u0), Kind::Atom(u1)) => {
            let map = u0.iter().map(|v| u1.binary_search(v).ok().map(|i| i as u64)).collect();
            NodeOp::AtomMap(map)
        }
        (
            Kind::Fcn { dom: d0, range: r0, slot: s0, witness: w0, key_variants: kv0 },
            Kind::Fcn { dom: d1, range: r1, slot: s1, witness: w1, key_variants: kv1 },
        ) if kv0.is_empty() && kv1.is_empty() && values_exact_eq(d0, d1) && (w0 == w1 || *w1 == FcnWitness::Dynamic) => NodeOp::Fcn {
            len: d0.len(),
            s0: *s0,
            s1: *s1,
            range: Box::new(NodeTranscoder::new(r0, r1)),
            witness: compile_witness(*w0, s0.array_words(d0.len()), *w1, s1.array_words(d1.len())),
        },
        (Kind::Record { fields: f0, .. }, Kind::Record { fields: f1, .. })
            if f0.len() == f1.len() && f0.iter().zip(f1.iter()).all(|(a, b)| a.0 == b.0) =>
        {
            let fields = f0.iter().zip(f1.iter()).map(|(a, b)| (a.2, b.2, NodeTranscoder::new(&a.1, &b.1))).collect();
            NodeOp::Record { fields }
        }
        (Kind::Tuple { elems: t0, .. }, Kind::Tuple { elems: t1, .. }) if t0.len() == t1.len() => {
            let elems = t0.iter().zip(t1.iter()).map(|(a, b)| (a.1, b.1, NodeTranscoder::new(&a.0, &b.0))).collect();
            NodeOp::Tuple { elems }
        }
        (Kind::Seq { elem: e0, slot: s0, .. }, Kind::Seq { elem: e1, max_len, slot: s1, .. }) => {
            NodeOp::Seq { max_len: *max_len, s0: *s0, s1: *s1, elem: Box::new(NodeTranscoder::new(e0, e1)) }
        }
        (
            Kind::Map { key: k0, range: r0, layout: MapLayout::Dense { universe: u0, dims: d0 }, witness: w0, .. },
            Kind::Map { key: k1, range: r1, max_card, layout: MapLayout::Dense { universe: u1, dims: d1 }, witness: w1 },
        ) if (w0 == w1 || *w1 == FcnWitness::Dynamic)
            && (k0 == k1 || matches!((&k0.kind, &k1.kind), (Kind::Int { .. }, Kind::Int { .. }))) =>
        {
            let shift = match (&k0.kind, &k1.kind) {
                (Kind::Int { lo: l0, .. }, Kind::Int { lo: l1, .. }) => l0 - l1,
                _ => 0,
            };
            NodeOp::Map {
                u0: *u0,
                u1: *u1,
                shift,
                d0: *d0,
                d1: *d1,
                max_card: *max_card,
                range: Box::new(NodeTranscoder::new(r0, r1)),
                witness: compile_witness(*w0, d0.words(), *w1, d1.words()),
            }
        }
        (
            Kind::Map { key: k0, range: r0, layout: MapLayout::Sorted { dims: d0 }, witness: w0, .. },
            Kind::Map { key: k1, range: r1, max_card, layout: MapLayout::Sorted { dims: d1 }, witness: w1 },
        ) if w0 == w1 || *w1 == FcnWitness::Dynamic => {
            let witness = compile_witness(*w0, d0.words(), *w1, d1.words());
            if k0 == k1 && r0 == r1 {
                NodeOp::SortedMapCopy { entry_words: d0.entry_words(), max_card: *max_card, witness }
            } else {
                NodeOp::SortedMap {
                    d0: *d0,
                    d1: *d1,
                    key: Box::new(NodeTranscoder::new(k0, k1)),
                    range: Box::new(NodeTranscoder::new(r0, r1)),
                    witness,
                }
            }
        }
        (Kind::Set { elem: e0, bitset: b0, witness: w0, .. }, Kind::Set { elem: e1, max_card, bitset: b1, witness: w1, .. })
            if w0 == w1 || *w1 == SetWitness::Dynamic =>
        {
            let src_payload = old.words - w0.extra_words();
            let dst_payload = new.words - w1.extra_words();
            let witness = compile_set_witness(*w0, src_payload, *w1, dst_payload);
            match (b0, b1) {
                (Some(0), Some(_)) => NodeOp::SetBitset { words: 0, max_card: *max_card, witness },
                (Some(n), Some(_)) if e0 == e1 => NodeOp::SetBitset { words: n.div_ceil(64) as usize, max_card: *max_card, witness },
                (Some(n0), Some(n1)) => match (&e0.kind, &e1.kind) {
                    (Kind::Int { lo: l0, .. }, Kind::Int { lo: l1, .. }) => {
                        if *l0 == *l1 && n0 <= n1 {
                            NodeOp::SetBitset { words: n0.div_ceil(64) as usize, max_card: *max_card, witness }
                        } else if let Some(shift) = l0.checked_sub(*l1) {
                            NodeOp::SetBitsetShift { n0: *n0, n1: *n1, shift, max_card: *max_card, witness }
                        } else {
                            NodeOp::DecodeEncode { old: Box::new(old.clone()), new: Box::new(new.clone()) }
                        }
                    }
                    (Kind::Atom(u0), Kind::Atom(u1)) => {
                        let map = u0.iter().map(|v| u1.binary_search(v).ok().and_then(|i| u16::try_from(i).ok())).collect();
                        NodeOp::SetBitsetAtomMap { n0: *n0, map, max_card: *max_card, witness }
                    }
                    _ => NodeOp::DecodeEncode { old: Box::new(old.clone()), new: Box::new(new.clone()) },
                },
                (None, None) if e0 == e1 => NodeOp::SortedSetCopy { elem_words: e0.words, max_card: *max_card, witness },
                (None, None) => NodeOp::SortedSet {
                    old_elem_words: e0.words,
                    new_elem_words: e1.words,
                    max_card: *max_card,
                    elem: Box::new(NodeTranscoder::new(e0, e1)),
                    witness,
                },
                _ => NodeOp::DecodeEncode { old: Box::new(old.clone()), new: Box::new(new.clone()) },
            }
        }
        (Kind::Union { arms: arms0, .. }, Kind::Union { arms: arms1, .. }) => {
            let arms = arms0
                .iter()
                .map(|a0| match static_union_arm(a0, arms1) {
                    Some(j) => UnionArmOp::Direct { new_tag: j as u64, child: NodeTranscoder::new(a0, &arms1[j]) },
                    None => UnionArmOp::DecodeEncode { old_arm: Box::new(a0.clone()), new_union: Box::new(new.clone()) },
                })
                .collect();
            NodeOp::Union { arms }
        }
        _ => NodeOp::DecodeEncode { old: Box::new(old.clone()), new: Box::new(new.clone()) },
    }
}

/// Statically find the unique arm index `j` in `arms1` that `arm_for(arms1, v)`
/// is guaranteed to pick for every value `v` decodable from `a0`, or `None` if
/// an earlier arm in `arms1` could intercept some values or no arm is guaranteed
/// to match.
fn static_union_arm(a0: &LayoutNode, arms1: &[LayoutNode]) -> Option<usize> {
    for (j, a1) in arms1.iter().enumerate() {
        if arm_always_matches(a0, a1) {
            return Some(j);
        }
        if arm_may_overlap(a0, a1) {
            return None;
        }
    }
    None
}

fn arm_always_matches(a0: &LayoutNode, a1: &LayoutNode) -> bool {
    match (&a0.kind, &a1.kind) {
        (Kind::Bool, Kind::Bool)
        | (Kind::Int { .. }, Kind::Int { .. })
        | (Kind::Atom(_), Kind::Atom(_))
        | (Kind::Seq { .. }, Kind::Seq { .. })
        | (Kind::Tuple { .. }, Kind::Seq { .. }) => true,
        (Kind::Set { witness: w0, .. }, Kind::Set { witness: w1, .. }) => w1.accepts(*w0),
        (Kind::Tuple { elems: e0, .. }, Kind::Tuple { elems: e1, .. }) => e0.len() == e1.len(),
        (Kind::Record { fields: f0, .. }, Kind::Record { fields: f1, .. }) => {
            f0.len() == f1.len() && f0.iter().zip(f1.iter()).all(|(a, b)| a.0 == b.0)
        }
        (
            Kind::Fcn { dom: d0, witness: FcnWitness::Enumerated, key_variants: kv0, .. },
            Kind::Fcn { dom: d1, witness: FcnWitness::Enumerated | FcnWitness::Dynamic, key_variants: kv1, .. },
        ) => kv0.is_empty() && kv1.is_empty() && values_exact_eq(d0, d1),
        _ => false,
    }
}

fn arm_may_overlap(a0: &LayoutNode, a1: &LayoutNode) -> bool {
    match (&a0.kind, &a1.kind) {
        (Kind::Bool, Kind::Bool)
        | (Kind::Int { .. }, Kind::Int { .. })
        | (Kind::Atom(_), Kind::Atom(_))
        | (Kind::Set { .. }, Kind::Set { .. }) => true,
        (Kind::Seq { .. }, Kind::Seq { .. } | Kind::Tuple { .. } | Kind::Fcn { witness: FcnWitness::Dynamic, .. } | Kind::Map { .. }) => {
            true
        }
        (Kind::Tuple { elems: e0, .. }, Kind::Tuple { elems: e1, .. }) => e0.len() == e1.len(),
        (Kind::Tuple { .. }, Kind::Seq { .. } | Kind::Fcn { witness: FcnWitness::Dynamic, .. } | Kind::Map { .. }) => true,
        (Kind::Record { fields: f0, .. }, Kind::Record { fields: f1, .. }) => {
            f0.len() == f1.len() && f0.iter().zip(f1.iter()).all(|(a, b)| a.0 == b.0)
        }
        (Kind::Record { .. }, Kind::Fcn { witness: FcnWitness::Dynamic, .. } | Kind::Map { witness: FcnWitness::Dynamic, .. }) => true,
        (Kind::Fcn { witness: FcnWitness::Enumerated, .. }, Kind::Fcn { .. } | Kind::Map { .. }) => true,
        (Kind::Never | Kind::Union { .. } | Kind::Dyn | Kind::Ref(_) | Kind::Fcn { .. } | Kind::Map { .. }, _)
        | (_, Kind::Never | Kind::Union { .. } | Kind::Dyn | Kind::Ref(_)) => true,
        _ => false,
    }
}

/// Re-encode the encoding `src` of a value of layout `old` as layout `new`
/// into `dst` (zeroed): word by word where the encodings correspond (equal
/// shapes, shifted integer ranges, the same structure around them), else
/// through the value. False if the value does not fit `new`.
pub fn transcode(old: &LayoutNode, new: &LayoutNode, src: &[u64], dst: &mut [u64]) -> bool {
    NodeTranscoder::new(old, new).transcode(src, dst)
}

/// Transcode a trusted value, preserving its valid Dyn handles.
///
/// # Safety
/// `src` must satisfy `old.decode_unchecked`'s valid-encoding and publication
/// contract. The destination must have space for `new.words()` words.
pub unsafe fn transcode_unchecked(old: &LayoutNode, new: &LayoutNode, src: &[u64], dst: &mut [u64]) -> bool {
    // SAFETY: caller upholds `decode_unchecked`'s contract.
    unsafe { NodeTranscoder::new(old, new).transcode_unchecked(src, dst) }
}

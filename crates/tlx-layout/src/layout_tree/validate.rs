//! Validation of raw encoded words against a [`LayoutNode`].
//!
//! Checks word counts, scalar ranges, sub-word padding bits, collection bounds,
//! sortedness, and active `Dyn` / `Ref` handles before untrusted words enter
//! `decode_unchecked` or checkpoint/external state admission (`CODE-06`).

use crate::dynval;
use crate::layout::{FieldLoc, SlotLayout};
use crate::shape::{FcnWitness, SetWitness};

use super::{Kind, LayoutNode, MapLayout};

impl LayoutNode {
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

    pub(super) fn validate_words_impl<const STRICT: bool>(&self, words: &[u64]) -> Result<(), String> {
        let words = words.get(..self.words).ok_or("short encoded value")?;
        match &self.kind {
            Kind::Never => Err("no value has shape Never".into()),
            Kind::Bool => (words[0] <= 1).then_some(()).ok_or_else(|| "invalid Bool encoding".into()),
            Kind::Int { lo, hi } => {
                if lo > hi || (words[0] as u128) > (*hi as i128 - *lo as i128) as u128 {
                    Err("Int encoding out of range".into())
                } else {
                    Ok(())
                }
            }
            Kind::Atom(u) => (words[0] < u.len() as u64).then_some(()).ok_or_else(|| "Atom encoding out of range".into()),
            Kind::Dyn => dynval::try_lookup(words[0]).map(|_| ()).ok_or_else(|| "invalid Dyn handle".into()),
            Kind::Ref(store) => store.is_valid(words[0]).then_some(()).ok_or_else(|| "invalid value store handle".into()),
            Kind::Set { elem, max_card, bitset, witness, .. } => self.validate_set::<STRICT>(elem, *max_card, *bitset, *witness, words),
            Kind::Seq { elem, max_len, slot, .. } => validate_seq::<STRICT>(elem, *max_len, *slot, words),
            Kind::Fcn { dom, range, slot, witness, key_variants } => {
                validate_fcn::<STRICT>(dom.len(), range, *slot, *witness, key_variants, words)
            }
            Kind::Map { key, range, max_card, layout, witness } => validate_map::<STRICT>(key, range, *max_card, *layout, *witness, words),
            Kind::Record { fields, bit_words } => {
                validate_bit_words(words, bit_words, "non-zero padding bits in packed record")?;
                for (_, n, loc) in fields.iter() {
                    validate_field::<STRICT>(n, words, *loc)?;
                }
                Ok(())
            }
            Kind::Tuple { elems, bit_words } => {
                validate_bit_words(words, bit_words, "non-zero padding bits in packed tuple")?;
                for (n, loc) in elems.iter() {
                    validate_field::<STRICT>(n, words, *loc)?;
                }
                Ok(())
            }
            Kind::Union { arms, .. } => {
                let i = usize::try_from(words[0]).map_err(|_| "invalid union tag")?;
                let arm = arms.get(i).ok_or("invalid union tag")?;
                arm.validate_words_impl::<STRICT>(&words[1..1 + arm.words])?;
                if STRICT && words[1 + arm.words..].iter().any(|&w| w != 0) {
                    return Err("non-zero union padding words".into());
                }
                Ok(())
            }
        }
    }

    fn validate_set<const STRICT: bool>(
        &self,
        elem: &LayoutNode,
        max_card: usize,
        bitset: Option<u64>,
        witness: SetWitness,
        words: &[u64],
    ) -> Result<(), String> {
        let payload_words = self.words - witness.extra_words();
        let effective_witness = match witness {
            SetWitness::Dynamic => SetWitness::from_dynamic_tag(words[payload_words]).ok_or("invalid set witness")?,
            fixed => fixed,
        };
        let is_interval = effective_witness == SetWitness::Interval;
        if let Some(n) = bitset {
            let rem = (n % 64) as u32;
            if rem != 0 && payload_words > 0 && (words[payload_words - 1] >> rem) != 0 {
                return Err("non-zero padding bits in bitset".into());
            }
            let payload = &words[..payload_words];
            let ones: usize = payload.iter().map(|w| w.count_ones() as usize).sum();
            if ones > max_card {
                return Err("set cardinality exceeds max_card".into());
            }
            if is_interval && ones > 0 && !is_contiguous_bitset(payload, ones) {
                return Err("non-contiguous interval bitset".into());
            }
            return Ok(());
        }
        let n = usize::try_from(words[0]).map_err(|_| "invalid set length")?;
        if n > max_card {
            return Err("invalid set length".into());
        }
        for i in 0..n {
            elem.validate_words_impl::<STRICT>(&words[1 + i * elem.words..])?;
        }
        if is_interval && n > 1 && (elem.words != 1 || (1..n).any(|i| words[1 + i] != words[1 + i - 1].wrapping_add(1))) {
            return Err("non-contiguous interval sorted set".into());
        }
        if STRICT && words[1 + n * elem.words..payload_words].iter().any(|&w| w != 0) {
            return Err("non-zero inactive set tail words".into());
        }
        Ok(())
    }
}

fn is_contiguous_bitset(payload: &[u64], ones: usize) -> bool {
    let Some(first) = payload.iter().position(|&w| w != 0) else {
        return true;
    };
    let last = payload.iter().rposition(|&w| w != 0).unwrap();
    let lo_bit = first * 64 + payload[first].trailing_zeros() as usize;
    let hi_bit = last * 64 + (63 - payload[last].leading_zeros() as usize);
    hi_bit - lo_bit + 1 == ones
}

#[inline]
fn validate_bit_words(words: &[u64], bit_words: &[(usize, u64)], msg: &str) -> Result<(), String> {
    for &(w, mask) in bit_words {
        if (words[w] & !mask) != 0 {
            return Err(msg.into());
        }
    }
    Ok(())
}

#[inline]
fn validate_field<const STRICT: bool>(node: &LayoutNode, words: &[u64], loc: FieldLoc) -> Result<(), String> {
    match loc {
        FieldLoc::Words(o) => node.validate_words_impl::<STRICT>(&words[o..]),
        FieldLoc::Bits(pos) => node.validate_words_impl::<STRICT>(&[pos.extract(words)]),
    }
}

fn validate_packed_slots<const STRICT: bool>(
    elem: &LayoutNode,
    slot: SlotLayout,
    len: usize,
    data: &[u64],
    pad_msg: &str,
) -> Result<(), String> {
    for (w, &word) in data.iter().enumerate() {
        if (word & !slot.active_mask(len, w)) != 0 {
            return Err(pad_msg.into());
        }
    }
    for i in 0..len {
        elem.validate_words_impl::<STRICT>(&[slot.extract_at(data, i)])?;
    }
    Ok(())
}

fn validate_seq<const STRICT: bool>(elem: &LayoutNode, max_len: usize, slot: SlotLayout, words: &[u64]) -> Result<(), String> {
    let n = usize::try_from(words[0]).map_err(|_| "invalid sequence length")?;
    if n > max_len {
        return Err("invalid sequence length".into());
    }
    match slot {
        SlotLayout::Words(ew) => {
            for i in 0..n {
                elem.validate_words_impl::<STRICT>(&words[1 + i * ew..])?;
            }
            if STRICT && words[1 + n * ew..].iter().any(|&w| w != 0) {
                return Err("non-zero inactive sequence tail words".into());
            }
        }
        SlotLayout::Bits { .. } => validate_packed_slots::<STRICT>(elem, slot, n, &words[1..], "non-zero padding bits in packed sequence")?,
    }
    Ok(())
}

fn validate_fcn<const STRICT: bool>(
    dom_len: usize,
    range: &LayoutNode,
    slot: SlotLayout,
    witness: FcnWitness,
    key_variants: &[(usize, std::sync::Arc<[tlx_value::Value]>)],
    words: &[u64],
) -> Result<(), String> {
    let payload_words = slot.array_words(dom_len);
    match slot {
        SlotLayout::Words(rw) => {
            for i in 0..dom_len {
                range.validate_words_impl::<STRICT>(&words[i * rw..])?;
            }
        }
        SlotLayout::Bits { .. } => {
            validate_packed_slots::<STRICT>(range, slot, dom_len, &words[..payload_words], "non-zero padding bits in packed function")?;
        }
    }
    if witness == FcnWitness::Dynamic && words[payload_words] > 1 {
        return Err("invalid function witness".into());
    }
    let kv_base = payload_words + witness.extra_words();
    for (kv_slot, (_, variants)) in key_variants.iter().enumerate() {
        if words[kv_base + kv_slot] >= variants.len() as u64 {
            return Err("invalid function key variant".into());
        }
    }
    Ok(())
}

fn validate_map<const STRICT: bool>(
    key: &LayoutNode,
    range: &LayoutNode,
    max_card: usize,
    layout: MapLayout,
    witness: FcnWitness,
    words: &[u64],
) -> Result<(), String> {
    match layout {
        MapLayout::Dense { universe, dims } => {
            let rem = (universe % 64) as u32;
            if rem != 0 && dims.bitset_words > 0 && (words[dims.bitset_words - 1] >> rem) != 0 {
                return Err("non-zero padding bits in map domain".into());
            }
            let ones: usize = words[..dims.bitset_words].iter().map(|w| w.count_ones() as usize).sum();
            if ones > max_card {
                return Err("map cardinality exceeds max_card".into());
            }
            match dims.slot {
                SlotLayout::Words(rw) => {
                    for r in 0..universe as usize {
                        let start = dims.bitset_words + r * rw;
                        if words[r / 64] >> (r % 64) & 1 != 0 {
                            range.validate_words_impl::<STRICT>(&words[start..])?;
                        } else if STRICT && words[start..start + rw].iter().any(|&w| w != 0) {
                            return Err("non-zero absent map slot words".into());
                        }
                    }
                }
                SlotLayout::Bits { .. } => {
                    let data = &words[dims.bitset_words..dims.words()];
                    let mut active_masks = vec![0u64; data.len()];
                    for r in 0..universe as usize {
                        if words[r / 64] >> (r % 64) & 1 != 0 {
                            let FieldLoc::Bits(pos) = dims.slot.loc(0, r) else { unreachable!() };
                            active_masks[pos.word] |= pos.shifted_mask();
                            range.validate_words_impl::<STRICT>(&[dims.slot.extract_at(data, r)])?;
                        }
                    }
                    for (&word, &mask) in data.iter().zip(active_masks.iter()) {
                        if (word & !mask) != 0 {
                            return Err("non-zero padding or absent-slot bits in packed map".into());
                        }
                    }
                }
            }
            if witness == FcnWitness::Dynamic && words[dims.words()] > 1 {
                return Err("invalid function witness".into());
            }
        }
        MapLayout::Sorted { dims } => {
            let n = usize::try_from(words[0]).map_err(|_| "invalid map length")?;
            if n > max_card {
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
            if witness == FcnWitness::Dynamic && words[dims.words()] > 1 {
                return Err("invalid function witness".into());
            }
        }
    }
    Ok(())
}

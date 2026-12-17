//! Straight-line 64-bit word permutation kernels ([`WordPerm`]).
//!
//! Compiles any single-word, witness-free, `Dyn`/`Ref`-free [`PermPlan`]
//! (standalone or [`FieldGroup::Packed`](crate::pack::FieldGroup::Packed)) into
//! invariant `fixed_mask` bits, coalesced signed bit-shifts, MSB-ordered
//! deduplicated `[u8; 256]` byte-gather LUTs, and wide (`> 8`-bit) atom lookups.

use std::cmp::Reverse;
use std::collections::HashMap;
use std::hash::Hash;
use std::mem::{align_of, offset_of, size_of};
use std::sync::Arc;

use crate::pack::{bit_mask, bits_for_max, BitPos};

use super::{FlatOp, PermPlan};

/// Signed bit-shift operation in a [`WordPerm`] (`tlx_shift_op` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShiftOp {
    pub src_mask: u64,
    pub shift: i8,
    pub _pad: [u8; 7],
}

/// 8-bit byte-gather LUT operation in a [`WordPerm`] (`tlx_byte_lut_op` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ByteLutOp {
    pub lut_idx: u32,
    pub src_shift: u8,
    pub mask: u8,
    pub dst_shift: u8,
    pub _pad: u8,
}

/// Wide (`> 8`-bit) atom lookup operation in a [`WordPerm`] (`tlx_wide_atom_op` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WideAtomOp {
    pub mask: u64,
    pub data_offset: u32,
    pub data_len: u32,
    pub src_shift: u8,
    pub dst_shift: u8,
    pub _pad: [u8; 6],
}

/// Straight-line permutation kernel for one 64-bit word (`tlx_word_perm` in `tlx_abi.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WordPerm {
    pub fixed_mask: u64,
    pub shifts_off: u32,
    pub lut8s_off: u32,
    pub wide_off: u32,
    pub shifts_len: u8,
    pub lut8s_len: u8,
    pub wide_len: u8,
    pub _pad: u8,
}

const _: () = {
    assert!(size_of::<ShiftOp>() == 16 && align_of::<ShiftOp>() == 8);
    assert!(offset_of!(ShiftOp, src_mask) == 0);
    assert!(offset_of!(ShiftOp, shift) == 8);

    assert!(size_of::<ByteLutOp>() == 8 && align_of::<ByteLutOp>() == 4);
    assert!(offset_of!(ByteLutOp, lut_idx) == 0);
    assert!(offset_of!(ByteLutOp, src_shift) == 4);
    assert!(offset_of!(ByteLutOp, mask) == 5);
    assert!(offset_of!(ByteLutOp, dst_shift) == 6);

    assert!(size_of::<WideAtomOp>() == 24 && align_of::<WideAtomOp>() == 8);
    assert!(offset_of!(WideAtomOp, mask) == 0);
    assert!(offset_of!(WideAtomOp, data_offset) == 8);
    assert!(offset_of!(WideAtomOp, data_len) == 12);
    assert!(offset_of!(WideAtomOp, src_shift) == 16);
    assert!(offset_of!(WideAtomOp, dst_shift) == 17);

    assert!(size_of::<WordPerm>() == 24 && align_of::<WordPerm>() == 8);
    assert!(offset_of!(WordPerm, fixed_mask) == 0);
    assert!(offset_of!(WordPerm, shifts_off) == 8);
    assert!(offset_of!(WordPerm, lut8s_off) == 12);
    assert!(offset_of!(WordPerm, wide_off) == 16);
    assert!(offset_of!(WordPerm, shifts_len) == 20);
    assert!(offset_of!(WordPerm, lut8s_len) == 21);
    assert!(offset_of!(WordPerm, wide_len) == 22);
};

impl WordPerm {
    pub const IDENTITY: Self =
        Self { fixed_mask: u64::MAX, shifts_off: 0, lut8s_off: 0, wide_off: 0, shifts_len: 0, lut8s_len: 0, wide_len: 0, _pad: 0 };

    #[inline(always)]
    pub fn eval(&self, pool: &WordPermPool, src: u64) -> u64 {
        self.eval_impl::<false>(pool, src, u64::MAX).unwrap_or(0)
    }

    /// Evaluate on `src`, aborting as soon as monotone `acc > best`.
    #[inline(always)]
    pub fn eval_le(&self, pool: &WordPermPool, src: u64, best: u64) -> Option<u64> {
        self.eval_impl::<true>(pool, src, best)
    }

    #[inline(always)]
    fn eval_impl<const PRUNE: bool>(&self, pool: &WordPermPool, src: u64, best: u64) -> Option<u64> {
        let mut acc = src & self.fixed_mask;
        if PRUNE && acc > best {
            return None;
        }
        if self.shifts_len != 0 {
            let (s0, n) = (self.shifts_off as usize, self.shifts_len as usize);
            for op in &pool.shifts[s0..s0 + n] {
                let b = src & op.src_mask;
                acc |= if op.shift > 0 { b << (op.shift as u32) } else { b >> ((-op.shift) as u32) };
            }
            if PRUNE && acc > best {
                return None;
            }
        }
        if self.lut8s_len != 0 {
            let (l0, n) = (self.lut8s_off as usize, self.lut8s_len as usize);
            let data = pool.lut8_data.as_slice();
            for op in &pool.lut8s[l0..l0 + n] {
                acc |= (data[op.lut_idx as usize][((src >> op.src_shift) as u8 & op.mask) as usize] as u64) << op.dst_shift;
                if PRUNE && acc > best {
                    return None;
                }
            }
        }
        if self.wide_len != 0 {
            let (w0, n) = (self.wide_off as usize, self.wide_len as usize);
            for op in &pool.wide_ops[w0..w0 + n] {
                let base = op.data_offset as usize;
                let len = op.data_len as usize;
                let idx = ((src >> op.src_shift) & op.mask) as usize;
                acc |= pool.wide_data[base..base + len][idx] << op.dst_shift;
                if PRUNE && acc > best {
                    return None;
                }
            }
        }
        Some(acc)
    }
}

/// Shared flat backing storage for compiled [`WordPerm`]s.
#[derive(Default)]
pub struct WordPermPool {
    shifts: Vec<ShiftOp>,
    lut8s: Vec<ByteLutOp>,
    lut8_data: Vec<[u8; 256]>,
    wide_ops: Vec<WideAtomOp>,
    wide_data: Vec<u64>,
}

impl WordPermPool {
    #[inline(always)]
    pub fn shifts(&self) -> &[ShiftOp] {
        &self.shifts
    }

    #[inline(always)]
    pub fn lut8s(&self) -> &[ByteLutOp] {
        &self.lut8s
    }

    #[inline(always)]
    pub fn lut8_data(&self) -> &[[u8; 256]] {
        &self.lut8_data
    }

    #[inline(always)]
    pub fn wide_ops(&self) -> &[WideAtomOp] {
        &self.wide_ops
    }

    #[inline(always)]
    pub fn wide_data(&self) -> &[u64] {
        &self.wide_data
    }

    pub fn retained_bytes(&self) -> usize {
        size_of::<Self>()
            + self.shifts.capacity() * size_of::<ShiftOp>()
            + self.lut8s.capacity() * size_of::<ByteLutOp>()
            + self.lut8_data.capacity() * size_of::<[u8; 256]>()
            + self.wide_ops.capacity() * size_of::<WideAtomOp>()
            + self.wide_data.capacity() * size_of::<u64>()
    }
}

/// Incremental builder for a deduplicated [`WordPermPool`].
#[derive(Default)]
pub struct WordPermBuilder {
    pool: WordPermPool,
    lut8_intern: HashMap<[u8; 256], u32>,
    wide_intern: HashMap<Arc<[u64]>, (u32, u32)>,
}

enum LeafKind<'a> {
    Copy,
    Atom(&'a [u64]),
    Perm([u8; 8], u8),
}
struct Leaf<'a>(u8, u8, u8, LeafKind<'a>);

struct Stage<'a> {
    fixed: u64,
    shifts: [u64; 127],
    leaves: Vec<Leaf<'a>>,
    wide: Vec<(u8, u64, u8, Arc<[u64]>)>,
}

impl<'a> Stage<'a> {
    fn mv(&mut self, mask: u64, delta: i8) {
        if delta == 0 {
            self.fixed |= mask;
        } else {
            self.shifts[(delta + 63) as usize] |= mask;
        }
    }

    fn copy(&mut self, ss: u8, ds: u8, b: u8) {
        self.mv(if b == 64 { u64::MAX } else { bit_mask(b) << ss }, ds as i8 - ss as i8);
    }

    fn atom(&mut self, ss: u8, ds: u8, b: u8, map: &'a Arc<[u64]>) -> Option<()> {
        let eff = if b == 64 { bits_for_max((map.len().checked_sub(1)?) as u64) } else { b };
        if eff <= 8 && map.len() <= 256 && map.iter().all(|&v| v < (1u64 << eff)) {
            self.leaves.push(Leaf(ss, ds, eff, LeafKind::Atom(map)));
        } else {
            self.wide.push((ss, if b == 64 { u64::MAX } else { bit_mask(b) }, ds, Arc::clone(map)));
        }
        Some(())
    }

    fn bitperm(&mut self, ss: u8, ds: u8, bits: u8, len: usize, dst_of: impl Fn(usize) -> usize) -> Option<()> {
        if len > bits as usize || (0..len).any(|r| dst_of(r) >= bits as usize) {
            return None;
        }
        if (1..=8).contains(&len) && bits <= 8 && (0..len).all(|r| dst_of(r) < 8) {
            let mut arr = [0u8; 8];
            (0..len).for_each(|r| arr[r] = dst_of(r) as u8);
            self.leaves.push(Leaf(ss, ds, bits, LeafKind::Perm(arr, len as u8)));
        } else {
            (0..len).for_each(|r| self.mv(1u64 << (ss + r as u8), (ds + dst_of(r) as u8) as i8 - (ss + r as u8) as i8));
        }
        Some(())
    }

    fn collect(&mut self, plan: &'a PermPlan, base: u8, bits: u8) -> Option<()> {
        match plan {
            PermPlan::Copy(1) => self.copy(base, base, bits),
            PermPlan::Atom(map) => self.atom(base, base, bits, map)?,
            PermPlan::Bitset { map, words: 1 } => {
                let eff = if bits == 64 && map.len() <= 8 { map.len() as u8 } else { bits };
                self.bitperm(base, base, eff, map.len(), |r| map[r] as usize)?;
            }
            PermPlan::Flat(ops) => {
                for op in ops.iter() {
                    match op {
                        FlatOp::Zero { dst: 0, len } if *len <= 1 => {}
                        FlatOp::Copy { src: 0, dst: 0, len: 1 } => self.copy(base, base, bits),
                        FlatOp::Atom { src: 0, dst: 0, map } => self.atom(base, base, bits, map)?,
                        FlatOp::BitCopy { src, dst } if src.word == 0 && dst.word == 0 && src.bits == dst.bits => {
                            let (ss, ds, b) = (base + src.shift, base + dst.shift, src.bits);
                            if ss == ds || b > 8 {
                                self.copy(ss, ds, b)
                            } else {
                                self.leaves.push(Leaf(ss, ds, b, LeafKind::Copy))
                            }
                        }
                        FlatOp::BitAtom { src, dst, map } if src.word == 0 && dst.word == 0 && src.bits == dst.bits => {
                            self.atom(base + src.shift, base + dst.shift, src.bits, map)?;
                        }
                        FlatOp::BitPerm { src, dst, map } if src.word == 0 && dst.word == 0 && src.bits == dst.bits => {
                            self.bitperm(base + src.shift, base + dst.shift, src.bits, map.len(), |r| map[r] as usize)?;
                        }
                        FlatOp::PackedAtoms { src: 0, dst: 0, fixed_mask, atoms } => {
                            if *fixed_mask != 0 {
                                self.mv(*fixed_mask << base, 0);
                            }
                            for (pos, map) in atoms.iter() {
                                self.atom(base + pos.shift, base + pos.shift, pos.bits, map)?;
                            }
                        }
                        _ => return None,
                    }
                }
            }
            _ => return None,
        }
        Some(())
    }
}

fn intern<K: Eq + Hash, V>(map: &mut HashMap<K, u32>, vec: &mut Vec<V>, key: K, val: V) -> Option<u32> {
    if let Some(&idx) = map.get(&key) {
        return Some(idx);
    }
    let idx = u32::try_from(vec.len()).ok()?;
    vec.push(val);
    map.insert(key, idx);
    Some(idx)
}

impl WordPermBuilder {
    pub fn pool_bytes(&self) -> usize {
        self.pool.retained_bytes()
    }

    pub fn compile_plan(&mut self, plan: &PermPlan) -> Option<WordPerm> {
        if matches!(plan, PermPlan::Copy(1)) {
            Some(WordPerm::IDENTITY)
        } else {
            self.compile_fields([(plan, 0, 64)])
        }
    }

    pub fn compile_packed_word<'a>(
        &mut self,
        fields: &[(usize, BitPos)],
        mut plan_of: impl FnMut(usize) -> &'a PermPlan,
    ) -> Option<WordPerm> {
        if fields.iter().all(|&(i, _)| plan_of(i).is_identity()) {
            return Some(WordPerm::IDENTITY);
        }
        self.compile_fields(fields.iter().map(|&(i, p)| (plan_of(i), p.shift, p.bits)))
    }

    pub fn finish(mut self) -> WordPermPool {
        self.pool.shifts.shrink_to_fit();
        self.pool.lut8s.shrink_to_fit();
        self.pool.lut8_data.shrink_to_fit();
        self.pool.wide_ops.shrink_to_fit();
        self.pool.wide_data.shrink_to_fit();
        self.pool
    }

    fn compile_fields<'a>(&mut self, fields: impl IntoIterator<Item = (&'a PermPlan, u8, u8)>) -> Option<WordPerm> {
        let mut st = Stage { fixed: 0, shifts: [0; 127], leaves: Vec::new(), wide: Vec::new() };
        for (p, base, bits) in fields {
            st.collect(p, base, bits)?;
        }
        let (s0, l0, w0) = (self.pool.shifts.len(), self.pool.lut8s.len(), self.pool.wide_ops.len());
        let (s0u, l0u, w0u) = (u32::try_from(s0).ok()?, u32::try_from(l0).ok()?, u32::try_from(w0).ok()?);
        st.leaves.sort_by_key(|l| (l.0, l.1));
        let mut i = 0;
        while i < st.leaves.len() {
            let (mut a0, mut a1, mut b0, mut b1) =
                (st.leaves[i].0, st.leaves[i].0 + st.leaves[i].2, st.leaves[i].1, st.leaves[i].1 + st.leaves[i].2);
            let mut j = i + 1;
            while j < st.leaves.len() {
                let l = &st.leaves[j];
                let (na0, na1, nb0, nb1) = (a0.min(l.0), a1.max(l.0 + l.2), b0.min(l.1), b1.max(l.1 + l.2));
                if na1 - na0 > 8 || nb1 - nb0 > 8 {
                    break;
                }
                (a0, a1, b0, b1, j) = (na0, na1, nb0, nb1, j + 1);
            }
            let d = st.leaves[i].1 as i8 - st.leaves[i].0 as i8;
            if st.leaves[i..j].iter().all(|l| matches!(l.3, LeafKind::Copy) && l.1 as i8 - l.0 as i8 == d) {
                for k in i..j {
                    st.mv(bit_mask(st.leaves[k].2) << st.leaves[k].0, st.leaves[k].1 as i8 - st.leaves[k].0 as i8);
                }
            } else {
                let (mask, lut) = cluster_lut(&st.leaves[i..j], a0, a1 - a0, b0);
                let lut_idx = intern(&mut self.lut8_intern, &mut self.pool.lut8_data, lut, lut)?;
                self.pool.lut8s.push(ByteLutOp { lut_idx, src_shift: a0, mask, dst_shift: b0, _pad: 0 });
            }
            i = j;
        }
        self.pool.lut8s[l0..].sort_by_key(|op| Reverse(op.dst_shift));
        for (idx, &m) in st.shifts.iter().enumerate().filter(|(_, &m)| m != 0) {
            self.pool.shifts.push(ShiftOp { src_mask: m, shift: idx as i8 - 63, _pad: [0; 7] });
        }
        for (ss, mask, ds, map) in st.wide {
            let (data_offset, data_len) = if let Some(&entry) = self.wide_intern.get(&map) {
                entry
            } else {
                let off = u32::try_from(self.pool.wide_data.len()).ok()?;
                let len = u32::try_from(map.len()).ok()?;
                off.checked_add(len)?;
                self.pool.wide_data.extend_from_slice(&map);
                let entry = (off, len);
                self.wide_intern.insert(map, entry);
                entry
            };
            self.pool.wide_ops.push(WideAtomOp { mask, data_offset, data_len, src_shift: ss, dst_shift: ds, _pad: [0; 6] });
        }
        self.pool.wide_ops[w0..].sort_by_key(|op| Reverse(op.dst_shift));
        Some(WordPerm {
            fixed_mask: st.fixed,
            shifts_off: s0u,
            lut8s_off: l0u,
            wide_off: w0u,
            shifts_len: u8::try_from(self.pool.shifts.len() - s0).ok()?,
            lut8s_len: u8::try_from(self.pool.lut8s.len() - l0).ok()?,
            wide_len: u8::try_from(self.pool.wide_ops.len() - w0).ok()?,
            _pad: 0,
        })
    }
}

fn cluster_lut(cluster: &[Leaf<'_>], src_lo: u8, src_w: u8, dst_lo: u8) -> (u8, [u8; 256]) {
    let mask = cluster.iter().fold(0u8, |m, l| m | (((1u16 << l.2) - 1) << (l.0 - src_lo)) as u8);
    let mut lut = [0u8; 256];
    for (raw, slot) in lut.iter_mut().enumerate().take(1 << src_w).filter(|(r, _)| (r & !(mask as usize)) == 0) {
        *slot = cluster.iter().fold(0u8, |out, l| {
            let v = (raw >> (l.0 - src_lo)) & ((1usize << l.2) - 1);
            let mapped = match l.3 {
                LeafKind::Copy => v as u8,
                LeafKind::Atom(m) => m.get(v).copied().unwrap_or(0) as u8,
                LeafKind::Perm(arr, n) => arr[..n as usize].iter().enumerate().fold(0u8, |y, (r, &d)| y | ((((v >> r) & 1) as u8) << d)),
            };
            out | (mapped << (l.1 - dst_lo))
        });
    }
    (mask, lut)
}

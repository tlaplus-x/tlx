//! Flat L1-resident bit-level kernel pool (`KernelPool`), `<= 8`-bit LUT
//! tabulation/fusion, and MSB-ordered prefix-pruned word evaluation for
//! `SmallFactorTable`.

use std::sync::Arc;

use tlx_layout::pack::{bit_mask, BitPos};
use tlx_layout::permute::{FlatOp, PermPlan};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ShiftOp {
    src_mask: u64,
    shift: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Lut4Op {
    lut: u64,
    src_shift: u8,
    mask: u8,
    dst_shift: u8,
}

/// 5..=8-bit table lookup into a shared L1-resident `[u8; 256]` entry of `KernelPool::lut8_data`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Lut8Op {
    lut_idx: u32,
    src_shift: u8,
    mask: u8,
    dst_shift: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LutSliceOp {
    mask: u64,
    lut_idx: u32,
    src_shift: u8,
    dst_shift: u8,
}

/// Descriptor for a mixed-op stage stored out-of-line in `KernelPool::generals`.
#[derive(Clone, Copy, Debug)]
struct GeneralStage {
    shl_start: u32,
    shl_len: u16,
    shr_start: u32,
    shr_len: u16,
    lut4_start: u32,
    lut4_len: u16,
    lut8_start: u32,
    lut8_len: u16,
    luts_start: u32,
    luts_len: u16,
}

/// Compact specialized op payload for one MSB-ordered evaluation stage.
#[derive(Clone, Copy, Debug)]
enum StageKind {
    Lut8One(Lut8Op),
    Lut8Slice { start: u32, len: u16 },
    Lut4One(u32),
    Lut4Slice { start: u32, len: u16 },
    ShiftOne { shl: bool, idx: u32 },
    General(u32),
}

/// One MSB-ordered evaluation stage of a compiled `WordKernel`.
#[derive(Clone, Copy, Debug)]
struct Stage {
    kind: StageKind,
    /// Sound MSB prefix mask finalized after this stage (`0` if none).
    check_mask: u64,
}

/// Descriptor for a single-word kernel inside a shared `KernelPool`.
#[derive(Clone, Copy, Debug)]
pub(super) struct KernelDesc {
    pub(super) fixed_mask: u64,
    /// Sound MSB prefix mask finalized by `fixed_mask` alone (`0` if none).
    fixed_check: u64,
    stage_start: u32,
    stage_len: u16,
}

/// Compiled ops of one stage prior to insertion into `KernelPool`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CompiledStage {
    shls: Vec<ShiftOp>,
    shrs: Vec<ShiftOp>,
    lut4s: Vec<Lut4Op>,
    lut8s: Vec<Lut8Op>,
    luts: Vec<LutSliceOp>,
    pub(super) dst_mask: u64,
}

impl CompiledStage {
    #[inline]
    pub(super) fn has_wide_luts(&self) -> bool {
        !self.luts.is_empty()
    }
}

/// Flat contiguous storage for all compiled word kernels in a `SmallFactorTable`.
#[derive(Default)]
pub(super) struct KernelPool {
    stages: Vec<Stage>,
    generals: Vec<GeneralStage>,
    shls: Vec<ShiftOp>,
    shrs: Vec<ShiftOp>,
    lut4s: Vec<Lut4Op>,
    lut8s: Vec<Lut8Op>,
    lut8_data: Vec<[u8; 256]>,
    luts_ops: Vec<LutSliceOp>,
    luts_data: Vec<Arc<[u64]>>,
}

impl KernelPool {
    #[inline(always)]
    fn eval_lut8(&self, op: Lut8Op, src: u64) -> u64 {
        let idx = ((src >> op.src_shift) as u8 & op.mask) as usize;
        (self.lut8_data[op.lut_idx as usize][idx] as u64) << op.dst_shift
    }

    #[inline(always)]
    fn eval_lut4(op: Lut4Op, src: u64) -> u64 {
        let idx = (src >> op.src_shift) & (op.mask as u64);
        ((op.lut >> (idx << 2)) & 0xf) << op.dst_shift
    }

    #[inline(always)]
    fn eval_stage(&self, st: &Stage, src: u64, mut acc: u64) -> u64 {
        match st.kind {
            StageKind::Lut8One(op) => acc | self.eval_lut8(op, src),
            StageKind::Lut8Slice { start, len } => {
                let s = start as usize;
                for &op in &self.lut8s[s..s + len as usize] {
                    acc |= self.eval_lut8(op, src);
                }
                acc
            }
            StageKind::Lut4One(idx) => acc | Self::eval_lut4(self.lut4s[idx as usize], src),
            StageKind::Lut4Slice { start, len } => {
                let s = start as usize;
                for &op in &self.lut4s[s..s + len as usize] {
                    acc |= Self::eval_lut4(op, src);
                }
                acc
            }
            StageKind::ShiftOne { shl: true, idx } => {
                let op = self.shls[idx as usize];
                acc | ((src & op.src_mask) << op.shift)
            }
            StageKind::ShiftOne { shl: false, idx } => {
                let op = self.shrs[idx as usize];
                acc | ((src & op.src_mask) >> op.shift)
            }
            StageKind::General(gi) => {
                let g = self.generals[gi as usize];
                if g.shl_len != 0 {
                    let s = g.shl_start as usize;
                    for op in &self.shls[s..s + g.shl_len as usize] {
                        acc |= (src & op.src_mask) << op.shift;
                    }
                }
                if g.shr_len != 0 {
                    let s = g.shr_start as usize;
                    for op in &self.shrs[s..s + g.shr_len as usize] {
                        acc |= (src & op.src_mask) >> op.shift;
                    }
                }
                if g.lut4_len != 0 {
                    let s = g.lut4_start as usize;
                    for &op in &self.lut4s[s..s + g.lut4_len as usize] {
                        acc |= Self::eval_lut4(op, src);
                    }
                }
                if g.lut8_len != 0 {
                    let s = g.lut8_start as usize;
                    for &op in &self.lut8s[s..s + g.lut8_len as usize] {
                        acc |= self.eval_lut8(op, src);
                    }
                }
                if g.luts_len != 0 {
                    let s = g.luts_start as usize;
                    for op in &self.luts_ops[s..s + g.luts_len as usize] {
                        let idx = ((src >> op.src_shift) & op.mask) as usize;
                        acc |= self.luts_data[op.lut_idx as usize][idx] << op.dst_shift;
                    }
                }
                acc
            }
        }
    }

    pub(super) fn eval_compiled_top(&self, cs: &CompiledStage, src: u64, mut acc: u64) -> u64 {
        debug_assert!(cs.luts.is_empty());
        for op in &cs.shls {
            acc |= (src & op.src_mask) << op.shift;
        }
        for op in &cs.shrs {
            acc |= (src & op.src_mask) >> op.shift;
        }
        for &op in &cs.lut4s {
            acc |= Self::eval_lut4(op, src);
        }
        for &op in &cs.lut8s {
            acc |= self.eval_lut8(op, src);
        }
        acc
    }

    #[inline(always)]
    pub(super) fn eval(&self, k: &KernelDesc, src: u64) -> u64 {
        let mut acc = src & k.fixed_mask;
        let s0 = k.stage_start as usize;
        for st in &self.stages[s0..s0 + k.stage_len as usize] {
            acc = self.eval_stage(st, src, acc);
        }
        acc
    }

    #[inline(always)]
    pub(super) fn eval_pruned(&self, k: &KernelDesc, src: u64, best: u64) -> Option<u64> {
        let acc = src & k.fixed_mask;
        if k.fixed_check != 0 && (acc & k.fixed_check) > (best & k.fixed_check) {
            return None;
        }
        self.eval_pruned_from(k, src, acc, best)
    }

    #[inline(always)]
    pub(super) fn eval_pruned_from(&self, k: &KernelDesc, src: u64, mut acc: u64, best: u64) -> Option<u64> {
        let s0 = k.stage_start as usize;
        for st in &self.stages[s0..s0 + k.stage_len as usize] {
            acc = self.eval_stage(st, src, acc);
            if st.check_mask != 0 && (acc & st.check_mask) > (best & st.check_mask) {
                return None;
            }
        }
        Some(acc)
    }

    pub(super) fn identity_desc(&self) -> KernelDesc {
        KernelDesc { fixed_mask: u64::MAX, fixed_check: 0, stage_start: 0, stage_len: 0 }
    }

    pub(super) fn shrink_to_fit(&mut self) {
        self.stages.shrink_to_fit();
        self.generals.shrink_to_fit();
        self.shls.shrink_to_fit();
        self.shrs.shrink_to_fit();
        self.lut4s.shrink_to_fit();
        self.lut8s.shrink_to_fit();
        self.lut8_data.shrink_to_fit();
        self.luts_ops.shrink_to_fit();
        self.luts_data.shrink_to_fit();
    }

    pub(super) fn retained_bytes(&self) -> usize {
        use std::mem::size_of;
        self.stages.capacity() * size_of::<Stage>()
            + self.generals.capacity() * size_of::<GeneralStage>()
            + self.shls.capacity() * size_of::<ShiftOp>()
            + self.shrs.capacity() * size_of::<ShiftOp>()
            + self.lut4s.capacity() * size_of::<Lut4Op>()
            + self.lut8s.capacity() * size_of::<Lut8Op>()
            + self.lut8_data.capacity() * size_of::<[u8; 256]>()
            + self.luts_ops.capacity() * size_of::<LutSliceOp>()
            + self.luts_data.capacity() * size_of::<Arc<[u64]>>()
            + self.luts_data.iter().map(|a| a.len() * size_of::<u64>()).sum::<usize>()
    }

    fn intern_lut(&mut self, map: Arc<[u64]>) -> u32 {
        if let Some(idx) = self.luts_data.iter().position(|existing| existing.as_ref() == map.as_ref()) {
            return idx as u32;
        }
        let idx = self.luts_data.len() as u32;
        self.luts_data.push(map);
        idx
    }

    fn intern_lut8(&mut self, table: [u8; 256]) -> u32 {
        if let Some(idx) = self.lut8_data.iter().position(|existing| *existing == table) {
            return idx as u32;
        }
        let idx = self.lut8_data.len() as u32;
        self.lut8_data.push(table);
        idx
    }

    fn emit_leaf(
        &mut self,
        leaf: LeafOp,
        shl_map: &mut Vec<(u8, u64)>,
        shr_map: &mut Vec<(u8, u64)>,
        lut4s: &mut Vec<Lut4Op>,
        lut8s: &mut Vec<Lut8Op>,
        luts: &mut Vec<LutSliceOp>,
    ) {
        match leaf {
            LeafOp::Copy { src_shift, dst_shift, bits } => {
                let src_mask = if bits == 64 { u64::MAX } else { bit_mask(bits) << src_shift };
                if dst_shift > src_shift {
                    let sh = dst_shift - src_shift;
                    if let Some((_, m)) = shl_map.iter_mut().find(|(s, _)| *s == sh) {
                        *m |= src_mask;
                    } else {
                        shl_map.push((sh, src_mask));
                    }
                } else if src_shift > dst_shift {
                    let sh = src_shift - dst_shift;
                    if let Some((_, m)) = shr_map.iter_mut().find(|(s, _)| *s == sh) {
                        *m |= src_mask;
                    } else {
                        shr_map.push((sh, src_mask));
                    }
                }
            }
            LeafOp::Atom { src_shift, dst_shift, bits, map } => {
                if bits <= 4 && map.len() <= 16 && map.iter().all(|&v| v < 16) {
                    let mut lut = 0u64;
                    for (raw, &mapped) in map.iter().enumerate() {
                        lut |= mapped << (raw * 4);
                    }
                    lut4s.push(Lut4Op { lut, src_shift, mask: bit_mask(bits) as u8, dst_shift });
                } else if bits <= 8 && map.len() <= 256 && map.iter().all(|&v| v < 256) {
                    let mut table = [0u8; 256];
                    for (raw, &mapped) in map.iter().enumerate() {
                        table[raw] = mapped as u8;
                    }
                    let lut_idx = self.intern_lut8(table);
                    lut8s.push(Lut8Op { lut_idx, src_shift, mask: bit_mask(bits) as u8, dst_shift });
                } else {
                    let mask = if bits == 64 { u64::MAX } else { bit_mask(bits) };
                    let lut_idx = self.intern_lut(map);
                    luts.push(LutSliceOp { mask, lut_idx, src_shift, dst_shift });
                }
            }
            LeafOp::BitPerm { src_shift, dst_shift, bits, map } => {
                debug_assert!(bits <= 8 && map.len() <= 8);
                if bits <= 4 {
                    let mut lut = 0u64;
                    for raw in 0u64..(1u64 << bits) {
                        lut |= (permute_bits_u8(raw as u8, &map) as u64) << (raw * 4);
                    }
                    lut4s.push(Lut4Op { lut, src_shift, mask: bit_mask(bits) as u8, dst_shift });
                } else {
                    let mut table = [0u8; 256];
                    for (raw, slot) in table.iter_mut().enumerate().take(1usize << bits) {
                        *slot = permute_bits_u8(raw as u8, &map);
                    }
                    let lut_idx = self.intern_lut8(table);
                    lut8s.push(Lut8Op { lut_idx, src_shift, mask: bit_mask(bits) as u8, dst_shift });
                }
            }
        }
    }

    pub(super) fn compile_segment(&mut self, seg: Vec<LeafOp>) -> CompiledStage {
        let mut shl_map: Vec<(u8, u64)> = Vec::new();
        let mut shr_map: Vec<(u8, u64)> = Vec::new();
        let mut lut4s: Vec<Lut4Op> = Vec::new();
        let mut lut8s: Vec<Lut8Op> = Vec::new();
        let mut luts: Vec<LutSliceOp> = Vec::new();
        let mut dst_mask = 0u64;

        let mut small: Vec<LeafOp> = Vec::new();
        for leaf in seg {
            dst_mask |= leaf.dst_mask();
            if leaf.is_fusable_small() {
                small.push(leaf);
            } else {
                self.emit_leaf(leaf, &mut shl_map, &mut shr_map, &mut lut4s, &mut lut8s, &mut luts);
            }
        }

        // Fuse adjacent small leaves whose contiguous destination span and source
        // bounding box both fit in <= 8 bits (at least one non-Copy leaf) into a
        // single register Lut4Op (<= 4 bits) or L1-resident Lut8Op (5..=8 bits).
        small.sort_by_key(LeafOp::dst_shift);
        let mut i = 0;
        while i < small.len() {
            let dst_lo = small[i].dst_shift();
            let mut dst_hi = dst_lo + small[i].bits();
            let mut src_lo = small[i].src_shift();
            let mut src_hi = src_lo + small[i].bits();
            let mut has_non_copy = !matches!(small[i], LeafOp::Copy { .. });
            let mut best: Option<(usize, u8, u8, u8)> = None;
            let mut j = i + 1;
            while j < small.len() {
                let lf = &small[j];
                if lf.dst_shift() != dst_hi {
                    break;
                }
                let next_dst_hi = dst_hi + lf.bits();
                if next_dst_hi - dst_lo > 8 {
                    break;
                }
                let next_src_lo = src_lo.min(lf.src_shift());
                let next_src_hi = src_hi.max(lf.src_shift() + lf.bits());
                dst_hi = next_dst_hi;
                src_lo = next_src_lo;
                src_hi = next_src_hi;
                has_non_copy |= !matches!(lf, LeafOp::Copy { .. });
                j += 1;
                if has_non_copy && src_hi - src_lo <= 8 {
                    best = Some((j, src_lo, src_hi - src_lo, dst_hi - dst_lo));
                }
            }
            if let Some((end, s_lo, s_w, d_w)) = best {
                if let Some(table) = tabulate_fused_chunk(&small[i..end], s_lo, s_w, dst_lo, d_w) {
                    if s_w <= 4 && d_w <= 4 {
                        let mut lut = 0u64;
                        for (raw, &mapped) in table[..(1usize << s_w)].iter().enumerate() {
                            lut |= (mapped as u64) << (raw * 4);
                        }
                        lut4s.push(Lut4Op { lut, src_shift: s_lo, mask: bit_mask(s_w) as u8, dst_shift: dst_lo });
                    } else {
                        let lut_idx = self.intern_lut8(table);
                        lut8s.push(Lut8Op { lut_idx, src_shift: s_lo, mask: bit_mask(s_w) as u8, dst_shift: dst_lo });
                    }
                    i = end;
                    continue;
                }
            }
            let leaf = small[i].clone();
            self.emit_leaf(leaf, &mut shl_map, &mut shr_map, &mut lut4s, &mut lut8s, &mut luts);
            i += 1;
        }

        shl_map.sort_by_key(|&(sh, _)| sh);
        shr_map.sort_by_key(|&(sh, _)| sh);
        lut4s.sort_by_key(|op| (op.dst_shift, op.src_shift));
        lut8s.sort_by_key(|op| (op.dst_shift, op.src_shift));
        luts.sort_by_key(|op| (op.dst_shift, op.src_shift));
        CompiledStage {
            shls: shl_map.into_iter().map(|(shift, src_mask)| ShiftOp { src_mask, shift }).collect(),
            shrs: shr_map.into_iter().map(|(shift, src_mask)| ShiftOp { src_mask, shift }).collect(),
            lut4s,
            lut8s,
            luts,
            dst_mask,
        }
    }

    fn push_stage(&mut self, cs: CompiledStage, check_mask: u64) -> Stage {
        let kind = if cs.shls.is_empty() && cs.shrs.is_empty() && cs.lut4s.is_empty() && cs.luts.is_empty() && !cs.lut8s.is_empty() {
            if cs.lut8s.len() == 1 {
                StageKind::Lut8One(cs.lut8s[0])
            } else {
                let start = self.lut8s.len() as u32;
                self.lut8s.extend(cs.lut8s);
                let len = (self.lut8s.len() as u32 - start) as u16;
                StageKind::Lut8Slice { start, len }
            }
        } else if cs.shls.is_empty() && cs.shrs.is_empty() && cs.lut8s.is_empty() && cs.luts.is_empty() && !cs.lut4s.is_empty() {
            let start = self.lut4s.len() as u32;
            self.lut4s.extend(cs.lut4s);
            let len = (self.lut4s.len() as u32 - start) as u16;
            if len == 1 {
                StageKind::Lut4One(start)
            } else {
                StageKind::Lut4Slice { start, len }
            }
        } else if cs.lut4s.is_empty() && cs.lut8s.is_empty() && cs.luts.is_empty() && cs.shls.len() + cs.shrs.len() == 1 {
            if cs.shls.len() == 1 {
                let idx = self.shls.len() as u32;
                self.shls.push(cs.shls[0]);
                StageKind::ShiftOne { shl: true, idx }
            } else {
                let idx = self.shrs.len() as u32;
                self.shrs.push(cs.shrs[0]);
                StageKind::ShiftOne { shl: false, idx }
            }
        } else {
            let shl_start = self.shls.len() as u32;
            self.shls.extend(cs.shls);
            let shl_len = (self.shls.len() as u32 - shl_start) as u16;

            let shr_start = self.shrs.len() as u32;
            self.shrs.extend(cs.shrs);
            let shr_len = (self.shrs.len() as u32 - shr_start) as u16;

            let lut4_start = self.lut4s.len() as u32;
            self.lut4s.extend(cs.lut4s);
            let lut4_len = (self.lut4s.len() as u32 - lut4_start) as u16;

            let lut8_start = self.lut8s.len() as u32;
            self.lut8s.extend(cs.lut8s);
            let lut8_len = (self.lut8s.len() as u32 - lut8_start) as u16;

            let luts_start = self.luts_ops.len() as u32;
            self.luts_ops.extend(cs.luts);
            let luts_len = (self.luts_ops.len() as u32 - luts_start) as u16;

            let gi = self.generals.len() as u32;
            self.generals.push(GeneralStage {
                shl_start,
                shl_len,
                shr_start,
                shr_len,
                lut4_start,
                lut4_len,
                lut8_start,
                lut8_len,
                luts_start,
                luts_len,
            });
            StageKind::General(gi)
        };
        Stage { kind, check_mask }
    }

    /// Push a compiled kernel built from MSB-ordered segments of `LeafOp`s.
    pub(super) fn push_kernel(&mut self, fixed_mask: u64, mut segments: Vec<Vec<LeafOp>>) -> KernelDesc {
        segments.retain(|seg| !seg.is_empty());
        segments.sort_by_key(|seg| std::cmp::Reverse(seg.iter().map(LeafOp::dst_hi).max().unwrap_or(0)));
        let compiled: Vec<CompiledStage> = segments.into_iter().map(|seg| self.compile_segment(seg)).collect();
        self.push_compiled_kernel(fixed_mask, compiled, 0)
    }

    /// Push a kernel from already-compiled MSB-ordered stages, starting `last_prefix`
    /// at `initial_prefix` (non-zero when an outer top-field dispatch already checked it).
    pub(super) fn push_compiled_kernel(&mut self, fixed_mask: u64, compiled: Vec<CompiledStage>, mut last_prefix: u64) -> KernelDesc {
        let ns = compiled.len();
        let mut suffix_mask = vec![0u64; ns + 1];
        for i in (0..ns).rev() {
            suffix_mask[i] = suffix_mask[i + 1] | compiled[i].dst_mask;
        }

        let fixed_check = if initial_check_needed(last_prefix) && ns > 0 {
            let p = finalized_msb_prefix(suffix_mask[0]);
            if (p & fixed_mask) != 0 {
                last_prefix = p;
                p
            } else {
                0
            }
        } else {
            0
        };

        let stage_start = self.stages.len() as u32;
        for (si, cs) in compiled.into_iter().enumerate() {
            let check_mask = if si + 1 < ns {
                let p = finalized_msb_prefix(suffix_mask[si + 1]);
                if p > last_prefix {
                    debug_assert_eq!(p & suffix_mask[si + 1], 0);
                    last_prefix = p;
                    p
                } else {
                    0
                }
            } else {
                0
            };
            let st = self.push_stage(cs, check_mask);
            self.stages.push(st);
        }
        let stage_len = (self.stages.len() as u32 - stage_start) as u16;
        KernelDesc { fixed_mask, fixed_check, stage_start, stage_len }
    }
}

#[inline]
fn initial_check_needed(initial_prefix: u64) -> bool {
    initial_prefix == 0
}

#[inline]
fn finalized_msb_prefix(rem: u64) -> u64 {
    let hi_rem = if rem == 0 { 0 } else { 64 - rem.leading_zeros() };
    if hi_rem < 64 {
        !((1u64 << hi_rem) - 1)
    } else {
        0
    }
}

/// Intermediate leaf bit-level op before segment coalescing & checkpoint insertion.
#[derive(Clone)]
pub(super) enum LeafOp {
    Copy { src_shift: u8, dst_shift: u8, bits: u8 },
    Atom { src_shift: u8, dst_shift: u8, bits: u8, map: Arc<[u64]> },
    BitPerm { src_shift: u8, dst_shift: u8, bits: u8, map: Box<[u8]> },
}

impl LeafOp {
    #[inline]
    fn src_shift(&self) -> u8 {
        match self {
            LeafOp::Copy { src_shift, .. } | LeafOp::Atom { src_shift, .. } | LeafOp::BitPerm { src_shift, .. } => *src_shift,
        }
    }

    #[inline]
    fn dst_shift(&self) -> u8 {
        match self {
            LeafOp::Copy { dst_shift, .. } | LeafOp::Atom { dst_shift, .. } | LeafOp::BitPerm { dst_shift, .. } => *dst_shift,
        }
    }

    #[inline]
    fn bits(&self) -> u8 {
        match self {
            LeafOp::Copy { bits, .. } | LeafOp::Atom { bits, .. } | LeafOp::BitPerm { bits, .. } => *bits,
        }
    }

    #[inline]
    fn dst_hi(&self) -> u8 {
        self.dst_shift() + self.bits()
    }

    #[inline]
    fn is_fusable_small(&self) -> bool {
        match self {
            LeafOp::Copy { bits, .. } => *bits <= 8,
            LeafOp::Atom { bits, map, .. } => *bits <= 4 && map.len() <= 16 && map.iter().all(|&v| v < (1u64 << *bits)),
            LeafOp::BitPerm { bits, .. } => *bits <= 4,
        }
    }

    #[inline]
    fn dst_mask(&self) -> u64 {
        let bits = self.bits();
        if bits == 64 {
            u64::MAX
        } else {
            bit_mask(bits) << self.dst_shift()
        }
    }
}

#[inline]
fn permute_bits_u8(raw: u8, map: &[u8]) -> u8 {
    let mut out = 0u8;
    let mut b = raw;
    while b != 0 {
        let r = b.trailing_zeros() as usize;
        b &= b - 1;
        out |= 1u8 << map[r];
    }
    out
}

/// Tabulate a contiguous `<= 8`-bit destination cluster of small leaves whose
/// source bounding box `[src_lo..src_lo + src_width)` also fits in `<= 8` bits.
fn tabulate_fused_chunk(leaves: &[LeafOp], src_lo: u8, src_width: u8, dst_lo: u8, dst_width: u8) -> Option<[u8; 256]> {
    debug_assert!((1..=8).contains(&src_width) && (1..=8).contains(&dst_width));
    let mut table = [0u8; 256];
    for (raw, slot) in table.iter_mut().enumerate().take(1usize << src_width) {
        let mut out = 0u8;
        let mut valid = true;
        for leaf in leaves {
            let s_rel = leaf.src_shift() - src_lo;
            let d_rel = leaf.dst_shift() - dst_lo;
            let bits = leaf.bits();
            let v = ((raw as u64) >> s_rel) & bit_mask(bits);
            let mapped = match leaf {
                LeafOp::Copy { .. } => v as u8,
                LeafOp::Atom { map, .. } => match map.get(v as usize) {
                    Some(&m) if m < (1u64 << bits) => m as u8,
                    _ => {
                        valid = false;
                        break;
                    }
                },
                LeafOp::BitPerm { map, .. } => permute_bits_u8(v as u8, map),
            };
            out |= mapped << d_rel;
        }
        if valid {
            *slot = out;
        }
    }
    Some(table)
}

/// Partition a single-variable word's leaf ops into MSB-ordered segments (e.g.
/// top half vs bottom half for large bit-permuted words) so `Check` can prune
/// early while still coalescing shift deltas within each segment.
pub(super) fn split_into_msb_segments(mut leaves: Vec<LeafOp>) -> Vec<Vec<LeafOp>> {
    if leaves.len() <= 6 {
        return vec![leaves];
    }
    leaves.sort_by_key(|b| std::cmp::Reverse(b.dst_hi()));
    let mid = leaves.len() / 2;
    let lo = leaves.split_off(mid);
    vec![leaves, lo]
}

fn push_bit_perm_leaves(src_shift: u8, dst_shift: u8, map: &[u8], fixed_mask: &mut u64, leaves: &mut Vec<LeafOp>) {
    if map.len() <= 8 {
        leaves.push(LeafOp::BitPerm { src_shift, dst_shift, bits: map.len() as u8, map: map.to_vec().into_boxed_slice() });
        return;
    }
    for (r, &dst_r) in map.iter().enumerate() {
        let sb = src_shift + r as u8;
        let db = dst_shift + dst_r;
        if sb == db {
            *fixed_mask |= 1u64 << db;
        } else {
            leaves.push(LeafOp::Copy { src_shift: sb, dst_shift: db, bits: 1 });
        }
    }
}

pub(super) fn collect_word_leaves(plan: &PermPlan, base_shift: u8, bits: u8, fixed_mask: &mut u64, leaves: &mut Vec<LeafOp>) -> bool {
    match plan {
        PermPlan::Copy(1) => {
            *fixed_mask |= if bits == 64 { u64::MAX } else { bit_mask(bits) << base_shift };
            true
        }
        PermPlan::Atom(map) => {
            if map.iter().enumerate().all(|(i, &m)| i as u64 == m) {
                *fixed_mask |= if bits == 64 { u64::MAX } else { bit_mask(bits) << base_shift };
            } else {
                leaves.push(LeafOp::Atom { src_shift: base_shift, dst_shift: base_shift, bits, map: map.clone() });
            }
            true
        }
        PermPlan::Bitset { map, words: 1 } if map.len() <= bits as usize => {
            let map_u8: Vec<u8> = map.iter().map(|&r| r as u8).collect();
            push_bit_perm_leaves(base_shift, base_shift, &map_u8, fixed_mask, leaves);
            true
        }
        PermPlan::Flat(ops) => {
            for op in ops.iter() {
                match op {
                    FlatOp::Zero { dst: 0, len: 1 } => {}
                    FlatOp::Copy { src: 0, dst: 0, len: 1 } => {
                        *fixed_mask |= if bits == 64 { u64::MAX } else { bit_mask(bits) << base_shift };
                    }
                    FlatOp::Atom { src: 0, dst: 0, map } => {
                        leaves.push(LeafOp::Atom { src_shift: base_shift, dst_shift: base_shift, bits, map: map.clone() });
                    }
                    FlatOp::BitCopy { src: s, dst: d } if s.word == 0 && d.word == 0 => {
                        let ss = base_shift + s.shift;
                        let ds = base_shift + d.shift;
                        if ss == ds {
                            *fixed_mask |= BitPos::new(0, ds, s.bits).shifted_mask();
                        } else {
                            leaves.push(LeafOp::Copy { src_shift: ss, dst_shift: ds, bits: s.bits });
                        }
                    }
                    FlatOp::BitAtom { src: s, dst: d, map } if s.word == 0 && d.word == 0 => {
                        let ss = base_shift + s.shift;
                        let ds = base_shift + d.shift;
                        if map.iter().enumerate().all(|(i, &m)| i as u64 == m) {
                            if ss == ds {
                                *fixed_mask |= BitPos::new(0, ds, s.bits).shifted_mask();
                            } else {
                                leaves.push(LeafOp::Copy { src_shift: ss, dst_shift: ds, bits: s.bits });
                            }
                        } else {
                            leaves.push(LeafOp::Atom { src_shift: ss, dst_shift: ds, bits: s.bits, map: map.clone() });
                        }
                    }
                    FlatOp::BitPerm { src: s, dst: d, map } if s.word == 0 && d.word == 0 => {
                        let ss = base_shift + s.shift;
                        let ds = base_shift + d.shift;
                        if map.iter().enumerate().all(|(i, &m)| i as u8 == m) {
                            if ss == ds {
                                *fixed_mask |= BitPos::new(0, ds, s.bits).shifted_mask();
                            } else {
                                leaves.push(LeafOp::Copy { src_shift: ss, dst_shift: ds, bits: s.bits });
                            }
                        } else {
                            push_bit_perm_leaves(ss, ds, map, fixed_mask, leaves);
                        }
                    }
                    _ => return false,
                }
            }
            true
        }
        _ => false,
    }
}

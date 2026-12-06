//! Representation-agnostic ordered block partition engine for factorized
//! symmetric-group products `prod_g Sym(K_g)`.
//!
//! Each factor `g` owns a contiguous range `[off, off + len)` inside flat
//! per-key `u16` tables (`dom`, `tgt`, `pos_of`, `block_lo`, `block_hi`).
//! Within a factor, each block `[lo, hi)` maps the domain keys
//! `dom[off + lo .. off + hi]` bijectively onto the target slots
//! `tgt[off + lo .. off + hi]`, which are always kept sorted ascending.
//!
//! Storage stays stack-allocated (`Inline`) whenever `total_keys <= INLINE_KEYS`
//! and spills to a single flat heap `Vec<u16>` for larger groups.

use std::cmp::Ordering;
use std::convert::Infallible;

mod couple;
use couple::factor_of_flat;

/// Inline key capacity for stack-allocated [`Partition`] and [`ImgBuf`] tables:
/// covers `S_2..S_16` and products such as `S_4^3`, `S_4 x S_4 x S_3`, or
/// `S_5^3` with zero per-state heap allocation on the hot path.
pub const INLINE_KEYS: usize = 16;

/// Factor layout metadata for a disjoint symmetric-group product
/// `prod_g Sym(K_g)`.
///
/// Implementations must partition `0..self.total_keys()` into `num_factors()`
/// disjoint contiguous ranges `(offset, len)` with every `len <= u16::MAX`.
pub trait FactorLayout {
    /// Total number of keys across all factors.
    fn total_keys(&self) -> usize;

    /// Number of symmetric-group factors.
    fn num_factors(&self) -> usize;

    /// `(offset, len)` of factor `g` inside flat per-key tables.
    fn factor_range(&self, g: usize) -> (usize, usize);
}

#[derive(Clone, Debug)]
enum ImgBufInner {
    Inline { buf: [u16; INLINE_KEYS], len: usize },
    Heap(Vec<u16>),
}

/// Stack-allocated flat permutation image table for `total_keys <= INLINE_KEYS`,
/// spilling to a `Vec<u16>` for larger groups.
#[derive(Clone, Debug)]
pub struct ImgBuf(ImgBufInner);

impl Default for ImgBuf {
    fn default() -> Self {
        Self(ImgBufInner::Inline { buf: [0; INLINE_KEYS], len: 0 })
    }
}

impl ImgBuf {
    /// Resize the buffer to `len` entries.
    ///
    /// Existing inline storage is reused without re-zeroing; callers must
    /// overwrite all `0..len` entries before reading.
    pub fn resize(&mut self, len: usize) {
        if len <= INLINE_KEYS {
            match &mut self.0 {
                ImgBufInner::Inline { len: l, .. } => *l = len,
                ImgBufInner::Heap(_) => self.0 = ImgBufInner::Inline { buf: [0; INLINE_KEYS], len },
            }
        } else {
            match &mut self.0 {
                ImgBufInner::Heap(v) => v.resize(len, 0),
                ImgBufInner::Inline { .. } => self.0 = ImgBufInner::Heap(vec![0; len]),
            }
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match &self.0 {
            ImgBufInner::Inline { len, .. } => *len,
            ImgBufInner::Heap(v) => v.len(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn as_slice(&self) -> &[u16] {
        match &self.0 {
            ImgBufInner::Inline { buf, len } => &buf[..*len],
            ImgBufInner::Heap(v) => v,
        }
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u16] {
        match &mut self.0 {
            ImgBufInner::Inline { buf, len } => &mut buf[..*len],
            ImgBufInner::Heap(v) => v,
        }
    }
}

/// Backing storage for the 5 flat per-key arrays of [`Partition`]
/// (`dom`, `tgt`, `pos_of`, `block_lo`, `block_hi`) plus the circular
/// block-coupling ring `link` (1 byte/key inline for `<= INLINE_KEYS`, 6th
/// `u16` slice on heap for larger groups).
#[derive(Clone, Debug)]
enum PartBuf {
    Inline { buf: [u16; INLINE_KEYS * 5], link: [u8; INLINE_KEYS], stride: u8, has_couples: bool },
    Heap { buf: Vec<u16>, stride: usize, has_couples: bool },
}

impl Default for PartBuf {
    fn default() -> Self {
        PartBuf::Inline { buf: [0; INLINE_KEYS * 5], link: [0; INLINE_KEYS], stride: 0, has_couples: false }
    }
}

impl PartBuf {
    #[inline]
    fn stride(&self) -> usize {
        match self {
            PartBuf::Inline { stride, .. } => *stride as usize,
            PartBuf::Heap { stride, .. } => *stride,
        }
    }

    #[inline]
    fn has_couples(&self) -> bool {
        match self {
            PartBuf::Inline { has_couples, .. } | PartBuf::Heap { has_couples, .. } => *has_couples,
        }
    }

    #[inline]
    fn set_has_couples(&mut self, v: bool) {
        match self {
            PartBuf::Inline { has_couples, .. } | PartBuf::Heap { has_couples, .. } => *has_couples = v,
        }
    }

    #[inline]
    fn raw(&self) -> &[u16] {
        match self {
            PartBuf::Inline { buf, stride, .. } => &buf[..(*stride as usize) * 5],
            PartBuf::Heap { buf, stride, .. } => &buf[..(*stride) * 5],
        }
    }

    #[inline]
    fn link_at(&self, flat: usize) -> usize {
        match self {
            PartBuf::Inline { link, .. } => link[flat] as usize,
            PartBuf::Heap { buf, stride, .. } => buf[5 * (*stride) + flat] as usize,
        }
    }

    #[inline]
    fn set_link(&mut self, flat: usize, val: usize) {
        match self {
            PartBuf::Inline { link, .. } => link[flat] = val as u8,
            PartBuf::Heap { buf, stride, .. } => buf[5 * (*stride) + flat] = val as u16,
        }
    }

    #[inline]
    fn split_mut(&mut self) -> (&mut [u16], &mut [u16], &mut [u16], &mut [u16], &mut [u16]) {
        let s = self.stride();
        let raw = match self {
            PartBuf::Inline { buf, .. } => &mut buf[..s * 5],
            PartBuf::Heap { buf, .. } => &mut buf[..s * 5],
        };
        let (dom, rest) = raw.split_at_mut(s);
        let (tgt, rest) = rest.split_at_mut(s);
        let (pos_of, rest) = rest.split_at_mut(s);
        let (block_lo, block_hi) = rest.split_at_mut(s);
        (dom, tgt, pos_of, block_lo, block_hi)
    }

    fn alloc(&mut self, stride: usize) {
        if stride <= INLINE_KEYS {
            match self {
                PartBuf::Inline { stride: s, has_couples, .. } => {
                    *s = stride as u8;
                    *has_couples = false;
                }
                PartBuf::Heap { .. } => {
                    *self = PartBuf::Inline { buf: [0; INLINE_KEYS * 5], link: [0; INLINE_KEYS], stride: stride as u8, has_couples: false };
                }
            }
        } else {
            let need = stride.checked_mul(6).expect("partition buffer size overflow");
            match self {
                PartBuf::Heap { buf, stride: s, has_couples } => {
                    buf.resize(need, 0);
                    *s = stride;
                    *has_couples = false;
                }
                PartBuf::Inline { .. } => {
                    *self = PartBuf::Heap { buf: vec![0; need], stride, has_couples: false };
                }
            }
        }
    }
}

/// Outcome of paired domain/target color refinement ([`Partition::refine_paired`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefineOutcome {
    /// Some block's domain and target key multisets disagreed; no bijection
    /// consistent with this partition can preserve the coloring.
    Incompatible,
    /// Every block's multisets agreed and no block was split.
    Unchanged,
    /// Every block's multisets agreed and at least one block was split.
    Refined,
}

/// Ordered block partition of every factor `K_g`: each block `[lo, hi)` maps
/// the domain keys `dom[off + lo .. off + hi]` bijectively onto the target
/// slots `tgt[off + lo .. off + hi]`, which are always kept sorted ascending.
///
/// Equal-length multi-element blocks in distinct factors may optionally be
/// coupled in lockstep via circular rings stored in `link[off + lo]`,
/// representing diagonal subgroups `{ (pi, pi, ...) }` without enumerating
/// `|B|!` singleton partitions.
#[derive(Clone, Default, Debug)]
pub struct Partition {
    buf: PartBuf,
    /// Number of slots sitting in blocks of size `>= 2`; `0` means complete.
    unpinned: usize,
}

impl Partition {
    #[inline]
    pub fn dom(&self) -> &[u16] {
        let s = self.buf.stride();
        &self.buf.raw()[..s]
    }

    #[inline]
    pub fn tgt(&self) -> &[u16] {
        let s = self.buf.stride();
        &self.buf.raw()[s..2 * s]
    }

    #[inline]
    pub fn pos_of(&self) -> &[u16] {
        let s = self.buf.stride();
        &self.buf.raw()[2 * s..3 * s]
    }

    #[inline]
    pub fn block_lo(&self) -> &[u16] {
        let s = self.buf.stride();
        &self.buf.raw()[3 * s..4 * s]
    }

    #[inline]
    pub fn block_hi(&self) -> &[u16] {
        let s = self.buf.stride();
        &self.buf.raw()[4 * s..5 * s]
    }

    #[inline]
    pub(super) fn link_at(&self, flat: usize) -> usize {
        self.buf.link_at(flat)
    }

    #[inline]
    pub(super) fn set_link(&mut self, flat: usize, val: usize) {
        self.buf.set_link(flat, val);
    }

    #[inline]
    pub(super) fn has_couples(&self) -> bool {
        self.buf.has_couples()
    }

    /// Number of slots sitting in blocks of size `>= 2`.
    #[inline]
    pub fn unpinned(&self) -> usize {
        self.unpinned
    }

    /// Reset to the coarsest partition for `fg` (one full block `[0, len)` per
    /// factor).
    pub fn reset(&mut self, fg: &impl FactorLayout) {
        let total = fg.total_keys();
        self.buf.alloc(total);
        let mut unpinned = 0usize;
        {
            let (dom, tgt, pos_of, block_lo, block_hi) = self.buf.split_mut();
            for g in 0..fg.num_factors() {
                let (off, len) = fg.factor_range(g);
                debug_assert!(len <= usize::from(u16::MAX));
                debug_assert!(off + len <= total);
                let n = len as u16;
                for i in 0..n {
                    let idx = off + i as usize;
                    dom[idx] = i;
                    tgt[idx] = i;
                    pos_of[idx] = i;
                    block_lo[idx] = 0;
                    block_hi[idx] = n;
                }
                if len > 1 {
                    unpinned += len;
                }
            }
        }
        for idx in 0..total {
            self.buf.set_link(idx, idx);
        }
        self.unpinned = unpinned;
    }

    #[inline]
    pub fn is_complete(&self) -> bool {
        self.unpinned == 0
    }

    /// True iff every key of factor `g` lies in a singleton block (no block of size `>= 2`).
    #[inline]
    pub fn factor_is_discrete(&self, fg: &impl FactorLayout, g: usize) -> bool {
        if self.unpinned == 0 {
            return true;
        }
        let (off, n) = fg.factor_range(g);
        let bhi = self.block_hi();
        for pos in 0..n {
            if bhi[off + pos] as usize != pos + 1 {
                return false;
            }
        }
        true
    }

    #[inline]
    pub fn is_pinned(&self, fg: &impl FactorLayout, g: usize, k: usize) -> bool {
        let (off, _) = fg.factor_range(g);
        let pos = self.pos_of()[off + k] as usize;
        self.block_hi()[off + pos] - self.block_lo()[off + pos] == 1
    }

    #[inline]
    pub fn pinned_target(&self, fg: &impl FactorLayout, g: usize, k: usize) -> Option<u16> {
        let (off, _) = fg.factor_range(g);
        let pos = self.pos_of()[off + k] as usize;
        (self.block_hi()[off + pos] - self.block_lo()[off + pos] == 1).then(|| self.tgt()[off + pos])
    }

    /// Pin domain key `(g, k)` to the target slot at position `slot_pos` within
    /// its current block `[lo, hi)`, keeping remaining target slots sorted.
    pub fn pin_to_slot(&mut self, fg: &impl FactorLayout, g: usize, k: usize, slot_pos: usize) {
        let (off, _) = fg.factor_range(g);
        let p = self.pos_of()[off + k] as usize;
        let lo = self.block_lo()[off + p] as usize;
        let hi = self.block_hi()[off + p] as usize;
        debug_assert!(slot_pos >= lo && slot_pos < hi);
        if hi - lo == 1 {
            return;
        }
        if !self.block_is_coupled(off + lo) {
            let (dom, tgt, pos_of, block_lo, block_hi) = self.buf.split_mut();
            if p != lo {
                let other = dom[off + lo] as usize;
                dom[off + lo] = k as u16;
                dom[off + p] = other as u16;
                pos_of[off + k] = lo as u16;
                pos_of[off + other] = p as u16;
            }
            if slot_pos != lo {
                let t = tgt[off + slot_pos];
                tgt.copy_within((off + lo)..(off + slot_pos), off + lo + 1);
                tgt[off + lo] = t;
            }
            block_hi[off + lo] = (lo + 1) as u16;
            for q in (lo + 1)..hi {
                block_lo[off + q] = (lo + 1) as u16;
            }
            self.unpinned -= 1 + usize::from(hi - (lo + 1) == 1);
            return;
        }
        self.pin_coupled_ring(fg, off + lo, hi - lo, p - lo, slot_pos - lo);
    }

    /// Rule 1: pin `(g, k)` to the smallest target slot in its current block.
    #[inline]
    pub fn pin_smallest(&mut self, fg: &impl FactorLayout, g: usize, k: usize) {
        let (off, _) = fg.factor_range(g);
        let p = self.pos_of()[off + k] as usize;
        let lo = self.block_lo()[off + p] as usize;
        self.pin_to_slot(fg, g, k, lo);
    }

    /// Rule 2: refine every block `B` of factor `g` into `(B \cap S)` followed
    /// by `(B \setminus S)`, mapping members onto the smallest target slots.
    pub fn split_by_pred(&mut self, fg: &impl FactorLayout, g: usize, mut in_set: impl FnMut(usize) -> bool, scratch: &mut Vec<u16>) {
        let (off, n) = fg.factor_range(g);
        let mut lo = 0usize;
        while lo < n {
            let hi = self.block_hi()[off + lo] as usize;
            let len = hi - lo;
            if len > 1 {
                if !self.block_is_coupled(off + lo) {
                    let (dom, _, pos_of, block_lo, block_hi) = self.buf.split_mut();
                    scratch.clear();
                    let mut write = lo;
                    for pos in lo..hi {
                        let k = dom[off + pos];
                        if in_set(k as usize) {
                            dom[off + write] = k;
                            write += 1;
                        } else {
                            scratch.push(k);
                        }
                    }
                    let mid = write;
                    if mid > lo && mid < hi {
                        dom[off + mid..off + hi].copy_from_slice(scratch);
                        for pos in lo..hi {
                            let k = dom[off + pos] as usize;
                            pos_of[off + k] = pos as u16;
                        }
                        for pos in lo..mid {
                            block_hi[off + pos] = mid as u16;
                        }
                        for pos in mid..hi {
                            block_lo[off + pos] = mid as u16;
                        }
                        self.unpinned -= usize::from(mid - lo == 1) + usize::from(hi - mid == 1);
                    }
                } else {
                    self.split_coupled_block(fg, off, lo, len, &mut in_set, scratch);
                }
            }
            lo = hi;
        }
    }

    /// Place `chosen` (a non-empty subset of `dom[off + lo .. off + hi]`) into
    /// `[lo, lo + chosen.len())` and the remainder into `[lo + chosen.len(), hi)`.
    pub fn bulk_place_first(&mut self, fg: &impl FactorLayout, g: usize, lo: usize, chosen: &[u16]) {
        let (off, _) = fg.factor_range(g);
        let hi = self.block_hi()[off + lo] as usize;
        let m = chosen.len();
        debug_assert_eq!(self.block_lo()[off + lo] as usize, lo);
        debug_assert!(m > 0 && lo + m <= hi);
        if lo + m == hi {
            return;
        }
        if !self.block_is_coupled(off + lo) {
            let (dom, _, pos_of, block_lo, block_hi) = self.buf.split_mut();
            let rem = hi - lo - m;
            let mut rest_inline = [0u16; INLINE_KEYS];
            let mut rest_heap: Vec<u16> = Vec::new();
            let mut rlen = 0usize;
            if rem <= INLINE_KEYS {
                for pos in lo..hi {
                    let k = dom[off + pos];
                    if !chosen.contains(&k) {
                        rest_inline[rlen] = k;
                        rlen += 1;
                    }
                }
                debug_assert_eq!(rlen, rem);
            } else {
                rest_heap.reserve(rem);
                for pos in lo..hi {
                    let k = dom[off + pos];
                    if !chosen.contains(&k) {
                        rest_heap.push(k);
                    }
                }
                debug_assert_eq!(rest_heap.len(), rem);
            }
            let mid = lo + m;
            dom[off + lo..off + mid].copy_from_slice(chosen);
            if rem <= INLINE_KEYS {
                dom[off + mid..off + hi].copy_from_slice(&rest_inline[..rlen]);
            } else {
                dom[off + mid..off + hi].copy_from_slice(&rest_heap);
            }
            for pos in lo..hi {
                let k = dom[off + pos] as usize;
                pos_of[off + k] = pos as u16;
            }
            for pos in lo..mid {
                block_hi[off + pos] = mid as u16;
            }
            for pos in mid..hi {
                block_lo[off + pos] = mid as u16;
            }
            self.unpinned -= usize::from(mid - lo == 1) + usize::from(hi - mid == 1);
            return;
        }
        self.bulk_place_coupled(fg, off, lo, hi - lo, chosen);
    }

    /// Rule 3 (fallible): for every block `B \subseteq D` of factor `g` with
    /// `|B| >= 2`, stably sort `B` by `cmp` and split into tied sub-blocks.
    ///
    /// Callers must ensure every block of factor `g` is either entirely inside
    /// or entirely outside `in_dom` (for example by calling
    /// [`Self::split_by_pred`] first), as only each block's first element is
    /// tested. If `cmp` returns `Err(e)`, the error is propagated immediately
    /// and the partition may be left partially refined (callers must discard
    /// or `reset` it before reuse).
    pub fn try_refine_by_cmp<E>(
        &mut self,
        fg: &impl FactorLayout,
        g: usize,
        mut in_dom: impl FnMut(usize) -> bool,
        mut cmp: impl FnMut(u16, u16) -> Result<Ordering, E>,
        scratch: &mut Vec<u16>,
    ) -> Result<(), E> {
        let (off, n) = fg.factor_range(g);
        let mut lo = 0usize;
        while lo < n {
            let hi = self.block_hi()[off + lo] as usize;
            let len = hi - lo;
            if len > 1 && in_dom(self.dom()[off + lo] as usize) {
                if !self.block_is_coupled(off + lo) {
                    let (dom, _, pos_of, block_lo, block_hi) = self.buf.split_mut();
                    try_stable_sort_u16(&mut dom[off + lo..off + hi], &mut cmp, scratch)?;
                    for pos in lo..hi {
                        let k = dom[off + pos] as usize;
                        pos_of[off + k] = pos as u16;
                    }
                    let mut sub_lo = lo;
                    while sub_lo < hi {
                        let mut sub_hi = sub_lo + 1;
                        while sub_hi < hi && cmp(dom[off + sub_hi - 1], dom[off + sub_hi])? == Ordering::Equal {
                            sub_hi += 1;
                        }
                        if sub_lo > lo || sub_hi < hi {
                            for pos in sub_lo..sub_hi {
                                block_lo[off + pos] = sub_lo as u16;
                                block_hi[off + pos] = sub_hi as u16;
                            }
                            if sub_hi - sub_lo == 1 {
                                self.unpinned -= 1;
                            }
                        }
                        sub_lo = sub_hi;
                    }
                } else {
                    self.refine_coupled_by_cmp(fg, off, lo, len, &mut cmp, scratch)?;
                }
            }
            lo = hi;
        }
        Ok(())
    }

    /// Rule 3 (infallible): stably sort every multi-element block `B \subseteq D`
    /// of factor `g` by `cmp` and split into tied sub-blocks.
    #[inline]
    pub fn refine_by_cmp(
        &mut self,
        fg: &impl FactorLayout,
        g: usize,
        in_dom: impl FnMut(usize) -> bool,
        mut cmp: impl FnMut(u16, u16) -> Ordering,
        scratch: &mut Vec<u16>,
    ) {
        let Ok(()) = self.try_refine_by_cmp::<Infallible>(fg, g, in_dom, |a, b| Ok(cmp(a, b)), scratch);
    }

    /// Paired color refinement for factor `g`: split every multi-element block
    /// `[lo, hi)` by sorting domain keys by `dom_key` and target slots by
    /// `(tgt_key, tgt_slot)` (keeping target slots sorted ascending inside each
    /// sub-block). Returns [`RefineOutcome::Incompatible`] if any block's sorted
    /// domain and target key multisets disagree.
    pub fn refine_paired<K: Ord>(
        &mut self,
        fg: &impl FactorLayout,
        g: usize,
        mut dom_key: impl FnMut(u16) -> K,
        mut tgt_key: impl FnMut(u16) -> K,
    ) -> RefineOutcome {
        debug_assert!(!self.has_couples());
        let (off, n) = fg.factor_range(g);
        let (dom, tgt, pos_of, block_lo, block_hi) = self.buf.split_mut();
        let mut refined = false;
        let mut lo = 0usize;
        while lo < n {
            let hi = block_hi[off + lo] as usize;
            let len = hi - lo;
            if len > 1 {
                let mut d_items: Vec<(K, u16)> = (lo..hi)
                    .map(|pos| {
                        let k = dom[off + pos];
                        (dom_key(k), k)
                    })
                    .collect();
                let mut t_items: Vec<(K, u16)> = (lo..hi)
                    .map(|pos| {
                        let t = tgt[off + pos];
                        (tgt_key(t), t)
                    })
                    .collect();
                d_items.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
                t_items.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
                if d_items.iter().zip(&t_items).any(|(d, t)| d.0 != t.0) {
                    return RefineOutcome::Incompatible;
                }
                if d_items[0].0 != d_items[len - 1].0 {
                    refined = true;
                    for i in 0..len {
                        let pos = lo + i;
                        let k = d_items[i].1;
                        dom[off + pos] = k;
                        tgt[off + pos] = t_items[i].1;
                        pos_of[off + k as usize] = pos as u16;
                    }
                    let mut sub_lo = 0usize;
                    while sub_lo < len {
                        let mut sub_hi = sub_lo + 1;
                        while sub_hi < len && d_items[sub_hi].0 == d_items[sub_lo].0 {
                            sub_hi += 1;
                        }
                        let abs_lo = lo + sub_lo;
                        let abs_hi = lo + sub_hi;
                        for pos in abs_lo..abs_hi {
                            block_lo[off + pos] = abs_lo as u16;
                            block_hi[off + pos] = abs_hi as u16;
                        }
                        if sub_hi - sub_lo == 1 {
                            self.unpinned -= 1;
                        }
                        sub_lo = sub_hi;
                    }
                }
            }
            lo = hi;
        }
        if refined {
            RefineOutcome::Refined
        } else {
            RefineOutcome::Unchanged
        }
    }

    /// Fill `dst` (`dst.len() >= fg.total_keys()`) with `dst[off + k] = target(k)`
    /// for this partition's current representative bijection `dom[pos] -> tgt[pos]`.
    pub fn fill_img_slice(&self, fg: &impl FactorLayout, dst: &mut [u16]) {
        let dom = self.dom();
        let tgt = self.tgt();
        for g in 0..fg.num_factors() {
            let (off, len) = fg.factor_range(g);
            for pos in 0..len {
                let k = dom[off + pos] as usize;
                dst[off + k] = tgt[off + pos];
            }
        }
    }

    /// Fill `img` (resized to `fg.total_keys()`) with `img[off + k] = target(k)`.
    pub fn fill_img_vec(&self, fg: &impl FactorLayout, img: &mut Vec<u16>) {
        img.resize(fg.total_keys(), 0);
        self.fill_img_slice(fg, img);
    }

    /// Fill `dst` (resized to `fg.total_keys()`) with `dst[off + k] = target(k)`.
    pub fn fill_img_buf(&self, fg: &impl FactorLayout, dst: &mut ImgBuf) {
        dst.resize(fg.total_keys());
        self.fill_img_slice(fg, dst.as_mut_slice());
    }

    /// Pack a complete partition (`fg.total_keys() <= INLINE_KEYS`) into a single
    /// `u64` with 4 bits per key: nibble `off + k` holds `target(k) < 16`.
    #[inline]
    pub fn pack_complete_img_u64(&self, fg: &impl FactorLayout) -> u64 {
        debug_assert!(self.is_complete());
        debug_assert!(fg.total_keys() <= INLINE_KEYS);
        let dom = self.dom();
        let tgt = self.tgt();
        let mut packed = 0u64;
        for g in 0..fg.num_factors() {
            let (off, len) = fg.factor_range(g);
            for pos in 0..len {
                let k = dom[off + pos] as usize;
                let t = tgt[off + pos] as u64;
                debug_assert!(t < 16);
                packed |= t << ((off + k) * 4);
            }
        }
        packed
    }

    /// Reconstruct a complete inline [`Partition`] from a 4-bit-per-key `u64`
    /// image produced by [`Self::pack_complete_img_u64`].
    #[inline]
    pub fn from_packed_img_u64(fg: &impl FactorLayout, packed: u64) -> Self {
        let total = fg.total_keys();
        debug_assert!(total <= INLINE_KEYS);
        let mut part = Partition {
            buf: PartBuf::Inline { buf: [0u16; INLINE_KEYS * 5], link: [0u8; INLINE_KEYS], stride: total as u8, has_couples: false },
            unpinned: 0,
        };
        {
            let (dom, tgt, pos_of, block_lo, block_hi) = part.buf.split_mut();
            for g in 0..fg.num_factors() {
                let (off, len) = fg.factor_range(g);
                for k in 0..len {
                    let idx = off + k;
                    dom[idx] = k as u16;
                    tgt[idx] = ((packed >> (idx * 4)) & 0xf) as u16;
                    pos_of[idx] = k as u16;
                    block_lo[idx] = k as u16;
                    block_hi[idx] = (k + 1) as u16;
                }
            }
        }
        for idx in 0..total {
            part.buf.set_link(idx, idx);
        }
        part
    }

    /// True iff the identity permutation is consistent with this partition
    /// (every domain key `k` lies in a block whose target set contains `k`,
    /// and coupled rings admit a single shared index permutation matching identity).
    pub fn contains_identity(&self, fg: &impl FactorLayout) -> bool {
        let dom = self.dom();
        let tgt = self.tgt();
        let block_lo = self.block_lo();
        let block_hi = self.block_hi();
        for g in 0..fg.num_factors() {
            let (off, len) = fg.factor_range(g);
            let mut lo = 0usize;
            while lo < len {
                let hi = block_hi[off + lo] as usize;
                let blen = hi - lo;
                if blen == 1 {
                    if tgt[off + lo] != dom[off + lo] {
                        return false;
                    }
                } else if !self.block_is_coupled(off + lo) {
                    for pos in lo..hi {
                        let k = dom[off + pos];
                        if tgt[off + lo..off + hi].binary_search(&k).is_err() {
                            return false;
                        }
                    }
                } else {
                    // Check each coupled ring once at its minimum flat block start.
                    let start = off + lo;
                    if self.is_ring_min(start) {
                        for i in 0..blen {
                            let Ok(t_idx) = tgt[start..start + blen].binary_search(&dom[start + i]) else {
                                return false;
                            };
                            let mut cur = self.link_at(start);
                            while cur != start {
                                if tgt[cur + t_idx] != dom[cur + i] {
                                    return false;
                                }
                                cur = self.link_at(cur);
                            }
                        }
                    }
                }
                debug_assert_eq!(block_lo[off + lo] as usize, lo);
                lo = hi;
            }
        }
        true
    }

    /// Sort `dom[lo..hi]` ascending inside any remaining unpinned block so the
    /// representative permutation maximizes fixed points and is deterministic.
    pub fn canonicalize_unpinned_blocks(&mut self, fg: &impl FactorLayout) {
        if !self.has_couples() {
            let (dom, _, pos_of, _, block_hi) = self.buf.split_mut();
            for g in 0..fg.num_factors() {
                let (off, n) = fg.factor_range(g);
                let mut lo = 0usize;
                while lo < n {
                    let hi = block_hi[off + lo] as usize;
                    if hi - lo > 1 {
                        dom[off + lo..off + hi].sort_unstable();
                        for pos in lo..hi {
                            let k = dom[off + pos] as usize;
                            pos_of[off + k] = pos as u16;
                        }
                    }
                    lo = hi;
                }
            }
            return;
        }
        for g in 0..fg.num_factors() {
            let (off, n) = fg.factor_range(g);
            let mut lo = 0usize;
            while lo < n {
                let hi = self.block_hi()[off + lo] as usize;
                let len = hi - lo;
                if len > 1 {
                    let start = off + lo;
                    if !self.block_is_coupled(start) {
                        let (dom, _, pos_of, _, _) = self.buf.split_mut();
                        dom[start..start + len].sort_unstable();
                        for pos in lo..hi {
                            let k = dom[off + pos] as usize;
                            pos_of[off + k] = pos as u16;
                        }
                    } else if self.is_ring_min(start) {
                        let mut perm_inline = [0u16; INLINE_KEYS];
                        let mut perm_heap = if len > INLINE_KEYS { vec![0u16; len] } else { Vec::new() };
                        let perm: &mut [u16] = if len <= INLINE_KEYS { &mut perm_inline[..len] } else { &mut perm_heap };
                        for (i, slot) in perm.iter_mut().enumerate() {
                            *slot = i as u16;
                        }
                        {
                            let dom = self.dom();
                            perm.sort_unstable_by_key(|&i| dom[start + i as usize]);
                        }
                        let splits = [(0, len)];
                        self.reorder_and_split_ring(fg, start, len, perm, &splits);
                    }
                }
                lo = hi;
            }
        }
    }

    /// Merge any factor-`g` blocks that share an equivalence class in `class_id`
    /// (`class_id.len() == n <= INLINE_KEYS`) into a single unpinned block whose
    /// targets are sorted ascending.
    ///
    /// A class `c` is merged only when it has at least two keys, its keys span
    /// at least two current blocks, and every current block intersecting `c` is
    /// contained wholly within `c`. All other blocks and factors remain intact.
    pub fn merge_factor_classes(&mut self, fg: &impl FactorLayout, g: usize, class_id: &[u8]) {
        let (off, n) = fg.factor_range(g);
        debug_assert_eq!(class_id.len(), n);
        debug_assert!(n <= INLINE_KEYS);

        let mut class_count = [0u8; INLINE_KEYS];
        for &c in class_id {
            debug_assert!((c as usize) < INLINE_KEYS);
            class_count[c as usize] += 1;
        }
        let mut class_blocks = [0u8; INLINE_KEYS];
        let mut class_straddles = [false; INLINE_KEYS];
        let mut old_u = 0usize;
        {
            let dom = self.dom();
            let bhi = self.block_hi();
            let mut lo = 0usize;
            while lo < n {
                let hi = bhi[off + lo] as usize;
                if hi - lo > 1 {
                    old_u += hi - lo;
                }
                let c0 = class_id[dom[off + lo] as usize] as usize;
                let mut pure = true;
                for pos in (lo + 1)..hi {
                    if class_id[dom[off + pos] as usize] as usize != c0 {
                        pure = false;
                        break;
                    }
                }
                if pure {
                    class_blocks[c0] += 1;
                } else {
                    for pos in lo..hi {
                        class_straddles[class_id[dom[off + pos] as usize] as usize] = true;
                    }
                }
                lo = hi;
            }
        }

        let mut mergeable = [false; INLINE_KEYS];
        let mut any_merge = false;
        for c in 0..INLINE_KEYS {
            if class_count[c] >= 2 && class_blocks[c] >= 2 && !class_straddles[c] {
                mergeable[c] = true;
                any_merge = true;
            }
        }
        if !any_merge {
            return;
        }

        let mut new_dom = [0u16; INLINE_KEYS];
        let mut new_tgt = [0u16; INLINE_KEYS];
        let mut new_blo = [0u16; INLINE_KEYS];
        let mut new_bhi = [0u16; INLINE_KEYS];
        let mut emitted = [false; INLINE_KEYS];
        let mut out = 0usize;
        let mut new_u = 0usize;
        {
            let dom = self.dom();
            let tgt = self.tgt();
            let bhi = self.block_hi();
            let mut lo = 0usize;
            while lo < n {
                let hi = bhi[off + lo] as usize;
                let c0 = class_id[dom[off + lo] as usize] as usize;
                if mergeable[c0] {
                    if !emitted[c0] {
                        emitted[c0] = true;
                        let dst_lo = out;
                        for pos in 0..n {
                            let k = dom[off + pos];
                            if class_id[k as usize] as usize == c0 {
                                new_dom[out] = k;
                                new_tgt[out] = tgt[off + pos];
                                out += 1;
                            }
                        }
                        let dst_hi = out;
                        new_dom[dst_lo..dst_hi].sort_unstable();
                        new_tgt[dst_lo..dst_hi].sort_unstable();
                        for p in dst_lo..dst_hi {
                            new_blo[p] = dst_lo as u16;
                            new_bhi[p] = dst_hi as u16;
                        }
                        new_u += dst_hi - dst_lo;
                    }
                } else {
                    let dst_lo = out;
                    let len = hi - lo;
                    new_dom[dst_lo..dst_lo + len].copy_from_slice(&dom[off + lo..off + hi]);
                    new_tgt[dst_lo..dst_lo + len].copy_from_slice(&tgt[off + lo..off + hi]);
                    for p in dst_lo..dst_lo + len {
                        new_blo[p] = dst_lo as u16;
                        new_bhi[p] = (dst_lo + len) as u16;
                    }
                    if len > 1 {
                        new_u += len;
                    }
                    out += len;
                }
                lo = hi;
            }
        }
        debug_assert_eq!(out, n);

        debug_assert!(!self.factor_has_couples(fg, g));
        {
            let (dom, tgt, pos_of, block_lo, block_hi) = self.buf.split_mut();
            dom[off..off + n].copy_from_slice(&new_dom[..n]);
            tgt[off..off + n].copy_from_slice(&new_tgt[..n]);
            block_lo[off..off + n].copy_from_slice(&new_blo[..n]);
            block_hi[off..off + n].copy_from_slice(&new_bhi[..n]);
            for pos in 0..n {
                pos_of[off + dom[off + pos] as usize] = pos as u16;
            }
        }
        for pos in 0..n {
            self.set_link(off + pos, off + pos);
        }
        self.unpinned = self.unpinned - old_u + new_u;
    }

    /// Check `pred(&swap_img)` on every adjacent transposition generating the
    /// free blocks (and any coupled rings) of factor `g`.
    pub fn all_factor_block_swaps(&self, fg: &impl FactorLayout, g: usize, mut pred: impl FnMut(&[u16]) -> bool) -> bool {
        let mut swap_img = ImgBuf::default();
        swap_img.resize(fg.total_keys());
        fill_identity_img(fg, swap_img.as_mut_slice());
        let block_hi = self.block_hi();
        let (off, n) = fg.factor_range(g);
        let mut lo = 0usize;
        while lo < n {
            let hi = block_hi[off + lo] as usize;
            if hi - lo > 1 && !self.ring_adjacent_swaps_infallible(fg, off + lo, hi - lo, &mut swap_img, &mut pred) {
                return false;
            }
            lo = hi;
        }
        true
    }

    /// Check `pred(&swap_img)` on every adjacent transposition generating the
    /// free blocks (and coupled rings) of `self` that intersect `active`.
    ///
    /// Returns `Ok(true)` iff every such transposition satisfies `pred`
    /// (short-circuiting on the first `Ok(false)` or `Err`). Since adjacent
    /// swaps generate `prod_R Sym(R)`, invariance under them proves every
    /// completion of `self` acts identically on the tested value.
    pub fn try_all_active_block_swaps<E>(
        &self,
        fg: &impl FactorLayout,
        active: &[(usize, usize)],
        mut pred: impl FnMut(&[u16]) -> Result<bool, E>,
    ) -> Result<bool, E> {
        let mut swap_img = ImgBuf::default();
        swap_img.resize(fg.total_keys());
        fill_identity_img(fg, swap_img.as_mut_slice());
        let dom = self.dom();
        let block_hi = self.block_hi();
        for g in 0..fg.num_factors() {
            if !self.has_couples() && !active.iter().any(|&(ag, _)| ag == g) {
                continue;
            }
            let (off, n) = fg.factor_range(g);
            let mut lo = 0usize;
            while lo < n {
                let hi = block_hi[off + lo] as usize;
                let len = hi - lo;
                if len > 1 {
                    let start = off + lo;
                    let touches_active = if !self.block_is_coupled(start) {
                        (lo..hi).any(|pos| active.contains(&(g, dom[off + pos] as usize)))
                    } else {
                        // Visit each coupled ring once at its minimum flat start.
                        let mut is_min = true;
                        let mut hit = (0..len).any(|d| active.contains(&(g, dom[start + d] as usize)));
                        let mut cur = self.link_at(start);
                        while cur != start {
                            if cur < start {
                                is_min = false;
                                break;
                            }
                            if !hit {
                                let (gc, _) = factor_of_flat(fg, cur);
                                hit = (0..len).any(|d| active.contains(&(gc, dom[cur + d] as usize)));
                            }
                            cur = self.link_at(cur);
                        }
                        is_min && hit
                    };
                    if touches_active && !self.try_ring_adjacent_swaps(fg, start, len, &mut swap_img, &mut pred)? {
                        return Ok(false);
                    }
                }
                lo = hi;
            }
        }
        Ok(true)
    }

    /// Infallible wrapper around [`Self::try_all_active_block_swaps`].
    #[inline]
    pub fn all_active_block_swaps(&self, fg: &impl FactorLayout, active: &[(usize, usize)], mut pred: impl FnMut(&[u16]) -> bool) -> bool {
        let Ok(ok) = self.try_all_active_block_swaps::<Infallible>(fg, active, |swap_img| Ok(pred(swap_img)));
        ok
    }

    /// Visit every partition obtained by pinning each `(g, k)` in `active`
    /// across every available slot in its current block (in ascending slot
    /// order), leaving all inactive blocks intact.
    pub fn try_for_each_active_completion<E>(
        self,
        fg: &impl FactorLayout,
        active: &[(usize, usize)],
        mut visit: impl FnMut(Partition) -> Result<(), E>,
    ) -> Result<(), E> {
        fn dfs<L: FactorLayout, E>(
            fg: &L,
            active: &[(usize, usize)],
            part: Partition,
            idx: usize,
            visit: &mut impl FnMut(Partition) -> Result<(), E>,
        ) -> Result<(), E> {
            if idx == active.len() {
                return visit(part);
            }
            let (g, k) = active[idx];
            let (off, _) = fg.factor_range(g);
            let p = part.pos_of()[off + k] as usize;
            let lo = part.block_lo()[off + p] as usize;
            let hi = part.block_hi()[off + p] as usize;
            if hi - lo == 1 {
                return dfs(fg, active, part, idx + 1, visit);
            }
            for slot_pos in lo..hi {
                let mut next = part.clone();
                next.pin_to_slot(fg, g, k, slot_pos);
                dfs(fg, active, next, idx + 1, visit)?;
            }
            Ok(())
        }
        dfs(fg, active, self, 0, &mut visit)
    }

    /// Infallible wrapper around [`Self::try_for_each_active_completion`].
    #[inline]
    pub fn for_each_active_completion(self, fg: &impl FactorLayout, active: &[(usize, usize)], mut visit: impl FnMut(Partition)) {
        let Ok(()) = self.try_for_each_active_completion::<Infallible>(fg, active, |leaf| {
            visit(leaf);
            Ok(())
        });
    }
}

/// Fill `dst` (`dst.len() >= fg.total_keys()`) with the identity image table
/// (`dst[off + k] = k` for each factor `g`).
pub fn fill_identity_img(fg: &(impl FactorLayout + ?Sized), dst: &mut [u16]) {
    for g in 0..fg.num_factors() {
        let (off, len) = fg.factor_range(g);
        for i in 0..len {
            dst[off + i] = i as u16;
        }
    }
}

/// Advance `a` in place to its next lexicographical permutation, returning
/// `false` if `a` is already the lexicographically largest permutation.
pub fn next_lex_perm(a: &mut [u16]) -> bool {
    let n = a.len();
    if n < 2 {
        return false;
    }
    let mut i = n - 2;
    while a[i] >= a[i + 1] {
        if i == 0 {
            return false;
        }
        i -= 1;
    }
    let mut j = n - 1;
    while a[j] <= a[i] {
        j -= 1;
    }
    a.swap(i, j);
    a[i + 1..].reverse();
    true
}

/// Visit every non-identity flat factor permutation image of `fg` in exact
/// mixed-radix lexicographical order (factor `0` advancing fastest, matching
/// mixed-radix Lehmer ranking).
pub fn for_each_non_identity_factor_img(fg: &(impl FactorLayout + ?Sized), mut visit: impl FnMut(&[u16])) {
    let nf = fg.num_factors();
    if nf == 0 {
        return;
    }
    let mut cur = vec![0u16; fg.total_keys()];
    fill_identity_img(fg, &mut cur);
    loop {
        let mut advanced = false;
        for g in 0..nf {
            let (off, len) = fg.factor_range(g);
            if next_lex_perm(&mut cur[off..off + len]) {
                advanced = true;
                break;
            }
            for (i, slot) in cur[off..off + len].iter_mut().enumerate() {
                *slot = i as u16;
            }
        }
        if !advanced {
            break;
        }
        visit(&cur);
    }
}

/// Fallible stable sort: insertion sort for small slices (`<= 16`), bottom-up
/// merge sort using `scratch` for larger blocks.
fn try_stable_sort_u16<E>(
    slice: &mut [u16],
    cmp: &mut impl FnMut(u16, u16) -> Result<Ordering, E>,
    scratch: &mut Vec<u16>,
) -> Result<(), E> {
    let n = slice.len();
    if n <= 16 {
        for i in 1..n {
            let key = slice[i];
            let mut j = i;
            while j > 0 && cmp(key, slice[j - 1])? == Ordering::Less {
                slice[j] = slice[j - 1];
                j -= 1;
            }
            slice[j] = key;
        }
        return Ok(());
    }
    scratch.resize(n, 0);
    let mut width = 1usize;
    while width < n {
        let mut lo = 0usize;
        while lo < n {
            let mid = (lo + width).min(n);
            let hi = (lo + 2 * width).min(n);
            let (mut i, mut j, mut out) = (lo, mid, lo);
            while i < mid && j < hi {
                if cmp(slice[j], slice[i])? == Ordering::Less {
                    scratch[out] = slice[j];
                    j += 1;
                } else {
                    scratch[out] = slice[i];
                    i += 1;
                }
                out += 1;
            }
            while i < mid {
                scratch[out] = slice[i];
                i += 1;
                out += 1;
            }
            while j < hi {
                scratch[out] = slice[j];
                j += 1;
                out += 1;
            }
            slice[lo..hi].copy_from_slice(&scratch[lo..hi]);
            lo = hi;
        }
        width *= 2;
    }
    Ok(())
}

/// Pack the identity image (`fg.total_keys() <= INLINE_KEYS`) into a `u64`
/// matching [`Partition::pack_complete_img_u64`].
#[inline]
pub fn pack_identity_img_u64(fg: &impl FactorLayout) -> u64 {
    debug_assert!(fg.total_keys() <= INLINE_KEYS);
    let mut packed = 0u64;
    for g in 0..fg.num_factors() {
        let (off, len) = fg.factor_range(g);
        for k in 0..len {
            packed |= (k as u64) << ((off + k) * 4);
        }
    }
    packed
}

/// Unpack a 4-bit-per-key `u64` image into `dst` (resized to `total_keys`).
#[inline]
pub fn unpack_img_u64(packed: u64, total_keys: usize, dst: &mut ImgBuf) {
    debug_assert!(total_keys <= INLINE_KEYS);
    dst.resize(total_keys);
    for (i, slot) in dst.as_mut_slice().iter_mut().enumerate() {
        *slot = ((packed >> (i * 4)) & 0xf) as u16;
    }
}

#[cfg(test)]
mod tests;

//! Lockstep cross-factor block coupling (`Partition::couple_blocks`) via
//! circular rings stored in `Partition`'s compact per-key link table.

use std::cmp::Ordering;
use std::convert::Infallible;

use super::{FactorLayout, ImgBuf, Partition, INLINE_KEYS};
use crate::sort::{try_stable_sort_by, MergeOrder};

#[inline]
pub(super) fn factor_of_flat(fg: &impl FactorLayout, flat: usize) -> (usize, usize) {
    for g in 0..fg.num_factors() {
        let (off, n) = fg.factor_range(g);
        if flat < off + n {
            return (g, off);
        }
    }
    unreachable!("flat index {flat} out of factor layout range")
}

impl Partition {
    /// Collect the circular ring of flat block-start indices beginning at `start`.
    #[inline]
    fn collect_ring(&self, start: usize, inline_buf: &mut [usize; INLINE_KEYS], heap_buf: &mut Vec<usize>) -> usize {
        let mut r = 0usize;
        let mut cur = start;
        loop {
            if r < INLINE_KEYS {
                inline_buf[r] = cur;
            } else {
                if r == INLINE_KEYS {
                    heap_buf.extend_from_slice(inline_buf);
                }
                heap_buf.push(cur);
            }
            r += 1;
            cur = self.link_at(cur);
            if cur == start {
                break;
            }
        }
        r
    }

    /// True iff `start` is the smallest flat index in its circular ring.
    #[inline]
    pub(super) fn is_ring_min(&self, start: usize) -> bool {
        let mut cur = self.link_at(start);
        while cur != start {
            if cur < start {
                return false;
            }
            cur = self.link_at(cur);
        }
        true
    }

    /// True iff the block starting at flat index `flat_lo = off + lo` is coupled
    /// in lockstep with at least one block in another factor.
    #[inline]
    pub fn block_is_coupled(&self, flat_lo: usize) -> bool {
        self.has_couples() && self.link_at(flat_lo) != flat_lo
    }

    /// True iff any unpinned block of factor `g` is coupled with another factor.
    #[inline]
    pub fn factor_has_couples(&self, fg: &impl FactorLayout, g: usize) -> bool {
        if !self.has_couples() {
            return false;
        }
        let (off, n) = fg.factor_range(g);
        let bhi = self.block_hi();
        let mut lo = 0usize;
        while lo < n {
            let hi = bhi[off + lo] as usize;
            if hi - lo > 1 && self.link_at(off + lo) != off + lo {
                return true;
            }
            lo = hi;
        }
        false
    }

    /// True iff factor `target_g` participates in the coupled ring containing
    /// the block starting at `flat_lo`.
    #[inline]
    pub fn ring_contains_factor(&self, fg: &impl FactorLayout, flat_lo: usize, target_g: usize) -> bool {
        let mut cur = flat_lo;
        loop {
            if factor_of_flat(fg, cur).0 == target_g {
                return true;
            }
            if !self.has_couples() {
                return false;
            }
            cur = self.link_at(cur);
            if cur == flat_lo {
                return false;
            }
        }
    }

    /// True iff `(g, k)`'s current block lies in the coupled ring containing
    /// `flat_lo` (including when `(g, k)`'s block starts at `flat_lo` itself).
    #[inline]
    pub fn key_block_in_ring(&self, fg: &impl FactorLayout, flat_lo: usize, g: usize, k: usize) -> bool {
        let (off_g, _) = fg.factor_range(g);
        let pos = self.pos_of()[off_g + k] as usize;
        let target_lo = off_g + self.block_lo()[off_g + pos] as usize;
        if target_lo == flat_lo {
            return true;
        }
        if !self.has_couples() {
            return false;
        }
        let mut cur = self.link_at(flat_lo);
        while cur != flat_lo {
            if cur == target_lo {
                return true;
            }
            cur = self.link_at(cur);
        }
        false
    }

    /// True iff `(g, k)`'s current block belongs to factor `target_g` or is
    /// coupled in lockstep with a block of `target_g`.
    #[inline]
    pub fn key_block_coupled_to_factor(&self, fg: &impl FactorLayout, g: usize, k: usize, target_g: usize) -> bool {
        if g == target_g {
            return true;
        }
        if !self.has_couples() {
            return false;
        }
        let (off_g, _) = fg.factor_range(g);
        let pos = self.pos_of()[off_g + k] as usize;
        let lo = self.block_lo()[off_g + pos] as usize;
        let hi = self.block_hi()[off_g + pos] as usize;
        hi - lo > 1 && self.ring_contains_factor(fg, off_g + lo, target_g)
    }

    /// True iff `factors` contains at least two distinct factors that share a
    /// coupled multi-element block ring in `self`.
    pub fn factors_share_coupled_ring(&self, fg: &impl FactorLayout, factors: &[u16]) -> bool {
        if !self.has_couples() || factors.len() < 2 {
            return false;
        }
        for (i, &g_u16) in factors.iter().enumerate() {
            let g = g_u16 as usize;
            let (off, n) = fg.factor_range(g);
            let bhi = self.block_hi();
            let mut lo = 0usize;
            while lo < n {
                let hi = bhi[off + lo] as usize;
                let start = off + lo;
                if hi - lo > 1 && self.block_is_coupled(start) {
                    for &g2_u16 in &factors[i + 1..] {
                        if self.ring_contains_factor(fg, start, g2_u16 as usize) {
                            return true;
                        }
                    }
                }
                lo = hi;
            }
        }
        false
    }

    /// Pin every multi-element block of factor `g` (and every block coupled to
    /// it in lockstep) to its current representative singletons.
    pub fn pin_factor_rings_current(&mut self, fg: &impl FactorLayout, g: usize) {
        let (off, n) = fg.factor_range(g);
        let mut lo = 0usize;
        while lo < n {
            let hi = self.block_hi()[off + lo] as usize;
            let len = hi - lo;
            if len > 1 {
                let mut ring_inline = [0usize; INLINE_KEYS];
                let mut ring_heap = Vec::new();
                let r = self.collect_ring(off + lo, &mut ring_inline, &mut ring_heap);
                let ring: &[usize] = if r <= INLINE_KEYS { &ring_inline[..r] } else { &ring_heap };
                for &cur in ring {
                    let (_, off_c) = factor_of_flat(fg, cur);
                    let lo_c = cur - off_c;
                    {
                        let (_, _, _, block_lo, block_hi) = self.buf.split_mut();
                        for p in 0..len {
                            block_lo[cur + p] = (lo_c + p) as u16;
                            block_hi[cur + p] = (lo_c + p + 1) as u16;
                        }
                    }
                    for p in 0..len {
                        self.set_link(cur + p, cur + p);
                    }
                    self.unpinned -= len;
                }
            }
            lo = hi;
        }
    }

    /// Restore every multi-element block of factor `g` (and every block coupled
    /// to it in `src`) from `src`, leaving all other blocks in `self` intact.
    ///
    /// Expects the positions belonging to `g`'s rings in `src` to currently be
    /// pinned singletons in `self` (as after [`Self::pin_factor_rings_current`]).
    pub fn copy_factor_rings_from(&mut self, fg: &impl FactorLayout, g: usize, src: &Partition) {
        debug_assert_eq!(self.buf.stride(), src.buf.stride());
        let (off, n) = fg.factor_range(g);
        let mut lo = 0usize;
        while lo < n {
            let hi = src.block_hi()[off + lo] as usize;
            let len = hi - lo;
            if len > 1 {
                let mut ring_inline = [0usize; INLINE_KEYS];
                let mut ring_heap = Vec::new();
                let r = src.collect_ring(off + lo, &mut ring_inline, &mut ring_heap);
                let ring: &[usize] = if r <= INLINE_KEYS { &ring_inline[..r] } else { &ring_heap };
                if r > 1 {
                    self.buf.set_has_couples(true);
                }
                for &cur in ring {
                    let (_, off_c) = factor_of_flat(fg, cur);
                    let lo_c = cur - off_c;
                    {
                        let (dom, tgt, pos_of, block_lo, block_hi) = self.buf.split_mut();
                        for p in 0..len {
                            debug_assert_eq!(block_hi[cur + p] - block_lo[cur + p], 1);
                        }
                        dom[cur..cur + len].copy_from_slice(&src.dom()[cur..cur + len]);
                        tgt[cur..cur + len].copy_from_slice(&src.tgt()[cur..cur + len]);
                        block_lo[cur..cur + len].copy_from_slice(&src.block_lo()[cur..cur + len]);
                        block_hi[cur..cur + len].copy_from_slice(&src.block_hi()[cur..cur + len]);
                        for p in 0..len {
                            pos_of[off_c + dom[cur + p] as usize] = (lo_c + p) as u16;
                        }
                    }
                    for p in 0..len {
                        self.set_link(cur + p, src.link_at(cur + p));
                    }
                    self.unpinned += len;
                }
            }
            lo = hi;
        }
    }

    /// Pin every unpinned key not participating in any ring of `excluded_g` to
    /// its target in `packed` (4-bit-per-key complete image), leaving all rings
    /// of `excluded_g` intact.
    pub fn pin_non_ring_keys_from_packed_u64(&mut self, fg: &impl FactorLayout, excluded_g: usize, packed: u64) {
        debug_assert!(fg.total_keys() <= INLINE_KEYS);
        for f in 0..fg.num_factors() {
            if f == excluded_g {
                continue;
            }
            let (off, n) = fg.factor_range(f);
            for k in 0..n {
                if self.is_pinned(fg, f, k) || self.key_block_coupled_to_factor(fg, f, k, excluded_g) {
                    continue;
                }
                let want_t = ((packed >> ((off + k) * 4)) & 0xf) as u16;
                let pos = self.pos_of()[off + k] as usize;
                let lo = self.block_lo()[off + pos] as usize;
                let hi = self.block_hi()[off + pos] as usize;
                let slot_pos = (lo..hi).find(|&p| self.tgt()[off + p] == want_t).expect("packed target in block");
                self.pin_to_slot(fg, f, k, slot_pos);
            }
        }
    }

    /// Couple the unpinned block `(g1, [lo1, lo1 + len))` in lockstep with the
    /// equal-length uncoupled block `(g2, [lo2, lo2 + len))` (`g2` not already
    /// in `(g1, lo1)`'s ring), reordering `dom[off2 + lo2 .. off2 + lo2 + len]`
    /// to `paired_dom2` so index `i` in block 1 pairs with index `i` in block 2.
    pub fn couple_blocks(&mut self, fg: &impl FactorLayout, g1: usize, lo1: usize, g2: usize, lo2: usize, paired_dom2: &[u16]) {
        let (off1, _) = fg.factor_range(g1);
        let (off2, _) = fg.factor_range(g2);
        let flat1 = off1 + lo1;
        let flat2 = off2 + lo2;
        let len = self.block_hi()[flat1] as usize - lo1;
        debug_assert!(g1 != g2);
        debug_assert!(len >= 2);
        debug_assert_eq!(self.block_lo()[flat1] as usize, lo1);
        debug_assert_eq!(self.block_lo()[flat2] as usize, lo2);
        debug_assert_eq!(self.block_hi()[flat2] as usize - lo2, len);
        debug_assert_eq!(paired_dom2.len(), len);
        debug_assert!(!self.block_is_coupled(flat2));
        debug_assert!(!self.ring_contains_factor(fg, flat1, g2));

        {
            let (dom, _, pos_of, _, _) = self.buf.split_mut();
            dom[flat2..flat2 + len].copy_from_slice(paired_dom2);
            for (i, &k) in paired_dom2.iter().enumerate() {
                pos_of[off2 + k as usize] = (lo2 + i) as u16;
            }
        }
        let next1 = self.link_at(flat1);
        self.set_link(flat2, next1);
        self.set_link(flat1, flat2);
        self.buf.set_has_couples(true);
    }

    /// Apply an index permutation `perm` (`new_dom[i] = old_dom[perm[i]]`) and
    /// sub-block boundaries `splits` (partitioning `0..len`) across every block
    /// in the coupled ring starting at `start_flat`.
    pub(super) fn reorder_and_split_ring(
        &mut self,
        fg: &impl FactorLayout,
        start_flat: usize,
        len: usize,
        perm: &[u16],
        splits: &[(usize, usize)],
    ) {
        let mut ring_inline = [0usize; INLINE_KEYS];
        let mut ring_heap = Vec::new();
        let r = self.collect_ring(start_flat, &mut ring_inline, &mut ring_heap);
        let ring: &[usize] = if r <= INLINE_KEYS { &ring_inline[..r] } else { &ring_heap };

        let mut old_inline = [0u16; INLINE_KEYS];
        let mut old_heap = if len > INLINE_KEYS { vec![0u16; len] } else { Vec::new() };
        for (idx_r, &cur) in ring.iter().enumerate() {
            let (_, off_c) = factor_of_flat(fg, cur);
            let lo_c = cur - off_c;
            {
                let (dom, _, pos_of, block_lo, block_hi) = self.buf.split_mut();
                let old_dom: &mut [u16] = if len <= INLINE_KEYS { &mut old_inline[..len] } else { &mut old_heap };
                old_dom.copy_from_slice(&dom[cur..cur + len]);
                for (i, &src_i) in perm.iter().enumerate() {
                    let k = old_dom[src_i as usize];
                    dom[cur + i] = k;
                    pos_of[off_c + k as usize] = (lo_c + i) as u16;
                }
                for &(s_lo, s_hi) in splits {
                    for i in s_lo..s_hi {
                        block_lo[cur + i] = (lo_c + s_lo) as u16;
                        block_hi[cur + i] = (lo_c + s_hi) as u16;
                    }
                }
            }
            let next_cur = ring[(idx_r + 1) % r];
            for &(s_lo, s_hi) in splits {
                if s_hi - s_lo == 1 {
                    self.set_link(cur + s_lo, cur + s_lo);
                    self.unpinned -= 1;
                } else {
                    self.set_link(cur + s_lo, next_cur + s_lo);
                }
            }
        }
    }

    pub(super) fn pin_coupled_ring(&mut self, fg: &impl FactorLayout, start_flat: usize, len: usize, d_key: usize, d_tgt: usize) {
        let mut ring_inline = [0usize; INLINE_KEYS];
        let mut ring_heap = Vec::new();
        let r = self.collect_ring(start_flat, &mut ring_inline, &mut ring_heap);
        let ring: &[usize] = if r <= INLINE_KEYS { &ring_inline[..r] } else { &ring_heap };
        for (idx_r, &cur) in ring.iter().enumerate() {
            let (_, off_c) = factor_of_flat(fg, cur);
            let lo_c = cur - off_c;
            {
                let (dom, tgt, pos_of, block_lo, block_hi) = self.buf.split_mut();
                if d_key != 0 {
                    let k_move = dom[cur + d_key] as usize;
                    let k_other = dom[cur] as usize;
                    dom[cur] = k_move as u16;
                    dom[cur + d_key] = k_other as u16;
                    pos_of[off_c + k_move] = lo_c as u16;
                    pos_of[off_c + k_other] = (lo_c + d_key) as u16;
                }
                if d_tgt != 0 {
                    let t = tgt[cur + d_tgt];
                    tgt.copy_within(cur..(cur + d_tgt), cur + 1);
                    tgt[cur] = t;
                }
                block_hi[cur] = (lo_c + 1) as u16;
                for q in 1..len {
                    block_lo[cur + q] = (lo_c + 1) as u16;
                }
            }
            self.set_link(cur, cur);
            if len - 1 == 1 {
                self.set_link(cur + 1, cur + 1);
                self.unpinned -= 2;
            } else {
                let next_cur = ring[(idx_r + 1) % r];
                self.set_link(cur + 1, next_cur + 1);
                self.unpinned -= 1;
            }
        }
    }

    pub(super) fn split_coupled_block(
        &mut self,
        fg: &impl FactorLayout,
        off: usize,
        lo: usize,
        len: usize,
        in_set: &mut impl FnMut(usize) -> bool,
        scratch: &mut Vec<u16>,
    ) {
        let mut perm_inline = [0u16; INLINE_KEYS];
        let mut perm_heap = if len > INLINE_KEYS { vec![0u16; len] } else { Vec::new() };
        let perm: &mut [u16] = if len <= INLINE_KEYS { &mut perm_inline[..len] } else { &mut perm_heap };
        let mut t_cnt = 0usize;
        scratch.clear();
        {
            let dom = self.dom();
            for i in 0..len {
                if in_set(dom[off + lo + i] as usize) {
                    perm[t_cnt] = i as u16;
                    t_cnt += 1;
                } else {
                    scratch.push(i as u16);
                }
            }
        }
        if t_cnt > 0 && t_cnt < len {
            perm[t_cnt..].copy_from_slice(scratch);
            let splits = [(0, t_cnt), (t_cnt, len)];
            self.reorder_and_split_ring(fg, off + lo, len, perm, &splits);
        }
    }

    pub(super) fn bulk_place_coupled(&mut self, fg: &impl FactorLayout, off: usize, lo: usize, len: usize, chosen: &[u16]) {
        let m = chosen.len();
        let mut perm_inline = [0u16; INLINE_KEYS];
        let mut perm_heap = if len > INLINE_KEYS { vec![0u16; len] } else { Vec::new() };
        let perm: &mut [u16] = if len <= INLINE_KEYS { &mut perm_inline[..len] } else { &mut perm_heap };
        {
            let pos_of = self.pos_of();
            for (i, &k) in chosen.iter().enumerate() {
                perm[i] = (pos_of[off + k as usize] as usize - lo) as u16;
            }
            let dom = self.dom();
            let mut w = m;
            for i in 0..len {
                if !chosen.contains(&dom[off + lo + i]) {
                    perm[w] = i as u16;
                    w += 1;
                }
            }
            debug_assert_eq!(w, len);
        }
        let splits = [(0, m), (m, len)];
        self.reorder_and_split_ring(fg, off + lo, len, perm, &splits);
    }

    pub(super) fn refine_coupled_by_cmp<E>(
        &mut self,
        fg: &impl FactorLayout,
        off: usize,
        lo: usize,
        len: usize,
        cmp: &mut impl FnMut(u16, u16) -> Result<Ordering, E>,
        scratch: &mut Vec<u16>,
    ) -> Result<(), E> {
        let mut perm_inline = [0u16; INLINE_KEYS];
        let mut perm_heap = if len > INLINE_KEYS { vec![0u16; len] } else { Vec::new() };
        let perm: &mut [u16] = if len <= INLINE_KEYS { &mut perm_inline[..len] } else { &mut perm_heap };
        for (i, slot) in perm.iter_mut().enumerate() {
            *slot = i as u16;
        }
        let mut splits_inline = [(0usize, 0usize); INLINE_KEYS];
        let mut splits_heap = Vec::new();
        let mut num_splits = 0usize;
        {
            let dom = self.dom();
            try_stable_sort_by(
                perm,
                &mut |a, b| cmp(dom[off + lo + a as usize], dom[off + lo + b as usize]),
                MergeOrder::RightFirst,
                scratch,
            )?;
            let mut s_lo = 0usize;
            while s_lo < len {
                let mut s_hi = s_lo + 1;
                while s_hi < len && cmp(dom[off + lo + perm[s_hi - 1] as usize], dom[off + lo + perm[s_hi] as usize])? == Ordering::Equal {
                    s_hi += 1;
                }
                if len <= INLINE_KEYS {
                    splits_inline[num_splits] = (s_lo, s_hi);
                } else {
                    splits_heap.push((s_lo, s_hi));
                }
                num_splits += 1;
                s_lo = s_hi;
            }
        }
        let splits: &[(usize, usize)] = if len <= INLINE_KEYS { &splits_inline[..num_splits] } else { &splits_heap };
        self.reorder_and_split_ring(fg, off + lo, len, perm, splits);
        Ok(())
    }

    /// Apply every adjacent transposition `(d, d + 1)` across the coupled ring
    /// starting at `start_flat` (length `len`) to `swap_img`, calling `pred`.
    pub(super) fn try_ring_adjacent_swaps<E>(
        &self,
        fg: &impl FactorLayout,
        start_flat: usize,
        len: usize,
        swap_img: &mut ImgBuf,
        pred: &mut impl FnMut(&[u16]) -> Result<bool, E>,
    ) -> Result<bool, E> {
        let dom = self.dom();
        if !self.block_is_coupled(start_flat) {
            let (_, off) = factor_of_flat(fg, start_flat);
            for d in 0..(len - 1) {
                let ka = dom[start_flat + d];
                let kb = dom[start_flat + d + 1];
                let s = swap_img.as_mut_slice();
                s[off + ka as usize] = kb;
                s[off + kb as usize] = ka;
                let keep = pred(swap_img.as_slice());
                let s = swap_img.as_mut_slice();
                s[off + ka as usize] = ka;
                s[off + kb as usize] = kb;
                if !keep? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let mut ring_inline = [0usize; INLINE_KEYS];
        let mut ring_heap = Vec::new();
        let r = self.collect_ring(start_flat, &mut ring_inline, &mut ring_heap);
        let ring: &[usize] = if r <= INLINE_KEYS { &ring_inline[..r] } else { &ring_heap };
        for d in 0..(len - 1) {
            {
                let s = swap_img.as_mut_slice();
                for &cur in ring {
                    let (_, off_c) = factor_of_flat(fg, cur);
                    let ka = dom[cur + d];
                    let kb = dom[cur + d + 1];
                    s[off_c + ka as usize] = kb;
                    s[off_c + kb as usize] = ka;
                }
            }
            let keep = pred(swap_img.as_slice());
            {
                let s = swap_img.as_mut_slice();
                for &cur in ring {
                    let (_, off_c) = factor_of_flat(fg, cur);
                    let ka = dom[cur + d];
                    let kb = dom[cur + d + 1];
                    s[off_c + ka as usize] = ka;
                    s[off_c + kb as usize] = kb;
                }
            }
            if !keep? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn ring_adjacent_swaps_infallible(
        &self,
        fg: &impl FactorLayout,
        start_flat: usize,
        len: usize,
        swap_img: &mut ImgBuf,
        mut pred: impl FnMut(&[u16]) -> bool,
    ) -> bool {
        let Ok(ok) = self.try_ring_adjacent_swaps::<Infallible>(fg, start_flat, len, swap_img, &mut |img| Ok(pred(img)));
        ok
    }
}

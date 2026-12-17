//! Branch-and-bound minimization (Case A packed slots and Case B active
//! atoms) and the factorized refinement loop for `SYMMETRY` on encoded states.

use std::cmp::Ordering;
use std::collections::HashMap;

use tlx_base::partition::{fill_identity_img, pack_identity_img_u64, unpack_img_u64, ImgBuf, Partition, INLINE_KEYS};
use tlx_layout::pack::SlotLayout;
use tlx_layout::permute::{AtomTable, DomMap, FactorGroupSpec, FactorPlan};
use tlx_layout::store::{cmp_tlc_permuted_pin, handle_orbit_facts_pin, FactorAtomMap, StoreRef};
use tlx_layout::{Layout, LayoutNode};
use tlx_value::{SymAtom, Value};

use super::candidates::{filter_complete_imgs_in_place, minimize_across_candidates};
use super::order::{
    apply_item, cmp_invariant_prefix, cmp_words_mode, collect_unpinned_words, has_unpinned_in_ring_words, map_scalar_part,
    min_invariant_prefix_keys, WordOrder, WorkItem,
};
use super::refine::refine_item;
use super::scratch::{CandStorage, FactorScratch, PendingItem, RefineResult};
use super::FactorSymmetry;
use crate::enc::model::SemFp;

/// Branch-and-bound minimization of a single irreducible `WorkItem`:
/// dispatches direct-factor `Fcn`/`Map` to slot-by-slot Case A, and general
/// recursive encodings to active-atom Case B.
pub(super) fn branch_single_word(
    fg: &FactorGroupSpec,
    part: Partition,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    match item.plan {
        FactorPlan::Fcn { dom: DomMap::DirectFactor { factor, len }, slot, range, .. } => {
            let g = *factor as usize;
            let n = *len;
            if n <= INLINE_KEYS {
                let mut dom_slots = [0u16; INLINE_KEYS];
                for (i, d) in dom_slots[..n].iter_mut().enumerate() {
                    *d = i as u16;
                }
                return branch_keyed(
                    fg,
                    part,
                    g,
                    *slot,
                    range,
                    item.node.range_node().unwrap(),
                    item.raw,
                    item.canon,
                    &dom_slots[..n],
                    item,
                    mode,
                    scratch,
                );
            }
            let dom_slots: Vec<u16> = (0..n as u16).collect();
            return branch_keyed(
                fg,
                part,
                g,
                *slot,
                range,
                item.node.range_node().unwrap(),
                item.raw,
                item.canon,
                &dom_slots,
                item,
                mode,
                scratch,
            );
        }
        FactorPlan::Map { key, dims, range, .. } => {
            if let Some(table) = key.atom_table() {
                if let Some(factor) = table.direct_factor {
                    let g = factor as usize;
                    let bw = dims.bitset_words;
                    let off = fg.factors[g].offset;
                    let n = fg.factors[g].keys.len();
                    if n <= INLINE_KEYS {
                        let mut dom_slots = [0u16; INLINE_KEYS];
                        let mut m = 0usize;
                        {
                            let dom = part.dom();
                            let tgt = part.tgt();
                            for pos in 0..n {
                                let k = dom[off + pos] as usize;
                                if (item.raw[k / 64] >> (k % 64)) & 1 != 0 {
                                    dom_slots[m] = tgt[off + pos];
                                    m += 1;
                                }
                            }
                        }
                        dom_slots[..m].sort_unstable();
                        return branch_keyed(
                            fg,
                            part,
                            g,
                            dims.slot,
                            range,
                            item.node.range_node().unwrap(),
                            &item.raw[bw..],
                            &item.canon[bw..],
                            &dom_slots[..m],
                            item,
                            mode,
                            scratch,
                        );
                    }
                    let mut dom_slots: Vec<u16> = Vec::with_capacity(n);
                    {
                        let dom = part.dom();
                        let tgt = part.tgt();
                        for pos in 0..n {
                            let k = dom[off + pos] as usize;
                            if (item.raw[k / 64] >> (k % 64)) & 1 != 0 {
                                dom_slots.push(tgt[off + pos]);
                            }
                        }
                    }
                    dom_slots.sort_unstable();
                    return branch_keyed(
                        fg,
                        part,
                        g,
                        dims.slot,
                        range,
                        item.node.range_node().unwrap(),
                        &item.raw[bw..],
                        &item.canon[bw..],
                        &dom_slots,
                        item,
                        mode,
                        scratch,
                    );
                }
            }
        }
        _ => {}
    }
    branch_general_words(fg, part, item, mode, scratch)
}

/// Partition each multi-element block of factor `g` in `part` into
/// swap-equivalence classes under transpositions `(k1, k2)` that fix
/// `full_item`. Returns `None` when `n > INLINE_KEYS`, `full_item` contains
/// `Dyn`/`Ref`, or every key is in its own singleton class.
fn compute_swap_classes(
    fg: &FactorGroupSpec,
    g: usize,
    part: &Partition,
    full_item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> Option<[u8; INLINE_KEYS]> {
    let off = fg.factors[g].offset;
    let n = fg.factors[g].keys.len();
    if n > INLINE_KEYS || full_item.node.has_dyn_or_ref() || part.factor_is_discrete(fg, g) || part.factor_has_couples(fg, g) {
        return None;
    }
    // For unpinned blocks of size <= 3, testing C(3,2) = 3 full-item swaps
    // upfront costs as much as branching over the 2! = 2 or 3! = 6 completions.
    let bhi = part.block_hi();
    let mut max_block = 1usize;
    let mut scan = 0usize;
    while scan < n {
        let hi = bhi[off + scan] as usize;
        max_block = max_block.max(hi - scan);
        scan = hi;
    }
    if max_block <= 3 {
        return None;
    }

    let w = full_item.plan.words();
    let mut swapped_inline = [0u64; 16];
    let mut swapped_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
    let swapped: &mut [u64] = if w <= 16 { &mut swapped_inline[..w] } else { &mut swapped_heap };
    let mut swap_img = ImgBuf::default();
    swap_img.resize(fg.total_keys);
    fill_identity_img(fg, swap_img.as_mut_slice());

    let dom = part.dom();
    let bhi = part.block_hi();
    let mut class_id = [0u8; INLINE_KEYS];
    let mut next_class = 0u8;
    let mut has_nontrivial = false;
    let mut lo = 0usize;
    while lo < n {
        let hi = bhi[off + lo] as usize;
        if hi - lo == 1 {
            class_id[dom[off + lo] as usize] = next_class;
            next_class += 1;
        } else {
            let mut reps = [0u16; INLINE_KEYS];
            let mut rep_class = [0u8; INLINE_KEYS];
            let mut num_reps = 0usize;
            for pos in lo..hi {
                let k = dom[off + pos];
                let mut matched = None;
                for r in 0..num_reps {
                    let rep = reps[r];
                    let s = swap_img.as_mut_slice();
                    s[off + k as usize] = rep;
                    s[off + rep as usize] = k;
                    apply_item(mode, fg, swap_img.as_slice(), full_item, swapped);
                    let eq = cmp_words_mode(mode, full_item.plan, full_item.node, full_item.wide_bitset, swapped, full_item.canon)
                        == Ordering::Equal;
                    let s = swap_img.as_mut_slice();
                    s[off + k as usize] = k;
                    s[off + rep as usize] = rep;
                    if eq {
                        matched = Some(rep_class[r]);
                        break;
                    }
                }
                if let Some(c) = matched {
                    class_id[k as usize] = c;
                    has_nontrivial = true;
                } else {
                    class_id[k as usize] = next_class;
                    reps[num_reps] = k;
                    rep_class[num_reps] = next_class;
                    num_reps += 1;
                    next_class += 1;
                }
            }
        }
        lo = hi;
    }
    scratch.recycle_words(swapped_heap);
    has_nontrivial.then_some(class_id)
}

/// Case A: slot-by-slot lex-leader branch-and-bound for `Fcn`/`Map` keyed by
/// factor `g`.
#[allow(clippy::too_many_arguments)]
fn branch_keyed(
    fg: &FactorGroupSpec,
    part: Partition,
    g: usize,
    slot: SlotLayout,
    range: &FactorPlan,
    range_node: &LayoutNode,
    payload_raw: &[u64],
    payload_canon: &[u64],
    dom_slots: &[u16],
    full_item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let group_id = full_item.group_id;
    let n = fg.factors[g].keys.len();
    let class_ids = compute_swap_classes(fg, g, &part, full_item, mode, scratch);
    let class_slice = class_ids.as_ref().map(|c| &c[..n]);
    let allow_compact = class_slice.is_none() && fg.total_keys <= INLINE_KEYS;
    let is_fast_atom_bits = matches!(slot, SlotLayout::Bits { .. })
        && matches!(range, FactorPlan::Atom(_))
        && (mode == WordOrder::Orbit || range_node.is_raw_word_order());
    let mut unpacked_inline = [0u64; INLINE_KEYS];
    let mut unpacked_heap = Vec::new();
    let (eff_rw, eff_raw, eff_canon): (usize, &[u64], &[u64]) = match slot {
        SlotLayout::Words(rw) => (rw, payload_raw, payload_canon),
        SlotLayout::Bits { .. } if !is_fast_atom_bits => {
            if n <= INLINE_KEYS {
                for (k, dst) in unpacked_inline[..n].iter_mut().enumerate() {
                    *dst = slot.extract_at(payload_raw, k);
                }
                (1, &unpacked_inline[..n], &unpacked_inline[..n])
            } else {
                unpacked_heap = scratch.take_words(n);
                for (k, dst) in unpacked_heap.iter_mut().enumerate() {
                    *dst = slot.extract_at(payload_raw, k);
                }
                (1, &unpacked_heap, &unpacked_heap)
            }
        }
        SlotLayout::Bits { .. } => (0, payload_raw, payload_canon),
    };
    let mut res = if is_fast_atom_bits {
        let FactorPlan::Atom(table) = range else { unreachable!() };
        struct BitsCtx<'a> {
            fg: &'a FactorGroupSpec,
            g: usize,
            slot: SlotLayout,
            table: &'a AtomTable,
            payload_raw: &'a [u64],
            dom_slots: &'a [u16],
            class_ids: Option<&'a [u8]>,
            allow_compact: bool,
        }
        struct BitsBest {
            /// `0` until the first leaf is recorded; incremented on each strict improvement.
            epoch: u64,
            scalars_inline: [u64; INLINE_KEYS],
            scalars_heap: Vec<u64>,
            cands: CandStorage,
        }
        impl BitsBest {
            #[inline]
            fn scalars(&self, len: usize) -> &[u64] {
                if len <= INLINE_KEYS {
                    &self.scalars_inline[..len]
                } else {
                    &self.scalars_heap
                }
            }
            fn set_best(&mut self, fg: &FactorGroupSpec, cur: &[u64], part: Partition, allow_compact: bool, scratch: &mut FactorScratch) {
                self.epoch += 1;
                if cur.len() <= INLINE_KEYS {
                    self.scalars_inline[..cur.len()].copy_from_slice(cur);
                } else {
                    self.scalars_heap.clear();
                    self.scalars_heap.extend_from_slice(cur);
                }
                self.cands.reset_with(fg, part, allow_compact, scratch);
            }
        }
        #[allow(clippy::too_many_arguments)]
        fn step_bits_run(
            ctx: &BitsCtx<'_>,
            mut next: Partition,
            slot_idx: usize,
            run_len: usize,
            raw: u64,
            beat_epoch: Option<u64>,
            cur: &mut [u64],
            best: &mut BitsBest,
            scratch: &mut FactorScratch,
        ) {
            if let Some((cg, ck)) = ctx.table.code_to_key[raw as usize] {
                next.pin_smallest(ctx.fg, cg as usize, ck as usize);
            }
            let val = map_scalar_part(ctx.fg, ctx.table, &next, raw);
            let mut next_beat = beat_epoch;
            if best.epoch != 0 && beat_epoch != Some(best.epoch) {
                let b_scalars = best.scalars(ctx.dom_slots.len());
                for r in 0..run_len {
                    match val.cmp(&b_scalars[slot_idx + r]) {
                        Ordering::Greater => return,
                        Ordering::Less => {
                            next_beat = Some(best.epoch);
                            break;
                        }
                        Ordering::Equal => {}
                    }
                }
            }
            for r in 0..run_len {
                cur[slot_idx + r] = val;
            }
            dfs_bits(ctx, next, slot_idx + run_len, next_beat, cur, best, scratch);
        }
        fn dfs_bits(
            ctx: &BitsCtx<'_>,
            part: Partition,
            slot_idx: usize,
            beat_epoch: Option<u64>,
            cur: &mut [u64],
            best: &mut BitsBest,
            scratch: &mut FactorScratch,
        ) {
            if slot_idx == ctx.dom_slots.len() {
                if best.epoch == 0 || beat_epoch == Some(best.epoch) {
                    best.set_best(ctx.fg, cur, part, ctx.allow_compact, scratch);
                } else {
                    best.cands.push(ctx.fg, part, ctx.allow_compact, scratch);
                }
                return;
            }
            let off = ctx.fg.factors[ctx.g].offset;
            let n = ctx.fg.factors[ctx.g].keys.len();
            let target_t = ctx.dom_slots[slot_idx];
            let pos = (0..n).find(|&p| part.tgt()[off + p] == target_t).expect("target slot exists");
            let lo = part.block_lo()[off + pos] as usize;
            let hi = part.block_hi()[off + pos] as usize;
            let block_len = hi - lo;

            if block_len == 1 {
                let k = part.dom()[off + lo] as usize;
                let raw = ctx.slot.extract_at(ctx.payload_raw, k);
                step_bits_run(ctx, part, slot_idx, 1, raw, beat_epoch, cur, best, scratch);
                return;
            }

            // When the whole unpinned block maps to contiguous target slots
            // and no payload depends on an unpinned atom of factor `g`,
            // keys with identical raw codes are interchangeable and belong
            // together in one contiguous run.
            let contiguous = pos == lo
                && slot_idx + block_len <= ctx.dom_slots.len()
                && ctx.dom_slots[slot_idx..slot_idx + block_len] == part.tgt()[off + lo..off + hi];
            let can_bulk = contiguous
                && (lo..hi).all(|p| {
                    let k = part.dom()[off + p] as usize;
                    let raw = ctx.slot.extract_at(ctx.payload_raw, k) as usize;
                    !matches!(
                        ctx.table.code_to_key[raw],
                        Some((cg, ck))
                            if !part.is_pinned(ctx.fg, cg as usize, ck as usize)
                                && part.key_block_in_ring(ctx.fg, off + lo, cg as usize, ck as usize)
                    )
                });
            if can_bulk {
                if block_len <= INLINE_KEYS {
                    let mut class_raw = [0u64; INLINE_KEYS];
                    let mut class_of = [0u8; INLINE_KEYS];
                    let mut num_classes = 0usize;
                    let mut dom_keys = [0u16; INLINE_KEYS];
                    dom_keys[..block_len].copy_from_slice(&part.dom()[off + lo..off + hi]);
                    for idx in 0..block_len {
                        let raw = ctx.slot.extract_at(ctx.payload_raw, dom_keys[idx] as usize);
                        if let Some(c) = (0..num_classes).find(|&c| class_raw[c] == raw) {
                            class_of[idx] = c as u8;
                        } else {
                            class_of[idx] = num_classes as u8;
                            class_raw[num_classes] = raw;
                            num_classes += 1;
                        }
                    }
                    let mut chosen = [0u16; INLINE_KEYS];
                    for (c, &raw_val) in class_raw.iter().enumerate().take(num_classes) {
                        let mut m = 0usize;
                        for idx in 0..block_len {
                            if class_of[idx] as usize == c {
                                chosen[m] = dom_keys[idx];
                                m += 1;
                            }
                        }
                        let mut next = part.clone();
                        next.bulk_place_first(ctx.fg, ctx.g, lo, &chosen[..m]);
                        step_bits_run(ctx, next, slot_idx, m, raw_val, beat_epoch, cur, best, scratch);
                    }
                } else {
                    let mut classes: Vec<(Vec<u16>, u64)> = Vec::new();
                    for p in lo..hi {
                        let k = part.dom()[off + p];
                        let raw = ctx.slot.extract_at(ctx.payload_raw, k as usize);
                        if let Some((keys, _)) = classes.iter_mut().find(|(_, r)| *r == raw) {
                            keys.push(k);
                        } else {
                            classes.push((vec![k], raw));
                        }
                    }
                    for (keys, raw) in classes {
                        let mut next = part.clone();
                        next.bulk_place_first(ctx.fg, ctx.g, lo, &keys);
                        step_bits_run(ctx, next, slot_idx, keys.len(), raw, beat_epoch, cur, best, scratch);
                    }
                }
                return;
            }

            let mut keys_inline = [0u16; INLINE_KEYS];
            let heap_keys: Vec<u16> = if block_len <= INLINE_KEYS {
                keys_inline[..block_len].copy_from_slice(&part.dom()[off + lo..off + hi]);
                Vec::new()
            } else {
                part.dom()[off + lo..off + hi].to_vec()
            };
            let cand_keys: &[u16] = if block_len <= INLINE_KEYS { &keys_inline[..block_len] } else { &heap_keys };
            let mut tried_classes = 0u16;
            for &k in cand_keys {
                if let Some(cids) = ctx.class_ids {
                    let bit = 1u16 << cids[k as usize];
                    if tried_classes & bit != 0 {
                        continue;
                    }
                    tried_classes |= bit;
                }
                let mut next = part.clone();
                next.pin_to_slot(ctx.fg, ctx.g, k as usize, pos);
                let raw = ctx.slot.extract_at(ctx.payload_raw, k as usize);
                step_bits_run(ctx, next, slot_idx, 1, raw, beat_epoch, cur, best, scratch);
            }
        }
        let ctx = BitsCtx { fg, g, slot, table, payload_raw, dom_slots, class_ids: class_slice, allow_compact };
        let mut cur_inline = [0u64; INLINE_KEYS];
        let mut cur_heap = if dom_slots.len() > INLINE_KEYS { scratch.take_words(dom_slots.len()) } else { Vec::new() };
        let cur: &mut [u64] = if dom_slots.len() <= INLINE_KEYS { &mut cur_inline[..dom_slots.len()] } else { &mut cur_heap };
        let mut best = BitsBest {
            epoch: 0,
            scalars_inline: [0u64; INLINE_KEYS],
            scalars_heap: if dom_slots.len() > INLINE_KEYS { scratch.take_words(0) } else { Vec::new() },
            cands: CandStorage::Empty,
        };
        dfs_bits(&ctx, part, 0, None, cur, &mut best, scratch);
        scratch.recycle_words(cur_heap);
        scratch.recycle_words(best.scalars_heap);
        best.cands.finish(fg, scratch)
    } else {
        let rw = eff_rw;
        let payload_raw = eff_raw;
        let payload_canon = eff_canon;
        const INLINE_RUN_WORDS: usize = 64;
        struct WordsCtx<'a> {
            fg: &'a FactorGroupSpec,
            g: usize,
            rw: usize,
            range: &'a FactorPlan,
            range_node: &'a LayoutNode,
            range_wide: bool,
            payload_raw: &'a [u64],
            payload_canon: &'a [u64],
            dom_slots: &'a [u16],
            class_ids: Option<&'a [u8]>,
            allow_compact: bool,
            mode: WordOrder,
            group_id: u64,
            coset: Option<&'a HashMap<SymAtom, Value>>,
        }
        struct WordsBest {
            /// `0` until the first leaf is recorded; incremented on each strict improvement.
            epoch: u64,
            /// Concatenated canonicalized permuted slot words (`dom_slots.len() * rw`).
            slot_words_inline: [u64; INLINE_RUN_WORDS],
            slot_words_heap: Vec<u64>,
            cands: CandStorage,
        }
        impl WordsBest {
            #[inline]
            fn slot_words(&self, total: usize) -> &[u64] {
                if total <= INLINE_RUN_WORDS {
                    &self.slot_words_inline[..total]
                } else {
                    &self.slot_words_heap
                }
            }
            fn set_best(&mut self, fg: &FactorGroupSpec, cur: &[u64], part: Partition, allow_compact: bool, scratch: &mut FactorScratch) {
                self.epoch += 1;
                if cur.len() <= INLINE_RUN_WORDS {
                    self.slot_words_inline[..cur.len()].copy_from_slice(cur);
                } else {
                    self.slot_words_heap.clear();
                    self.slot_words_heap.extend_from_slice(cur);
                }
                self.cands.reset_with(fg, part, allow_compact, scratch);
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn step_run(
            ctx: &WordsCtx<'_>,
            part: Partition,
            slot_idx: usize,
            run_len: usize,
            k: usize,
            beat_epoch: Option<u64>,
            cur_words: &mut [u64],
            best: &mut WordsBest,
            scratch: &mut FactorScratch,
        ) {
            let o = k * ctx.rw;
            let raw_slot = &ctx.payload_raw[o..o + ctx.rw];
            if let FactorPlan::Union { arms, .. } = ctx.range {
                let tag = raw_slot[0];
                if let FactorPlan::Copy(0) = arms[tag as usize] {
                    let mut min_inline = [0u64; 16];
                    let mut min_heap = if ctx.rw > 16 { scratch.take_words(ctx.rw) } else { Vec::new() };
                    let min_w: &mut [u64] = if ctx.rw <= 16 { &mut min_inline[..ctx.rw] } else { &mut min_heap };
                    min_w[0] = tag;
                    min_w[1..].fill(0);
                    let total_w = ctx.dom_slots.len() * ctx.rw;
                    let mut next_beat = beat_epoch;
                    let mut pruned = false;
                    if best.epoch != 0 && beat_epoch != Some(best.epoch) {
                        let bw = best.slot_words(total_w);
                        for r in 0..run_len {
                            let bo = (slot_idx + r) * ctx.rw;
                            match cmp_words_mode(ctx.mode, ctx.range, ctx.range_node, ctx.range_wide, min_w, &bw[bo..bo + ctx.rw]) {
                                Ordering::Greater => {
                                    pruned = true;
                                    break;
                                }
                                Ordering::Less => {
                                    next_beat = Some(best.epoch);
                                    break;
                                }
                                Ordering::Equal => {}
                            }
                        }
                    }
                    if !pruned {
                        for r in 0..run_len {
                            let dst_o = (slot_idx + r) * ctx.rw;
                            cur_words[dst_o..dst_o + ctx.rw].copy_from_slice(min_w);
                        }
                        scratch.recycle_words(min_heap);
                        dfs_words(ctx, part, slot_idx + run_len, next_beat, cur_words, best, scratch);
                    } else {
                        scratch.recycle_words(min_heap);
                    }
                    return;
                }
            }
            let item = WorkItem {
                plan: ctx.range,
                node: ctx.range_node,
                raw: raw_slot,
                canon: &ctx.payload_canon[o..o + ctx.rw],
                wide_bitset: ctx.range_wide,
                group_id: ctx.group_id,
                coset: ctx.coset,
            };
            let res = refine_item(ctx.fg, part, item, ctx.mode, scratch);
            let mut img = ImgBuf::default();
            if !res.fill_first_img(ctx.fg, &mut img) {
                res.recycle(scratch);
                return;
            }

            let mut min_inline = [0u64; 16];
            let mut min_heap = if ctx.rw > 16 { scratch.take_words(ctx.rw) } else { Vec::new() };
            let min_w: &mut [u64] = if ctx.rw <= 16 { &mut min_inline[..ctx.rw] } else { &mut min_heap };
            let total_w = ctx.dom_slots.len() * ctx.rw;
            apply_item(ctx.mode, ctx.fg, img.as_slice(), item, min_w);

            let mut next_beat = beat_epoch;
            let mut pruned = false;
            if best.epoch != 0 && beat_epoch != Some(best.epoch) {
                let bw = best.slot_words(total_w);
                for r in 0..run_len {
                    let bo = (slot_idx + r) * ctx.rw;
                    match cmp_words_mode(ctx.mode, ctx.range, ctx.range_node, ctx.range_wide, min_w, &bw[bo..bo + ctx.rw]) {
                        Ordering::Greater => {
                            pruned = true;
                            break;
                        }
                        Ordering::Less => {
                            next_beat = Some(best.epoch);
                            break;
                        }
                        Ordering::Equal => {}
                    }
                }
            }
            if !pruned {
                for r in 0..run_len {
                    let dst_o = (slot_idx + r) * ctx.rw;
                    cur_words[dst_o..dst_o + ctx.rw].copy_from_slice(min_w);
                }
            }
            scratch.recycle_words(min_heap);

            match res {
                RefineResult::One(p) => {
                    if !pruned {
                        dfs_words(ctx, p, slot_idx + run_len, next_beat, cur_words, best, scratch);
                    }
                }
                RefineResult::Many(mut sub_parts) => {
                    if !pruned {
                        for sp in sub_parts.drain(..) {
                            dfs_words(ctx, sp, slot_idx + run_len, next_beat, cur_words, best, scratch);
                        }
                    }
                    scratch.recycle_cands(sub_parts);
                }
                RefineResult::Complete(sub_imgs) => {
                    if !pruned {
                        for &packed in &sub_imgs {
                            let sp = Partition::from_packed_img_u64(ctx.fg, packed);
                            dfs_words(ctx, sp, slot_idx + run_len, next_beat, cur_words, best, scratch);
                        }
                    }
                    scratch.recycle_imgs(sub_imgs);
                }
            }
        }

        #[allow(clippy::too_many_arguments)]
        fn dfs_words(
            ctx: &WordsCtx<'_>,
            part: Partition,
            slot_idx: usize,
            beat_epoch: Option<u64>,
            cur_words: &mut [u64],
            best: &mut WordsBest,
            scratch: &mut FactorScratch,
        ) {
            if slot_idx == ctx.dom_slots.len() {
                if best.epoch == 0 || beat_epoch == Some(best.epoch) {
                    best.set_best(ctx.fg, cur_words, part, ctx.allow_compact, scratch);
                } else {
                    best.cands.push(ctx.fg, part, ctx.allow_compact, scratch);
                }
                return;
            }
            let off = ctx.fg.factors[ctx.g].offset;
            let n = ctx.fg.factors[ctx.g].keys.len();
            let target_t = ctx.dom_slots[slot_idx];
            let pos = (0..n).find(|&p| part.tgt()[off + p] == target_t).expect("target slot exists");
            let lo = part.block_lo()[off + pos] as usize;
            let hi = part.block_hi()[off + pos] as usize;
            let block_len = hi - lo;

            if block_len == 1 {
                let k = part.dom()[off + lo] as usize;
                step_run(ctx, part, slot_idx, 1, k, beat_epoch, cur_words, best, scratch);
                return;
            }

            // In `WordOrder::Orbit` on plain non-wide payloads, only keys in the
            // `cmp_invariant_prefix`-minimal equivalence class of this block can
            // win at `slot_idx` (and if even that class exceeds `best`, prune
            // immediately before cloning `part` or refining payloads).
            let mut cand_buf = ImgBuf::default();
            let use_prefix = ctx.mode == WordOrder::Orbit && !ctx.range_wide && !ctx.range_node.has_dyn_or_ref();
            let cand_keys: &[u16] = if use_prefix {
                let survivors =
                    min_invariant_prefix_keys(ctx.range, ctx.rw, ctx.payload_canon, &part.dom()[off + lo..off + hi], &mut cand_buf);
                let min_k = survivors[0];
                if best.epoch != 0 && beat_epoch != Some(best.epoch) {
                    let total_w = ctx.dom_slots.len() * ctx.rw;
                    let bw = &best.slot_words(total_w)[slot_idx * ctx.rw..(slot_idx + 1) * ctx.rw];
                    let mo = min_k as usize * ctx.rw;
                    if cmp_invariant_prefix(ctx.range, &ctx.payload_canon[mo..mo + ctx.rw], bw) == Some(Ordering::Greater) {
                        return;
                    }
                }
                if survivors.len() == 1 {
                    let mut next = part;
                    next.pin_to_slot(ctx.fg, ctx.g, min_k as usize, pos);
                    step_run(ctx, next, slot_idx, 1, min_k as usize, beat_epoch, cur_words, best, scratch);
                    return;
                }
                survivors
            } else {
                cand_buf.resize(block_len);
                cand_buf.as_mut_slice().copy_from_slice(&part.dom()[off + lo..off + hi]);
                cand_buf.as_slice()
            };
            let min_len = cand_keys.len();

            let contiguous = pos == lo
                && slot_idx + min_len <= ctx.dom_slots.len()
                && ctx.dom_slots[slot_idx..slot_idx + min_len] == part.tgt()[off + lo..off + lo + min_len];
            // Group payloads by exact semantic equality so equal values with
            // distinct encodings (e.g. dynamic function witnesses or distinct
            // `intern_exact` `Dyn` handles) stay in one unpinned class, while
            // avoiding any reliance on 64-bit digest equality for `Dyn`/`Ref`.
            let can_bulk = contiguous
                && cand_keys.iter().all(|&k| {
                    let k = k as usize;
                    !has_unpinned_in_ring_words(ctx.fg, ctx.range, &ctx.payload_raw[k * ctx.rw..(k + 1) * ctx.rw], &part, ctx.g, off + lo)
                });
            if can_bulk {
                let has_dyn_or_ref = ctx.range_node.has_dyn_or_ref();
                let payload_equiv = |k1: usize, k2: usize| -> bool {
                    if has_dyn_or_ref {
                        let r1 = &ctx.payload_raw[k1 * ctx.rw..(k1 + 1) * ctx.rw];
                        let r2 = &ctx.payload_raw[k2 * ctx.rw..(k2 + 1) * ctx.rw];
                        if r1 == r2 {
                            return true;
                        }
                        // Exact semantic check without digest collision risk.
                        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                        unsafe { ctx.range_node.decode_unchecked(r1) == ctx.range_node.decode_unchecked(r2) }
                    } else {
                        let c1 = &ctx.payload_canon[k1 * ctx.rw..(k1 + 1) * ctx.rw];
                        let c2 = &ctx.payload_canon[k2 * ctx.rw..(k2 + 1) * ctx.rw];
                        cmp_words_mode(ctx.mode, ctx.range, ctx.range_node, ctx.range_wide, c1, c2) == Ordering::Equal
                    }
                };
                if min_len <= INLINE_KEYS {
                    let mut class_rep = [0usize; INLINE_KEYS];
                    let mut class_of = [0u8; INLINE_KEYS];
                    let mut num_classes = 0usize;
                    for (idx, &k) in cand_keys.iter().enumerate() {
                        let k = k as usize;
                        if let Some(c) = (0..num_classes).find(|&c| payload_equiv(k, class_rep[c])) {
                            class_of[idx] = c as u8;
                        } else {
                            class_of[idx] = num_classes as u8;
                            class_rep[num_classes] = k;
                            num_classes += 1;
                        }
                    }
                    let mut chosen = [0u16; INLINE_KEYS];
                    for (c, &rep_k) in class_rep.iter().enumerate().take(num_classes) {
                        let mut m = 0usize;
                        for (idx, &k) in cand_keys.iter().enumerate() {
                            if class_of[idx] as usize == c {
                                chosen[m] = k;
                                m += 1;
                            }
                        }
                        let mut next = part.clone();
                        next.bulk_place_first(ctx.fg, ctx.g, lo, &chosen[..m]);
                        step_run(ctx, next, slot_idx, m, rep_k, beat_epoch, cur_words, best, scratch);
                    }
                } else {
                    let mut classes: Vec<(Vec<u16>, usize)> = Vec::new();
                    for &k in cand_keys {
                        if let Some((keys, _)) = classes.iter_mut().find(|(_, rep_k)| payload_equiv(k as usize, *rep_k)) {
                            keys.push(k);
                        } else {
                            classes.push((vec![k], k as usize));
                        }
                    }
                    for (keys, rep_k) in classes {
                        let mut next = part.clone();
                        next.bulk_place_first(ctx.fg, ctx.g, lo, &keys);
                        step_run(ctx, next, slot_idx, keys.len(), rep_k, beat_epoch, cur_words, best, scratch);
                    }
                }
                return;
            }

            let mut tried_classes = 0u16;
            for &k in cand_keys {
                if let Some(cids) = ctx.class_ids {
                    let bit = 1u16 << cids[k as usize];
                    if tried_classes & bit != 0 {
                        continue;
                    }
                    tried_classes |= bit;
                }
                let mut next = part.clone();
                next.pin_to_slot(ctx.fg, ctx.g, k as usize, pos);
                step_run(ctx, next, slot_idx, 1, k as usize, beat_epoch, cur_words, best, scratch);
            }
        }

        let ctx = WordsCtx {
            fg,
            g,
            rw,
            range,
            range_node,
            range_wide: full_item.wide_bitset && range.has_wide_bitset(),
            payload_raw,
            payload_canon,
            dom_slots,
            class_ids: class_slice,
            allow_compact,
            mode,
            group_id,
            coset: full_item.coset,
        };
        let total_w = dom_slots.len() * rw;
        let mut cur_inline = [0u64; INLINE_RUN_WORDS];
        let mut cur_heap = if total_w > INLINE_RUN_WORDS { scratch.take_words(total_w) } else { Vec::new() };
        let cur_words: &mut [u64] = if total_w <= INLINE_RUN_WORDS { &mut cur_inline[..total_w] } else { &mut cur_heap };
        let mut best = WordsBest {
            epoch: 0,
            slot_words_inline: [0u64; INLINE_RUN_WORDS],
            slot_words_heap: if total_w > INLINE_RUN_WORDS { scratch.take_words(0) } else { Vec::new() },
            cands: CandStorage::Empty,
        };
        dfs_words(&ctx, part, 0, None, cur_words, &mut best, scratch);
        scratch.recycle_words(cur_heap);
        scratch.recycle_words(best.slot_words_heap);
        best.cands.finish(fg, scratch)
    };
    scratch.recycle_words(unpacked_heap);
    if let Some(cids) = class_slice {
        match &mut res {
            RefineResult::One(p) => p.merge_factor_classes(fg, g, cids),
            RefineResult::Many(cs) => {
                for p in cs {
                    p.merge_factor_classes(fg, g, cids);
                }
            }
            RefineResult::Complete(_) => unreachable!("allow_compact is false when class_slice is Some"),
        }
    }
    res
}

/// True iff every adjacent transposition generating the free blocks of `part`
/// touching `active` fixes `item` (so every completion of `part` yields the
/// exact same image of `item`).
fn is_invariant_under_block_swaps_words(
    fg: &FactorGroupSpec,
    part: &Partition,
    item: WorkItem<'_>,
    active: &[(usize, usize)],
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> bool {
    let w = item.plan.words();
    let mut swapped_inline = [0u64; 16];
    let mut swapped_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
    let swapped: &mut [u64] = if w <= 16 { &mut swapped_inline[..w] } else { &mut swapped_heap };
    let invariant = part.all_active_block_swaps(fg, active, |swap_img| {
        apply_item(mode, fg, swap_img, item, swapped);
        cmp_words_mode(mode, item.plan, item.node, item.wide_bitset, swapped, item.canon) == Ordering::Equal
    });
    scratch.recycle_words(swapped_heap);
    invariant
}

/// Allocation-free Case B branch-and-bound for a `Shape::Ref` slot in
/// `WordOrder::Tlc`: compares permuted images directly on the pinned `Store`
/// without freezing losing permutations or thawing into heap `Value`s.
fn branch_ref_tlc(
    fg: &FactorGroupSpec,
    part: Partition,
    group_id: u64,
    store: &StoreRef,
    h: u64,
    active: &[(usize, usize)],
    scratch: &mut FactorScratch,
) -> RefineResult {
    let pin = store.pin();
    let is_moved = |a: tlx_value::SymAtom| fg.lookup(a).is_some();
    if !handle_orbit_facts_pin(&pin, group_id, h, &is_moved).has_moved {
        return RefineResult::One(part);
    }
    let id_map = FactorAtomMap::identity(fg);
    let invariant = part.all_active_block_swaps(fg, active, |swap_img| {
        cmp_tlc_permuted_pin(&pin, h, &FactorAtomMap::new(fg, swap_img), h, &id_map) == Ok(Ordering::Equal)
    });
    if invariant {
        return RefineResult::One(part);
    }

    let allow_compact = fg.total_keys <= INLINE_KEYS;
    let mut best_img: Option<ImgBuf> = None;
    let mut best = CandStorage::Empty;
    let mut cur_img = ImgBuf::default();
    part.for_each_active_completion(fg, active, |leaf| {
        leaf.fill_img_buf(fg, &mut cur_img);
        match &mut best_img {
            None => {
                best_img = Some(cur_img.clone());
                best.reset_with(fg, leaf, allow_compact, scratch);
            }
            Some(bimg) => {
                let ord =
                    cmp_tlc_permuted_pin(&pin, h, &FactorAtomMap::new(fg, cur_img.as_slice()), h, &FactorAtomMap::new(fg, bimg.as_slice()))
                        .expect("orbit_cmp_safe_pin guarantees total cmp_tlc");
                match ord {
                    Ordering::Greater => {}
                    Ordering::Equal => best.push(fg, leaf, allow_compact, scratch),
                    Ordering::Less => {
                        bimg.clone_from(&cur_img);
                        best.reset_with(fg, leaf, allow_compact, scratch);
                    }
                }
            }
        }
    });
    best.finish(fg, scratch)
}

/// Case B: active-atom branch-and-bound for general recursive encodings
/// (`Sorted`, `BitsetRank`, multi-factor `Fcn`/`Map`, `Dyn`, `Ref`).
fn branch_general_words(
    fg: &FactorGroupSpec,
    part: Partition,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let mut active = std::mem::take(&mut scratch.active_buf);
    collect_unpinned_words(fg, item.plan, item.raw, &part, &mut active);
    if active.is_empty() {
        scratch.active_buf = active;
        return RefineResult::One(part);
    }
    if mode == WordOrder::Tlc {
        if let FactorPlan::Ref(store, _) = item.plan {
            let res = branch_ref_tlc(fg, part, item.group_id, store, item.raw[0], &active, scratch);
            scratch.active_buf = active;
            return res;
        }
    }
    if is_invariant_under_block_swaps_words(fg, &part, item, &active, mode, scratch) {
        scratch.active_buf = active;
        return RefineResult::One(part);
    }

    let allow_compact = fg.total_keys <= INLINE_KEYS;
    let w = item.plan.words();
    let mut best = CandStorage::Empty;
    let mut cur_img = ImgBuf::default();
    let mut cur_inline = [0u64; 16];
    let mut best_inline = [0u64; 16];
    let mut cur_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
    let mut best_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
    let cur_words: &mut [u64] = if w <= 16 { &mut cur_inline[..w] } else { &mut cur_heap };
    let best_words: &mut [u64] = if w <= 16 { &mut best_inline[..w] } else { &mut best_heap };
    part.for_each_active_completion(fg, &active, |leaf| {
        leaf.fill_img_buf(fg, &mut cur_img);
        apply_item(mode, fg, cur_img.as_slice(), item, cur_words);
        if best.is_empty() {
            best_words.copy_from_slice(cur_words);
            best.reset_with(fg, leaf, allow_compact, scratch);
        } else {
            match cmp_words_mode(mode, item.plan, item.node, item.wide_bitset, cur_words, best_words) {
                Ordering::Greater => {}
                Ordering::Equal => best.push(fg, leaf, allow_compact, scratch),
                Ordering::Less => {
                    best_words.copy_from_slice(cur_words);
                    best.reset_with(fg, leaf, allow_compact, scratch);
                }
            }
        }
    });
    scratch.recycle_words(cur_heap);
    scratch.recycle_words(best_heap);
    scratch.active_buf = active;
    best.finish(fg, scratch)
}

/// Core factorized refinement loop across variables in `order`: returns `true`
/// if a non-identity winning permutation was written into `scratch.img`, or
/// `false` when the identity permutation itself achieves the minimum.
pub(super) fn choose_factorized_words(
    fsym: &FactorSymmetry,
    order: &[usize],
    layout: &Layout,
    raw_words: &[u64],
    sem: Option<&SemFp>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> bool {
    choose_factorized_words_with_coset(fsym, order, layout, raw_words, sem, None, mode, scratch)
}

/// Like [`choose_factorized_words`], optionally composing a support-disjoint
/// coset map `coset` onto `Shape::Ref` / `Shape::Dyn` leaves in `WordOrder::Orbit`.
#[allow(clippy::too_many_arguments)]
pub(super) fn choose_factorized_words_with_coset(
    fsym: &FactorSymmetry,
    order: &[usize],
    layout: &Layout,
    raw_words: &[u64],
    sem: Option<&SemFp>,
    coset: Option<&HashMap<SymAtom, Value>>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> bool {
    let fg = &fsym.fg;
    let mut part = std::mem::take(&mut scratch.part);
    let mut var_canon_buf = std::mem::take(&mut scratch.var_canon_buf);
    part.reset(fg);
    let mut active = RefineResult::One(part);

    for &i in order {
        if fsym.plans[i].is_identity() {
            continue;
        }
        match &active {
            RefineResult::One(p) if p.is_complete() => break,
            RefineResult::Many(cs) if cs.len() == 1 && cs[0].is_complete() => break,
            RefineResult::Complete(imgs) if imgs.len() <= 1 => break,
            _ => {}
        }
        let node = layout.node(i);
        let bit_tmp;
        let (raw_slice, lo) = match layout.var_loc(i) {
            tlx_layout::pack::FieldLoc::Words(o) => (&raw_words[o..o + node.words()], o),
            tlx_layout::pack::FieldLoc::Bits(pos) => {
                bit_tmp = [pos.extract(raw_words)];
                (&bit_tmp[..], 0)
            }
        };
        // Canonicalize only variables that actually carry `Dyn`, `Ref` handles,
        // or dynamic witnesses (avoiding copying the whole state into a scratch
        // buffer when an unrelated `Copy` variable triggered `sem`).
        let canon_slice: &[u64] =
            if mode == WordOrder::Orbit && ((fsym.has_dyn && fsym.has_dyn_var[i]) || (coset.is_some() && node.has_ref())) {
                var_canon_buf.resize(raw_slice.len(), 0);
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                unsafe { fsym.plans[i].apply_orbit_with_coset_unchecked(fg, &fsym.id_img, coset, raw_slice, &mut var_canon_buf) };
                if node.has_dynamic_witness() {
                    node.canonicalize_orbit_words(&mut var_canon_buf);
                }
                &var_canon_buf
            } else {
                match sem {
                    Some(s) if !s.var_refs[i].is_empty() || node.has_dynamic_witness() => {
                        var_canon_buf.clear();
                        var_canon_buf.extend_from_slice(raw_slice);
                        if let Some(store) = &s.store {
                            let refs = &s.state[s.var_refs[i].clone()];
                            if !refs.is_empty() {
                                let pin = store.pin();
                                for &off in refs {
                                    var_canon_buf[off - lo] = pin.digest(var_canon_buf[off - lo]);
                                }
                            }
                        }
                        if node.has_dynamic_witness() {
                            node.canonicalize_words(&mut var_canon_buf);
                        }
                        &var_canon_buf
                    }
                    _ => raw_slice,
                }
            };
        let item = WorkItem {
            plan: &fsym.plans[i],
            node,
            raw: raw_slice,
            canon: canon_slice,
            wide_bitset: fsym.wide_bitset[i],
            group_id: fsym.id,
            coset,
        };
        active = match active {
            RefineResult::One(p) => refine_item(fg, p, item, mode, scratch),
            RefineResult::Many(cs) => minimize_across_candidates(fg, cs, PendingItem::Word(item), mode, scratch),
            RefineResult::Complete(mut imgs) => {
                filter_complete_imgs_in_place(fg, &mut imgs, PendingItem::Word(item), mode, scratch);
                RefineResult::from_complete_imgs(fg, imgs, scratch)
            }
        };
    }

    let non_id = match active {
        RefineResult::One(mut part) => {
            let res = if part.contains_identity(fg) {
                false
            } else {
                part.canonicalize_unpinned_blocks(fg);
                part.fill_img_buf(fg, &mut scratch.img);
                true
            };
            scratch.part = part;
            res
        }
        RefineResult::Many(mut cs) => {
            let res = if cs.iter().any(|p| p.contains_identity(fg)) {
                false
            } else {
                let win = &mut cs[0];
                win.canonicalize_unpinned_blocks(fg);
                win.fill_img_buf(fg, &mut scratch.img);
                true
            };
            if let Some(part) = cs.pop() {
                scratch.part = part;
            }
            scratch.recycle_cands(cs);
            res
        }
        RefineResult::Complete(imgs) => {
            let id_packed = pack_identity_img_u64(fg);
            let res = if imgs.contains(&id_packed) {
                false
            } else {
                unpack_img_u64(imgs[0], fg.total_keys, &mut scratch.img);
                true
            };
            scratch.recycle_imgs(imgs);
            res
        }
    };
    scratch.var_canon_buf = var_canon_buf;
    non_id
}

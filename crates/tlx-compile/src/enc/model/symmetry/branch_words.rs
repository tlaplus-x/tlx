//! Multi-word slot branch-and-bound DFS for direct-factor `Fcn`/`Map` slots.

use std::cmp::Ordering;
use std::collections::HashMap;

use tlx_base::partition::{ImgBuf, Partition, INLINE_KEYS};
use tlx_layout::permute::{FactorGroupSpec, FactorPlan};
use tlx_layout::LayoutNode;
use tlx_value::{SymAtom, Value};

use super::branch::{target_slot_block, try_claim_swap_class};
use super::order::{
    apply_item, cmp_invariant_prefix, cmp_words_mode, has_unpinned_in_ring_words, min_invariant_prefix_keys, WordOrder, WorkItem,
};
use super::refine::refine_item;
use super::scratch::{CandStorage, FactorScratch, RefineResult};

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
pub(super) fn branch_keyed_words(
    fg: &FactorGroupSpec,
    part: Partition,
    g: usize,
    rw: usize,
    range: &FactorPlan,
    range_node: &LayoutNode,
    range_wide: bool,
    payload_raw: &[u64],
    payload_canon: &[u64],
    dom_slots: &[u16],
    class_ids: Option<&[u8]>,
    allow_compact: bool,
    mode: WordOrder,
    group_id: u64,
    coset: Option<&HashMap<SymAtom, Value>>,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let ctx = WordsCtx {
        fg,
        g,
        rw,
        range,
        range_node,
        range_wide,
        payload_raw,
        payload_canon,
        dom_slots,
        class_ids,
        allow_compact,
        mode,
        group_id,
        coset,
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
}

/// Compare `min_w` repeated across `slot_idx..slot_idx + run_len` against
/// `best`, writing into `cur_words` and returning `Some(next_beat)` unless
/// pruned (`None`).
#[allow(clippy::too_many_arguments)]
fn compare_and_record_run(
    ctx: &WordsCtx<'_>,
    min_w: &[u64],
    slot_idx: usize,
    run_len: usize,
    beat_epoch: Option<u64>,
    cur_words: &mut [u64],
    best: &WordsBest,
) -> Option<Option<u64>> {
    let total_w = ctx.dom_slots.len() * ctx.rw;
    let mut next_beat = beat_epoch;
    if best.epoch != 0 && beat_epoch != Some(best.epoch) {
        let bw = best.slot_words(total_w);
        for r in 0..run_len {
            let bo = (slot_idx + r) * ctx.rw;
            match cmp_words_mode(ctx.mode, ctx.range, ctx.range_node, ctx.range_wide, min_w, &bw[bo..bo + ctx.rw]) {
                Ordering::Greater => return None,
                Ordering::Less => {
                    next_beat = Some(best.epoch);
                    break;
                }
                Ordering::Equal => {}
            }
        }
    }
    for r in 0..run_len {
        let dst_o = (slot_idx + r) * ctx.rw;
        cur_words[dst_o..dst_o + ctx.rw].copy_from_slice(min_w);
    }
    Some(next_beat)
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
            let next_beat = compare_and_record_run(ctx, min_w, slot_idx, run_len, beat_epoch, cur_words, best);
            scratch.recycle_words(min_heap);
            if let Some(next_beat) = next_beat {
                dfs_words(ctx, part, slot_idx + run_len, next_beat, cur_words, best, scratch);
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
    apply_item(ctx.mode, ctx.fg, img.as_slice(), item, min_w);
    let next_beat = compare_and_record_run(ctx, min_w, slot_idx, run_len, beat_epoch, cur_words, best);
    scratch.recycle_words(min_heap);

    match res {
        RefineResult::One(p) => {
            if let Some(next_beat) = next_beat {
                dfs_words(ctx, p, slot_idx + run_len, next_beat, cur_words, best, scratch);
            }
        }
        RefineResult::Many(mut sub_parts) => {
            if let Some(next_beat) = next_beat {
                for sp in sub_parts.drain(..) {
                    dfs_words(ctx, sp, slot_idx + run_len, next_beat, cur_words, best, scratch);
                }
            }
            scratch.recycle_cands(sub_parts);
        }
        RefineResult::Complete(sub_imgs) => {
            if let Some(next_beat) = next_beat {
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
fn dfs_words_bulk(
    ctx: &WordsCtx<'_>,
    part: &Partition,
    lo: usize,
    cand_keys: &[u16],
    slot_idx: usize,
    beat_epoch: Option<u64>,
    cur_words: &mut [u64],
    best: &mut WordsBest,
    scratch: &mut FactorScratch,
) {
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
    if cand_keys.len() <= INLINE_KEYS {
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
    let (pos, lo, hi) = target_slot_block(ctx.fg, ctx.g, &part, ctx.dom_slots[slot_idx]);
    let block_len = hi - lo;

    if block_len == 1 {
        let k = part.dom()[off + lo] as usize;
        step_run(ctx, part, slot_idx, 1, k, beat_epoch, cur_words, best, scratch);
        return;
    }

    // In `WordOrder::Orbit` on plain non-wide payloads, only keys in the
    // `cmp_invariant_prefix`-minimal equivalence class of this block can win
    // at `slot_idx` (and if even that class exceeds `best`, prune immediately
    // before cloning `part` or refining payloads).
    let mut cand_buf = ImgBuf::default();
    let use_prefix = ctx.mode == WordOrder::Orbit && !ctx.range_wide && !ctx.range_node.has_dyn_or_ref();
    let cand_keys: &[u16] = if use_prefix {
        let survivors = min_invariant_prefix_keys(ctx.range, ctx.rw, ctx.payload_canon, &part.dom()[off + lo..off + hi], &mut cand_buf);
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
    // Group payloads by exact semantic equality so equal values with distinct
    // encodings (e.g. dynamic function witnesses or distinct `intern_exact`
    // `Dyn` handles) stay in one unpinned class, while avoiding any reliance
    // on 64-bit digest equality for `Dyn`/`Ref`.
    let can_bulk = contiguous
        && cand_keys.iter().all(|&k| {
            let k = k as usize;
            !has_unpinned_in_ring_words(ctx.fg, ctx.range, &ctx.payload_raw[k * ctx.rw..(k + 1) * ctx.rw], &part, ctx.g, off + lo)
        });
    if can_bulk {
        dfs_words_bulk(ctx, &part, lo, cand_keys, slot_idx, beat_epoch, cur_words, best, scratch);
        return;
    }

    let mut tried_classes = 0u16;
    for &k in cand_keys {
        if !try_claim_swap_class(ctx.class_ids, k, &mut tried_classes) {
            continue;
        }
        let mut next = part.clone();
        next.pin_to_slot(ctx.fg, ctx.g, k as usize, pos);
        step_run(ctx, next, slot_idx, 1, k as usize, beat_epoch, cur_words, best, scratch);
    }
}

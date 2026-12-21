//! Packed-bit atom branch-and-bound DFS for direct-factor `Fcn`/`Map` slots.

use std::cmp::Ordering;

use tlx_base::partition::{Partition, INLINE_KEYS};
use tlx_layout::pack::SlotLayout;
use tlx_layout::permute::{AtomTable, FactorGroupSpec};

use super::branch::{target_slot_block, try_claim_swap_class};
use super::order::map_scalar_part;
use super::scratch::{CandStorage, FactorScratch, RefineResult};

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
pub(super) fn branch_keyed_bits(
    fg: &FactorGroupSpec,
    part: Partition,
    g: usize,
    slot: SlotLayout,
    table: &AtomTable,
    payload_raw: &[u64],
    dom_slots: &[u16],
    class_ids: Option<&[u8]>,
    allow_compact: bool,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let ctx = BitsCtx { fg, g, slot, table, payload_raw, dom_slots, class_ids, allow_compact };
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

#[allow(clippy::too_many_arguments)]
fn dfs_bits_bulk(
    ctx: &BitsCtx<'_>,
    part: &Partition,
    off: usize,
    lo: usize,
    hi: usize,
    slot_idx: usize,
    beat_epoch: Option<u64>,
    cur: &mut [u64],
    best: &mut BitsBest,
    scratch: &mut FactorScratch,
) {
    let block_len = hi - lo;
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
    let (pos, lo, hi) = target_slot_block(ctx.fg, ctx.g, &part, ctx.dom_slots[slot_idx]);
    let block_len = hi - lo;

    if block_len == 1 {
        let k = part.dom()[off + lo] as usize;
        let raw = ctx.slot.extract_at(ctx.payload_raw, k);
        step_bits_run(ctx, part, slot_idx, 1, raw, beat_epoch, cur, best, scratch);
        return;
    }

    // When the whole unpinned block maps to contiguous target slots and no
    // payload depends on an unpinned atom of factor `g`, keys with identical
    // raw codes are interchangeable and belong together in one contiguous run.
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
        dfs_bits_bulk(ctx, &part, off, lo, hi, slot_idx, beat_epoch, cur, best, scratch);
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
        if !try_claim_swap_class(ctx.class_ids, k, &mut tried_classes) {
            continue;
        }
        let mut next = part.clone();
        next.pin_to_slot(ctx.fg, ctx.g, k as usize, pos);
        let raw = ctx.slot.extract_at(ctx.payload_raw, k as usize);
        step_bits_run(ctx, next, slot_idx, 1, raw, beat_epoch, cur, best, scratch);
    }
}

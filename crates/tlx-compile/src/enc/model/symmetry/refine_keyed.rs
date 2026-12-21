//! Direct-factor keyed `Fcn`/`Map` slot refinement (invariant-prefix
//! pre-splitting, bijection coupling, equivariant block-swap checks, and
//! deterministic slot partition splitting).

use std::cmp::Ordering;

use tlx_base::partition::{fill_identity_img, ImgBuf, Partition, INLINE_KEYS};
use tlx_layout::pack::SlotLayout;
use tlx_layout::permute::{AtomTable, FactorGroupSpec, FactorPlan};
use tlx_layout::LayoutNode;

use super::branch::branch_single_word;
use super::order::{
    apply_item, cmp_invariant_prefix, cmp_words_mode, has_unpinned_other_factor_words, has_unpinned_words, min_invariant_prefix_keys,
    WordOrder, WorkItem,
};
use super::refine::{refine_item, refine_ordered_children};
use super::scratch::{FactorScratch, PendingItem, RefineResult};

#[allow(clippy::too_many_arguments)]
pub(super) fn refine_keyed_slots(
    fg: &FactorGroupSpec,
    mut part: Partition,
    g: usize,
    n: usize,
    bw_opt: Option<usize>,
    slot: SlotLayout,
    range: &FactorPlan,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let bw = bw_opt.unwrap_or(0);
    let payload_raw = &item.raw[bw..];
    let payload_canon = &item.canon[bw..];
    let is_present = |k: usize| -> bool { bw_opt.is_none() || ((item.raw[k / 64] >> (k % 64)) & 1 != 0) };
    let range_node = item.node.range_node().expect("range node");

    if range.is_identity() {
        refine_slots_by_canon(fg, &mut part, g, slot, range, range_node, payload_canon, item.wide_bitset, mode, &is_present, scratch);
        return RefineResult::One(part);
    }

    let mut all_dom_pinned = all_present_dom_pinned(fg, &part, g, n, &is_present);
    let (payloads_have_unpinned, mut words_unpinned_mask) = scan_slot_unpinned_mask(fg, &part, n, slot, range, payload_raw, &is_present);

    if !payloads_have_unpinned {
        if all_dom_pinned {
            return RefineResult::One(part);
        }
        refine_pinned_payload_slots(
            fg,
            &mut part,
            g,
            n,
            slot,
            range,
            range_node,
            payload_raw,
            payload_canon,
            item,
            mode,
            &is_present,
            scratch,
        );
        return RefineResult::One(part);
    }

    // Permutation-invariant raw-word prefix pre-split (`WordOrder::Orbit` only):
    // walk target slots in ascending order while all earlier slots contain zero
    // unpinned atoms, splitting minimal invariant-prefix classes (e.g. `NoBlock`
    // before `SignedBlock`) without touching any block that an earlier slot's
    // unpinned atoms could still constrain.
    if !all_dom_pinned && mode == WordOrder::Orbit && !item.wide_bitset && !item.node.has_dyn_or_ref() {
        if let SlotLayout::Words(rw) = slot {
            refine_invariant_prefix_slots(
                fg,
                &mut part,
                g,
                n,
                rw,
                range,
                payload_raw,
                payload_canon,
                &mut words_unpinned_mask,
                &is_present,
            );
            all_dom_pinned = all_present_dom_pinned(fg, &part, g, n, &is_present);
        }
    }

    // If every present domain key is already pinned to a singleton, refine
    // their payloads sequentially in ascending target-slot order.
    if all_dom_pinned {
        return refine_all_dom_pinned_slots(
            fg,
            part,
            g,
            n,
            slot,
            range,
            range_node,
            payload_raw,
            payload_canon,
            item,
            mode,
            &is_present,
            scratch,
        );
    }

    // Coupled cross-factor injection fast path: if every present free block of
    // factor `g` maps injectively into a distinct uncoupled block of another
    // factor `g2 != g` (e.g. `owner : Task -> Worker` on `S_8 x S_8`), couple
    // those blocks in lockstep on `part` in O(n) with 0 branching and 0 allocs.
    if let FactorPlan::Atom(table) = range {
        if try_couple_keyed_atom_bijection(fg, &mut part, g, n, is_present, slot, table, payload_raw) {
            return RefineResult::One(part);
        }
    }

    // General factor-`g` equivariance fast path: if every adjacent transposition
    // within factor `g`'s free blocks (and any coupled rings) fixes `item`, keep
    // factor `g`'s free blocks unpinned without materializing `|B|!` tied leaves.
    if !item.node.has_dyn_or_ref() {
        if let Some(res) = try_equivariant_factor_refinement(fg, &part, g, n, bw_opt, slot, range, item, mode, scratch) {
            return res;
        }
    }

    branch_single_word(fg, part, item, mode, scratch)
}

fn all_present_dom_pinned(fg: &FactorGroupSpec, part: &Partition, g: usize, n: usize, is_present: &impl Fn(usize) -> bool) -> bool {
    let off = fg.factors[g].offset;
    let dom = part.dom();
    let blo = part.block_lo();
    let bhi = part.block_hi();
    (0..n).all(|pos| !is_present(dom[off + pos] as usize) || bhi[off + pos] - blo[off + pos] == 1)
}

/// Check if any present slot payload contains an unpinned atom. For `Words`
/// with `n <= 64`, returns a per-slot bitmask so prefix refinement can skip
/// already-pinned slots in O(1) without re-walking `FactorPlan`.
fn scan_slot_unpinned_mask(
    fg: &FactorGroupSpec,
    part: &Partition,
    n: usize,
    slot: SlotLayout,
    range: &FactorPlan,
    payload_raw: &[u64],
    is_present: &impl Fn(usize) -> bool,
) -> (bool, u64) {
    match slot {
        SlotLayout::Bits { .. } => {
            let has = match range {
                FactorPlan::Atom(table) => (0..n).any(|k| {
                    is_present(k)
                        && table.code_to_key[slot.extract_at(payload_raw, k) as usize]
                            .is_some_and(|(cg, ck)| !part.is_pinned(fg, cg as usize, ck as usize))
                }),
                _ => (0..n).any(|k| is_present(k) && has_unpinned_words(fg, range, &[slot.extract_at(payload_raw, k)], part)),
            };
            (has, u64::MAX)
        }
        SlotLayout::Words(rw) if n <= 64 => {
            let mut mask = 0u64;
            for k in 0..n {
                if is_present(k) && has_unpinned_words(fg, range, &payload_raw[k * rw..(k + 1) * rw], part) {
                    mask |= 1u64 << k;
                }
            }
            (mask != 0, mask)
        }
        SlotLayout::Words(rw) => {
            let has = (0..n).any(|k| is_present(k) && has_unpinned_words(fg, range, &payload_raw[k * rw..(k + 1) * rw], part));
            (has, u64::MAX)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn refine_slots_by_canon(
    fg: &FactorGroupSpec,
    part: &mut Partition,
    g: usize,
    slot: SlotLayout,
    range: &FactorPlan,
    range_node: &LayoutNode,
    payload_canon: &[u64],
    wide_bitset: bool,
    mode: WordOrder,
    is_present: &impl Fn(usize) -> bool,
    scratch: &mut FactorScratch,
) {
    match slot {
        SlotLayout::Bits { .. } => {
            part.refine_by_cmp(
                fg,
                g,
                is_present,
                |k1, k2| {
                    cmp_words_mode(
                        mode,
                        range,
                        range_node,
                        false,
                        &[slot.extract_at(payload_canon, k1 as usize)],
                        &[slot.extract_at(payload_canon, k2 as usize)],
                    )
                },
                &mut scratch.sort,
            );
        }
        SlotLayout::Words(rw) => {
            let range_wide = wide_bitset && range.has_wide_bitset();
            part.refine_by_cmp(
                fg,
                g,
                is_present,
                |k1, k2| {
                    let (o1, o2) = (k1 as usize * rw, k2 as usize * rw);
                    cmp_words_mode(mode, range, range_node, range_wide, &payload_canon[o1..o1 + rw], &payload_canon[o2..o2 + rw])
                },
                &mut scratch.sort,
            );
        }
    }
}

/// Refine factor `g` when every moved atom occurring in `payload_raw` is
/// already pinned in `part`.
#[allow(clippy::too_many_arguments)]
fn refine_pinned_payload_slots(
    fg: &FactorGroupSpec,
    part: &mut Partition,
    g: usize,
    n: usize,
    slot: SlotLayout,
    range: &FactorPlan,
    range_node: &LayoutNode,
    payload_raw: &[u64],
    payload_canon: &[u64],
    item: WorkItem<'_>,
    mode: WordOrder,
    is_present: &impl Fn(usize) -> bool,
    scratch: &mut FactorScratch,
) {
    // If every pinned key maps to itself (`dom == tgt`), `apply_item` is a
    // no-op and `payload_canon` can be compared directly.
    let pinned_is_id = {
        let dom = part.dom();
        let tgt = part.tgt();
        let blo = part.block_lo();
        let bhi = part.block_hi();
        (0..fg.total_keys).all(|idx| bhi[idx] - blo[idx] > 1 || dom[idx] == tgt[idx])
    };
    if pinned_is_id && !item.node.has_dyn_or_ref() {
        refine_slots_by_canon(fg, part, g, slot, range, range_node, payload_canon, item.wide_bitset, mode, is_present, scratch);
        return;
    }
    part.fill_img_buf(fg, &mut scratch.img);
    let img = scratch.img.as_slice();
    if matches!(slot, SlotLayout::Bits { .. })
        && matches!(range, FactorPlan::Atom(_))
        && (mode == WordOrder::Orbit || range_node.is_raw_word_order())
    {
        let FactorPlan::Atom(table) = range else { unreachable!() };
        part.refine_by_cmp(
            fg,
            g,
            is_present,
            |k1, k2| {
                table.map_code(fg, img, slot.extract_at(payload_raw, k1 as usize)).cmp(&table.map_code(
                    fg,
                    img,
                    slot.extract_at(payload_raw, k2 as usize),
                ))
            },
            &mut scratch.sort,
        );
        return;
    }
    let off = fg.factors[g].offset;
    let (rw, range_wide) = match slot {
        SlotLayout::Bits { .. } => (1, false),
        SlotLayout::Words(rw) => (rw, item.wide_bitset && range.has_wide_bitset()),
    };
    scratch.payload_buf.resize(n * rw, 0);
    // Only keys inside multi-element blocks are compared by `refine_by_cmp`.
    let mut pos_in_g = 0usize;
    while pos_in_g < n {
        let hi = part.block_hi()[off + pos_in_g] as usize;
        if hi - pos_in_g > 1 {
            for p in pos_in_g..hi {
                let k = part.dom()[off + p] as usize;
                if is_present(k) {
                    let (o, raw_w);
                    let (raw_sl, canon_sl): (&[u64], &[u64]) = match slot {
                        SlotLayout::Bits { .. } => {
                            o = k;
                            raw_w = [slot.extract_at(payload_raw, k)];
                            (&raw_w, &raw_w)
                        }
                        SlotLayout::Words(w) => {
                            o = k * w;
                            (&payload_raw[o..o + w], &payload_canon[o..o + w])
                        }
                    };
                    let sub = WorkItem {
                        plan: range,
                        node: range_node,
                        raw: raw_sl,
                        canon: canon_sl,
                        wide_bitset: range_wide,
                        group_id: item.group_id,
                        coset: item.coset,
                    };
                    apply_item(mode, fg, img, sub, &mut scratch.payload_buf[o..o + rw]);
                }
            }
        }
        pos_in_g = hi;
    }
    let pbuf = &scratch.payload_buf;
    part.refine_by_cmp(
        fg,
        g,
        is_present,
        |k1, k2| {
            let (o1, o2) = (k1 as usize * rw, k2 as usize * rw);
            cmp_words_mode(mode, range, range_node, range_wide, &pbuf[o1..o1 + rw], &pbuf[o2..o2 + rw])
        },
        &mut scratch.sort,
    );
}

/// Refine payloads in ascending target-slot order once every present domain
/// key in factor `g` is already pinned to a singleton.
#[allow(clippy::too_many_arguments)]
fn refine_all_dom_pinned_slots(
    fg: &FactorGroupSpec,
    mut part: Partition,
    g: usize,
    n: usize,
    slot: SlotLayout,
    range: &FactorPlan,
    range_node: &LayoutNode,
    payload_raw: &[u64],
    payload_canon: &[u64],
    item: WorkItem<'_>,
    mode: WordOrder,
    is_present: &impl Fn(usize) -> bool,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let off = fg.factors[g].offset;
    let mut ord_inline = [(0u16, 0usize); INLINE_KEYS];
    let mut ord_heap: Vec<(u16, usize)> = Vec::new();
    let mut ord_len = 0usize;
    {
        let dom = part.dom();
        let tgt = part.tgt();
        if n <= INLINE_KEYS {
            for pos in 0..n {
                let k = dom[off + pos] as usize;
                if is_present(k) {
                    ord_inline[ord_len] = (tgt[off + pos], k);
                    ord_len += 1;
                }
            }
            ord_inline[..ord_len].sort_unstable_by_key(|&(t, _)| t);
        } else {
            ord_heap.reserve(n);
            for pos in 0..n {
                let k = dom[off + pos] as usize;
                if is_present(k) {
                    ord_heap.push((tgt[off + pos], k));
                }
            }
            ord_heap.sort_unstable_by_key(|&(t, _)| t);
        }
    }
    let ordered: &[(u16, usize)] = if n <= INLINE_KEYS { &ord_inline[..ord_len] } else { &ord_heap };
    match slot {
        SlotLayout::Bits { .. } => {
            if let FactorPlan::Atom(table) = range {
                for &(_, k) in ordered {
                    if part.is_complete() {
                        break;
                    }
                    let c = slot.extract_at(payload_raw, k) as usize;
                    if let Some((cg, ck)) = table.code_to_key[c] {
                        part.pin_smallest(fg, cg as usize, ck as usize);
                    }
                }
                return RefineResult::One(part);
            }
            let children = ordered.iter().map(|&(_, k)| PendingItem::PackedSub {
                plan: range,
                node: range_node,
                raw_word: slot.extract_at(payload_raw, k),
                group_id: item.group_id,
            });
            refine_ordered_children(fg, part, children, mode, scratch)
        }
        SlotLayout::Words(rw) => {
            let range_wide = item.wide_bitset && range.has_wide_bitset();
            let children = ordered.iter().map(|&(_, k)| {
                let o = k * rw;
                PendingItem::Word(WorkItem {
                    plan: range,
                    node: range_node,
                    raw: &payload_raw[o..o + rw],
                    canon: &payload_canon[o..o + rw],
                    wide_bitset: range_wide,
                    group_id: item.group_id,
                    coset: item.coset,
                })
            });
            refine_ordered_children(fg, part, children, mode, scratch)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn try_equivariant_factor_refinement(
    fg: &FactorGroupSpec,
    part: &Partition,
    g: usize,
    n: usize,
    bw_opt: Option<usize>,
    slot: SlotLayout,
    range: &FactorPlan,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> Option<RefineResult> {
    let g_invariant = if bw_opt.is_none() && !part.factor_has_couples(fg, g) {
        if let SlotLayout::Words(rw) = slot {
            fcn_direct_is_block_swap_invariant(fg, part, g, n, rw, range, item, mode, scratch)
        } else {
            whole_item_block_swap_invariant(fg, part, g, item, mode, scratch)
        }
    } else {
        whole_item_block_swap_invariant(fg, part, g, item, mode, scratch)
    };
    if !g_invariant {
        return None;
    }
    if !has_unpinned_other_factor_words(fg, item.plan, item.raw, part, g) {
        return Some(RefineResult::One(part.clone()));
    }
    let mut tmp = part.clone();
    tmp.pin_factor_rings_current(fg, g);
    let refined = match refine_item(fg, tmp, item, mode, scratch) {
        RefineResult::One(mut p) => {
            p.copy_factor_rings_from(fg, g, part);
            RefineResult::One(p)
        }
        RefineResult::Many(mut cs) => {
            for p in &mut cs {
                p.copy_factor_rings_from(fg, g, part);
            }
            RefineResult::from_cands(cs, scratch)
        }
        RefineResult::Complete(imgs) => {
            let mut cs = scratch.take_cands();
            for &packed in &imgs {
                let mut p = part.clone();
                p.pin_non_ring_keys_from_packed_u64(fg, g, packed);
                cs.push(p);
            }
            scratch.recycle_imgs(imgs);
            RefineResult::from_cands(cs, scratch)
        }
    };
    Some(refined)
}

#[allow(clippy::too_many_arguments)]
fn try_couple_keyed_atom_bijection(
    fg: &FactorGroupSpec,
    part: &mut Partition,
    g: usize,
    n: usize,
    is_present: impl Fn(usize) -> bool,
    slot: SlotLayout,
    table: &AtomTable,
    payload_raw: &[u64],
) -> bool {
    let off = fg.factors[g].offset;
    let raw_code = |k: usize| -> usize {
        match slot {
            SlotLayout::Bits { .. } => slot.extract_at(payload_raw, k) as usize,
            SlotLayout::Words(_) => payload_raw[k] as usize,
        }
    };
    let mut specs = [(0usize, 0usize, 0usize, 0usize); INLINE_KEYS];
    let mut nspecs = 0usize;
    let mut lo = 0usize;
    while lo < n {
        let hi = part.block_hi()[off + lo] as usize;
        let len = hi - lo;
        let k0 = part.dom()[off + lo] as usize;
        if is_present(k0) {
            if len == 1 {
                if let Some((cg, ck)) = table.code_to_key[raw_code(k0)] {
                    if !part.is_pinned(fg, cg as usize, ck as usize) {
                        return false;
                    }
                }
            } else {
                if len > INLINE_KEYS || nspecs >= INLINE_KEYS {
                    return false;
                }
                let Some((g2_u16, k2_0)) = table.code_to_key[raw_code(k0)] else {
                    return false;
                };
                let g2 = g2_u16 as usize;
                if g2 == g || part.ring_contains_factor(fg, off + lo, g2) {
                    return false;
                }
                let off2 = fg.factors[g2].offset;
                let p2_0 = part.pos_of()[off2 + k2_0 as usize] as usize;
                let lo2 = part.block_lo()[off2 + p2_0] as usize;
                let hi2 = part.block_hi()[off2 + p2_0] as usize;
                if hi2 - lo2 < len || part.block_is_coupled(off2 + lo2) {
                    return false;
                }
                if specs[..nspecs].iter().any(|&(_, _, pg2, plo2)| pg2 == g2 && plo2 == lo2) {
                    return false;
                }
                let mut seen = [0u16; INLINE_KEYS];
                seen[0] = k2_0;
                for d in 1..len {
                    let kd = part.dom()[off + lo + d] as usize;
                    let Some((cg, ck)) = table.code_to_key[raw_code(kd)] else {
                        return false;
                    };
                    if cg as usize != g2 {
                        return false;
                    }
                    let p2 = part.pos_of()[off2 + ck as usize] as usize;
                    if part.block_lo()[off2 + p2] as usize != lo2 || seen[..d].contains(&ck) {
                        return false;
                    }
                    seen[d] = ck;
                }
                specs[nspecs] = (lo, len, g2, lo2);
                nspecs += 1;
            }
        }
        lo = hi;
    }
    if nspecs == 0 {
        return false;
    }
    let mut paired = [0u16; INLINE_KEYS];
    for &(lo1, len, g2, lo2) in &specs[..nspecs] {
        for (d, slot_p) in paired[..len].iter_mut().enumerate() {
            let kd = part.dom()[off + lo1 + d] as usize;
            let (_, ck) = table.code_to_key[raw_code(kd)].expect("validated atom mapping");
            *slot_p = ck;
        }
        let off2 = fg.factors[g2].offset;
        let hi2 = part.block_hi()[off2 + lo2] as usize;
        if hi2 - lo2 > len {
            part.bulk_place_first(fg, g2, lo2, &paired[..len]);
        }
        part.couple_blocks(fg, g, lo1, g2, lo2, &paired[..len]);
    }
    true
}

fn whole_item_block_swap_invariant(
    fg: &FactorGroupSpec,
    part: &Partition,
    g: usize,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> bool {
    let w = item.plan.words();
    let mut swapped_inline = [0u64; 16];
    let mut swapped_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
    let swapped: &mut [u64] = if w <= 16 { &mut swapped_inline[..w] } else { &mut swapped_heap };
    let inv = part.all_factor_block_swaps(fg, g, |swap_img| {
        apply_item(mode, fg, swap_img, item, swapped);
        cmp_words_mode(mode, item.plan, item.node, item.wide_bitset, swapped, item.canon) == Ordering::Equal
    });
    scratch.recycle_words(swapped_heap);
    inv
}

/// Slot-localized adjacency transposition check for an uncoupled direct-factor
/// `Fcn { Words(rw) }`: checks swapped slots `(k1, k2)` first (short-circuiting
/// on the first mismatch) and skips `Union` `Copy` arms on unchanged slots.
#[allow(clippy::too_many_arguments)]
fn fcn_direct_is_block_swap_invariant(
    fg: &FactorGroupSpec,
    part: &Partition,
    g: usize,
    n: usize,
    rw: usize,
    range: &FactorPlan,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> bool {
    let range_node = item.node.range_node().expect("range node");
    let range_wide = item.wide_bitset && range.has_wide_bitset();
    let off = fg.factors[g].offset;
    let dom = part.dom();
    let bhi = part.block_hi();
    if mode == WordOrder::Orbit && !range_wide && !item.node.has_dyn_or_ref() {
        let mut lo = 0usize;
        while lo < n {
            let hi = bhi[off + lo] as usize;
            if hi - lo > 1 {
                for p in lo..hi - 1 {
                    let k1 = dom[off + p] as usize;
                    let k2 = dom[off + p + 1] as usize;
                    if matches!(
                        cmp_invariant_prefix(range, &item.canon[k1 * rw..(k1 + 1) * rw], &item.canon[k2 * rw..(k2 + 1) * rw]),
                        Some(Ordering::Less | Ordering::Greater)
                    ) {
                        return false;
                    }
                }
            }
            lo = hi;
        }
    }
    let mut swap_img = ImgBuf::default();
    swap_img.resize(fg.total_keys);
    fill_identity_img(fg, swap_img.as_mut_slice());
    let mut tmp_inline = [0u64; 16];
    let mut tmp_heap = if rw > 16 { scratch.take_words(rw) } else { Vec::new() };
    let tmp: &mut [u64] = if rw <= 16 { &mut tmp_inline[..rw] } else { &mut tmp_heap };
    let slot_matches = |src_slot: usize, tgt_slot: usize, simg: &[u16], buf: &mut [u64]| -> bool {
        let so = src_slot * rw;
        let to = tgt_slot * rw;
        let raw_s = &item.raw[so..so + rw];
        let canon_t = &item.canon[to..to + rw];
        if let FactorPlan::Union { arms, .. } = range {
            if let FactorPlan::Copy(0) = arms[raw_s[0] as usize] {
                return raw_s[0] == canon_t[0] && canon_t[1..].iter().all(|&w| w == 0);
            }
            if let FactorPlan::Copy(_) = arms[raw_s[0] as usize] {
                return cmp_words_mode(mode, range, range_node, range_wide, &item.canon[so..so + rw], canon_t) == Ordering::Equal;
            }
        }
        let sub = WorkItem {
            plan: range,
            node: range_node,
            raw: raw_s,
            canon: &item.canon[so..so + rw],
            wide_bitset: range_wide,
            group_id: item.group_id,
            coset: item.coset,
        };
        apply_item(mode, fg, simg, sub, buf);
        cmp_words_mode(mode, range, range_node, range_wide, buf, canon_t) == Ordering::Equal
    };

    let mut invariant = true;
    let mut lo = 0usize;
    'blocks: while lo < n {
        let hi = bhi[off + lo] as usize;
        if hi - lo > 1 {
            for p in lo..hi - 1 {
                let k1 = dom[off + p] as usize;
                let k2 = dom[off + p + 1] as usize;
                let s = swap_img.as_mut_slice();
                s[off + k1] = k2 as u16;
                s[off + k2] = k1 as u16;
                let ok = slot_matches(k2, k1, swap_img.as_slice(), tmp)
                    && slot_matches(k1, k2, swap_img.as_slice(), tmp)
                    && (0..n).all(|j| {
                        j == k1
                            || j == k2
                            || !has_unpinned_words(fg, range, &item.raw[j * rw..(j + 1) * rw], part)
                            || slot_matches(j, j, swap_img.as_slice(), tmp)
                    });
                let s = swap_img.as_mut_slice();
                s[off + k1] = k1 as u16;
                s[off + k2] = k2 as u16;
                if !ok {
                    invariant = false;
                    break 'blocks;
                }
            }
        }
        lo = hi;
    }
    scratch.recycle_words(tmp_heap);
    invariant
}

/// Sound prefix-only invariant-prefix pre-split on `Fcn`/`Map` word slots in
/// `WordOrder::Orbit`.
///
/// Walks target slots `t = 0..n` in strictly ascending order, maintaining the
/// invariant that every earlier present slot `< t` contains zero unpinned
/// atoms (so its permuted payload cannot depend on how slots `>= t` are
/// mapped). At each multi-element block `B` encountered at its minimum target
/// slot `t`:
/// - Finds the `cmp_invariant_prefix`-minimal equivalence class `S \subseteq B`.
/// - If every key in `S` contains zero unpinned atoms and the first `|S|`
///   target slots of `B` are contiguous (`t..t + |S|`), bulk-places `S` at
///   `t..t + |S|` and continues at `t + |S|`.
/// - Else if `|S| == 1` (`S = {k}`), pins `k` at `t` and continues only if
///   `k`'s payload has zero unpinned atoms after pinning.
/// - Otherwise stops immediately so `branch_keyed` resolves coupled unpinned
///   references in exact slot order.
#[allow(clippy::too_many_arguments)]
fn refine_invariant_prefix_slots(
    fg: &FactorGroupSpec,
    part: &mut Partition,
    g: usize,
    n: usize,
    rw: usize,
    range: &FactorPlan,
    payload_raw: &[u64],
    payload_canon: &[u64],
    unpinned_mask: &mut u64,
    is_present: &impl Fn(usize) -> bool,
) {
    let off = fg.factors[g].offset;
    let mut tgt_to_pos = [0u8; INLINE_KEYS];
    if n <= INLINE_KEYS {
        let tgt = part.tgt();
        for pos in 0..n {
            tgt_to_pos[tgt[off + pos] as usize] = pos as u8;
        }
    }
    let mut min_buf = ImgBuf::default();
    let mut part_refined = false;
    let slot_has_unpinned = |k: usize, part: &Partition, mask: &mut u64, refined: bool| -> bool {
        if n <= 64 {
            let bit = 1u64 << k;
            if *mask & bit == 0 {
                return false;
            }
            if !refined {
                return true;
            }
            if !has_unpinned_words(fg, range, &payload_raw[k * rw..(k + 1) * rw], part) {
                *mask &= !bit;
                return false;
            }
            true
        } else {
            has_unpinned_words(fg, range, &payload_raw[k * rw..(k + 1) * rw], part)
        }
    };
    let mut t = 0usize;
    while t < n {
        let pos = if n <= INLINE_KEYS {
            tgt_to_pos[t] as usize
        } else {
            let Some(p) = (0..n).find(|&p| part.tgt()[off + p] == t as u16) else {
                break;
            };
            p
        };
        let lo = part.block_lo()[off + pos] as usize;
        let hi = part.block_hi()[off + pos] as usize;
        let first_k = part.dom()[off + lo] as usize;
        if !is_present(first_k) {
            t += 1;
            continue;
        }
        let block_len = hi - lo;
        if block_len == 1 {
            if slot_has_unpinned(first_k, part, unpinned_mask, part_refined) {
                break;
            }
            t += 1;
            continue;
        }
        debug_assert_eq!(pos, lo, "first encounter of block in ascending target order must be its minimum target");
        let chosen = min_invariant_prefix_keys(range, rw, payload_canon, &part.dom()[off + lo..off + hi], &mut min_buf);
        let min_k = chosen[0];
        let min_len = chosen.len();
        let all_min_pinned = chosen.iter().all(|&k| !slot_has_unpinned(k as usize, part, unpinned_mask, part_refined));
        if all_min_pinned {
            let contiguous = min_len == 1 || part.tgt()[off + lo + min_len - 1] as usize == t + min_len - 1;
            if !contiguous {
                break;
            }
            if min_len < block_len {
                if min_len == 1 {
                    part.pin_to_slot(fg, g, min_k as usize, lo);
                } else {
                    part.bulk_place_first(fg, g, lo, chosen);
                }
                part_refined = true;
            }
            t += min_len;
        } else if min_len == 1 {
            part.pin_to_slot(fg, g, min_k as usize, lo);
            part_refined = true;
            if slot_has_unpinned(min_k as usize, part, unpinned_mask, true) {
                break;
            }
            t += 1;
        } else {
            break;
        }
    }
}

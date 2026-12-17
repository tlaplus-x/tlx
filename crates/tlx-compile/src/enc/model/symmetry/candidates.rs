//! Tied-candidate minimization and complete-image filtering for `SYMMETRY`
//! refinement on encoded states.

use std::cmp::Ordering;

use tlx_base::partition::{unpack_img_u64, ImgBuf, Partition, INLINE_KEYS};
use tlx_layout::pack::SlotLayout;
use tlx_layout::permute::{AtomTable, DomMap, FactorGroupSpec, FactorPlan};
use tlx_layout::store::{cmp_tlc_permuted_pin, handle_orbit_facts_pin, FactorAtomMap, StoreRef};

use super::branch::branch_single_word;
use super::order::{apply_item, cmp_words_mode, has_unpinned_words, map_scalar_part, WordOrder, WorkItem};
use super::refine::{advance_ordered_children, product_children, refine_item, seq_children, union_child};
use super::scratch::{CandStorage, FactorScratch, PendingItem, RefineResult};

/// Filter packed complete images `imgs` (`fg.total_keys <= INLINE_KEYS`) in
/// place to those minimizing `pending`, preserving original candidate order.
pub(super) fn filter_complete_imgs_in_place(
    fg: &FactorGroupSpec,
    imgs: &mut Vec<u64>,
    pending: PendingItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) {
    if imgs.len() <= 1 {
        return;
    }
    let filter_atom = |imgs: &mut Vec<u64>, table: &AtomTable, raw_code: u64| {
        let Some((g, k)) = table.code_to_key[raw_code as usize] else { return };
        let off = fg.factors[g as usize].offset;
        let shift = (off + k as usize) * 4;
        let mut best_code = u64::MAX;
        let mut write = 0usize;
        for read in 0..imgs.len() {
            let packed = imgs[read];
            let t = ((packed >> shift) & 0xf) as usize;
            let code = table.key_to_code[off + t];
            match code.cmp(&best_code) {
                Ordering::Greater => {}
                Ordering::Equal => {
                    imgs[write] = packed;
                    write += 1;
                }
                Ordering::Less => {
                    best_code = code;
                    imgs[0] = packed;
                    write = 1;
                }
            }
        }
        imgs.truncate(write);
    };
    match pending {
        PendingItem::PackedAtom { table, raw_code } => filter_atom(imgs, table, raw_code),
        PendingItem::PackedSub { plan, node, raw_word, group_id } => {
            let w = [raw_word];
            let sub = WorkItem { plan, node, raw: &w, canon: &w, wide_bitset: false, group_id, coset: None };
            filter_complete_imgs_in_place(fg, imgs, PendingItem::Word(sub), mode, scratch);
        }
        PendingItem::Word(item) => {
            if item.plan.is_identity() {
                return;
            }
            if let FactorPlan::Atom(table) = item.plan {
                filter_atom(imgs, table, item.raw[0]);
                return;
            }
            if matches!(
                item.plan,
                FactorPlan::Sorted { .. } | FactorPlan::Seq { .. } | FactorPlan::SeqBits { .. } | FactorPlan::SortedMap { .. }
            ) && item.raw[0] == 0
            {
                return;
            }
            if let FactorPlan::Fcn { dom: DomMap::Fixed(len), slot: SlotLayout::Words(rw), range, .. } = item.plan {
                if range.is_identity() {
                    return;
                }
                if let Some(range_node) = item.node.range_node() {
                    let range_wide = item.wide_bitset && range.has_wide_bitset();
                    for i in 0..*len {
                        let o = i * *rw;
                        let sub = WorkItem {
                            plan: range,
                            node: range_node,
                            raw: &item.raw[o..o + *rw],
                            canon: &item.canon[o..o + *rw],
                            wide_bitset: range_wide,
                            group_id: item.group_id,
                            coset: item.coset,
                        };
                        filter_complete_imgs_in_place(fg, imgs, PendingItem::Word(sub), mode, scratch);
                        if imgs.len() <= 1 {
                            return;
                        }
                    }
                    return;
                }
            }
            if mode == WordOrder::Tlc {
                if let FactorPlan::Ref(store, _) = item.plan {
                    let h = item.raw[0];
                    let pin = store.pin();
                    let is_moved = |a: tlx_value::SymAtom| fg.lookup(a).is_some();
                    if !handle_orbit_facts_pin(&pin, item.group_id, h, &is_moved).has_moved {
                        return;
                    }
                    let mut cur_img = ImgBuf::default();
                    let mut best_img = ImgBuf::default();
                    let mut write = 0usize;
                    for read in 0..imgs.len() {
                        let packed = imgs[read];
                        unpack_img_u64(packed, fg.total_keys, &mut cur_img);
                        if write == 0 {
                            best_img.clone_from(&cur_img);
                            imgs[0] = packed;
                            write = 1;
                        } else {
                            let ord = cmp_tlc_permuted_pin(
                                &pin,
                                h,
                                &FactorAtomMap::new(fg, cur_img.as_slice()),
                                h,
                                &FactorAtomMap::new(fg, best_img.as_slice()),
                            )
                            .expect("orbit_cmp_safe_pin guarantees total cmp_tlc");
                            match ord {
                                Ordering::Greater => {}
                                Ordering::Equal => {
                                    imgs[write] = packed;
                                    write += 1;
                                }
                                Ordering::Less => {
                                    best_img.clone_from(&cur_img);
                                    imgs[0] = packed;
                                    write = 1;
                                }
                            }
                        }
                    }
                    imgs.truncate(write);
                    return;
                }
                if item.node.has_ref() {
                    match item.plan {
                        FactorPlan::Product { fields, .. } => {
                            for child in product_children(fields, item) {
                                filter_complete_imgs_in_place(fg, imgs, child, mode, scratch);
                                if imgs.len() <= 1 {
                                    break;
                                }
                            }
                            return;
                        }
                        FactorPlan::Union { arms, .. } => {
                            filter_complete_imgs_in_place(fg, imgs, PendingItem::Word(union_child(arms, item)), mode, scratch);
                            return;
                        }
                        FactorPlan::Seq { elem, elem_words, .. } => {
                            for child in seq_children(elem, *elem_words, item) {
                                filter_complete_imgs_in_place(fg, imgs, child, mode, scratch);
                                if imgs.len() <= 1 {
                                    break;
                                }
                            }
                            return;
                        }
                        _ => {}
                    }
                }
            }
            let w = item.plan.words();
            let mut cur_img = ImgBuf::default();
            let mut cur_inline = [0u64; 16];
            let mut best_inline = [0u64; 16];
            let mut cur_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
            let mut best_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
            let cur_words: &mut [u64] = if w <= 16 { &mut cur_inline[..w] } else { &mut cur_heap };
            let best_words: &mut [u64] = if w <= 16 { &mut best_inline[..w] } else { &mut best_heap };
            let mut write = 0usize;
            for read in 0..imgs.len() {
                let packed = imgs[read];
                unpack_img_u64(packed, fg.total_keys, &mut cur_img);
                apply_item(mode, fg, cur_img.as_slice(), item, cur_words);
                if write == 0 {
                    best_words.copy_from_slice(cur_words);
                    imgs[0] = packed;
                    write = 1;
                } else {
                    match cmp_words_mode(mode, item.plan, item.node, item.wide_bitset, cur_words, best_words) {
                        Ordering::Greater => {}
                        Ordering::Equal => {
                            imgs[write] = packed;
                            write += 1;
                        }
                        Ordering::Less => {
                            best_words.copy_from_slice(cur_words);
                            imgs[0] = packed;
                            write = 1;
                        }
                    }
                }
            }
            imgs.truncate(write);
            scratch.recycle_words(cur_heap);
            scratch.recycle_words(best_heap);
        }
    }
}

/// Allocation-free candidate minimization for a `Shape::Ref` leaf in
/// `WordOrder::Tlc`: compares candidate permutations on the pinned `Store`
/// without freezing permuted images or thawing into heap `Value`s.
fn minimize_ref_candidates_tlc(
    fg: &FactorGroupSpec,
    mut candidates: Vec<Partition>,
    item: WorkItem<'_>,
    store: &StoreRef,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let h = item.raw[0];
    let pin = store.pin();
    let is_moved = |a: tlx_value::SymAtom| fg.lookup(a).is_some();
    if !handle_orbit_facts_pin(&pin, item.group_id, h, &is_moved).has_moved {
        return RefineResult::from_cands(candidates, scratch);
    }
    let allow_compact = fg.total_keys <= INLINE_KEYS;
    let mut best_img: Option<ImgBuf> = None;
    let mut best = CandStorage::Empty;
    let mut cur_img = ImgBuf::default();
    for part in candidates.drain(..) {
        let refined = if !has_unpinned_words(fg, item.plan, item.raw, &part) {
            RefineResult::One(part)
        } else {
            branch_single_word(fg, part, item, WordOrder::Tlc, scratch)
        };
        if !refined.fill_first_img(fg, &mut cur_img) {
            refined.recycle(scratch);
            continue;
        }
        match &mut best_img {
            None => {
                best_img = Some(cur_img.clone());
                best.reset_with_result(fg, refined, allow_compact, scratch);
            }
            Some(bimg) => {
                let ord =
                    cmp_tlc_permuted_pin(&pin, h, &FactorAtomMap::new(fg, cur_img.as_slice()), h, &FactorAtomMap::new(fg, bimg.as_slice()))
                        .expect("orbit_cmp_safe_pin guarantees total cmp_tlc");
                match ord {
                    Ordering::Greater => refined.recycle(scratch),
                    Ordering::Equal => best.extend_with_result(fg, refined, allow_compact, scratch),
                    Ordering::Less => {
                        bimg.clone_from(&cur_img);
                        best.reset_with_result(fg, refined, allow_compact, scratch);
                    }
                }
            }
        }
    }
    scratch.recycle_cands(candidates);
    best.finish(fg, scratch)
}

/// Fast zero-allocation comparison when every candidate partition is already
/// complete (`is_complete()`): no refinement or branching is needed, and
/// direct-factor `Fcn` variables compare slot-by-slot so losers are pruned on
/// the first differing slot without permuting the rest of a wide function.
fn minimize_complete_candidates(
    fg: &FactorGroupSpec,
    mut candidates: Vec<Partition>,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    if candidates.len() <= 1 || item.plan.is_identity() {
        return RefineResult::from_cands(candidates, scratch);
    }
    if mode == WordOrder::Tlc {
        if let FactorPlan::Ref(store, _) = item.plan {
            return minimize_ref_candidates_tlc(fg, candidates, item, store, scratch);
        }
    }
    if let FactorPlan::Fcn { dom: DomMap::DirectFactor { factor, len }, slot: SlotLayout::Words(rw), range, .. } = item.plan {
        let g = *factor as usize;
        let off = fg.factors[g].offset;
        let n = *len;
        let rw = *rw;
        let range_node = item.node.range_node().expect("fcn range node");
        let range_wide = item.wide_bitset && range.has_wide_bitset();
        let mut cands = candidates;
        let mut cur_img = ImgBuf::default();
        let mut cur_slot = std::mem::take(&mut scratch.cand_cur);
        let mut best_slot = std::mem::take(&mut scratch.cand_best);
        cur_slot.resize(rw, 0);
        best_slot.resize(rw, 0);
        for target_t in 0..n as u16 {
            if cands.len() <= 1 {
                break;
            }
            let mut next_best = scratch.take_cands();
            for part in cands.drain(..) {
                let dom = part.dom();
                let tgt = part.tgt();
                let pos = (0..n).find(|&p| tgt[off + p] == target_t).expect("target slot");
                let k = dom[off + pos] as usize;
                let o = k * rw;
                let sub = WorkItem {
                    plan: range,
                    node: range_node,
                    raw: &item.raw[o..o + rw],
                    canon: &item.canon[o..o + rw],
                    wide_bitset: range_wide,
                    group_id: item.group_id,
                    coset: item.coset,
                };
                if range.is_identity() {
                    cur_slot.copy_from_slice(sub.canon);
                } else {
                    part.fill_img_buf(fg, &mut cur_img);
                    apply_item(mode, fg, cur_img.as_slice(), sub, &mut cur_slot);
                }
                if next_best.is_empty() {
                    best_slot.copy_from_slice(&cur_slot);
                    next_best.push(part);
                } else {
                    match cmp_words_mode(mode, range, range_node, range_wide, &cur_slot, &best_slot) {
                        Ordering::Greater => {}
                        Ordering::Equal => next_best.push(part),
                        Ordering::Less => {
                            best_slot.copy_from_slice(&cur_slot);
                            next_best.clear();
                            next_best.push(part);
                        }
                    }
                }
            }
            scratch.recycle_cands(cands);
            cands = next_best;
        }
        scratch.cand_cur = cur_slot;
        scratch.cand_best = best_slot;
        return RefineResult::from_cands(cands, scratch);
    }

    let w = item.plan.words();
    let mut cur_img = ImgBuf::default();
    let mut cur_words = std::mem::take(&mut scratch.cand_cur);
    let mut best_words = std::mem::take(&mut scratch.cand_best);
    cur_words.resize(w, 0);
    best_words.resize(w, 0);
    let allow_compact = fg.total_keys <= INLINE_KEYS;
    let mut best = CandStorage::Empty;
    for part in candidates.drain(..) {
        part.fill_img_buf(fg, &mut cur_img);
        apply_item(mode, fg, cur_img.as_slice(), item, &mut cur_words);
        if best.is_empty() {
            best_words.copy_from_slice(&cur_words);
            best.reset_with(fg, part, allow_compact, scratch);
        } else {
            match cmp_words_mode(mode, item.plan, item.node, item.wide_bitset, &cur_words, &best_words) {
                Ordering::Greater => {}
                Ordering::Equal => best.push(fg, part, allow_compact, scratch),
                Ordering::Less => {
                    best_words.copy_from_slice(&cur_words);
                    best.reset_with(fg, part, allow_compact, scratch);
                }
            }
        }
    }
    scratch.recycle_cands(candidates);
    scratch.cand_cur = cur_words;
    scratch.cand_best = best_words;
    best.finish(fg, scratch)
}

/// Refine and prune a set of tied candidate partitions on `pending_item`.
pub(super) fn minimize_across_candidates(
    fg: &FactorGroupSpec,
    mut candidates: Vec<Partition>,
    pending_item: PendingItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let allow_compact = fg.total_keys <= INLINE_KEYS;
    match pending_item {
        PendingItem::PackedAtom { table, raw_code } => {
            let mut best_val = u64::MAX;
            let mut best = CandStorage::Empty;
            for mut part in candidates.drain(..) {
                if let Some((g, k)) = table.code_to_key[raw_code as usize] {
                    part.pin_smallest(fg, g as usize, k as usize);
                }
                let val = map_scalar_part(fg, table, &part, raw_code);
                match val.cmp(&best_val) {
                    Ordering::Greater => {}
                    Ordering::Equal => best.push(fg, part, allow_compact, scratch),
                    Ordering::Less => {
                        best_val = val;
                        best.reset_with(fg, part, allow_compact, scratch);
                    }
                }
            }
            scratch.recycle_cands(candidates);
            best.finish(fg, scratch)
        }
        PendingItem::PackedSub { plan, node, raw_word, group_id } => {
            let w = [raw_word];
            let sub = WorkItem { plan, node, raw: &w, canon: &w, wide_bitset: false, group_id, coset: None };
            minimize_across_candidates(fg, candidates, PendingItem::Word(sub), mode, scratch)
        }
        PendingItem::Word(item) => {
            if item.plan.is_identity() {
                return RefineResult::from_cands(candidates, scratch);
            }
            if matches!(
                item.plan,
                FactorPlan::Sorted { .. } | FactorPlan::Seq { .. } | FactorPlan::SeqBits { .. } | FactorPlan::SortedMap { .. }
            ) && item.raw[0] == 0
            {
                return RefineResult::from_cands(candidates, scratch);
            }
            if mode == WordOrder::Tlc {
                if let FactorPlan::Ref(store, _) = item.plan {
                    return minimize_ref_candidates_tlc(fg, candidates, item, store, scratch);
                }
            }
            let decompose_for_ref = mode == WordOrder::Tlc && item.node.has_ref();
            if !decompose_for_ref && candidates.iter().all(Partition::is_complete) {
                return minimize_complete_candidates(fg, candidates, item, mode, scratch);
            }
            // Decompose fixed-order composites field-by-field to prune losers early
            // (and peel `Ref`-bearing `Record`/`Tuple` down to leaf `FactorPlan::Ref`).
            match item.plan {
                FactorPlan::Product { fields, .. } => {
                    return advance_ordered_children(fg, RefineResult::Many(candidates), product_children(fields, item), mode, scratch);
                }
                FactorPlan::Union { arms, .. } => {
                    return minimize_across_candidates(fg, candidates, PendingItem::Word(union_child(arms, item)), mode, scratch);
                }
                FactorPlan::Seq { elem, elem_words, .. } => {
                    return advance_ordered_children(
                        fg,
                        RefineResult::Many(candidates),
                        seq_children(elem, *elem_words, item),
                        mode,
                        scratch,
                    );
                }
                FactorPlan::Fcn { dom: DomMap::Fixed(len), slot: SlotLayout::Words(rw), range, .. } => {
                    if range.is_identity() {
                        return RefineResult::from_cands(candidates, scratch);
                    }
                    if let Some(range_node) = item.node.range_node() {
                        let range_wide = item.wide_bitset && range.has_wide_bitset();
                        let children = (0..*len).map(|i| {
                            let o = i * *rw;
                            PendingItem::Word(WorkItem {
                                plan: range,
                                node: range_node,
                                raw: &item.raw[o..o + *rw],
                                canon: &item.canon[o..o + *rw],
                                wide_bitset: range_wide,
                                group_id: item.group_id,
                                coset: item.coset,
                            })
                        });
                        return advance_ordered_children(fg, RefineResult::Many(candidates), children, mode, scratch);
                    }
                }
                _ => {}
            }
            if candidates.iter().all(Partition::is_complete) {
                return minimize_complete_candidates(fg, candidates, item, mode, scratch);
            }

            let w = item.plan.words();
            let mut best = CandStorage::Empty;
            let mut cur_img = ImgBuf::default();
            let mut cur_inline = [0u64; 16];
            let mut best_inline = [0u64; 16];
            let mut cur_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
            let mut best_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
            let cur_words: &mut [u64] = if w <= 16 { &mut cur_inline[..w] } else { &mut cur_heap };
            let best_words: &mut [u64] = if w <= 16 { &mut best_inline[..w] } else { &mut best_heap };

            for part in candidates.drain(..) {
                let refined = refine_item(fg, part, item, mode, scratch);
                if !refined.fill_first_img(fg, &mut cur_img) {
                    refined.recycle(scratch);
                    continue;
                }
                apply_item(mode, fg, cur_img.as_slice(), item, cur_words);
                if best.is_empty() {
                    best_words.copy_from_slice(cur_words);
                    best.reset_with_result(fg, refined, allow_compact, scratch);
                } else {
                    match cmp_words_mode(mode, item.plan, item.node, item.wide_bitset, cur_words, best_words) {
                        Ordering::Greater => refined.recycle(scratch),
                        Ordering::Equal => best.extend_with_result(fg, refined, allow_compact, scratch),
                        Ordering::Less => {
                            best_words.copy_from_slice(cur_words);
                            best.reset_with_result(fg, refined, allow_compact, scratch);
                        }
                    }
                }
            }
            scratch.recycle_cands(candidates);
            scratch.recycle_words(cur_heap);
            scratch.recycle_words(best_heap);
            best.finish(fg, scratch)
        }
    }
}

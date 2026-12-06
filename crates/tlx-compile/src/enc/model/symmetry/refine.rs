//! Deterministic partition refinement (Rules 1-3) and tied-candidate
//! minimization for `SYMMETRY` on encoded states.

use std::cmp::Ordering;

use tlx_base::partition::{unpack_img_u64, ImgBuf, Partition, INLINE_KEYS};
use tlx_layout::pack::{FieldLoc, SlotLayout};
use tlx_layout::permute::{AtomTable, DomMap, FactorGroupSpec, FactorPlan};
use tlx_layout::store::{cmp_tlc_permuted_pin, handle_orbit_facts_pin, FactorAtomMap, StoreRef};

use super::branch::branch_single_word;
use super::order::{apply_item, cmp_words_mode, has_unpinned_other_factor_words, has_unpinned_words, map_scalar_part, WordOrder, WorkItem};
use super::scratch::{CandStorage, FactorScratch, PendingItem, RefineResult};

// ---------------------------------------------------------------------------
// Deterministic refinement (Rules 1-3)
// ---------------------------------------------------------------------------

fn product_children<'a>(fields: &'a [(FieldLoc, FactorPlan)], item: WorkItem<'a>) -> impl Iterator<Item = PendingItem<'a>> {
    fields.iter().enumerate().filter_map(move |(idx, (loc, fp))| {
        if fp.is_identity() {
            return None;
        }
        match *loc {
            FieldLoc::Bits(pos) => match fp {
                FactorPlan::Atom(table) => Some(PendingItem::PackedAtom { table, raw_code: pos.extract(item.raw) }),
                _ => {
                    let child_node = item.node.product_child(idx).expect("product child node");
                    Some(PendingItem::PackedSub { plan: fp, node: child_node, raw_word: pos.extract(item.raw), group_id: item.group_id })
                }
            },
            FieldLoc::Words(o) => {
                let w = fp.words();
                let child_node = item.node.product_child(idx).expect("product child node");
                Some(PendingItem::Word(WorkItem {
                    plan: fp,
                    node: child_node,
                    raw: &item.raw[o..o + w],
                    canon: &item.canon[o..o + w],
                    wide_bitset: item.wide_bitset && fp.has_wide_bitset(),
                    group_id: item.group_id,
                }))
            }
        }
    })
}

fn seq_children<'a>(elem: &'a FactorPlan, elem_words: usize, item: WorkItem<'a>) -> impl Iterator<Item = PendingItem<'a>> {
    let len = item.raw[0] as usize;
    let elem_node = item.node.seq_elem().expect("seq elem node");
    let elem_wide = item.wide_bitset && elem.has_wide_bitset();
    (0..len).map(move |i| {
        let o = 1 + i * elem_words;
        PendingItem::Word(WorkItem {
            plan: elem,
            node: elem_node,
            raw: &item.raw[o..o + elem_words],
            canon: &item.canon[o..o + elem_words],
            wide_bitset: elem_wide,
            group_id: item.group_id,
        })
    })
}

#[inline]
fn union_child<'a>(arms: &'a [FactorPlan], item: WorkItem<'a>) -> WorkItem<'a> {
    let idx = item.raw[0] as usize;
    let arm = &arms[idx];
    let arm_node = item.node.union_arm(idx).expect("union arm node");
    let w = arm.words();
    WorkItem {
        plan: arm,
        node: arm_node,
        raw: &item.raw[1..1 + w],
        canon: &item.canon[1..1 + w],
        wide_bitset: item.wide_bitset && arm.has_wide_bitset(),
        group_id: item.group_id,
    }
}

/// Advance an active [`RefineResult`] across an ordered sequence of child
/// [`PendingItem`]s, staying on a single stack `Partition` while deterministic,
/// filtering packed complete images in place, and transitioning to
/// `minimize_across_candidates` if any child branches.
fn advance_ordered_children<'a>(
    fg: &FactorGroupSpec,
    mut cur: RefineResult,
    children: impl Iterator<Item = PendingItem<'a>>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    for child in children {
        cur = match cur {
            RefineResult::One(p) if p.is_complete() => return RefineResult::One(p),
            RefineResult::One(mut p) => match child {
                PendingItem::PackedAtom { table, raw_code } => {
                    if let Some((g, k)) = table.code_to_key[raw_code as usize] {
                        p.pin_smallest(fg, g as usize, k as usize);
                    }
                    RefineResult::One(p)
                }
                PendingItem::PackedSub { plan, node, raw_word, group_id } => {
                    let w = [raw_word];
                    let sub = WorkItem { plan, node, raw: &w, canon: &w, wide_bitset: false, group_id };
                    refine_item(fg, p, sub, mode, scratch)
                }
                PendingItem::Word(sub) => refine_item(fg, p, sub, mode, scratch),
            },
            RefineResult::Many(cs) => {
                if cs.is_empty() || (cs.len() == 1 && cs[0].is_complete()) {
                    return RefineResult::from_cands(cs, scratch);
                }
                minimize_across_candidates(fg, cs, child, mode, scratch)
            }
            RefineResult::Complete(mut imgs) => {
                if imgs.len() <= 1 {
                    return RefineResult::from_complete_imgs(fg, imgs, scratch);
                }
                filter_complete_imgs_in_place(fg, &mut imgs, child, mode, scratch);
                RefineResult::from_complete_imgs(fg, imgs, scratch)
            }
        };
    }
    cur
}

#[inline]
fn refine_ordered_children<'a>(
    fg: &FactorGroupSpec,
    part: Partition,
    children: impl Iterator<Item = PendingItem<'a>>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    advance_ordered_children(fg, RefineResult::One(part), children, mode, scratch)
}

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
            let sub = WorkItem { plan, node, raw: &w, canon: &w, wide_bitset: false, group_id };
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

#[allow(clippy::too_many_arguments)]
#[inline]
fn split_one_factor_bitset(
    fg: &FactorGroupSpec,
    part: &mut Partition,
    table: &AtomTable,
    raw: &[u64],
    g: usize,
    factor_mask_1w: Option<u64>,
    sort: &mut Vec<u16>,
) {
    if let Some(factor_mask) = factor_mask_1w {
        let word = raw[0];
        let masked = word & factor_mask;
        if masked == 0 || masked == factor_mask || part.factor_is_discrete(fg, g) {
            return;
        }
        if table.direct_factor == Some(g as u16) {
            part.split_by_pred(fg, g, |k| (word >> k) & 1 != 0, sort);
        } else {
            let off = fg.factors[g].offset;
            part.split_by_pred(
                fg,
                g,
                |k| {
                    let code = table.key_to_code[off + k] as usize;
                    (word >> code) & 1 != 0
                },
                sort,
            );
        }
        return;
    }
    if part.factor_is_discrete(fg, g) {
        return;
    }
    if table.direct_factor == Some(g as u16) {
        part.split_by_pred(fg, g, |k| (raw[k / 64] >> (k % 64)) & 1 != 0, sort);
    } else {
        let off = fg.factors[g].offset;
        part.split_by_pred(
            fg,
            g,
            |k| {
                let code = table.key_to_code[off + k] as usize;
                (raw[code / 64] >> (code % 64)) & 1 != 0
            },
            sort,
        );
    }
}

/// Split every active factor of an atom bitset on `part`.
///
/// Returns `true` iff a coupled ring spans multiple active factors with
/// interleaved atom-code ranges so the caller must finish refinement via
/// whole-bitset branching (`branch_single_word`). When coupled active factors
/// occupy disjoint, monotonically ordered code intervals, splits them in exact
/// dominance order (descending code order for `WordOrder::Orbit`, ascending for
/// `WordOrder::Tlc`) and returns `false`.
#[inline]
fn split_atom_bitset(
    fg: &FactorGroupSpec,
    part: &mut Partition,
    table: &AtomTable,
    words: usize,
    raw: &[u64],
    mode: WordOrder,
    sort: &mut Vec<u16>,
) -> bool {
    if words == 1 && raw[0] == 0 {
        return false;
    }
    if !part.factors_share_coupled_ring(fg, &table.active_factors) {
        if words == 1 {
            debug_assert_eq!(table.factor_masks_1w.len(), table.active_factors.len());
            for &(g, factor_mask) in table.factor_masks_1w.iter() {
                split_one_factor_bitset(fg, part, table, raw, g as usize, Some(factor_mask), sort);
            }
        } else {
            for &g in table.active_factors.iter() {
                split_one_factor_bitset(fg, part, table, raw, g as usize, None, sort);
            }
        }
        return false;
    }

    let nf = table.active_factors.len();
    let mut info_inline = [(0usize, 0u64, 0u64, true, None::<u64>); INLINE_KEYS];
    let mut info_heap = if nf > INLINE_KEYS { Vec::with_capacity(nf) } else { Vec::new() };
    for (idx, &g_u16) in table.active_factors.iter().enumerate() {
        let g = g_u16 as usize;
        let off = fg.factors[g].offset;
        let len = fg.factors[g].keys.len();
        let mut min_c = u64::MAX;
        let mut max_c = 0u64;
        let mut mono = true;
        let mut prev = 0u64;
        for k in 0..len {
            let c = table.key_to_code[off + k];
            if k > 0 && c <= prev {
                mono = false;
            }
            prev = c;
            min_c = min_c.min(c);
            max_c = max_c.max(c);
        }
        let mask_1w = (words == 1).then(|| table.factor_masks_1w[idx].1);
        let entry = (g, min_c, max_c, mono, mask_1w);
        if nf <= INLINE_KEYS {
            info_inline[idx] = entry;
        } else {
            info_heap.push(entry);
        }
    }
    let infos: &mut [(usize, u64, u64, bool, Option<u64>)] = if nf <= INLINE_KEYS { &mut info_inline[..nf] } else { &mut info_heap };

    let mut interleaved_couple = false;
    'outer: for i in 0..infos.len() {
        for j in (i + 1)..infos.len() {
            let (gi, min_i, max_i, mono_i, _) = infos[i];
            let (gj, min_j, max_j, mono_j, _) = infos[j];
            if part.factors_share_coupled_ring(fg, &[gi as u16, gj as u16]) {
                let overlap = min_i <= max_j && min_j <= max_i;
                if overlap || !mono_i || !mono_j {
                    interleaved_couple = true;
                    break 'outer;
                }
            }
        }
    }

    if !interleaved_couple {
        infos.sort_unstable_by(|a, b| match mode {
            WordOrder::Orbit => b.1.cmp(&a.1),
            WordOrder::Tlc => a.1.cmp(&b.1),
        });
        for &(g, _, _, _, mask_1w) in infos.iter() {
            split_one_factor_bitset(fg, part, table, raw, g, mask_1w, sort);
        }
        return false;
    }

    for i in 0..infos.len() {
        let (gi, _, _, _, mask_1w) = infos[i];
        let coupled_with_other =
            infos.iter().enumerate().any(|(j, &(gj, _, _, _, _))| j != i && part.factors_share_coupled_ring(fg, &[gi as u16, gj as u16]));
        if !coupled_with_other {
            split_one_factor_bitset(fg, part, table, raw, gi, mask_1w, sort);
        }
    }
    true
}

pub(super) fn refine_item(
    fg: &FactorGroupSpec,
    mut part: Partition,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    if part.is_complete() || item.plan.is_identity() {
        return RefineResult::One(part);
    }
    match item.plan {
        FactorPlan::Copy(_) => RefineResult::One(part),
        FactorPlan::Atom(table) => {
            if let Some((g, k)) = table.code_to_key[item.raw[0] as usize] {
                part.pin_smallest(fg, g as usize, k as usize);
            }
            RefineResult::One(part)
        }
        FactorPlan::BitsetAtom { table, words } => {
            if split_atom_bitset(fg, &mut part, table, *words, item.raw, mode, &mut scratch.sort)
                && has_unpinned_words(fg, item.plan, item.raw, &part)
            {
                branch_single_word(fg, part, item, mode, scratch)
            } else {
                RefineResult::One(part)
            }
        }
        FactorPlan::Product { fields, .. } => refine_ordered_children(fg, part, product_children(fields, item), mode, scratch),
        FactorPlan::SeqBits { bits, elem, .. } => {
            let len = item.raw[0] as usize;
            if let FactorPlan::Atom(table) = elem.as_ref() {
                for i in 0..len {
                    if part.is_complete() {
                        break;
                    }
                    let c = SlotLayout::extract(*bits, &item.raw[1..], i) as usize;
                    if let Some((g, k)) = table.code_to_key[c] {
                        part.pin_smallest(fg, g as usize, k as usize);
                    }
                }
                RefineResult::One(part)
            } else {
                let elem_node = item.node.seq_elem().expect("seq elem node");
                let children = (0..len).map(|i| PendingItem::PackedSub {
                    plan: elem,
                    node: elem_node,
                    raw_word: SlotLayout::extract(*bits, &item.raw[1..], i),
                    group_id: item.group_id,
                });
                refine_ordered_children(fg, part, children, mode, scratch)
            }
        }
        FactorPlan::Seq { elem, elem_words, .. } => refine_ordered_children(fg, part, seq_children(elem, *elem_words, item), mode, scratch),
        FactorPlan::Union { arms, .. } => refine_item(fg, part, union_child(arms, item), mode, scratch),
        FactorPlan::Fcn { dom, slot, range, .. } => match dom {
            DomMap::Fixed(len) => refine_fixed_slots(fg, part, *len, *slot, range, item, mode, scratch),
            DomMap::DirectFactor { factor, len } => {
                refine_keyed_slots(fg, part, *factor as usize, *len, None, *slot, range, item, mode, scratch)
            }
            DomMap::AtomDom(_) | DomMap::Ranked { .. } | DomMap::ValueDom(..) => {
                if !has_unpinned_words(fg, item.plan, item.raw, &part) {
                    RefineResult::One(part)
                } else {
                    branch_single_word(fg, part, item, mode, scratch)
                }
            }
        },
        FactorPlan::Map { key, dims, range, .. } => {
            let bw = dims.bitset_words;
            if item.raw[..bw].iter().all(|&w| w == 0) {
                return RefineResult::One(part);
            }
            if key.is_identity() {
                return refine_fixed_map_slots(fg, part, *dims, range, item, mode, scratch);
            }
            if let Some(table) = key.atom_table() {
                let needs_branch = split_atom_bitset(fg, &mut part, table, bw, item.raw, mode, &mut scratch.sort);
                if !needs_branch {
                    if let Some(g) = table.direct_factor {
                        let g = g as usize;
                        let n = fg.factors[g].keys.len();
                        return refine_keyed_slots(fg, part, g, n, Some(bw), dims.slot, range, item, mode, scratch);
                    }
                }
            }
            if !has_unpinned_words(fg, item.plan, item.raw, &part) {
                RefineResult::One(part)
            } else {
                branch_single_word(fg, part, item, mode, scratch)
            }
        }
        FactorPlan::SortedMap { .. } => {
            if item.raw[0] == 0 || !has_unpinned_words(fg, item.plan, item.raw, &part) {
                RefineResult::One(part)
            } else {
                branch_single_word(fg, part, item, mode, scratch)
            }
        }
        FactorPlan::BitsetRank { .. } | FactorPlan::Sorted { .. } | FactorPlan::Dyn(_) | FactorPlan::Ref(_, _) => {
            if !has_unpinned_words(fg, item.plan, item.raw, &part) {
                RefineResult::One(part)
            } else {
                branch_single_word(fg, part, item, mode, scratch)
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn refine_fixed_slots(
    fg: &FactorGroupSpec,
    mut part: Partition,
    len: usize,
    slot: SlotLayout,
    range: &FactorPlan,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    if range.is_identity() {
        return RefineResult::One(part);
    }
    match slot {
        SlotLayout::Bits(_) | SlotLayout::SubWord { .. } => {
            if let FactorPlan::Atom(table) = range {
                for i in 0..len {
                    if part.is_complete() {
                        break;
                    }
                    let c = slot.extract_at(item.raw, i) as usize;
                    if let Some((g, k)) = table.code_to_key[c] {
                        part.pin_smallest(fg, g as usize, k as usize);
                    }
                }
                RefineResult::One(part)
            } else {
                let range_node = item.node.range_node().expect("fcn range node");
                let children = (0..len).map(|i| PendingItem::PackedSub {
                    plan: range,
                    node: range_node,
                    raw_word: slot.extract_at(item.raw, i),
                    group_id: item.group_id,
                });
                refine_ordered_children(fg, part, children, mode, scratch)
            }
        }
        SlotLayout::Words(rw) => {
            let range_node = item.node.range_node().expect("fcn range node");
            let range_wide = item.wide_bitset && range.has_wide_bitset();
            let children = (0..len).map(|i| {
                let o = i * rw;
                PendingItem::Word(WorkItem {
                    plan: range,
                    node: range_node,
                    raw: &item.raw[o..o + rw],
                    canon: &item.canon[o..o + rw],
                    wide_bitset: range_wide,
                    group_id: item.group_id,
                })
            });
            refine_ordered_children(fg, part, children, mode, scratch)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn refine_fixed_map_slots(
    fg: &FactorGroupSpec,
    mut part: Partition,
    dims: tlx_layout::layout::MapDims,
    range: &FactorPlan,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    if range.is_identity() {
        return RefineResult::One(part);
    }
    let bw = dims.bitset_words;
    match dims.slot {
        SlotLayout::Bits(_) | SlotLayout::SubWord { .. } => {
            if let FactorPlan::Atom(table) = range {
                for r in crate::exec::words::bit_ranks(&item.raw[..bw]) {
                    if part.is_complete() {
                        return RefineResult::One(part);
                    }
                    let c = dims.slot.extract_at(&item.raw[bw..], r) as usize;
                    if let Some((g, k)) = table.code_to_key[c] {
                        part.pin_smallest(fg, g as usize, k as usize);
                    }
                }
                RefineResult::One(part)
            } else {
                let range_node = item.node.range_node().expect("map range node");
                let children = crate::exec::words::bit_ranks(&item.raw[..bw]).map(|r| PendingItem::PackedSub {
                    plan: range,
                    node: range_node,
                    raw_word: dims.slot.extract_at(&item.raw[bw..], r),
                    group_id: item.group_id,
                });
                refine_ordered_children(fg, part, children, mode, scratch)
            }
        }
        SlotLayout::Words(rw) => {
            let range_node = item.node.range_node().expect("map range node");
            let range_wide = item.wide_bitset && range.has_wide_bitset();
            let children = crate::exec::words::bit_ranks(&item.raw[..bw]).map(|r| {
                let o = bw + r * rw;
                PendingItem::Word(WorkItem {
                    plan: range,
                    node: range_node,
                    raw: &item.raw[o..o + rw],
                    canon: &item.canon[o..o + rw],
                    wide_bitset: range_wide,
                    group_id: item.group_id,
                })
            });
            refine_ordered_children(fg, part, children, mode, scratch)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn refine_keyed_slots(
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

    if range.is_identity() {
        match slot {
            SlotLayout::Bits(_) | SlotLayout::SubWord { .. } => {
                let range_node = item.node.range_node().expect("range node");
                if mode == WordOrder::Orbit || range_node.is_raw_word_order() {
                    part.refine_by_cmp(
                        fg,
                        g,
                        is_present,
                        |k1, k2| slot.extract_at(payload_canon, k1 as usize).cmp(&slot.extract_at(payload_canon, k2 as usize)),
                        &mut scratch.sort,
                    );
                } else {
                    part.refine_by_cmp(
                        fg,
                        g,
                        is_present,
                        |k1, k2| {
                            let w1 = [slot.extract_at(payload_canon, k1 as usize)];
                            let w2 = [slot.extract_at(payload_canon, k2 as usize)];
                            cmp_words_mode(mode, range, range_node, false, &w1, &w2)
                        },
                        &mut scratch.sort,
                    );
                }
            }
            SlotLayout::Words(rw) => {
                let range_node = item.node.range_node().expect("range node");
                let range_wide = item.wide_bitset && range.has_wide_bitset();
                part.refine_by_cmp(
                    fg,
                    g,
                    is_present,
                    |k1, k2| {
                        let o1 = k1 as usize * rw;
                        let o2 = k2 as usize * rw;
                        cmp_words_mode(mode, range, range_node, range_wide, &payload_canon[o1..o1 + rw], &payload_canon[o2..o2 + rw])
                    },
                    &mut scratch.sort,
                );
            }
        }
        return RefineResult::One(part);
    }

    let off = fg.factors[g].offset;
    let all_dom_pinned = {
        let dom = part.dom();
        let blo = part.block_lo();
        let bhi = part.block_hi();
        (0..n).all(|pos| !is_present(dom[off + pos] as usize) || bhi[off + pos] - blo[off + pos] == 1)
    };

    // Check if any present slot payload contains an unpinned atom.
    let payloads_have_unpinned = match slot {
        SlotLayout::Bits(_) | SlotLayout::SubWord { .. } => match range {
            FactorPlan::Atom(table) => (0..n).any(|k| {
                is_present(k)
                    && table.code_to_key[slot.extract_at(payload_raw, k) as usize]
                        .is_some_and(|(cg, ck)| !part.is_pinned(fg, cg as usize, ck as usize))
            }),
            _ => (0..n).any(|k| is_present(k) && has_unpinned_words(fg, range, &[slot.extract_at(payload_raw, k)], &part)),
        },
        SlotLayout::Words(rw) => (0..n).any(|k| is_present(k) && has_unpinned_words(fg, range, &payload_raw[k * rw..(k + 1) * rw], &part)),
    };

    if !payloads_have_unpinned {
        if all_dom_pinned {
            return RefineResult::One(part);
        }
        part.fill_img_buf(fg, &mut scratch.img);
        let img = scratch.img.as_slice();
        match slot {
            SlotLayout::Bits(_) | SlotLayout::SubWord { .. } => {
                let range_node = item.node.range_node().expect("range node");
                if let FactorPlan::Atom(table) = range {
                    if mode == WordOrder::Orbit || range_node.is_raw_word_order() {
                        part.refine_by_cmp(
                            fg,
                            g,
                            is_present,
                            |k1, k2| {
                                let v1 = table.map_code(fg, img, slot.extract_at(payload_raw, k1 as usize));
                                let v2 = table.map_code(fg, img, slot.extract_at(payload_raw, k2 as usize));
                                v1.cmp(&v2)
                            },
                            &mut scratch.sort,
                        );
                        return RefineResult::One(part);
                    }
                }
                scratch.payload_buf.resize(n, 0);
                for k in 0..n {
                    if is_present(k) {
                        let raw_w = [slot.extract_at(payload_raw, k)];
                        let sub = WorkItem {
                            plan: range,
                            node: range_node,
                            raw: &raw_w,
                            canon: &raw_w,
                            wide_bitset: false,
                            group_id: item.group_id,
                        };
                        apply_item(mode, fg, img, sub, &mut scratch.payload_buf[k..k + 1]);
                    }
                }
                let pbuf = &scratch.payload_buf;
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
                            &pbuf[k1 as usize..k1 as usize + 1],
                            &pbuf[k2 as usize..k2 as usize + 1],
                        )
                    },
                    &mut scratch.sort,
                );
            }
            SlotLayout::Words(rw) => {
                let range_node = item.node.range_node().expect("range node");
                let range_wide = item.wide_bitset && range.has_wide_bitset();
                scratch.payload_buf.resize(n * rw, 0);
                for k in 0..n {
                    if is_present(k) {
                        let o = k * rw;
                        let sub = WorkItem {
                            plan: range,
                            node: range_node,
                            raw: &payload_raw[o..o + rw],
                            canon: &payload_canon[o..o + rw],
                            wide_bitset: range_wide,
                            group_id: item.group_id,
                        };
                        apply_item(mode, fg, img, sub, &mut scratch.payload_buf[o..o + rw]);
                    }
                }
                let pbuf = &scratch.payload_buf;
                part.refine_by_cmp(
                    fg,
                    g,
                    is_present,
                    |k1, k2| {
                        let o1 = k1 as usize * rw;
                        let o2 = k2 as usize * rw;
                        cmp_words_mode(mode, range, range_node, range_wide, &pbuf[o1..o1 + rw], &pbuf[o2..o2 + rw])
                    },
                    &mut scratch.sort,
                );
            }
        }
        return RefineResult::One(part);
    }

    // If every present domain key is already pinned to a singleton, refine
    // their payloads sequentially in ascending target-slot order.
    if all_dom_pinned {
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
            SlotLayout::Bits(_) | SlotLayout::SubWord { .. } => {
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
                let range_node = item.node.range_node().expect("range node");
                let children = ordered.iter().map(|&(_, k)| PendingItem::PackedSub {
                    plan: range,
                    node: range_node,
                    raw_word: slot.extract_at(payload_raw, k),
                    group_id: item.group_id,
                });
                return refine_ordered_children(fg, part, children, mode, scratch);
            }
            SlotLayout::Words(rw) => {
                let range_node = item.node.range_node().expect("range node");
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
                    })
                });
                return refine_ordered_children(fg, part, children, mode, scratch);
            }
        }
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
    // within factor `g`'s free blocks (and any coupled rings) fixes `item`
    // (e.g. `[k \in D |-> k]`, `[k \in D |-> [owner |-> k, ready |-> FALSE]]`,
    // or multi-factor `[k \in D |-> [owner |-> k, val |-> v2]]`), then factor
    // `g`'s free blocks cannot distinguish completions. Keep them unpinned
    // without materializing `|B|!` tied leaves, while still refining any other
    // unpinned factors on a temporary factor-`g`-pinned view if uncoupled.
    if !item.node.has_dyn_or_ref() {
        let w = item.plan.words();
        let mut swapped_inline = [0u64; 16];
        let mut swapped_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
        let swapped: &mut [u64] = if w <= 16 { &mut swapped_inline[..w] } else { &mut swapped_heap };
        let g_invariant = part.all_factor_block_swaps(fg, g, |swap_img| {
            apply_item(mode, fg, swap_img, item, swapped);
            cmp_words_mode(mode, item.plan, item.node, item.wide_bitset, swapped, item.canon) == Ordering::Equal
        });
        scratch.recycle_words(swapped_heap);
        if g_invariant {
            if !has_unpinned_other_factor_words(fg, item.plan, item.raw, &part, g) {
                return RefineResult::One(part);
            }
            let mut tmp = part.clone();
            tmp.pin_factor_rings_current(fg, g);
            return match refine_item(fg, tmp, item, mode, scratch) {
                RefineResult::One(mut p) => {
                    p.copy_factor_rings_from(fg, g, &part);
                    RefineResult::One(p)
                }
                RefineResult::Many(mut cs) => {
                    for p in &mut cs {
                        p.copy_factor_rings_from(fg, g, &part);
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
        }
    }

    branch_single_word(fg, part, item, mode, scratch)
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
            SlotLayout::Bits(_) | SlotLayout::SubWord { .. } => slot.extract_at(payload_raw, k) as usize,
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
            let sub = WorkItem { plan, node, raw: &w, canon: &w, wide_bitset: false, group_id };
            minimize_across_candidates(fg, candidates, PendingItem::Word(sub), mode, scratch)
        }
        PendingItem::Word(item) => {
            if item.plan.is_identity() {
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

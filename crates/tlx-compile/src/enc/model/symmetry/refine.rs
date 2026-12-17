//! Deterministic partition refinement (Rules 1-3) and tied-candidate
//! minimization for `SYMMETRY` on encoded states.

use std::cmp::Ordering;

use tlx_base::partition::{fill_identity_img, ImgBuf, Partition, INLINE_KEYS};
use tlx_layout::pack::{FieldLoc, SlotLayout};
use tlx_layout::permute::{AtomTable, DomMap, FactorGroupSpec, FactorPlan};

use super::branch::branch_single_word;
use super::candidates::{filter_complete_imgs_in_place, minimize_across_candidates};
use super::order::{
    apply_item, cmp_invariant_prefix, cmp_words_mode, has_unpinned_other_factor_words, has_unpinned_words, min_invariant_prefix_keys,
    WordOrder, WorkItem,
};
use super::scratch::{CandStorage, FactorScratch, PendingItem, RefineResult};

// ---------------------------------------------------------------------------
// Deterministic refinement (Rules 1-3)
// ---------------------------------------------------------------------------

pub(super) fn product_children<'a>(fields: &'a [(FieldLoc, FactorPlan)], item: WorkItem<'a>) -> impl Iterator<Item = PendingItem<'a>> {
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
                    coset: item.coset,
                }))
            }
        }
    })
}

pub(super) fn seq_children<'a>(elem: &'a FactorPlan, elem_words: usize, item: WorkItem<'a>) -> impl Iterator<Item = PendingItem<'a>> {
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
            coset: item.coset,
        })
    })
}

#[inline]
pub(super) fn union_child<'a>(arms: &'a [FactorPlan], item: WorkItem<'a>) -> WorkItem<'a> {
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
        coset: item.coset,
    }
}

/// Advance an active [`RefineResult`] across an ordered sequence of child
/// [`PendingItem`]s, staying on a single stack `Partition` while deterministic,
/// filtering packed complete images in place, and transitioning to
/// `minimize_across_candidates` if any child branches.
pub(super) fn advance_ordered_children<'a>(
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
                    let sub = WorkItem { plan, node, raw: &w, canon: &w, wide_bitset: false, group_id, coset: None };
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
            let elem_node = item.node.seq_elem().expect("seq elem node");
            refine_packed_entries(
                fg,
                part,
                elem,
                elem_node,
                item.group_id,
                (0..len).map(|i| SlotLayout::extract(*bits, &item.raw[1..], i)),
                mode,
                scratch,
            )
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
        FactorPlan::Sorted { elem, elem_words, .. } => refine_sorted_set(fg, part, elem, *elem_words, item, mode, scratch),
        FactorPlan::BitsetRank { .. } | FactorPlan::Dyn(_) | FactorPlan::Ref(_, _) => {
            if !has_unpinned_words(fg, item.plan, item.raw, &part) {
                RefineResult::One(part)
            } else {
                branch_single_word(fg, part, item, mode, scratch)
            }
        }
    }
}

/// Refine a sorted-array set (`FactorPlan::Sorted`) without brute-force branching
/// when empty, singleton, or led by elements with strictly unique invariant
/// prefixes in `WordOrder::Orbit`.
fn refine_sorted_set(
    fg: &FactorGroupSpec,
    part: Partition,
    elem: &FactorPlan,
    ew: usize,
    item: WorkItem<'_>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    let len = item.raw[0] as usize;
    if len == 0 || !has_unpinned_words(fg, item.plan, item.raw, &part) {
        return RefineResult::One(part);
    }
    let elem_node = item.node.set_elem().expect("set elem node");
    let elem_wide = item.wide_bitset && elem.has_wide_bitset();
    let elem_item = |i: usize| -> WorkItem<'_> {
        let o = 1 + i * ew;
        WorkItem {
            plan: elem,
            node: elem_node,
            raw: &item.raw[o..o + ew],
            canon: &item.canon[o..o + ew],
            wide_bitset: elem_wide,
            group_id: item.group_id,
            coset: item.coset,
        }
    };
    if len == 1 {
        return refine_item(fg, part, elem_item(0), mode, scratch);
    }
    if mode == WordOrder::Orbit && !item.wide_bitset && !item.node.has_dyn_or_ref() && len <= 16 {
        let mut idxs = [0usize; 16];
        for (i, slot) in idxs[..len].iter_mut().enumerate() {
            *slot = i;
        }
        idxs[..len].sort_unstable_by(|&a, &b| {
            let (oa, ob) = (1 + a * ew, 1 + b * ew);
            cmp_invariant_prefix(elem, &item.canon[oa..oa + ew], &item.canon[ob..ob + ew]).unwrap_or(Ordering::Equal)
        });
        let mut unique_prefix = 0usize;
        while unique_prefix < len {
            if unique_prefix + 1 == len {
                unique_prefix += 1;
                break;
            }
            let o1 = 1 + idxs[unique_prefix] * ew;
            let o2 = 1 + idxs[unique_prefix + 1] * ew;
            if cmp_invariant_prefix(elem, &item.canon[o1..o1 + ew], &item.canon[o2..o2 + ew]) == Some(Ordering::Less) {
                unique_prefix += 1;
            } else {
                break;
            }
        }
        if unique_prefix > 0 {
            let children = idxs[..unique_prefix].iter().map(|&i| PendingItem::Word(elem_item(i)));
            let res = refine_ordered_children(fg, part, children, mode, scratch);
            if unique_prefix == len {
                return res;
            }
            return match res {
                RefineResult::One(p) => {
                    if !has_unpinned_words(fg, item.plan, item.raw, &p) {
                        RefineResult::One(p)
                    } else {
                        branch_single_word(fg, p, item, mode, scratch)
                    }
                }
                RefineResult::Complete(mut imgs) => {
                    filter_complete_imgs_in_place(fg, &mut imgs, PendingItem::Word(item), mode, scratch);
                    RefineResult::Complete(imgs)
                }
                RefineResult::Many(mut parts) => {
                    let allow_compact = fg.total_keys <= INLINE_KEYS;
                    let w = item.plan.words();
                    let mut best_inline = [0u64; 16];
                    let mut best_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
                    let mut cand_inline = [0u64; 16];
                    let mut cand_heap = if w > 16 { scratch.take_words(w) } else { Vec::new() };
                    let best_w: &mut [u64] = if w <= 16 { &mut best_inline[..w] } else { &mut best_heap };
                    let cand_w: &mut [u64] = if w <= 16 { &mut cand_inline[..w] } else { &mut cand_heap };
                    let mut has_best = false;
                    let mut best = CandStorage::Empty;
                    for p in parts.drain(..) {
                        let sub = if !has_unpinned_words(fg, item.plan, item.raw, &p) {
                            RefineResult::One(p)
                        } else {
                            branch_single_word(fg, p, item, mode, scratch)
                        };
                        let mut img = ImgBuf::default();
                        if !sub.fill_first_img(fg, &mut img) {
                            sub.recycle(scratch);
                            continue;
                        }
                        apply_item(mode, fg, img.as_slice(), item, cand_w);
                        let ord = if !has_best {
                            Ordering::Less
                        } else {
                            cmp_words_mode(mode, item.plan, item.node, item.wide_bitset, cand_w, best_w)
                        };
                        match ord {
                            Ordering::Greater => sub.recycle(scratch),
                            Ordering::Equal => best.extend_with_result(fg, sub, allow_compact, scratch),
                            Ordering::Less => {
                                best_w.copy_from_slice(cand_w);
                                has_best = true;
                                best.recycle(scratch);
                                best.extend_with_result(fg, sub, allow_compact, scratch);
                            }
                        }
                    }
                    scratch.recycle_words(best_heap);
                    scratch.recycle_words(cand_heap);
                    scratch.recycle_cands(parts);
                    best.finish(fg, scratch)
                }
            };
        }
    }
    branch_single_word(fg, part, item, mode, scratch)
}

#[allow(clippy::too_many_arguments)]
fn refine_packed_entries(
    fg: &FactorGroupSpec,
    mut part: Partition,
    elem_plan: &FactorPlan,
    elem_node: &tlx_layout::LayoutNode,
    group_id: u64,
    raw_words: impl Iterator<Item = u64>,
    mode: WordOrder,
    scratch: &mut FactorScratch,
) -> RefineResult {
    if let FactorPlan::Atom(table) = elem_plan {
        for raw in raw_words {
            if part.is_complete() {
                break;
            }
            if let Some((g, k)) = table.code_to_key[raw as usize] {
                part.pin_smallest(fg, g as usize, k as usize);
            }
        }
        RefineResult::One(part)
    } else {
        let children = raw_words.map(|raw_word| PendingItem::PackedSub { plan: elem_plan, node: elem_node, raw_word, group_id });
        refine_ordered_children(fg, part, children, mode, scratch)
    }
}

#[allow(clippy::too_many_arguments)]
fn refine_fixed_slots(
    fg: &FactorGroupSpec,
    part: Partition,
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
    let range_node = item.node.range_node().expect("fcn range node");
    match slot {
        SlotLayout::Bits { .. } => {
            refine_packed_entries(fg, part, range, range_node, item.group_id, (0..len).map(|i| slot.extract_at(item.raw, i)), mode, scratch)
        }
        SlotLayout::Words(rw) => {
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
                    coset: item.coset,
                })
            });
            refine_ordered_children(fg, part, children, mode, scratch)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn refine_fixed_map_slots(
    fg: &FactorGroupSpec,
    part: Partition,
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
    let range_node = item.node.range_node().expect("map range node");
    match dims.slot {
        SlotLayout::Bits { .. } => refine_packed_entries(
            fg,
            part,
            range,
            range_node,
            item.group_id,
            crate::exec::words::bit_ranks(&item.raw[..bw]).map(|r| dims.slot.extract_at(&item.raw[bw..], r)),
            mode,
            scratch,
        ),
        SlotLayout::Words(rw) => {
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
                    coset: item.coset,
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
        let range_node = item.node.range_node().expect("range node");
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
                let range_wide = item.wide_bitset && range.has_wide_bitset();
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
        return RefineResult::One(part);
    }

    let off = fg.factors[g].offset;
    let all_dom_pinned = {
        let dom = part.dom();
        let blo = part.block_lo();
        let bhi = part.block_hi();
        (0..n).all(|pos| !is_present(dom[off + pos] as usize) || bhi[off + pos] - blo[off + pos] == 1)
    };

    // Check if any present slot payload contains an unpinned atom (for `Words`
    // with `n <= 64`, record a per-slot bitmask so prefix refinement and swap
    // checks skip already-pinned slots in O(1) without re-walking `FactorPlan`).
    let mut words_unpinned_mask = u64::MAX;
    let payloads_have_unpinned = match slot {
        SlotLayout::Bits { .. } => match range {
            FactorPlan::Atom(table) => (0..n).any(|k| {
                is_present(k)
                    && table.code_to_key[slot.extract_at(payload_raw, k) as usize]
                        .is_some_and(|(cg, ck)| !part.is_pinned(fg, cg as usize, ck as usize))
            }),
            _ => (0..n).any(|k| is_present(k) && has_unpinned_words(fg, range, &[slot.extract_at(payload_raw, k)], &part)),
        },
        SlotLayout::Words(rw) if n <= 64 => {
            let mut mask = 0u64;
            for k in 0..n {
                if is_present(k) && has_unpinned_words(fg, range, &payload_raw[k * rw..(k + 1) * rw], &part) {
                    mask |= 1u64 << k;
                }
            }
            words_unpinned_mask = mask;
            mask != 0
        }
        SlotLayout::Words(rw) => (0..n).any(|k| is_present(k) && has_unpinned_words(fg, range, &payload_raw[k * rw..(k + 1) * rw], &part)),
    };

    if !payloads_have_unpinned {
        if all_dom_pinned {
            return RefineResult::One(part);
        }
        let range_node = item.node.range_node().expect("range node");
        // Every moved atom occurring in `payload_raw` is already pinned; if
        // every pinned key maps to itself (`dom == tgt`), `apply_item` is a
        // no-op and `payload_canon` can be compared directly.
        let pinned_is_id = {
            let dom = part.dom();
            let tgt = part.tgt();
            let blo = part.block_lo();
            let bhi = part.block_hi();
            (0..fg.total_keys).all(|idx| bhi[idx] - blo[idx] > 1 || dom[idx] == tgt[idx])
        };
        if pinned_is_id && !item.node.has_dyn_or_ref() {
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
                    let range_wide = item.wide_bitset && range.has_wide_bitset();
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
            return RefineResult::One(part);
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
            return RefineResult::One(part);
        }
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
        return RefineResult::One(part);
    }

    // Permutation-invariant raw-word prefix pre-split (`WordOrder::Orbit` only):
    // walk target slots in ascending order while all earlier slots contain zero
    // unpinned atoms, splitting minimal invariant-prefix classes (e.g. `NoBlock`
    // before `SignedBlock`) without touching any block that an earlier slot's
    // unpinned atoms could still constrain.
    let mut all_dom_pinned = all_dom_pinned;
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
            let dom = part.dom();
            let blo = part.block_lo();
            let bhi = part.block_hi();
            all_dom_pinned = (0..n).all(|pos| !is_present(dom[off + pos] as usize) || bhi[off + pos] - blo[off + pos] == 1);
        }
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
                        coset: item.coset,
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
        let g_invariant = if bw_opt.is_none() && !part.factor_has_couples(fg, g) {
            if let SlotLayout::Words(rw) = slot {
                fcn_direct_is_block_swap_invariant(fg, &part, g, n, rw, range, item, mode, scratch)
            } else {
                whole_item_block_swap_invariant(fg, &part, g, item, mode, scratch)
            }
        } else {
            whole_item_block_swap_invariant(fg, &part, g, item, mode, scratch)
        };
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

//! Deterministic partition refinement (Rules 1-3) and tied-candidate
//! minimization for `SYMMETRY` on encoded states.

use std::cmp::Ordering;

use tlx_base::partition::{ImgBuf, Partition, INLINE_KEYS};
use tlx_layout::pack::{FieldLoc, SlotLayout};
use tlx_layout::permute::{AtomTable, DomMap, FactorGroupSpec, FactorPlan};

use super::branch::branch_single_word;
use super::candidates::{filter_complete_imgs_in_place, minimize_across_candidates};
use super::order::{apply_item, cmp_invariant_prefix, cmp_words_mode, has_unpinned_words, WordOrder, WorkItem};
use super::refine_keyed::refine_keyed_slots;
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
pub(super) fn refine_ordered_children<'a>(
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
            crate::exec::encops::bit_ranks(&item.raw[..bw]).map(|r| dims.slot.extract_at(&item.raw[bw..], r)),
            mode,
            scratch,
        ),
        SlotLayout::Words(rw) => {
            let range_wide = item.wide_bitset && range.has_wide_bitset();
            let children = crate::exec::encops::bit_ranks(&item.raw[..bw]).map(|r| {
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

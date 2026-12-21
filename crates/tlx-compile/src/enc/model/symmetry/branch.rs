//! Branch-and-bound minimization coordinator (Case A keyed slots delegating to
//! `branch_bits` / `branch_words`, and Case B active atoms) and the factorized
//! refinement loop for `SYMMETRY` on encoded states.

use std::cmp::Ordering;
use std::collections::HashMap;

use tlx_base::partition::{fill_identity_img, pack_identity_img_u64, unpack_img_u64, ImgBuf, Partition, INLINE_KEYS};
use tlx_layout::pack::SlotLayout;
use tlx_layout::permute::{DomMap, FactorGroupSpec, FactorPlan};
use tlx_layout::store::{cmp_tlc_permuted_pin, handle_orbit_facts_pin, FactorAtomMap, StoreRef};
use tlx_layout::{Layout, LayoutNode};
use tlx_value::{SymAtom, Value};

use super::branch_bits::branch_keyed_bits;
use super::branch_words::branch_keyed_words;
use super::candidates::{filter_complete_imgs_in_place, minimize_across_candidates};
use super::order::{apply_item, cmp_words_mode, collect_unpinned_words, WordOrder, WorkItem};
use super::refine::refine_item;
use super::scratch::{CandStorage, FactorScratch, PendingItem, RefineResult};
use super::FactorSymmetry;
use crate::enc::model::SemFp;

/// Locate the position and containing block `(pos, lo, hi)` of `target_t` in
/// factor `g` of `part`.
#[inline]
pub(super) fn target_slot_block(fg: &FactorGroupSpec, g: usize, part: &Partition, target_t: u16) -> (usize, usize, usize) {
    let off = fg.factors[g].offset;
    let n = fg.factors[g].keys.len();
    let pos = (0..n).find(|&p| part.tgt()[off + p] == target_t).expect("target slot exists");
    let lo = part.block_lo()[off + pos] as usize;
    let hi = part.block_hi()[off + pos] as usize;
    (pos, lo, hi)
}

/// Claim `k`'s swap-equivalence class bit in `tried`, returning `false` if
/// another representative of the same class was already explored at this slot.
#[inline]
pub(super) fn try_claim_swap_class(class_ids: Option<&[u8]>, k: u16, tried: &mut u16) -> bool {
    if let Some(cids) = class_ids {
        let bit = 1u16 << cids[k as usize];
        if *tried & bit != 0 {
            return false;
        }
        *tried |= bit;
    }
    true
}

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
            let mut dom_inline = [0u16; INLINE_KEYS];
            let dom_heap: Vec<u16> = if n <= INLINE_KEYS {
                for (i, d) in dom_inline[..n].iter_mut().enumerate() {
                    *d = i as u16;
                }
                Vec::new()
            } else {
                (0..n as u16).collect()
            };
            let dom_slots: &[u16] = if n <= INLINE_KEYS { &dom_inline[..n] } else { &dom_heap };
            return branch_keyed(
                fg,
                part,
                g,
                *slot,
                range,
                item.node.range_node().unwrap(),
                item.raw,
                item.canon,
                dom_slots,
                item,
                mode,
                scratch,
            );
        }
        FactorPlan::Map { key, dims, range, .. } => {
            if let Some(factor) = key.atom_table().and_then(|t| t.direct_factor) {
                let g = factor as usize;
                let bw = dims.bitset_words;
                let off = fg.factors[g].offset;
                let n = fg.factors[g].keys.len();
                let mut dom_inline = [0u16; INLINE_KEYS];
                let mut dom_heap = Vec::new();
                let mut m = 0usize;
                {
                    let dom = part.dom();
                    let tgt = part.tgt();
                    if n <= INLINE_KEYS {
                        for pos in 0..n {
                            let k = dom[off + pos] as usize;
                            if (item.raw[k / 64] >> (k % 64)) & 1 != 0 {
                                dom_inline[m] = tgt[off + pos];
                                m += 1;
                            }
                        }
                        dom_inline[..m].sort_unstable();
                    } else {
                        dom_heap.reserve(n);
                        for pos in 0..n {
                            let k = dom[off + pos] as usize;
                            if (item.raw[k / 64] >> (k % 64)) & 1 != 0 {
                                dom_heap.push(tgt[off + pos]);
                            }
                        }
                        dom_heap.sort_unstable();
                    }
                }
                let dom_slots: &[u16] = if n <= INLINE_KEYS { &dom_inline[..m] } else { &dom_heap };
                return branch_keyed(
                    fg,
                    part,
                    g,
                    dims.slot,
                    range,
                    item.node.range_node().unwrap(),
                    &item.raw[bw..],
                    &item.canon[bw..],
                    dom_slots,
                    item,
                    mode,
                    scratch,
                );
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
    let n = fg.factors[g].keys.len();
    let class_ids = compute_swap_classes(fg, g, &part, full_item, mode, scratch);
    let class_slice = class_ids.as_ref().map(|c| &c[..n]);
    let allow_compact = class_slice.is_none() && fg.total_keys <= INLINE_KEYS;
    let is_fast_atom_bits = matches!(slot, SlotLayout::Bits { .. })
        && matches!(range, FactorPlan::Atom(_))
        && (mode == WordOrder::Orbit || range_node.is_raw_word_order());
    let mut unpacked_inline = [0u64; INLINE_KEYS];
    let mut unpacked_heap = Vec::new();
    let mut res = if is_fast_atom_bits {
        let FactorPlan::Atom(table) = range else { unreachable!() };
        branch_keyed_bits(fg, part, g, slot, table, payload_raw, dom_slots, class_slice, allow_compact, scratch)
    } else {
        let (rw, eff_raw, eff_canon): (usize, &[u64], &[u64]) = match slot {
            SlotLayout::Words(rw) => (rw, payload_raw, payload_canon),
            SlotLayout::Bits { .. } => {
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
        };
        let range_wide = full_item.wide_bitset && range.has_wide_bitset();
        branch_keyed_words(
            fg,
            part,
            g,
            rw,
            range,
            range_node,
            range_wide,
            eff_raw,
            eff_canon,
            dom_slots,
            class_slice,
            allow_compact,
            mode,
            full_item.group_id,
            full_item.coset,
            scratch,
        )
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
    let is_moved = |a: SymAtom| fg.lookup(a).is_some();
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

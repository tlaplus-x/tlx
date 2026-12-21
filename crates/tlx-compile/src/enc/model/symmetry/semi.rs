//! Compiled encoded-word canonicalization for support-disjoint semi-factorized
//! direct products `H x prod_g Sym(K_g)`.
//!
//! Because `H` and `F = prod_g Sym(K_g)` act on strictly disjoint atom
//! supports, every `h in H` and `f in F` commute pointwise (`(h o f)(s) = f(h(s))`).
//! Canonicalizing each coset `h(words)` through the inner `FactorSymmetry` and
//! selecting the lexicographically least canonical word vector across `h in H`
//! induces the exact `G`-orbit partition in `O(|H|)` partition-refinement passes
//! instead of `|H| * prod_g |K_g|!` full-state permutations.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::atomic::Ordering as AtomicOrdering;
use std::sync::Arc;

use tlx_base::partition::ImgBuf;
use tlx_layout::pack::{FieldGroup, FieldLoc, SlotLayout};
use tlx_layout::permute::{AtomPerm, DomMap, FactorGroupSpec, FactorPlan, PermPlan};
use tlx_layout::Layout;
use tlx_native::fp_words;
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use super::candidates::{filter_complete_imgs_in_place, minimize_across_candidates};
use super::order::{cmp_invariant_prefix, cmp_words_mode, WordOrder, WorkItem};
use super::refine::refine_item;
use super::scratch::{PendingItem, RefineResult};
use super::{apply_factor_img, canonical_words_factorized, choose_least_factor_img, FactorSymmetry, FACTOR_SCRATCH, NEXT_SYM_GROUP_ID};
use crate::enc::model::SemFp;

/// Maximum residual subgroup order `|H|` (including identity) eligible for
/// `ProbeCtx` in-kernel `FpSet` duplicate pre-filtering (`DedupMode`).
pub(in crate::enc::model) const SEMI_DEDUP_MAX_COSETS: usize = 16;

thread_local! {
    /// Scratch buffers for `orbit_fp_semi_factorized`:
    /// `(best_canon_words, cand_canon_words, coset_words)`.
    static SEMI_BUF: RefCell<crate::enc::model::TlsScratch<(Vec<u64>, Vec<u64>, Vec<u64>)>> =
        const { RefCell::new(crate::enc::model::TlsScratch::new((Vec::new(), Vec::new(), Vec::new()))) };
}

#[cfg(test)]
pub(in crate::enc::model) fn with_semi_buf_for_test<R>(f: impl FnOnce(&mut (Vec<u64>, Vec<u64>, Vec<u64>)) -> R) -> (R, usize) {
    SEMI_BUF.with(|b| {
        let mut s = b.borrow_mut();
        let r = s.with_mut(f);
        (r, s.retained_bytes())
    })
}

#[cfg(test)]
pub(in crate::enc::model) fn semi_buf_retained_bytes() -> usize {
    SEMI_BUF.with(|b| b.borrow().retained_bytes())
}

/// One incremental pruning step in `orbit_fp_semi_pruned`: either a whole moved
/// variable or one fixed-domain slot of a top-level `FactorPlan::Fcn { Fixed }`.
struct PruneStep {
    /// Owning layout variable index.
    var_idx: usize,
    /// True when this step is a single fixed-domain slot of `var_idx` (uses
    /// the inner `range` plan/node instead of the outer `Fcn` plan/node).
    is_fixed_slot: bool,
    /// Destination word offset in the state word buffer.
    dst_off: usize,
    /// Word width of this step.
    words: usize,
    /// Whether this step's `FactorPlan` is identity (`H`-only step).
    factor_is_id: bool,
    /// Whether this step's `FactorPlan` has a wide (`>= 2`-word) bitset.
    wide_bitset: bool,
    /// Per non-identity coset: `(src_word_offset, sub_perm_plan)`.
    cosets: Box<[(usize, PermPlan)]>,
}

/// Compiled encoded-word symmetry engine for `H x prod_g Sym(K_g)`.
pub(in crate::enc::model) struct SemiFactorSymmetry {
    pub(super) id: u64,
    /// Non-identity coset permutation plans (`1 <= cosets.len() <= 63`),
    /// each moving only `H`-atoms.
    pub(in crate::enc::model) cosets: Vec<Vec<PermPlan>>,
    /// Raw non-identity `H` maps matching `cosets` (for zero-allocation
    /// `Shape::Ref`/`Shape::Dyn` composition in `FactorPlan::apply_orbit_with_coset_unchecked`
    /// and `TLX_PARANOID` differential checks).
    pub(in crate::enc::model) raw_cosets: Box<[HashMap<SymAtom, Value>]>,
    /// Precompiled inner factorized engine over `prod_g Sym(K_g)`.
    pub(in crate::enc::model) factor: FactorSymmetry,
    /// Sorted compact keys of all atoms moved by `H` or `factor.fg`.
    pub(super) moved_keys: Box<[u64]>,
    /// Precomputed: whether any variable in the layout contains `Shape::Ref`
    /// or `Shape::Dyn` (so coset application defers `Ref`/`Dyn` leaves to
    /// `FactorPlan::apply_orbit_with_coset_unchecked` with zero store/dynval interning).
    has_ref_or_dyn: bool,
    /// Precomputed: every variable is `!has_dyn_or_ref() && is_orbit_cmp_safe()`.
    pub(in crate::enc::model) all_orbit_cmp_safe: bool,
    /// Variables invariant under both `H` and `F` (copied once into `best`).
    inv_vars: Box<[usize]>,
    /// Precompiled incremental pruning steps (non-empty iff `orbit_fp_semi_pruned`
    /// is enabled: `!has_ref_or_dyn`, no inner `SmallOrbitTable`, all variables
    /// word-aligned and witness-free, and at least 2 pruning steps).
    prune_steps: Box<[PruneStep]>,
}

impl SemiFactorSymmetry {
    pub(super) fn compile<'a>(
        raw_cosets: &[HashMap<SymAtom, Value>],
        factors: &[&[SymAtom]],
        layout: &Layout,
        var_layouts: Option<&[ScalarsetLayout]>,
        var_name: impl Fn(usize) -> &'a str,
        notes: &mut Vec<String>,
    ) -> Option<Self> {
        let var_layout = |i: usize| var_layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
        let fg = FactorGroupSpec::new(factors);
        let mut factor_plans = Vec::with_capacity(layout.vars.len());
        for (i, s) in layout.vars.iter().enumerate() {
            match FactorPlan::compile_with_layout(s, &fg, var_layout(i)) {
                Some(p) => factor_plans.push(p),
                None => {
                    notes.push(format!("symmetry: cannot permute the encoding of {} ({s:?})", var_name(i)));
                    return None;
                }
            }
        }
        let mut cosets = Vec::with_capacity(raw_cosets.len());
        for m in raw_cosets {
            let m = m.clone();
            let perm: AtomPerm =
                Arc::new(move |v: &Value| SymAtom::from_any_value(v).and_then(|a| m.get(&a)).cloned().unwrap_or_else(|| v.clone()));
            let mut plans = Vec::with_capacity(layout.vars.len());
            for (i, s) in layout.vars.iter().enumerate() {
                match PermPlan::compile_with_layout(s, &perm, var_layout(i)) {
                    Some(p) => plans.push(p),
                    None => {
                        notes.push(format!("symmetry: cannot permute the encoding of {} ({s:?})", var_name(i)));
                        return None;
                    }
                }
            }
            cosets.push(plans);
        }
        // Inside `SemiFactorSymmetry`, only build an inner `SmallOrbitTable` when
        // every active moved variable is word-packed (`plan_groups.is_empty()`).
        // Multi-word nested layouts (e.g. `MCNano`'s 70-word ledger/received)
        // avoid compiling and sweeping `|H| * |F|` full `PermPlan`s per state and
        // instead use `FactorSymmetry`'s partition-refinement canonicalizer.
        let factor = FactorSymmetry::new_with_layouts_opts(fg, factor_plans, layout, var_layouts, false);
        let id = NEXT_SYM_GROUP_ID.fetch_add(1, AtomicOrdering::Relaxed);
        let mut moved_keys: Vec<u64> = raw_cosets
            .iter()
            .flat_map(|m| m.keys().map(|a| a.compact_key()))
            .chain(factor.fg.factors.iter().flat_map(|f| f.keys.iter().map(|a| a.compact_key())))
            .collect();
        moved_keys.sort_unstable();
        moved_keys.dedup();
        let has_ref_or_dyn = (0..layout.vars.len()).any(|i| layout.node(i).has_dyn_or_ref());
        let all_orbit_cmp_safe = factor.all_orbit_cmp_safe;
        let mut h_only: Vec<usize> = Vec::new();
        let mut inv_vars: Vec<usize> = Vec::new();
        for i in 0..layout.vars.len() {
            if !factor.plans[i].is_identity() {
                continue;
            }
            if cosets.iter().any(|cs| !cs[i].is_identity()) {
                h_only.push(i);
            } else {
                inv_vars.push(i);
            }
        }
        h_only.sort_by_key(|&i| (layout.node(i).words(), i));
        let mut var_order = h_only;
        var_order.extend_from_slice(&factor.orbit_order);
        let can_prune = !has_ref_or_dyn
            && factor.small_table.is_none()
            && (0..layout.vars.len()).all(|i| matches!(layout.var_loc(i), FieldLoc::Words(_)) && !layout.node(i).has_dynamic_witness());
        let prune_steps = if can_prune {
            let mut steps = Vec::new();
            for &i in &var_order {
                let FieldLoc::Words(o) = layout.var_loc(i) else { unreachable!() };
                let w = layout.node(i).words();
                let split = match &factor.plans[i] {
                    FactorPlan::Fcn {
                        dom: DomMap::Fixed(len),
                        slot: SlotLayout::Words(rw),
                        range,
                        extra: 0,
                        dynamic_witness: false,
                        ..
                    } if *len >= 2 && !range.is_identity() && layout.node(i).range_node().is_some() => {
                        let coset_splits: Option<Vec<Vec<(usize, PermPlan)>>> =
                            cosets.iter().map(|cs| cs[i].split_fixed_slots(*len, *rw)).collect();
                        coset_splits.map(|cs| (*len, *rw, range.has_wide_bitset(), cs))
                    }
                    _ => None,
                };
                if let Some((len, rw, range_wide, coset_splits)) = split {
                    for t in 0..len {
                        let slot_cosets: Vec<(usize, PermPlan)> = coset_splits.iter().map(|cs| (o + cs[t].0, cs[t].1.clone())).collect();
                        steps.push(PruneStep {
                            var_idx: i,
                            is_fixed_slot: true,
                            dst_off: o + t * rw,
                            words: rw,
                            factor_is_id: false,
                            wide_bitset: factor.wide_bitset[i] && range_wide,
                            cosets: slot_cosets.into_boxed_slice(),
                        });
                    }
                } else {
                    let var_cosets: Vec<(usize, PermPlan)> = cosets.iter().map(|cs| (o, cs[i].clone())).collect();
                    steps.push(PruneStep {
                        var_idx: i,
                        is_fixed_slot: false,
                        dst_off: o,
                        words: w,
                        factor_is_id: factor.plans[i].is_identity(),
                        wide_bitset: factor.wide_bitset[i],
                        cosets: var_cosets.into_boxed_slice(),
                    });
                }
            }
            if steps.len() > 1 {
                steps.into_boxed_slice()
            } else {
                Box::from([])
            }
        } else {
            Box::from([])
        };
        Some(Self {
            id,
            cosets,
            raw_cosets: raw_cosets.to_vec().into_boxed_slice(),
            factor,
            moved_keys: moved_keys.into_boxed_slice(),
            has_ref_or_dyn,
            all_orbit_cmp_safe,
            inv_vars: inv_vars.into_boxed_slice(),
            prune_steps,
        })
    }

    /// Residual subgroup order `|H|` (including identity).
    #[inline]
    pub(in crate::enc::model) fn coset_order(&self) -> usize {
        self.cosets.len() + 1
    }

    /// Whether this engine qualifies for infallible in-kernel `ProbeCtx` dedup
    /// (`!has_dyn`, no `Shape::Ref`, and `|H| <= SEMI_DEDUP_MAX_COSETS`).
    #[inline]
    pub(in crate::enc::model) fn can_dedup(&self) -> bool {
        !self.has_ref_or_dyn && self.coset_order() <= SEMI_DEDUP_MAX_COSETS
    }
}

/// Apply one coset permutation `plans` across all variables of `layout` into
/// `dst`. When `defer_ref_dyn` is true, `Shape::Ref` and `Shape::Dyn` leaves
/// are copied verbatim so the subsequent `FactorPlan::apply_orbit_with_coset_unchecked`
/// composes `h ∘ f` directly without interning into `Store` or `dynval`.
pub(in crate::enc::model) fn apply_coset_words(layout: &Layout, plans: &[PermPlan], defer_ref_dyn: bool, words: &[u64], dst: &mut [u64]) {
    dst.fill(0);
    for group in layout.word_groups() {
        match group {
            FieldGroup::Word { index, offset, words: w } => {
                let r = *offset..*offset + *w;
                let plan = &plans[*index];
                if plan.is_identity() {
                    dst[r.clone()].copy_from_slice(&words[r]);
                } else if defer_ref_dyn {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_defer_ref_dyn_unchecked(&words[r.clone()], &mut dst[r]) };
                } else {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_unchecked(&words[r.clone()], &mut dst[r]) };
                }
            }
            FieldGroup::Packed { word, fields } => {
                if fields.iter().all(|&(i, _)| plans[i].is_identity()) {
                    dst[*word] = words[*word];
                    continue;
                }
                for &(i, pos) in fields {
                    let raw = pos.extract(words);
                    let plan = &plans[i];
                    let out_w = if plan.is_identity() {
                        raw
                    } else {
                        let mut tmp = [0u64];
                        // SAFETY: packed variables are witness-free <= 63-bit scalars, bitsets, or fixed-width composites (never `Dyn` or `Ref`).
                        unsafe { plan.apply_unchecked(&[raw], &mut tmp) };
                        tmp[0]
                    };
                    pos.set_zeroed(dst, out_w);
                }
            }
        }
    }
}

/// Canonical orbit fingerprint of `words` under `H x prod_g Sym(K_g)`.
///
/// Never interns `Shape::Ref` or `Shape::Dyn` coset images into `Store` or
/// `dynval` (immune to value-store pressure and `StoreFull`), and uses `SEMI_BUF`
/// disjointly from `FACTOR_SCRATCH` and `VIEW_BUF`.
pub(in crate::enc::model) fn orbit_fp_semi_factorized(
    semi: &SemiFactorSymmetry,
    layout: &Layout,
    words: &[u64],
    sem: Option<&SemFp>,
) -> u64 {
    let sem = sem.filter(|s| s.state_needs_canonical(layout));
    if sem.is_none() && !semi.prune_steps.is_empty() {
        return orbit_fp_semi_pruned(semi, layout, words);
    }
    SEMI_BUF.with(|b| {
        b.borrow_mut().with_mut(|(best, cand, coset_buf)| {
            // Coset 0 (identity in H): zero-copy `words`.
            canonical_words_factorized(&semi.factor, layout, words, sem, None, best);
            coset_buf.resize(words.len(), 0);
            for (ci, plans) in semi.cosets.iter().enumerate() {
                apply_coset_words(layout, plans, semi.has_ref_or_dyn, words, coset_buf);
                if !semi.has_ref_or_dyn && coset_buf.as_slice() == words {
                    continue;
                }
                let coset_map = semi.has_ref_or_dyn.then_some(&semi.raw_cosets[ci]);
                canonical_words_factorized(&semi.factor, layout, coset_buf, sem, coset_map, cand);
                if cand.as_slice() < best.as_slice() {
                    std::mem::swap(best, cand);
                }
            }
            fp_words(best)
        })
    })
}

/// Recycle `active` back into `scratch`, preserving `scratch.part`'s backing
/// storage for zero-allocation reuse across cosets and states.
#[inline]
fn return_active(active: RefineResult, scratch: &mut super::scratch::FactorScratch) {
    match active {
        RefineResult::One(p) => scratch.part = p,
        RefineResult::Many(mut cs) => {
            if let Some(p) = cs.pop() {
                scratch.part = p;
            }
            scratch.recycle_cands(cs);
        }
        RefineResult::Complete(imgs) => scratch.recycle_imgs(imgs),
    }
}

/// Resolve `(plan, node)` for a [`PruneStep`].
#[inline]
fn step_plan_node<'a>(fsym: &'a FactorSymmetry, layout: &'a Layout, step: &PruneStep) -> (&'a FactorPlan, &'a tlx_layout::LayoutNode) {
    let var_plan = &fsym.plans[step.var_idx];
    let var_node = layout.node(step.var_idx);
    if step.is_fixed_slot {
        let FactorPlan::Fcn { range, .. } = var_plan else { unreachable!() };
        (range.as_ref(), var_node.range_node().expect("fixed slot range node"))
    } else {
        (var_plan, var_node)
    }
}

/// Refine and canonicalize one `F`-moved slice (`step`) into `dst` during
/// incremental semi-factorized coset evaluation.
#[allow(clippy::too_many_arguments)]
#[inline]
fn step_factor_slice(
    fsym: &FactorSymmetry,
    plan: &FactorPlan,
    node: &tlx_layout::LayoutNode,
    wide_bitset: bool,
    raw: &[u64],
    active: RefineResult,
    pinned: &mut bool,
    img: &mut ImgBuf,
    scratch: &mut super::scratch::FactorScratch,
    dst: &mut [u64],
) -> RefineResult {
    // Empty variable-length containers are invariant under all permutations.
    if matches!(plan, FactorPlan::Sorted { .. } | FactorPlan::Seq { .. } | FactorPlan::SeqBits { .. } | FactorPlan::SortedMap { .. })
        && raw[0] == 0
    {
        dst.fill(0);
        return active;
    }
    let fg = &fsym.fg;
    let next = if !*pinned {
        let item = WorkItem { plan, node, raw, canon: raw, wide_bitset, group_id: fsym.id, coset: None };
        let next = match active {
            RefineResult::One(p) => refine_item(fg, p, item, WordOrder::Orbit, scratch),
            RefineResult::Many(cs) => minimize_across_candidates(fg, cs, PendingItem::Word(item), WordOrder::Orbit, scratch),
            RefineResult::Complete(mut imgs) => {
                filter_complete_imgs_in_place(fg, &mut imgs, PendingItem::Word(item), WordOrder::Orbit, scratch);
                RefineResult::from_complete_imgs(fg, imgs, scratch)
            }
        };
        next.fill_first_img(fg, img);
        *pinned = match &next {
            RefineResult::One(p) => p.is_complete(),
            RefineResult::Many(cs) => cs.len() == 1 && cs[0].is_complete(),
            RefineResult::Complete(imgs) => imgs.len() <= 1,
        };
        next
    } else {
        active
    };
    if img.as_slice() == fsym.id_img.as_ref() {
        dst.copy_from_slice(raw);
    } else {
        // SAFETY: valid words from the matching encoder/program.
        unsafe { plan.apply_orbit_unchecked(fg, img.as_slice(), raw, dst) };
    }
    next
}

/// Sound `O(len)` invariant-prefix lower-bound check for a direct-factor
/// `Fcn { Words(rw) }` slice in `orbit_fp_semi_pruned`: walks leading exact
/// invariant runs of `best_slice` (`cmp_invariant_prefix(bt, bt) == Some(Equal)`)
/// and the first non-exact slot after them, returning `true` iff no
/// `F`-permutation of `raw` can match or beat `best_slice` in raw word order.
#[inline]
fn coset_fcn_cannot_beat_best(range: &FactorPlan, len: usize, rw: usize, raw: &[u64], best_slice: &[u64]) -> bool {
    if len == 0 || rw == 0 {
        return false;
    }
    let mut t = 0usize;
    while t < len {
        let bt = &best_slice[t * rw..(t + 1) * rw];
        if t > 0 && cmp_invariant_prefix(range, &best_slice[(t - 1) * rw..t * rw], bt) != Some(Ordering::Less) {
            return false;
        }
        let bt_exact = cmp_invariant_prefix(range, bt, bt) == Some(Ordering::Equal);
        let mut need = 1usize;
        if bt_exact {
            while t + need < len && &best_slice[(t + need) * rw..(t + need + 1) * rw] == bt {
                need += 1;
            }
        }
        let mut lt_cnt = 0usize;
        let mut eq_cnt = 0usize;
        for k in 0..len {
            let s = &raw[k * rw..(k + 1) * rw];
            match cmp_invariant_prefix(range, s, bt) {
                Some(Ordering::Less) => lt_cnt += 1,
                Some(Ordering::Greater) => {}
                Some(Ordering::Equal) | None => eq_cnt += 1,
            }
        }
        if lt_cnt > t {
            return false;
        }
        if lt_cnt + eq_cnt < t + need {
            return true;
        }
        if !bt_exact || lt_cnt != t || eq_cnt != need {
            return false;
        }
        t += need;
    }
    false
}

struct SortedStep0<'a> {
    raw: &'a [u64],
    ord: [u8; 16],
    exact: usize,
}

/// Sort `0..len` slot indices of `raw` (`len <= 16`) by `cmp_invariant_prefix`
/// and return a [`SortedStep0`] where `ord[..exact]` are exact zero-moved-atom
/// slots (`cmp_invariant_prefix(s, s) == Some(Equal)`).
#[inline]
fn sorted_invariant_prefix_slots<'a>(range: &FactorPlan, len: usize, rw: usize, raw: &'a [u64]) -> SortedStep0<'a> {
    let mut ord = [0u8; 16];
    for (i, slot) in ord[..len].iter_mut().enumerate() {
        *slot = i as u8;
    }
    // Insertion sort on `<= 16` slots (zero overhead on `len = 2..8`).
    for i in 1..len {
        let key = ord[i];
        let ko = key as usize * rw;
        let ks = &raw[ko..ko + rw];
        let mut j = i;
        while j > 0 {
            let po = ord[j - 1] as usize * rw;
            let ps = &raw[po..po + rw];
            if ps != ks && cmp_invariant_prefix(range, ks, ps) == Some(Ordering::Less) {
                ord[j] = ord[j - 1];
                j -= 1;
            } else {
                break;
            }
        }
        ord[j] = key;
    }
    let mut exact = 0usize;
    while exact < len {
        let o = ord[exact] as usize * rw;
        let s = &raw[o..o + rw];
        if cmp_invariant_prefix(range, s, s) == Some(Ordering::Equal) {
            exact += 1;
        } else {
            break;
        }
    }
    SortedStep0 { raw, ord, exact }
}

/// Compare two Step-0 coset images via their sound `cmp_invariant_prefix`
/// lower-bound prefixes (exact zero-moved-atom run + first non-exact slot).
#[inline]
fn cmp_sorted_step0_prefix(range: &FactorPlan, len: usize, rw: usize, a: &SortedStep0<'_>, b: &SortedStep0<'_>) -> Ordering {
    let check_end = (a.exact.min(b.exact) + 1).min(len);
    for i in 0..check_end {
        let oa = a.ord[i] as usize * rw;
        let ob = b.ord[i] as usize * rw;
        let (sa, sb) = (&a.raw[oa..oa + rw], &b.raw[ob..ob + rw]);
        if sa != sb {
            if let Some(o @ (Ordering::Less | Ordering::Greater)) = cmp_invariant_prefix(range, sa, sb) {
                return o;
            }
        }
    }
    Ordering::Equal
}

/// Symmetric Step-0 coset pre-filter: returns `(live_mask, cached_coset_idx)`
/// where bit `0` is identity and bit `ci + 1` is `semi.cosets[ci]`, eliminating
/// any coset (including identity!) whose Step-0 invariant-prefix lower bound is
/// strictly greater than another coset's before running `FactorSymmetry`.
/// When `cached_coset_idx == Some(c)` (`c > 0`), `coset_buf[step0_range]` already
/// holds the applied Step-0 words for coset `c`.
fn prefilter_step0_cosets(
    semi: &SemiFactorSymmetry,
    layout: &Layout,
    words: &[u64],
    coset_buf: &mut [u64],
    best_scratch: &mut [u64],
) -> (u64, Option<usize>) {
    let total = 1 + semi.cosets.len();
    let all_mask = if total >= 64 { u64::MAX } else { (1u64 << total) - 1 };
    let step0 = &semi.prune_steps[0];
    if step0.factor_is_id || step0.wide_bitset || total > 64 {
        return (all_mask, None);
    }
    let (plan0, _) = step_plan_node(&semi.factor, layout, step0);
    let FactorPlan::Fcn { dom: DomMap::DirectFactor { len, .. }, slot: SlotLayout::Words(rw), range, .. } = plan0 else {
        return (all_mask, None);
    };
    let (len, rw) = (*len, *rw);
    if len == 0 || len > 16 || rw == 0 {
        return (all_mask, None);
    }
    let dst_r = step0.dst_off..step0.dst_off + step0.words;
    let raw0 = &words[dst_r.clone()];
    let s0 = sorted_invariant_prefix_slots(range, len, rw, raw0);
    let mut best_ord = s0.ord;
    let mut best_exact = s0.exact;
    let mut best_is_raw0 = true;
    let mut live_mask = 1u64;
    let mut last_applied: Option<usize> = None;
    for ci in 0..semi.cosets.len() {
        let (src_off, ref cplan) = step0.cosets[ci];
        let cand_raw: &[u64] = if cplan.is_identity() {
            &words[src_off..src_off + step0.words]
        } else {
            // SAFETY: valid words from the matching encoder/program.
            unsafe { cplan.apply_unchecked(&words[src_off..src_off + step0.words], &mut coset_buf[dst_r.clone()]) };
            last_applied = Some(ci + 1);
            &coset_buf[dst_r.clone()]
        };
        let cand_s = sorted_invariant_prefix_slots(range, len, rw, cand_raw);
        let best_s = SortedStep0 { raw: if best_is_raw0 { raw0 } else { &best_scratch[dst_r.clone()] }, ord: best_ord, exact: best_exact };
        match cmp_sorted_step0_prefix(range, len, rw, &cand_s, &best_s) {
            Ordering::Greater => {}
            Ordering::Equal => {
                live_mask |= 1u64 << (ci + 1);
            }
            Ordering::Less => {
                live_mask = 1u64 << (ci + 1);
                best_scratch[dst_r.clone()].copy_from_slice(cand_raw);
                best_is_raw0 = false;
                best_ord = cand_s.ord;
                best_exact = cand_s.exact;
            }
        }
    }
    let cached = last_applied.filter(|&c| live_mask == (1u64 << c));
    (live_mask, cached)
}

/// Incremental step-by-step coset pruning for plain-word `SemiFactorSymmetry`
/// layouts: pre-filters cosets symmetrically on Step 0's invariant prefix, then
/// evaluates surviving cosets step-by-step across `H`-only variables and
/// `factor.orbit_order` (expanded across fixed-domain `Fcn` slots), pruning any
/// coset the instant its canonicalized prefix strictly exceeds `best`.
fn orbit_fp_semi_pruned(semi: &SemiFactorSymmetry, layout: &Layout, words: &[u64]) -> u64 {
    let fsym = &semi.factor;
    let fg = &fsym.fg;
    let nwords = words.len();
    SEMI_BUF.with(|b| {
        b.borrow_mut().with_mut(|(best, cand, coset_buf)| {
            best.resize(nwords, 0);
            cand.resize(nwords, 0);
            coset_buf.resize(nwords, 0);

            let (live_mask, cached_step0) = prefilter_step0_cosets(semi, layout, words, coset_buf, cand);
            for &i in semi.inv_vars.iter() {
                let FieldLoc::Words(o) = layout.var_loc(i) else { unreachable!() };
                let w = layout.node(i).words();
                best[o..o + w].copy_from_slice(&words[o..o + w]);
            }

            FACTOR_SCRATCH.with(|fs| {
                let mut scratch = fs.borrow_mut();
                let mut img = ImgBuf::default();
                let mut have_best = false;
                let mut rem = live_mask;
                'coset: while rem != 0 {
                    let c = rem.trailing_zeros() as usize;
                    rem &= rem - 1;
                    let mut part = std::mem::take(&mut scratch.part);
                    part.reset(fg);
                    let mut active = RefineResult::One(part);
                    let mut pinned = false;
                    let mut cmp_so_far = Ordering::Equal;
                    for (si, step) in semi.prune_steps.iter().enumerate() {
                        let dst_r = step.dst_off..step.dst_off + step.words;
                        let raw: &[u64] = if c == 0 {
                            &words[dst_r.clone()]
                        } else if si == 0 && cached_step0 == Some(c) {
                            &coset_buf[dst_r.clone()]
                        } else {
                            let (src_off, ref cplan) = step.cosets[c - 1];
                            if cplan.is_identity() {
                                &words[src_off..src_off + step.words]
                            } else {
                                // SAFETY: valid words from the matching encoder/program.
                                unsafe { cplan.apply_unchecked(&words[src_off..src_off + step.words], &mut coset_buf[dst_r.clone()]) };
                                &coset_buf[dst_r.clone()]
                            }
                        };
                        let (plan, node) = step_plan_node(fsym, layout, step);
                        if !have_best {
                            if step.factor_is_id {
                                best[dst_r].copy_from_slice(raw);
                            } else {
                                active = step_factor_slice(
                                    fsym,
                                    plan,
                                    node,
                                    step.wide_bitset,
                                    raw,
                                    active,
                                    &mut pinned,
                                    &mut img,
                                    &mut scratch,
                                    &mut best[dst_r],
                                );
                            }
                            continue;
                        }
                        if step.factor_is_id {
                            cand[dst_r.clone()].copy_from_slice(raw);
                        } else {
                            if cmp_so_far == Ordering::Equal && !step.wide_bitset {
                                if let FactorPlan::Fcn {
                                    dom: DomMap::DirectFactor { len, .. }, slot: SlotLayout::Words(rw), range, ..
                                } = plan
                                {
                                    if coset_fcn_cannot_beat_best(range, *len, *rw, raw, &best[dst_r.clone()]) {
                                        return_active(active, &mut scratch);
                                        continue 'coset;
                                    }
                                }
                            }
                            active = step_factor_slice(
                                fsym,
                                plan,
                                node,
                                step.wide_bitset,
                                raw,
                                active,
                                &mut pinned,
                                &mut img,
                                &mut scratch,
                                &mut cand[dst_r.clone()],
                            );
                        }
                        if cmp_so_far == Ordering::Equal {
                            match cmp_words_mode(WordOrder::Orbit, plan, node, step.wide_bitset, &cand[dst_r.clone()], &best[dst_r]) {
                                Ordering::Greater => {
                                    return_active(active, &mut scratch);
                                    continue 'coset;
                                }
                                Ordering::Less => cmp_so_far = Ordering::Less,
                                Ordering::Equal => {}
                            }
                        }
                    }
                    return_active(active, &mut scratch);
                    if !have_best {
                        have_best = true;
                    } else if cmp_so_far == Ordering::Less {
                        for &i in semi.inv_vars.iter() {
                            let FieldLoc::Words(o) = layout.var_loc(i) else { unreachable!() };
                            let w = layout.node(i).words();
                            cand[o..o + w].copy_from_slice(&best[o..o + w]);
                        }
                        std::mem::swap(best, cand);
                    }
                }
            });

            fp_words(best)
        })
    })
}

/// Select the TLC-least orbit representative directly on encoded words for a
/// plain-word (`all_orbit_cmp_safe`) semi-factorized group.
///
/// Returns `Some(false)` when `words` itself is least, `Some(true)` when a
/// non-identity representative was written into `best_buf`, or `None` when the
/// layout is not statically `all_orbit_cmp_safe` (caller falls back to
/// `InterpModel::least_semi_factor_perm`).
pub(in crate::enc::model) fn choose_least_semi_factor_words(
    semi: &SemiFactorSymmetry,
    order: &[usize],
    layout: &Layout,
    words: &[u64],
    best_buf: &mut Vec<u64>,
) -> Option<bool> {
    if !semi.all_orbit_cmp_safe {
        return None;
    }
    let mut img_buf = Vec::new();
    let mut coset_buf = vec![0u64; words.len()];
    let mut cand_buf = Vec::with_capacity(words.len());

    // Coset 0 (identity in H).
    let non_id0 = choose_least_factor_img(&semi.factor, order, layout, words, &mut img_buf)?;
    let mut best_is_non_id = non_id0;
    if non_id0 {
        apply_factor_img(&semi.factor, layout, &img_buf, words, best_buf);
    }

    for plans in &semi.cosets {
        apply_coset_words(layout, plans, false, words, &mut coset_buf);
        if coset_buf.as_slice() == words {
            continue;
        }
        let non_id_f = choose_least_factor_img(&semi.factor, order, layout, &coset_buf, &mut img_buf)?;
        let cand_slice: &[u64] = if non_id_f {
            apply_factor_img(&semi.factor, layout, &img_buf, &coset_buf, &mut cand_buf);
            &cand_buf
        } else {
            &coset_buf
        };
        let best_slice: &[u64] = if best_is_non_id { best_buf } else { words };
        if cmp_state_tlc_words(layout, order, cand_slice, best_slice)? == Ordering::Less {
            best_buf.clear();
            best_buf.extend_from_slice(cand_slice);
            best_is_non_id = true;
        }
    }
    Some(best_is_non_id)
}

fn cmp_state_tlc_words(layout: &Layout, order: &[usize], a: &[u64], b: &[u64]) -> Option<Ordering> {
    for &i in order {
        let node = layout.node(i);
        let a_tmp;
        let b_tmp;
        let (av, bv): (&[u64], &[u64]) = match layout.var_loc(i) {
            tlx_layout::pack::FieldLoc::Words(o) => {
                let r = o..o + node.words();
                (&a[r.clone()], &b[r])
            }
            tlx_layout::pack::FieldLoc::Bits(pos) => {
                a_tmp = [pos.extract(a)];
                b_tmp = [pos.extract(b)];
                (&a_tmp[..], &b_tmp[..])
            }
        };
        let ord = node.cmp_tlc_words(av, bv)?;
        if ord != Ordering::Equal {
            return Some(ord);
        }
    }
    Some(Ordering::Equal)
}

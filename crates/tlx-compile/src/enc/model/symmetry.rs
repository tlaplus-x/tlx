//! SYMMETRY on encodings: factorized partition-refinement canonicalization for
//! disjoint symmetric-group products `S_{n_1} x ... x S_{n_k}`, with explicit
//! `Vec<PermPlan>` fallback for arbitrary non-full subgroups.
//!
//! `order` compares and applies encoded words, `refine` performs deterministic
//! partition refinement, and `branch` runs the Case A/B branch-and-bound
//! completion of a single irreducible item.

mod branch;
mod candidates;
#[cfg(test)]
mod factor_tests;
mod order;
mod refine;
mod scratch;
mod semi;
mod small_orbit;
#[cfg(test)]
mod tests;

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};
use std::sync::Arc;

use tlx_eval::InterpModel;
use tlx_layout::pack::{FieldGroup, FieldLoc};
use tlx_layout::permute::{AtomPerm, DomMap, FactorGroupSpec, FactorPlan, PermPlan};
use tlx_layout::store::{handle_orbit_facts_pin, ExplicitAtomMap, StoreRef};
use tlx_layout::Layout;
use tlx_native::fp_words;
use tlx_runtime::ModelError;
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use branch::{choose_factorized_words, choose_factorized_words_with_coset};
use order::WordOrder;
use scratch::FactorScratch;
pub(super) use semi::{apply_coset_words, choose_least_semi_factor_words, orbit_fp_semi_factorized, SemiFactorSymmetry};
pub(super) use small_orbit::SmallOrbitTable;

use super::SemFp;

/// Unique non-zero ids for compiled symmetry groups (keys per-thread
/// `Store`/`Dyn` orbit-safety caches under CODE-11).
static NEXT_SYM_GROUP_ID: AtomicU64 = AtomicU64::new(1);

/// Compiled encoded-word SYMMETRY engine: factorized partition refinement for
/// disjoint symmetric-group products of any order (`|G| <= 720` and `|G| > 720`),
/// semi-factorized coset-by-factorized canonicalization for `H x prod_g Sym(K_g)`,
/// or explicit per-element `PermPlan` iteration for arbitrary non-full subgroups.
pub(super) enum SymmetryEngine {
    Factorized(FactorSymmetry),
    SemiFactorized(Box<SemiFactorSymmetry>),
    Explicit(SymmetryPlans),
}

impl SymmetryEngine {
    #[inline]
    pub(super) fn id(&self) -> u64 {
        match self {
            SymmetryEngine::Factorized(f) => f.id,
            SymmetryEngine::SemiFactorized(s) => s.id,
            SymmetryEngine::Explicit(e) => e.id,
        }
    }

    #[inline]
    pub(super) fn is_moved(&self, atom: SymAtom) -> bool {
        match self {
            SymmetryEngine::Factorized(f) => f.fg.lookup(atom).is_some(),
            SymmetryEngine::SemiFactorized(s) => s.moved_keys.binary_search(&atom.compact_key()).is_ok(),
            SymmetryEngine::Explicit(e) => e.moved_keys.binary_search(&atom.compact_key()).is_ok(),
        }
    }

    /// Whether every permutation in this symmetry group preserves atom TLC
    /// comparison kind (`SymAtom::same_kind`).
    #[inline]
    pub(super) fn is_kind_preserving(&self) -> bool {
        match self {
            SymmetryEngine::Factorized(_) | SymmetryEngine::SemiFactorized(_) => true,
            SymmetryEngine::Explicit(e) => e.kind_preserving,
        }
    }

    /// Precompiled small-order orbit table (`2 <= |G| <= 256`), if available.
    #[inline]
    pub(super) fn small_table(&self) -> Option<&SmallOrbitTable> {
        match self {
            SymmetryEngine::Factorized(f) => f.small_table.as_deref(),
            SymmetryEngine::SemiFactorized(_) => None,
            SymmetryEngine::Explicit(e) => e.small_table.as_deref(),
        }
    }
}

/// Per-variable factorized symmetry plans for `prod_g Sym(K_g)`.
pub(super) struct FactorSymmetry {
    pub(super) id: u64,
    pub(super) fg: FactorGroupSpec,
    /// Precomputed identity image table for `fg` (zero-alloc identity evaluation).
    pub(super) id_img: Box<[u16]>,
    /// One factor plan per variable in the layout (no `|G|` materialization).
    pub(super) plans: Vec<FactorPlan>,
    /// Precomputed: whether variable `i` contains any `>= 2`-word bitset.
    pub(super) wide_bitset: Box<[bool]>,
    /// Precomputed: whether variable `i` contains any `Shape::Dyn` slot.
    pub(super) has_dyn_var: Box<[bool]>,
    /// Precomputed: whether any variable in the layout contains `Shape::Dyn`.
    pub(super) has_dyn: bool,
    /// Precomputed: `!has_dyn` and no variable has a dynamic witness, so
    /// `orbit_fp_factorized` can permute words directly without per-variable
    /// `SemFp` / dynamic-witness checks whenever `sem.is_none()`.
    plain_words_orbit: bool,
    /// Non-identity variables ordered for `orbit_fp`: zero-branching
    /// deterministic plans (`Atom`, `BitsetAtom`, invariant-payload `Fcn`/`Map`)
    /// first, then remaining variables narrowest-first.
    pub(super) orbit_order: Box<[usize]>,
    /// Precomputed: every variable is `!has_dyn_or_ref() && is_orbit_cmp_safe()`,
    /// so `SymView` word-level TLC comparison is statically total and error-free.
    pub(super) all_orbit_cmp_safe: bool,
    /// Precomputed: every variable is `!has_dyn() && is_orbit_cmp_safe_modulo_ref()`,
    /// so `SymView` word-level TLC comparison is total whenever every fixed `Ref`
    /// handle in `ref_offsets` is orbit-safe on `ref_store`.
    pub(super) all_orbit_cmp_safe_modulo_ref: bool,
    /// Shared value store when `all_orbit_cmp_safe_modulo_ref` has `Ref` slots.
    ref_store: Option<StoreRef>,
    /// Fixed word offsets across the state holding `Shape::Ref` handles (only
    /// populated when `all_orbit_cmp_safe_modulo_ref && !all_orbit_cmp_safe`).
    ref_offsets: Box<[usize]>,
    /// Precompiled word-level orbit canonicalizer for small plain-word
    /// factor groups (`2 <= |G| <= 256`).
    pub(super) small_table: Option<Box<SmallOrbitTable>>,
}

impl FactorSymmetry {
    #[cfg(test)]
    fn new(fg: FactorGroupSpec, plans: Vec<FactorPlan>, layout: &Layout) -> Self {
        Self::new_with_layouts(fg, plans, layout, None)
    }

    fn new_with_layouts(fg: FactorGroupSpec, plans: Vec<FactorPlan>, layout: &Layout, var_layouts: Option<&[ScalarsetLayout]>) -> Self {
        Self::new_with_layouts_opts(fg, plans, layout, var_layouts, true)
    }

    pub(super) fn new_with_layouts_opts(
        fg: FactorGroupSpec,
        plans: Vec<FactorPlan>,
        layout: &Layout,
        var_layouts: Option<&[ScalarsetLayout]>,
        allow_multiword_small_table: bool,
    ) -> Self {
        let id = NEXT_SYM_GROUP_ID.fetch_add(1, AtomicOrdering::Relaxed);
        let id_img: Box<[u16]> = fg.identity_img().into();
        let wide_bitset: Box<[bool]> = plans.iter().map(FactorPlan::has_wide_bitset).collect();
        let has_dyn_var: Box<[bool]> = plans.iter().map(FactorPlan::has_dyn).collect();
        let has_dyn = has_dyn_var.iter().any(|&b| b);
        let plain_words_orbit = !has_dyn && (0..layout.vars.len()).all(|i| !layout.node(i).has_dynamic_witness());
        let orbit_order = build_orbit_order(layout, &plans);
        let has_int_scalarsets = fg.factors.iter().any(|f| matches!(f.keys.first(), Some(SymAtom::Int(_))));
        let all_orbit_cmp_safe = (0..layout.vars.len()).all(|i| {
            let n = layout.node(i);
            !n.has_dyn_or_ref() && n.is_orbit_cmp_safe()
        });
        let all_orbit_cmp_safe_modulo_ref = if has_int_scalarsets {
            all_orbit_cmp_safe
        } else {
            (0..layout.vars.len()).all(|i| {
                let n = layout.node(i);
                !n.has_dyn() && n.is_orbit_cmp_safe_modulo_ref()
            })
        };
        let (ref_store, ref_offsets) = if all_orbit_cmp_safe_modulo_ref && !all_orbit_cmp_safe {
            let store = tlx_layout::layout::store_of(layout.vars.iter());
            let mut offs = Vec::new();
            for (i, s) in layout.vars.iter().enumerate() {
                if tlx_layout::layout::has_ref(s) {
                    let off = layout.var_word_range(i).expect("Shape::Ref is word-aligned").start;
                    tlx_layout::layout::ref_offsets(s, off, &mut offs).expect("orbit_cmp_safe_modulo_ref guarantees fixed Ref offsets");
                }
            }
            (store, offs.into_boxed_slice())
        } else {
            (None, Box::from([]))
        };
        let small_table_allowed = plain_words_orbit
            && (allow_multiword_small_table
                || layout.word_groups().iter().all(|g| match g {
                    tlx_layout::pack::FieldGroup::Word { index, words, .. } => *words <= 1 || plans[*index].is_identity(),
                    tlx_layout::pack::FieldGroup::Packed { .. } => true,
                }));
        let small_table =
            if small_table_allowed { SmallOrbitTable::from_factor_group(&fg, layout, &plans, var_layouts).map(Box::new) } else { None };
        Self {
            id,
            fg,
            id_img,
            plans,
            wide_bitset,
            has_dyn_var,
            has_dyn,
            plain_words_orbit,
            orbit_order,
            all_orbit_cmp_safe,
            all_orbit_cmp_safe_modulo_ref,
            ref_store,
            ref_offsets,
            small_table,
        }
    }
}

fn refinement_tier(plan: &FactorPlan) -> u8 {
    match plan {
        FactorPlan::Atom(_) => 0,
        FactorPlan::BitsetAtom { .. } => 1,
        FactorPlan::Fcn { dom: DomMap::DirectFactor { .. }, range, .. } if range.is_identity() => 2,
        FactorPlan::Map { key, range, .. } if range.is_identity() && key.atom_table().is_some_and(|t| t.direct_factor.is_some()) => 2,
        _ => 3,
    }
}

fn build_orbit_order(layout: &Layout, plans: &[FactorPlan]) -> Box<[usize]> {
    let mut order: Vec<usize> = (0..plans.len()).filter(|&i| !plans[i].is_identity()).collect();
    order.sort_by_key(|&i| (refinement_tier(&plans[i]), layout.node(i).words(), i));
    order.into()
}

/// Plans applying each SYMMETRY element to the state layout, with the order
/// its permutations must be visited in a fallible-by-value selection.
pub(super) struct SymmetryPlans {
    pub(super) id: u64,
    /// One plan per variable, indexed like `InterpModel::symmetry_maps()`.
    pub(super) group: Vec<Vec<PermPlan>>,
    /// Indices into `group` in the interpreter's fallible comparison order
    /// (`InterpModel::symmetry_maps_tlc_order`).
    pub(super) visit: Vec<usize>,
    /// Precompiled atom-to-atom maps matching `group` (for zero-allocation
    /// `Shape::Ref` TLC comparison on `StorePin`; `None` if a map sends an atom
    /// to a non-atom `Value`).
    pub(super) atom_maps: Box<[Option<ExplicitAtomMap>]>,
    /// Sorted compact keys of all atoms moved by any element of this group.
    pub(super) moved_keys: Box<[u64]>,
    /// Whether every permutation preserves atom TLC comparison kind
    /// (`SymAtom::same_kind`), required for `orbit_cmp_safe` shortcuts.
    pub(super) kind_preserving: bool,
    /// Whether every map in `group` is a bijection on its moved atoms (closed
    /// under inverses, so any total word order induces the same orbit partition).
    pub(super) bijective: bool,
    /// Precompiled word-level orbit canonicalizer for small plain-word
    /// explicit subgroups (`2 <= |G| <= 256`).
    small_table: Option<Box<SmallOrbitTable>>,
}

/// Compile encoded-word SYMMETRY support for full state `layout` (`None` if the
/// model has no symmetry or some variable's shape is not closed under the group).
pub(super) fn compile_symmetry(base: &InterpModel, layout: &Layout, notes: &mut Vec<String>) -> Option<SymmetryEngine> {
    compile_symmetry_with_layouts(base, layout, base.scalarset_layouts(), |i| base.ip.prog.vars.get(i).map_or("VIEW", |v| &*v.name), notes)
}

/// Compile encoded-word SYMMETRY support for `layout` using explicit per-slot
/// `var_layouts` (e.g. projected onto a variable-tuple `VIEW`'s retained slots)
/// and diagnostic slot names from `var_name`.
pub(super) fn compile_symmetry_with_layouts<'a>(
    base: &'a InterpModel,
    layout: &Layout,
    var_layouts: Option<&[ScalarsetLayout]>,
    var_name: impl Fn(usize) -> &'a str,
    notes: &mut Vec<String>,
) -> Option<SymmetryEngine> {
    let var_layout = |i: usize| var_layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
    if let Some(factors) = base.symmetry_factors() {
        let fg = FactorGroupSpec::new(&factors);
        let mut plans = Vec::with_capacity(layout.vars.len());
        for (i, s) in layout.vars.iter().enumerate() {
            match FactorPlan::compile_with_layout(s, &fg, var_layout(i)) {
                Some(p) => plans.push(p),
                None => {
                    notes.push(format!("symmetry: cannot permute the encoding of {} ({s:?})", var_name(i)));
                    return None;
                }
            }
        }
        return Some(SymmetryEngine::Factorized(FactorSymmetry::new_with_layouts(fg, plans, layout, var_layouts)));
    }
    if let Some((raw_cosets, factors)) = base.semi_factorized_symmetry() {
        return SemiFactorSymmetry::compile(raw_cosets, &factors, layout, var_layouts, var_name, notes)
            .map(|semi| SymmetryEngine::SemiFactorized(Box::new(semi)));
    }
    let maps = base.symmetry_maps();
    if maps.is_empty() {
        return None;
    }
    // The by-value fallback (and the error a comparison of incompatible values
    // raises) depends on the order permutations are visited; keep it.
    let visit = base.symmetry_maps_tlc_order()?;
    let mut group = Vec::with_capacity(maps.len());
    for m in maps {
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
        group.push(plans);
    }
    if visit.len() != group.len() {
        // The orders must agree on the permutation set; otherwise fall back to
        // the interpreter rather than silently skipping orbit members.
        return None;
    }
    let id = NEXT_SYM_GROUP_ID.fetch_add(1, AtomicOrdering::Relaxed);
    let atom_maps: Box<[Option<ExplicitAtomMap>]> =
        maps.iter().enumerate().map(|(pi, m)| ExplicitAtomMap::try_from_perm(m, (pi + 1) as u64)).collect();
    let mut moved_keys: Vec<u64> = maps.iter().flat_map(|m| m.keys().map(|a| a.compact_key())).collect();
    moved_keys.sort_unstable();
    moved_keys.dedup();
    let kind_preserving = maps.iter().all(|m| m.iter().all(|(&k, v)| SymAtom::from_any_value(v).is_some_and(|img| k.same_kind(img))));
    let bijective = maps.iter().all(|m| {
        let mut seen = HashSet::with_capacity(m.len());
        m.values().all(|v| SymAtom::from_any_value(v).is_some_and(|a| m.contains_key(&a) && seen.insert(a)))
    });
    let small_table = bijective.then(|| SmallOrbitTable::from_explicit_plans(layout, &group)).flatten().map(Box::new);
    Some(SymmetryEngine::Explicit(SymmetryPlans {
        id,
        group,
        visit,
        atom_maps,
        moved_keys: moved_keys.into(),
        kind_preserving,
        bijective,
        small_table,
    }))
}

/// The variables in the order `orbit_fp` compares them: by increasing
/// width (ties by position). Narrow variables are cheap to permute/refine,
/// often pinning all factors before wide variables are touched.
pub(super) fn symmetry_order(layout: &Layout) -> Vec<usize> {
    let n = layout.vars.len();
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&i| (layout.node(i).words(), i));
    order
}

// ---------------------------------------------------------------------------
// Public entry points (`orbit_fp`, `least_perm_words_factorized`, `apply_factor_img`)
// ---------------------------------------------------------------------------

thread_local! {
    /// Scratch buffers of explicit `orbit_fp`: the least encoding so far and the
    /// permuted one.
    static ORBIT_BUF: RefCell<super::TlsScratch<(Vec<u64>, Vec<u64>)>> =
        const { RefCell::new(super::TlsScratch::new((Vec::new(), Vec::new()))) };
    /// Scratch buffers of factorized word-level canonicalization.
    static FACTOR_SCRATCH: RefCell<FactorScratch> = RefCell::new(FactorScratch::default());
}

#[cfg(test)]
pub(super) use self::semi::{semi_buf_retained_bytes, with_semi_buf_for_test};

#[cfg(test)]
pub(super) fn with_orbit_buf_for_test<R>(f: impl FnOnce(&mut (Vec<u64>, Vec<u64>)) -> R) -> (R, usize) {
    ORBIT_BUF.with(|b| {
        let mut s = b.borrow_mut();
        let r = s.with_mut(f);
        (r, s.retained_bytes())
    })
}

#[cfg(test)]
pub(super) fn orbit_buf_retained_bytes() -> usize {
    ORBIT_BUF.with(|b| b.borrow().retained_bytes())
}

/// Permute one packed word group `(word, fields)` of `words` into zeroed `dst`.
///
/// # Safety
/// `words` must hold valid encoded state words for the matching layout.
#[inline]
unsafe fn apply_factor_packed_group<const ORBIT: bool>(
    fsym: &FactorSymmetry,
    img: &[u16],
    word: usize,
    fields: &[(usize, tlx_layout::pack::BitPos)],
    words: &[u64],
    dst: &mut [u64],
) {
    if fields.iter().all(|&(i, _)| fsym.plans[i].is_identity()) {
        dst[word] = words[word];
        return;
    }
    for &(i, pos) in fields {
        let raw = pos.extract(words);
        let plan = &fsym.plans[i];
        let out_w = if plan.is_identity() {
            raw
        } else {
            let mut tmp = [0u64];
            // SAFETY: packed variables are witness-free <= 63-bit scalars, bitsets, or fixed-width composites (never `Dyn` or `Ref`).
            if ORBIT {
                unsafe { plan.apply_orbit_unchecked(&fsym.fg, img, &[raw], &mut tmp) };
            } else {
                unsafe { plan.apply_unchecked(&fsym.fg, img, &[raw], &mut tmp) };
            }
            tmp[0]
        };
        pos.set_zeroed(dst, out_w);
    }
}

/// Apply `plan` for variable `var` of `layout` into `dst`, copying directly
/// when `plan` is identity.
///
/// # Safety
/// `words` must be valid encoded state words for `layout`, with published `Dyn`
/// handles.
#[inline]
pub(super) unsafe fn apply_var_perm_in(layout: &Layout, plan: &PermPlan, var: usize, words: &[u64], dst: &mut [u64]) {
    if plan.is_identity() {
        layout.copy_var(var, words, dst);
        return;
    }
    match layout.var_loc(var) {
        FieldLoc::Words(o) => {
            let r = o..o + layout.node(var).words();
            // SAFETY: caller upholds `PermPlan::apply_unchecked`'s valid-words and Dyn publication contract.
            unsafe { plan.apply_unchecked(&words[r.clone()], &mut dst[r]) };
        }
        FieldLoc::Bits(pos) => {
            let mut tmp = [0u64];
            // SAFETY: packed variables are witness-free <= 63-bit scalars, bitsets, or fixed-width composites (never `Dyn` or `Ref`).
            unsafe { plan.apply_unchecked(&[pos.extract(words)], &mut tmp) };
            pos.insert(dst, tmp[0]);
        }
    }
}

/// Apply factorized flat image table `img` to all variables of `words` into
/// `dst` (exact encoding permutation, preserving handles and dynamic witnesses).
pub(super) fn apply_factor_img(fsym: &FactorSymmetry, layout: &Layout, img: &[u16], words: &[u64], dst: &mut Vec<u64>) {
    dst.clear();
    dst.resize(words.len(), 0);
    for group in layout.word_groups() {
        match group {
            FieldGroup::Word { index, offset, words: w } => {
                let i = *index;
                let r = *offset..*offset + *w;
                let plan = &fsym.plans[i];
                if plan.is_identity() {
                    dst[r.clone()].copy_from_slice(&words[r]);
                } else {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_unchecked(&fsym.fg, img, &words[r.clone()], &mut dst[r]) };
                }
            }
            FieldGroup::Packed { word, fields } => {
                // SAFETY: valid words from the matching encoder/program; `dst` was zeroed above.
                unsafe { apply_factor_packed_group::<false>(fsym, img, *word, fields, words, dst) };
            }
        }
    }
}

/// Select the TLC-least orbit permutation image table directly on encoded words
/// for a factorized group (any order, including `|G| > 720`), without
/// materializing or freezing permuted `Shape::Ref` images into the value store.
///
/// Returns `Some(false)` when `words` itself is least, `Some(true)` when a
/// non-identity image table was written into `img_out`, or `None` when any
/// variable (or runtime `Ref` value) cannot be ordered safely on words and
/// must fall back to `InterpModel::least_factor_perm`.
pub(super) fn choose_least_factor_img(
    fsym: &FactorSymmetry,
    order: &[usize],
    layout: &Layout,
    words: &[u64],
    img_out: &mut Vec<u16>,
) -> Option<bool> {
    if !fsym.all_orbit_cmp_safe_modulo_ref {
        return None;
    }
    if !fsym.all_orbit_cmp_safe {
        let store = fsym.ref_store.as_ref()?;
        let pin = store.pin();
        let is_moved = |a: SymAtom| fsym.fg.lookup(a).is_some();
        for &off in &fsym.ref_offsets {
            if !handle_orbit_facts_pin(&pin, fsym.id, words[off], &is_moved).orbit_cmp_safe {
                return None;
            }
        }
    }
    FACTOR_SCRATCH.with(|s| {
        let mut scratch = s.borrow_mut();
        let non_id = choose_factorized_words(fsym, order, layout, words, None, WordOrder::Tlc, &mut scratch);
        if !non_id {
            return Some(false);
        }
        img_out.clear();
        img_out.extend_from_slice(scratch.img.as_slice());
        Some(true)
    })
}

/// Select the TLC-least orbit representative directly on encoded words for a
/// factorized group (any order, including `|G| > 720`).
///
/// Returns `Some(false)` when `words` itself is least, `Some(true)` when a
/// non-identity representative was written into `best_buf`, or `None` when
/// any variable cannot be ordered safely on words and must fall back to
/// `InterpModel::least_factor_perm`.
#[cfg(test)]
pub(super) fn least_perm_words_factorized(
    fsym: &FactorSymmetry,
    order: &[usize],
    layout: &Layout,
    words: &[u64],
    best_buf: &mut Vec<u64>,
) -> Option<bool> {
    let mut img = Vec::new();
    if !choose_least_factor_img(fsym, order, layout, words, &mut img)? {
        return Some(false);
    }
    apply_factor_img(fsym, layout, &img, words, best_buf);
    Some(true)
}

/// Fingerprint of the canonical representative in the SYMMETRY orbit of `words`.
pub(super) fn orbit_fp(
    engine: &SymmetryEngine,
    order: &[usize],
    layout: &Layout,
    words: &[u64],
    sem: Option<&SemFp>,
    ref_digests: Option<&RefDigests<'_>>,
) -> Result<u64, ModelError> {
    match engine {
        SymmetryEngine::Factorized(fsym) => Ok(orbit_fp_factorized(fsym, layout, words, sem)),
        SymmetryEngine::SemiFactorized(semi) => Ok(orbit_fp_semi_factorized(semi, layout, words, sem)),
        SymmetryEngine::Explicit(plans) => orbit_fp_explicit_plans(plans, order, layout, words, sem, ref_digests),
    }
}

pub(super) fn orbit_fp_explicit_plans(
    plans: &SymmetryPlans,
    order: &[usize],
    layout: &Layout,
    words: &[u64],
    sem: Option<&SemFp>,
    ref_digests: Option<&RefDigests<'_>>,
) -> Result<u64, ModelError> {
    let sem = sem.filter(|s| s.state_needs_canonical(layout));
    if sem.is_none() && ref_digests.is_none() {
        if let Some(table) = &plans.small_table {
            return Ok(table.orbit_fp(words));
        }
    }
    orbit_fp_explicit(&plans.group, order, layout, words, sem, ref_digests)
}

pub(super) fn orbit_fp_factorized(fsym: &FactorSymmetry, layout: &Layout, words: &[u64], sem: Option<&SemFp>) -> u64 {
    let sem = sem.filter(|s| s.state_needs_canonical(layout));
    if sem.is_none() {
        if let Some(table) = &fsym.small_table {
            return table.orbit_fp(words);
        }
    }
    orbit_fp_factorized_search(fsym, layout, words, sem)
}

/// Write the `FactorSymmetry`-canonical word vector of `words` (with optional
/// support-disjoint `coset` composed on `Shape::Ref`/`Shape::Dyn` leaves) into
/// `dst`. Shared by `SemiFactorSymmetry` (`CODE-08`).
pub(super) fn canonical_words_factorized(
    fsym: &FactorSymmetry,
    layout: &Layout,
    words: &[u64],
    sem: Option<&SemFp>,
    coset: Option<&HashMap<SymAtom, Value>>,
    dst: &mut Vec<u64>,
) {
    let sem = sem.filter(|s| s.state_needs_canonical(layout));
    if sem.is_none() && coset.is_none() {
        if let Some(table) = &fsym.small_table {
            table.canonicalize_into(words, dst);
            return;
        }
    }
    canonical_words_factorized_search(fsym, layout, words, sem, coset, dst);
}

fn canonical_words_factorized_search(
    fsym: &FactorSymmetry,
    layout: &Layout,
    words: &[u64],
    sem: Option<&SemFp>,
    coset: Option<&HashMap<SymAtom, Value>>,
    dst: &mut Vec<u64>,
) {
    let sem = sem.filter(|s| s.state_needs_canonical(layout));
    FACTOR_SCRATCH.with(|s| {
        let mut scratch = s.borrow_mut();
        let non_id = choose_factorized_words_with_coset(fsym, &fsym.orbit_order, layout, words, sem, coset, WordOrder::Orbit, &mut scratch);
        if !non_id && !fsym.has_dyn && (coset.is_none() || sem.is_none()) {
            match sem {
                Some(s) => s.semantic_state(layout, words, dst),
                None => {
                    dst.clear();
                    dst.extend_from_slice(words);
                }
            }
            return;
        }
        let img = if non_id { scratch.img.as_slice() } else { &fsym.id_img };
        write_factor_orbit_words(fsym, layout, img, coset, words, sem, dst);
    });
}

fn write_factor_orbit_words(
    fsym: &FactorSymmetry,
    layout: &Layout,
    img: &[u16],
    coset: Option<&HashMap<SymAtom, Value>>,
    words: &[u64],
    sem: Option<&SemFp>,
    out_buf: &mut Vec<u64>,
) {
    out_buf.clear();
    out_buf.resize(words.len(), 0);
    if fsym.plain_words_orbit && sem.is_none() && coset.is_none() {
        for group in layout.word_groups() {
            match group {
                FieldGroup::Word { index, offset, words: w } => {
                    let i = *index;
                    let r = *offset..*offset + *w;
                    let plan = &fsym.plans[i];
                    if plan.is_identity() {
                        out_buf[r.clone()].copy_from_slice(&words[r]);
                    } else {
                        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                        unsafe { plan.apply_orbit_unchecked(&fsym.fg, img, &words[r.clone()], &mut out_buf[r]) };
                    }
                }
                FieldGroup::Packed { word, fields } => {
                    // SAFETY: valid words from the matching encoder/program; `out_buf` was zeroed above.
                    unsafe { apply_factor_packed_group::<true>(fsym, img, *word, fields, words, out_buf) };
                }
            }
        }
    } else {
        for group in layout.word_groups() {
            match group {
                FieldGroup::Word { index, offset, words: w } => {
                    let i = *index;
                    let r = *offset..*offset + *w;
                    let plan = &fsym.plans[i];
                    let node = layout.node(i);
                    if plan.is_identity() {
                        out_buf[r.clone()].copy_from_slice(&words[r.clone()]);
                        if let Some(s) = sem {
                            if let Some(store) = &s.store {
                                let refs = &s.state[s.var_refs[i].clone()];
                                if !refs.is_empty() {
                                    let pin = store.pin();
                                    for &off in refs {
                                        out_buf[off] = pin.digest(out_buf[off]);
                                    }
                                }
                            }
                            if node.has_dynamic_witness() {
                                node.canonicalize_orbit_words(&mut out_buf[r]);
                            }
                        }
                    } else {
                        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                        unsafe { plan.apply_orbit_with_coset_unchecked(&fsym.fg, img, coset, &words[r.clone()], &mut out_buf[r.clone()]) };
                        if node.has_dynamic_witness() {
                            node.canonicalize_orbit_words(&mut out_buf[r]);
                        }
                    }
                }
                FieldGroup::Packed { word, fields } => {
                    // SAFETY: valid words from the matching encoder/program; `out_buf` was zeroed above.
                    unsafe { apply_factor_packed_group::<true>(fsym, img, *word, fields, words, out_buf) };
                }
            }
        }
    }
}

pub(super) fn orbit_fp_factorized_search(fsym: &FactorSymmetry, layout: &Layout, words: &[u64], sem: Option<&SemFp>) -> u64 {
    let sem = sem.filter(|s| s.state_needs_canonical(layout));
    FACTOR_SCRATCH.with(|s| {
        let mut scratch = s.borrow_mut();
        let non_id = choose_factorized_words(fsym, &fsym.orbit_order, layout, words, sem, WordOrder::Orbit, &mut scratch);
        if !non_id && !fsym.has_dyn {
            return match sem {
                Some(s) => s.fp_state(layout, words),
                None => fp_words(words),
            };
        }
        let mut out_buf = std::mem::take(&mut scratch.out_buf);
        let img = if non_id { scratch.img.as_slice() } else { &fsym.id_img };
        write_factor_orbit_words(fsym, layout, img, None, words, sem, &mut out_buf);
        let fp = fp_words(&out_buf);
        scratch.out_buf = out_buf;
        fp
    })
}

/// Explicit fallback for arbitrary non-full subgroups: scans each `PermPlan`
/// in `group`, pruning at the first variable whose permuted encoding exceeds
/// the best one so far. Under persistent value-store pressure, `ref_digests`
/// supplies the semantic digest of each permuted top-level `Ref` variable
/// directly from decoded values without interning its permuted image.
pub(super) fn orbit_fp_explicit(
    group: &[Vec<PermPlan>],
    order: &[usize],
    layout: &Layout,
    words: &[u64],
    sem: Option<&SemFp>,
    ref_digests: Option<&RefDigests<'_>>,
) -> Result<u64, ModelError> {
    ORBIT_BUF.with(|b| {
        b.borrow_mut().with_mut(|(best, buf)| {
            let mut base = Vec::new();
            let sem = sem.filter(|s| s.state_needs_canonical(layout));
            let start: &[u64] = match sem {
                Some(s) => {
                    s.semantic_state(layout, words, &mut base);
                    &base
                }
                None => words,
            };
            buf.clear();
            buf.resize(words.len(), 0);
            best.clear();
            'perm: for (pi, plans) in group.iter().enumerate() {
                let cur: &[u64] = if best.is_empty() { start } else { best };
                let mut less = false;
                for &i in order {
                    match layout.var_loc(i) {
                        FieldLoc::Words(lo) => {
                            let hi = lo + layout.node(i).words();
                            let ref_digest = ref_digests.filter(|_| sem.is_some_and(|s| s.ref_vars[i]));
                            let nested_ref_digest = ref_digests.is_some() && sem.is_some_and(|s| !s.var_refs[i].is_empty());
                            match (ref_digest, nested_ref_digest) {
                                (Some(rd), _) => {
                                    debug_assert_eq!(hi, lo + 1, "a value store slot is one handle");
                                    buf[lo] = rd.digest(i, pi)?;
                                }
                                (None, true) => {
                                    // Pressure path for composite variables containing nested
                                    // `Shape::Ref` fields (`Record`/`Tuple`/`Fcn`): write each
                                    // permuted handle's semantic digest directly without calling
                                    // `Store::freeze` so store pressure never mixes a permuted
                                    // inline sibling with an unpermuted `Ref` handle.
                                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                                    unsafe { plans[i].apply_ref_digested_unchecked(&words[lo..hi], &mut buf[lo..hi]) };
                                    if plans[i].is_identity() {
                                        if let Some(s) = sem {
                                            if let Some(store) = &s.store {
                                                let pin = store.pin();
                                                for &off in &s.state[s.var_refs[i].clone()] {
                                                    buf[off] = pin.digest(buf[off]);
                                                }
                                            }
                                        }
                                    }
                                }
                                (None, false) => {
                                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                                    unsafe { plans[i].apply_unchecked(&words[lo..hi], &mut buf[lo..hi]) };
                                    if let Some(s) = sem {
                                        if let Some(store) = &s.store {
                                            let refs = &s.state[s.var_refs[i].clone()];
                                            if !refs.is_empty() {
                                                let pin = store.pin();
                                                for &off in refs {
                                                    buf[off] = pin.digest(buf[off]);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if sem.is_some() && layout.node(i).has_dynamic_witness() {
                                layout.node(i).canonicalize_words(&mut buf[lo..hi]);
                            }
                            if !less {
                                match buf[lo..hi].cmp(&cur[lo..hi]) {
                                    Ordering::Greater => continue 'perm,
                                    Ordering::Less => less = true,
                                    Ordering::Equal => {}
                                }
                            }
                        }
                        FieldLoc::Bits(pos) => {
                            let raw = pos.extract(words);
                            let out_w = if plans[i].is_identity() {
                                raw
                            } else {
                                let mut tmp = [0u64];
                                // SAFETY: packed variables are witness-free <= 63-bit scalars, bitsets, or fixed-width composites (never `Dyn` or `Ref`).
                                unsafe { plans[i].apply_unchecked(&[raw], &mut tmp) };
                                tmp[0]
                            };
                            pos.insert(buf, out_w);
                            if !less {
                                match out_w.cmp(&pos.extract(cur)) {
                                    Ordering::Greater => continue 'perm,
                                    Ordering::Less => less = true,
                                    Ordering::Equal => {}
                                }
                            }
                        }
                    }
                }
                if less {
                    if best.is_empty() {
                        best.resize(words.len(), 0);
                    }
                    std::mem::swap(best, buf);
                }
            }
            Ok(fp_words(if best.is_empty() { start } else { best }))
        })
    })
}

/// Semantic digests of permuted top-level `Ref` variables computed from
/// decoded values (see `orbit_fp_explicit`), avoiding the store allocation of
/// `PermPlan::Ref`.
pub(super) struct RefDigests<'a> {
    maps: &'a [HashMap<SymAtom, Value>],
    var_layouts: Option<&'a [ScalarsetLayout]>,
    /// Decoded value of each top-level `Shape::Ref` variable, by variable index.
    vals: Box<[Option<Value>]>,
}

impl<'a> RefDigests<'a> {
    pub(super) fn new(
        layout: &Layout,
        words: &[u64],
        maps: &'a [HashMap<SymAtom, Value>],
        var_layouts: Option<&'a [ScalarsetLayout]>,
    ) -> Self {
        let vals = layout
            .vars
            .iter()
            .enumerate()
            .map(|(i, s)| match s {
                tlx_layout::Shape::Ref(_) => {
                    // SAFETY: valid words from the matching encoder/program,
                    // with published Dyn handles.
                    Some(unsafe { layout.decode_var_unchecked(i, words) })
                }
                _ => None,
            })
            .collect();
        Self { maps, var_layouts, vals }
    }

    /// The semantic digest of variable `i`'s value under permutation `p`.
    /// `permute_shared` keeps a value the permutation leaves unchanged (and
    /// preserves its function-domain witness), so unchanged `Ref` values are
    /// not rebuilt for every candidate.
    fn digest(&self, i: usize, p: usize) -> Result<u64, ModelError> {
        let v = self.vals[i].as_ref().expect("ref_digests of a Ref variable");
        let m = &self.maps[p];
        let l = self.var_layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
        let permuted = if l.has_int_key() {
            tlx_value::ops::permute_shared_with_layout(v, l, &|s| m.get(&s).cloned())
        } else {
            tlx_value::ops::permute_shared(v, &|s| m.get(&s).cloned())
        }
        .map_err(|e| ModelError::new(format!("permute Ref variable: {e:?}")))?;
        let value = permuted.as_ref().unwrap_or(v);
        tlx_layout::store::digest_of_value(value).map_err(|e| ModelError::new(format!("value store digest: {e:?}")))
    }
}

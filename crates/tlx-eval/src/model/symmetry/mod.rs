//! SYMMETRY sets: permutations of model values.
//!
//! When the declared or automatically inferred `SYMMETRY` group is a disjoint
//! product of full symmetric groups `S_{n_1} x ... x S_{n_k}` over pairwise-
//! disjoint model-value sets `K_g`, canonicalization runs partition refinement
//! and lex-leader backtracking (`factor`, `refine`) instead of closing and
//! scanning all `|G|` explicit permutations. Arbitrary non-full subgroups
//! (cyclic, alternating, diagonal, non-bijective, or mixed model-value types)
//! retain the explicit `Vec<FastPerm>` fallback (`explicit`).

mod bag_cache;
mod cmp;
mod explicit;
mod factor;
#[cfg(test)]
mod install_tests;
mod refine;
mod semi;
#[cfg(test)]
mod tests;

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock};

use tlx_base::partition::{Partition, INLINE_KEYS};
use tlx_runtime::Model as _;
use tlx_value::order::try_total_cmp;
pub(super) use tlx_value::symmetry_group::{close_under_composition_bounded, closure, compose, ExplicitGroupSpec, Perm};
#[cfg(test)]
use tlx_value::Sym;
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use crate::error::{EResult, EvalError};

use bag_cache::BagCache;
#[cfg(test)]
use cmp::CMP_CALLS;
use cmp::{cmp_images_mode, cmp_images_with_mode, is_record_key_bag, CmpMode, ImageOrder, PermMap};
pub(super) use explicit::FastPerm;
use explicit::{choose_explicit, choose_explicit_total_state, perm_of};
pub(in crate::model) use factor::symmetry_group;
use factor::{decompose_semi_factorized, recognize_disjoint_factors, FactorizedGroup, FallbackOrder};
#[cfg(test)]
use refine::branch_general_value;
use refine::{
    has_any_moved_atom, is_orbit_cmp_safe, is_orbit_cmp_safe_by, minimize_across_candidates, refine_deterministic, DetOutcome,
    FactorScratch,
};
use semi::{choose_semi_factorized_lazy_ordered, SemiFactorizedGroup};

/// Largest group order for which `InterpModel::symmetry_maps()` materializes
/// explicit `Perm` maps on demand (for `tlx-compile`). Larger disjoint products
/// stay purely factorized without enumerating `|G|`.
const MAX_MATERIALIZED_ORDER: u128 = 720;

/// Cap on distinct support images retained in the fallible ordered walk so
/// pathological large groups with incomparable payloads never retain factorial
/// memory.
const MAX_FALLBACK_SEEN: usize = 4096;

/// A winning permutation returned by `Group`: either borrowed from an explicit
/// subgroup table or stored as a compact target-index table (inline on stack
/// for `<= INLINE_KEYS` total moved atoms, zero heap allocation).
pub(super) struct ChosenPerm<'a>(ChosenPermInner<'a>);

enum ChosenPermInner<'a> {
    Borrowed(&'a FastPerm),
    FactorInline { fg: &'a FactorizedGroup, img: [u16; INLINE_KEYS] },
    FactorHeap { fg: &'a FactorizedGroup, img: Vec<u16> },
    SemiInline { coset: &'a FastPerm, fg: &'a FactorizedGroup, img: [u16; INLINE_KEYS] },
    SemiHeap { coset: &'a FastPerm, fg: &'a FactorizedGroup, img: Vec<u16> },
}

impl<'a> ChosenPerm<'a> {
    fn borrowed(p: &'a FastPerm) -> Self {
        Self(ChosenPermInner::Borrowed(p))
    }

    fn factor_inline(fg: &'a FactorizedGroup, img: [u16; INLINE_KEYS]) -> Self {
        Self(ChosenPermInner::FactorInline { fg, img })
    }

    fn factor_heap(fg: &'a FactorizedGroup, img: Vec<u16>) -> Self {
        Self(ChosenPermInner::FactorHeap { fg, img })
    }

    fn semi_inline(coset: &'a FastPerm, fg: &'a FactorizedGroup, img: [u16; INLINE_KEYS]) -> Self {
        Self(ChosenPermInner::SemiInline { coset, fg, img })
    }

    fn semi_heap(coset: &'a FastPerm, fg: &'a FactorizedGroup, img: Vec<u16>) -> Self {
        Self(ChosenPermInner::SemiHeap { coset, fg, img })
    }

    pub(super) fn apply(&self, v: &Value) -> tlx_value::Result<Option<Value>> {
        match &self.0 {
            ChosenPermInner::Borrowed(p) => p.apply(v),
            ChosenPermInner::FactorInline { fg, img } => PermMap::Table(fg, &img[..fg.total_keys]).apply(v),
            ChosenPermInner::FactorHeap { fg, img } => PermMap::Table(fg, img).apply(v),
            ChosenPermInner::SemiInline { coset, fg, img } => PermMap::Semi(coset, fg, &img[..fg.total_keys]).apply(v),
            ChosenPermInner::SemiHeap { coset, fg, img } => PermMap::Semi(coset, fg, img).apply(v),
        }
    }

    pub(super) fn apply_with_layout(&self, v: &Value, layout: &ScalarsetLayout) -> tlx_value::Result<Option<Value>> {
        if !layout.has_int_key() {
            return self.apply(v);
        }
        match &self.0 {
            ChosenPermInner::Borrowed(p) => p.apply_with_layout(v, layout),
            ChosenPermInner::FactorInline { fg, img } => PermMap::Table(fg, &img[..fg.total_keys]).apply_with_layout(v, layout),
            ChosenPermInner::FactorHeap { fg, img } => PermMap::Table(fg, img).apply_with_layout(v, layout),
            ChosenPermInner::SemiInline { coset, fg, img } => PermMap::Semi(coset, fg, &img[..fg.total_keys]).apply_with_layout(v, layout),
            ChosenPermInner::SemiHeap { coset, fg, img } => PermMap::Semi(coset, fg, img).apply_with_layout(v, layout),
        }
    }
}

/// The variables of the state `vals` by increasing size (number of nodes;
/// ties by position), which permutations of model values preserve.
pub(super) fn size_order(vals: &[Value]) -> Vec<usize> {
    fn size(v: &Value) -> usize {
        match v {
            Value::Set(es) | Value::Tuple(es) => 1 + es.iter().map(size).sum::<usize>(),
            Value::Record(fs) => 1 + fs.iter().map(|(_, x)| size(x)).sum::<usize>(),
            Value::Fcn(ps, _) => 1 + ps.iter().map(|(k, x)| size(k) + size(x)).sum::<usize>(),
            _ => 1,
        }
    }
    let mut order: Vec<(usize, usize)> = vals.iter().enumerate().map(|(i, v)| (size(v), i)).collect();
    order.sort_unstable();
    order.into_iter().map(|(_, i)| i).collect()
}

#[derive(Clone, Default)]
enum GroupKind {
    #[default]
    Empty,
    Factorized(FactorizedGroup),
    SemiFactorized(Box<SemiFactorizedGroup>),
    Explicit {
        spec: ExplicitGroupSpec,
        perms: Vec<FastPerm>,
    },
}

/// Position-directed `Int`-scalarset layouts for a certified symmetry group:
/// per-variable concrete state layouts (`var_layouts`) plus an optional
/// explicit transformed `VIEW` layout (`view_layout`) when an automatic
/// projection rewrites the `VIEW` value shape.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymLayoutSpec {
    pub var_layouts: Option<Vec<ScalarsetLayout>>,
    pub view_layout: Option<ScalarsetLayout>,
}

/// Borrowed view of [`SymLayoutSpec`] shared across `symcheck` and `Claim`.
#[derive(Clone, Copy, Debug, Default)]
pub struct SymLayoutRef<'a> {
    pub var_layouts: Option<&'a [ScalarsetLayout]>,
    pub view_layout: Option<&'a ScalarsetLayout>,
}

impl SymLayoutSpec {
    pub fn from_var_layouts(var_layouts: Option<Vec<ScalarsetLayout>>) -> Self {
        Self { var_layouts, view_layout: None }
    }

    pub fn as_ref(&self) -> SymLayoutRef<'_> {
        SymLayoutRef { var_layouts: self.var_layouts.as_deref(), view_layout: self.view_layout.as_ref() }
    }
}

impl<'a> SymLayoutRef<'a> {
    pub fn from_var_layouts(var_layouts: Option<&'a [ScalarsetLayout]>) -> Self {
        Self { var_layouts, view_layout: None }
    }
}

/// The SYMMETRY group (without the identity) in the forms the
/// fingerprints use.
#[derive(Clone, Default)]
pub(super) struct Group {
    kind: GroupKind,
    /// On-demand materialized `Perm` maps for `InterpModel::symmetry_maps()`
    /// when `kind` is `Factorized` with `order <= MAX_MATERIALIZED_ORDER`.
    maps: Arc<OnceLock<Vec<Perm>>>,
    /// Optional per-variable position-directed scalarset layouts when an
    /// `Int` scalarset is active (`None` for pure ModelValue/Str groups).
    var_layouts: Option<Arc<[ScalarsetLayout]>>,
    /// Optional explicit transformed `VIEW` scalarset layout supplied by a
    /// certified projected symmetry pass (`Some(Plain)` means the transformed
    /// `VIEW` is explicitly known to contain no `IntKey` positions).
    view_layout: Option<Arc<ScalarsetLayout>>,
    /// Cache keys must not alias another group (or a rebuilt model).
    id: u64,
}

enum FactorChoice<R> {
    Done(Option<R>),
    FallbackOrdered,
}

impl Group {
    fn next_id() -> u64 {
        static NEXT_ID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        NEXT_ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    }

    #[inline]
    fn id(&self) -> u64 {
        self.id
    }

    #[cfg(test)]
    fn from_factors(factors: Vec<Vec<Sym>>) -> Group {
        let factors = factors.into_iter().map(|keys| keys.into_iter().map(SymAtom::Model).collect()).collect();
        Self::from_factors_with_fallback(factors, FallbackOrder::DisjointFull).unwrap()
    }

    /// Build a group from disjoint full symmetric-group factors, for a
    /// certified reduction that enlarges a declared `SYMMETRY`.
    fn from_factor_sets(factors: Vec<Vec<SymAtom>>) -> EResult<Group> {
        Self::from_factors_with_fallback(factors, FallbackOrder::DisjointFull)
    }

    fn from_factors_with_fallback(factors: Vec<Vec<SymAtom>>, fallback: FallbackOrder) -> EResult<Group> {
        if factors.is_empty() {
            return Ok(Group::default());
        }
        Ok(Group {
            kind: GroupKind::Factorized(FactorizedGroup::new(factors, fallback)?),
            maps: Arc::new(OnceLock::new()),
            var_layouts: None,
            view_layout: None,
            id: Self::next_id(),
        })
    }

    /// Build a group from a generator list, recognizing disjoint symmetric-group
    /// products and semi-factorized `H x prod_g Sym(K_g)` direct products
    /// without running full group closure, falling back to explicit closure for
    /// arbitrary subgroups.
    fn from_generators(gens: Vec<Perm>) -> EResult<Group> {
        if gens.iter().all(HashMap::is_empty) {
            return Ok(Group::default());
        }
        if let Some(factors) = recognize_disjoint_factors(&gens) {
            let mut fg = FactorizedGroup::new(factors, FallbackOrder::DisjointFull)?;
            let flat_gens: Vec<Vec<u16>> = gens.iter().filter(|p| !p.is_empty()).map(|p| fg.perm_to_img(p)).collect();
            fg.set_fallback(FallbackOrder::ExplicitGens(flat_gens));
            return Ok(Group {
                kind: GroupKind::Factorized(fg),
                maps: Arc::new(OnceLock::new()),
                var_layouts: None,
                view_layout: None,
                id: Self::next_id(),
            });
        }
        if let Some((raw_cosets, full_factors)) = decompose_semi_factorized(&gens) {
            let semi = SemiFactorizedGroup::new(&gens, raw_cosets, full_factors)?;
            return Ok(Group {
                kind: GroupKind::SemiFactorized(Box::new(semi)),
                maps: Arc::new(OnceLock::new()),
                var_layouts: None,
                view_layout: None,
                id: Self::next_id(),
            });
        }
        Ok(Self::explicit(closure(gens)))
    }

    /// Whether `gens` generates a symmetry group eligible for fast default-mode
    /// `OrbitSafety` (`FreshAllocSym`) activation without `-optimize`:
    /// - any factorized product `prod_g Sym(K_g)`,
    /// - any semi-factorized product `H x prod_g Sym(K_g)` with `|H| <= 16`, or
    /// - any small explicit group with `|G| <= 16`.
    pub(in crate::model) fn is_fast_default_orbit_gens(gens: &[Perm]) -> bool {
        const DEFAULT_ORBIT_MAX_COSET_ORDER: usize = 16;
        const DEFAULT_ORBIT_MAX_EXPLICIT_ORDER: usize = 16;
        if gens.iter().all(HashMap::is_empty) {
            return false;
        }
        if recognize_disjoint_factors(gens).is_some() {
            return true;
        }
        if let Some((cosets, _)) = decompose_semi_factorized(gens) {
            return cosets.len() < DEFAULT_ORBIT_MAX_COSET_ORDER;
        }
        close_under_composition_bounded(gens, DEFAULT_ORBIT_MAX_EXPLICIT_ORDER - 1).is_some_and(|perms| !perms.is_empty())
    }

    fn set_layouts(&mut self, spec: SymLayoutSpec) {
        self.var_layouts = spec
            .var_layouts
            .filter(|ls| ls.iter().any(ScalarsetLayout::has_int_key))
            .map(|ls| ls.into_iter().map(ScalarsetLayout::normalize).collect::<Vec<_>>().into());
        self.view_layout = spec.view_layout.map(|vl| Arc::new(vl.normalize()));
    }

    pub(super) fn var_layouts(&self) -> Option<&[ScalarsetLayout]> {
        self.var_layouts.as_deref()
    }

    fn var_layouts_arc(&self) -> Option<Arc<[ScalarsetLayout]>> {
        self.var_layouts.clone()
    }

    pub(super) fn view_layout(&self) -> Option<&ScalarsetLayout> {
        self.view_layout.as_deref()
    }

    fn view_layout_arc(&self) -> Option<Arc<ScalarsetLayout>> {
        self.view_layout.clone()
    }

    #[inline]
    pub(super) fn var_layout(&self, i: usize) -> &ScalarsetLayout {
        self.var_layouts.as_deref().and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain)
    }

    fn explicit(raw: Vec<Perm>) -> Group {
        if raw.is_empty() {
            return Group::default();
        }
        let perms: Vec<FastPerm> = raw.iter().map(FastPerm::new).collect();
        let spec = ExplicitGroupSpec::from_perms(raw);
        Group {
            kind: GroupKind::Explicit { spec, perms },
            maps: Arc::new(OnceLock::new()),
            var_layouts: None,
            view_layout: None,
            id: Self::next_id(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        matches!(self.kind, GroupKind::Empty)
    }

    /// Validated explicit-group metadata when this group is stored explicitly.
    pub(super) fn explicit_spec(&self) -> Option<&ExplicitGroupSpec> {
        match &self.kind {
            GroupKind::Explicit { spec, .. } => Some(spec),
            _ => None,
        }
    }

    /// The model values moved by at least one element of this group.
    pub(super) fn moved_syms(&self) -> HashSet<SymAtom> {
        match &self.kind {
            GroupKind::Empty => HashSet::new(),
            GroupKind::Factorized(fg) => fg.factors.iter().flat_map(|f| f.keys.iter().copied()).collect(),
            GroupKind::SemiFactorized(semi) => semi
                .raw_cosets
                .iter()
                .flat_map(|p| p.keys().copied())
                .chain(semi.fg.factors.iter().flat_map(|f| f.keys.iter().copied()))
                .collect(),
            GroupKind::Explicit { spec, .. } => spec.perms.iter().flat_map(|p| p.keys().copied()).collect(),
        }
    }

    /// Whether `cmp_tlc(p(v), q(v))` is guaranteed to succeed for every pair
    /// of permutations `p, q` in this symmetry group for state variable `var_idx`.
    pub(super) fn value_is_orbit_cmp_safe(&self, var_idx: usize, v: &Value) -> bool {
        let layout = self.var_layout(var_idx);
        match &self.kind {
            GroupKind::Empty => tlx_value::order::self_comparison_is_inert(v),
            GroupKind::Factorized(fg) => is_orbit_cmp_safe(v, layout, fg),
            GroupKind::SemiFactorized(semi) => is_orbit_cmp_safe_by(v, layout, &|a| semi.is_moved(a)),
            GroupKind::Explicit { spec, .. } => spec.kind_preserving && is_orbit_cmp_safe_by(v, layout, &|a| spec.is_moved(a)),
        }
    }

    /// Read-only per-factor sorted atom slices when this group is a disjoint
    /// product of full symmetric groups `S_{n_1} x ... x S_{n_k}`.
    pub(super) fn symmetry_factors(&self) -> Option<Vec<&[SymAtom]>> {
        match &self.kind {
            GroupKind::Factorized(fg) => Some(fg.factors.iter().map(|f| f.keys.as_ref()).collect()),
            _ => None,
        }
    }

    /// Read-only `(non_identity_H_cosets, full_factors)` when this group is a
    /// semi-factorized direct product `H x prod_g Sym(K_g)`.
    pub(super) fn semi_factorized_symmetry(&self) -> Option<(&[Perm], Vec<&[SymAtom]>)> {
        match &self.kind {
            GroupKind::SemiFactorized(semi) => Some((&semi.raw_cosets, semi.fg.factors.iter().map(|f| f.keys.as_ref()).collect())),
            _ => None,
        }
    }

    /// The non-identity permutation maps for `InterpModel::symmetry_maps()`,
    /// materialized on demand for factorized and semi-factorized groups while
    /// `|G| <= 720`.
    pub(super) fn symmetry_maps(&self) -> &[Perm] {
        match &self.kind {
            GroupKind::Empty => &[],
            GroupKind::Explicit { spec, .. } => &spec.perms,
            GroupKind::Factorized(fg) => {
                if fg.order > MAX_MATERIALIZED_ORDER {
                    return &[];
                }
                self.maps.get_or_init(|| fg.materialize_perms())
            }
            GroupKind::SemiFactorized(semi) => {
                if semi.order > MAX_MATERIALIZED_ORDER {
                    return &[];
                }
                self.maps.get_or_init(|| semi.materialize_perms())
            }
        }
    }

    /// Indices into `symmetry_maps()` in the order the fallible ordered walk
    /// visits the non-identity permutations (`for_each_perm_tlc_order`).
    pub(super) fn symmetry_maps_tlc_order(&self) -> Option<Vec<usize>> {
        match &self.kind {
            GroupKind::Empty => Some(Vec::new()),
            GroupKind::Explicit { perms, .. } => Some((0..perms.len()).collect()),
            GroupKind::Factorized(fg) => {
                if fg.order > MAX_MATERIALIZED_ORDER {
                    return None;
                }
                let mut order = Vec::with_capacity(fg.order.saturating_sub(1) as usize);
                fg.for_each_perm_tlc_order(|img| {
                    let rank = fg.rank_of_img(img).expect("a non-identity permutation has a rank");
                    order.push(rank);
                    Ok(std::ops::ControlFlow::Continue(()))
                })
                .ok()?;
                Some(order)
            }
            GroupKind::SemiFactorized(semi) => {
                if semi.order > MAX_MATERIALIZED_ORDER {
                    return None;
                }
                let mut order = Vec::with_capacity(semi.order.saturating_sub(1) as usize);
                semi.for_each_perm_tlc_order(|h_idx, f_img| {
                    let rank = semi.rank_of_semi(h_idx, Some(f_img)).expect("a non-identity permutation has a rank");
                    order.push(rank);
                    Ok(std::ops::ControlFlow::Continue(()))
                })
                .ok()?;
                Some(order)
            }
        }
    }

    /// The permutation giving the least state (in TLC's value order, comparing
    /// the variables one by one in `order`) of the orbit of `vals`, or `None`
    /// when that is `vals` itself.
    pub(super) fn least_perm(&self, vals: &mut StateVals, order: &[usize]) -> EResult<Option<ChosenPerm<'_>>> {
        self.choose_perm(vals, order, CmpMode::Tlc, false)
    }

    /// Like `least_perm`, with VIEW's fixed variable order enabling
    /// record-key bag caching at any variable position.
    pub(super) fn least_view_perm(&self, vals: &mut StateVals, order: &[usize]) -> EResult<Option<ChosenPerm<'_>>> {
        self.choose_perm(vals, order, CmpMode::Tlc, true)
    }

    /// Canonicalize a single projected value under `try_total_cmp` (used by
    /// `InterpModel::projected_orbit` when internal sentinels may mix types),
    /// respecting an optional `ScalarsetLayout` for `SymGroupKind::Int` groups.
    pub(super) fn least_total_perm_with_layout(
        &self,
        val: &Value,
        layout: Option<&tlx_value::ScalarsetLayout>,
    ) -> EResult<Option<ChosenPerm<'_>>> {
        let lay_slice = layout.map(std::slice::from_ref);
        match &self.kind {
            GroupKind::Empty => Ok(None),
            GroupKind::Factorized(fg) => {
                let slice = std::slice::from_ref(val);
                let mut sv = StateVals::Given(slice);
                match self
                    .choose_factorized_with_layouts(fg, &mut sv, &[0], CmpMode::Total, false, lay_slice, |win| fg.to_chosen_perm(win))?
                {
                    FactorChoice::Done(p) => Ok(p),
                    FactorChoice::FallbackOrdered => {
                        Ok(choose_factorized_lazy_ordered(fg, &mut sv, &[0], lay_slice)?.map(|img| ChosenPerm::factor_heap(fg, img)))
                    }
                }
            }
            GroupKind::SemiFactorized(semi) => {
                let slice = std::slice::from_ref(val);
                let mut sv = StateVals::Given(slice);
                let Some((coset_idx, f_img)) =
                    self.choose_semi_factorized_with_layouts(semi, &mut sv, &[0], CmpMode::Total, false, lay_slice)?
                else {
                    return Ok(None);
                };
                Ok(semi.to_chosen_perm(coset_idx, f_img))
            }
            GroupKind::Explicit { perms, .. } => {
                let eff = layout.unwrap_or(&ScalarsetLayout::Plain);
                let mut best: Option<(usize, Value)> = None;
                for (i, p) in perms.iter().enumerate() {
                    let Some(image) = p.apply_with_layout(val, eff)? else { continue };
                    let cur = best.as_ref().map_or(val, |(_, v)| v);
                    if try_total_cmp(&image, cur)?.is_lt() {
                        best = Some((i, image));
                    }
                }
                Ok(best.map(|(i, _)| ChosenPerm::borrowed(&perms[i])))
            }
        }
    }

    /// Canonicalize a state under `try_total_cmp` (used by compiled escape
    /// mode for genuine outlier states under factorized or semi-factorized symmetry).
    pub(super) fn least_total_state_perm(&self, vals: &[Value], order: &[usize]) -> EResult<Option<ChosenPerm<'_>>> {
        match &self.kind {
            GroupKind::Empty => Ok(None),
            GroupKind::Factorized(_) | GroupKind::SemiFactorized(_) => {
                self.choose_perm(&mut StateVals::Given(vals), order, CmpMode::Total, false)
            }
            GroupKind::Explicit { spec, perms } => {
                Ok(choose_explicit_total_state(self, spec, perms, vals, order)?.map(|i| ChosenPerm::borrowed(&perms[i])))
            }
        }
    }

    /// Flat target-index image table of the TLC-least permutation for a
    /// factorized group of any order (including `|G| > 720`), or `None` when
    /// identity is least or the group is not factorized.
    pub(super) fn least_factor_perm(&self, vals: &mut StateVals, order: &[usize], cache_bags: bool) -> EResult<Option<Vec<u16>>> {
        let GroupKind::Factorized(fg) = &self.kind else {
            return Ok(None);
        };
        match self.choose_factorized(fg, vals, order, CmpMode::Tlc, cache_bags, |win| {
            let mut img = vec![0u16; fg.total_keys];
            win.fill_img_slice(fg, &mut img);
            img
        })? {
            FactorChoice::Done(img) => Ok(img),
            FactorChoice::FallbackOrdered => choose_factorized_lazy_ordered(fg, vals, order, self.var_layouts()),
        }
    }

    /// Winning `(coset_idx, f_img)` for a semi-factorized group of any order
    /// (including `|G| > 720`), or `None` when identity is least or the group
    /// is not semi-factorized.
    pub(super) fn least_semi_factor_perm(
        &self,
        vals: &mut StateVals,
        order: &[usize],
        cache_bags: bool,
    ) -> EResult<Option<(Option<usize>, Option<Vec<u16>>)>> {
        let GroupKind::SemiFactorized(semi) = &self.kind else {
            return Ok(None);
        };
        self.choose_semi_factorized(semi, vals, order, CmpMode::Tlc, cache_bags)
    }

    /// Index in `symmetry_maps()` of the permutation giving the least state of
    /// `vals` (used by `tlx-compile` `SymView` when `|G| <= 720`).
    pub(super) fn least_perm_index(&self, vals: &mut StateVals, order: &[usize], cache_bags: bool) -> EResult<Option<usize>> {
        match &self.kind {
            GroupKind::Empty => Ok(None),
            GroupKind::Explicit { spec, perms } => choose_explicit(self, spec, perms, vals, order, cache_bags),
            GroupKind::Factorized(fg) => match self.choose_factorized(fg, vals, order, CmpMode::Tlc, cache_bags, |win| fg.rank_of(win))? {
                FactorChoice::Done(rank) => Ok(rank.flatten()),
                FactorChoice::FallbackOrdered => {
                    Ok(choose_factorized_lazy_ordered(fg, vals, order, self.var_layouts())?.and_then(|img| fg.rank_of_img(&img)))
                }
            },
            GroupKind::SemiFactorized(semi) => {
                let Some((coset_idx, f_img)) = self.choose_semi_factorized(semi, vals, order, CmpMode::Tlc, cache_bags)? else {
                    return Ok(None);
                };
                let h_idx = coset_idx.map_or(0u8, |ci| (ci + 1) as u8);
                Ok(semi.rank_of_semi(h_idx, f_img.as_deref()))
            }
        }
    }

    fn choose_perm(&self, vals: &mut StateVals, order: &[usize], mode: CmpMode, cache_bags: bool) -> EResult<Option<ChosenPerm<'_>>> {
        match &self.kind {
            GroupKind::Empty => Ok(None),
            GroupKind::Explicit { spec, perms } => {
                debug_assert!(mode == CmpMode::Tlc);
                Ok(choose_explicit(self, spec, perms, vals, order, cache_bags)?.map(|i| ChosenPerm::borrowed(&perms[i])))
            }
            GroupKind::Factorized(fg) => match self.choose_factorized(fg, vals, order, mode, cache_bags, |win| fg.to_chosen_perm(win))? {
                FactorChoice::Done(p) => Ok(p),
                FactorChoice::FallbackOrdered => {
                    Ok(choose_factorized_lazy_ordered(fg, vals, order, self.var_layouts())?.map(|img| ChosenPerm::factor_heap(fg, img)))
                }
            },
            GroupKind::SemiFactorized(semi) => {
                let Some((coset_idx, f_img)) = self.choose_semi_factorized(semi, vals, order, mode, cache_bags)? else {
                    return Ok(None);
                };
                Ok(semi.to_chosen_perm(coset_idx, f_img))
            }
        }
    }

    fn choose_semi_factorized(
        &self,
        semi: &SemiFactorizedGroup,
        vals: &mut StateVals,
        order: &[usize],
        mode: CmpMode,
        cache_bags: bool,
    ) -> EResult<Option<(Option<usize>, Option<Vec<u16>>)>> {
        self.choose_semi_factorized_with_layouts(semi, vals, order, mode, cache_bags, self.var_layouts())
    }

    fn choose_semi_factorized_with_layouts(
        &self,
        semi: &SemiFactorizedGroup,
        vals: &mut StateVals,
        order: &[usize],
        mode: CmpMode,
        cache_bags: bool,
        layouts: Option<&[tlx_value::ScalarsetLayout]>,
    ) -> EResult<Option<(Option<usize>, Option<Vec<u16>>)>> {
        let layout_at = |var: usize| layouts.and_then(|ls| ls.get(var)).unwrap_or(&ScalarsetLayout::Plain);
        if mode == CmpMode::Tlc {
            let safe = order.iter().all(|&var| is_orbit_cmp_safe_by(vals.get(var), layout_at(var), &|a| semi.is_moved(a)));
            if !safe {
                return choose_semi_factorized_lazy_ordered(semi, vals, order, layouts);
            }
        }
        let mut best_h: Option<usize> = None;
        let mut best_f: Option<Vec<u16>> =
            match self.choose_factorized_with_layouts(&semi.fg, vals, order, mode, cache_bags, layouts, |win| semi.extract_img(win))? {
                FactorChoice::Done(img) => img,
                FactorChoice::FallbackOrdered => {
                    return choose_semi_factorized_lazy_ordered(semi, vals, order, layouts);
                }
            };

        let mut h_vals = vec![Value::Bool(false); vals.len()];
        for (ci, h) in semi.cosets.iter().enumerate() {
            let mut changed = false;
            for &var in order {
                let v = vals.get(var);
                match h.apply_with_layout(v, layout_at(var))? {
                    Some(hv) => {
                        h_vals[var] = hv;
                        changed = true;
                    }
                    None => h_vals[var] = v.clone(),
                }
            }
            if !changed {
                continue;
            }
            let cand_f = match self.choose_factorized_with_layouts(
                &semi.fg,
                &mut StateVals::Given(&h_vals),
                order,
                mode,
                cache_bags,
                layouts,
                |win| semi.extract_img(win),
            )? {
                FactorChoice::Done(img) => img,
                FactorChoice::FallbackOrdered => {
                    return choose_semi_factorized_lazy_ordered(semi, vals, order, layouts);
                }
            };
            let cand_pm = PermMap::from_semi(Some(h), &semi.fg, cand_f.as_deref());
            let best_pm = PermMap::from_semi(best_h.map(|bi| &semi.cosets[bi]), &semi.fg, best_f.as_deref());
            for &var in order {
                let v = vals.get(var);
                match cmp_images_mode(mode, cand_pm, v, best_pm, v, layout_at(var))? {
                    Ordering::Greater => break,
                    Ordering::Equal => {}
                    Ordering::Less => {
                        best_h = Some(ci);
                        best_f = cand_f;
                        break;
                    }
                }
            }
        }
        Ok((best_h.is_some() || best_f.is_some()).then_some((best_h, best_f)))
    }

    fn choose_factorized<R>(
        &self,
        fg: &FactorizedGroup,
        vals: &mut StateVals,
        order: &[usize],
        mode: CmpMode,
        cache_bags: bool,
        finish: impl FnOnce(&Partition) -> R,
    ) -> EResult<FactorChoice<R>> {
        self.choose_factorized_with_layouts(fg, vals, order, mode, cache_bags, self.var_layouts(), finish)
    }

    #[allow(clippy::too_many_arguments)]
    fn choose_factorized_with_layouts<R>(
        &self,
        fg: &FactorizedGroup,
        vals: &mut StateVals,
        order: &[usize],
        mode: CmpMode,
        cache_bags: bool,
        layouts: Option<&[tlx_value::ScalarsetLayout]>,
        finish: impl FnOnce(&Partition) -> R,
    ) -> EResult<FactorChoice<R>> {
        let check_cmp_safe = mode == CmpMode::Tlc;
        LEAST_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let LeastBuf { bags, factor, .. } = &mut *b;
            let FactorScratch { part, refine } = factor;
            part.reset(fg);

            let mut cands: Option<Vec<Partition>> = None;

            for &var in order {
                let layout = layouts.and_then(|ls| ls.get(var)).unwrap_or(&ScalarsetLayout::Plain);
                if let Some(cs) = &mut cands {
                    if cs.len() == 1 {
                        let only = cs.pop().unwrap();
                        cands = None;
                        *part = only;
                    } else {
                        let v = vals.get(var);
                        if check_cmp_safe && !is_orbit_cmp_safe(v, layout, fg) {
                            return Ok(FactorChoice::FallbackOrdered);
                        }
                        let next = minimize_across_candidates(fg, cands.take().unwrap(), v, layout, mode)?;
                        cands = Some(next);
                        continue;
                    }
                }
                if part.is_complete() {
                    break;
                }
                let v = vals.get(var);
                if check_cmp_safe && !is_orbit_cmp_safe(v, layout, fg) {
                    return Ok(FactorChoice::FallbackOrdered);
                }
                if cache_bags
                    && mode == CmpMode::Tlc
                    && fg.order >= 6
                    && !layout.has_int_key()
                    && is_record_key_bag(v)
                    && has_any_moved_atom(v, layout, fg)
                {
                    let cached = bags.factor_candidates(self.id, var, part, fg, v)?;
                    cands = Some(cached.to_vec());
                    continue;
                }
                match refine_deterministic(fg, part, v, layout, mode, refine)? {
                    DetOutcome::Done => {}
                    DetOutcome::NeedBranch(pending) => {
                        let mut cs = vec![part.clone()];
                        for (item, item_l) in pending {
                            cs = minimize_across_candidates(fg, cs, item, item_l, mode)?;
                        }
                        cands = Some(cs);
                    }
                }
            }

            let out = match cands {
                None => {
                    if part.contains_identity(fg) {
                        None
                    } else {
                        part.canonicalize_unpinned_blocks(fg);
                        Some(finish(part))
                    }
                }
                Some(mut cs) => {
                    if cs.iter().any(|p| p.contains_identity(fg)) {
                        None
                    } else {
                        let win = &mut cs[0];
                        win.canonicalize_unpinned_blocks(fg);
                        Some(finish(win))
                    }
                }
            };
            Ok(FactorChoice::Done(out))
        })
    }
}

/// A symmetry applied by tlx on its own, and how often it is checked.
pub(super) struct Claim {
    /// The unreduced model (with `tau_action_count = 0` so full `Next` is checked).
    plain: super::InterpModel,
    /// Number of leading prioritized tau actions (`0..tau_count`) whose union
    /// `tauAll` must be closed under every symmetry generator.
    tau_count: usize,
    /// Generators of the group.
    pub(in crate::model) gens: Vec<Perm>,
    /// Position-directed layouts when `Int` scalarsets are active.
    var_layouts: Option<Arc<[ScalarsetLayout]>>,
    /// Optional explicit transformed `VIEW` layout when a projection rewrites `VIEW`.
    view_layout: Option<Arc<ScalarsetLayout>>,
    /// One expanded state in `every` is checked.
    every: u64,
    seen: std::sync::atomic::AtomicU64,
}

impl Claim {
    fn layouts_ref(&self) -> SymLayoutRef<'_> {
        SymLayoutRef { var_layouts: self.var_layouts.as_deref(), view_layout: self.view_layout.as_deref() }
    }
}

impl super::InterpModel {
    /// Validated explicit permutation-group descriptor when this model's
    /// symmetry group is stored explicitly (neither factorized nor
    /// semi-factorized).
    pub fn explicit_symmetry_spec(&self) -> Option<&ExplicitGroupSpec> {
        self.group.explicit_spec()
    }

    /// Snapshot the unreduced model and claim metadata when `TLX_SYMMETRY_PARANOID=N`
    /// (`N > 0`) is enabled; must be called before publishing the new `self.group`.
    fn symmetry_claim(&self, group: &Group, gens: Vec<Perm>, tau_count: usize, env: tlx_base::knobs::Env<'_>) -> Option<Arc<Claim>> {
        let every = env.opt_num("TLX_SYMMETRY_PARANOID").ok().flatten().filter(|n| *n > 0)?;
        let var_layouts = group.var_layouts_arc();
        let view_layout = group.view_layout_arc();
        let plain = super::InterpModel { claim: None, tau_action_count: 0, ..self.with_fp_mode(super::FpMode::Plain) };
        Some(Arc::new(Claim { plain, tau_count, gens, var_layouts, view_layout, every, seen: Default::default() }))
    }

    fn install_symmetry_group(
        &mut self,
        gens: Vec<Perm>,
        layouts: SymLayoutSpec,
        env: tlx_base::knobs::Env<'_>,
        build_group: impl FnOnce(&[Perm]) -> EResult<Group>,
        after_group: impl FnOnce(&mut Self),
    ) -> EResult<()> {
        // Under symmetry, split action masks and `next_steps` shortcuts are
        // unsound because distinct concrete actions can reach the same orbit;
        // clear them before creating the unreduced `Claim::plain` copy too.
        self.live.action_masks = None;
        self.live.next_steps.clear();
        let mut group = build_group(&gens)?;
        group.set_layouts(layouts);
        let claim = self.symmetry_claim(&group, gens, self.tau_action_count, env);
        self.group = group;
        after_group(self);
        self.claim = claim;
        self.fp_mode = super::FpMode::Reduced;
        Ok(())
    }

    /// Reduce the search by the group the permutations `gens` generate, as
    /// by a declared SYMMETRY (the representative of each orbit is chosen
    /// in the same way). For a symmetry tlx applies without a declaration
    /// (`autosym`); the model must not have a declared SYMMETRY. Under
    /// `TLX_SYMMETRY_PARANOID=N` one expanded state in N is checked against
    /// it (`check_symmetry_claim`).
    pub fn apply_symmetry(&mut self, gens: Vec<Perm>) -> EResult<()> {
        self.apply_symmetry_with_spec(gens, SymLayoutSpec::default())
    }

    /// Like [`Self::apply_symmetry`], installing certified per-variable
    /// `ScalarsetLayout`s when sort-separated `Int` scalarsets are active.
    pub fn apply_symmetry_with_layout(&mut self, gens: Vec<Perm>, layouts: Option<Vec<ScalarsetLayout>>) -> EResult<()> {
        self.apply_symmetry_with_spec(gens, SymLayoutSpec::from_var_layouts(layouts))
    }

    /// Like [`Self::apply_symmetry`], installing both optional per-variable
    /// layouts and an optional explicit transformed `VIEW` layout.
    pub fn apply_symmetry_with_spec(&mut self, gens: Vec<Perm>, layouts: SymLayoutSpec) -> EResult<()> {
        assert!(self.group.is_empty(), "apply_symmetry with a declared SYMMETRY");
        self.install_symmetry_group(
            gens,
            layouts,
            tlx_base::knobs::Env::process(),
            |gens| Group::from_generators(gens.to_vec()),
            // Any prior projection-only certificate no longer covers the combined
            // reduction until the caller records the new composed certificate.
            Self::clear_reduction_pipeline,
        )
    }

    /// Install a certified declared `.cfg` `SYMMETRY` (or a certified superset
    /// of it): the disjoint product of full symmetric groups `factors` (which
    /// must contain every declared factor) and the connected certificate that
    /// covers it. `gens` are the generators of the certified product; under
    /// `TLX_SYMMETRY_PARANOID=N` one expanded state in N is checked against
    /// them, as in `apply_symmetry`.
    pub fn install_augmented_symmetry(
        &mut self,
        factors: Vec<Vec<SymAtom>>,
        gens: Vec<Perm>,
        certificate: super::SymmetryCertificate,
    ) -> EResult<()> {
        self.install_augmented_symmetry_with_spec(factors, gens, SymLayoutSpec::default(), certificate)
    }

    pub fn install_augmented_symmetry_with_spec(
        &mut self,
        factors: Vec<Vec<SymAtom>>,
        gens: Vec<Perm>,
        layouts: SymLayoutSpec,
        certificate: super::SymmetryCertificate,
    ) -> EResult<()> {
        if self.ip.cfg.symmetry.is_none() {
            return Err(EvalError::new("install_augmented_symmetry requires a declared SYMMETRY"));
        }
        let temporal_proj_blocked = !self.live.is_empty()
            && self.has_automatic_projection()
            && (!self.has_temporal_state_projection() || !certificate.kind.is_temporal());
        if temporal_proj_blocked || (!self.has_automatic_projection() && self.has_non_identity_view()) {
            return Err(EvalError::new("install_augmented_symmetry cannot be combined with a non-bijective VIEW or liveness projection"));
        }
        self.install_symmetry_group(
            gens,
            layouts,
            tlx_base::knobs::Env::process(),
            |_| Group::from_factor_sets(factors),
            |model| {
                if model.has_automatic_projection() {
                    model.install_view_projection();
                }
                model.record_symmetry_certificate(certificate);
            },
        )
    }

    /// Whether the state being expanded is to be checked against the
    /// symmetry `apply_symmetry` applied (`TLX_SYMMETRY_PARANOID`).
    #[inline]
    pub fn symmetry_check_due(&self) -> bool {
        match &self.claim {
            None => false,
            Some(c) => c.seen.fetch_add(1, std::sync::atomic::Ordering::Relaxed) % c.every == 0,
        }
    }

    /// Check that every generator of the applied symmetry maps state `s`
    /// (its Init membership, invariants, constraints, successors, and the
    /// action constraints and properties of its edges) to its image. A
    /// mismatch means the symmetry does not hold: an internal error of tlx
    /// (exit 101), like a `TLX_PARANOID` mismatch.
    pub fn check_symmetry_claim(&self, s: &super::State) {
        let Some(c) = &self.claim else { return };
        // (An evaluation error is the search's to report.)
        let mismatch = if self.reduction_pipeline.is_orbit_simulation() {
            super::symcheck::compare_state_orbit(&c.plain, self, s, &c.gens, usize::MAX)
        } else {
            super::symcheck::compare_state(&c.plain, s, &c.gens, c.layouts_ref(), c.tau_count, usize::MAX)
        };
        if let Ok(Some((perm, d))) = mismatch {
            let edge = match &d.edge {
                Some(super::symcheck::Edge::Images { original, image }) => {
                    format!("\nsuccessor t:\n{}\np(t):\n{}", c.plain.render(original), c.plain.render(image))
                }
                Some(super::symcheck::Edge::ExtraSuccessor(u)) => format!("\nsuccessor of p(s):\n{}", c.plain.render(u)),
                None => String::new(),
            };
            panic!(
                "TLX_SYMMETRY_PARANOID: the symmetry applied by tlx does not hold: {} under the permutation {perm} at state s\n{}\np(s):\n{}{edge}",
                d.part,
                c.plain.render(s),
                c.plain.render(&d.image)
            );
        }
    }
}

fn collect_factor_support(
    fg: &FactorizedGroup,
    vals: &mut StateVals,
    order: &[usize],
    layouts: Option<&[ScalarsetLayout]>,
    out: &mut Vec<(usize, u16)>,
    obs_per_factor: &mut [usize],
) -> bool {
    use std::ops::ControlFlow;
    order.iter().any(|&i| {
        let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
        l.visit_sym_atoms(vals.get(i), &mut |atom| match atom {
            Some(a) => {
                if let Some((g, k)) = fg.lookup(a) {
                    let entry = (fg.factors[g].offset + k, k as u16);
                    if !out.contains(&entry) {
                        out.push(entry);
                        obs_per_factor[g] += 1;
                    }
                }
                if out.len() == fg.total_keys {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                }
            }
            None => ControlFlow::Break(()),
        })
        .is_break()
    })
}

/// Lazily walk permutations of `fg` in exact TLC normalized union & composition
/// order (without materializing `Perm` maps or capping at order 720) when
/// `!is_orbit_cmp_safe`, returning the winning flat image table (or `None` for
/// identity).
fn choose_factorized_lazy_ordered(
    fg: &FactorizedGroup,
    vals: &mut StateVals,
    order: &[usize],
    layouts: Option<&[ScalarsetLayout]>,
) -> EResult<Option<Vec<u16>>> {
    let mut support: Vec<(usize, u16)> = Vec::new();
    let mut obs_per_factor: Vec<usize> = vec![0; fg.factors.len()];
    let has_lazy_or_full = collect_factor_support(fg, vals, order, layouts, &mut support, &mut obs_per_factor);
    // A bijection on factor `g` is uniquely determined once `|K_g| - 1` atoms
    // are observed; skip `seen` completely when every factor has at most one
    // unobserved atom (zero duplicate restrictions are possible).
    let dedup = !has_lazy_or_full && fg.factors.iter().enumerate().any(|(g, f)| obs_per_factor[g] + 1 < f.keys.len());
    // Exact number of distinct non-identity restrictions to `support` across
    // the whole product group: `prod_g P(|K_g|, obs_g) - 1`. Once `seen` holds
    // all of them, every remaining permutation would duplicate an already-tested
    // image and the walk can stop immediately.
    let total_nonid_restrictions = if dedup {
        let mut total: u128 = 1;
        for (g, f) in fg.factors.iter().enumerate() {
            let n = f.keys.len() as u128;
            let s = obs_per_factor[g] as u128;
            for k in 0..s {
                total = total.saturating_mul(n - k);
            }
        }
        total.saturating_sub(1)
    } else {
        u128::MAX
    };
    let mut seen: HashSet<Vec<u16>> = HashSet::new();
    let mut orders: Vec<Option<ImageOrder>> = std::iter::repeat_with(|| None).take(vals.len()).collect();
    let mut best_img: Option<Vec<u16>> = None;
    fg.for_each_perm_tlc_order(|img| {
        use std::ops::ControlFlow;
        if dedup {
            if support.iter().all(|&(flat, k)| img[flat] == k) {
                return Ok(ControlFlow::Continue(()));
            }
            let key: Vec<u16> = support.iter().map(|&(flat, _)| img[flat]).collect();
            if seen.contains(&key) {
                return Ok(ControlFlow::Continue(()));
            }
            if seen.len() < MAX_FALLBACK_SEEN {
                seen.insert(key);
            }
        }
        let q = best_img.as_deref().map_or(PermMap::Id, |b| PermMap::Table(fg, b));
        for &i in order {
            let v = vals.get(i);
            let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
            match cmp_images_with_mode(CmpMode::Tlc, PermMap::Table(fg, img), v, q, v, l, &mut orders[i])? {
                Ordering::Greater => break,
                Ordering::Equal => {}
                Ordering::Less => {
                    best_img = Some(img.to_vec());
                    orders.iter_mut().for_each(|o| *o = None);
                    break;
                }
            }
        }
        if dedup && seen.len() as u128 >= total_nonid_restrictions {
            Ok(ControlFlow::Break(()))
        } else {
            Ok(ControlFlow::Continue(()))
        }
    })?;
    Ok(best_img)
}

/// The values of a state, given or decoded as they are needed.
pub enum StateVals<'a> {
    Given(&'a [Value]),
    /// `decode(i)` is the value of variable `i`; `vals` those decoded so far.
    Decoded {
        vals: Vec<Option<Value>>,
        decode: &'a dyn Fn(usize) -> Value,
    },
}

impl<'a> StateVals<'a> {
    pub fn decoded(n: usize, decode: &'a dyn Fn(usize) -> Value) -> StateVals<'a> {
        StateVals::Decoded { vals: vec![None; n], decode }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            StateVals::Given(v) => v.len(),
            StateVals::Decoded { vals, .. } => vals.len(),
        }
    }

    fn get(&mut self, i: usize) -> &Value {
        match self {
            StateVals::Given(v) => &v[i],
            StateVals::Decoded { vals, decode } => vals[i].get_or_insert_with(|| decode(i)),
        }
    }
}

#[derive(Default)]
struct LeastBuf {
    support: Vec<u64>,
    key: Vec<u64>,
    seen: Vec<Vec<u64>>,
    orders: Vec<Option<ImageOrder>>,
    bags: BagCache,
    factor: FactorScratch,
}

thread_local! {
    static LEAST_BUF: std::cell::RefCell<LeastBuf> = std::cell::RefCell::default();
}

/// The fingerprint of a sequence of fingerprints.
pub(super) fn combine_fps(fps: &[u64]) -> EResult<u64> {
    let mut fp = tlx_value::fingerprint::Fingerprinter::new();
    for &h in fps {
        fp.add(&Value::Int(h as i64))?;
    }
    Ok(fp.finish())
}

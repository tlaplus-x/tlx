//! Partition-refinement fast paths (Rules 1-3) and branch-and-bound
//! lex-leader search (Case A keyed functions & Case B general recursive values).

use std::cmp::Ordering;

use tlx_base::partition::Partition;
use tlx_value::orbit_cmp::{has_any_moved_atom_with_layout, is_orbit_cmp_safe_value_with_layout};
use tlx_value::order::{self_comparison_is_inert, try_total_cmp};
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use crate::error::EResult;

use super::factor::FactorizedGroup;
use super::{cmp_images_mode, cmp_images_with_mode, CmpMode, ImageOrder, PermMap};

#[inline]
fn atom_at_layout(v: &Value, layout: &ScalarsetLayout) -> Option<SymAtom> {
    match v {
        Value::ModelValue(_) | Value::Str(_) => SymAtom::from_value(v),
        Value::Int(n) if layout.is_int_key() => i32::try_from(*n).ok().map(SymAtom::Int),
        _ => None,
    }
}

/// Scratch buffers reused across deterministic refinement steps.
#[derive(Default)]
pub(super) struct RefineScratch {
    pub(super) in_set: Vec<bool>,
    pub(super) payload_idx: Vec<Option<usize>>,
    pub(super) sort_scratch: Vec<u16>,
    pub(super) img_buf: Vec<u16>,
}

/// Scratch buffers reused across factorized canonicalization calls.
#[derive(Default)]
pub(super) struct FactorScratch {
    pub(super) part: Partition,
    pub(super) refine: RefineScratch,
}

/// Outcome of attempting zero-branching deterministic refinement on `v`.
pub(super) enum DetOutcome<'a> {
    /// `v` was fully refined in place (or had no unpinned atoms).
    Done,
    /// `v` (or a component inside a `Tuple`/`Record` chain) needs branching;
    /// `pending` lists the remaining sub-values of `v` with their layouts in lex order.
    NeedBranch(Vec<(&'a Value, &'a ScalarsetLayout)>),
}

/// Whether `v` contains any symmetry atom moved by `fg` (or a lazy value that
/// may contain one).
pub(super) fn has_any_moved_atom(v: &Value, layout: &ScalarsetLayout, fg: &FactorizedGroup) -> bool {
    has_any_moved_atom_with_layout(v, layout, &|a| fg.lookup(a).is_some())
}

/// Whether `cmp_tlc(p(v), q(v))` is guaranteed to succeed (never raise an
/// incomparable-value error) for every pair of kind-preserving permutations
/// `p, q` moving atoms accepted by `is_moved` under `layout`.
pub(super) fn is_orbit_cmp_safe_by(v: &Value, layout: &ScalarsetLayout, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    is_orbit_cmp_safe_value_with_layout(v, layout, is_moved)
}

/// Whether `cmp_tlc(p(v), q(v))` is guaranteed to succeed (never raise an
/// incomparable-value error) for every pair of permutations `p, q` in `fg`.
pub(super) fn is_orbit_cmp_safe(v: &Value, layout: &ScalarsetLayout, fg: &FactorizedGroup) -> bool {
    is_orbit_cmp_safe_value_with_layout(v, layout, &|a| fg.lookup(a).is_some())
}

/// Whether `v` contains any moved atom that is currently unpinned in
/// `part` (or a lazy value that may contain one).
fn has_unpinned_atom(v: &Value, layout: &ScalarsetLayout, fg: &FactorizedGroup, part: &Partition) -> bool {
    use std::ops::ControlFlow;
    layout
        .visit_sym_atoms(v, &mut |atom| match atom {
            Some(a) if fg.lookup(a).is_some_and(|(g, k)| !part.is_pinned(fg, g, k)) => ControlFlow::Break(()),
            None if !part.is_complete() => ControlFlow::Break(()),
            _ => ControlFlow::Continue(()),
        })
        .is_break()
}

/// Collect all distinct unpinned `(factor_idx, key_idx)` occurring in `v`
/// (or all unpinned atoms of `part` when `v` contains a lazy value).
fn collect_unpinned_atoms(v: &Value, layout: &ScalarsetLayout, fg: &FactorizedGroup, part: &Partition, out: &mut Vec<(usize, usize)>) {
    use std::ops::ControlFlow;
    out.clear();
    let hit_lazy = layout
        .visit_sym_atoms(v, &mut |atom| match atom {
            Some(a) => {
                if let Some((g, k)) = fg.lookup(a) {
                    if !part.is_pinned(fg, g, k) && !out.contains(&(g, k)) {
                        out.push((g, k));
                    }
                }
                ControlFlow::Continue(())
            }
            None => ControlFlow::Break(()),
        })
        .is_break();
    if hit_lazy {
        out.clear();
        for (g, f) in fg.factors.iter().enumerate() {
            for k in 0..f.keys.len() {
                if !part.is_pinned(fg, g, k) {
                    out.push((g, k));
                }
            }
        }
    }
}

/// Whether `v` contains any unpinned atom of factor `target_g` (or a lazy value).
fn has_unpinned_in_factor(v: &Value, layout: &ScalarsetLayout, fg: &FactorizedGroup, part: &Partition, target_g: usize) -> bool {
    use std::ops::ControlFlow;
    layout
        .visit_sym_atoms(v, &mut |atom| match atom {
            Some(a) if fg.lookup(a).is_some_and(|(g, k)| g == target_g && !part.is_pinned(fg, g, k)) => ControlFlow::Break(()),
            None => ControlFlow::Break(()),
            _ => ControlFlow::Continue(()),
        })
        .is_break()
}

/// Check if `es` is a pure key set eligible for Rule 2 (zero-branching block
/// splitting): every element is either a `ModelValue` (compatible types) or a
/// moved-atom-free scalar of a single scalar kind (when all touched factors are
/// untyped or `mode == CmpMode::Total`).
fn set_is_rule2_eligible(es: &[Value], fg: &FactorizedGroup, mode: CmpMode) -> bool {
    let mut mv_ty: Option<Option<char>> = None;
    let mut has_non_mv = false;
    let mut non_mv_disc: Option<u8> = None;
    let mut touched_typed_factor = false;
    for e in es {
        match e {
            Value::ModelValue(m) => {
                let ty = m.model_value_type();
                if fg.lookup(SymAtom::Model(*m)).is_some() && ty.is_some() {
                    touched_typed_factor = true;
                }
                if mode == CmpMode::Tlc {
                    match (mv_ty, ty) {
                        (Some(Some(prev)), Some(cur)) if prev != cur => return false,
                        (None, _) | (Some(None), Some(_)) => mv_ty = Some(ty),
                        _ => {}
                    }
                }
            }
            Value::Bool(_) => {
                has_non_mv = true;
                if mode == CmpMode::Tlc && non_mv_disc.is_some_and(|d| d != 1) {
                    return false;
                }
                non_mv_disc = Some(1);
            }
            Value::Int(_) => {
                has_non_mv = true;
                if mode == CmpMode::Tlc && non_mv_disc.is_some_and(|d| d != 2) {
                    return false;
                }
                non_mv_disc = Some(2);
            }
            Value::Str(_) => {
                has_non_mv = true;
                if mode == CmpMode::Tlc && non_mv_disc.is_some_and(|d| d != 3) {
                    return false;
                }
                non_mv_disc = Some(3);
            }
            _ => return false,
        }
    }
    if mode == CmpMode::Tlc && has_non_mv && (touched_typed_factor || matches!(mv_ty, Some(Some(_)))) {
        return false;
    }
    true
}

/// Uniform view over a key-indexed function: either an explicit `Value::Fcn`
/// slice or a `1..n` `Value::Tuple` whose `ScalarsetLayout` marks domain keys
/// as `IntKey`.
#[derive(Clone, Copy)]
enum FcnEntries<'v> {
    Pairs(&'v [(Value, Value)]),
    Tuple(&'v [Value]),
}

impl<'v> FcnEntries<'v> {
    fn len(self) -> usize {
        match self {
            Self::Pairs(ps) => ps.len(),
            Self::Tuple(es) => es.len(),
        }
    }

    fn is_empty(self) -> bool {
        self.len() == 0
    }

    fn key_atom(self, i: usize, dom_layout: &ScalarsetLayout) -> Option<SymAtom> {
        match self {
            Self::Pairs(ps) => atom_at_layout(&ps[i].0, dom_layout),
            Self::Tuple(_) => i32::try_from(i + 1).ok().map(SymAtom::Int),
        }
    }

    fn payload(self, i: usize) -> &'v Value {
        match self {
            Self::Pairs(ps) => &ps[i].1,
            Self::Tuple(es) => &es[i],
        }
    }

    fn is_identity_map(self, dom_layout: &ScalarsetLayout, range_layout: &ScalarsetLayout) -> bool {
        if dom_layout.is_int_key() != range_layout.is_int_key() {
            return false;
        }
        match self {
            Self::Pairs(ps) => ps.iter().all(|(k, val)| k == val),
            Self::Tuple(es) => es.iter().enumerate().all(|(i, val)| matches!(val, Value::Int(n) if *n == i as i64 + 1)),
        }
    }
}

/// Check if `entries` is a non-empty function whose keys are distinct symmetry atoms
/// all belonging to a single factor `g`. If so, returns `Some(g)` and populates
/// `in_dom` and `payload_idx` (both length `|K_g|`).
fn single_factor_fcn_domain(
    entries: FcnEntries<'_>,
    dom_layout: &ScalarsetLayout,
    fg: &FactorizedGroup,
    in_dom: &mut Vec<bool>,
    payload_idx: &mut Vec<Option<usize>>,
) -> Option<usize> {
    if entries.is_empty() {
        return None;
    }
    let (g, _) = fg.lookup(entries.key_atom(0, dom_layout)?)?;
    let n = fg.factors[g].keys.len();
    in_dom.clear();
    in_dom.resize(n, false);
    payload_idx.clear();
    payload_idx.resize(n, None);
    for i in 0..entries.len() {
        let (kg, ki) = fg.lookup(entries.key_atom(i, dom_layout)?)?;
        if kg != g || in_dom[ki] {
            return None;
        }
        in_dom[ki] = true;
        payload_idx[ki] = Some(i);
    }
    Some(g)
}

/// True iff `v1` (with `k1` acting as self-key) and `v2` (with `k2` acting as
/// self-key) have identical structure, contain no unpinned atom other than
/// their respective self-key, and contain no lazy values.
fn same_self_template(
    fg: &FactorizedGroup,
    part: &Partition,
    k1: SymAtom,
    v1: &Value,
    k2: SymAtom,
    v2: &Value,
    layout: &ScalarsetLayout,
) -> bool {
    match (v1, v2) {
        (Value::ModelValue(_), Value::ModelValue(_)) | (Value::Str(_), Value::Str(_)) => {
            let m1 = SymAtom::from_value(v1).unwrap();
            let m2 = SymAtom::from_value(v2).unwrap();
            if m1 == k1 && m2 == k2 {
                return true;
            }
            if m1 == k1 || m2 == k2 {
                return false;
            }
            m1 == m2 && fg.lookup(m1).is_none_or(|(g, ki)| part.is_pinned(fg, g, ki))
        }
        (Value::Int(a), Value::Int(b)) => {
            if layout.is_int_key() {
                if let (Ok(ia), Ok(ib)) = (i32::try_from(*a), i32::try_from(*b)) {
                    let (m1, m2) = (SymAtom::Int(ia), SymAtom::Int(ib));
                    if m1 == k1 && m2 == k2 {
                        return true;
                    }
                    if m1 == k1 || m2 == k2 {
                        return false;
                    }
                    return m1 == m2 && fg.lookup(m1).is_none_or(|(g, ki)| part.is_pinned(fg, g, ki));
                }
            }
            a == b
        }
        (Value::Bool(a), Value::Bool(b)) => a == b,
        (Value::Interval(l1, h1), Value::Interval(l2, h2)) => l1 == l2 && h1 == h2,
        (Value::Tuple(a), Value::Tuple(b)) => {
            layout.select_for_value(v1).tuple_int_key_range().is_none()
                && layout.select_for_value(v2).tuple_int_key_range().is_none()
                && a.len() == b.len()
                && a.iter()
                    .zip(b.iter())
                    .enumerate()
                    .all(|(i, (x, y))| same_self_template(fg, part, k1, x, k2, y, layout.tuple_elem(i, a.len())))
        }
        (Value::Record(a), Value::Record(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b.iter())
                    .all(|((f1, x), (f2, y))| f1 == f2 && same_self_template(fg, part, k1, x, k2, y, layout.record_field(*f1, a)))
        }
        (Value::Set(a), Value::Set(b)) if a.len() == 1 && b.len() == 1 => {
            same_self_template(fg, part, k1, &a[0], k2, &b[0], layout.set_elem())
        }
        _ => false,
    }
}

/// True iff every domain block `B \subseteq D` of factor `g` is invariant under
/// every permutation preserving `part`: singleton blocks contain no unpinned
/// atoms, and non-singleton blocks share one self-equivariant payload template
/// (e.g. `[k \in D |-> k]`, `[k \in D |-> [id |-> k, state |-> "idle"]]`,
/// `[k \in D |-> {k}]`).
#[allow(clippy::too_many_arguments)]
fn is_block_self_equivariant(
    fg: &FactorizedGroup,
    part: &Partition,
    g: usize,
    entries: FcnEntries<'_>,
    dom_layout: &ScalarsetLayout,
    range_layout: &ScalarsetLayout,
    in_dom: &[bool],
    payload_idx: &[Option<usize>],
) -> bool {
    // Fast O(|D|) path for the common identity map `[k \in D |-> k]`.
    if entries.is_identity_map(dom_layout, range_layout) {
        return true;
    }
    let f = &fg.factors[g];
    let off = f.offset;
    let n = f.keys.len();
    let dom = part.dom();
    let block_hi = part.block_hi();
    let mut lo = 0usize;
    while lo < n {
        let hi = block_hi[off + lo] as usize;
        let k0 = dom[off + lo] as usize;
        if in_dom[k0] {
            let v0 = entries.payload(payload_idx[k0].unwrap());
            if hi - lo == 1 {
                if has_unpinned_atom(v0, range_layout, fg, part) {
                    return false;
                }
            } else {
                let s0 = f.keys[k0];
                if !same_self_template(fg, part, s0, v0, s0, v0, range_layout) {
                    return false;
                }
                for pos in (lo + 1)..hi {
                    let ki = dom[off + pos] as usize;
                    let si = f.keys[ki];
                    let vi = entries.payload(payload_idx[ki].unwrap());
                    if !same_self_template(fg, part, s0, v0, si, vi, range_layout) {
                        return false;
                    }
                }
            }
        }
        lo = hi;
    }
    true
}

/// Attempt zero-branching deterministic refinement of `part` on `v`.
pub(super) fn refine_deterministic<'a>(
    fg: &FactorizedGroup,
    part: &mut Partition,
    v: &'a Value,
    layout: &'a ScalarsetLayout,
    mode: CmpMode,
    scratch: &mut RefineScratch,
) -> EResult<DetOutcome<'a>> {
    if part.is_complete() {
        return Ok(DetOutcome::Done);
    }
    match v {
        Value::Bool(_) | Value::Interval(..) => Ok(DetOutcome::Done),
        Value::Int(_) | Value::ModelValue(_) | Value::Str(_) => {
            if let Some(atom) = atom_at_layout(v, layout) {
                if let Some((g, k)) = fg.lookup(atom) {
                    part.pin_smallest(fg, g, k);
                }
            }
            Ok(DetOutcome::Done)
        }
        Value::Tuple(es) => {
            if let Some(rng_l) = layout.select_for_value(v).tuple_int_key_range() {
                return refine_fcn(fg, part, v, FcnEntries::Tuple(es), &ScalarsetLayout::IntKey, rng_l, layout, mode, scratch);
            }
            for (idx, e) in es.iter().enumerate() {
                if part.is_complete() {
                    return Ok(DetOutcome::Done);
                }
                let el = layout.tuple_elem(idx, es.len());
                match refine_deterministic(fg, part, e, el, mode, scratch)? {
                    DetOutcome::Done => {}
                    DetOutcome::NeedBranch(mut pending) => {
                        pending.extend(es[idx + 1..].iter().enumerate().map(|(j, x)| (x, layout.tuple_elem(idx + 1 + j, es.len()))));
                        return Ok(DetOutcome::NeedBranch(pending));
                    }
                }
            }
            Ok(DetOutcome::Done)
        }
        Value::Record(fs) => {
            for (idx, (f, e)) in fs.iter().enumerate() {
                if part.is_complete() {
                    return Ok(DetOutcome::Done);
                }
                let fl = layout.record_field(*f, fs);
                match refine_deterministic(fg, part, e, fl, mode, scratch)? {
                    DetOutcome::Done => {}
                    DetOutcome::NeedBranch(mut pending) => {
                        pending.extend(fs[idx + 1..].iter().map(|(f2, x)| (x, layout.record_field(*f2, fs))));
                        return Ok(DetOutcome::NeedBranch(pending));
                    }
                }
            }
            Ok(DetOutcome::Done)
        }
        Value::Set(es) => Ok(refine_set(fg, part, v, es, layout, mode, scratch)),
        Value::Fcn(ps, _) => {
            let (dom_l, rng_l) = layout.fcn_parts();
            refine_fcn(fg, part, v, FcnEntries::Pairs(ps), dom_l, rng_l, layout, mode, scratch)
        }
        Value::LazySet(_) | Value::LazyFcn(_) => Ok(DetOutcome::NeedBranch(vec![(v, layout)])),
    }
}

/// Rule 2: refine each factor's blocks into `(B \cap es)` before `(B \setminus es)`.
fn refine_set<'a>(
    fg: &FactorizedGroup,
    part: &mut Partition,
    v: &'a Value,
    es: &[Value],
    layout: &'a ScalarsetLayout,
    mode: CmpMode,
    scratch: &mut RefineScratch,
) -> DetOutcome<'a> {
    if es.is_empty() || !has_unpinned_atom(v, layout, fg, part) {
        return DetOutcome::Done;
    }
    if !set_is_rule2_eligible(es, fg, mode) {
        return DetOutcome::NeedBranch(vec![(v, layout)]);
    }
    let elem_l = layout.set_elem();
    for (g, f) in fg.factors.iter().enumerate() {
        let n = f.keys.len();
        scratch.in_set.clear();
        scratch.in_set.resize(n, false);
        let mut any = false;
        for e in es {
            if let Some(m) = atom_at_layout(e, elem_l) {
                if let Some((eg, ek)) = fg.lookup(m) {
                    if eg == g {
                        scratch.in_set[ek] = true;
                        any = true;
                    }
                }
            }
        }
        if any {
            part.split_by_pred(fg, g, |k| scratch.in_set[k], &mut scratch.sort_scratch);
        }
    }
    DetOutcome::Done
}

/// Rule 3: refine a key-indexed function `[D -> payload]` (`D \subseteq K_g`)
/// in `O(|B| log |B|)` when payloads have no unpinned atoms, keep a single
/// compact stabilizer for identity/self-equivariant payloads, or refine
/// payloads sequentially when `D` is already pinned to singletons.
#[allow(clippy::too_many_arguments)]
fn refine_fcn<'a>(
    fg: &FactorizedGroup,
    part: &mut Partition,
    v: &'a Value,
    entries: FcnEntries<'a>,
    dom_l: &'a ScalarsetLayout,
    rng_l: &'a ScalarsetLayout,
    layout: &'a ScalarsetLayout,
    mode: CmpMode,
    scratch: &mut RefineScratch,
) -> EResult<DetOutcome<'a>> {
    if entries.is_empty() || !has_unpinned_atom(v, layout, fg, part) {
        return Ok(DetOutcome::Done);
    }
    let Some(g) = single_factor_fcn_domain(entries, dom_l, fg, &mut scratch.in_set, &mut scratch.payload_idx) else {
        return Ok(DetOutcome::NeedBranch(vec![(v, layout)]));
    };
    if entries.len() < fg.factors[g].keys.len() {
        part.split_by_pred(fg, g, |k| scratch.in_set[k], &mut scratch.sort_scratch);
    }
    let payloads_have_unpinned = (0..entries.len()).any(|i| has_unpinned_atom(entries.payload(i), rng_l, fg, part));
    if !payloads_have_unpinned {
        let payloads_have_moved = (0..entries.len()).any(|i| has_any_moved_atom(entries.payload(i), rng_l, fg));
        let RefineScratch { in_set, payload_idx, sort_scratch, img_buf } = scratch;
        if !payloads_have_moved {
            part.try_refine_by_cmp(
                fg,
                g,
                |k| in_set[k],
                |k1, k2| mode.cmp(entries.payload(payload_idx[k1 as usize].unwrap()), entries.payload(payload_idx[k2 as usize].unwrap())),
                sort_scratch,
            )?;
        } else {
            part.fill_img_vec(fg, img_buf);
            let pmap = PermMap::Table(fg, img_buf);
            part.try_refine_by_cmp(
                fg,
                g,
                |k| in_set[k],
                |k1, k2| {
                    cmp_images_mode(
                        mode,
                        pmap,
                        entries.payload(payload_idx[k1 as usize].unwrap()),
                        pmap,
                        entries.payload(payload_idx[k2 as usize].unwrap()),
                        rng_l,
                    )
                },
                sort_scratch,
            )?;
        }
        return Ok(DetOutcome::Done);
    }
    let off = fg.factors[g].offset;
    let n = fg.factors[g].keys.len();
    let dom = part.dom();
    let block_lo = part.block_lo();
    let block_hi = part.block_hi();
    let all_dom_pinned = (0..n).all(|pos| !scratch.in_set[dom[off + pos] as usize] || block_hi[off + pos] - block_lo[off + pos] == 1);
    if all_dom_pinned {
        let tgt = part.tgt();
        let mut ordered_vals: Vec<(u16, &'a Value)> = Vec::with_capacity(entries.len());
        for pos in 0..n {
            let k = dom[off + pos] as usize;
            if let Some(pi) = scratch.payload_idx[k] {
                ordered_vals.push((tgt[off + pos], entries.payload(pi)));
            }
        }
        ordered_vals.sort_unstable_by_key(|&(t, _)| t);
        for (idx, &(_, val)) in ordered_vals.iter().enumerate() {
            if part.is_complete() {
                return Ok(DetOutcome::Done);
            }
            match refine_deterministic(fg, part, val, rng_l, mode, scratch)? {
                DetOutcome::Done => {}
                DetOutcome::NeedBranch(mut pending) => {
                    pending.extend(ordered_vals[idx + 1..].iter().map(|&(_, x)| (x, rng_l)));
                    return Ok(DetOutcome::NeedBranch(pending));
                }
            }
        }
        return Ok(DetOutcome::Done);
    }
    // Identity-on-domain (`[k \in D |-> k]`) and self-equivariant payloads
    // (`[k \in D |-> [id |-> k, ...]]`): every permutation preserving the
    // domain-refined partition gives the exact same image; retain 1 partition!
    if is_block_self_equivariant(fg, part, g, entries, dom_l, rng_l, &scratch.in_set, &scratch.payload_idx) {
        return Ok(DetOutcome::Done);
    }
    Ok(DetOutcome::NeedBranch(vec![(v, layout)]))
}

/// Minimize `v` starting from a single `part`, returning all minimal refined
/// partitions that achieve the exact minimum image of `v` under `mode`.
fn minimize_single_value(
    fg: &FactorizedGroup,
    mut part: Partition,
    v: &Value,
    layout: &ScalarsetLayout,
    mode: CmpMode,
) -> EResult<Vec<Partition>> {
    let mut scratch = RefineScratch::default();
    match refine_deterministic(fg, &mut part, v, layout, mode, &mut scratch)? {
        DetOutcome::Done => Ok(vec![part]),
        DetOutcome::NeedBranch(pending) => {
            let mut cands = vec![part];
            for (item, item_l) in pending {
                cands = minimize_across_candidates(fg, cands, item, item_l, mode)?;
            }
            Ok(cands)
        }
    }
}

/// Result of lex-short-circuiting minimization of a payload against an upper
/// bound `(best_img, best_val)`:
/// - `Pruned`: every completion is strictly `Greater` than `best_val` (already
///   decided at an earlier `Tuple`/`Record` component without touching later
///   components).
/// - `Kept`: minimal refined partitions with image `<= best_val`.
enum BoundedMin {
    Pruned,
    Kept { parts: Vec<Partition>, strictly_less: bool },
}

/// Minimize `payload` starting from `part`, short-circuiting through nested
/// `Tuple`/`Record` components and length mismatches against `(best_img, best_val)`
/// before refining any subsequent component.
fn minimize_bounded(
    fg: &FactorizedGroup,
    part: Partition,
    payload: &Value,
    layout: &ScalarsetLayout,
    bound: Option<(&[u16], &Value)>,
    mode: CmpMode,
) -> EResult<BoundedMin> {
    let Some((best_img, best_val)) = bound else {
        return Ok(BoundedMin::Kept { parts: minimize_single_value(fg, part, payload, layout, mode)?, strictly_less: true });
    };
    match (payload, best_val) {
        (Value::Tuple(es), Value::Tuple(bs))
            if layout.select_for_value(payload).tuple_int_key_range().is_none()
                && layout.select_for_value(best_val).tuple_int_key_range().is_none() =>
        {
            match es.len().cmp(&bs.len()) {
                Ordering::Greater => Ok(BoundedMin::Pruned),
                Ordering::Less => {
                    Ok(BoundedMin::Kept { parts: minimize_single_value(fg, part, payload, layout, mode)?, strictly_less: true })
                }
                Ordering::Equal => {
                    let mut cands = vec![part];
                    let mut less = false;
                    for (i, (e, b)) in es.iter().zip(bs.iter()).enumerate() {
                        let el = layout.tuple_elem(i, es.len());
                        if !less {
                            match minimize_bounded_candidates(fg, cands, e, el, best_img, b, mode)? {
                                BoundedMin::Pruned => return Ok(BoundedMin::Pruned),
                                BoundedMin::Kept { parts, strictly_less } => {
                                    cands = parts;
                                    less = strictly_less;
                                }
                            }
                        } else {
                            cands = minimize_across_candidates(fg, cands, e, el, mode)?;
                        }
                    }
                    Ok(BoundedMin::Kept { parts: cands, strictly_less: less })
                }
            }
        }
        (Value::Record(rs), Value::Record(bs)) => {
            let mut hdr = rs.len().cmp(&bs.len());
            if hdr == Ordering::Equal {
                for ((f1, _), (f2, _)) in rs.iter().zip(bs.iter()) {
                    hdr = f1.cmp(f2);
                    if hdr != Ordering::Equal {
                        break;
                    }
                }
            }
            match hdr {
                Ordering::Greater => Ok(BoundedMin::Pruned),
                Ordering::Less => {
                    Ok(BoundedMin::Kept { parts: minimize_single_value(fg, part, payload, layout, mode)?, strictly_less: true })
                }
                Ordering::Equal => {
                    let mut cands = vec![part];
                    let mut less = false;
                    for ((f, e), (_, b)) in rs.iter().zip(bs.iter()) {
                        let fl = layout.record_field(*f, rs);
                        if !less {
                            match minimize_bounded_candidates(fg, cands, e, fl, best_img, b, mode)? {
                                BoundedMin::Pruned => return Ok(BoundedMin::Pruned),
                                BoundedMin::Kept { parts, strictly_less } => {
                                    cands = parts;
                                    less = strictly_less;
                                }
                            }
                        } else {
                            cands = minimize_across_candidates(fg, cands, e, fl, mode)?;
                        }
                    }
                    Ok(BoundedMin::Kept { parts: cands, strictly_less: less })
                }
            }
        }
        (Value::Fcn(ps, _), Value::Fcn(bs, _)) if !ps.is_empty() && !bs.is_empty() && ps.len() != bs.len() => {
            if ps.len() > bs.len() {
                Ok(BoundedMin::Pruned)
            } else {
                Ok(BoundedMin::Kept { parts: minimize_single_value(fg, part, payload, layout, mode)?, strictly_less: true })
            }
        }
        (Value::Set(xs), Value::Set(ys)) if xs.len() != ys.len() => {
            if xs.len() > ys.len() {
                Ok(BoundedMin::Pruned)
            } else {
                Ok(BoundedMin::Kept { parts: minimize_single_value(fg, part, payload, layout, mode)?, strictly_less: true })
            }
        }
        _ => {
            let parts = minimize_single_value(fg, part, payload, layout, mode)?;
            let mut cur_img = Vec::new();
            parts[0].fill_img_vec(fg, &mut cur_img);
            match cmp_images_mode(mode, PermMap::Table(fg, &cur_img), payload, PermMap::Table(fg, best_img), best_val, layout)? {
                Ordering::Greater => Ok(BoundedMin::Pruned),
                Ordering::Less => Ok(BoundedMin::Kept { parts, strictly_less: true }),
                Ordering::Equal => Ok(BoundedMin::Kept { parts, strictly_less: false }),
            }
        }
    }
}

/// Apply `minimize_bounded` across a set of tied candidate partitions, keeping
/// only those achieving the global minimum `<= best_val` on `elem`.
fn minimize_bounded_candidates(
    fg: &FactorizedGroup,
    candidates: Vec<Partition>,
    elem: &Value,
    layout: &ScalarsetLayout,
    best_img: &[u16],
    best_elem: &Value,
    mode: CmpMode,
) -> EResult<BoundedMin> {
    let mut best_parts: Vec<Partition> = Vec::new();
    let mut cur_best_img: Vec<u16> = Vec::new();
    let mut cand_img: Vec<u16> = Vec::new();
    let mut strictly_less = false;

    for part in candidates {
        let bound = if strictly_less { (cur_best_img.as_slice(), elem) } else { (best_img, best_elem) };
        match minimize_bounded(fg, part, elem, layout, Some(bound), mode)? {
            BoundedMin::Pruned => {}
            BoundedMin::Kept { parts, strictly_less: beat } => {
                if beat {
                    parts[0].fill_img_vec(fg, &mut cur_best_img);
                    best_parts = parts;
                    strictly_less = true;
                } else if best_parts.is_empty() {
                    parts[0].fill_img_vec(fg, &mut cur_best_img);
                    best_parts = parts;
                } else {
                    parts[0].fill_img_vec(fg, &mut cand_img);
                    match cmp_images_mode(mode, PermMap::Table(fg, &cand_img), elem, PermMap::Table(fg, &cur_best_img), elem, layout)? {
                        Ordering::Greater => {}
                        Ordering::Equal => best_parts.extend(parts),
                        Ordering::Less => {
                            std::mem::swap(&mut cur_best_img, &mut cand_img);
                            best_parts = parts;
                            strictly_less = true;
                        }
                    }
                }
            }
        }
    }
    if best_parts.is_empty() {
        Ok(BoundedMin::Pruned)
    } else {
        Ok(BoundedMin::Kept { parts: best_parts, strictly_less })
    }
}

/// Given `candidates` that all tie on earlier variables, refine and prune to
/// the subset achieving the global minimum image of `v` under `mode`.
pub(super) fn minimize_across_candidates(
    fg: &FactorizedGroup,
    candidates: Vec<Partition>,
    v: &Value,
    layout: &ScalarsetLayout,
    mode: CmpMode,
) -> EResult<Vec<Partition>> {
    match v {
        Value::Tuple(es) if layout.select_for_value(v).tuple_int_key_range().is_none() => {
            let mut cands = candidates;
            for (i, e) in es.iter().enumerate() {
                if cands.len() == 1 && cands[0].is_complete() {
                    break;
                }
                cands = minimize_across_candidates(fg, cands, e, layout.tuple_elem(i, es.len()), mode)?;
            }
            return Ok(cands);
        }
        Value::Record(fs) => {
            let mut cands = candidates;
            for (f, e) in fs.iter() {
                if cands.len() == 1 && cands[0].is_complete() {
                    break;
                }
                cands = minimize_across_candidates(fg, cands, e, layout.record_field(*f, fs), mode)?;
            }
            return Ok(cands);
        }
        Value::Bool(_) | Value::Interval(..) => return Ok(candidates),
        Value::Int(_) if !layout.is_int_key() => return Ok(candidates),
        _ => {}
    }

    let mut best_parts: Vec<Partition> = Vec::new();
    let mut best_img: Vec<u16> = Vec::new();
    let mut cur_img: Vec<u16> = Vec::new();
    let mut best_order: Option<ImageOrder> = None;
    let mut scratch = RefineScratch::default();

    for mut part in candidates {
        let refined = match refine_deterministic(fg, &mut part, v, layout, mode, &mut scratch)? {
            DetOutcome::Done => vec![part],
            DetOutcome::NeedBranch(pending) => {
                if pending.len() == 1 && std::ptr::eq(pending[0].0, v) {
                    branch_single_value(fg, part, v, layout, mode)?
                } else {
                    let mut sub = vec![part];
                    for (item, item_l) in pending {
                        sub = minimize_across_candidates(fg, sub, item, item_l, mode)?;
                    }
                    sub
                }
            }
        };
        if refined.is_empty() {
            continue;
        }
        if best_parts.is_empty() {
            refined[0].fill_img_vec(fg, &mut best_img);
            best_parts = refined;
            best_order = None;
            continue;
        }
        refined[0].fill_img_vec(fg, &mut cur_img);
        match cmp_images_with_mode(mode, PermMap::Table(fg, &cur_img), v, PermMap::Table(fg, &best_img), v, layout, &mut best_order)? {
            Ordering::Greater => {}
            Ordering::Equal => best_parts.extend(refined),
            Ordering::Less => {
                std::mem::swap(&mut best_img, &mut cur_img);
                best_parts = refined;
                best_order = None;
            }
        }
    }
    Ok(best_parts)
}

/// Branch-and-bound minimization of a single irreducible value `v` starting
/// from `part`: dispatches key-domain functions to slot-by-slot Case A and
/// arbitrary recursive values to active-atom Case B.
fn branch_single_value(
    fg: &FactorizedGroup,
    part: Partition,
    v: &Value,
    layout: &ScalarsetLayout,
    mode: CmpMode,
) -> EResult<Vec<Partition>> {
    match v {
        Value::Fcn(ps, _) => {
            let (dom_l, rng_l) = layout.fcn_parts();
            let entries = FcnEntries::Pairs(ps);
            let mut in_dom = Vec::new();
            let mut payload_idx = Vec::new();
            if let Some(g) = single_factor_fcn_domain(entries, dom_l, fg, &mut in_dom, &mut payload_idx) {
                return branch_keyed_fcn(fg, part, g, entries, rng_l, &in_dom, &payload_idx, mode);
            }
        }
        Value::Tuple(es) => {
            if let Some(rng_l) = layout.select_for_value(v).tuple_int_key_range() {
                let entries = FcnEntries::Tuple(es);
                let mut in_dom = Vec::new();
                let mut payload_idx = Vec::new();
                if let Some(g) = single_factor_fcn_domain(entries, &ScalarsetLayout::IntKey, fg, &mut in_dom, &mut payload_idx) {
                    return branch_keyed_fcn(fg, part, g, entries, rng_l, &in_dom, &payload_idx, mode);
                }
            }
        }
        _ => {}
    }
    branch_general_value(fg, part, v, layout, mode)
}

/// Read-only context for Case A (`[D -> payload]` slot-by-slot DFS).
struct FcnCtx<'c, 'v> {
    fg: &'c FactorizedGroup,
    g: usize,
    entries: FcnEntries<'v>,
    range_layout: &'c ScalarsetLayout,
    payload_idx: &'c [Option<usize>],
    dom_slots: Vec<u16>,
    mode: CmpMode,
}

/// Best complete assignment tracked across Case A DFS.
struct FcnBest<'v> {
    epoch: u64,
    rep_img: Vec<u16>,
    slot_payloads: Vec<&'v Value>,
    parts: Vec<Partition>,
}

/// Case A: slot-by-slot lex-leader branch-and-bound for `Value::Fcn` (or an
/// `IntKey`-domain `Value::Tuple`) with domain `D \subseteq K_g` and payloads
/// containing unpinned atoms.
#[allow(clippy::too_many_arguments)]
fn branch_keyed_fcn<'v>(
    fg: &FactorizedGroup,
    part: Partition,
    g: usize,
    entries: FcnEntries<'v>,
    range_layout: &ScalarsetLayout,
    in_dom: &[bool],
    payload_idx: &[Option<usize>],
    mode: CmpMode,
) -> EResult<Vec<Partition>> {
    let off = fg.factors[g].offset;
    let n = fg.factors[g].keys.len();
    let dom = part.dom();
    let tgt = part.tgt();
    let mut dom_slots: Vec<u16> = Vec::with_capacity(entries.len());
    for pos in 0..n {
        if in_dom[dom[off + pos] as usize] {
            dom_slots.push(tgt[off + pos]);
        }
    }
    dom_slots.sort_unstable();

    let ctx = FcnCtx { fg, g, entries, range_layout, payload_idx, dom_slots, mode };
    let mut cur_payloads: Vec<&'v Value> = Vec::with_capacity(ctx.dom_slots.len());
    let mut best: Option<FcnBest<'v>> = None;
    fcn_dfs(&ctx, part, 0, None, &mut cur_payloads, &mut best)?;
    Ok(best.map_or_else(Vec::new, |b| b.parts))
}

/// Compare the longest prefix of `a` and `b` whose ordering is invariant
/// across all completions of `part` (lengths, record field names, and leading
/// `Tuple`/`Record` components containing no unpinned atoms).
///
/// Returns `Some(ord)` only when every completion of `part` yields that exact
/// `Ordering`, and `None` as soon as an unpinned component makes the ordering
/// completion-dependent.
fn cmp_fixed_prefix(
    mode: CmpMode,
    fg: &FactorizedGroup,
    part: &Partition,
    pmap: PermMap<'_>,
    a: &Value,
    b: &Value,
    layout: &ScalarsetLayout,
) -> tlx_value::Result<Option<Ordering>> {
    if !has_unpinned_atom(a, layout, fg, part) && !has_unpinned_atom(b, layout, fg, part) {
        return cmp_images_mode(mode, pmap, a, pmap, b, layout).map(Some);
    }
    match (a, b) {
        (Value::Tuple(es), Value::Tuple(bs)) => {
            let c = es.len().cmp(&bs.len());
            if c != Ordering::Equal {
                return Ok(Some(c));
            }
            if layout.select_for_value(a).tuple_int_key_range().is_some() || layout.select_for_value(b).tuple_int_key_range().is_some() {
                return Ok(None);
            }
            for (i, (x, y)) in es.iter().zip(bs.iter()).enumerate() {
                match cmp_fixed_prefix(mode, fg, part, pmap, x, y, layout.tuple_elem(i, es.len()))? {
                    Some(Ordering::Equal) => {}
                    other => return Ok(other),
                }
            }
            Ok(Some(Ordering::Equal))
        }
        (Value::Record(rs), Value::Record(bs)) => {
            let c = rs.len().cmp(&bs.len());
            if c != Ordering::Equal {
                return Ok(Some(c));
            }
            for ((f1, _), (f2, _)) in rs.iter().zip(bs.iter()) {
                let c = f1.cmp(f2);
                if c != Ordering::Equal {
                    return Ok(Some(c));
                }
            }
            for ((f, x), (_, y)) in rs.iter().zip(bs.iter()) {
                match cmp_fixed_prefix(mode, fg, part, pmap, x, y, layout.record_field(*f, rs))? {
                    Some(Ordering::Equal) => {}
                    other => return Ok(other),
                }
            }
            Ok(Some(Ordering::Equal))
        }
        (Value::Fcn(ps, _), Value::Fcn(qs, _)) if !ps.is_empty() && !qs.is_empty() => {
            let c = ps.len().cmp(&qs.len());
            Ok((c != Ordering::Equal).then_some(c))
        }
        (Value::Set(xs), Value::Set(ys)) => {
            let c = xs.len().cmp(&ys.len());
            Ok((c != Ordering::Equal).then_some(c))
        }
        _ => Ok(None),
    }
}

/// Filter `items` to keep every candidate that is not strictly dominated by
/// another candidate's completion-invariant fixed prefix (discarding only
/// proven losers before touching their unpinned tails).
fn filter_min_fixed_prefix<'v, T>(
    ctx: &FcnCtx<'_, 'v>,
    part: &Partition,
    items: Vec<T>,
    payload_of: impl Fn(&T) -> &'v Value,
) -> EResult<Vec<T>> {
    if items.len() <= 1 {
        return Ok(items);
    }
    let mut img = Vec::new();
    part.fill_img_vec(ctx.fg, &mut img);
    let pmap = PermMap::Table(ctx.fg, &img);
    let mut kept: Vec<T> = Vec::with_capacity(items.len());
    for item in items {
        let mut dominated = false;
        let mut i = 0;
        while i < kept.len() {
            match cmp_fixed_prefix(ctx.mode, ctx.fg, part, pmap, payload_of(&item), payload_of(&kept[i]), ctx.range_layout)? {
                Some(Ordering::Greater) => {
                    dominated = true;
                    break;
                }
                Some(Ordering::Less) => {
                    kept.remove(i);
                }
                Some(Ordering::Equal) | None => {
                    i += 1;
                }
            }
        }
        if !dominated {
            kept.push(item);
        }
    }
    Ok(kept)
}

fn fcn_dfs<'v>(
    ctx: &FcnCtx<'_, 'v>,
    part: Partition,
    slot_idx: usize,
    beat_epoch: Option<u64>,
    cur_payloads: &mut Vec<&'v Value>,
    best: &mut Option<FcnBest<'v>>,
) -> EResult<()> {
    if slot_idx == ctx.dom_slots.len() {
        let strictly_less = match best {
            None => true,
            Some(b) => beat_epoch == Some(b.epoch),
        };
        if strictly_less {
            let next_epoch = best.as_ref().map_or(1, |b| b.epoch + 1);
            let mut rep_img = Vec::new();
            part.fill_img_vec(ctx.fg, &mut rep_img);
            *best = Some(FcnBest { epoch: next_epoch, rep_img, slot_payloads: cur_payloads.clone(), parts: vec![part] });
        } else {
            best.as_mut().unwrap().parts.push(part);
        }
        return Ok(());
    }

    let off = ctx.fg.factors[ctx.g].offset;
    let n = ctx.fg.factors[ctx.g].keys.len();
    let target_t = ctx.dom_slots[slot_idx];
    let pos = (0..n).find(|&p| part.tgt()[off + p] == target_t).expect("target slot exists");
    let lo = part.block_lo()[off + pos] as usize;
    let hi = part.block_hi()[off + pos] as usize;

    if hi - lo == 1 {
        let k = part.dom()[off + lo] as usize;
        let payload = ctx.entries.payload(ctx.payload_idx[k].unwrap());
        return fcn_step_run(ctx, part, slot_idx, 1, payload, beat_epoch, cur_payloads, best);
    }

    let block_len = hi - lo;
    let contiguous = pos == lo
        && slot_idx + block_len <= ctx.dom_slots.len()
        && ctx.dom_slots[slot_idx..slot_idx + block_len] == part.tgt()[off + lo..off + hi];
    let can_bulk = contiguous
        && (lo..hi).all(|p| {
            let val = ctx.entries.payload(ctx.payload_idx[part.dom()[off + p] as usize].unwrap());
            !matches!(val, Value::LazySet(_) | Value::LazyFcn(_)) && !has_unpinned_in_factor(val, ctx.range_layout, ctx.fg, &part, ctx.g)
        });
    if can_bulk {
        let mut classes: Vec<(Vec<u16>, &'v Value)> = Vec::new();
        for p in lo..hi {
            let k = part.dom()[off + p];
            let val = ctx.entries.payload(ctx.payload_idx[k as usize].unwrap());
            if let Some((keys, _)) = classes.iter_mut().find(|(_, rep)| {
                self_comparison_is_inert(val) && self_comparison_is_inert(rep) && try_total_cmp(val, rep).ok() == Some(Ordering::Equal)
            }) {
                keys.push(k);
            } else {
                classes.push((vec![k], val));
            }
        }
        let classes = filter_min_fixed_prefix(ctx, &part, classes, |(_, p)| p)?;
        for (keys, payload) in classes {
            let mut next_part = part.clone();
            next_part.bulk_place_first(ctx.fg, ctx.g, lo, &keys);
            fcn_step_run(ctx, next_part, slot_idx, keys.len(), payload, beat_epoch, cur_payloads, best)?;
        }
        return Ok(());
    }

    let keys: Vec<u16> = part.dom()[off + lo..off + hi].to_vec();
    let keys = filter_min_fixed_prefix(ctx, &part, keys, |&k| ctx.entries.payload(ctx.payload_idx[k as usize].unwrap()))?;
    for k in keys {
        let mut next_part = part.clone();
        next_part.pin_to_slot(ctx.fg, ctx.g, k as usize, pos);
        let payload = ctx.entries.payload(ctx.payload_idx[k as usize].unwrap());
        fcn_step_run(ctx, next_part, slot_idx, 1, payload, beat_epoch, cur_payloads, best)?;
    }
    Ok(())
}

/// Minimize `payload` across `run_len` consecutive output slots starting at
/// `slot_idx`, short-circuiting through nested `Tuple`/`Record` payloads against
/// `best` before refining later components or recursing into `slot_idx + run_len`.
#[allow(clippy::too_many_arguments)] // single internal DFS step carrying branch state
fn fcn_step_run<'v>(
    ctx: &FcnCtx<'_, 'v>,
    part: Partition,
    slot_idx: usize,
    run_len: usize,
    payload: &'v Value,
    beat_epoch: Option<u64>,
    cur_payloads: &mut Vec<&'v Value>,
    best: &mut Option<FcnBest<'v>>,
) -> EResult<()> {
    let mut next_beat = beat_epoch;
    let sub_parts = match best.as_ref() {
        Some(b) if beat_epoch != Some(b.epoch) => {
            match minimize_bounded(ctx.fg, part, payload, ctx.range_layout, Some((&b.rep_img, b.slot_payloads[slot_idx])), ctx.mode)? {
                BoundedMin::Pruned => return Ok(()),
                BoundedMin::Kept { parts, strictly_less } => {
                    if strictly_less {
                        next_beat = Some(b.epoch);
                    } else if run_len > 1 {
                        let mut cur_img = Vec::new();
                        parts[0].fill_img_vec(ctx.fg, &mut cur_img);
                        for r in 1..run_len {
                            match cmp_images_mode(
                                ctx.mode,
                                PermMap::Table(ctx.fg, &cur_img),
                                payload,
                                PermMap::Table(ctx.fg, &b.rep_img),
                                b.slot_payloads[slot_idx + r],
                                ctx.range_layout,
                            )? {
                                Ordering::Greater => return Ok(()),
                                Ordering::Less => {
                                    next_beat = Some(b.epoch);
                                    break;
                                }
                                Ordering::Equal => {}
                            }
                        }
                    }
                    parts
                }
            }
        }
        _ => minimize_single_value(ctx.fg, part, payload, ctx.range_layout, ctx.mode)?,
    };
    for _ in 0..run_len {
        cur_payloads.push(payload);
    }
    for sp in sub_parts {
        fcn_dfs(ctx, sp, slot_idx + run_len, next_beat, cur_payloads, best)?;
    }
    cur_payloads.truncate(cur_payloads.len() - run_len);
    Ok(())
}

/// True iff every adjacent transposition generating the free blocks of `part`
/// that intersect `active` fixes `v` (`tau(v) == v`). Since adjacent swaps
/// generate `prod_B Sym(B)`, this implies every completion of `part` yields the
/// exact same image of `v`, so `part` itself compactly represents all minimizers
/// while leaving all free blocks open for subsequent variables.
fn is_invariant_under_block_swaps(
    fg: &FactorizedGroup,
    part: &Partition,
    v: &Value,
    layout: &ScalarsetLayout,
    active: &[(usize, usize)],
    mode: CmpMode,
) -> EResult<bool> {
    part.try_all_active_block_swaps(fg, active, |swap_img| {
        Ok(cmp_images_mode(mode, PermMap::Table(fg, swap_img), v, PermMap::Id, v, layout)? == Ordering::Equal)
    })
}

/// Case B: active-atom branch-and-bound for general recursive values (record-key
/// bags, multi-key sets/tuples, `LazySet`, `LazyFcn`). Only branches on unpinned
/// atoms that actually occur in `v`, leaving all other blocks and factors intact.
pub(super) fn branch_general_value(
    fg: &FactorizedGroup,
    part: Partition,
    v: &Value,
    layout: &ScalarsetLayout,
    mode: CmpMode,
) -> EResult<Vec<Partition>> {
    let mut active = Vec::new();
    collect_unpinned_atoms(v, layout, fg, &part, &mut active);
    if active.is_empty() {
        return Ok(vec![part]);
    }
    if is_invariant_under_block_swaps(fg, &part, v, layout, &active, mode)? {
        return Ok(vec![part]);
    }

    struct GenBest {
        img: Vec<u16>,
        order: Option<ImageOrder>,
        parts: Vec<Partition>,
    }

    let mut best: Option<GenBest> = None;
    let mut cur_img = Vec::new();
    part.try_for_each_active_completion(fg, &active, |leaf| -> EResult<()> {
        leaf.fill_img_vec(fg, &mut cur_img);
        match &mut best {
            None => best = Some(GenBest { img: cur_img.clone(), order: None, parts: vec![leaf] }),
            Some(b) => {
                match cmp_images_with_mode(mode, PermMap::Table(fg, &cur_img), v, PermMap::Table(fg, &b.img), v, layout, &mut b.order)? {
                    Ordering::Greater => {}
                    Ordering::Equal => b.parts.push(leaf),
                    Ordering::Less => {
                        b.img.clear();
                        b.img.extend_from_slice(&cur_img);
                        b.order = None;
                        b.parts.clear();
                        b.parts.push(leaf);
                    }
                }
            }
        }
        Ok(())
    })?;
    Ok(best.map_or_else(Vec::new, |b| b.parts))
}

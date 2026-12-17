//! SYMMETRY sets: permutations of model values.
//!
//! When the declared or automatically inferred `SYMMETRY` group is a disjoint
//! product of full symmetric groups `S_{n_1} x ... x S_{n_k}` over pairwise-
//! disjoint model-value sets `K_g`, canonicalization runs partition refinement
//! and lex-leader backtracking (`factor`, `refine`) instead of closing and
//! scanning all `|G|` explicit permutations. Arbitrary non-full subgroups
//! (cyclic, alternating, diagonal, non-bijective, or mixed model-value types)
//! retain the explicit `Vec<FastPerm>` fallback.

mod bag_cache;
mod factor;
mod refine;
mod semi;
#[cfg(test)]
mod tests;

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock};

use tlx_base::partition::{Partition, INLINE_KEYS};
use tlx_value::order::{cmp_tlc, try_total_cmp};
#[cfg(test)]
use tlx_value::Sym;
use tlx_value::{ops, ScalarsetLayout, SymAtom, Value};

use crate::error::{EResult, EvalError};

use bag_cache::{narrow_explicit_candidates, BagCache};
pub(in crate::model) use factor::symmetry_group;
use factor::{decompose_semi_factorized, recognize_disjoint_factors, FactorizedGroup, FallbackOrder};
#[cfg(test)]
use refine::branch_general_value;
use refine::{
    has_any_moved_atom, is_orbit_cmp_safe, is_orbit_cmp_safe_by, minimize_across_candidates, refine_deterministic, DetOutcome,
    FactorScratch,
};
use semi::{choose_semi_factorized_lazy_ordered, SemiFactorizedGroup};

/// A permutation of model values: maps each moved model value to its image
/// (fixed points are left out).
pub(super) type Perm = HashMap<SymAtom, Value>;

/// Largest group order for which `InterpModel::symmetry_maps()` materializes
/// explicit `Perm` maps on demand (for `tlx-compile`). Larger disjoint products
/// stay purely factorized without enumerating `|G|`.
const MAX_MATERIALIZED_ORDER: u128 = 720;

/// Functions and sets with at most this many elements are compared with
/// their images without building them (`cmp_images`).
const MAX_KEYS: usize = 64;

/// Comparison order used when selecting the least orbit representative.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CmpMode {
    /// TLC's `compareTo` (`cmp_tlc`), reporting errors on incomparable values.
    Tlc,
    /// Total structural order (`try_total_cmp`), used for projected orbits with
    /// internal sentinels that may have different types from retained values.
    Total,
}

impl CmpMode {
    #[inline]
    fn cmp(self, a: &Value, b: &Value) -> tlx_value::Result<Ordering> {
        match self {
            CmpMode::Tlc => cmp_tlc(a, b),
            CmpMode::Total => try_total_cmp(a, b),
        }
    }
}

/// A permutation in a form fast to apply: the moved model values (by
/// symbol id) and their images.
#[derive(Clone)]
pub(super) struct FastPerm(pub(super) Vec<(u64, Value)>);

impl FastPerm {
    pub(super) fn new(p: &Perm) -> FastPerm {
        FastPerm(p.iter().map(|(k, v)| (k.compact_key(), v.clone())).collect())
    }

    #[inline]
    fn get(&self, m: SymAtom) -> Option<&Value> {
        let id = m.compact_key();
        self.0.iter().find(|(k, _)| *k == id).map(|(_, v)| v)
    }

    /// The images of the model values `support` (symbol ids) into `out`,
    /// for telling apart the permutations that act differently on them;
    /// false if one is not a model value.
    fn images(&self, support: &[u64], out: &mut Vec<u64>) -> bool {
        out.clear();
        for &id in support {
            out.push(match self.0.iter().find(|(k, _)| *k == id) {
                Some((_, image)) => match SymAtom::from_any_value(image) {
                    Some(atom) => atom.compact_key(),
                    None => return false,
                },
                None => id,
            });
        }
        true
    }

    /// The image of `v` under the permutation, or `None` when `v` contains
    /// no moved model value (so unchanged subvalues are shared, not rebuilt).
    pub(super) fn apply(&self, v: &Value) -> tlx_value::Result<Option<Value>> {
        ops::permute_shared(v, &|m| self.get(m).cloned())
    }

    /// Position-directed image of `v` under `self`, permuting `Value::Int`
    /// only at `ScalarsetLayout::IntKey` positions.
    pub(super) fn apply_with_layout(&self, v: &Value, layout: &ScalarsetLayout) -> tlx_value::Result<Option<Value>> {
        if !layout.has_int_key() {
            return self.apply(v);
        }
        ops::permute_shared_with_layout(v, layout, &|m| self.get(m).cloned())
    }
}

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

/// A permutation view used during zero-allocation `cmp_images_mode`.
#[derive(Clone, Copy)]
enum PermMap<'a> {
    Id,
    Fast(&'a FastPerm),
    /// Direct factorized key-index -> target-index lookup table.
    Table(&'a FactorizedGroup, &'a [u16]),
    /// Support-disjoint semi-factorized `(coset, factor_img)` product.
    Semi(&'a FastPerm, &'a FactorizedGroup, &'a [u16]),
}

impl<'a> PermMap<'a> {
    #[inline]
    fn from_semi(coset: Option<&'a FastPerm>, fg: &'a FactorizedGroup, img: Option<&'a [u16]>) -> Self {
        match (coset, img) {
            (None, None) => PermMap::Id,
            (Some(h), None) => PermMap::Fast(h),
            (None, Some(f)) => PermMap::Table(fg, f),
            (Some(h), Some(f)) => PermMap::Semi(h, fg, f),
        }
    }

    #[inline]
    fn is_id(self) -> bool {
        matches!(self, PermMap::Id)
    }

    #[inline]
    fn get(self, m: SymAtom) -> Option<&'a Value> {
        match self {
            PermMap::Id => None,
            PermMap::Fast(p) => p.get(m),
            PermMap::Table(fg, img) => fg.map_atom(m, img),
            PermMap::Semi(h, fg, img) => h.get(m).or_else(|| fg.map_atom(m, img)),
        }
    }

    fn apply(self, v: &Value) -> tlx_value::Result<Option<Value>> {
        match self {
            PermMap::Id => Ok(None),
            PermMap::Fast(p) => p.apply(v),
            PermMap::Table(..) | PermMap::Semi(..) => ops::permute_shared(v, &|m| self.get(m).cloned()),
        }
    }

    fn apply_with_layout(self, v: &Value, layout: &ScalarsetLayout) -> tlx_value::Result<Option<Value>> {
        if !layout.has_int_key() {
            return self.apply(v);
        }
        match self {
            PermMap::Id => Ok(None),
            PermMap::Fast(p) => p.apply_with_layout(v, layout),
            PermMap::Table(..) | PermMap::Semi(..) => ops::permute_shared_with_layout(v, layout, &|m| self.get(m).cloned()),
        }
    }
}

/// Whether `v` is eligible for `BagCache` (non-empty record-key bag with at
/// most `MAX_KEYS` entries).
fn is_record_key_bag(v: &Value) -> bool {
    matches!(v, Value::Fcn(ps, _) if !ps.is_empty() && ps.len() <= MAX_KEYS && ps.iter().all(|(k, _)| matches!(k, Value::Record(_))))
}

/// `cmp_tlc(p(a), q(b))` (or `try_total_cmp` when `mode == CmpMode::Total`),
/// comparing component by component without building the images where their
/// structure follows from `a` and `b`.
fn cmp_images_mode(mode: CmpMode, p: PermMap, a: &Value, q: PermMap, b: &Value, layout: &ScalarsetLayout) -> tlx_value::Result<Ordering> {
    #[cfg(test)]
    CMP_CALLS.with(|n| n.set(n.get() + 1));
    if a.is_empty_fcn() || b.is_empty_fcn() {
        return cmp_built(mode, p, a, q, b, layout);
    }
    let scalar = |v: &Value| matches!(v, Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Interval(..));
    match (a, b) {
        (Value::ModelValue(m), Value::ModelValue(n)) => {
            mode.cmp(atom_image(p, SymAtom::Model(*m), a), atom_image(q, SymAtom::Model(*n), b))
        }
        (Value::Str(m), Value::Str(n)) => mode.cmp(atom_image(p, SymAtom::Str(*m), a), atom_image(q, SymAtom::Str(*n), b)),
        (Value::Int(m), Value::Int(n)) if layout.is_int_key() => {
            let am = i32::try_from(*m).ok().map_or(a, |i| atom_image(p, SymAtom::Int(i), a));
            let bn = i32::try_from(*n).ok().map_or(b, |i| atom_image(q, SymAtom::Int(i), b));
            mode.cmp(am, bn)
        }
        _ if scalar(a) && scalar(b) => {
            if matches!(a, Value::Str(_))
                || matches!(b, Value::Str(_))
                || (layout.is_int_key() && (matches!(a, Value::Int(_)) || matches!(b, Value::Int(_))))
            {
                cmp_built(mode, p, a, q, b, layout)
            } else {
                mode.cmp(a, b)
            }
        }
        (Value::Tuple(t), Value::Tuple(u)) => {
            if t.len() != u.len() {
                return Ok(t.len().cmp(&u.len()));
            }
            if layout.select_for_value(a).tuple_int_key_range().is_some() || layout.select_for_value(b).tuple_int_key_range().is_some() {
                return cmp_built(mode, p, a, q, b, layout);
            }
            for (idx, (x, y)) in t.iter().zip(u.iter()).enumerate() {
                let c = cmp_images_mode(mode, p, x, q, y, layout.tuple_elem(idx, t.len()))?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        (Value::Record(r), Value::Record(s)) => {
            if r.len() != s.len() {
                return Ok(r.len().cmp(&s.len()));
            }
            for (x, y) in r.iter().zip(s.iter()) {
                let c = x.0.cmp(&y.0);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            for (x, y) in r.iter().zip(s.iter()) {
                let c = cmp_images_mode(mode, p, &x.1, q, &y.1, layout.record_field(x.0, r))?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        (Value::Fcn(ps, _), Value::Fcn(qs, _)) => {
            if ps.len() != qs.len() {
                return Ok(ps.len().cmp(&qs.len()));
            }
            let (dom_l, rng_l) = layout.fcn_parts();
            let c = cmp_sorted(
                mode,
                p,
                &|i| &ps[i].0,
                Some(&|i| &ps[i].1),
                q,
                &|i| &qs[i].0,
                Some(&|i| &qs[i].1),
                dom_l,
                rng_l,
                ps.len(),
                None,
            )?;
            c.map_or_else(|| cmp_built(mode, p, a, q, b, layout), Ok)
        }
        (Value::Set(xs), Value::Set(ys)) => {
            if xs.len() != ys.len() {
                return Ok(xs.len().cmp(&ys.len()));
            }
            let elem_l = layout.set_elem();
            let c = cmp_sorted(mode, p, &|i| &xs[i], None, q, &|i| &ys[i], None, elem_l, &ScalarsetLayout::Plain, xs.len(), None)?;
            c.map_or_else(|| cmp_built(mode, p, a, q, b, layout), Ok)
        }
        _ => cmp_built(mode, p, a, q, b, layout),
    }
}

/// `cmp_images_mode(mode, p, a, q, b, layout)` where the order of the images
/// under `q` of the elements (keys) of `b` is kept in `qo`.
fn cmp_images_with_mode(
    mode: CmpMode,
    p: PermMap,
    a: &Value,
    q: PermMap,
    b: &Value,
    layout: &ScalarsetLayout,
    qo: &mut Option<ImageOrder>,
) -> tlx_value::Result<Ordering> {
    let c = match (a, b) {
        (Value::Fcn(ps, _), Value::Fcn(qs, _)) if ps.len() == qs.len() && !ps.is_empty() && ps.len() <= MAX_KEYS => {
            let (dom_l, rng_l) = layout.fcn_parts();
            let kb: Keys = &|i| &qs[i].0;
            let ob = qo.get_or_insert_with(|| ImageOrder::new(q, qs.len(), kb, dom_l).expect("at most MAX_KEYS"));
            cmp_sorted(mode, p, &|i| &ps[i].0, Some(&|i| &ps[i].1), q, kb, Some(&|i| &qs[i].1), dom_l, rng_l, ps.len(), Some(ob))?
        }
        (Value::Set(xs), Value::Set(ys)) if xs.len() == ys.len() && ys.len() <= MAX_KEYS => {
            let elem_l = layout.set_elem();
            let kb: Keys = &|i| &ys[i];
            let ob = qo.get_or_insert_with(|| ImageOrder::new(q, ys.len(), kb, elem_l).expect("at most MAX_KEYS"));
            cmp_sorted(mode, p, &|i| &xs[i], None, q, kb, None, elem_l, &ScalarsetLayout::Plain, xs.len(), Some(ob))?
        }
        _ => None,
    };
    match c {
        Some(c) => Ok(c),
        None => cmp_images_mode(mode, p, a, q, b, layout),
    }
}

fn atom_image<'v>(p: PermMap<'v>, m: SymAtom, v: &'v Value) -> &'v Value {
    p.get(m).unwrap_or(v)
}

fn cmp_built(mode: CmpMode, p: PermMap, a: &Value, q: PermMap, b: &Value, layout: &ScalarsetLayout) -> tlx_value::Result<Ordering> {
    let (x, y) = (p.apply_with_layout(a, layout)?, q.apply_with_layout(b, layout)?);
    mode.cmp(x.as_ref().unwrap_or(a), y.as_ref().unwrap_or(b))
}

type Keys<'k, 'v> = &'k dyn Fn(usize) -> &'v Value;

#[allow(clippy::too_many_arguments)] // mode, two (permutation, keys, values) triples, layouts, size and cached order
fn cmp_sorted<'v>(
    mode: CmpMode,
    p: PermMap,
    ka: Keys<'_, 'v>,
    va: Option<Keys<'_, 'v>>,
    q: PermMap,
    kb: Keys<'_, 'v>,
    vb: Option<Keys<'_, 'v>>,
    key_layout: &ScalarsetLayout,
    val_layout: &ScalarsetLayout,
    n: usize,
    ob: Option<&mut ImageOrder>,
) -> tlx_value::Result<Option<Ordering>> {
    let Some(mut oa) = ImageOrder::new(p, n, ka, key_layout) else {
        return Ok(None);
    };
    let mut own;
    let ob = match ob {
        Some(o) => o,
        None => {
            let Some(o) = ImageOrder::new(q, n, kb, key_layout) else {
                return Ok(None);
            };
            own = o;
            &mut own
        }
    };
    for j in 0..n {
        let (i, k) = (oa.at(mode, p, n, ka, key_layout, j)?, ob.at(mode, q, n, kb, key_layout, j)?);
        let c = cmp_images_mode(mode, p, ka(i), q, kb(k), key_layout)?;
        if c != Ordering::Equal {
            return Ok(Some(c));
        }
    }
    if let (Some(va), Some(vb)) = (va, vb) {
        for j in 0..n {
            let c = cmp_images_mode(mode, p, va(oa.src[j] as usize), q, vb(ob.src[j] as usize), val_layout)?;
            if c != Ordering::Equal {
                return Ok(Some(c));
            }
        }
    }
    Ok(Some(Ordering::Equal))
}

/// The order of the images under a permutation of `n` sorted, distinct
/// values: `src[j]` is the index of the value whose image is the `j`th
/// least, known for `j < known`.
struct ImageOrder {
    src: [u8; MAX_KEYS],
    known: usize,
    used: u64,
}

impl ImageOrder {
    fn new(p: PermMap, n: usize, key: Keys, key_layout: &ScalarsetLayout) -> Option<ImageOrder> {
        if n > MAX_KEYS {
            return None;
        }
        let mut o = ImageOrder { src: [0; MAX_KEYS], known: 0, used: 0 };
        for (i, s) in o.src[..n].iter_mut().enumerate() {
            *s = i as u8;
        }
        if p.is_id() {
            o.known = n;
            return Some(o);
        }
        for i in 0..n {
            let j = match key(i) {
                v @ (Value::ModelValue(_) | Value::Str(_)) => match p.get(SymAtom::from_value(v).unwrap()) {
                    None => i,
                    Some(img) => match (0..n).find(|&j| key(j) == img) {
                        Some(j) => j,
                        None => return Some(ImageOrder { src: [0; MAX_KEYS], known: 0, used: 0 }),
                    },
                },
                Value::Int(val) if key_layout.is_int_key() => match i32::try_from(*val).ok().and_then(|iv| p.get(SymAtom::Int(iv))) {
                    None => i,
                    Some(img) => match (0..n).find(|&j| key(j) == img) {
                        Some(j) => j,
                        None => return Some(ImageOrder { src: [0; MAX_KEYS], known: 0, used: 0 }),
                    },
                },
                Value::Bool(_) | Value::Int(_) => i,
                _ => return Some(ImageOrder { src: [0; MAX_KEYS], known: 0, used: 0 }),
            };
            o.src[j] = i as u8;
        }
        o.known = n;
        Some(o)
    }

    fn at(&mut self, mode: CmpMode, p: PermMap, n: usize, key: Keys, key_layout: &ScalarsetLayout, j: usize) -> tlx_value::Result<usize> {
        if j < self.known {
            return Ok(self.src[j] as usize);
        }
        debug_assert_eq!(j, self.known);
        let mut least: Option<usize> = None;
        for i in (0..n).filter(|&i| self.used & (1u64 << i) == 0) {
            let less = match least {
                None => true,
                Some(m) => cmp_images_mode(mode, p, key(i), p, key(m), key_layout)? == Ordering::Less,
            };
            if less {
                least = Some(i);
            }
        }
        let i = least.expect("an unused value");
        self.src[j] = i as u8;
        self.used |= 1u64 << i;
        self.known += 1;
        Ok(i)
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
        perms: Vec<FastPerm>,
        moved: Vec<u64>,
        kind_preserving: bool,
        raw: Vec<Perm>,
    },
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

    #[cfg(test)]
    fn from_factors(factors: Vec<Vec<Sym>>) -> Group {
        let factors = factors.into_iter().map(|keys| keys.into_iter().map(SymAtom::Model).collect()).collect();
        Self::from_factors_with_fallback(factors, FallbackOrder::DisjointFull).unwrap()
    }

    /// Build a group from disjoint full symmetric-group factors, for a
    /// certified reduction that enlarges a declared `SYMMETRY`.
    pub(in crate::model) fn from_factor_sets(factors: Vec<Vec<SymAtom>>) -> EResult<Group> {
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
            id: Self::next_id(),
        })
    }

    /// Build a group from a generator list, recognizing disjoint symmetric-group
    /// products and semi-factorized `H x prod_g Sym(K_g)` direct products
    /// without running full group closure, falling back to explicit closure for
    /// arbitrary subgroups.
    pub(super) fn from_generators(gens: Vec<Perm>) -> EResult<Group> {
        if gens.iter().all(HashMap::is_empty) {
            return Ok(Group::default());
        }
        if let Some(factors) = recognize_disjoint_factors(&gens) {
            let mut fg = FactorizedGroup::new(factors, FallbackOrder::DisjointFull)?;
            let flat_gens: Vec<Vec<u16>> = gens.iter().filter(|p| !p.is_empty()).map(|p| fg.perm_to_img(p)).collect();
            fg.set_fallback(FallbackOrder::ExplicitGens(flat_gens));
            return Ok(Group { kind: GroupKind::Factorized(fg), maps: Arc::new(OnceLock::new()), var_layouts: None, id: Self::next_id() });
        }
        if let Some((raw_cosets, full_factors)) = decompose_semi_factorized(&gens) {
            let semi = SemiFactorizedGroup::new(&gens, raw_cosets, full_factors)?;
            return Ok(Group {
                kind: GroupKind::SemiFactorized(Box::new(semi)),
                maps: Arc::new(OnceLock::new()),
                var_layouts: None,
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

    pub(super) fn set_var_layouts(&mut self, layouts: Option<Vec<ScalarsetLayout>>) {
        self.var_layouts = layouts
            .filter(|ls| ls.iter().any(ScalarsetLayout::has_int_key))
            .map(|ls| ls.into_iter().map(ScalarsetLayout::normalize).collect::<Vec<_>>().into());
    }

    pub(super) fn var_layouts(&self) -> Option<&[ScalarsetLayout]> {
        self.var_layouts.as_deref()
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
        let mut moved: Vec<u64> = perms.iter().flat_map(|p| p.0.iter().map(|(k, _)| *k)).collect();
        moved.sort_unstable();
        moved.dedup();
        let kind_preserving = raw.iter().all(|p| p.iter().all(|(&k, v)| SymAtom::from_any_value(v).is_some_and(|img| k.same_kind(img))));
        Group {
            kind: GroupKind::Explicit { perms, moved, kind_preserving, raw },
            maps: Arc::new(OnceLock::new()),
            var_layouts: None,
            id: Self::next_id(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        matches!(self.kind, GroupKind::Empty)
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
            GroupKind::Explicit { raw, .. } => raw.iter().flat_map(|p| p.keys().copied()).collect(),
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
            GroupKind::Explicit { moved, kind_preserving, .. } => {
                *kind_preserving && is_orbit_cmp_safe_by(v, layout, &|a| moved.binary_search(&a.compact_key()).is_ok())
            }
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
            GroupKind::Explicit { raw, .. } => raw,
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
    /// visits the non-identity permutations (`for_each_perm_tlc_order`). The
    /// interpreter uses this order whenever a TLC comparison may fail, so a
    /// compiled path that decides on encodings must visit permutations the
    /// same way: the first incomparable pair it reaches (and the resulting
    /// evaluation error) depends on it.
    ///
    /// `None` when the group is too large to materialize (no explicit maps).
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
    /// `InterpModel::projected_orbit` when internal sentinels may mix types).
    pub(super) fn least_total_perm(&self, val: &Value) -> EResult<Option<ChosenPerm<'_>>> {
        match &self.kind {
            GroupKind::Empty => Ok(None),
            GroupKind::Factorized(_) | GroupKind::SemiFactorized(_) => {
                let slice = std::slice::from_ref(val);
                self.choose_perm(&mut StateVals::Given(slice), &[0], CmpMode::Total, false)
            }
            GroupKind::Explicit { perms, .. } => {
                let mut best: Option<(usize, Value)> = None;
                for (i, p) in perms.iter().enumerate() {
                    let Some(image) = p.apply(val)? else { continue };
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
            GroupKind::Explicit { perms, moved, .. } => {
                // Explicit groups are small (`<= 720`): compare under `try_total_cmp`.
                let mut best: Option<usize> = None;
                let mut support = Vec::new();
                let mut sv = StateVals::Given(vals);
                let dedup = !collect_support(moved, &mut sv, order, self.var_layouts(), &mut support);
                let mut key = Vec::new();
                let mut seen: Vec<Vec<u64>> = Vec::new();
                'perm: for (pi, p) in perms.iter().enumerate() {
                    if dedup && p.images(&support, &mut key) {
                        if key == support || seen.contains(&key) {
                            continue;
                        }
                        seen.push(key.clone());
                    }
                    let q = best.map_or(PermMap::Id, |q| PermMap::Fast(&perms[q]));
                    for &i in order {
                        match cmp_images_mode(CmpMode::Total, PermMap::Fast(p), &vals[i], q, &vals[i], self.var_layout(i))? {
                            Ordering::Greater => continue 'perm,
                            Ordering::Equal => {}
                            Ordering::Less => {
                                best = Some(pi);
                                continue 'perm;
                            }
                        }
                    }
                }
                Ok(best.map(|i| ChosenPerm::borrowed(&perms[i])))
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
            GroupKind::Explicit { perms, moved, kind_preserving, .. } => {
                self.choose_explicit(perms, moved, *kind_preserving, vals, order, cache_bags)
            }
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
            GroupKind::Explicit { perms, moved, kind_preserving, .. } => {
                debug_assert!(mode == CmpMode::Tlc);
                Ok(self.choose_explicit(perms, moved, *kind_preserving, vals, order, cache_bags)?.map(|i| ChosenPerm::borrowed(&perms[i])))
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
        if mode == CmpMode::Tlc {
            let safe = order.iter().all(|&var| is_orbit_cmp_safe_by(vals.get(var), self.var_layout(var), &|a| semi.is_moved(a)));
            if !safe {
                return choose_semi_factorized_lazy_ordered(semi, vals, order, self.var_layouts());
            }
        }
        let mut best_h: Option<usize> = None;
        let mut best_f: Option<Vec<u16>> =
            match self.choose_factorized(&semi.fg, vals, order, mode, cache_bags, |win| semi.extract_img(win))? {
                FactorChoice::Done(img) => img,
                FactorChoice::FallbackOrdered => {
                    return choose_semi_factorized_lazy_ordered(semi, vals, order, self.var_layouts());
                }
            };

        let mut h_vals = vec![Value::Bool(false); vals.len()];
        for (ci, h) in semi.cosets.iter().enumerate() {
            let mut changed = false;
            for &var in order {
                let v = vals.get(var);
                match h.apply_with_layout(v, self.var_layout(var))? {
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
            let cand_f = match self
                .choose_factorized(&semi.fg, &mut StateVals::Given(&h_vals), order, mode, cache_bags, |win| semi.extract_img(win))?
            {
                FactorChoice::Done(img) => img,
                FactorChoice::FallbackOrdered => {
                    return choose_semi_factorized_lazy_ordered(semi, vals, order, self.var_layouts());
                }
            };
            let cand_pm = PermMap::from_semi(Some(h), &semi.fg, cand_f.as_deref());
            let best_pm = PermMap::from_semi(best_h.map(|bi| &semi.cosets[bi]), &semi.fg, best_f.as_deref());
            for &var in order {
                let v = vals.get(var);
                match cmp_images_mode(mode, cand_pm, v, best_pm, v, self.var_layout(var))? {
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
        let check_cmp_safe = mode == CmpMode::Tlc;
        LEAST_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let LeastBuf { bags, factor, .. } = &mut *b;
            let FactorScratch { part, refine } = factor;
            part.reset(fg);

            let mut cands: Option<Vec<Partition>> = None;

            for &var in order {
                let layout = self.var_layout(var);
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

    fn choose_explicit(
        &self,
        perms: &[FastPerm],
        moved: &[u64],
        kind_preserving: bool,
        vals: &mut StateVals,
        order: &[usize],
        cache_bags: bool,
    ) -> EResult<Option<usize>> {
        LEAST_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let LeastBuf { support, key, seen, orders, bags, .. } = &mut *b;
            support.clear();
            let dedup = !collect_support(moved, vals, order, self.var_layouts(), support);
            if cache_bags && !dedup && kind_preserving && perms.len() >= 5 {
                let is_moved = |a: SymAtom| moved.binary_search(&a.compact_key()).is_ok();
                let bag_pos = order.iter().enumerate().find_map(|(pos, &var)| {
                    let layout = self.var_layout(var);
                    if layout.has_int_key() {
                        return None;
                    }
                    let v = vals.get(var);
                    (is_record_key_bag(v) && has_moved_atom_by(v, layout, &is_moved)).then_some((pos, var))
                });
                if let Some((pos, bag_var)) = bag_pos {
                    // Candidate reordering across variables is only sound when every
                    // variable in `order` is orbit-comparison-safe; otherwise an early
                    // tying permutation could trigger a suffix comparison error in the
                    // ordered walk that a later strictly-smaller bag winner would hide.
                    if order.iter().all(|&var| is_orbit_cmp_safe_by(vals.get(var), self.var_layout(var), &is_moved)) {
                        let prefix = &order[..pos];
                        let suffix = &order[pos + 1..];
                        let mut cands: Option<Vec<Option<usize>>> = None;
                        for &var in prefix {
                            let layout = self.var_layout(var);
                            let v = vals.get(var);
                            if !has_moved_atom_by(v, layout, &is_moved) {
                                continue;
                            }
                            let next = match &cands {
                                Some(cur) => narrow_explicit_candidates(perms, cur, v, layout)?,
                                None => {
                                    let all: Vec<Option<usize>> = std::iter::once(None).chain((0..perms.len()).map(Some)).collect();
                                    narrow_explicit_candidates(perms, &all, v, layout)?
                                }
                            };
                            if next.len() == 1 {
                                return Ok(next[0]);
                            }
                            cands = Some(next);
                        }
                        let v = vals.get(bag_var);
                        let candidates = bags.explicit_candidates(self.id, bag_var, cands.as_deref(), perms, v)?;
                        return break_explicit_ties(self, perms, &candidates, vals, suffix, orders);
                    }
                }
            }
            seen.clear();
            orders.clear();
            orders.resize_with(vals.len(), || None);
            let mut best: Option<usize> = None;
            'perm: for (pi, p) in perms.iter().enumerate() {
                if dedup && p.images(support, key) {
                    if *key == *support || seen.contains(key) {
                        continue;
                    }
                    seen.push(key.clone());
                }
                let q = best.map_or(PermMap::Id, |q| PermMap::Fast(&perms[q]));
                for &i in order {
                    let v = vals.get(i);
                    match cmp_images_with_mode(CmpMode::Tlc, PermMap::Fast(p), v, q, v, self.var_layout(i), &mut orders[i])? {
                        Ordering::Greater => continue 'perm,
                        Ordering::Equal => {}
                        Ordering::Less => {
                            best = Some(pi);
                            orders.iter_mut().for_each(|o| *o = None);
                            continue 'perm;
                        }
                    }
                }
            }
            Ok(best)
        })
    }
}

/// Cap on distinct support images retained in the fallible ordered walk so
/// pathological large groups with incomparable payloads never retain factorial
/// memory.
const MAX_FALLBACK_SEEN: usize = 4096;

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

fn collect_support(moved: &[u64], vals: &mut StateVals, order: &[usize], layouts: Option<&[ScalarsetLayout]>, out: &mut Vec<u64>) -> bool {
    use std::ops::ControlFlow;
    order.iter().any(|&i| {
        let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
        l.visit_sym_atoms(vals.get(i), &mut |atom| match atom {
            Some(a) => {
                let id = a.compact_key();
                if moved.binary_search(&id).is_ok() && !out.contains(&id) {
                    out.push(id);
                }
                if out.len() == moved.len() {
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

/// Whether `v` contains any symmetry atom moved by `is_moved` (or is lazy).
fn has_moved_atom_by(v: &Value, layout: &ScalarsetLayout, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    tlx_value::orbit_cmp::has_any_moved_atom_with_layout(v, layout, is_moved)
}

fn break_explicit_ties(
    group: &Group,
    perms: &[FastPerm],
    candidates: &[Option<usize>],
    vals: &mut StateVals,
    suffix: &[usize],
    orders: &mut Vec<Option<ImageOrder>>,
) -> EResult<Option<usize>> {
    let mut best = candidates[0];
    if candidates.len() <= 1 || suffix.is_empty() {
        return Ok(best);
    }
    orders.clear();
    orders.resize_with(vals.len(), || None);
    'candidate: for &pi in &candidates[1..] {
        let p = pi.map_or(PermMap::Id, |i| PermMap::Fast(&perms[i]));
        let q = best.map_or(PermMap::Id, |i| PermMap::Fast(&perms[i]));
        for &i in suffix {
            let v = vals.get(i);
            match cmp_images_with_mode(CmpMode::Tlc, p, v, q, v, group.var_layout(i), &mut orders[i])? {
                Ordering::Greater => continue 'candidate,
                Ordering::Equal => {}
                Ordering::Less => {
                    best = pi;
                    orders.iter_mut().for_each(|o| *o = None);
                    continue 'candidate;
                }
            }
        }
    }
    Ok(best)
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

/// The permutation a function over model values denotes.
fn perm_of(f: &Value) -> EResult<Perm> {
    let mut m = HashMap::new();
    for k in ops::enumerate_normalized(&ops::domain(f)?)? {
        let Value::ModelValue(sym) = k else {
            return Err(EvalError::new(format!("SYMMETRY permutations must map model values, found {k}")));
        };
        let img = ops::apply(f, &k)?;
        if img != k {
            m.insert(SymAtom::Model(sym), img);
        }
    }
    Ok(m)
}

fn compose(p: &Perm, q: &Perm) -> Perm {
    let mut r = HashMap::new();
    let keys: HashSet<SymAtom> = p.keys().chain(q.keys()).copied().collect();
    for k in keys {
        let mid = q.get(&k).cloned().unwrap_or(k.to_value());
        let img = SymAtom::from_any_value(&mid).and_then(|atom| p.get(&atom)).cloned().unwrap_or(mid);
        if img != k.to_value() {
            r.insert(k, img);
        }
    }
    r
}

fn closure(gens: Vec<Perm>) -> Vec<Perm> {
    close_under_composition(gens, None).expect("unbounded closure completes")
}

fn close_under_composition_bounded(gens: &[Perm], max_non_id: usize) -> Option<Vec<Perm>> {
    close_under_composition(gens.iter().cloned(), Some(max_non_id))
}

fn close_under_composition(gens: impl IntoIterator<Item = Perm>, max_non_id: Option<usize>) -> Option<Vec<Perm>> {
    let mut perms: Vec<Perm> = Vec::new();
    for g in gens {
        if !g.is_empty() && !perms.contains(&g) {
            if max_non_id.is_some_and(|limit| perms.len() >= limit) {
                return None;
            }
            perms.push(g);
        }
    }
    let generators = perms.len();
    let mut start = 0;
    loop {
        let end = perms.len();
        for i in 0..generators {
            for j in start..end {
                let c = compose(&perms[i], &perms[j]);
                if !c.is_empty() && !perms.contains(&c) {
                    if max_non_id.is_some_and(|limit| perms.len() >= limit) {
                        return None;
                    }
                    perms.push(c);
                }
            }
        }
        if perms.len() == end {
            return Some(perms);
        }
        start = end;
    }
}

#[cfg(test)]
thread_local! {
    static CMP_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

//! Allocation-free TLC comparison, moved-atom scanning, and orbit-comparison
//! safety checks directly on pinned `Store` handles for `SYMMETRY` and
//! `SymView`.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;

use tlx_base::hash::fmix64;
use tlx_value::plan::FunctionComparison;
use tlx_value::{Sym, SymAtom, Value};

use super::ops::RefOpError;
use super::order::{cmp_tlc_pin, comparison_kind, eq_tlc_pin, interval_len, view, Fn as StoreFn, View};
use super::{int_handle, is_immediate, model_value_handle, str_handle, tag, Body, StorePin, TAG_BOOL, TAG_INT, TAG_MODEL_VALUE, TAG_STR};
use crate::permute::FactorGroupSpec;
use crate::scalar;

type R<T> = Result<T, RefOpError>;

/// Atom permutation mapping a moved `SymAtom` to its image (`None` when fixed).
pub trait AtomMap {
    fn is_identity(&self) -> bool;
    fn map_sym(&self, atom: SymAtom) -> Option<SymAtom>;
    fn eq_map(&self, other: &Self) -> bool;
}

/// Identity atom map (leaves every atom unchanged).
#[derive(Clone, Copy)]
pub struct IdentityAtomMap;

impl AtomMap for IdentityAtomMap {
    #[inline]
    fn is_identity(&self) -> bool {
        true
    }

    #[inline]
    fn map_sym(&self, _atom: SymAtom) -> Option<SymAtom> {
        None
    }

    #[inline]
    fn eq_map(&self, _other: &Self) -> bool {
        true
    }
}

/// Factorized symmetry permutation backed by a [`FactorGroupSpec`] and flat
/// target-index slice `img` (or identity when `img` is `None`).
#[derive(Clone, Copy)]
pub struct FactorAtomMap<'a> {
    fg: &'a FactorGroupSpec,
    img: Option<&'a [u16]>,
}

impl<'a> FactorAtomMap<'a> {
    #[inline]
    pub fn identity(fg: &'a FactorGroupSpec) -> Self {
        Self { fg, img: None }
    }

    #[inline]
    pub fn new(fg: &'a FactorGroupSpec, img: &'a [u16]) -> Self {
        Self { fg, img: Some(img) }
    }
}

impl AtomMap for FactorAtomMap<'_> {
    #[inline]
    fn is_identity(&self) -> bool {
        self.img.is_none()
    }

    #[inline]
    fn map_sym(&self, atom: SymAtom) -> Option<SymAtom> {
        let img = self.img?;
        let (g, k) = self.fg.lookup(atom)?;
        let f = &self.fg.factors[g];
        let t = img[f.offset + k] as usize;
        (t != k).then_some(f.keys[t])
    }

    #[inline]
    fn eq_map(&self, other: &Self) -> bool {
        match (self.img, other.img) {
            (None, None) => true,
            (Some(a), Some(b)) => a == b,
            (Some(img), None) | (None, Some(img)) => self.fg.factors.iter().all(|f| {
                let off = f.offset;
                (0..f.keys.len()).all(|k| img[off + k] as usize == k)
            }),
        }
    }
}

/// Explicit subgroup atom map (`None` represents identity; `Some(entries)`
/// maps moved `SymAtom`s to their `SymAtom` images).
#[derive(Clone)]
pub struct ExplicitAtomMap {
    map: Option<HashMap<SymAtom, SymAtom>>,
    id: u64,
}

impl ExplicitAtomMap {
    /// Identity map.
    pub fn identity() -> Self {
        Self { map: None, id: 0 }
    }

    /// Build from an explicit symmetry map (`None` if any moved atom is a
    /// sort-separated `Int` scalarset or maps to a non-`Model`/`Str` `Value`).
    pub fn try_from_perm(perm: &HashMap<SymAtom, Value>, id: u64) -> Option<Self> {
        let mut map = HashMap::with_capacity(perm.len());
        for (&k, v) in perm {
            if matches!(k, SymAtom::Int(_)) {
                return None;
            }
            let img = SymAtom::from_value(v)?;
            if img != k {
                map.insert(k, img);
            }
        }
        if map.is_empty() {
            Some(Self::identity())
        } else {
            Some(Self { map: Some(map), id })
        }
    }
}

impl AtomMap for ExplicitAtomMap {
    #[inline]
    fn is_identity(&self) -> bool {
        self.map.is_none()
    }

    #[inline]
    fn map_sym(&self, atom: SymAtom) -> Option<SymAtom> {
        self.map.as_ref()?.get(&atom).copied()
    }

    #[inline]
    fn eq_map(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

// ---------------------------------------------------------------------------
// Moved-atom inspection & orbit-comparison safety on pinned handles
// ---------------------------------------------------------------------------

/// Cached per-handle orbit facts for a `(store, gc_gen, group_id)` triple.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HandleOrbitFacts {
    pub orbit_cmp_safe: bool,
    pub has_moved: bool,
}

const ORBIT_CACHE_SLOTS: usize = 1024;

#[derive(Clone, Copy, Default)]
struct OrbitCacheEntry {
    store_uid: u64,
    gc_gen: u64,
    group_id: u64,
    handle: u64,
    bits: u8,
}

thread_local! {
    static ORBIT_CACHE: RefCell<[OrbitCacheEntry; ORBIT_CACHE_SLOTS]> =
        const { RefCell::new([OrbitCacheEntry { store_uid: 0, gc_gen: 0, group_id: 0, handle: 0, bits: 0 }; ORBIT_CACHE_SLOTS]) };
}

/// Cached `(orbit_cmp_safe, has_moved)` for handle `h` under `group_id`
/// (`group_id != 0`), keyed by `(store_uid, gc_gen, group_id, h)`.
#[inline]
pub fn handle_orbit_facts_pin(s: &StorePin<'_>, group_id: u64, h: u64, is_moved: &impl Fn(SymAtom) -> bool) -> HandleOrbitFacts {
    debug_assert_ne!(group_id, 0);
    if is_immediate(h) {
        let has_moved = match tag(h) {
            TAG_MODEL_VALUE => super::symbol(h).is_some_and(|sym| is_moved(SymAtom::Model(sym))),
            TAG_STR => super::symbol(h).is_some_and(|sym| is_moved(SymAtom::Str(sym))),
            _ => false,
        };
        return HandleOrbitFacts { orbit_cmp_safe: s.is_valid(h), has_moved };
    }
    let uid = s.store.uid;
    let gen = s.gc_gen;
    let slot = (fmix64(h ^ group_id.rotate_left(19) ^ uid.rotate_left(37)) as usize) & (ORBIT_CACHE_SLOTS - 1);
    let hit = ORBIT_CACHE.with(|c| {
        let e = c.borrow()[slot];
        (e.group_id == group_id && e.store_uid == uid && e.gc_gen == gen && e.handle == h).then_some(e.bits)
    });
    if let Some(bits) = hit {
        return HandleOrbitFacts { orbit_cmp_safe: bits & 1 != 0, has_moved: bits & 2 != 0 };
    }
    let has_moved = has_moved_atom_pin(s, h, is_moved);
    let orbit_cmp_safe = if has_moved { is_orbit_cmp_safe_pin(s, h, is_moved) } else { s.is_valid(h) && self_cmp_inert_pin(s, h) };
    let bits = u8::from(orbit_cmp_safe) | (u8::from(has_moved) << 1);
    ORBIT_CACHE.with(|c| {
        c.borrow_mut()[slot] = OrbitCacheEntry { store_uid: uid, gc_gen: gen, group_id, handle: h, bits };
    });
    HandleOrbitFacts { orbit_cmp_safe, has_moved }
}

/// Visit every `SymAtom` (model value or string) occurring inside handle `h`
/// without thawing into heap `Value`s.
pub fn for_each_moved_atom_pin(s: &StorePin<'_>, h: u64, f: &mut impl FnMut(SymAtom)) {
    if is_immediate(h) {
        match tag(h) {
            TAG_MODEL_VALUE => {
                if let Some(sym) = super::symbol(h) {
                    f(SymAtom::Model(sym));
                }
            }
            TAG_STR => {
                if let Some(sym) = super::symbol(h) {
                    f(SymAtom::Str(sym));
                }
            }
            _ => {}
        }
        return;
    }
    let Some(node) = s.node(h) else { return };
    match &node.body {
        Body::Int(_) | Body::Interval(..) => {}
        Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => {
            for &e in es.iter() {
                for_each_moved_atom_pin(s, e, f);
            }
        }
        Body::Record(fs) => {
            for &(_, e) in fs.iter() {
                for_each_moved_atom_pin(s, e, f);
            }
        }
    }
}

/// Whether handle `h` contains any atom for which `is_moved` returns `true`,
/// inspected directly on `StorePin` without thawing.
pub fn has_moved_atom_pin(s: &StorePin<'_>, h: u64, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    if is_immediate(h) {
        return match tag(h) {
            TAG_MODEL_VALUE => super::symbol(h).is_some_and(|sym| is_moved(SymAtom::Model(sym))),
            TAG_STR => super::symbol(h).is_some_and(|sym| is_moved(SymAtom::Str(sym))),
            _ => false,
        };
    }
    let Some(node) = s.node(h) else { return false };
    match &node.body {
        Body::Int(_) | Body::Interval(..) => false,
        Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => es.iter().any(|&e| has_moved_atom_pin(s, e, is_moved)),
        Body::Record(fs) => fs.iter().any(|&(_, e)| has_moved_atom_pin(s, e, is_moved)),
    }
}

fn self_cmp_inert_pin(s: &StorePin<'_>, h: u64) -> bool {
    if is_immediate(h) {
        return true;
    }
    let Some(node) = s.node(h) else { return false };
    match &node.body {
        Body::Int(_) => true,
        Body::Interval(lo, hi) => tlx_value::order::self_comparison_is_inert(&Value::Interval(*lo, *hi)),
        Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => es.iter().all(|&e| self_cmp_inert_pin(s, e)),
        Body::Record(fs) => fs.iter().all(|&(_, e)| self_cmp_inert_pin(s, e)),
    }
}

struct StoreOrbitView<'a, 's>(&'a StorePin<'s>);

impl<'a, 's> tlx_value::orbit_cmp::OrbitCmpView<'a> for StoreOrbitView<'a, 's> {
    type Item = u64;

    #[inline]
    fn kind(&self, h: u64) -> tlx_value::orbit_cmp::OrbitKind {
        use tlx_value::orbit_cmp::OrbitKind;
        if !self.0.is_valid(h) {
            return OrbitKind::Unsafe;
        }
        if is_immediate(h) {
            return OrbitKind::Scalar;
        }
        let Some(node) = self.0.node(h) else { return OrbitKind::Unsafe };
        match &node.body {
            Body::Int(_) => OrbitKind::Scalar,
            Body::Interval(lo, hi) => {
                if tlx_value::order::self_comparison_is_inert(&Value::Interval(*lo, *hi)) {
                    OrbitKind::Interval { non_empty: lo <= hi }
                } else {
                    OrbitKind::Unsafe
                }
            }
            Body::Set(es) => OrbitKind::Set(es.len()),
            Body::Tuple(es) => OrbitKind::Tuple(es.len()),
            Body::Record(fs) => OrbitKind::Record(fs.len()),
            Body::Fcn(kv, _) => OrbitKind::Fcn(kv.len() / 2),
        }
    }

    #[inline]
    fn cmp_kind(&self, h: u64) -> Option<Option<tlx_value::orbit_cmp::CmpKind>> {
        use tlx_value::orbit_cmp::CmpKind;
        if is_immediate(h) {
            return match tag(h) {
                TAG_BOOL => Some(Some(CmpKind::Bool)),
                TAG_INT => Some(Some(CmpKind::Int)),
                TAG_STR => Some(Some(CmpKind::Str)),
                TAG_MODEL_VALUE => {
                    let sym = super::symbol(h)?;
                    Some(sym.model_value_type().map(CmpKind::TypedMv))
                }
                _ => None,
            };
        }
        let node = self.0.node(h)?;
        Some(Some(match &node.body {
            Body::Int(_) => CmpKind::Int,
            Body::Interval(lo, hi) => {
                if !tlx_value::order::self_comparison_is_inert(&Value::Interval(*lo, *hi)) {
                    return None;
                }
                CmpKind::Set
            }
            Body::Set(_) => CmpKind::Set,
            Body::Tuple(_) => CmpKind::Tuple,
            Body::Record(_) => CmpKind::Record,
            Body::Fcn(..) => CmpKind::Fcn,
        }))
    }

    #[inline]
    fn int_rep(&self) -> u64 {
        int_handle(0).expect("0 fits immediate int")
    }

    #[inline]
    fn has_moved_atom(&self, h: u64, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
        has_moved_atom_pin(self.0, h, is_moved)
    }

    #[inline]
    fn self_cmp_inert(&self, h: u64) -> bool {
        self_cmp_inert_pin(self.0, h)
    }

    #[inline]
    fn eq_tlc(&self, a: u64, b: u64) -> bool {
        eq_tlc_pin(self.0, a, b).ok() == Some(true)
    }

    #[inline]
    fn set_elem(&self, set: u64, idx: usize) -> u64 {
        let Body::Set(es) = &self.0.get(set).body else { unreachable!("expected Set") };
        es[idx]
    }

    #[inline]
    fn tuple_elem(&self, tup: u64, idx: usize) -> u64 {
        let Body::Tuple(es) = &self.0.get(tup).body else { unreachable!("expected Tuple") };
        es[idx]
    }

    #[inline]
    fn record_field(&self, rec: u64, idx: usize) -> (Sym, u64) {
        let Body::Record(fs) = &self.0.get(rec).body else { unreachable!("expected Record") };
        fs[idx]
    }

    #[inline]
    fn fcn_entry(&self, fcn: u64, idx: usize) -> (u64, u64) {
        let Body::Fcn(kv, _) = &self.0.get(fcn).body else { unreachable!("expected Fcn") };
        let half = kv.len() / 2;
        (kv[idx], kv[half + idx])
    }
}

/// Whether `cmp_tlc(p(h), q(h))` is guaranteed to succeed (never raise an
/// incomparable-value error) for every pair of kind-preserving permutations
/// `p, q` moving atoms accepted by `is_moved`, checked directly on `StorePin`
/// without thawing.
pub fn is_orbit_cmp_safe_pin(s: &StorePin<'_>, h: u64, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    tlx_value::orbit_cmp::is_orbit_cmp_safe(&StoreOrbitView(s), h, is_moved)
}

// ---------------------------------------------------------------------------
// Allocation-free permuted TLC comparison on pinned Store handles
// ---------------------------------------------------------------------------

#[inline]
fn map_immediate<M: AtomMap>(h: u64, p: &M) -> R<u64> {
    if p.is_identity() {
        return Ok(h);
    }
    match tag(h) {
        TAG_MODEL_VALUE => {
            let sym = super::symbol(h).ok_or(RefOpError::Eval)?;
            Ok(match p.map_sym(SymAtom::Model(sym)) {
                Some(SymAtom::Model(img)) => model_value_handle(img),
                Some(SymAtom::Str(img)) => str_handle(img),
                Some(SymAtom::Int(_)) => return Err(RefOpError::Eval),
                None => h,
            })
        }
        TAG_STR => {
            let sym = super::symbol(h).ok_or(RefOpError::Eval)?;
            Ok(match p.map_sym(SymAtom::Str(sym)) {
                Some(SymAtom::Str(img)) => str_handle(img),
                Some(SymAtom::Model(img)) => model_value_handle(img),
                Some(SymAtom::Int(_)) => return Err(RefOpError::Eval),
                None => h,
            })
        }
        _ => Ok(h),
    }
}

#[inline]
fn cmp_mv_imm(a: u64, b: u64) -> R<Ordering> {
    match (tag(a) == TAG_MODEL_VALUE, tag(b) == TAG_MODEL_VALUE) {
        (true, true) => {
            let ma = super::symbol(a).ok_or(RefOpError::Eval)?;
            let mb = super::symbol(b).ok_or(RefOpError::Eval)?;
            if let (Some(ta), Some(tb)) = (ma.model_value_type(), mb.model_value_type()) {
                if ta != tb {
                    return Err(RefOpError::Eval);
                }
            }
            Ok(ma.cmp(&mb))
        }
        (true, false) => {
            let ma = super::symbol(a).ok_or(RefOpError::Eval)?;
            if ma.model_value_type().is_some() {
                Err(RefOpError::Eval)
            } else {
                Ok(Ordering::Less)
            }
        }
        (false, true) => {
            let mb = super::symbol(b).ok_or(RefOpError::Eval)?;
            if mb.model_value_type().is_some() {
                Err(RefOpError::Eval)
            } else {
                Ok(Ordering::Greater)
            }
        }
        (false, false) => unreachable!("at least one side is a model value"),
    }
}

/// Compare `pa(a)` and `pb(b)` in exact TLC value order (`order::cmp_tlc`)
/// directly on pinned `Store` handles without freezing permuted images into
/// the store or thawing into heap `Value`s.
pub fn cmp_tlc_permuted_pin<M: AtomMap>(s: &StorePin<'_>, a: u64, pa: &M, b: u64, pb: &M) -> R<Ordering> {
    cmp_tlc_opt_pin(s, a, Some(pa), b, Some(pb))
}

fn opt_is_identity<M: AtomMap>(p: Option<&M>) -> bool {
    p.is_none_or(AtomMap::is_identity)
}

fn opt_eq_map<M: AtomMap>(a: Option<&M>, b: Option<&M>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x.eq_map(y),
        (Some(m), None) | (None, Some(m)) => m.is_identity(),
    }
}

fn map_immediate_opt<M: AtomMap>(h: u64, p: Option<&M>) -> R<u64> {
    match p {
        Some(m) => map_immediate(h, m),
        None => Ok(h),
    }
}

fn cmp_tlc_opt_pin<M: AtomMap>(s: &StorePin<'_>, a: u64, pa: Option<&M>, b: u64, pb: Option<&M>) -> R<Ordering> {
    if !s.is_valid(a) || !s.is_valid(b) {
        return Err(RefOpError::Eval);
    }
    if a == b && opt_eq_map(pa, pb) {
        return Ok(Ordering::Equal);
    }
    if opt_is_identity(pa) && opt_is_identity(pb) {
        return cmp_tlc_pin(s, a, b);
    }
    let a = map_immediate_opt(a, pa)?;
    let b = map_immediate_opt(b, pb)?;
    if a == b && is_immediate(a) {
        return Ok(Ordering::Equal);
    }
    match (tag(a), tag(b)) {
        (TAG_INT, TAG_INT) => return Ok((a as i64 >> scalar::TAG_BITS).cmp(&(b as i64 >> scalar::TAG_BITS))),
        (TAG_STR, TAG_STR) | (TAG_BOOL, TAG_BOOL) => return Ok((a >> scalar::TAG_BITS).cmp(&(b >> scalar::TAG_BITS))),
        _ => {}
    }
    if tag(a) == TAG_MODEL_VALUE || tag(b) == TAG_MODEL_VALUE {
        return cmp_mv_imm(a, b);
    }
    if is_immediate(a) && is_immediate(b) {
        return Err(RefOpError::Eval);
    }
    match (view(s, a), view(s, b)) {
        (View::BigInt(x), View::BigInt(y)) => Ok(x.cmp(&y)),
        (View::BigInt(x), View::Imm(y)) if tag(y) == TAG_INT => Ok(x.cmp(&(y as i64 >> scalar::TAG_BITS))),
        (View::Imm(x), View::BigInt(y)) if tag(x) == TAG_INT => Ok((x as i64 >> scalar::TAG_BITS).cmp(&y)),
        (View::Interval(l1, h1), View::Interval(l2, h2)) => {
            let (n1, n2) = (interval_len(l1, h1), interval_len(l2, h2));
            if n1 != n2 || n1 == 0 {
                return Ok(n1.cmp(&n2));
            }
            Ok(l1.cmp(&l2))
        }
        (View::Set(x), View::Set(y)) => cmp_sets_permuted(s, x, pa, y, pb),
        (View::Set(x), View::Interval(lo, hi)) => cmp_set_interval_permuted(s, x, pa, lo, hi, true),
        (View::Interval(lo, hi), View::Set(y)) => cmp_set_interval_permuted(s, y, pb, lo, hi, false),
        (View::Fn(fx), View::Fn(fy)) => cmp_fns_permuted(s, fx, pa, fy, pb),
        _ => Err(RefOpError::Eval),
    }
}

fn cmp_with_int_permuted<M: AtomMap>(s: &StorePin<'_>, h: u64, p: Option<&M>, v: i64, h_left: bool) -> R<Ordering> {
    let h = map_immediate_opt(h, p)?;
    if let Some(vh) = int_handle(v) {
        return if h_left { cmp_tlc_pin(s, h, vh) } else { cmp_tlc_pin(s, vh, h) };
    }
    if tag(h) == TAG_INT {
        let x = (h as i64) >> scalar::TAG_BITS;
        return Ok(if h_left { x.cmp(&v) } else { v.cmp(&x) });
    }
    if let Some(Body::Int(x)) = s.node(h).map(|n| &n.body) {
        return Ok(if h_left { x.cmp(&v) } else { v.cmp(x) });
    }
    if tag(h) == TAG_MODEL_VALUE {
        let sym = super::symbol(h).ok_or(RefOpError::Eval)?;
        if sym.model_value_type().is_some() {
            return Err(RefOpError::Eval);
        }
        return Ok(if h_left { Ordering::Less } else { Ordering::Greater });
    }
    Err(RefOpError::Eval)
}

/// Fallible bottom-up merge sort (insertion sort for `n <= 16`) ordering `buf`
/// by `cmp_tlc_opt_pin(s, u, p, v, p)`.
fn sort_handles_tlc<M: AtomMap>(s: &StorePin<'_>, buf: &mut [u64], p: Option<&M>) -> R<()> {
    let n = buf.len();
    if n <= 1 {
        return Ok(());
    }
    if n <= 16 {
        for i in 1..n {
            let cur = buf[i];
            let mut j = i;
            while j > 0 && cmp_tlc_opt_pin(s, cur, p, buf[j - 1], p)? == Ordering::Less {
                buf[j] = buf[j - 1];
                j -= 1;
            }
            buf[j] = cur;
        }
        return Ok(());
    }
    let mut aux = vec![0u64; n];
    let mut width = 1usize;
    while width < n {
        let mut lo = 0usize;
        while lo < n {
            let mid = (lo + width).min(n);
            let hi = (lo + 2 * width).min(n);
            let (mut i, mut j, mut k) = (lo, mid, lo);
            while i < mid && j < hi {
                if cmp_tlc_opt_pin(s, buf[i], p, buf[j], p)? != Ordering::Greater {
                    aux[k] = buf[i];
                    i += 1;
                } else {
                    aux[k] = buf[j];
                    j += 1;
                }
                k += 1;
            }
            if i < mid {
                aux[k..hi].copy_from_slice(&buf[i..mid]);
            } else if j < hi {
                aux[k..hi].copy_from_slice(&buf[j..hi]);
            }
            buf[lo..hi].copy_from_slice(&aux[lo..hi]);
            lo = hi;
        }
        width *= 2;
    }
    Ok(())
}

fn cmp_sets_permuted<M: AtomMap>(s: &StorePin<'_>, x: &[u64], pa: Option<&M>, y: &[u64], pb: Option<&M>) -> R<Ordering> {
    let c = x.len().cmp(&y.len());
    if c != Ordering::Equal || x.is_empty() {
        return Ok(c);
    }
    let n = x.len();
    if n == 1 {
        return cmp_tlc_opt_pin(s, x[0], pa, y[0], pb);
    }
    let mut xs_inline = [0u64; 16];
    let mut ys_inline = [0u64; 16];
    let mut xs_heap = Vec::new();
    let mut ys_heap = Vec::new();
    let sx: &[u64] = if opt_is_identity(pa) {
        x
    } else if n <= 16 {
        xs_inline[..n].copy_from_slice(x);
        sort_handles_tlc(s, &mut xs_inline[..n], pa)?;
        &xs_inline[..n]
    } else {
        xs_heap.extend_from_slice(x);
        sort_handles_tlc(s, &mut xs_heap, pa)?;
        &xs_heap
    };
    let sy: &[u64] = if opt_is_identity(pb) {
        y
    } else if n <= 16 {
        ys_inline[..n].copy_from_slice(y);
        sort_handles_tlc(s, &mut ys_inline[..n], pb)?;
        &ys_inline[..n]
    } else {
        ys_heap.extend_from_slice(y);
        sort_handles_tlc(s, &mut ys_heap, pb)?;
        &ys_heap
    };
    for (&u, &v) in sx.iter().zip(sy.iter()) {
        let c = cmp_tlc_opt_pin(s, u, pa, v, pb)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

fn cmp_set_interval_permuted<M: AtomMap>(s: &StorePin<'_>, es: &[u64], p: Option<&M>, lo: i64, hi: i64, set_left: bool) -> R<Ordering> {
    let n = interval_len(lo, hi);
    let c = if set_left { es.len().cmp(&n) } else { n.cmp(&es.len()) };
    if c != Ordering::Equal || n == 0 {
        return Ok(c);
    }
    let mut inline = [0u64; 16];
    let mut heap = Vec::new();
    let sorted: &[u64] = if opt_is_identity(p) {
        es
    } else if es.len() <= 16 {
        inline[..es.len()].copy_from_slice(es);
        sort_handles_tlc(s, &mut inline[..es.len()], p)?;
        &inline[..es.len()]
    } else {
        heap.extend_from_slice(es);
        sort_handles_tlc(s, &mut heap, p)?;
        &heap
    };
    for (&h, v) in sorted.iter().zip(lo..=hi) {
        let c = cmp_with_int_permuted(s, h, p, v, set_left)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

fn permute_thawed<M: AtomMap>(s: &StorePin<'_>, h: u64, p: Option<&M>) -> Value {
    let v = s.thaw(h);
    let Some(m) = p else {
        return v;
    };
    if m.is_identity() {
        return v;
    }
    tlx_value::ops::permute_shared(&v, &|atom| m.map_sym(atom).map(SymAtom::to_value)).ok().flatten().unwrap_or(v)
}

/// D-31 domain-key comparison under optional permutations `pa` and `pb`.
fn domain_cmp_permuted<M: AtomMap>(s: &StorePin<'_>, a: u64, pa: Option<&M>, b: u64, pb: Option<&M>) -> Ordering {
    let (ka, kb) = (comparison_kind(s, a), comparison_kind(s, b));
    if ka != kb {
        return ka.cmp(&kb);
    }
    cmp_tlc_opt_pin(s, a, pa, b, pb).unwrap_or_else(|_| permute_thawed(s, a, pa).cmp(&permute_thawed(s, b, pb)))
}

fn cmp_fns_permuted<M: AtomMap>(s: &StorePin<'_>, fx: StoreFn<'_>, pa: Option<&M>, fy: StoreFn<'_>, pb: Option<&M>) -> R<Ordering> {
    match (fx, fy) {
        (StoreFn::Tuple(t), StoreFn::Tuple(u)) => {
            let c = t.len().cmp(&u.len());
            if c != Ordering::Equal {
                return Ok(c);
            }
            for (&a, &b) in t.iter().zip(u.iter()) {
                let c = cmp_tlc_opt_pin(s, a, pa, b, pb)?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        (StoreFn::Record(r), StoreFn::Record(q)) => {
            let c = r.len().cmp(&q.len());
            if c != Ordering::Equal {
                return Ok(c);
            }
            for (x, y) in r.iter().zip(q.iter()) {
                let c = x.0.cmp(&y.0);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            for (x, y) in r.iter().zip(q.iter()) {
                let c = cmp_tlc_opt_pin(s, x.1, pa, y.1, pb)?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
        (StoreFn::Record(r), StoreFn::Tuple([])) => Ok(r.len().cmp(&0)),
        _ => {
            let plan = FunctionComparison::new(fx.len(), fy.len(), matches!(fx, StoreFn::Tuple(_)), matches!(fy, StoreFn::Tuple(_)));
            if plan.length_order != Ordering::Equal {
                return Ok(plan.length_order);
            }
            let ord_x = match fx {
                StoreFn::Fcn(kx, _) if !opt_is_identity(pa) => {
                    let mut ord: Vec<usize> = (0..kx.len()).collect();
                    ord.sort_unstable_by(|&i, &j| domain_cmp_permuted(s, kx[i], pa, kx[j], pa));
                    Some(ord)
                }
                _ => None,
            };
            let ord_y = match fy {
                StoreFn::Fcn(ky, _) if !opt_is_identity(pb) => {
                    let mut ord: Vec<usize> = (0..ky.len()).collect();
                    ord.sort_unstable_by(|&i, &j| domain_cmp_permuted(s, ky[i], pb, ky[j], pb));
                    Some(ord)
                }
                _ => None,
            };
            let ix = |i: usize| ord_x.as_ref().map_or(i, |o| o[i]);
            let iy = |i: usize| ord_y.as_ref().map_or(i, |o| o[i]);
            // Record field names and Tuple indices never permute; only Fcn keys do.
            let ka_map = if matches!(fx, StoreFn::Fcn(..)) { pa } else { None };
            let kb_map = if matches!(fy, StoreFn::Fcn(..)) { pb } else { None };
            for i in plan.domains {
                let c = domain_cmp_permuted(s, fx.key(ix(i)), ka_map, fy.key(iy(i)), kb_map);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            for i in plan.values {
                let c = cmp_tlc_opt_pin(s, fx.val(ix(i)), pa, fy.val(iy(i)), pb)?;
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
            Ok(Ordering::Equal)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Store;
    use tlx_value::{ops, order, Value};

    fn mv(s: &str) -> Value {
        Value::ModelValue(Sym::new(s))
    }

    #[test]
    fn permuted_store_cmp_matches_value_permute_and_cmp_tlc() {
        let store = Store::new(usize::MAX);
        let mut keys = [Sym::new("sp_a1"), Sym::new("sp_a2"), Sym::new("sp_a3")];
        keys.sort_unstable();
        let atoms: Vec<SymAtom> = keys.iter().copied().map(SymAtom::Model).collect();
        let fg = FactorGroupSpec::new(&[&atoms]);

        let a1 = Value::ModelValue(keys[0]);
        let a2 = Value::ModelValue(keys[1]);
        let a3 = Value::ModelValue(keys[2]);

        let r1 = Value::record(vec![
            (Sym::new("mdest"), a2.clone()),
            (Sym::new("msource"), a1.clone()),
            (Sym::new("mtype"), Value::str("RequestVoteRequest")),
        ]);
        let r2 = Value::record(vec![
            (Sym::new("mdest"), a3.clone()),
            (Sym::new("msource"), a2.clone()),
            (Sym::new("mtype"), Value::str("RequestVoteRequest")),
        ]);
        let r3 = Value::record(vec![(Sym::new("mterm"), Value::Int(1)), (Sym::new("mtype"), Value::str("AppendEntriesRequest"))]);

        let vals = vec![
            a1.clone(),
            a2.clone(),
            Value::Int(7),
            Value::set_from(vec![a1.clone(), a3.clone()]).unwrap(),
            Value::set_from(vec![r1.clone(), r2.clone()]).unwrap(),
            Value::tuple(vec![a2.clone(), a1.clone(), Value::Int(1)]),
            Value::fcn_rcd_from_pairs(vec![(r1.clone(), Value::Int(1)), (r3.clone(), Value::Int(2))]).unwrap(),
            Value::fcn_rcd_from_pairs(vec![(a1.clone(), Value::Int(10)), (a2.clone(), Value::Int(20)), (a3.clone(), Value::Int(30))])
                .unwrap(),
            Value::empty_fcn(),
            Value::tuple(vec![]),
        ];
        let handles: Vec<u64> = vals.iter().map(|v| store.freeze(v).unwrap()).collect();

        let perms: Vec<Vec<u16>> = vec![vec![0, 1, 2], vec![1, 0, 2], vec![2, 0, 1], vec![2, 1, 0]];
        let before_nodes = store.stats().nodes;
        let pin = store.pin();
        for (vi, v) in vals.iter().enumerate() {
            for pa in &perms {
                let fa = FactorAtomMap::new(&fg, pa);
                let va = ops::permute(v, &|m| fg.map_atom(m, pa).cloned()).unwrap();
                for pb in &perms {
                    let fb = FactorAtomMap::new(&fg, pb);
                    let vb = ops::permute(v, &|m| fg.map_atom(m, pb).cloned()).unwrap();
                    let got = cmp_tlc_permuted_pin(&pin, handles[vi], &fa, handles[vi], &fb).ok();
                    let want = order::cmp_tlc(&va, &vb).ok();
                    assert_eq!(got, want, "val={v}, pa={pa:?}, pb={pb:?}");
                }
            }
        }
        drop(pin);
        assert_eq!(store.stats().nodes, before_nodes, "cmp_tlc_permuted_pin must allocate 0 store nodes");
    }

    #[test]
    fn orbit_cmp_safe_pin_distinguishes_homogeneous_tagged_and_incomparable_values() {
        let store = Store::new(usize::MAX);
        let mut keys = [Sym::new("os_s1"), Sym::new("os_s2"), Sym::new("os_s3")];
        keys.sort_unstable();
        let atoms: Vec<SymAtom> = keys.iter().copied().map(SymAtom::Model).collect();
        let fg = FactorGroupSpec::new(&[&atoms]);
        let is_moved = |a: SymAtom| fg.lookup(a).is_some();

        let s1 = Value::ModelValue(keys[0]);
        let s2 = Value::ModelValue(keys[1]);
        let s3 = Value::ModelValue(keys[2]);

        // Safe: etcd-raft-style message bag with distinct record schemas & tagged log entries.
        let msg_a = Value::record(vec![
            (Sym::new("mdest"), s2.clone()),
            (Sym::new("msource"), s1.clone()),
            (Sym::new("mtype"), Value::str("RequestVoteRequest")),
        ]);
        let msg_b = Value::record(vec![
            (Sym::new("mdest"), s3.clone()),
            (Sym::new("mterm"), Value::Int(2)),
            (Sym::new("mtype"), Value::str("AppendEntriesRequest")),
        ]);
        let msg_bag = Value::fcn_rcd_from_pairs(vec![(msg_a, Value::Int(1)), (msg_b, Value::Int(2))]).unwrap();

        let log_cfg = Value::record(vec![
            (Sym::new("term"), Value::Int(1)),
            (Sym::new("type"), Value::str("ConfigEntry")),
            (Sym::new("value"), Value::record(vec![(Sym::new("newconf"), Value::set_from(vec![s1.clone(), s2.clone()]).unwrap())])),
        ]);
        let log_val = Value::record(vec![
            (Sym::new("term"), Value::Int(1)),
            (Sym::new("type"), Value::str("ValueEntry")),
            (Sym::new("value"), Value::Int(42)),
        ]);
        let log_fcn =
            Value::fcn_rcd_from_pairs(vec![(s1.clone(), Value::tuple(vec![log_cfg])), (s2.clone(), Value::tuple(vec![log_val]))]).unwrap();

        // Unsafe: incomparable payloads under moved keys (Bool vs Int).
        let bad_fcn = Value::fcn_rcd_from_pairs(vec![(s1.clone(), Value::Bool(true)), (s2.clone(), Value::Int(1))]).unwrap();
        // Unsafe: typed model value vs string in moved-key tuple domain.
        let bad_key = Value::fcn_rcd_from_pairs(vec![
            (Value::tuple(vec![s1.clone(), mv("t_A")]), Value::Bool(true)),
            (Value::tuple(vec![s2.clone(), Value::str("x")]), Value::Bool(true)),
        ])
        .unwrap();

        let h_bag = store.freeze(&msg_bag).unwrap();
        let h_log = store.freeze(&log_fcn).unwrap();
        let h_bad_fcn = store.freeze(&bad_fcn).unwrap();
        let h_bad_key = store.freeze(&bad_key).unwrap();

        let pin = store.pin();
        assert!(is_orbit_cmp_safe_pin(&pin, h_bag, &is_moved));
        assert!(is_orbit_cmp_safe_pin(&pin, h_log, &is_moved));
        assert!(!is_orbit_cmp_safe_pin(&pin, h_bad_fcn, &is_moved));
        assert!(!is_orbit_cmp_safe_pin(&pin, h_bad_key, &is_moved));

        let facts = handle_orbit_facts_pin(&pin, 1, h_bag, &is_moved);
        assert!(facts.orbit_cmp_safe && facts.has_moved);
        assert_eq!(handle_orbit_facts_pin(&pin, 1, h_bag, &is_moved), facts);
    }
}

//! TLC's `equals` and `compareTo` on stored handles, without thawing:
//! `tlx_value::order::{eq_tlc, cmp_tlc}` specialized for the
//! stored kinds (scalars, sets, intervals, tuples, records, functions),
//! dispatching on the left operand like TLC. The model-value rules and
//! other mixtures of kinds that are not mirrored here are delegated to
//! `tlx_value::order` on the thawed values, so the result and every error
//! are exactly the interpreter's.

use std::cmp::Ordering;

use tlx_value::plan::{ComparisonKind, FunctionComparison};
use tlx_value::{Sym, SymAtom, Value};

use super::ops::RefOpError;
use super::symmetry::{AtomMap, IdentityAtomMap};
use super::{
    int_handle, is_immediate, model_value_handle, str_handle, tag, Body, Store, StorePin, TAG_BOOL, TAG_INT, TAG_MODEL_VALUE, TAG_STR,
};
use crate::scalar;

type R<T> = Result<T, RefOpError>;

/// A stored function seen as TLC's `FcnRcdValue` view (`repr::FcnRef`).
#[derive(Clone, Copy)]
pub(crate) enum Fn<'a> {
    Tuple(&'a [u64]),
    Record(&'a [(Sym, u64)]),
    /// Keys (sorted in TLC order) and values.
    Fcn(&'a [u64], &'a [u64]),
}

impl Fn<'_> {
    pub(crate) fn len(&self) -> usize {
        match self {
            Fn::Tuple(t) => t.len(),
            Fn::Record(r) => r.len(),
            Fn::Fcn(k, _) => k.len(),
        }
    }
    pub(crate) fn key(&self, i: usize) -> u64 {
        match self {
            Fn::Tuple(_) => int_handle(i as i64 + 1).expect("tuple index"),
            Fn::Record(r) => str_handle(r[i].0),
            Fn::Fcn(k, _) => k[i],
        }
    }
    pub(crate) fn val(&self, i: usize) -> u64 {
        match self {
            Fn::Tuple(t) => t[i],
            Fn::Record(r) => r[i].1,
            Fn::Fcn(_, v) => v[i],
        }
    }
}

/// What a handle is, for the comparisons.
pub(super) enum View<'a> {
    Imm(u64),
    BigInt(i64),
    Set(&'a [u64]),
    Interval(i64, i64),
    Fn(Fn<'a>),
}

pub(super) fn view<'a>(s: &'a StorePin<'_>, h: u64) -> View<'a> {
    if is_immediate(h) {
        return View::Imm(h);
    }
    match &s.get(h).body {
        Body::Int(i) => View::BigInt(*i),
        Body::Set(es) => View::Set(es),
        Body::Interval(lo, hi) => View::Interval(*lo, *hi),
        Body::Tuple(t) => View::Fn(Fn::Tuple(t)),
        Body::Record(r) => View::Fn(Fn::Record(r)),
        // The empty function of an enumerated domain compares as `<<>>`.
        Body::Fcn(kv, _) if kv.is_empty() => View::Fn(Fn::Tuple(&[])),
        Body::Fcn(kv, _) => {
            let (k, v) = kv.split_at(kv.len() / 2);
            View::Fn(Fn::Fcn(k, v))
        }
    }
}

/// The function view of a handle (None: not a function).
pub(crate) fn fn_view<'a>(s: &'a StorePin<'_>, h: u64) -> Option<Fn<'a>> {
    match view(s, h) {
        View::Fn(f) => Some(f),
        _ => None,
    }
}

fn delegate_eq(s: &StorePin<'_>, a: u64, b: u64) -> R<bool> {
    tlx_value::order::eq_tlc(&s.thaw(a), &s.thaw(b)).map_err(|_| RefOpError::Eval)
}

pub(super) fn interval_len(lo: i64, hi: i64) -> usize {
    if hi < lo {
        0
    } else {
        (hi - lo + 1) as usize
    }
}

/// Compare a stored handle `h` against a 64-bit integer `v` without allocating
/// or populating `Node::elems`; `h_left` selects TLC's left/right operand order.
fn eq_with_int(s: &StorePin<'_>, h: u64, v: i64, h_left: bool) -> R<bool> {
    if let Some(vh) = int_handle(v) {
        return if h_left { eq_tlc_pin(s, h, vh) } else { eq_tlc_pin(s, vh, h) };
    }
    if tag(h) == TAG_INT {
        return Ok(false);
    }
    if let Some(Body::Int(x)) = s.node(h).map(|n| &n.body) {
        return Ok(*x == v);
    }
    let iv = Value::Int(v);
    let hv = s.thaw(h);
    let r = if h_left { tlx_value::order::eq_tlc(&hv, &iv) } else { tlx_value::order::eq_tlc(&iv, &hv) };
    r.map_err(|_| RefOpError::Eval)
}

fn eq_set_interval(s: &StorePin<'_>, es: &[u64], lo: i64, hi: i64, set_left: bool) -> R<bool> {
    if es.len() != interval_len(lo, hi) {
        return Ok(false);
    }
    for (&h, v) in es.iter().zip(lo..=hi) {
        if !eq_with_int(s, h, v, set_left)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// TLC `a.equals(b)` on handles (`order::eq_tlc`).
pub fn eq_tlc(s: &Store, a: u64, b: u64) -> R<bool> {
    eq_tlc_pin(&s.pin(), a, b)
}

/// TLC `a.equals(b)` on handles using an already-pinned store.
pub fn eq_tlc_pin(s: &StorePin<'_>, a: u64, b: u64) -> R<bool> {
    if !s.is_valid(a) || !s.is_valid(b) {
        return Err(RefOpError::Eval);
    }
    if a == b {
        return Ok(true);
    }
    match (tag(a), tag(b)) {
        (TAG_INT, TAG_INT) | (TAG_STR, TAG_STR) | (TAG_BOOL, TAG_BOOL) => return Ok(false),
        _ => {}
    }
    // Model values (typed or not) on either side, and scalar mixtures:
    // TLC's rules, by the interpreter.
    if tag(a) == TAG_MODEL_VALUE || tag(b) == TAG_MODEL_VALUE || (is_immediate(a) && is_immediate(b)) {
        return delegate_eq(s, a, b);
    }
    match (view(s, a), view(s, b)) {
        (View::BigInt(x), View::BigInt(y)) => Ok(x == y),
        (View::BigInt(_), View::Imm(y)) if tag(y) == TAG_INT => Ok(false),
        (View::Imm(x), View::BigInt(_)) if tag(x) == TAG_INT => Ok(false),
        (View::Interval(l1, h1), View::Interval(l2, h2)) => Ok(if h1 < l1 { h2 < l2 } else { l1 == l2 && h1 == h2 }),
        (View::Set(x), View::Set(y)) => {
            if x.len() != y.len() {
                return Ok(false);
            }
            eq_seq(s, x.iter().copied(), y.iter().copied())
        }
        (View::Set(x), View::Interval(lo, hi)) => eq_set_interval(s, x, lo, hi, true),
        (View::Interval(lo, hi), View::Set(y)) => eq_set_interval(s, y, lo, hi, false),
        (View::Fn(x), View::Fn(y)) => match (x, y) {
            (Fn::Tuple(t), Fn::Tuple(u)) => {
                if t.len() != u.len() {
                    return Ok(false);
                }
                eq_seq(s, t.iter().copied(), u.iter().copied())
            }
            (Fn::Tuple(_), _) => fcn_eq(s, x, y),
            (Fn::Record(r), Fn::Record(q)) => record_eq(s, r.iter().copied(), q.iter().copied(), r.len(), q.len()),
            (Fn::Record(_), Fn::Tuple([])) => Ok(false),
            (Fn::Record(r), Fn::Fcn(k, v)) if super::fcn_alias(k) == super::Alias::Record => {
                // A function over strings converts to the record (toRcd).
                let q = k.iter().zip(v).map(|(k, v)| (sym_of(*k), *v));
                record_eq(s, r.iter().copied(), q, r.len(), k.len())
            }
            (Fn::Record(_), _) => fcn_eq(s, x, y),
            (Fn::Fcn(..), _) => fcn_eq(s, x, y),
        },
        _ => delegate_eq(s, a, b),
    }
}

fn sym_of(h: u64) -> Sym {
    super::symbol(h).expect("invalid symbol handle")
}

fn eq_seq(s: &StorePin<'_>, a: impl Iterator<Item = u64>, b: impl Iterator<Item = u64>) -> R<bool> {
    for (x, y) in a.zip(b) {
        if !eq_tlc_pin(s, x, y)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn record_eq(
    s: &StorePin<'_>,
    r: impl Iterator<Item = (Sym, u64)> + Clone,
    q: impl Iterator<Item = (Sym, u64)> + Clone,
    n: usize,
    m: usize,
) -> R<bool> {
    if n != m || r.clone().zip(q.clone()).any(|(x, y)| x.0 != y.0) {
        return Ok(false);
    }
    eq_seq(s, r.map(|x| x.1), q.map(|y| y.1))
}

/// `this.equals(fcn)` with both sides as FcnRcdValues (`order::fcn_eq`).
fn fcn_eq(s: &StorePin<'_>, x: Fn<'_>, y: Fn<'_>) -> R<bool> {
    let plan = FunctionComparison::new(x.len(), y.len(), matches!(x, Fn::Tuple(_)), matches!(y, Fn::Tuple(_)));
    if plan.length_order != Ordering::Equal {
        return Ok(false);
    }
    for i in plan.domains {
        if domain_cmp(s, x.key(i), y.key(i)) != Ordering::Equal {
            return Ok(false);
        }
    }
    for i in plan.values {
        if !eq_tlc_pin(s, x.val(i), y.val(i))? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// TLC `a.compareTo(b)` on handles (`order::cmp_tlc`).
pub fn cmp_tlc(s: &Store, a: u64, b: u64) -> R<Ordering> {
    cmp_tlc_pin(&s.pin(), a, b)
}

/// TLC `a.compareTo(b)` on handles using an already-pinned store.
pub fn cmp_tlc_pin(s: &StorePin<'_>, a: u64, b: u64) -> R<Ordering> {
    cmp_tlc_mapped_pin(s, a, &IdentityAtomMap, b, &IdentityAtomMap, true)
}

#[inline]
fn map_immediate<M: AtomMap>(h: u64, p: &M) -> R<u64> {
    if M::ALWAYS_IDENTITY || p.is_identity() {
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
/// directly on pinned `Store` handles. Monomorphizing over `(IdentityAtomMap,
/// IdentityAtomMap)` eliminates all permutation and re-sorting work for
/// [`cmp_tlc_pin`].
pub(super) fn cmp_tlc_mapped_pin<A: AtomMap, B: AtomMap>(s: &StorePin<'_>, a: u64, pa: &A, b: u64, pb: &B, same_map: bool) -> R<Ordering> {
    if !s.is_valid(a) || !s.is_valid(b) {
        return Err(RefOpError::Eval);
    }
    if a == b && same_map {
        return Ok(Ordering::Equal);
    }
    if !(A::ALWAYS_IDENTITY && B::ALWAYS_IDENTITY) && pa.is_identity() && pb.is_identity() {
        return cmp_tlc_pin(s, a, b);
    }
    let a = map_immediate(a, pa)?;
    let b = map_immediate(b, pb)?;
    if a == b && is_immediate(a) {
        return Ok(Ordering::Equal);
    }
    match (tag(a), tag(b)) {
        (TAG_INT, TAG_INT) => return Ok((a as i64 >> scalar::TAG_BITS).cmp(&(b as i64 >> scalar::TAG_BITS))),
        // (Strings by `Sym` order: their ids; Booleans by payload.)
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
        (View::Set(x), View::Set(y)) => cmp_sets_mapped(s, x, pa, y, pb, same_map),
        (View::Set(x), View::Interval(lo, hi)) => cmp_set_interval_mapped(s, x, pa, lo, hi, true),
        (View::Interval(lo, hi), View::Set(y)) => cmp_set_interval_mapped(s, y, pb, lo, hi, false),
        (View::Fn(x), View::Fn(y)) => cmp_fns_mapped(s, x, pa, y, pb, same_map),
        _ => Err(RefOpError::Eval),
    }
}

fn cmp_with_int_mapped<M: AtomMap>(s: &StorePin<'_>, h: u64, p: &M, v: i64, h_left: bool) -> R<Ordering> {
    let h = map_immediate(h, p)?;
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
/// by `cmp_tlc_mapped_pin(s, u, p, v, p, true)`.
fn sort_handles_tlc<M: AtomMap>(s: &StorePin<'_>, buf: &mut [u64], p: &M) -> R<()> {
    let n = buf.len();
    if n <= 1 {
        return Ok(());
    }
    if n <= 16 {
        for i in 1..n {
            let cur = buf[i];
            let mut j = i;
            while j > 0 && cmp_tlc_mapped_pin(s, cur, p, buf[j - 1], p, true)? == Ordering::Less {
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
                if cmp_tlc_mapped_pin(s, buf[i], p, buf[j], p, true)? != Ordering::Greater {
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

fn cmp_sets_mapped<A: AtomMap, B: AtomMap>(s: &StorePin<'_>, x: &[u64], pa: &A, y: &[u64], pb: &B, same_map: bool) -> R<Ordering> {
    let c = x.len().cmp(&y.len());
    if c != Ordering::Equal || x.is_empty() {
        return Ok(c);
    }
    let n = x.len();
    if n == 1 {
        return cmp_tlc_mapped_pin(s, x[0], pa, y[0], pb, same_map);
    }
    if (A::ALWAYS_IDENTITY || pa.is_identity()) && (B::ALWAYS_IDENTITY || pb.is_identity()) {
        return cmp_seq_mapped(s, x.iter().copied(), pa, y.iter().copied(), pb, same_map);
    }
    let mut xs_inline = [0u64; 16];
    let mut ys_inline = [0u64; 16];
    let mut xs_heap = Vec::new();
    let mut ys_heap = Vec::new();
    let sx: &[u64] = if A::ALWAYS_IDENTITY || pa.is_identity() {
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
    let sy: &[u64] = if B::ALWAYS_IDENTITY || pb.is_identity() {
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
    cmp_seq_mapped(s, sx.iter().copied(), pa, sy.iter().copied(), pb, same_map)
}

fn cmp_set_interval_mapped<M: AtomMap>(s: &StorePin<'_>, es: &[u64], p: &M, lo: i64, hi: i64, set_left: bool) -> R<Ordering> {
    let n = interval_len(lo, hi);
    let c = if set_left { es.len().cmp(&n) } else { n.cmp(&es.len()) };
    if c != Ordering::Equal || n == 0 {
        return Ok(c);
    }
    if M::ALWAYS_IDENTITY || p.is_identity() {
        for (&h, v) in es.iter().zip(lo..=hi) {
            let c = cmp_with_int_mapped(s, h, p, v, set_left)?;
            if c != Ordering::Equal {
                return Ok(c);
            }
        }
        return Ok(Ordering::Equal);
    }
    let mut inline = [0u64; 16];
    let mut heap = Vec::new();
    let sorted: &[u64] = if es.len() <= 16 {
        inline[..es.len()].copy_from_slice(es);
        sort_handles_tlc(s, &mut inline[..es.len()], p)?;
        &inline[..es.len()]
    } else {
        heap.extend_from_slice(es);
        sort_handles_tlc(s, &mut heap, p)?;
        &heap
    };
    for (&h, v) in sorted.iter().zip(lo..=hi) {
        let c = cmp_with_int_mapped(s, h, p, v, set_left)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

fn cmp_seq_mapped<A: AtomMap, B: AtomMap>(
    s: &StorePin<'_>,
    a: impl Iterator<Item = u64>,
    pa: &A,
    b: impl Iterator<Item = u64>,
    pb: &B,
    same_map: bool,
) -> R<Ordering> {
    for (x, y) in a.zip(b) {
        let c = cmp_tlc_mapped_pin(s, x, pa, y, pb, same_map)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

#[allow(clippy::too_many_arguments)]
fn record_cmp_mapped<A: AtomMap, B: AtomMap>(
    s: &StorePin<'_>,
    r: impl Iterator<Item = (Sym, u64)> + Clone,
    q: impl Iterator<Item = (Sym, u64)> + Clone,
    n: usize,
    m: usize,
    pa: &A,
    pb: &B,
    same_map: bool,
) -> R<Ordering> {
    let c = n.cmp(&m);
    if c != Ordering::Equal {
        return Ok(c);
    }
    for (x, y) in r.clone().zip(q.clone()) {
        let c = x.0.cmp(&y.0);
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    cmp_seq_mapped(s, r.map(|x| x.1), pa, q.map(|y| y.1), pb, same_map)
}

fn cmp_fns_mapped<A: AtomMap, B: AtomMap>(s: &StorePin<'_>, x: Fn<'_>, pa: &A, y: Fn<'_>, pb: &B, same_map: bool) -> R<Ordering> {
    match (x, y) {
        (Fn::Tuple(t), Fn::Tuple(u)) => {
            let c = t.len().cmp(&u.len());
            if c != Ordering::Equal {
                return Ok(c);
            }
            cmp_seq_mapped(s, t.iter().copied(), pa, u.iter().copied(), pb, same_map)
        }
        (Fn::Record(r), Fn::Record(q)) => record_cmp_mapped(s, r.iter().copied(), q.iter().copied(), r.len(), q.len(), pa, pb, same_map),
        // `<<>>` converts to the empty record; `r` is non-empty.
        (Fn::Record(r), Fn::Tuple([])) => Ok(r.len().cmp(&0)),
        (Fn::Record(r), Fn::Fcn(k, v)) if (B::ALWAYS_IDENTITY || pb.is_identity()) && super::fcn_alias(k) == super::Alias::Record => {
            let q = k.iter().zip(v).map(|(k, v)| (sym_of(*k), *v));
            record_cmp_mapped(s, r.iter().copied(), q, r.len(), k.len(), pa, pb, same_map)
        }
        _ => fcn_cmp_mapped(s, x, pa, y, pb, same_map),
    }
}

/// `order::fcn_cmp` under atom maps `(pa, pb)`.
fn fcn_cmp_mapped<A: AtomMap, B: AtomMap>(s: &StorePin<'_>, x: Fn<'_>, pa: &A, y: Fn<'_>, pb: &B, same_map: bool) -> R<Ordering> {
    let plan = FunctionComparison::new(x.len(), y.len(), matches!(x, Fn::Tuple(_)), matches!(y, Fn::Tuple(_)));
    if plan.length_order != Ordering::Equal {
        return Ok(plan.length_order);
    }
    let ord_x = match x {
        Fn::Fcn(kx, _) if !(A::ALWAYS_IDENTITY || pa.is_identity()) => {
            let mut ord: Vec<usize> = (0..kx.len()).collect();
            ord.sort_unstable_by(|&i, &j| domain_cmp_mapped(s, kx[i], pa, kx[j], pa, true));
            Some(ord)
        }
        _ => None,
    };
    let ord_y = match y {
        Fn::Fcn(ky, _) if !(B::ALWAYS_IDENTITY || pb.is_identity()) => {
            let mut ord: Vec<usize> = (0..ky.len()).collect();
            ord.sort_unstable_by(|&i, &j| domain_cmp_mapped(s, ky[i], pb, ky[j], pb, true));
            Some(ord)
        }
        _ => None,
    };
    let ix = |i: usize| ord_x.as_ref().map_or(i, |o| o[i]);
    let iy = |i: usize| ord_y.as_ref().map_or(i, |o| o[i]);
    // Record field names and Tuple indices never permute; only Fcn keys do.
    match (matches!(x, Fn::Fcn(..)), matches!(y, Fn::Fcn(..))) {
        (true, true) => {
            for i in plan.domains {
                let c = domain_cmp_mapped(s, x.key(ix(i)), pa, y.key(iy(i)), pb, same_map);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
        }
        (true, false) => {
            let id_same = pa.is_identity();
            for i in plan.domains {
                let c = domain_cmp_mapped(s, x.key(ix(i)), pa, y.key(iy(i)), &IdentityAtomMap, id_same);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
        }
        (false, true) => {
            let id_same = pb.is_identity();
            for i in plan.domains {
                let c = domain_cmp_mapped(s, x.key(ix(i)), &IdentityAtomMap, y.key(iy(i)), pb, id_same);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
        }
        (false, false) => {
            for i in plan.domains {
                let c = domain_cmp_mapped(s, x.key(ix(i)), &IdentityAtomMap, y.key(iy(i)), &IdentityAtomMap, true);
                if c != Ordering::Equal {
                    return Ok(c);
                }
            }
        }
    }
    for i in plan.values {
        let c = cmp_tlc_mapped_pin(s, x.val(ix(i)), pa, y.val(iy(i)), pb, same_map)?;
        if c != Ordering::Equal {
            return Ok(c);
        }
    }
    Ok(Ordering::Equal)
}

fn permute_thawed<M: AtomMap>(s: &StorePin<'_>, h: u64, p: &M) -> Value {
    let v = s.thaw(h);
    if M::ALWAYS_IDENTITY || p.is_identity() {
        return v;
    }
    tlx_value::ops::permute_shared(&v, &|atom| p.map_sym(atom).map(SymAtom::to_value)).ok().flatten().unwrap_or(v)
}

/// D-31: unlike mapped values, unequal domain-key kinds have a total order.
/// Keep the allocation-free comparison for ordinary domains. Frozen values
/// contain no lazy values, so structural comparison cannot fail here.
fn domain_cmp(s: &StorePin<'_>, a: u64, b: u64) -> Ordering {
    domain_cmp_mapped(s, a, &IdentityAtomMap, b, &IdentityAtomMap, true)
}

fn domain_cmp_mapped<A: AtomMap, B: AtomMap>(s: &StorePin<'_>, a: u64, pa: &A, b: u64, pb: &B, same_map: bool) -> Ordering {
    if let (Ok(ma), Ok(mb)) = (map_immediate(a, pa), map_immediate(b, pb)) {
        let (ka, kb) = (comparison_kind(s, ma), comparison_kind(s, mb));
        if ka != kb {
            return ka.cmp(&kb);
        }
        if let Ok(c) = cmp_tlc_mapped_pin(s, a, pa, b, pb, same_map) {
            return c;
        }
    }
    permute_thawed(s, a, pa).cmp(&permute_thawed(s, b, pb))
}

/// Decode the representation; the kind order itself belongs to tlx-value.
pub(super) fn comparison_kind(s: &StorePin<'_>, h: u64) -> ComparisonKind {
    match view(s, h) {
        View::Imm(h) => match tag(h) {
            TAG_MODEL_VALUE => ComparisonKind::ModelValue,
            TAG_BOOL => ComparisonKind::Bool,
            TAG_INT => ComparisonKind::Int,
            TAG_STR => ComparisonKind::Str,
            _ => unreachable!("validated immediate"),
        },
        View::BigInt(_) => ComparisonKind::Int,
        View::Set(_) | View::Interval(..) => ComparisonKind::Set,
        View::Fn(_) => ComparisonKind::Function,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_value::{ops, order, Value};

    #[test]
    fn stored_function_decisions_match_boxed_consumers() {
        let store = Store::new(usize::MAX);
        let keys = [
            Value::model_value("matrix_untyped"),
            Value::model_value("x_matrix"),
            Value::TRUE,
            Value::Int(2),
            Value::str("matrix_key"),
            Value::set_from(vec![Value::Int(2)]).unwrap(),
            Value::tuple(vec![Value::Int(2)]),
            Value::record(vec![(Sym::new("matrix_key"), Value::Int(2))]),
        ];
        let mut functions: Vec<_> = keys.iter().map(|k| ops::single_fcn(k.clone(), Value::Int(0)).unwrap()).collect();
        functions.extend([
            Value::tuple(vec![Value::Int(0)]),
            ops::single_fcn(Value::Int(1), Value::Int(0)).unwrap(),
            Value::fcn_over(&Value::Interval(1, 1), vec![(Value::Int(1), Value::Int(0))]).unwrap(),
            Value::empty_fcn(),
            Value::tuple(vec![]),
        ]);
        // Equal domains expose a mapped error; unequal domains hide it.
        for key in [2, 3] {
            for value in [Value::Int(0), Value::str("mapped_error")] {
                functions.push(Value::fcn_rcd_from_pairs(vec![(Value::Int(0), value), (Value::Int(key), Value::Int(9))]).unwrap());
            }
        }
        let handles: Vec<_> = functions.iter().map(|v| store.freeze(v).unwrap()).collect();
        for (i, a) in functions.iter().enumerate() {
            for (j, b) in functions.iter().enumerate() {
                assert_eq!(cmp_tlc(&store, handles[i], handles[j]).ok(), order::cmp_tlc(a, b).ok(), "{a} vs {b}");
                assert_eq!(eq_tlc(&store, handles[i], handles[j]).ok(), order::eq_tlc(a, b).ok(), "{a} = {b}");
            }
        }
    }
}

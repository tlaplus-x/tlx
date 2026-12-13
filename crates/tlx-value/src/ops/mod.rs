//! Set, function and sequence operations with TLC semantics.
//! Enumeration order follows tlc-semantics.md §1.5.
//!
//! Lazy vs eager (mirrors TLC's `Reducible` logic, `TI/Tool.java:2682-2702`):
//! - `union`: eager (a normalized `Set`) when both sides are `Set`/`Interval`;
//!   if one side is an empty `Set`/`Interval` the *other side* is returned
//!   unchanged; otherwise `LazySet::Cup` (with the enumerated side first when
//!   exactly one side is a `Set`/`Interval`, like TLC's `arg2.cup(arg1)`).
//! - `intersect`: eager when either side is a `Set`/`Interval` (filters that
//!   side, left first); otherwise `LazySet::Cap`.
//! - `difference`: eager when the left side is a `Set`/`Interval`; otherwise
//!   `LazySet::Diff`.
//! - `big_union`: eager only when the argument is a `Set` whose elements are
//!   all `Set`s (not intervals / lazy sets); otherwise `LazySet::Union`.
//! - `powerset`, `fcn_set`, `product`, `record_set`, `seq_set`: always lazy.
//!
//! Submodules: `member` (`\in`), `enumerate` (enumeration order),
//! `sets` (set algebra, cardinality, set constructors), `fcns` (functions and
//! records), `seqs` (sequences and strings as sequences).

mod enumerate;
mod fcns;
pub(crate) mod ksubset;
mod member;
mod seqs;
mod sets;

use std::sync::Arc;

use crate::error::err;
use crate::lazy::LazySet;
use crate::value::Value;
use crate::Result;
use crate::{Sym, SymAtom};

pub use enumerate::{
    bound_kind, enumerate, enumerate_normalized, for_each_constrained_subset, for_each_element, for_each_enumerated,
    for_each_enumerated_seqs, for_each_enumerated_subsets, materialization_error, normalize_enumerated, over_set_bound, size_fact,
    size_if_known, streams_normalized, BoundKind, SeqsVisitor, SizeFact, SubsetBase, SubsetVisitor,
};
pub use fcns::{apply, apply_ref, apply_tuple_ref, domain, except, fcn_domain_index, fcn_merge, field, field_ref, select, single_fcn};
pub use ksubset::ksubset;
pub use member::member;
pub use seqs::{append, concat, head, len, seq_set, subseq, tail};
pub use sets::{
    big_union, cardinality, cardinality_of_normalized, difference, fcn_set, intersect, interval, is_finite_set, overridden_size_error,
    powerset, product, record_set, sets_disjoint, size, subseteq, union,
};

pub(super) fn lazy(l: LazySet) -> Value {
    Value::LazySet(Arc::new(l))
}

/// TLC's `instanceof Enumerable`: sets that can (in principle) be enumerated.
/// False for `Seq(S)`, `Nat`, `Int`, `STRING` and non-sets.
pub fn is_enumerable(s: &Value) -> bool {
    match s {
        Value::Set(_) | Value::Interval(..) => true,
        Value::LazySet(l) => !matches!(**l, LazySet::Seq(_) | LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any),
        _ => false,
    }
}

/// TLC's `instanceof Reducible`: eager sets/intervals whose elements TLC
/// filters directly on `\cap` and `\` (retaining their element witnesses).
pub fn is_reducible(s: &Value) -> bool {
    matches!(s, Value::Set(_) | Value::Interval(..)) || matches!(s, Value::LazySet(l) if matches!(**l, LazySet::Enum(_)))
}

/// Advance `idx`, a strictly increasing combination of indices into `0..n`
/// (`idx.len() <= n`), to the next combination in lexicographic order;
/// returns `false`, leaving `idx` unchanged, after the last one. This is the
/// advance step of TLC's `KElementEnumerator`, shared by `ops::ksubset`'s
/// enumeration and by `SUBSET S`, which walks every size `k` in `0..=n` over
/// the same ordered element list.
pub(super) fn next_combination(idx: &mut [usize], n: usize) -> bool {
    let k = idx.len();
    debug_assert!(k <= n, "no successor of a combination longer than the source");
    let mut i = k;
    while i > 0 && idx[i - 1] == n - k + (i - 1) {
        i -= 1;
    }
    if i == 0 {
        return false;
    }
    idx[i - 1] += 1;
    for j in i..k {
        idx[j] = idx[j - 1] + 1;
    }
    true
}

/// TLC's `isEmpty` with its errors: for a value that is not a set (and for
/// `Any`), and for a set TLC must enumerate but cannot.
pub fn is_empty_checked(s: &Value) -> Result<bool> {
    match s {
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) => Ok(es.is_empty()),
            LazySet::Any => err(format!("Shouldn't call isEmpty() on value {s}")),
            LazySet::KSubset(k, base) => ksubset::no_elements(*k, base),
            LazySet::FcnSet(d, r) => Ok(!is_empty_checked(d)? && is_empty_checked(r)?),
            LazySet::Product(sets) => {
                for x in sets {
                    if is_empty_checked(x)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            LazySet::RecordSet(fields) => {
                for (_, x) in fields {
                    if is_empty_checked(x)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            // (Value.isEmpty: whether the enumeration has a first element.)
            LazySet::Union(_) | LazySet::Cup(..) | LazySet::Cap(..) | LazySet::Diff(..) | LazySet::Custom(_) => {
                let mut none = true;
                for_each_enumerated(s, &mut |_| {
                    none = false;
                    Ok(false)
                })?;
                Ok(none)
            }
            _ => Ok(is_empty_set(s)),
        },
        Value::Set(_) | Value::Interval(..) => Ok(is_empty_set(s)),
        _ => err(format!("Shouldn't call isEmpty() on value {s}")),
    }
}

/// Cheap emptiness test (TLC `isEmpty`); unknown cases count as non-empty.
pub(super) fn is_empty_set(s: &Value) -> bool {
    match s {
        Value::Set(e) => e.is_empty(),
        Value::Interval(lo, hi) => hi < lo,
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) => es.is_empty(),
            LazySet::Subset(_) | LazySet::Seq(_) | LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any => false,
            LazySet::FcnSet(d, r) => !is_empty_set(d) && is_empty_set(r),
            LazySet::Product(sets) => sets.iter().any(is_empty_set),
            LazySet::RecordSet(fields) => fields.iter().any(|(_, s)| is_empty_set(s)),
            LazySet::Cup(a, b) => is_empty_set(a) && is_empty_set(b),
            LazySet::KSubset(k, base) => ksubset::no_elements(*k, base).unwrap_or(false),
            _ => matches!(cardinality(s), Ok(0)),
        },
        _ => false,
    }
}

// ---- symmetry ----

#[derive(Clone, Copy)]
enum FcnLayoutCtx<'a> {
    Parts(&'a crate::ScalarsetLayout, &'a crate::ScalarsetLayout),
    Record(&'a [(Sym, crate::ScalarsetLayout)]),
}

trait PermLayout: Copy {
    type FcnCtx: Copy;
    const IS_PLAIN: bool;

    fn is_plain(self) -> bool;
    fn select(self, v: &Value) -> Self;
    fn is_int_key(self) -> bool;
    fn set_elem(self) -> Self;
    fn tuple_elem(self, i: usize, len: usize) -> Self;
    fn tuple_int_key_range(self) -> Option<Self>;
    fn record_field(self, field: Sym, fields: &[(Sym, Value)]) -> Self;
    fn fcn_ctx(self) -> Self::FcnCtx;
    fn fcn_entry(ctx: Self::FcnCtx, key: &Value) -> (Self, Self);
}

#[derive(Clone, Copy)]
struct PlainLayout;

impl PermLayout for PlainLayout {
    type FcnCtx = ();
    const IS_PLAIN: bool = true;

    #[inline]
    fn is_plain(self) -> bool {
        true
    }

    #[inline]
    fn select(self, _v: &Value) -> Self {
        self
    }

    #[inline]
    fn is_int_key(self) -> bool {
        false
    }

    #[inline]
    fn set_elem(self) -> Self {
        self
    }

    #[inline]
    fn tuple_elem(self, _i: usize, _len: usize) -> Self {
        self
    }

    #[inline]
    fn tuple_int_key_range(self) -> Option<Self> {
        None
    }

    #[inline]
    fn record_field(self, _field: Sym, _fields: &[(Sym, Value)]) -> Self {
        self
    }

    #[inline]
    fn fcn_ctx(self) -> Self::FcnCtx {}

    #[inline]
    fn fcn_entry(_ctx: Self::FcnCtx, _key: &Value) -> (Self, Self) {
        (PlainLayout, PlainLayout)
    }
}

impl<'a> PermLayout for &'a crate::ScalarsetLayout {
    type FcnCtx = FcnLayoutCtx<'a>;
    const IS_PLAIN: bool = false;

    #[inline]
    fn is_plain(self) -> bool {
        matches!(self, crate::ScalarsetLayout::Plain)
    }

    #[inline]
    fn select(self, v: &Value) -> Self {
        self.select_for_value(v)
    }

    #[inline]
    fn is_int_key(self) -> bool {
        matches!(self, crate::ScalarsetLayout::IntKey)
    }

    #[inline]
    fn set_elem(self) -> Self {
        crate::ScalarsetLayout::set_elem(self)
    }

    #[inline]
    fn tuple_elem(self, i: usize, len: usize) -> Self {
        crate::ScalarsetLayout::tuple_elem(self, i, len)
    }

    #[inline]
    fn tuple_int_key_range(self) -> Option<Self> {
        crate::ScalarsetLayout::tuple_int_key_range(self)
    }

    #[inline]
    fn record_field(self, field: Sym, fields: &[(Sym, Value)]) -> Self {
        crate::ScalarsetLayout::record_field(self, field, fields)
    }

    #[inline]
    fn fcn_ctx(self) -> Self::FcnCtx {
        // An Fcn with string keys may have a Record layout (TLA+ extensional equality).
        if let crate::ScalarsetLayout::Record(fs) = self {
            FcnLayoutCtx::Record(fs)
        } else {
            let (dom_l, range_l) = self.fcn_parts();
            FcnLayoutCtx::Parts(dom_l, range_l)
        }
    }

    #[inline]
    fn fcn_entry(ctx: Self::FcnCtx, key: &Value) -> (Self, Self) {
        match ctx {
            FcnLayoutCtx::Parts(dom_l, range_l) => (dom_l, range_l),
            FcnLayoutCtx::Record(fs) => {
                let fl = match key {
                    Value::Str(s) => fs.iter().find(|(fk, _)| fk == s).map_or(&crate::ScalarsetLayout::Plain, |(_, l)| l),
                    _ => &crate::ScalarsetLayout::Plain,
                };
                (&crate::ScalarsetLayout::Plain, fl)
            }
        }
    }
}

fn permute_int_key_tuple<L: PermLayout>(es: &[Value], rng_l: L, image: &impl Fn(SymAtom) -> Option<Value>) -> Result<Option<Value>> {
    if es.is_empty() {
        return Ok(None);
    }
    let n = es.len();
    let mut keys_changed = false;
    let mut vals_changed = false;
    let mut in_range_bij = true;
    let mut mapped_slots: Vec<Option<usize>> = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    let mut key_vals: Vec<Value> = Vec::with_capacity(n);
    let mut val_imgs: Vec<Option<Value>> = Vec::with_capacity(n);
    for (i, e) in es.iter().enumerate() {
        let orig_k = (i as i64) + 1;
        let k2 = i32::try_from(orig_k).ok().and_then(|k| image(SymAtom::Int(k)));
        let k_val = match k2 {
            Some(kv) => {
                if kv != Value::Int(orig_k) {
                    keys_changed = true;
                }
                kv
            }
            None => Value::Int(orig_k),
        };
        let slot = match &k_val {
            Value::Int(j) if *j >= 1 && (*j as usize) <= n => {
                let idx = (*j as usize) - 1;
                if seen[idx] {
                    in_range_bij = false;
                    None
                } else {
                    seen[idx] = true;
                    Some(idx)
                }
            }
            _ => {
                in_range_bij = false;
                None
            }
        };
        mapped_slots.push(slot);
        key_vals.push(k_val);
        let v2 = permute_shared_inner(e, rng_l, image)?;
        if v2.is_some() {
            vals_changed = true;
        }
        val_imgs.push(v2);
    }
    if !keys_changed && !vals_changed {
        return Ok(None);
    }
    if in_range_bij {
        let mut out: Vec<Option<Value>> = vec![None; n];
        for ((slot, v2), orig) in mapped_slots.into_iter().zip(val_imgs).zip(es.iter()) {
            out[slot.expect("in_range_bij")] = Some(v2.unwrap_or_else(|| orig.clone()));
        }
        let tuple: Vec<Value> = out.into_iter().map(|v| v.expect("bijection covers 0..n")).collect();
        return Ok(Some(Value::tuple(tuple)));
    }
    let pairs: Vec<(Value, Value)> =
        key_vals.into_iter().zip(val_imgs).zip(es.iter()).map(|((k, v2), orig)| (k, v2.unwrap_or_else(|| orig.clone()))).collect();
    Ok(Some(Value::fcn_from_pairs(pairs)?))
}

fn map_slice_shared<L: PermLayout>(
    es: &[Value],
    elem_layout: impl Fn(usize) -> L,
    image: &impl Fn(SymAtom) -> Option<Value>,
) -> Result<Option<Vec<Value>>> {
    for (i, e) in es.iter().enumerate() {
        if let Some(first) = permute_shared_inner(e, elem_layout(i), image)? {
            let mut out = Vec::with_capacity(es.len());
            out.extend_from_slice(&es[..i]);
            out.push(first);
            for (j, e) in es[i + 1..].iter().enumerate() {
                out.push(permute_shared_inner(e, elem_layout(i + 1 + j), image)?.unwrap_or_else(|| e.clone()));
            }
            return Ok(Some(out));
        }
    }
    Ok(None)
}

fn permute_shared_inner<L: PermLayout>(v: &Value, layout: L, image: &impl Fn(SymAtom) -> Option<Value>) -> Result<Option<Value>> {
    if !L::IS_PLAIN && layout.is_plain() {
        return permute_shared_inner(v, PlainLayout, image);
    }
    if matches!(v, Value::LazySet(_) | Value::LazyFcn(_)) {
        let n = v.normalize()?;
        return Ok(Some(permute_shared_inner(&n, layout, image)?.unwrap_or(n)));
    }
    let layout = layout.select(v);
    if !L::IS_PLAIN && layout.is_plain() {
        return permute_shared_inner(v, PlainLayout, image);
    }
    Ok(match v {
        Value::ModelValue(m) => image(SymAtom::Model(*m)),
        Value::Str(s) => image(SymAtom::Str(*s)),
        Value::Int(n) => {
            if layout.is_int_key() {
                i32::try_from(*n).ok().and_then(|k| image(SymAtom::Int(k)))
            } else {
                None
            }
        }
        Value::Bool(_) | Value::Interval(..) => None,
        Value::Set(es) => {
            let elem_l = layout.set_elem();
            map_slice_shared(es, |_| elem_l, image)?.map(Value::set_from).transpose()?
        }
        Value::Tuple(es) => {
            if let Some(rng_l) = layout.tuple_int_key_range() {
                permute_int_key_tuple(es, rng_l, image)?
            } else {
                let len = es.len();
                map_slice_shared(es, |i| layout.tuple_elem(i, len), image)?.map(Value::tuple)
            }
        }
        Value::Record(fs) => {
            for (i, (k, x)) in fs.iter().enumerate() {
                if let Some(first) = permute_shared_inner(x, layout.record_field(*k, fs), image)? {
                    let mut out: Vec<(Sym, Value)> = fs.to_vec();
                    out[i].1 = first;
                    for (k, val) in &mut out[i + 1..] {
                        if let Some(x) = permute_shared_inner(val, layout.record_field(*k, fs), image)? {
                            *val = x;
                        }
                    }
                    return Ok(Some(Value::Record(out.into())));
                }
            }
            None
        }
        Value::Fcn(ps, d) => {
            let fctx = layout.fcn_ctx();
            let mut out: Option<Vec<(Value, Value)>> = None;
            let mut keys_changed = false;
            for (i, (k, x)) in ps.iter().enumerate() {
                let (kl, vl) = L::fcn_entry(fctx, k);
                let k2 = permute_shared_inner(k, kl, image)?;
                let x2 = permute_shared_inner(x, vl, image)?;
                if k2.is_none() && x2.is_none() {
                    continue;
                }
                keys_changed |= k2.is_some();
                let o = out.get_or_insert_with(|| ps.to_vec());
                if let Some(k2) = k2 {
                    o[i].0 = k2;
                }
                if let Some(x2) = x2 {
                    o[i].1 = x2;
                }
            }
            match out {
                None => None,
                // Keys in place: still sorted.
                Some(o) if !keys_changed => Some(Value::Fcn(o.into(), *d)),
                // (Still a function over an enumerated domain.)
                Some(o) => Some(Value::fcn_rcd_from_pairs(o)?),
            }
        }
        Value::LazySet(_) | Value::LazyFcn(_) => unreachable!("normalized above"),
    })
}

/// `permute` that shares the subvalues containing no moved atom
/// (they are not rebuilt) and returns `None` when nothing changes. `image`
/// maps a moved atom to its image (`None`: not moved).
pub fn permute_shared(v: &Value, image: &impl Fn(SymAtom) -> Option<Value>) -> Result<Option<Value>> {
    permute_shared_inner(v, PlainLayout, image)
}

/// Apply a model-value permutation (`perm` maps a model value to its image,
/// or `None` to leave it unchanged) to every model value inside `v`
/// (TLC `Value.permute`, used for SYMMETRY). The result is canonical.
pub fn permute(v: &Value, perm: &dyn Fn(SymAtom) -> Option<Value>) -> Result<Value> {
    Ok(match v {
        Value::ModelValue(m) => perm(SymAtom::Model(*m)).unwrap_or_else(|| v.clone()),
        Value::Bool(_) | Value::Int(_) | Value::Interval(..) => v.clone(),
        Value::Str(s) => perm(SymAtom::Str(*s)).unwrap_or_else(|| v.clone()),
        Value::Set(es) => Value::set_from(es.iter().map(|e| permute(e, perm)).collect::<Result<_>>()?)?,
        Value::Tuple(es) => Value::tuple(es.iter().map(|e| permute(e, perm)).collect::<Result<_>>()?),
        Value::Record(fs) => Value::record(fs.iter().map(|(k, x)| Ok((*k, permute(x, perm)?))).collect::<Result<_>>()?),
        Value::Fcn(ps, _) => {
            Value::fcn_rcd_from_pairs(ps.iter().map(|(k, x)| Ok((permute(k, perm)?, permute(x, perm)?))).collect::<Result<_>>()?)?
        }
        Value::LazySet(_) | Value::LazyFcn(_) => permute(&v.normalize()?, perm)?,
    })
}

/// Position-directed variant of [`permute_shared`]: permutes `ModelValue` and
/// `Str` atoms everywhere, and permutes `Value::Int` ONLY at positions marked
/// [`crate::ScalarsetLayout::IntKey`].
pub fn permute_shared_with_layout(
    v: &Value,
    layout: &crate::ScalarsetLayout,
    image: &impl Fn(SymAtom) -> Option<Value>,
) -> Result<Option<Value>> {
    permute_shared_inner(v, layout, image)
}

/// Position-directed variant of [`permute`], always returning a canonical [`Value`].
pub fn permute_with_layout(v: &Value, layout: &crate::ScalarsetLayout, perm: &dyn Fn(SymAtom) -> Option<Value>) -> Result<Value> {
    Ok(permute_shared_with_layout(v, layout, &|a| perm(a))?.unwrap_or_else(|| v.clone()))
}

//! Structural permuted-image comparison (`cmp_images_mode`, `PermMap`,
//! `ImageOrder`) for `Value`-based `SYMMETRY` orbit canonicalization.

use std::cmp::Ordering;

use tlx_value::order::{cmp_tlc, try_total_cmp};
use tlx_value::{ops, ScalarsetLayout, SymAtom, Value};

use super::explicit::FastPerm;
use super::factor::FactorizedGroup;

/// Functions and sets with at most this many elements are compared with
/// their images without building them (`cmp_images_mode`).
pub(super) const MAX_KEYS: usize = 64;

/// Comparison order used when selecting the least orbit representative.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CmpMode {
    /// TLC's `compareTo` (`cmp_tlc`), reporting errors on incomparable values.
    Tlc,
    /// Total structural order (`try_total_cmp`), used for projected orbits with
    /// internal sentinels that may have different types from retained values.
    Total,
}

impl CmpMode {
    #[inline]
    pub(super) fn cmp(self, a: &Value, b: &Value) -> tlx_value::Result<Ordering> {
        match self {
            CmpMode::Tlc => cmp_tlc(a, b),
            CmpMode::Total => try_total_cmp(a, b),
        }
    }
}

/// A permutation view used during zero-allocation `cmp_images_mode`.
#[derive(Clone, Copy)]
pub(super) enum PermMap<'a> {
    Id,
    Fast(&'a FastPerm),
    /// Direct factorized key-index -> target-index lookup table.
    Table(&'a FactorizedGroup, &'a [u16]),
    /// Support-disjoint semi-factorized `(coset, factor_img)` product.
    Semi(&'a FastPerm, &'a FactorizedGroup, &'a [u16]),
}

impl<'a> PermMap<'a> {
    #[inline]
    pub(super) fn from_semi(coset: Option<&'a FastPerm>, fg: &'a FactorizedGroup, img: Option<&'a [u16]>) -> Self {
        match (coset, img) {
            (None, None) => PermMap::Id,
            (Some(h), None) => PermMap::Fast(h),
            (None, Some(f)) => PermMap::Table(fg, f),
            (Some(h), Some(f)) => PermMap::Semi(h, fg, f),
        }
    }

    #[inline]
    pub(super) fn is_id(self) -> bool {
        matches!(self, PermMap::Id)
    }

    #[inline]
    pub(super) fn get(self, m: SymAtom) -> Option<&'a Value> {
        match self {
            PermMap::Id => None,
            PermMap::Fast(p) => p.get(m),
            PermMap::Table(fg, img) => fg.map_atom(m, img),
            PermMap::Semi(h, fg, img) => h.get(m).or_else(|| fg.map_atom(m, img)),
        }
    }

    pub(super) fn apply(self, v: &Value) -> tlx_value::Result<Option<Value>> {
        match self {
            PermMap::Id => Ok(None),
            PermMap::Fast(p) => p.apply(v),
            PermMap::Table(..) | PermMap::Semi(..) => ops::permute_shared(v, &|m| self.get(m).cloned()),
        }
    }

    pub(super) fn apply_with_layout(self, v: &Value, layout: &ScalarsetLayout) -> tlx_value::Result<Option<Value>> {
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
pub(super) fn is_record_key_bag(v: &Value) -> bool {
    matches!(v, Value::Fcn(ps, _) if !ps.is_empty() && ps.len() <= MAX_KEYS && ps.iter().all(|(k, _)| matches!(k, Value::Record(_))))
}

/// `cmp_tlc(p(a), q(b))` (or `try_total_cmp` when `mode == CmpMode::Total`),
/// comparing component by component without building the images where their
/// structure follows from `a` and `b`.
pub(super) fn cmp_images_mode(
    mode: CmpMode,
    p: PermMap,
    a: &Value,
    q: PermMap,
    b: &Value,
    layout: &ScalarsetLayout,
) -> tlx_value::Result<Ordering> {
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
pub(super) fn cmp_images_with_mode(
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
pub(super) struct ImageOrder {
    pub(super) src: [u8; MAX_KEYS],
    pub(super) known: usize,
    used: u64,
}

impl ImageOrder {
    pub(super) fn new(p: PermMap, n: usize, key: Keys, key_layout: &ScalarsetLayout) -> Option<ImageOrder> {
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

#[cfg(test)]
thread_local! {
    pub(super) static CMP_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

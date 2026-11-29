//! Representation-agnostic TLC orbit-comparability oracle.
//!
//! Determines whether `cmp_tlc(p(v), q(v))` is guaranteed to succeed (never
//! raise an incomparable-value error) for every pair of kind-preserving
//! permutations `p, q` moving atoms accepted by `is_moved`. Shared between
//! boxed `Value`s (`tlx-eval`) and pinned value-store handles (`tlx-layout`)
//! via [`OrbitCmpView`] so both tiers enforce identical safety rules.

use std::ops::ControlFlow;

use crate::intern::Sym;
use crate::order::{eq_tlc, self_comparison_is_inert};
use crate::scalarset::ScalarsetLayout;
use crate::value::{SymAtom, Value};

/// Concrete TLC comparison kind for orbit-compatibility grouping.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CmpKind {
    Bool,
    Int,
    Str,
    TypedMv(char),
    Set,
    Tuple,
    Record,
    Fcn,
}

/// Structural classification of one item for orbit-comparability analysis.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OrbitKind {
    /// Inert scalar (`Bool`, `Int`, `Str`, `ModelValue`).
    Scalar,
    /// Checked-inert `Interval` (`non_empty` is `lo <= hi`).
    Interval { non_empty: bool },
    /// Enumerated set with `len` elements.
    Set(usize),
    /// Tuple with `len` elements.
    Tuple(usize),
    /// Record with `len` sorted `(Sym, value)` fields.
    Record(usize),
    /// Function with `len` `(key, value)` entries.
    Fcn(usize),
    /// Lazy value, invalid handle, or oversized interval.
    Unsafe,
}

/// Carrier-independent read-only view over values (`&Value` or pinned store
/// handles `u64`) supporting zero-thaw / zero-copy orbit-safety inspection.
pub trait OrbitCmpView<'a> {
    type Item: Copy;

    /// Structural kind for recursive descent.
    fn kind(&self, item: Self::Item) -> OrbitKind;

    /// TLC comparison kind for mutual compatibility checks:
    /// - `None`: unsafe (lazy, invalid handle, or oversized interval)
    /// - `Some(None)`: untyped model value (compares with every kind)
    /// - `Some(Some(k))`: concrete [`CmpKind`]
    fn cmp_kind(&self, item: Self::Item) -> Option<Option<CmpKind>>;

    /// Representative integer item used when comparing an `Interval` against a `Set`.
    fn int_rep(&self) -> Self::Item;

    /// Whether `item` contains any atom accepted by `is_moved` (or is lazy).
    fn has_moved_atom(&self, item: Self::Item, is_moved: &impl Fn(SymAtom) -> bool) -> bool;

    /// Whether comparing `item` with itself cannot fail or run effects.
    fn self_cmp_inert(&self, item: Self::Item) -> bool;

    /// Whether `eq_tlc(a, b)` succeeds and returns `true`.
    fn eq_tlc(&self, a: Self::Item, b: Self::Item) -> bool;

    /// Element `idx` of a `Set` (`idx < len`).
    fn set_elem(&self, set: Self::Item, idx: usize) -> Self::Item;

    /// Element `idx` of a `Tuple` (`idx < len`).
    fn tuple_elem(&self, tup: Self::Item, idx: usize) -> Self::Item;

    /// `(field_name, field_value)` at `idx` of a `Record` (`idx < len`).
    fn record_field(&self, rec: Self::Item, idx: usize) -> (Sym, Self::Item);

    /// `(key, value)` at `idx` of an `Fcn` (`idx < len`).
    fn fcn_entry(&self, fcn: Self::Item, idx: usize) -> (Self::Item, Self::Item);
}

#[inline]
fn is_scalar_kind(k: CmpKind) -> bool {
    matches!(k, CmpKind::Bool | CmpKind::Int | CmpKind::Str | CmpKind::TypedMv(_))
}

/// Fast zero-allocation compatibility check for sequences of items (most TLA+
/// sets and functions have scalar keys/payloads); falls back to recursive
/// structural compatibility when structured items appear.
fn iter_orbit_cmp_compatible<'a, V: OrbitCmpView<'a>>(
    view: &V,
    len: usize,
    get: impl Fn(usize) -> V::Item,
    is_moved: &impl Fn(SymAtom) -> bool,
) -> bool {
    let mut scalar_kind: Option<CmpKind> = None;
    let mut has_structured = false;
    for i in 0..len {
        let Some(opt_k) = view.cmp_kind(get(i)) else {
            return false;
        };
        let Some(k) = opt_k else { continue };
        if is_scalar_kind(k) {
            if let Some(prev) = scalar_kind {
                if prev != k {
                    return false;
                }
            } else {
                scalar_kind = Some(k);
            }
        } else {
            if scalar_kind.is_some() {
                return false;
            }
            has_structured = true;
            break;
        }
    }
    if !has_structured {
        return true;
    }
    let items: Vec<V::Item> = (0..len).map(get).collect();
    items_orbit_cmp_compatible(view, &items, is_moved)
}

/// Check column-by-column compatibility of fixed-arity items (same-length
/// `Tuple`s, same-field `Record`s, or same-domain `Fcn`s), partitioning each
/// cohort by any moved-atom-free column so tagged variants (e.g. `<<0, FALSE>>`
/// vs `<<1, 42>>`) do not force cross-variant tail checks.
fn cohorts_columns_orbit_cmp_compatible<'a, V: OrbitCmpView<'a>>(
    view: &V,
    initial: Vec<Vec<V::Item>>,
    ncols: usize,
    is_moved: &impl Fn(SymAtom) -> bool,
    col_of: impl Fn(V::Item, usize) -> V::Item,
) -> bool {
    let mut cohorts = initial;
    let mut col_vals: Vec<V::Item> = Vec::new();
    for col in 0..ncols {
        let mut next: Vec<Vec<V::Item>> = Vec::new();
        for cohort in cohorts {
            if cohort.len() < 2 {
                continue;
            }
            col_vals.clear();
            col_vals.extend(cohort.iter().map(|&item| col_of(item, col)));
            if !items_orbit_cmp_compatible(view, &col_vals, is_moved) {
                return false;
            }
            if col + 1 == ncols {
                continue;
            }
            if col_vals.iter().all(|&item| !view.has_moved_atom(item, is_moved)) {
                let mut groups: Vec<(V::Item, Vec<V::Item>)> = Vec::new();
                for (item, &cv) in cohort.into_iter().zip(col_vals.iter()) {
                    if let Some((_, g)) = groups.iter_mut().find(|(rep, _)| view.eq_tlc(cv, *rep)) {
                        g.push(item);
                    } else {
                        groups.push((cv, vec![item]));
                    }
                }
                for (_, g) in groups {
                    if g.len() >= 2 {
                        next.push(g);
                    }
                }
            } else {
                next.push(cohort);
            }
        }
        if next.is_empty() {
            return true;
        }
        cohorts = next;
    }
    true
}

/// Whether `cmp_tlc(p(a), q(b))` is guaranteed to succeed for all `a, b` in
/// `items` and all kind-preserving permutations `p, q`.
fn items_orbit_cmp_compatible<'a, V: OrbitCmpView<'a>>(view: &V, items: &[V::Item], is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    let mut kind: Option<CmpKind> = None;
    for &item in items {
        let Some(opt_k) = view.cmp_kind(item) else {
            return false;
        };
        let Some(vk) = opt_k else { continue };
        if let Some(prev) = kind {
            if prev != vk {
                return false;
            }
        } else {
            kind = Some(vk);
        }
    }
    match kind {
        None | Some(CmpKind::Bool | CmpKind::Int | CmpKind::Str | CmpKind::TypedMv(_)) => true,
        Some(CmpKind::Set) => {
            let int_rep = view.int_rep();
            let mut elems: Vec<V::Item> = Vec::new();
            for &item in items {
                match view.kind(item) {
                    OrbitKind::Set(len) => {
                        for i in 0..len {
                            elems.push(view.set_elem(item, i));
                        }
                    }
                    OrbitKind::Interval { non_empty: true } => elems.push(int_rep),
                    _ => {}
                }
            }
            elems.len() <= 1 || items_orbit_cmp_compatible(view, &elems, is_moved)
        }
        Some(CmpKind::Tuple) => {
            let mut by_len: Vec<(usize, Vec<V::Item>)> = Vec::new();
            for &item in items {
                if let OrbitKind::Tuple(len) = view.kind(item) {
                    if len == 0 {
                        continue;
                    }
                    if let Some((_, g)) = by_len.iter_mut().find(|(l, _)| *l == len) {
                        g.push(item);
                    } else {
                        by_len.push((len, vec![item]));
                    }
                }
            }
            by_len.into_iter().all(|(len, g)| {
                g.len() < 2 || cohorts_columns_orbit_cmp_compatible(view, vec![g], len, is_moved, |t, col| view.tuple_elem(t, col))
            })
        }
        Some(CmpKind::Record) => {
            let mut groups: Vec<(usize, Vec<V::Item>)> = Vec::new();
            for &item in items {
                if let OrbitKind::Record(len) = view.kind(item) {
                    if let Some((_, g)) = groups
                        .iter_mut()
                        .find(|(gl, g)| *gl == len && (0..len).all(|col| view.record_field(g[0], col).0 == view.record_field(item, col).0))
                    {
                        g.push(item);
                    } else {
                        groups.push((len, vec![item]));
                    }
                }
            }
            groups.into_iter().all(|(ncols, g)| {
                g.len() < 2 || cohorts_columns_orbit_cmp_compatible(view, vec![g], ncols, is_moved, |r, col| view.record_field(r, col).1)
            })
        }
        Some(CmpKind::Fcn) => {
            let mut by_len: Vec<(usize, Vec<V::Item>)> = Vec::new();
            for &item in items {
                if let OrbitKind::Fcn(len) = view.kind(item) {
                    if len == 0 {
                        continue;
                    }
                    if let Some((_, g)) = by_len.iter_mut().find(|(l, _)| *l == len) {
                        g.push(item);
                    } else {
                        by_len.push((len, vec![item]));
                    }
                }
            }
            let mut keys: Vec<V::Item> = Vec::new();
            let mut payloads: Vec<V::Item> = Vec::new();
            for (len, fcns) in by_len {
                if fcns.len() < 2 {
                    continue;
                }
                keys.clear();
                for &f in &fcns {
                    for col in 0..len {
                        keys.push(view.fcn_entry(f, col).0);
                    }
                }
                if !items_orbit_cmp_compatible(view, &keys, is_moved) {
                    return false;
                }
                // When every function of this length has a fixed (moved-atom-free)
                // domain, `fcn_cmp` compares domains first and only compares
                // payloads at corresponding keys for equal domains (just like
                // records), so e.g. `(enabled :> Bool) @@ (epoch :> Int)` is safe.
                if keys.iter().all(|&k| !view.has_moved_atom(k, is_moved)) {
                    let mut dom_groups: Vec<Vec<V::Item>> = Vec::new();
                    for f in fcns {
                        if let Some(g) = dom_groups
                            .iter_mut()
                            .find(|g| (0..len).all(|col| view.eq_tlc(view.fcn_entry(g[0], col).0, view.fcn_entry(f, col).0)))
                        {
                            g.push(f);
                        } else {
                            dom_groups.push(vec![f]);
                        }
                    }
                    for g in dom_groups {
                        if g.len() >= 2
                            && !cohorts_columns_orbit_cmp_compatible(view, vec![g], len, is_moved, |f, col| view.fcn_entry(f, col).1)
                        {
                            return false;
                        }
                    }
                } else {
                    payloads.clear();
                    for &f in &fcns {
                        for col in 0..len {
                            payloads.push(view.fcn_entry(f, col).1);
                        }
                    }
                    if !items_orbit_cmp_compatible(view, &payloads, is_moved) {
                        return false;
                    }
                }
            }
            true
        }
    }
}

/// Whether `cmp_tlc(p(item), q(item))` is guaranteed to succeed (never raise an
/// incomparable-value error) for every pair of kind-preserving permutations
/// `p, q` moving atoms accepted by `is_moved`.
pub fn is_orbit_cmp_safe<'a, V: OrbitCmpView<'a>>(view: &V, item: V::Item, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    match view.kind(item) {
        OrbitKind::Scalar | OrbitKind::Interval { .. } => true,
        OrbitKind::Unsafe => false,
        OrbitKind::Tuple(len) => (0..len).all(|i| is_orbit_cmp_safe(view, view.tuple_elem(item, i), is_moved)),
        OrbitKind::Record(len) => (0..len).all(|i| is_orbit_cmp_safe(view, view.record_field(item, i).1, is_moved)),
        OrbitKind::Set(len) => {
            if len == 0 {
                return true;
            }
            if !view.has_moved_atom(item, is_moved) {
                return view.self_cmp_inert(item);
            }
            (0..len).all(|i| is_orbit_cmp_safe(view, view.set_elem(item, i), is_moved))
                && iter_orbit_cmp_compatible(view, len, |i| view.set_elem(item, i), is_moved)
        }
        OrbitKind::Fcn(len) => {
            if len == 0 {
                return true;
            }
            if !view.has_moved_atom(item, is_moved) {
                return view.self_cmp_inert(item);
            }
            if !(0..len).any(|i| view.has_moved_atom(view.fcn_entry(item, i).0, is_moved)) {
                return (0..len).all(|i| {
                    let (k, v) = view.fcn_entry(item, i);
                    view.self_cmp_inert(k) && is_orbit_cmp_safe(view, v, is_moved)
                });
            }
            (0..len).all(|i| {
                let (k, v) = view.fcn_entry(item, i);
                is_orbit_cmp_safe(view, k, is_moved) && is_orbit_cmp_safe(view, v, is_moved)
            }) && iter_orbit_cmp_compatible(view, len, |i| view.fcn_entry(item, i).0, is_moved)
                && iter_orbit_cmp_compatible(view, len, |i| view.fcn_entry(item, i).1, is_moved)
        }
    }
}

/// Whether `v` contains any symmetry atom accepted by `is_moved` under
/// position-directed `layout` (or a lazy value that may contain one).
pub fn has_any_moved_atom_with_layout(v: &Value, layout: &ScalarsetLayout, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    layout
        .visit_sym_atoms(v, &mut |atom| match atom {
            Some(a) if !is_moved(a) => ControlFlow::Continue(()),
            _ => ControlFlow::Break(()),
        })
        .is_break()
}

struct ValueOrbitView;

impl<'a> OrbitCmpView<'a> for ValueOrbitView {
    type Item = (&'a Value, &'a ScalarsetLayout);

    #[inline]
    fn kind(&self, (item, _): Self::Item) -> OrbitKind {
        match item {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_) => OrbitKind::Scalar,
            Value::Interval(lo, hi) => {
                if self_comparison_is_inert(item) {
                    OrbitKind::Interval { non_empty: lo <= hi }
                } else {
                    OrbitKind::Unsafe
                }
            }
            Value::Set(es) => OrbitKind::Set(es.len()),
            Value::Tuple(es) => OrbitKind::Tuple(es.len()),
            Value::Record(fs) => OrbitKind::Record(fs.len()),
            Value::Fcn(ps, _) => OrbitKind::Fcn(ps.len()),
            Value::LazySet(_) | Value::LazyFcn(_) => OrbitKind::Unsafe,
        }
    }

    #[inline]
    fn cmp_kind(&self, (item, _): Self::Item) -> Option<Option<CmpKind>> {
        Some(match item {
            Value::Bool(_) => Some(CmpKind::Bool),
            Value::Int(_) => Some(CmpKind::Int),
            Value::Str(_) => Some(CmpKind::Str),
            Value::ModelValue(m) => m.model_value_type().map(CmpKind::TypedMv),
            Value::Interval(..) => {
                if !self_comparison_is_inert(item) {
                    return None;
                }
                Some(CmpKind::Set)
            }
            Value::Set(_) => Some(CmpKind::Set),
            Value::Tuple(_) => Some(CmpKind::Tuple),
            Value::Record(_) => Some(CmpKind::Record),
            Value::Fcn(..) => Some(CmpKind::Fcn),
            Value::LazySet(_) | Value::LazyFcn(_) => return None,
        })
    }

    #[inline]
    fn int_rep(&self) -> Self::Item {
        static INT_REP: Value = Value::Int(0);
        (&INT_REP, &ScalarsetLayout::Plain)
    }

    #[inline]
    fn has_moved_atom(&self, (item, layout): Self::Item, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
        has_any_moved_atom_with_layout(item, layout, is_moved)
    }

    #[inline]
    fn self_cmp_inert(&self, (item, _): Self::Item) -> bool {
        self_comparison_is_inert(item)
    }

    #[inline]
    fn eq_tlc(&self, (a, _): Self::Item, (b, _): Self::Item) -> bool {
        eq_tlc(a, b).ok() == Some(true)
    }

    #[inline]
    fn set_elem(&self, (set, layout): Self::Item, idx: usize) -> Self::Item {
        let Value::Set(es) = set else { unreachable!("expected Set") };
        (&es[idx], layout.set_elem())
    }

    #[inline]
    fn tuple_elem(&self, (tup, layout): Self::Item, idx: usize) -> Self::Item {
        let Value::Tuple(es) = tup else { unreachable!("expected Tuple") };
        (&es[idx], layout.tuple_elem(idx, es.len()))
    }

    #[inline]
    fn record_field(&self, (rec, layout): Self::Item, idx: usize) -> (Sym, Self::Item) {
        let Value::Record(fs) = rec else { unreachable!("expected Record") };
        let sym = fs[idx].0;
        (sym, (&fs[idx].1, layout.record_field(sym, fs)))
    }

    #[inline]
    fn fcn_entry(&self, (fcn, layout): Self::Item, idx: usize) -> (Self::Item, Self::Item) {
        let Value::Fcn(ps, _) = fcn else { unreachable!("expected Fcn") };
        let (dom_l, rng_l) = layout.fcn_parts();
        ((&ps[idx].0, dom_l), (&ps[idx].1, rng_l))
    }
}

/// Whether `cmp_tlc(p(v), q(v))` is guaranteed to succeed (never raise an
/// incomparable-value error) for every pair of kind-preserving permutations
/// `p, q` moving atoms accepted by `is_moved` under `layout`.
pub fn is_orbit_cmp_safe_value_with_layout(v: &Value, layout: &ScalarsetLayout, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    is_orbit_cmp_safe(&ValueOrbitView, (v, layout), is_moved)
}

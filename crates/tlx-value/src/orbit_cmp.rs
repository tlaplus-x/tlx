//! Representation-agnostic TLC orbit-comparability oracle.
//!
//! Determines whether `cmp_tlc(p(v), q(v))` is guaranteed to succeed (never
//! raise an incomparable-value error) for every pair of kind-preserving
//! permutations `p, q` moving atoms accepted by `is_moved`. Shared between
//! boxed `Value`s (`tlx-eval`), pinned value-store handles (`tlx-layout::store`),
//! and encoded-word layout walkers (`tlx-layout::layout_tree`) via
//! [`OrbitCmpView`] and the shared rule helpers below so all tiers enforce
//! identical safety rules.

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

/// TLC comparison kind of a concrete [`Value`]:
/// - `None`: unsafe (lazy or oversized interval)
/// - `Some(None)`: untyped model value (compares with every kind)
/// - `Some(Some(k))`: concrete [`CmpKind`]
#[inline]
pub fn value_cmp_kind(item: &Value) -> Option<Option<CmpKind>> {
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

/// Unify a sequence of TLC comparison kinds (`None` = unsafe, `Some(None)` =
/// untyped model value comparable with every kind, `Some(Some(k))` = concrete
/// [`CmpKind`]). Returns `None` if any item is unsafe or two concrete kinds
/// conflict; otherwise returns `Some(unified_kind)`.
pub fn common_cmp_kind(kinds: impl IntoIterator<Item = Option<Option<CmpKind>>>) -> Option<Option<CmpKind>> {
    let mut unified: Option<CmpKind> = None;
    for item in kinds {
        let opt_k = item?;
        let Some(k) = opt_k else { continue };
        if let Some(prev) = unified {
            if prev != k {
                return None;
            }
        } else {
            unified = Some(k);
        }
    }
    Some(unified)
}

/// Group `items` by equal positive length/cardinality and invoke `check_group`
/// on each group with at least two items (distinct lengths/cardinalities never
/// compare elements in TLC order, and a singleton only compares against
/// permutations of itself). Returns `false` if `len_of` returns `None` for any
/// item or if any `check_group` call returns `false`.
pub fn for_each_repeated_nonzero_len_group<T: Copy>(
    items: &[T],
    mut len_of: impl FnMut(T) -> Option<usize>,
    mut check_group: impl FnMut(usize, &[T]) -> bool,
) -> bool {
    let mut lens_stack = [0usize; 32];
    let mut lens_heap = Vec::new();
    let lens: &mut [usize] = if items.len() <= lens_stack.len() {
        &mut lens_stack[..items.len()]
    } else {
        lens_heap.resize(items.len(), 0);
        &mut lens_heap
    };
    let mut has_dup = false;
    for (i, &item) in items.iter().enumerate() {
        let Some(len) = len_of(item) else {
            return false;
        };
        lens[i] = len;
        if len > 0 && !has_dup && lens[..i].contains(&len) {
            has_dup = true;
        }
    }
    if !has_dup {
        return true;
    }
    let mut group = Vec::new();
    for (i, &len) in lens.iter().enumerate() {
        if len == 0 || lens[..i].contains(&len) {
            continue;
        }
        group.clear();
        for (&item, &l) in items.iter().zip(lens.iter()) {
            if l == len {
                group.push(item);
            }
        }
        if group.len() >= 2 && !check_group(len, &group) {
            return false;
        }
    }
    true
}

/// Shared TLC set self-orbit-safety rule: empty sets are safe, unmoved sets
/// only need inert self-comparison, and moved sets need every element to be
/// self-safe and (for cardinality >= 2) all elements mutually orbit-compatible.
pub fn check_set_self_orbit_safe<C>(
    ctx: &mut C,
    len: usize,
    has_moved: impl FnOnce(&mut C) -> bool,
    self_inert: impl FnOnce(&mut C) -> bool,
    elems_self_safe: impl FnOnce(&mut C) -> bool,
    elems_mutually_compatible: impl FnOnce(&mut C) -> bool,
) -> bool {
    if len == 0 {
        return true;
    }
    if !has_moved(ctx) {
        return self_inert(ctx);
    }
    elems_self_safe(ctx) && (len == 1 || elems_mutually_compatible(ctx))
}

/// Shared TLC function self-orbit-safety rule: empty functions are safe; when
/// no domain key contains a moved atom, keys only need inert self-comparison
/// and values only need individual self-safety; when some domain key can move,
/// keys and values must each be self-safe and mutually orbit-compatible.
pub fn check_fcn_self_orbit_safe<C>(
    ctx: &mut C,
    len: usize,
    dom_has_moved: impl FnOnce(&mut C) -> bool,
    keys_inert: impl FnOnce(&mut C) -> bool,
    values_self_safe: impl FnOnce(&mut C) -> bool,
    keys_orbit_safe: impl FnOnce(&mut C) -> bool,
    values_mutually_compatible: impl FnOnce(&mut C) -> bool,
) -> bool {
    if len == 0 {
        return true;
    }
    if !dom_has_moved(ctx) {
        return keys_inert(ctx) && values_self_safe(ctx);
    }
    keys_orbit_safe(ctx) && values_self_safe(ctx) && (len == 1 || values_mutually_compatible(ctx))
}

/// Shared TLC payload-selection rule when cross-comparing a group of functions
/// of equal domain length `dom_len`: when no key contains a moved atom,
/// `fcn_cmp` compares domains first and only compares payloads at corresponding
/// keys (`check_fixed_dom_payloads`); when some key can move, keys must be
/// orbit-safe/compatible and all payloads across all functions and slots must
/// be mutually compatible (`check_moved_dom_payloads`).
pub fn check_fcn_group_compatible(
    dom_len: usize,
    dom_has_moved: impl FnOnce() -> bool,
    keys_fixed_ok: impl FnOnce() -> bool,
    check_fixed_dom_payloads: impl FnOnce() -> bool,
    keys_moved_ok: impl FnOnce() -> bool,
    check_moved_dom_payloads: impl FnOnce() -> bool,
) -> bool {
    if dom_len == 0 {
        return true;
    }
    if !dom_has_moved() {
        return keys_fixed_ok() && check_fixed_dom_payloads();
    }
    keys_moved_ok() && check_moved_dom_payloads()
}

/// Whether `v` contains any symmetry atom accepted by `is_moved` (treating
/// `Int` / `Interval` as potentially moved when `check_int` is set, and lazy
/// values conservatively as moved).
pub fn has_any_moved_atom(v: &Value, check_int: bool, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    if !check_int {
        return has_any_moved_atom_with_layout(v, &ScalarsetLayout::Plain, is_moved);
    }
    match v {
        Value::ModelValue(m) => is_moved(SymAtom::Model(*m)),
        Value::Str(s) => is_moved(SymAtom::Str(*s)),
        Value::Int(n) => i32::try_from(*n).is_ok_and(|k| is_moved(SymAtom::Int(k))),
        Value::Bool(_) => false,
        Value::Interval(..) => true,
        Value::Set(es) | Value::Tuple(es) => es.iter().any(|e| has_any_moved_atom(e, true, is_moved)),
        Value::Record(fs) => fs.iter().any(|(_, e)| has_any_moved_atom(e, true, is_moved)),
        Value::Fcn(ps, _) => ps.iter().any(|(k, e)| has_any_moved_atom(k, true, is_moved) || has_any_moved_atom(e, true, is_moved)),
        Value::LazySet(_) | Value::LazyFcn(_) => true,
    }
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
    let Some(kind) = common_cmp_kind(items.iter().map(|&item| view.cmp_kind(item))) else {
        return false;
    };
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
        Some(CmpKind::Tuple) => for_each_repeated_nonzero_len_group(
            items,
            |item| match view.kind(item) {
                OrbitKind::Tuple(len) => Some(len),
                OrbitKind::Scalar => Some(0),
                _ => None,
            },
            |len, g| cohorts_columns_orbit_cmp_compatible(view, vec![g.to_vec()], len, is_moved, |t, col| view.tuple_elem(t, col)),
        ),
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
            let mut keys: Vec<V::Item> = Vec::new();
            let mut payloads: Vec<V::Item> = Vec::new();
            for_each_repeated_nonzero_len_group(
                items,
                |item| match view.kind(item) {
                    OrbitKind::Fcn(len) => Some(len),
                    OrbitKind::Scalar => Some(0),
                    _ => None,
                },
                |len, fcns| {
                    keys.clear();
                    for &f in fcns {
                        for col in 0..len {
                            keys.push(view.fcn_entry(f, col).0);
                        }
                    }
                    let keys_ok = || items_orbit_cmp_compatible(view, &keys, is_moved);
                    check_fcn_group_compatible(
                        len,
                        || keys.iter().any(|&k| view.has_moved_atom(k, is_moved)),
                        keys_ok,
                        || {
                            let mut dom_groups: Vec<Vec<V::Item>> = Vec::new();
                            for &f in fcns {
                                if let Some(g) = dom_groups
                                    .iter_mut()
                                    .find(|g| (0..len).all(|col| view.eq_tlc(view.fcn_entry(g[0], col).0, view.fcn_entry(f, col).0)))
                                {
                                    g.push(f);
                                } else {
                                    dom_groups.push(vec![f]);
                                }
                            }
                            dom_groups.into_iter().all(|g| {
                                g.len() < 2
                                    || cohorts_columns_orbit_cmp_compatible(view, vec![g], len, is_moved, |f, col| view.fcn_entry(f, col).1)
                            })
                        },
                        keys_ok,
                        || {
                            payloads.clear();
                            for &f in fcns {
                                for col in 0..len {
                                    payloads.push(view.fcn_entry(f, col).1);
                                }
                            }
                            items_orbit_cmp_compatible(view, &payloads, is_moved)
                        },
                    )
                },
            )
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
        OrbitKind::Set(len) => check_set_self_orbit_safe(
            &mut (),
            len,
            |_| view.has_moved_atom(item, is_moved),
            |_| view.self_cmp_inert(item),
            |_| (0..len).all(|i| is_orbit_cmp_safe(view, view.set_elem(item, i), is_moved)),
            |_| iter_orbit_cmp_compatible(view, len, |i| view.set_elem(item, i), is_moved),
        ),
        OrbitKind::Fcn(len) => {
            if len > 0 && !view.has_moved_atom(item, is_moved) {
                return view.self_cmp_inert(item);
            }
            check_fcn_self_orbit_safe(
                &mut (),
                len,
                |_| (0..len).any(|i| view.has_moved_atom(view.fcn_entry(item, i).0, is_moved)),
                |_| (0..len).all(|i| view.self_cmp_inert(view.fcn_entry(item, i).0)),
                |_| (0..len).all(|i| is_orbit_cmp_safe(view, view.fcn_entry(item, i).1, is_moved)),
                |_| {
                    (0..len).all(|i| is_orbit_cmp_safe(view, view.fcn_entry(item, i).0, is_moved))
                        && iter_orbit_cmp_compatible(view, len, |i| view.fcn_entry(item, i).0, is_moved)
                },
                |_| iter_orbit_cmp_compatible(view, len, |i| view.fcn_entry(item, i).1, is_moved),
            )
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

static INT_TUPLE_KEYS: [Value; 16] = [
    Value::Int(1),
    Value::Int(2),
    Value::Int(3),
    Value::Int(4),
    Value::Int(5),
    Value::Int(6),
    Value::Int(7),
    Value::Int(8),
    Value::Int(9),
    Value::Int(10),
    Value::Int(11),
    Value::Int(12),
    Value::Int(13),
    Value::Int(14),
    Value::Int(15),
    Value::Int(16),
];

struct ValueOrbitView;

impl<'a> OrbitCmpView<'a> for ValueOrbitView {
    type Item = (&'a Value, &'a ScalarsetLayout);

    #[inline]
    fn kind(&self, (item, layout): Self::Item) -> OrbitKind {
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
            Value::Tuple(es) => {
                if layout.select_for_value(item).tuple_int_key_range().is_some() {
                    if es.len() <= INT_TUPLE_KEYS.len() {
                        OrbitKind::Fcn(es.len())
                    } else {
                        OrbitKind::Unsafe
                    }
                } else {
                    OrbitKind::Tuple(es.len())
                }
            }
            Value::Record(fs) => OrbitKind::Record(fs.len()),
            Value::Fcn(ps, _) => OrbitKind::Fcn(ps.len()),
            Value::LazySet(_) | Value::LazyFcn(_) => OrbitKind::Unsafe,
        }
    }

    #[inline]
    fn cmp_kind(&self, (item, _): Self::Item) -> Option<Option<CmpKind>> {
        value_cmp_kind(item)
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
        match fcn {
            Value::Fcn(ps, _) => {
                let (dom_l, rng_l) = layout.fcn_parts();
                ((&ps[idx].0, dom_l), (&ps[idx].1, rng_l))
            }
            Value::Tuple(es) => {
                let rng_l = layout.select_for_value(fcn).tuple_int_key_range().unwrap_or(&ScalarsetLayout::Plain);
                ((&INT_TUPLE_KEYS[idx], &ScalarsetLayout::IntKey), (&es[idx], rng_l))
            }
            _ => unreachable!("expected Fcn or IntKey-domain Tuple"),
        }
    }
}

/// Whether `cmp_tlc(p(v), q(v))` is guaranteed to succeed (never raise an
/// incomparable-value error) for every pair of kind-preserving permutations
/// `p, q` moving atoms accepted by `is_moved` under `layout`.
pub fn is_orbit_cmp_safe_value_with_layout(v: &Value, layout: &ScalarsetLayout, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    is_orbit_cmp_safe(&ValueOrbitView, (v, layout), is_moved)
}

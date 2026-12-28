//! Prepared set enumerators constructed up front (matching TLC's
//! `Enumerable.elements()`).
//!
//! Separating construction ([`prepare_enumerated`] / [`prepare_elements`]) from
//! traversal ([`PreparedEnum::for_each`]) guarantees two invariants:
//! 1. Composite lazy sets such as `S \cup T` validate all enumerated operands
//!    before yielding the first element.
//! 2. Any materialized base (`SUBSET`, `kSubset`), normalized `LazySet::Enum`,
//!    or probed component is carried into traversal rather than discarded, so
//!    effectful filters and expensive bases are never replayed.

use std::sync::Arc;

use super::enumerate::{
    build_constrained_subset, build_fcn, constrained_subset_step, for_each_constrained_subset_from, for_each_subset_from, odometer,
    odometer_from, odometer_step, shape_of, size_fact, subset_step, Comp, FcnShape, SeqsVisitor, SizeFact, SubsetBase, SubsetVisitor,
};
use super::ksubset::{prepare_ksubset, PreparedKSubset};
use super::{enumerate_normalized, is_enumerable, member};
use crate::error::{err, ValueError};
use crate::lazy::LazySet;
use crate::repr::{interval_len, set_elems};
use crate::value::{normalize_vec, Value};
use crate::Result;

/// Owned normalized view over a `SUBSET` base (zero-copy `Arc` share for
/// `Value::Set` and O(1) range for `Value::Interval`, while retaining the
/// materialized `Vec<Value>` for lazy bases so validation never replays them).
enum OwnedElems {
    Shared(Arc<[Value]>),
    Owned(Vec<Value>),
    Range(i64, usize),
}

impl OwnedElems {
    fn as_elems(&self) -> crate::repr::Elems<'_> {
        match self {
            OwnedElems::Shared(s) => crate::repr::Elems::Slice(s),
            OwnedElems::Owned(v) => crate::repr::Elems::Slice(v),
            OwnedElems::Range(lo, n) => crate::repr::Elems::Range(*lo, *n),
        }
    }
}

/// Probed sub-enumerators retained while checking structural emptiness of a
/// `Product`, `RecordSet`, or `FcnSet`, so that non-empty containers reuse any
/// `Union`/`Cup`/`Cap`/`Diff`/`Custom` leaf without replaying it, while
/// `Subset`/`KSubset`/`Enum` leaves are never materialized during emptiness
/// checks.
enum Probed {
    None,
    Ready(PreparedEnum),
    Children(Vec<Probed>),
    Fcn { dom: Box<Probed>, range: Box<Probed> },
    FcnEmptyDom,
}

/// Incremental odometer cursor for a `Product`, `RecordSet`, or `FcnSet` after
/// one or more [`PreparedEnum::pop_first`] pulls.
enum ProductCursor {
    Exhausted,
    /// Next odometer index vector when every component supports `as_comp()`.
    Indexed(Vec<usize>),
    /// Incremental cursor when at least one component is lazy: `prefix` holds
    /// the current values for slots `0..m-1` and `active[j]` holds the
    /// remaining enumerator for slot `j` (`0..m`).
    Lazy {
        prefix: Vec<Value>,
        active: Vec<PreparedEnum>,
    },
}

enum ProductComps {
    /// Explicit per-slot prepared components (`Product` and `RecordSet`).
    Explicit { comps: Vec<PreparedEnum>, orig: Vec<Value> },
    /// One prepared range repeated across `n` domain slots (`FcnSet`). Bulk
    /// traversal reuses `range` across all slots; incremental `pop_first`
    /// creates independent lazy slots only when a pull needs them.
    Repeated { n: usize, range_val: Value, range: Box<PreparedEnum> },
}

struct ProductState {
    comps: ProductComps,
    cursor: Option<ProductCursor>,
    stream_custom: bool,
}

/// A prepared set enumerator constructed up front (matching TLC's
/// `Enumerable.elements()`), carrying materialized bases, normalized vectors,
/// and sub-enumerators into traversal so validation never replays side effects
/// or duplicates work.
pub struct PreparedEnum {
    kind: PreparedKind,
    advanced: bool,
}

/// Note: `Interval(cur, hi)` always satisfies `cur <= hi` (empty intervals use
/// `Empty`), matching TLC's `IntervalValue$Enumerator` without calling `size()`.
enum PreparedKind {
    Empty,
    Single(Value),
    Set(Arc<[Value]>, usize),
    Interval(i64, i64),
    Owned(Vec<Value>, usize),
    Subset { elems: OwnedElems, next: Option<Vec<usize>> },
    ConstrainedSubset { elems: OwnedElems, required: Vec<usize>, optional: Vec<usize>, max_k_opt: usize, next: Option<Vec<usize>> },
    KSubset(PreparedKSubset),
    FcnSet { dom: Value, shape: FcnShape, state: ProductState },
    Product(ProductState),
    RecordSet { shape: FcnShape, state: ProductState },
    Union { first: Option<Box<PreparedEnum>>, rest: Box<PreparedEnum>, stream_custom: bool },
    Cup(Box<PreparedEnum>, Box<PreparedEnum>),
    Cap { src: Box<PreparedEnum>, other: Value },
    Diff { src: Box<PreparedEnum>, other: Value },
    Custom { owner: Value, prepared: Option<Box<PreparedEnum>>, materialize: bool },
}

/// Validate up front that `s` can construct a TLC `ValueEnumeration` before
/// any element is streamed to a caller callback (`Enumerable.elements()`).
pub fn check_enumerable(s: &Value) -> Result<()> {
    prepare_enumerated(s).map(|_| ())
}

/// Prepare a streaming enumerator for `s` up front (matching TLC's
/// `Enumerable.elements()`). Callers that will traverse `s` should prefer
/// [`PreparedEnum::for_each`] over calling [`check_enumerable`] followed by
/// [`super::for_each_enumerated`] so prepared bases and side effects are not
/// replayed.
pub fn prepare_enumerated(s: &Value) -> Result<PreparedEnum> {
    prepare_inner(s, true, Probed::None)
}

pub(super) fn prepare_elements(s: &Value) -> Result<PreparedEnum> {
    prepare_inner(s, false, Probed::None)
}

/// Collect elements emitted by `visit` while staying within `limit`, returning
/// `Ok(None)` if `limit` is reached instead of growing past it.
fn try_collect_with_limit(
    limit: Option<i64>,
    visit: impl FnOnce(&mut dyn FnMut(Value) -> Result<bool>) -> Result<bool>,
) -> Result<Option<Vec<Value>>> {
    let mut out = Vec::new();
    let mut over = false;
    visit(&mut |e| {
        if limit.is_some_and(|limit| out.len() as i64 >= limit) {
            over = true;
            return Ok(false);
        }
        out.push(e);
        Ok(true)
    })?;
    Ok((!over).then_some(out))
}

/// Collect elements emitted by `visit`, stopping and returning
/// `too_many_elements` if `limit` is reached (matching TLC's `-maxSetSize`).
pub(super) fn collect_with_limit(
    limit: Option<i64>,
    visit: impl FnOnce(&mut dyn FnMut(Value) -> Result<bool>) -> Result<bool>,
) -> Result<Vec<Value>> {
    try_collect_with_limit(limit, visit)?.ok_or_else(crate::limits::too_many_elements)
}

fn is_int_set_value(v: &Value) -> bool {
    match v {
        Value::Interval(..) => true,
        Value::Set(es) => es.iter().all(|e| matches!(e, Value::Int(_))),
        Value::LazySet(l) => matches!(&**l, LazySet::Nat | LazySet::Int),
        _ => false,
    }
}

fn is_pure_int_enum_value(v: &Value) -> bool {
    match v {
        Value::Interval(..) => true,
        Value::Set(es) => es.iter().all(|e| matches!(e, Value::Int(_))),
        _ => false,
    }
}

/// True when `v` is a finite set whose enumerator construction and full
/// traversal cannot fail or execute side effects (e.g. intervals, enumerated
/// sets, and pure structural combinations thereof).
fn is_pure_enumerable_value(v: &Value) -> bool {
    match v {
        Value::Set(_) | Value::Interval(..) => true,
        Value::LazySet(l) => match &**l {
            LazySet::Subset(base) => matches!(base, Value::Set(_) | Value::Interval(..)),
            LazySet::Product(sets) => sets.iter().all(is_pure_enumerable_value),
            LazySet::RecordSet(fields) => fields.iter().all(|(_, c)| is_pure_enumerable_value(c)),
            LazySet::FcnSet(dom, range) => is_pure_enumerable_value(dom) && is_pure_enumerable_value(range),
            LazySet::Cup(a, b) => is_pure_enumerable_value(a) && is_pure_enumerable_value(b),
            LazySet::Cap(a, b) => (is_pure_int_enum_value(a) && is_int_set_value(b)) || (is_pure_int_enum_value(b) && is_int_set_value(a)),
            LazySet::Diff(a, b) => is_pure_int_enum_value(a) && is_int_set_value(b),
            LazySet::Union(inner) => matches!(inner, Value::Set(es) if es.iter().all(is_pure_enumerable_value)),
            _ => false,
        },
        _ => false,
    }
}

fn fcn_dom_elems(dom: &Value) -> Result<crate::repr::Elems<'_>> {
    match (is_enumerable(dom), set_elems(dom)) {
        (true, Ok(Some(e))) => Ok(e),
        (true, Err(e)) => Err(e),
        _ => err(format!("Attempted to enumerate a set of the form [D -> R],but the domain D:\n{dom}\ncannot be enumerated.")),
    }
}

fn subset_base_owned(base: &Value) -> Result<OwnedElems> {
    match base {
        Value::Set(s) => Ok(OwnedElems::Shared(s.clone())),
        Value::Interval(lo, hi) => Ok(OwnedElems::Range(*lo, interval_len(*lo, *hi)?)),
        Value::LazySet(_) if is_enumerable(base) => Ok(OwnedElems::Owned(enumerate_normalized(base)?)),
        _ => err(format!("Attempted to compute the value of an expression of form\nSUBSET S, but S is a non-enumerable value:\n{base}")),
    }
}

/// Strategy for [`check_empty_structural`]: decides emptiness on the 5
/// enumeration-based leaves (`Union`, `Cup`, `Cap`, `Diff`, `Custom`) and
/// optionally retains probed sub-enumerators across structural containers.
trait EmptyProbe: Sized {
    type Output;
    fn none() -> Self::Output;
    fn fcn_empty_dom() -> Self::Output;
    fn fcn(dom: Self::Output, range: Self::Output) -> Self::Output;
    fn probe_leaf(&mut self, c: &Value) -> Result<(bool, Self::Output)>;
    fn probe_slice<'a>(&mut self, items: impl ExactSizeIterator<Item = &'a Value>) -> Result<(bool, Self::Output)>;
}

/// Allocation-free boolean emptiness probe used by [`is_empty_checked`].
struct BoolProbe;

impl EmptyProbe for BoolProbe {
    type Output = ();
    fn none() {}
    fn fcn_empty_dom() {}
    fn fcn((): (), (): ()) {}

    fn probe_leaf(&mut self, c: &Value) -> Result<(bool, ())> {
        let p = prepare_inner(c, true, Probed::None)?;
        Ok((p.is_empty()?, ()))
    }

    fn probe_slice<'a>(&mut self, items: impl ExactSizeIterator<Item = &'a Value>) -> Result<(bool, ())> {
        for x in items {
            if check_empty_structural(x, self)?.0 {
                return Ok((true, ()));
            }
        }
        Ok((false, ()))
    }
}

/// Retaining emptiness probe used during enumerator construction so non-empty
/// containers reuse probed `Union`/`Cup`/`Cap`/`Diff`/`Custom` leaves without
/// replaying them.
struct RetainProbe {
    stream_custom: bool,
}

impl EmptyProbe for RetainProbe {
    type Output = Probed;
    fn none() -> Probed {
        Probed::None
    }
    fn fcn_empty_dom() -> Probed {
        Probed::FcnEmptyDom
    }
    fn fcn(dom: Probed, range: Probed) -> Probed {
        Probed::Fcn { dom: Box::new(dom), range: Box::new(range) }
    }

    fn probe_leaf(&mut self, c: &Value) -> Result<(bool, Probed)> {
        let p = prepare_inner(c, self.stream_custom, Probed::None)?;
        let empty = p.is_empty()?;
        Ok((empty, if empty { Probed::None } else { Probed::Ready(p) }))
    }

    fn probe_slice<'a>(&mut self, items: impl ExactSizeIterator<Item = &'a Value>) -> Result<(bool, Probed)> {
        let mut children = Vec::with_capacity(items.len());
        for x in items {
            let (empty, p) = check_empty_structural(x, self)?;
            if empty {
                return Ok((true, Probed::None));
            }
            children.push(p);
        }
        Ok((false, Probed::Children(children)))
    }
}

/// Single structural emptiness walker matching TLC's `isEmpty()` dispatch:
/// short-circuits products/records left-to-right, checks function domains
/// before ranges, decides `Subset`/`KSubset`/`Enum` without constructing
/// enumerators, and delegates the 5 enumeration-based leaves to `probe`.
fn check_empty_structural<P: EmptyProbe>(c: &Value, probe: &mut P) -> Result<(bool, P::Output)> {
    match c {
        Value::Set(es) => Ok((es.is_empty(), P::none())),
        // TLC's `Value.isEmpty()` calls `IntervalValue.size() == 0`, enforcing
        // the 32-bit interval length bound.
        Value::Interval(lo, hi) => Ok((interval_len(*lo, *hi)? == 0, P::none())),
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) => Ok((es.is_empty(), P::none())),
            LazySet::Subset(_) | LazySet::Seq(_) | LazySet::Nat | LazySet::Int | LazySet::StringSet => Ok((false, P::none())),
            LazySet::KSubset(k, base) => Ok((super::ksubset::no_elements(*k, base)?, P::none())),
            LazySet::Any => err(format!("Shouldn't call isEmpty() on value {c}")),
            LazySet::Product(sets) => probe.probe_slice(sets.iter()),
            LazySet::RecordSet(fields) => probe.probe_slice(fields.iter().map(|(_, x)| x)),
            LazySet::FcnSet(dom, range) => {
                let (dom_empty, dom_p) = check_empty_structural(dom, probe)?;
                if dom_empty {
                    return Ok((false, P::fcn_empty_dom()));
                }
                let (range_empty, range_p) = check_empty_structural(range, probe)?;
                if range_empty {
                    return Ok((true, P::none()));
                }
                Ok((false, P::fcn(dom_p, range_p)))
            }
            LazySet::Union(_) | LazySet::Cup(..) | LazySet::Cap(..) | LazySet::Diff(..) | LazySet::Custom(_) => probe.probe_leaf(c),
        },
        _ => err(format!("Shouldn't call isEmpty() on value {c}")),
    }
}

/// TLC's checked `isEmpty` (allocation-free across structural containers).
pub(super) fn is_empty_checked(s: &Value) -> Result<bool> {
    Ok(check_empty_structural(s, &mut BoolProbe)?.0)
}

fn probe_component_empty(c: &Value, stream_custom: bool) -> Result<(bool, Probed)> {
    check_empty_structural(c, &mut RetainProbe { stream_custom })
}

fn prepare_product_components(
    sets: &[Value],
    stream_custom: bool,
    probed: Probed,
    err_for: impl Fn(usize, &Value) -> ValueError,
) -> Result<Option<Vec<PreparedEnum>>> {
    let children = match probed {
        Probed::Children(children) => children,
        _ => {
            let mut children = Vec::with_capacity(sets.len());
            for c in sets {
                let (empty, p) = probe_component_empty(c, stream_custom)?;
                if empty {
                    return Ok(None);
                }
                children.push(p);
            }
            children
        }
    };
    let mut comps = Vec::with_capacity(sets.len());
    for ((i, c), existing) in sets.iter().enumerate().zip(children) {
        if !is_enumerable(c) {
            return Err(err_for(i, c));
        }
        comps.push(prepare_inner(c, stream_custom, existing)?);
    }
    Ok(Some(comps))
}

fn prepare_fcn_set(dom: &Value, range: &Value, stream_custom: bool, probed: Probed) -> Result<PreparedEnum> {
    let (dom_p, range_p) = match probed {
        Probed::FcnEmptyDom => {
            return Ok(PreparedEnum::new(PreparedKind::Single(Value::fcn_over(dom, Vec::new())?)));
        }
        Probed::Fcn { dom, range } => (*dom, *range),
        _ => {
            let (dom_empty, dom_p) = probe_component_empty(dom, stream_custom)?;
            if dom_empty {
                return Ok(PreparedEnum::new(PreparedKind::Single(Value::fcn_over(dom, Vec::new())?)));
            }
            let (range_empty, range_p) = probe_component_empty(range, stream_custom)?;
            if range_empty {
                return Ok(PreparedEnum::new(PreparedKind::Empty));
            }
            (dom_p, range_p)
        }
    };
    let d = match dom_p {
        Probed::Ready(p_dom) => {
            let raw = collect_with_limit(Some(crate::limits::growth_limit()), |f| p_dom.for_each(f))?;
            normalize_vec(raw)?
        }
        _ => {
            let elems = fcn_dom_elems(dom)?;
            if crate::fuel::is_active() && !matches!(elems, crate::repr::Elems::Owned(_)) {
                crate::fuel::charge(elems.len() as u64)?;
            }
            elems.into_vec()
        }
    };
    if d.is_empty() {
        // TLC: an FcnRcdValue over the (enumerated) domain.
        return Ok(PreparedEnum::new(PreparedKind::Single(Value::fcn_over(dom, Vec::new())?)));
    }
    if !is_enumerable(range) {
        return err(format!("Attempted to enumerate a set of the form [D -> R],but the range R:\n{range}\ncannot be enumerated."));
    }
    let range_enum = prepare_inner(range, stream_custom, range_p)?;
    let n = d.len();
    let shape = shape_of(dom, d);
    Ok(PreparedEnum::new(PreparedKind::FcnSet {
        dom: dom.clone(),
        shape,
        state: ProductState {
            comps: ProductComps::Repeated { n, range_val: range.clone(), range: Box::new(range_enum) },
            cursor: None,
            stream_custom,
        },
    }))
}

fn prepare_union_member(e: &Value, stream_custom: bool) -> Result<PreparedEnum> {
    if !is_enumerable(e) {
        return err("Attempted to enumerate UNION(s), but some element of s is nonenumerable.");
    }
    prepare_inner(e, stream_custom, Probed::None)
}

fn for_each_union_members(
    first: Option<&PreparedEnum>,
    rest: &PreparedEnum,
    stream_custom: bool,
    mut visit: impl FnMut(&PreparedEnum) -> Result<bool>,
) -> Result<bool> {
    if let Some(first) = first {
        if !visit(first)? {
            return Ok(false);
        }
    }
    rest.for_each(&mut |e| visit(&prepare_union_member(&e, stream_custom)?))
}

fn prepare_union(s: &Value, sets: &Value, stream_custom: bool) -> Result<PreparedEnum> {
    if !is_enumerable(sets) {
        return err(format!("Attempted to enumerate the nonenumerable set:\n{s}"));
    }
    let mut rest = prepare_inner(sets, stream_custom, Probed::None)?;
    // Match TLC's `UnionValue$Enumerator.<init>`: pull the first member set
    // without replaying it and validate its enumerator up front.
    let first = match rest.pop_first()? {
        Some(e) => Some(Box::new(prepare_union_member(&e, stream_custom)?)),
        None => return Ok(PreparedEnum::new(PreparedKind::Empty)),
    };
    Ok(PreparedEnum::new(PreparedKind::Union { first, rest: Box::new(rest), stream_custom }))
}

fn prepare_inner(s: &Value, stream_custom: bool, probed: Probed) -> Result<PreparedEnum> {
    if let Probed::Ready(p) = probed {
        return Ok(p);
    }
    match s {
        Value::Set(elems) => Ok(PreparedEnum::new(PreparedKind::Set(elems.clone(), 0))),
        Value::Interval(lo, hi) => Ok(PreparedEnum::new(if lo <= hi { PreparedKind::Interval(*lo, *hi) } else { PreparedKind::Empty })),
        Value::LazySet(l) => match &**l {
            LazySet::Enum(es) => {
                // TLC's `SetEnumValue$Enumerator` normalizes the set in `<init>`,
                // surfacing incomparable elements or lazy-element errors up front.
                if crate::fuel::is_active() && es.len() > 1 {
                    let n = es.len() as u64;
                    crate::fuel::precheck(n.saturating_mul((64 - n.leading_zeros() as u64).max(1)))?;
                }
                Ok(PreparedEnum::new(PreparedKind::Owned(normalize_vec(es.clone())?, 0)))
            }
            LazySet::KSubset(k, base) => Ok(PreparedEnum::new(PreparedKind::KSubset(prepare_ksubset(*k, base)?))),
            LazySet::Subset(base) => {
                Ok(PreparedEnum::new(PreparedKind::Subset { elems: subset_base_owned(base)?, next: Some(Vec::new()) }))
            }
            LazySet::FcnSet(dom, range) => prepare_fcn_set(dom, range, stream_custom, probed),
            LazySet::Product(sets) => {
                if sets.is_empty() {
                    return Ok(PreparedEnum::new(PreparedKind::Single(Value::Tuple(Arc::from([])))));
                }
                let err_for = |i, c: &Value| {
                    ValueError::new(format!(
                        "Attempted to enumerate a set of the form s1 \\X s2 ... \\X sn,\nbut can't enumerate s{i}:\n{c}"
                    ))
                };
                match prepare_product_components(sets, stream_custom, probed, err_for)? {
                    Some(comps) => Ok(PreparedEnum::new(PreparedKind::Product(ProductState {
                        comps: ProductComps::Explicit { comps, orig: sets.clone() },
                        cursor: None,
                        stream_custom,
                    }))),
                    None => Ok(PreparedEnum::new(PreparedKind::Empty)),
                }
            }
            LazySet::RecordSet(fields) => {
                if fields.is_empty() {
                    return Ok(PreparedEnum::new(PreparedKind::Single(Value::Tuple(Arc::from([])))));
                }
                let field_vals: Vec<Value> = fields.iter().map(|(_, c)| c.clone()).collect();
                let err_for = |i: usize, c: &Value| {
                    ValueError::new(format!(
                        "Attempted to enumerate a set of the form [l1 : v1, ..., ln : vn],\nbut can't enumerate the value of the `{}' field:\n{c}",
                        fields[i].0.as_str()
                    ))
                };
                match prepare_product_components(&field_vals, stream_custom, probed, err_for)? {
                    Some(comps) => {
                        let shape = FcnShape::Record(fields.iter().map(|(n, _)| *n).collect());
                        Ok(PreparedEnum::new(PreparedKind::RecordSet {
                            shape,
                            state: ProductState { comps: ProductComps::Explicit { comps, orig: field_vals }, cursor: None, stream_custom },
                        }))
                    }
                    None => Ok(PreparedEnum::new(PreparedKind::Empty)),
                }
            }
            LazySet::Seq(_) | LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any => {
                err(format!("TLC encountered the non-enumerable quantifier bound\n{s}."))
            }
            LazySet::Union(sets) => prepare_union(s, sets, stream_custom),
            LazySet::Cup(a, b) => {
                if !is_enumerable(a) || !is_enumerable(b) {
                    return err(format!("Attempted to enumerate S \\cup T when S:\n{a}\nand T:\n{b}\nare not both enumerable"));
                }
                let pa = prepare_inner(a, stream_custom, Probed::None)?;
                let pb = prepare_inner(b, stream_custom, Probed::None)?;
                Ok(PreparedEnum::new(PreparedKind::Cup(Box::new(pa), Box::new(pb))))
            }
            LazySet::Cap(a, b) => {
                let (src, other) = if is_enumerable(a) {
                    (a, b)
                } else if is_enumerable(b) {
                    (b, a)
                } else {
                    return err(format!("Attempted to enumerate S \\cap T when neither S:\n{a}\nnor T:\n{b}\nis enumerable"));
                };
                Ok(PreparedEnum::new(PreparedKind::Cap {
                    src: Box::new(prepare_inner(src, stream_custom, Probed::None)?),
                    other: other.clone(),
                }))
            }
            LazySet::Diff(a, b) => {
                if !is_enumerable(a) {
                    return err(format!("Attempted to enumerate S \\ T when S:\n{a}\nis not enumerable."));
                }
                Ok(PreparedEnum::new(PreparedKind::Diff {
                    src: Box::new(prepare_inner(a, stream_custom, Probed::None)?),
                    other: b.clone(),
                }))
            }
            LazySet::Custom(c) => {
                let prepared = c.prepare_enumerable(s)?.map(Box::new);
                Ok(PreparedEnum::new(PreparedKind::Custom { owner: s.clone(), prepared, materialize: !stream_custom }))
            }
        },
        _ => err(format!("Attempted to enumerate a non-set value:\n{s}")),
    }
}

/// Traverse a product, record set or set of functions over already-prepared
/// components, last component fastest: each component stops when the consumer
/// does, so an outer collector's limit stops a lazy component before it is
/// evaluated in full (`NestedStop` reports the bound, not a later predicate's
/// error) while reusing prepared sub-enumerators across odometer ticks.
fn for_each_prepared_product(
    comps: &[&PreparedEnum],
    cur: &mut Vec<Value>,
    build: &dyn Fn(&[Value]) -> Result<Value>,
    f: &mut dyn FnMut(Value) -> Result<bool>,
) -> Result<bool> {
    fn go(
        comps: &[&PreparedEnum],
        level: usize,
        cur: &mut Vec<Value>,
        build: &dyn Fn(&[Value]) -> Result<Value>,
        f: &mut dyn FnMut(Value) -> Result<bool>,
    ) -> Result<bool> {
        if level == comps.len() {
            return f(build(cur)?);
        }
        let mut done = true;
        comps[level].for_each(&mut |x| {
            cur.push(x);
            let r = go(comps, level + 1, cur, build, f);
            cur.pop();
            match r {
                Ok(true) => Ok(true),
                Ok(false) => {
                    done = false;
                    Ok(false)
                }
                Err(e) => Err(e),
            }
        })?;
        Ok(done)
    }
    go(comps, 0, cur, build, f)
}

fn pop_first_indexed(cs: &[Comp<'_>], cursor: &mut Option<ProductCursor>) -> Option<Vec<Value>> {
    let mut idx = match cursor.take() {
        None => vec![0usize; cs.len()],
        Some(ProductCursor::Indexed(idx)) => idx,
        Some(ProductCursor::Exhausted) => {
            *cursor = Some(ProductCursor::Exhausted);
            return None;
        }
        Some(ProductCursor::Lazy { .. }) => unreachable!("indexed pop on lazy cursor"),
    };
    let cur: Vec<Value> = cs.iter().zip(&idx).map(|(c, &j)| c.get(j)).collect();
    *cursor = Some(if odometer_step(cs, &mut idx) { ProductCursor::Indexed(idx) } else { ProductCursor::Exhausted });
    Some(cur)
}

fn init_lazy_cursor(mut active: Vec<PreparedEnum>) -> Result<Option<(Vec<Value>, ProductCursor)>> {
    let m = active.len();
    let mut prefix = Vec::with_capacity(m - 1);
    for slot in &mut active[..m - 1] {
        let Some(v) = slot.pop_first()? else {
            return Ok(None);
        };
        prefix.push(v);
    }
    let Some(last) = active[m - 1].pop_first()? else {
        return Ok(None);
    };
    let mut out = prefix.clone();
    out.push(last);
    Ok(Some((out, ProductCursor::Lazy { prefix, active })))
}

impl ProductComps {
    fn len(&self) -> usize {
        match self {
            ProductComps::Explicit { comps, .. } => comps.len(),
            ProductComps::Repeated { n, .. } => *n,
        }
    }

    fn orig_at(&self, slot: usize) -> &Value {
        match self {
            ProductComps::Explicit { orig, .. } => &orig[slot],
            ProductComps::Repeated { range_val, .. } => range_val,
        }
    }

    fn as_indexed(&self) -> Option<Vec<Comp<'_>>> {
        match self {
            ProductComps::Explicit { comps, .. } => comps.iter().map(PreparedEnum::as_comp).collect(),
            ProductComps::Repeated { n, range, .. } => range.as_comp().map(|r| vec![r; *n]),
        }
    }

    fn as_bulk_refs(&self) -> Vec<&PreparedEnum> {
        match self {
            ProductComps::Explicit { comps, .. } => comps.iter().collect(),
            ProductComps::Repeated { n, range, .. } => vec![range.as_ref(); *n],
        }
    }

    fn is_error_and_effect_free(&self) -> bool {
        match self {
            ProductComps::Explicit { comps, .. } => comps.iter().all(PreparedEnum::is_error_and_effect_free),
            ProductComps::Repeated { range, .. } => range.is_error_and_effect_free(),
        }
    }

    fn take_lazy_slots(&mut self, stream_custom: bool) -> Result<Vec<PreparedEnum>> {
        match self {
            ProductComps::Explicit { comps, .. } => Ok(std::mem::take(comps)),
            ProductComps::Repeated { n, range_val, range } => {
                if crate::fuel::is_active() {
                    crate::fuel::charge(*n as u64)?;
                }
                let mut active = Vec::with_capacity(*n);
                active.push(std::mem::replace(range.as_mut(), PreparedEnum::new(PreparedKind::Empty)));
                for _ in 1..*n {
                    active.push(prepare_inner(range_val, stream_custom, Probed::None)?);
                }
                Ok(active)
            }
        }
    }
}

fn pop_next_lazy(
    comps: &ProductComps,
    prefix: &mut [Value],
    active: &mut [PreparedEnum],
    stream_custom: bool,
) -> Result<Option<Vec<Value>>> {
    let m = active.len();
    if let Some(last) = active[m - 1].pop_first()? {
        let mut out = prefix.to_vec();
        out.push(last);
        return Ok(Some(out));
    }
    for j in (0..m - 1).rev() {
        if let Some(v) = active[j].pop_first()? {
            prefix[j] = v;
            for k in j + 1..m {
                active[k] = prepare_inner(comps.orig_at(k), stream_custom, Probed::None)?;
                if k < m - 1 {
                    let Some(first_k) = active[k].pop_first()? else {
                        return Ok(None);
                    };
                    prefix[k] = first_k;
                }
            }
            let Some(last) = active[m - 1].pop_first()? else {
                return Ok(None);
            };
            let mut out = prefix.to_vec();
            out.push(last);
            return Ok(Some(out));
        }
    }
    Ok(None)
}

fn for_each_lazy_cursor(
    comps: &ProductComps,
    prefix: &[Value],
    active: &[PreparedEnum],
    stream_custom: bool,
    build: &dyn Fn(&[Value]) -> Result<Value>,
    f: &mut dyn FnMut(Value) -> Result<bool>,
) -> Result<bool> {
    let m = active.len();
    let mut cur = prefix.to_vec();
    cur.reserve(1);
    if !active[m - 1].for_each(&mut |last| {
        cur.push(last);
        let r = f(build(&cur)?);
        cur.pop();
        r
    })? {
        return Ok(false);
    }
    for level in (0..m - 1).rev() {
        let mut tail: Option<Vec<PreparedEnum>> = None;
        let mut cur = prefix[..level].to_vec();
        cur.reserve(m - level);
        if !active[level].for_each(&mut |v| {
            let tail_ref = match &tail {
                Some(t) => t,
                None => {
                    let prepared: Vec<PreparedEnum> =
                        (level + 1..m).map(|k| prepare_inner(comps.orig_at(k), stream_custom, Probed::None)).collect::<Result<_>>()?;
                    tail.insert(prepared)
                }
            };
            let refs: Vec<&PreparedEnum> = tail_ref.iter().collect();
            cur.push(v);
            let r = for_each_prepared_product(&refs, &mut cur, build, f);
            cur.pop();
            r
        })? {
            return Ok(false);
        }
    }
    Ok(true)
}

impl ProductState {
    fn is_empty(&self) -> bool {
        matches!(self.cursor, Some(ProductCursor::Exhausted))
    }

    fn is_error_and_effect_free(&self) -> bool {
        self.cursor.is_none() && self.comps.is_error_and_effect_free()
    }

    fn pop_first(&mut self) -> Result<Option<Vec<Value>>> {
        match &mut self.cursor {
            Some(ProductCursor::Exhausted) => Ok(None),
            Some(ProductCursor::Indexed(_)) => {
                let cs = self.comps.as_indexed().expect("indexed product components");
                Ok(pop_first_indexed(&cs, &mut self.cursor))
            }
            Some(ProductCursor::Lazy { prefix, active }) => match pop_next_lazy(&self.comps, prefix, active, self.stream_custom)? {
                Some(vals) => Ok(Some(vals)),
                None => {
                    self.cursor = Some(ProductCursor::Exhausted);
                    Ok(None)
                }
            },
            None => {
                if let Some(cs) = self.comps.as_indexed() {
                    return Ok(pop_first_indexed(&cs, &mut self.cursor));
                }
                let active = self.comps.take_lazy_slots(self.stream_custom)?;
                match init_lazy_cursor(active)? {
                    Some((vals, cursor)) => {
                        self.cursor = Some(cursor);
                        Ok(Some(vals))
                    }
                    None => {
                        self.cursor = Some(ProductCursor::Exhausted);
                        Ok(None)
                    }
                }
            }
        }
    }

    fn for_each(&self, build: &dyn Fn(&[Value]) -> Result<Value>, f: &mut dyn FnMut(Value) -> Result<bool>) -> Result<bool> {
        match &self.cursor {
            Some(ProductCursor::Exhausted) => Ok(true),
            Some(ProductCursor::Indexed(start)) => {
                let cs = self.comps.as_indexed().expect("indexed product components");
                odometer_from(&cs, start, &mut |vals| f(build(vals)?))
            }
            Some(ProductCursor::Lazy { prefix, active }) => for_each_lazy_cursor(&self.comps, prefix, active, self.stream_custom, build, f),
            None => {
                if let Some(cs) = self.comps.as_indexed() {
                    return odometer(&cs, &mut |vals| f(build(vals)?));
                }
                let refs = self.comps.as_bulk_refs();
                let mut cur = Vec::with_capacity(self.comps.len());
                for_each_prepared_product(&refs, &mut cur, build, f)
            }
        }
    }
}

fn for_each_custom(
    owner: &Value,
    prepared: Option<&PreparedEnum>,
    materialize: bool,
    f: &mut dyn FnMut(Value) -> Result<bool>,
) -> Result<bool> {
    let Value::LazySet(l) = owner else { unreachable!("Custom owner is a LazySet") };
    let LazySet::Custom(c) = &**l else { unreachable!("Custom owner is LazySet::Custom") };
    if materialize {
        let elems = match prepared {
            Some(base) => {
                let mut out = Vec::new();
                let Some(_) = c.for_each_prepared(base, &mut |x| {
                    out.push(x);
                    Ok(true)
                })?
                else {
                    return Err(c.not_enumerable(owner));
                };
                out
            }
            None => match c.enumerate()? {
                Some(elems) => elems,
                None => return Err(c.not_enumerable(owner)),
            },
        };
        for e in elems {
            if !f(e)? {
                return Ok(false);
            }
        }
        Ok(true)
    } else {
        let res = match prepared {
            Some(base) => c.for_each_prepared(base, f)?,
            None => c.for_each(f)?,
        };
        match res {
            Some(done) => Ok(done),
            None => Err(c.not_enumerable(owner)),
        }
    }
}

impl PreparedEnum {
    fn new(kind: PreparedKind) -> Self {
        Self { kind, advanced: false }
    }

    /// True once [`PreparedEnum::pop_first`] has been called on this
    /// enumerator, so downstream filters must not read or populate whole-set
    /// memos from partial remaining elements.
    pub fn is_advanced(&self) -> bool {
        self.advanced
    }

    /// If this enumerator is a `Union` whose current `first` member is empty
    /// or exhausted, advance `first` to the next prepared member of `rest`
    /// without popping an element from it so callers can narrow a `SUBSET`
    /// member before pulling.
    pub fn advance_empty_union_head(&mut self) -> Result<()> {
        let PreparedKind::Union { first, rest, stream_custom } = &mut self.kind else {
            return Ok(());
        };
        loop {
            if let Some(f) = first {
                f.advance_empty_union_head()?;
                if !matches!(
                    f.kind,
                    PreparedKind::Empty | PreparedKind::Subset { next: None, .. } | PreparedKind::ConstrainedSubset { next: None, .. }
                ) {
                    return Ok(());
                }
                *first = None;
            }
            let Some(e) = rest.pop_first()? else {
                return Ok(());
            };
            *first = Some(Box::new(prepare_union_member(&e, *stream_custom)?));
        }
    }

    /// True when the next element to be pulled by [`PreparedEnum::pop_first`]
    /// comes from a `ConstrainedSubset` narrowed by [`PreparedEnum::constrain_next_subset`].
    pub fn in_constrained_subset(&self) -> bool {
        match &self.kind {
            PreparedKind::ConstrainedSubset { next: Some(_), .. } => true,
            PreparedKind::Union { first: Some(f), .. } => f.in_constrained_subset(),
            _ => false,
        }
    }

    /// If the next unadvanced sub-enumerator is a `SUBSET B` powerset (either
    /// directly or as the current `first` member of a `Union`), expose its
    /// base for constraint narrowing (`SubsetPred`).
    pub fn next_subset_base(&self) -> Option<SubsetBase<'_>> {
        match &self.kind {
            PreparedKind::Subset { elems, next } if !self.advanced && next.as_deref() == Some(&[]) => Some(SubsetBase(elems.as_elems())),
            PreparedKind::Union { first: Some(f), .. } => f.next_subset_base(),
            _ => None,
        }
    }

    /// Narrow the unadvanced `SUBSET B` powerset exposed by
    /// [`PreparedEnum::next_subset_base`] in place to `(required, optional,
    /// min_card..=max_card)` in TLC's exact `SUBSET` order. Both subsequent
    /// `pop_first` calls and `for_each` continuation traverse only the
    /// narrowed candidate space.
    pub fn constrain_next_subset(&mut self, required: Vec<usize>, optional: Vec<usize>, min_card: usize, max_card: usize) -> bool {
        match &mut self.kind {
            PreparedKind::Subset { elems, next } if !self.advanced && next.as_deref() == Some(&[]) => {
                if min_card > max_card || max_card < required.len() || min_card > required.len() + optional.len() {
                    self.kind = PreparedKind::Empty;
                    return true;
                }
                let k_lo = min_card.saturating_sub(required.len());
                let k_hi = (max_card - required.len()).min(optional.len());
                let owned = std::mem::replace(elems, OwnedElems::Range(0, 0));
                self.kind =
                    PreparedKind::ConstrainedSubset { elems: owned, required, optional, max_k_opt: k_hi, next: Some((0..k_lo).collect()) };
                true
            }
            PreparedKind::Union { first: Some(f), .. } => f.constrain_next_subset(required, optional, min_card, max_card),
            _ => false,
        }
    }

    fn as_comp(&self) -> Option<Comp<'_>> {
        match &self.kind {
            PreparedKind::Set(es, start) => Some(Comp::Slice(&es[*start..])),
            PreparedKind::Owned(es, start) => Some(Comp::Slice(&es[*start..])),
            PreparedKind::Interval(lo, hi) => interval_len(*lo, *hi).ok().map(|n| Comp::Range(*lo, n)),
            _ => None,
        }
    }

    fn is_empty(&self) -> Result<bool> {
        match &self.kind {
            PreparedKind::Empty => Ok(true),
            PreparedKind::Single(_) => Ok(false),
            PreparedKind::Set(es, start) => Ok(*start >= es.len()),
            PreparedKind::Owned(es, start) => Ok(*start >= es.len()),
            PreparedKind::Interval(..) => Ok(false),
            PreparedKind::Subset { next, .. } | PreparedKind::ConstrainedSubset { next, .. } => Ok(next.is_none()),
            PreparedKind::KSubset(ks) => Ok(ks.is_empty()),
            PreparedKind::Product(st) | PreparedKind::RecordSet { state: st, .. } | PreparedKind::FcnSet { state: st, .. } => {
                Ok(st.is_empty())
            }
            _ => self.for_each(&mut |_| Ok(false)),
        }
    }

    /// Pull and return the next element without replaying side effects.
    pub fn pop_first(&mut self) -> Result<Option<Value>> {
        self.advanced = true;
        let fueled = crate::fuel::is_active();
        if fueled {
            crate::fuel::tick()?;
        }
        match &mut self.kind {
            PreparedKind::Empty => Ok(None),
            PreparedKind::Single(_) => {
                let PreparedKind::Single(v) = std::mem::replace(&mut self.kind, PreparedKind::Empty) else { unreachable!() };
                Ok(Some(v))
            }
            PreparedKind::Set(es, idx) => {
                if *idx < es.len() {
                    let v = es[*idx].clone();
                    *idx += 1;
                    Ok(Some(v))
                } else {
                    Ok(None)
                }
            }
            PreparedKind::Owned(es, idx) => {
                if *idx < es.len() {
                    let v = es[*idx].clone();
                    *idx += 1;
                    Ok(Some(v))
                } else {
                    Ok(None)
                }
            }
            PreparedKind::Interval(cur, hi) => {
                let v = Value::Int(*cur);
                if *cur == *hi {
                    self.kind = PreparedKind::Empty;
                } else {
                    *cur += 1;
                }
                Ok(Some(v))
            }
            PreparedKind::Subset { elems, next } => {
                let Some(idx) = next.as_mut() else {
                    return Ok(None);
                };
                if fueled && idx.len() > 1 {
                    crate::fuel::charge((idx.len() - 1) as u64)?;
                }
                let e = elems.as_elems();
                let subset: Arc<[Value]> = idx.iter().map(|&i| e.get(i).into_owned()).collect();
                if !subset_step(idx, e.len()) {
                    *next = None;
                }
                Ok(Some(Value::Set(subset)))
            }
            PreparedKind::ConstrainedSubset { elems, required, optional, max_k_opt, next } => {
                let Some(idx) = next.as_mut() else {
                    return Ok(None);
                };
                let width = required.len() + idx.len();
                if fueled && width > 1 {
                    crate::fuel::charge((width - 1) as u64)?;
                }
                let subset = build_constrained_subset(&elems.as_elems(), required, optional, idx);
                if !constrained_subset_step(idx, optional.len(), *max_k_opt) {
                    *next = None;
                }
                Ok(Some(subset))
            }
            PreparedKind::KSubset(ks) => ks.pop_first(),
            PreparedKind::Product(st) => {
                let Some(vals) = st.pop_first()? else {
                    return Ok(None);
                };
                if fueled && vals.len() > 1 {
                    crate::fuel::charge((vals.len() - 1) as u64)?;
                }
                Ok(Some(Value::Tuple(Arc::from(vals))))
            }
            PreparedKind::RecordSet { shape, state } | PreparedKind::FcnSet { shape, state, .. } => {
                let Some(vals) = state.pop_first()? else {
                    return Ok(None);
                };
                if fueled && vals.len() > 1 {
                    crate::fuel::charge((vals.len() - 1) as u64)?;
                }
                Ok(Some(build_fcn(shape, &vals)))
            }
            PreparedKind::Cup(a, b) => match a.pop_first()? {
                Some(v) => Ok(Some(v)),
                None => b.pop_first(),
            },
            PreparedKind::Diff { src, other } => loop {
                let Some(e) = src.pop_first()? else {
                    return Ok(None);
                };
                if !member(&e, other)? {
                    return Ok(Some(e));
                }
            },
            PreparedKind::Cap { src, other } => loop {
                let Some(e) = src.pop_first()? else {
                    return Ok(None);
                };
                if member(&e, other)? {
                    return Ok(Some(e));
                }
            },
            PreparedKind::Union { first, rest, stream_custom } => loop {
                if let Some(f) = first {
                    if let Some(v) = f.pop_first()? {
                        return Ok(Some(v));
                    }
                    *first = None;
                }
                let Some(e) = rest.pop_first()? else {
                    return Ok(None);
                };
                *first = Some(Box::new(prepare_union_member(&e, *stream_custom)?));
            },
            PreparedKind::Custom { owner, prepared, .. } => {
                let Value::LazySet(l) = &*owner else { unreachable!("Custom owner is a LazySet") };
                let LazySet::Custom(c) = &**l else { unreachable!("Custom owner is LazySet::Custom") };
                if let Some(base) = prepared.as_deref_mut() {
                    if let Some(res) = c.pop_first_prepared(base)? {
                        return Ok(res);
                    }
                }
                let Some(elems) = c.enumerate()? else {
                    return Err(c.not_enumerable(owner));
                };
                if elems.is_empty() {
                    self.kind = PreparedKind::Empty;
                    return Ok(None);
                }
                let first = elems[0].clone();
                self.kind = PreparedKind::Owned(elems, 1);
                Ok(Some(first))
            }
        }
    }

    /// Visit the elements of this prepared enumerator in TLC's enumeration
    /// order; `f` returns `Ok(false)` to stop early.
    pub fn for_each(&self, f: &mut dyn FnMut(Value) -> Result<bool>) -> Result<bool> {
        let fueled = crate::fuel::is_active();
        match &self.kind {
            PreparedKind::Empty => Ok(true),
            PreparedKind::Single(v) => {
                if fueled {
                    crate::fuel::tick()?;
                }
                f(v.clone())
            }
            PreparedKind::Set(elems, start) => {
                for e in &elems[*start..] {
                    if fueled {
                        crate::fuel::tick()?;
                    }
                    if !f(e.clone())? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            PreparedKind::Owned(elems, start) => {
                for e in &elems[*start..] {
                    if fueled {
                        crate::fuel::tick()?;
                    }
                    if !f(e.clone())? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            PreparedKind::Interval(lo, hi) => {
                let mut x = *lo;
                loop {
                    if fueled {
                        crate::fuel::tick()?;
                    }
                    if !f(Value::Int(x))? {
                        return Ok(false);
                    }
                    if x == *hi {
                        return Ok(true);
                    }
                    x += 1;
                }
            }
            PreparedKind::Subset { elems, next } => match next {
                Some(start) => for_each_subset_from(&elems.as_elems(), start, f),
                None => Ok(true),
            },
            PreparedKind::ConstrainedSubset { elems, required, optional, max_k_opt, next } => match next {
                Some(start) => for_each_constrained_subset_from(&elems.as_elems(), required, optional, *max_k_opt, start, f),
                None => Ok(true),
            },
            PreparedKind::KSubset(ks) => ks.for_each(f),
            PreparedKind::Product(state) => state.for_each(
                &|vals| {
                    if fueled {
                        crate::fuel::charge(vals.len().max(1) as u64)?;
                    }
                    Ok(Value::Tuple(Arc::from(vals)))
                },
                f,
            ),
            PreparedKind::RecordSet { shape, state } | PreparedKind::FcnSet { shape, state, .. } => state.for_each(
                &|vals| {
                    if fueled {
                        crate::fuel::charge(vals.len().max(1) as u64)?;
                    }
                    Ok(build_fcn(shape, vals))
                },
                f,
            ),
            PreparedKind::Union { first, rest, stream_custom } => {
                for_each_union_members(first.as_deref(), rest, *stream_custom, |m| m.for_each(f))
            }
            PreparedKind::Cup(a, b) => Ok(a.for_each(f)? && b.for_each(f)?),
            PreparedKind::Cap { src, other } => src.for_each(&mut |e| if member(&e, other)? { f(e) } else { Ok(true) }),
            PreparedKind::Diff { src, other } => src.for_each(&mut |e| if member(&e, other)? { Ok(true) } else { f(e) }),
            PreparedKind::Custom { owner, prepared, materialize } => for_each_custom(owner, prepared.as_deref(), *materialize, f),
        }
    }

    fn remaining_static_slice(&self) -> Option<&[Value]> {
        match &self.kind {
            PreparedKind::Empty => Some(&[]),
            PreparedKind::Single(v) => Some(std::slice::from_ref(v)),
            PreparedKind::Set(es, start) => Some(&es[*start..]),
            PreparedKind::Owned(es, start) => Some(&es[*start..]),
            _ => None,
        }
    }

    fn yields_only_ints(&self) -> bool {
        match &self.kind {
            PreparedKind::Empty | PreparedKind::Interval(..) => true,
            PreparedKind::Single(v) => matches!(v, Value::Int(_)),
            PreparedKind::Set(es, start) => es[*start..].iter().all(|v| matches!(v, Value::Int(_))),
            PreparedKind::Owned(es, start) => es[*start..].iter().all(|v| matches!(v, Value::Int(_))),
            _ => false,
        }
    }

    /// True when traversing this prepared enumerator is guaranteed not to
    /// execute filter predicates, fallible membership comparisons, or fallible
    /// lazy member preparations (so eager bounded collection into a slice
    /// cannot surface a later error or replay/advance side effects ahead of an
    /// early-stopping caller).
    fn is_error_and_effect_free(&self) -> bool {
        match &self.kind {
            PreparedKind::Empty
            | PreparedKind::Single(_)
            | PreparedKind::Set(..)
            | PreparedKind::Owned(..)
            | PreparedKind::Interval(..)
            | PreparedKind::Subset { .. }
            | PreparedKind::ConstrainedSubset { .. }
            | PreparedKind::KSubset(_) => true,
            PreparedKind::Product(st) | PreparedKind::RecordSet { state: st, .. } | PreparedKind::FcnSet { state: st, .. } => {
                st.is_error_and_effect_free()
            }
            PreparedKind::Cup(a, b) => a.is_error_and_effect_free() && b.is_error_and_effect_free(),
            PreparedKind::Cap { src, other } | PreparedKind::Diff { src, other } => src.yields_only_ints() && is_int_set_value(other),
            PreparedKind::Union { first, rest, .. } => {
                first.as_deref().is_none_or(PreparedEnum::is_error_and_effect_free)
                    && rest.remaining_static_slice().is_some_and(|s| s.iter().all(is_pure_enumerable_value))
            }
            PreparedKind::Custom { .. } => false,
        }
    }

    /// Visit this prepared enumerator while offering `[1..n -> R]` sequence
    /// sets (at the top level or inside a `UNION`) to `v.seqs`.
    pub fn for_each_seqs(&self, v: &mut dyn SeqsVisitor) -> Result<bool> {
        match &self.kind {
            PreparedKind::FcnSet {
                dom: Value::Interval(1, len),
                state: ProductState { comps: ProductComps::Repeated { range_val, range, .. }, cursor: None, .. },
                ..
            } if *len >= 1 => {
                if let Some(slice) = range.remaining_static_slice() {
                    if !slice.is_empty() {
                        if let Some(done) = v.seqs(*len as usize, slice)? {
                            return Ok(done);
                        }
                    }
                } else if range.is_error_and_effect_free() {
                    let limit = crate::limits::growth_limit();
                    let within_known = match size_fact(range_val) {
                        SizeFact::Overflow => false,
                        SizeFact::Known(sz) => sz > 0 && sz <= limit,
                        SizeFact::Unknown => true,
                    };
                    if within_known {
                        if let Some(collected) = try_collect_with_limit(Some(limit), |f| range.for_each(f))? {
                            if !collected.is_empty() {
                                if let Some(done) = v.seqs(*len as usize, &collected)? {
                                    return Ok(done);
                                }
                            }
                        }
                    }
                }
                self.for_each(&mut |x| v.elem(x))
            }
            PreparedKind::Union { first, rest, stream_custom } => {
                for_each_union_members(first.as_deref(), rest, *stream_custom, |m| m.for_each_seqs(v))
            }
            _ => self.for_each(&mut |x| v.elem(x)),
        }
    }

    /// Visit this prepared enumerator while offering `SUBSET B` powersets (at
    /// the top level or inside a `UNION`) to `v.subsets`.
    pub fn for_each_subsets(&self, v: &mut dyn SubsetVisitor) -> Result<bool> {
        match &self.kind {
            PreparedKind::Subset { elems, next } if next.as_deref() == Some(&[]) => {
                let base = SubsetBase(elems.as_elems());
                if let Some(done) = v.subsets(&base)? {
                    return Ok(done);
                }
                for_each_subset_from(&base.0, &[], &mut |x| v.elem(x))
            }
            PreparedKind::Union { first, rest, stream_custom } => {
                for_each_union_members(first.as_deref(), rest, *stream_custom, |m| m.for_each_subsets(v))
            }
            _ => self.for_each(&mut |x| v.elem(x)),
        }
    }
}

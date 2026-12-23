//! Constant values in encodings: encoding at compile time, and choosing
//! shapes for constants that do not come with one. Chosen shapes reuse the
//! atom universes and integer ranges already interned (those of the state
//! layout come first), so that constant elements compare and index
//! directly with state values.

use std::borrow::Cow;
use std::sync::Arc;

use tlx_base::math::{binomial_bounded, checked_pow_bounded};
use tlx_layout::layout::bitset_universe;
use tlx_value::ops::{
    cardinality, cardinality_of_normalized, enumerate_normalized, for_each_enumerated, materializes_under_growth_limit,
    normalize_enumerated, size_fact, size_if_known, SizeFact,
};
use tlx_value::{fold_budget_slice, LazySet, Sym, Value};

use super::*;

/// Most elements of a constant set to encode as a list or bitset.
const MAX_CONST_ELEMS: usize = 4096;

const _: () = assert!(MAX_CONST_ELEMS as u64 == tlx_layout::shape::MAX_BITSET_UNIVERSE);

/// Most elements of a constant set to list in a variable's encoding.
const MAX_LISTED_ELEMS: usize = 1 << 16;

/// Most elements of a constant tuple, and points of a constant function,
/// that `fit_shape` gives a shape of its own (a part per element, a slot
/// per point): of scalars (a lookup table), and of other values. A larger
/// one (a trace validation's log of thousands of records) stays a value:
/// fitting and encoding it at every use would cost its size each time, and
/// its shape would be as large.
const MAX_FIT_SCALARS: usize = MAX_CONST_ELEMS;
const MAX_FIT_PARTS: usize = 64;

/// Whether `fit_shape` gives `n` elements or points `vs` a part each.
fn fits_parts<'v>(n: usize, mut vs: impl Iterator<Item = &'v Value>) -> bool {
    n <= MAX_FIT_PARTS
        || n <= MAX_FIT_SCALARS && vs.all(|v| matches!(v, Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::ModelValue(_)))
}

/// Run a compile-time `tlx_value` constant-inspection query under
/// [`tlx_eval::Interp::CONST_FOLD_EVAL_FUEL`] so lazy sets with huge domains or
/// expensive predicates cannot stall compilation.
#[inline]
pub(super) fn with_const_fuel<R>(f: impl FnOnce() -> R) -> R {
    tlx_value::fuel::with_fuel(tlx_eval::Interp::CONST_FOLD_EVAL_FUEL, f)
}

impl Lowerer<'_> {
    /// Encode a constant into shape `sid` at compile time (preserving witness).
    pub(super) fn const_words(&self, v: &Value, sid: ShapeId) -> Option<Expr> {
        let t = &self.typing;
        let shape = t.shape(sid);
        if !const_fits_shape_preflight(v, shape) {
            return None;
        }
        let mut out = vec![0u64; t.words(sid) as usize];
        let norm = with_const_fuel(|| v.normalize()).ok()?;
        tlx_layout::layout::encode(shape, &norm, &mut out).ok()?;
        Some(Expr::new(Ty::Enc(sid), ExprKind::ConstWords(out.into())))
    }

    /// Encode a constant into shape `sid` at compile time ignoring
    /// function-domain construction witnesses (for semantic equality/membership).
    pub(super) fn const_words_semantic(&self, v: &Value, sid: ShapeId) -> Option<Expr> {
        let t = &self.typing;
        let shape = t.shape(sid);
        if !const_fits_shape_preflight(v, shape) {
            return None;
        }
        let mut out = vec![0u64; t.words(sid) as usize];
        let norm = with_const_fuel(|| v.normalize()).ok()?;
        tlx_layout::layout::encode_semantic(shape, &norm, &mut out).ok()?;
        Some(Expr::new(Ty::Enc(sid), ExprKind::ConstWords(out.into())))
    }

    /// Encode a constant set or interval into `Shape::Set` `sid`, preserving
    /// exact element witnesses (for `Value::Interval`, every element is a plain
    /// integer with no alternative witness, so only the outer interval tag is
    /// dropped).
    pub(super) fn const_set_words_exact_elems(&self, v: &Value, sid: ShapeId) -> Option<Expr> {
        let t = &self.typing;
        let shape = t.shape(sid);
        if !const_fits_shape_preflight(v, shape) {
            return None;
        }
        let norm = if v.is_normal() { Cow::Borrowed(v) } else { Cow::Owned(with_const_fuel(|| v.normalize()).ok()?) };
        let mut out = vec![0u64; t.words(sid) as usize];
        encode_set_words_exact_elems(shape, &norm, &mut out)?;
        Some(Expr::new(Ty::Enc(sid), ExprKind::ConstWords(out.into())))
    }

    /// The elements of constant set `v` (TLC enumeration order, as the
    /// interpreter enumerates them) encoded in shape `es`.
    pub(super) fn const_elems(&mut self, v: &Value, es: &Shape) -> Option<(Expr, Ty)> {
        let elems = enumerate_listed(v)?.ok()?;
        self.encode_elems(&elems, es)
    }

    /// `const_elems` of a set whose enumeration is `elems`.
    fn encode_elems(&mut self, elems: &[Value], es: &Shape) -> Option<(Expr, Ty)> {
        if elems.is_empty() || elems.len() > MAX_LISTED_ELEMS {
            return None;
        }
        let esid = self.sid(es);
        let n = self.words_of(es) as usize;
        let mut words = Vec::with_capacity(n * elems.len());
        for x in elems {
            let mut w = vec![0u64; n];
            tlx_layout::layout::encode(es, &x.normalize().ok()?, &mut w).ok()?;
            words.extend(w);
        }
        let list = Expr::new(Ty::Val, ExprKind::ConstElems { elem: esid, words: words.into(), count: elems.len() as u32 });
        Some((list, Ty::Enc(esid)))
    }

    /// Iteration over constant set `v` in TLC order: a static list of
    /// encodings, or (failing that) the set encoded as a whole.
    pub(super) fn const_iter(&mut self, v: &Value) -> Option<(Expr, Ty)> {
        // (A set too large for either form is not enumerated: [D -> R] can
        // have millions of elements. Counted as it is enumerated first, so
        // a large set filter is not materialized just to be rejected.)
        // The one enumeration also gives the size, the normalized elements
        // and the listed encodings: a set filter `{x \in S : P}` evaluates
        // `P` on all of S on every enumeration (five of them made lowering
        // twice as slow on LoopInvariance/MCBinarySearch).
        let listed = enumerate_listed(v)?;
        let normalized = listed.as_ref().ok().map(|es| with_const_fuel(|| normalize_enumerated(v, es.clone())));
        let card = match &normalized {
            Some(Ok(ns)) => cardinality_of_normalized(v, ns),
            _ => with_const_fuel(|| cardinality(v)),
        };
        if !card.is_ok_and(|n| n <= MAX_CONST_ELEMS as i64) {
            return None;
        }
        if let Some(elems) = normalized.and_then(|r| r.ok()).filter(|es| !es.is_empty() && es.len() <= MAX_CONST_ELEMS) {
            if let Some(es) = self.fit_shape(&elems) {
                let es = self.layout_seqs(&es);
                if let Some(x) = listed.as_ref().ok().and_then(|l| self.encode_elems(l, &es)) {
                    return Some(x);
                }
            }
        }
        let elem = self.const_elem_shape(v)?;
        let n = with_const_fuel(|| cardinality(v)).unwrap_or(0) as usize;
        let ssid = self.sid(&Shape::Set { elem: Box::new(elem.clone()), max_card: n.max(1), witness: tlx_layout::SetWitness::Enumerated });
        let c = self.const_set_words_exact_elems(v, ssid)?;
        let esid = self.sid(&elem);
        Some((c, Ty::Enc(esid)))
    }

    /// `s` with the homogeneous tuples in its record fields encoded as a
    /// sequence shape of the layout holding them (the smallest capacity
    /// that fits): the elements of `[elems: [1..n -> T]]` then have the
    /// shape of a state variable `[elems: Seq(T)]` and compare, slice and
    /// concatenate with it directly instead of being converted (a tuple of
    /// another length would not even convert).
    fn layout_seqs(&self, s: &Shape) -> Shape {
        let t = &self.typing;
        let layout_seq = |es: &[Shape]| -> Option<Shape> {
            let e = es.first()?;
            if es.iter().any(|x| x != e) {
                return None;
            }
            (0..t.num_shapes() as ShapeId)
                .filter(|&sid| t.in_layout(sid))
                .map(|sid| t.shape(sid))
                .filter(|sh| matches!(sh, Shape::Seq { elem, max_len } if **elem == *e && *max_len >= es.len()))
                .min_by_key(|sh| match sh {
                    Shape::Seq { max_len, .. } => *max_len,
                    _ => usize::MAX,
                })
                .cloned()
        };
        match s {
            Shape::Record(fs) => Shape::Record(
                fs.iter()
                    .map(|(n, f)| {
                        let f = match f {
                            Shape::Tuple(es) => layout_seq(es).unwrap_or_else(|| f.clone()),
                            _ => self.layout_seqs(f),
                        };
                        (*n, f)
                    })
                    .collect(),
            ),
            _ => s.clone(),
        }
    }

    /// A non-empty constant set as an encoded bitset (reusing layout element
    /// shapes where possible, without unbounded enumeration).
    pub(super) fn const_bitset(&mut self, v: &Value) -> Option<Expr> {
        self.encode_const_bitset_bounded(v, None, tlx_layout::shape::MAX_BITSET_UNIVERSE, None, false).map(|(e, _)| e)
    }

    /// Encode constant set `v` as a bitset with element universe `<= max_universe`,
    /// preferring `like_elem` when every element fits with exact witnesses, else
    /// fitting `v`'s own shape. Respects `mode` (`const_preserves_lazy`), caps
    /// raw (pre-deduplication) elements at `max_raw` when provided, refuses
    /// unbounded or unsafe normalization before allocating, and returns the
    /// encoded expression together with `v`'s raw element count.
    pub(super) fn const_bitset_like(
        &mut self,
        v: &Value,
        like_elem: Option<&Shape>,
        max_universe: u64,
        max_raw: Option<usize>,
        mode: expr::SetMode,
        allow_empty: bool,
    ) -> Option<(Expr, usize)> {
        if !v.is_set() || !typed::const_preserves_lazy(v, mode) {
            return None;
        }
        self.encode_const_bitset_bounded(v, like_elem, max_universe, max_raw, allow_empty)
    }

    fn encode_const_bitset_bounded(
        &mut self,
        v: &Value,
        like_elem: Option<&Shape>,
        max_universe: u64,
        max_raw: Option<usize>,
        allow_empty: bool,
    ) -> Option<(Expr, usize)> {
        let max_u = max_universe.min(tlx_layout::shape::MAX_BITSET_UNIVERSE);
        if !v.is_set() {
            return None;
        }
        let mut visited = 0usize;
        let bounded = admit_const_set_bounded_with(v, max_u as usize, max_raw, &mut visited)?;
        let raw_count = match &bounded {
            BoundedConstSet::Empty => visited,
            BoundedConstSet::Interval { lo, hi } => usize::try_from((*hi as i128) - (*lo as i128) + 1).ok()?,
            BoundedConstSet::Elems(es) => visited.max(es.len()),
        };
        let usable_like = like_elem.filter(|e| !e.has_dynamic_witness() && bitset_universe(e).is_some_and(|n| n <= max_u));
        let encoded = match bounded {
            BoundedConstSet::Empty => {
                if !allow_empty {
                    return None;
                }
                let elem = usable_like.cloned().unwrap_or(Shape::Never);
                let max_card = bitset_universe(&elem)? as usize;
                let sid = self.sid(&Shape::Set { elem: Box::new(elem), max_card, witness: tlx_layout::SetWitness::Enumerated });
                self.zero_enc(sid)
            }
            BoundedConstSet::Interval { lo, hi } => {
                let iv = Value::Interval(lo, hi);
                if let Some(like) = usable_like {
                    if let Some(w) = self.try_encode_bitset_elem(&iv, like) {
                        return Some((w, raw_count));
                    }
                }
                let elem = self.fit_int_bitset_elem(lo, hi, max_u)?;
                self.try_encode_bitset_elem(&iv, &elem)?
            }
            BoundedConstSet::Elems(elems) => {
                let set_val = Value::Set(Arc::from(elems.as_ref()));
                if let Some(like) = usable_like {
                    if let Some(w) = self.try_encode_bitset_elem(&set_val, like) {
                        return Some((w, raw_count));
                    }
                }
                let elem = self.fit_bitset_elem(&elems, max_u)?;
                self.try_encode_bitset_elem(&set_val, &elem)?
            }
        };
        Some((encoded, raw_count))
    }

    /// Encode a normalized constant set (or compact interval) into a bitset
    /// over `elem`, preserving exact element witnesses without interning a
    /// `ShapeId` when encoding fails.
    fn try_encode_bitset_elem(&mut self, set_val: &Value, elem: &Shape) -> Option<Expr> {
        if elem.has_dynamic_witness() {
            return None;
        }
        let n = bitset_universe(elem)?;
        let set_shape = Shape::Set { elem: Box::new(elem.clone()), max_card: n as usize, witness: tlx_layout::SetWitness::Enumerated };
        let mut out = vec![0u64; tlx_layout::layout::words(&set_shape)];
        encode_set_words_exact_elems(&set_shape, set_val, &mut out)?;
        let sid = self.sid(&set_shape);
        Some(Expr::new(Ty::Enc(sid), ExprKind::ConstWords(out.into())))
    }

    /// Fit an integer range covering `lo..=hi` with universe `<= max_u`,
    /// reusing an interned integer shape when it stays within `max_u`.
    fn fit_int_bitset_elem(&self, lo: i64, hi: i64, max_u: u64) -> Option<Shape> {
        let span = (hi as i128).checked_sub(lo as i128)?.checked_add(1)?;
        if span <= 0 || span > max_u as i128 {
            return None;
        }
        let t = &self.typing;
        let covering = (0..t.num_shapes() as ShapeId)
            .map(|sid| t.shape(sid))
            .find(|s| matches!(s, Shape::Int { lo: a, hi: b } if *a <= lo && hi <= *b && bitset_universe(s).is_some_and(|n| n <= max_u)));
        Some(covering.cloned().unwrap_or(Shape::Int { lo, hi }))
    }

    /// Fit a bitset element shape covering all of `elems` with universe
    /// `<= max_u`, preferring `fit_shape` (layout reuse) and falling back to
    /// the elements' tight `Shape::of` when a wider interned shape exceeds
    /// `max_u`.
    fn fit_bitset_elem(&self, elems: &[Value], max_u: u64) -> Option<Shape> {
        if elems.is_empty() || elems.iter().any(typed::has_non_reducible_lazy_set) {
            return None;
        }
        if let Some((lo, hi)) = int_bounds(elems) {
            return self.fit_int_bitset_elem(lo, hi, max_u);
        }
        if let Some(es) = self.fit_shape(elems) {
            if !es.has_dynamic_witness() && bitset_universe(&es).is_some_and(|n| n <= max_u) {
                return Some(es);
            }
        }
        let tight = match Shape::of(&Value::Set(Arc::from(elems))) {
            Shape::Set { elem, .. } => *elem,
            _ => return None,
        };
        (!tight.has_dynamic_witness() && bitset_universe(&tight).is_some_and(|n| n <= max_u)).then_some(tight)
    }

    /// A shape describing all of `vals`, reusing the layout's atom universes
    /// and integer ranges where possible (so values compare and index
    /// directly with state values): ints, atoms, sets (bitsets over a reused
    /// universe), records and tuples of those.
    pub(super) fn fit_shape(&self, vals: &[Value]) -> Option<Shape> {
        let refs: Vec<&Value> = vals.iter().collect();
        self.fit_shape_refs(&refs)
    }

    fn fit_shape_refs(&self, vals: &[&Value]) -> Option<Shape> {
        if vals.is_empty() || vals.iter().any(|v| typed::has_non_reducible_lazy_set(v)) {
            return None;
        }
        if let Some((lo, hi)) = int_bounds(vals.iter().copied()) {
            return Some(covering_int_shape(&self.typing, lo, hi));
        }
        if vals.iter().all(|v| matches!(v, Value::Bool(_))) {
            return Some(Shape::Bool);
        }
        if vals.iter().all(|v| matches!(v, Value::ModelValue(_) | Value::Str(_))) {
            let s = Value::set_from(vals.iter().map(|v| (*v).clone()).collect()).ok()?;
            return self.const_elem_shape(&s);
        }
        if vals.iter().all(|v| matches!(v, Value::Set(_) | Value::Interval(..))) {
            let mut witness: Option<tlx_layout::SetWitness> = None;
            let mut inner = Vec::new();
            let mut max_card = 0;
            for v in vals {
                let vw =
                    if matches!(v, Value::Interval(..)) { tlx_layout::SetWitness::Interval } else { tlx_layout::SetWitness::Enumerated };
                witness = Some(match witness {
                    None => vw,
                    Some(prev) => prev.join(vw),
                });
                if let Value::Interval(lo, hi) = v {
                    if hi >= lo && ((*hi as i128) - (*lo as i128) + 1) > MAX_CONST_ELEMS as i128 {
                        return None;
                    }
                }
                let es = enumerate_normalized(v).ok()?;
                max_card = max_card.max(es.len());
                inner.extend(es);
            }
            let witness = witness.unwrap_or(tlx_layout::SetWitness::Enumerated);
            if inner.is_empty() {
                // Every member is the empty set: the smallest element shape
                // that admits them (and every future value of a shape must
                // admit the encoded value, so a wider element shape buys
                // nothing here).
                return Some(Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness });
            }
            let elem = self.fit_shape(&inner)?;
            if witness != tlx_layout::SetWitness::Enumerated && !matches!(elem, Shape::Never | Shape::Int { .. }) {
                return None;
            }
            if elem.has_dynamic_witness() {
                return None;
            }
            let card = elem.cardinality()? as usize;
            return Some(Shape::Set { elem: Box::new(elem), max_card: if card <= MAX_CONST_ELEMS { card } else { max_card }, witness });
        }
        if let Some(Value::Record(first)) = vals.first() {
            if !records_share_fields(vals, first) {
                // Records with different fields: an interned union of
                // records holding them all (e.g. a map's key shape).
                let t = &self.typing;
                return (0..t.num_shapes() as ShapeId)
                    .map(|sid| t.shape(sid))
                    .find(|s| {
                        matches!(s, Shape::Union(arms) if arms.iter().all(|a| matches!(a, Shape::Record(_))))
                            && vals.iter().all(|v| s.contains(v))
                    })
                    .cloned();
            }
            return fit_record_columns(vals, first, |col| self.fit_shape_refs(col));
        }
        if vals.first().is_some_and(|v| matches!(v, Value::Tuple(_))) {
            if !vals.iter().all(|v| matches!(v, Value::Tuple(es) if fits_parts(es.len(), es.iter()))) {
                return None;
            }
            let mut parts = fit_tuple_columns(vals, None, |col| self.fit_shape_refs(col))?;
            unify_empty_sets(&mut parts);
            return Some(Shape::Tuple(parts.into()));
        }
        if let Some(Value::Fcn(first, _)) = vals.first() {
            if !fits_parts(first.len(), first.iter().map(|(_, x)| x)) {
                return None;
            }
            return fit_fixed_fcn(vals, None, true, None, |range, _| self.fit_shape_refs(range));
        }
        None
    }

    /// Element shape for iterating over a constant set: an integer range, or
    /// an atom universe (preferably one already interned, so that elements
    /// compare/index directly with state values).
    fn const_elem_shape(&self, v: &Value) -> Option<Shape> {
        let elems = with_const_fuel(|| enumerate_normalized(v)).ok()?;
        if elems.is_empty() || elems.len() > MAX_CONST_ELEMS {
            return None;
        }
        if let Some((lo, hi)) = int_bounds(&elems) {
            return (hi - lo < MAX_CONST_ELEMS as i64).then_some(Shape::Int { lo, hi });
        }
        if !elems.iter().all(|e| matches!(e, Value::ModelValue(_) | Value::Str(_))) {
            return None;
        }
        let t = &self.typing;
        let existing = (0..t.num_shapes() as ShapeId)
            .map(|sid| t.shape(sid))
            .find(|s| matches!(s, Shape::Atom(u) if elems.iter().all(|e| u.contains(e))));
        Some(existing.cloned().unwrap_or_else(|| Shape::Atom(elems.into())))
    }
}

/// Give every component of a constant tuple that admits the empty set alone
/// the shape of its set-valued siblings, when those share one shape. The
/// empty set fits every `Set{elem}` shape, so no value of the constant is
/// lost, and the components then share a representation: an index into the
/// tuple selects one of them instead of falling back to a boxed application
/// (a tuple `<<{1}, {}>>` of a sequence member type, e.g. Accord's task
/// transaction sets, is the case that matters).
fn unify_empty_sets(parts: &mut [Shape]) {
    let mut widest: Option<Shape> = None;
    for p in parts.iter() {
        let Shape::Set { elem, .. } = p else { continue };
        if elem.cardinality() == Some(0) {
            continue;
        }
        match &widest {
            None => widest = Some(p.clone()),
            Some(w) if w == p => {}
            Some(_) => return,
        }
    }
    let Some(widest) = widest else { return };
    let Shape::Set { witness: ww, .. } = &widest else { return };
    for p in parts.iter_mut() {
        if matches!(p, Shape::Set { elem, witness, .. } if elem.cardinality() == Some(0) && ww.accepts(*witness)) {
            *p = widest.clone();
        }
    }
}

/// Encode a normalized set or compact interval into `Shape::Set` `shape`,
/// preserving exact element witnesses. For a compact `Value::Interval` into an
/// `Enumerated` integer bitset, sets bits directly without allocating a `Vec`.
fn encode_set_words_exact_elems(shape: &Shape, set_val: &Value, out: &mut [u64]) -> Option<()> {
    match set_val {
        Value::Interval(lo, hi) => {
            if let Shape::Set { elem, max_card, witness: tlx_layout::SetWitness::Enumerated } = shape {
                if let Shape::Int { lo: a, hi: b } = **elem {
                    if bitset_universe(elem).is_some() {
                        if hi < lo {
                            return Some(());
                        }
                        let len = (*hi as i128).checked_sub(*lo as i128)?.checked_add(1)?;
                        if len > *max_card as i128 || *lo < a || *hi > b {
                            return None;
                        }
                        let start = u64::try_from((*lo as i128) - (a as i128)).ok()?;
                        let end = u64::try_from((*hi as i128) - (a as i128)).ok()?;
                        for r in start..=end {
                            out[(r / 64) as usize] |= 1u64 << (r % 64);
                        }
                        return Some(());
                    }
                }
            }
            tlx_layout::layout::encode_semantic(shape, set_val, out).ok()
        }
        _ => tlx_layout::layout::encode(shape, set_val, out).ok(),
    }
}

/// Cheap O(1) preflight before calling `v.normalize()` in `const_words`:
/// rejects non-normalizable infinite lazy sets, kind-incompatible targets, and
/// lazy sets whose known cardinality already exceeds a `Shape::Set`'s capacity.
fn const_fits_shape_preflight(v: &Value, shape: &Shape) -> bool {
    let Value::LazySet(ls) = v else { return true };
    if matches!(ls.as_ref(), LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Seq(_) | LazySet::Any) {
        return false;
    }
    if !matches!(shape, Shape::Set { .. } | Shape::Union(_) | Shape::Dyn | Shape::Ref(_)) {
        return false;
    }
    if let Shape::Set { max_card, .. } = shape {
        match size_fact(v) {
            SizeFact::Overflow => return false,
            SizeFact::Known(n) if n > *max_card as i64 => return false,
            _ => {}
        }
    }
    true
}

/// Bounded, normalized view of a constant set with element count `<= max_elems`.
/// Intervals keep their compact `(lo, hi)` bounds without allocating a `Vec`.
#[derive(Debug)]
enum BoundedConstSet<'a> {
    Empty,
    Interval { lo: i64, hi: i64 },
    Elems(Cow<'a, [Value]>),
}

/// Admit constant set `v` if it can be normalized within a bounded work budget,
/// has at most `max_elems` (`<= MAX_CONST_ELEMS`) distinct elements, and (when
/// `max_raw` is given) yields at most `max_raw` raw pre-deduplication elements.
/// Also records the number of elements actually visited by the enumerator into
/// `visited` (`0` for O(1) structural rejections and compact `Set`/`Interval`
/// fast paths).
fn admit_const_set_bounded_with<'a>(
    v: &'a Value,
    max_elems: usize,
    max_raw: Option<usize>,
    visited: &mut usize,
) -> Option<BoundedConstSet<'a>> {
    let max_elems = max_elems.min(MAX_CONST_ELEMS);
    let work_budget = MAX_CONST_ELEMS;
    match v {
        Value::Set(es) => {
            if es.is_empty() {
                return Some(BoundedConstSet::Empty);
            }
            if es.len() > max_elems || max_raw.is_some_and(|cap| es.len() > cap) {
                return None;
            }
            value_payload_weight(v, work_budget)?;
            if v.is_normal() {
                return Some(BoundedConstSet::Elems(Cow::Borrowed(&es[..])));
            }
            let norm = es.iter().map(|e| normalize_admitted_elem(e, work_budget)).collect::<Option<Vec<_>>>()?;
            Some(BoundedConstSet::Elems(Cow::Owned(norm)))
        }
        Value::Interval(lo, hi) => {
            if hi < lo {
                return Some(BoundedConstSet::Empty);
            }
            let len = (*hi as i128).checked_sub(*lo as i128)?.checked_add(1)?;
            if len > max_elems as i128 || max_raw.is_some_and(|cap| len > cap as i128) {
                return None;
            }
            Some(BoundedConstSet::Interval { lo: *lo, hi: *hi })
        }
        Value::LazySet(_) => {
            match size_fact(v) {
                SizeFact::Overflow => return None,
                SizeFact::Known(n) if n > max_elems as i64 || max_raw.is_some_and(|cap| n > cap as i64) => return None,
                SizeFact::Known(_) | SizeFact::Unknown => {}
            }
            const_set_work_bound(v, work_budget)?;
            // Respect TLC's `-maxSetSize` growth limit on materializing lazy sets
            // (reusing `tlx_value::ops::materializes_under_growth_limit`). When a
            // caller supplies `max_raw` (e.g. a Cartesian product bounding raw
            // product appends by `growth_limit() / partner_u`), enforce that cap
            // before discarding factor multiplicity.
            let mut raw_cap = work_budget;
            if materializes_under_growth_limit(v) {
                let growth_cap = usize::try_from(tlx_value::limits::growth_limit().max(0)).unwrap_or(usize::MAX);
                raw_cap = raw_cap.min(growth_cap);
            }
            if let Some(cap) = max_raw {
                raw_cap = raw_cap.min(cap);
            }
            let mut raw = Vec::new();
            let done = with_const_fuel(|| {
                for_each_enumerated(v, &mut |x| {
                    if *visited >= raw_cap {
                        return Ok(false);
                    }
                    *visited += 1;
                    raw.push(x);
                    Ok(true)
                })
            });
            if !matches!(done, Ok(true)) {
                return None;
            }
            let elems = normalize_enumerated(v, raw).ok()?;
            if elems.len() > max_elems {
                return None;
            }
            if elems.is_empty() {
                return Some(BoundedConstSet::Empty);
            }
            let elems = if elems.iter().all(Value::is_normal) {
                elems
            } else {
                elems.iter().map(|e| normalize_admitted_elem(e, work_budget)).collect::<Option<Vec<_>>>()?
            };
            Some(BoundedConstSet::Elems(Cow::Owned(elems)))
        }
        _ => None,
    }
}

/// Structural upper bound on enumerating a constant set without materializing it:
/// - `max_count`: upper bound on raw elements yielded by enumeration;
/// - `elem_weight`: upper bound on payload slots (`Value` leaves) in one yielded element;
/// - `total_work`: conservative upper bound on aggregate allocated/visited payload slots
///   across setup and output (`<= budget`).
#[derive(Clone, Copy, Debug)]
struct WorkBound {
    max_count: usize,
    elem_weight: usize,
    total_work: usize,
}

/// Conservative upper bound on the aggregate payload work for enumerating `v`
/// (up to `budget`), computed structurally without materializing any set.
fn const_set_work_bound(v: &Value, budget: usize) -> Option<WorkBound> {
    const_set_work_bound_at(v, budget, 0)
}

fn slice_work_bound(es: &[Value], budget: usize, depth: usize) -> Option<WorkBound> {
    if es.len() > budget {
        return None;
    }
    let mut sum_weight = 0usize;
    let mut max_elem_weight = 1usize;
    for e in es {
        let w = value_payload_weight_at(e, budget.checked_sub(sum_weight)?, depth + 1)?;
        sum_weight = sum_weight.checked_add(w)?;
        max_elem_weight = max_elem_weight.max(w);
    }
    Some(WorkBound { max_count: es.len(), elem_weight: max_elem_weight, total_work: sum_weight })
}

fn product_work_bound<'a>(comps: impl Iterator<Item = &'a Value>, budget: usize, depth: usize) -> Option<WorkBound> {
    let mut setup = 0usize;
    let mut prod = 1usize;
    let mut elem_weight = 0usize;
    for s in comps {
        let c = const_set_work_bound_at(s, budget.checked_sub(setup)?, depth + 1)?;
        setup = setup.checked_add(c.total_work)?;
        prod = prod.checked_mul(c.max_count)?;
        elem_weight = elem_weight.checked_add(c.elem_weight)?;
        if prod > budget {
            return None;
        }
    }
    let elem_weight = elem_weight.max(1);
    let payload = prod.checked_mul(elem_weight)?;
    let total_work = setup.checked_add(payload)?;
    (total_work <= budget).then_some(WorkBound { max_count: prod, elem_weight, total_work })
}

fn const_set_work_bound_at(v: &Value, budget: usize, depth: usize) -> Option<WorkBound> {
    if depth > 16 {
        return None;
    }
    match v {
        Value::Set(es) => slice_work_bound(es, budget, depth),
        Value::Interval(lo, hi) => {
            if hi < lo {
                return Some(WorkBound { max_count: 0, elem_weight: 1, total_work: 0 });
            }
            let len = (*hi as i128).checked_sub(*lo as i128)?.checked_add(1)?;
            let n = usize::try_from(len).ok().filter(|&n| n <= budget)?;
            Some(WorkBound { max_count: n, elem_weight: 1, total_work: n })
        }
        Value::LazySet(ls) => match ls.as_ref() {
            LazySet::Enum(es) => slice_work_bound(es, budget, depth),
            LazySet::Subset(base) => {
                let b = const_set_work_bound_at(base, budget, depth + 1)?;
                if b.max_count >= 31 {
                    return None;
                }
                let card = 1usize.checked_shl(b.max_count as u32)?;
                if card > budget {
                    return None;
                }
                let total_inner = if b.max_count == 0 { 1 } else { b.max_count.checked_mul(1usize << (b.max_count - 1))? };
                let payload = total_inner.checked_mul(b.elem_weight)?.max(card);
                let total_work = b.total_work.checked_add(payload)?;
                if total_work > budget {
                    return None;
                }
                let elem_weight = b.max_count.checked_mul(b.elem_weight)?.max(1);
                Some(WorkBound { max_count: card, elem_weight, total_work })
            }
            LazySet::KSubset(k, base) => {
                if *k < 0 {
                    return Some(WorkBound { max_count: 0, elem_weight: 1, total_work: 0 });
                }
                let b = const_set_work_bound_at(base, budget, depth + 1)?;
                if *k == 0 {
                    let total_work = b.total_work.checked_add(1)?;
                    return (total_work <= budget).then_some(WorkBound { max_count: 1, elem_weight: 1, total_work });
                }
                let k_usize = usize::try_from(*k).ok()?;
                if k_usize > b.max_count {
                    return Some(WorkBound { max_count: 0, elem_weight: 1, total_work: b.total_work });
                }
                let card = match size_if_known(v).and_then(|n| usize::try_from(n).ok()) {
                    Some(n) if n <= budget => n,
                    Some(_) => return None,
                    None => binomial_bounded(b.max_count, k_usize, budget)?,
                };
                let elem_weight = k_usize.checked_mul(b.elem_weight)?;
                let payload = card.checked_mul(elem_weight)?;
                let total_work = b.total_work.checked_add(payload)?;
                (total_work <= budget).then_some(WorkBound { max_count: card, elem_weight, total_work })
            }
            LazySet::Product(ss) => product_work_bound(ss.iter(), budget, depth),
            LazySet::RecordSet(fs) => product_work_bound(fs.iter().map(|(_, s)| s), budget, depth),
            LazySet::FcnSet(dom, cod) => {
                let d = const_set_work_bound_at(dom, budget.min(MAX_FIT_SCALARS), depth + 1)?;
                let c = const_set_work_bound_at(cod, budget.checked_sub(d.total_work)?, depth + 1)?;
                let card = checked_pow_bounded(c.max_count, d.max_count, budget)?;
                let entry_weight = d.elem_weight.checked_add(c.elem_weight)?;
                let elem_weight = d.max_count.checked_mul(entry_weight)?.max(1);
                let payload = card.checked_mul(elem_weight)?;
                let setup = d.total_work.checked_add(c.total_work)?;
                let total_work = setup.checked_add(payload)?;
                (total_work <= budget).then_some(WorkBound { max_count: card, elem_weight, total_work })
            }
            LazySet::Cup(a, b) => {
                let wa = const_set_work_bound_at(a, budget, depth + 1)?;
                let wb = const_set_work_bound_at(b, budget.checked_sub(wa.total_work)?, depth + 1)?;
                let max_count = wa.max_count.checked_add(wb.max_count)?;
                let total_work = wa.total_work.checked_add(wb.total_work)?;
                (max_count <= budget && total_work <= budget).then_some(WorkBound {
                    max_count,
                    elem_weight: wa.elem_weight.max(wb.elem_weight),
                    total_work,
                })
            }
            LazySet::Cap(a, b) | LazySet::Diff(a, b) => {
                let wa = const_set_work_bound_at(a, budget, depth + 1)?;
                let wb = cheap_member_rhs_bound(b, budget.checked_sub(wa.total_work)?, depth + 1)?;
                let total_work = wa.total_work.checked_add(wb)?;
                (total_work <= budget).then_some(WorkBound { max_count: wa.max_count, elem_weight: wa.elem_weight, total_work })
            }
            LazySet::Union(outer) => union_work_bound(outer, budget, depth + 1),
            LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Seq(_) | LazySet::Any | LazySet::Custom(_) => None,
        },
        _ => None,
    }
}

fn cheap_member_rhs_bound(v: &Value, budget: usize, depth: usize) -> Option<usize> {
    match v {
        Value::Set(_) | Value::Interval(..) => Some(0),
        Value::LazySet(ls) if matches!(ls.as_ref(), LazySet::Nat | LazySet::Int | LazySet::StringSet) => Some(0),
        _ => const_set_work_bound_at(v, budget, depth).map(|w| w.total_work),
    }
}

fn union_slice_work_bound(es: &[Value], budget: usize, depth: usize) -> Option<WorkBound> {
    if es.len() > budget {
        return None;
    }
    let mut max_count = 0usize;
    let mut total_work = 0usize;
    let mut elem_weight = 1usize;
    for e in es {
        let w = const_set_work_bound_at(e, budget.checked_sub(total_work)?, depth + 1)?;
        max_count = max_count.checked_add(w.max_count)?;
        total_work = total_work.checked_add(w.total_work)?;
        elem_weight = elem_weight.max(w.elem_weight);
        if max_count > budget || total_work > budget {
            return None;
        }
    }
    Some(WorkBound { max_count, elem_weight, total_work })
}

fn union_work_bound(outer: &Value, budget: usize, depth: usize) -> Option<WorkBound> {
    if depth > 16 {
        return None;
    }
    match outer {
        Value::Set(es) => union_slice_work_bound(es, budget, depth),
        Value::LazySet(ls) => match ls.as_ref() {
            LazySet::Enum(es) => union_slice_work_bound(es, budget, depth),
            LazySet::Subset(base) => {
                let b = const_set_work_bound_at(base, budget, depth + 1)?;
                if b.max_count >= 31 {
                    return None;
                }
                let total_yielded = if b.max_count == 0 { 0 } else { b.max_count.checked_mul(1usize << (b.max_count - 1))? };
                if total_yielded > budget {
                    return None;
                }
                let payload = total_yielded.checked_mul(b.elem_weight)?;
                let total_work = b.total_work.checked_add(payload)?;
                (total_work <= budget).then_some(WorkBound { max_count: total_yielded, elem_weight: b.elem_weight, total_work })
            }
            LazySet::Cup(a, b) => {
                let wa = union_work_bound(a, budget, depth + 1)?;
                let wb = union_work_bound(b, budget.checked_sub(wa.total_work)?, depth + 1)?;
                let max_count = wa.max_count.checked_add(wb.max_count)?;
                let total_work = wa.total_work.checked_add(wb.total_work)?;
                (max_count <= budget && total_work <= budget).then_some(WorkBound {
                    max_count,
                    elem_weight: wa.elem_weight.max(wb.elem_weight),
                    total_work,
                })
            }
            _ => None,
        },
        _ => None,
    }
}

/// Bounded recursive payload weight (number of leaf `Value` slots) of an
/// already-constructed constant value; returns `None` if it exceeds `budget`
/// or contains a `LazyFcn` or non-reducible `LazySet`.
fn value_payload_weight(v: &Value, budget: usize) -> Option<usize> {
    value_payload_weight_at(v, budget, 0)
}

fn value_payload_weight_at(v: &Value, budget: usize, depth: usize) -> Option<usize> {
    if budget == 0 || depth > 16 {
        return None;
    }
    if let Some(total) = v.try_fold_container_budget(budget, 0, |c, rem| value_payload_weight_at(c, rem, depth + 1))? {
        return Some(total);
    }
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_) => Some(1),
        Value::Interval(lo, hi) => {
            if hi < lo {
                return Some(1);
            }
            let len = (*hi as i128).checked_sub(*lo as i128)?.checked_add(1)?;
            usize::try_from(len).ok().filter(|&n| n <= budget)
        }
        Value::LazySet(ls) => match ls.as_ref() {
            LazySet::Enum(es) => {
                if es.is_empty() {
                    return Some(1);
                }
                fold_budget_slice(es, budget, 0, |e, rem| value_payload_weight_at(e, rem, depth + 1))
            }
            _ => None,
        },
        Value::LazyFcn(_) => None,
        Value::Set(_) | Value::Tuple(_) | Value::Record(_) | Value::Fcn(..) => unreachable!("handled by try_fold_container_budget"),
    }
}

/// Normalize an admitted constant element by checking bounded enum-only
/// payload eligibility (`value_payload_weight`) before delegating directly to
/// `Value::normalize` (preserving `tlx-value`'s exact normalization order).
fn normalize_admitted_elem(v: &Value, budget: usize) -> Option<Value> {
    if v.is_normal() {
        return Some(v.clone());
    }
    value_payload_weight(v, budget)?;
    tlx_value::fuel::with_fuel(tlx_eval::Interp::CONST_FOLD_EVAL_FUEL, || v.normalize()).ok()
}

/// Least and greatest of `vals` if they are all integers (and not empty).
pub(super) fn int_bounds<'a>(vals: impl IntoIterator<Item = &'a Value>) -> Option<(i64, i64)> {
    let mut lo = i64::MAX;
    let mut hi = i64::MIN;
    let mut any = false;
    for v in vals {
        let Value::Int(n) = *v else { return None };
        lo = lo.min(n);
        hi = hi.max(n);
        any = true;
    }
    any.then_some((lo, hi))
}

/// Prefer an already-interned `Shape::Int` covering `lo..=hi`, otherwise
/// construct `Shape::Int { lo, hi }`.
pub(super) fn covering_int_shape(typing: &Typing, lo: i64, hi: i64) -> Shape {
    (0..typing.num_shapes() as ShapeId)
        .map(|sid| typing.shape(sid))
        .find(|s| matches!(s, Shape::Int { lo: a, hi: b } if *a <= lo && hi <= *b))
        .cloned()
        .unwrap_or(Shape::Int { lo, hi })
}

/// Whether every value in `vals` is a `Value::Record` with the exact same field
/// names in the exact same order as `first`.
pub(super) fn records_share_fields(vals: &[&Value], first: &[(Sym, Value)]) -> bool {
    vals.iter().all(|v| matches!(v, Value::Record(fs) if fs.len() == first.len() && fs.iter().zip(first.iter()).all(|(a, b)| a.0 == b.0)))
}

/// Shared borrowed-column record shape fitter for `consts::fit_shape` and
/// `templates::fit_shape_bounded` (`CODE-08`). Caller must verify
/// `records_share_fields(vals, first)`.
pub(super) fn fit_record_columns<'a, F>(vals: &[&'a Value], first: &[(Sym, Value)], mut fit_col: F) -> Option<Shape>
where
    F: FnMut(&[&'a Value]) -> Option<Shape>,
{
    let mut fields = Vec::with_capacity(first.len());
    let mut col: Vec<&'a Value> = Vec::with_capacity(vals.len());
    for (i, (name, _)) in first.iter().enumerate() {
        col.clear();
        for v in vals {
            let Value::Record(fs) = *v else { return None };
            col.push(&fs[i].1);
        }
        fields.push((*name, fit_col(&col)?));
    }
    Some(Shape::Record(fields.into()))
}

/// Shared borrowed-column tuple shape fitter for `consts::fit_shape` and
/// `templates::fit_shape_bounded` (`CODE-08`).
pub(super) fn fit_tuple_columns<'a, F>(vals: &[&'a Value], max_len: Option<usize>, mut fit_col: F) -> Option<Vec<Shape>>
where
    F: FnMut(&[&'a Value]) -> Option<Shape>,
{
    let Value::Tuple(first) = *vals.first()? else { return None };
    let len = first.len();
    if max_len.is_some_and(|cap| len > cap) || !vals.iter().all(|v| matches!(v, Value::Tuple(es) if es.len() == len)) {
        return None;
    }
    let mut parts = Vec::with_capacity(len);
    let mut col: Vec<&'a Value> = Vec::with_capacity(vals.len());
    for i in 0..len {
        col.clear();
        for v in vals {
            let Value::Tuple(es) = *v else { return None };
            col.push(&es[i]);
        }
        parts.push(fit_col(&col)?);
    }
    Some(parts)
}

/// Shared borrowed-value fixed-domain function shape fitter for
/// `consts::fit_shape` and `templates::fit_shape_bounded` (`CODE-08`).
/// Non-inert keys (such as a `LazyFcn` stored via `k :> v`) are rejected
/// before entering `Shape::Fcn::dom` or `exact_eq`.
pub(super) fn fit_fixed_fcn<'a, F>(
    vals: &[&'a Value],
    max_dom: Option<usize>,
    join_witness: bool,
    mut work_budget: Option<&mut usize>,
    mut fit_range: F,
) -> Option<Shape>
where
    F: FnMut(&[&'a Value], Option<&mut usize>) -> Option<Shape>,
{
    let Value::Fcn(first, dom_kind) = *vals.first()? else { return None };
    if max_dom.is_some_and(|cap| first.len() > cap) {
        return None;
    }
    let dom: Vec<Value> = first.iter().map(|(k, _)| k.clone()).collect();
    if !tlx_layout::shape::fcn_dom_inert(&dom) {
        return None;
    }
    let mut witness = tlx_layout::FcnWitness::from_dom(*dom_kind);
    let mut range: Vec<&'a Value> = Vec::new();
    for v in vals {
        let Value::Fcn(ps, dk) = *v else { return None };
        let w = tlx_layout::FcnWitness::from_dom(*dk);
        if (!join_witness && w != witness)
            || ps.len() != dom.len()
            || ps.iter().zip(&dom).any(|((k, _), d)| !tlx_value::order::self_comparison_is_inert(k) || !k.exact_eq(d))
        {
            return None;
        }
        if let Some(budget) = work_budget.as_deref_mut() {
            if ps.len() > *budget {
                return None;
            }
            *budget -= ps.len();
        }
        witness = witness.join(w);
        range.extend(ps.iter().map(|(_, x)| x));
    }
    let range_shape = fit_range(&range, work_budget)?;
    Some(Shape::Fcn { dom: dom.into(), range: Box::new(range_shape), witness, key_variants: Arc::from([]) })
}

/// `enumerate(v)` if it yields at most `MAX_LISTED_ELEMS` elements (an
/// error if it fails), else `None`. Collected as `v` is enumerated: a large
/// set filter over a set that is not enumerated (`{c \in [a: S, b: T] : P}`)
/// is not materialized just to be rejected.
///
/// A set over the `-maxSetSize` bound is never listed either: whether such a
/// set may be materialized depends on the expression around it (TLC streams
/// `x' \in S` but fails on a quantifier over the same set), so the
/// expression stays in the interpreter, which decides it at run time.
fn enumerate_listed(v: &Value) -> Option<tlx_value::Result<Vec<Value>>> {
    let cap = i64::try_from(MAX_LISTED_ELEMS).unwrap_or(i64::MAX).min(tlx_value::limits::growth_limit());
    let cap = usize::try_from(cap).unwrap_or(usize::MAX);
    let mut out = Vec::new();
    let mut fuel_aborted = false;
    let r = with_const_fuel(|| {
        let res = for_each_enumerated(v, &mut |x| {
            if out.len() == cap {
                return Ok(false);
            }
            out.push(x);
            Ok(true)
        });
        if res.is_err() && tlx_value::fuel::is_exhausted() {
            fuel_aborted = true;
        }
        res
    });
    if fuel_aborted {
        return None;
    }
    match r {
        Ok(true) => Some(Ok(out)),
        Ok(false) => None,
        Err(e) => Some(Err(e)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_admission_rejects_huge_intervals_and_lazy_sets_without_visiting() {
        // Huge compact intervals reject in O(1) with 0 visited elements.
        for huge in [Value::Interval(1, 1_000_000_000), Value::Interval(i64::MIN, i64::MAX), Value::Interval(0, 4096)] {
            let mut visited = 0;
            let got = admit_const_set_bounded_with(&huge, MAX_CONST_ELEMS, None, &mut visited);
            assert!(got.is_none(), "huge interval {huge} must be rejected");
            assert_eq!(visited, 0, "huge interval {huge} must not visit elements");
        }

        // Compact interval rejected against a tight partner universe budget (`4096 / 100 = 40`).
        let mut visited = 0;
        assert!(admit_const_set_bounded_with(&Value::Interval(1, 50), 40, None, &mut visited).is_none());
        assert_eq!(visited, 0);

        // Positive small compact interval stays compact (`Interval`, not copied to a `Vec`).
        let mut visited = 0;
        let small_iv = Value::Interval(1, 3);
        let got = admit_const_set_bounded_with(&small_iv, 40, None, &mut visited);
        assert!(matches!(got, Some(BoundedConstSet::Interval { lo: 1, hi: 3 })));
        assert_eq!(visited, 0);

        // Empty compact interval and empty set admit as `Empty` with 0 visits.
        let mut visited = 0;
        assert!(matches!(admit_const_set_bounded_with(&Value::Interval(5, 2), 40, None, &mut visited), Some(BoundedConstSet::Empty)));
        assert_eq!(visited, 0);
        assert!(matches!(admit_const_set_bounded_with(&Value::Set(Arc::from([])), 40, None, &mut visited), Some(BoundedConstSet::Empty)));
        assert_eq!(visited, 0);

        // Large and overflowing lazy powersets reject in O(1) with 0 visits.
        for big_powerset in [
            Value::LazySet(Arc::new(LazySet::Subset(Value::Interval(1, 20)))),
            Value::LazySet(Arc::new(LazySet::Subset(Value::Interval(1, 40)))),
            Value::LazySet(Arc::new(LazySet::Subset(Value::Interval(1, 6)))),
        ] {
            let mut visited = 0;
            assert!(admit_const_set_bounded_with(&big_powerset, 40, None, &mut visited).is_none());
            assert_eq!(visited, 0);
        }

        // Large Diff/Cap/FcnSet/invalid Product reject in O(1) with 0 visits.
        let huge_iv = Value::Interval(1, 10_000_000);
        let singleton_one = Value::Set(Arc::from([Value::Int(1)]));
        let empty = Value::Set(Arc::from([]));
        for unbounded in [
            Value::LazySet(Arc::new(LazySet::Diff(huge_iv.clone(), huge_iv.clone()))),
            Value::LazySet(Arc::new(LazySet::Cap(huge_iv.clone(), singleton_one.clone()))),
            Value::LazySet(Arc::new(LazySet::FcnSet(huge_iv.clone(), singleton_one.clone()))),
            Value::LazySet(Arc::new(LazySet::Product(vec![Value::Int(1), empty.clone()]))),
            Value::LazySet(Arc::new(LazySet::Nat)),
        ] {
            let mut visited = 0;
            assert!(admit_const_set_bounded_with(&unbounded, MAX_CONST_ELEMS, None, &mut visited).is_none());
            assert_eq!(visited, 0);
        }

        // Small LHS intersected with huge RHS interval is bounded and visits only LHS.
        let small_cap = Value::LazySet(Arc::new(LazySet::Cap(Value::Set(Arc::from([Value::Int(1), Value::Int(2)])), huge_iv)));
        let mut visited = 0;
        let got = admit_const_set_bounded_with(&small_cap, 4, None, &mut visited);
        assert!(matches!(got, Some(BoundedConstSet::Elems(ref es)) if es.len() == 2));
        assert_eq!(visited, 2);

        // Overlapping lazy union `(SUBSET {1}) \cup (SUBSET {1})`:
        // rejected under ActionIter by `const_preserves_lazy`, admitted under SetExt
        // with bounded enumeration (4 visits -> 2 deduplicated elements), and rejected
        // when `max_raw = Some(3)` caps raw pre-dedup elements.
        let sub1 = Value::LazySet(Arc::new(LazySet::Subset(singleton_one)));
        let overlap = Value::LazySet(Arc::new(LazySet::Cup(sub1.clone(), sub1)));
        assert!(!typed::const_preserves_lazy(&overlap, expr::SetMode::ActionIter));
        assert!(typed::const_preserves_lazy(&overlap, expr::SetMode::SetExt));
        let mut visited = 0;
        let got = admit_const_set_bounded_with(&overlap, 2, None, &mut visited);
        assert!(matches!(got, Some(BoundedConstSet::Elems(ref es)) if es.len() == 2));
        assert_eq!(visited, 4);

        let mut visited = 0;
        assert!(admit_const_set_bounded_with(&overlap, 2, Some(3), &mut visited).is_none());
        assert_eq!(visited, 3);
    }

    #[test]
    fn bounded_admission_charges_aggregate_payload_work_for_ksubset_and_containers() {
        // `kSubset(127, 1..128)` has 128 subsets of size 127 (16,256 inner values > 4,096)
        // and `kSubset(4095, 1..4096)` has 4,096 subsets of size 4,095 (16.7M inner values).
        // Both must be rejected structurally with 0 visits before any allocation.
        for (k, hi) in [(127, 128), (4095, 4096)] {
            let ks = Value::LazySet(Arc::new(LazySet::KSubset(k, Value::Interval(1, hi))));
            let mut visited = 0;
            assert!(
                admit_const_set_bounded_with(&ks, MAX_CONST_ELEMS, None, &mut visited).is_none(),
                "kSubset({k}, 1..{hi}) must exceed payload budget"
            );
            assert_eq!(visited, 0, "kSubset({k}, 1..{hi}) must reject without enumerating");
        }

        // Small `kSubset(2, 1..5)` (10 subsets * 2 = 20 inner values) is admitted cleanly.
        let small_ks = Value::LazySet(Arc::new(LazySet::KSubset(2, Value::Interval(1, 5))));
        let mut visited = 0;
        let got = admit_const_set_bounded_with(&small_ks, MAX_CONST_ELEMS, None, &mut visited);
        assert!(matches!(got, Some(BoundedConstSet::Elems(ref es)) if es.len() == 10));
        assert_eq!(visited, 10);

        // Large payload containers (`SUBSET (1..10)` = 5,120 inner values,
        // `[1..12 -> {0, 1}]` = 4,096 * 24 entries, `(1..64) \X (1..64)` = 4,096 * 2 slots,
        // and a set of large intervals) must also reject structurally with 0 visits.
        let bin = Value::Set(Arc::from([Value::Int(0), Value::Int(1)]));
        for heavy in [
            Value::LazySet(Arc::new(LazySet::Subset(Value::Interval(1, 10)))),
            Value::LazySet(Arc::new(LazySet::FcnSet(Value::Interval(1, 12), bin))),
            Value::LazySet(Arc::new(LazySet::Product(vec![Value::Interval(1, 64), Value::Interval(1, 64)]))),
            Value::Set(Arc::from([Value::Interval(1, 2500), Value::Interval(2, 2501)])),
        ] {
            let mut visited = 0;
            assert!(admit_const_set_bounded_with(&heavy, MAX_CONST_ELEMS, None, &mut visited).is_none());
            assert_eq!(visited, 0);
        }
    }

    #[test]
    fn bounded_value_normalization_handles_enum_and_refuses_non_reducible() {
        let deferred_enum = Value::LazySet(Arc::new(LazySet::Enum(vec![Value::Int(2), Value::Int(1), Value::Int(2)])));
        let norm = normalize_admitted_elem(&deferred_enum, 16).expect("small deferred enum");
        assert_eq!(norm, Value::Set(Arc::from([Value::Int(1), Value::Int(2)])));

        let lazy_sub = Value::LazySet(Arc::new(LazySet::Subset(Value::Set(Arc::from([Value::Int(1)])))));
        assert!(normalize_admitted_elem(&lazy_sub, 16).is_none());
    }
}

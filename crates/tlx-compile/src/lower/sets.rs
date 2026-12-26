//! Encoded sets. A set shape is encoded as a bitset over its element
//! universe when the universe is small (`bitset_universe`), else as a
//! sorted array prefixed by its length. Bitset ranks are computed for
//! scalar elements and flat products of scalars (`flat_radices`); other
//! composite elements of bitsets are not handled here.
//!
//! Iteration (`typed_iter`) yields encoded elements only when the encoded
//! order is TLC's enumeration order, unless the result cannot depend on the
//! order (`pure`).

mod dotdot;
mod lazy;
mod rank;
mod times;
mod witness;

use tlx_layout::layout::bitset_universe;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H};

pub(super) use lazy::{const_preserves_lazy, has_non_reducible_lazy_set, EAGER_DEPTH};
pub(super) use rank::is_composite_bitset_elem;
pub(crate) use rank::{flat_radices, interval_ranked_set, interval_unrank_table, rankable, union_radices, word_ranked_set};

use super::*;

/// The largest sorted-array union shape `typed_union` widens to.
const MAX_UNION_CARD: usize = 256;

/// Iteration-order policy for [`Lowerer::typed_iter_policy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum OrderPolicy {
    /// Preserve TLC's normalized element order (required whenever iteration
    /// order can affect short-circuiting errors, first-error choice, volatile
    /// side effects, or `-tlc` string-creation order).
    TlcOrder,
    /// Element order is unobservable: the per-element body is proven total,
    /// non-volatile, and string-creation-free, and the aggregate result is
    /// order-independent.
    OrderInsensitive,
}

/// Selected iteration source together with its element type and whether the
/// chosen source already yields elements in exact TLC order.
pub(super) struct IterSource {
    pub(super) expr: Expr,
    pub(super) ty: Ty,
    pub(super) in_tlc_order: bool,
}

/// Whether `e` was coerced natively without falling back to a boxed/encoded
/// runtime `Convert` node (scalar `Ty::Int`/`Ty::Bool` conversions remain native).
pub(super) fn is_native_coercion(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Convert(inner) => matches!(inner.ty, Ty::Int | Ty::Bool),
        ExprKind::Let { body, .. } => is_native_coercion(body),
        _ => true,
    }
}

impl Lowerer<'_> {
    /// `s \subseteq t`, also membership in an already lowered powerset.
    /// Only total comparable element universes may bypass boxed membership.
    pub(super) fn native_bit_subset(&mut self, s: &Expr, t: &Expr) -> Option<Expr> {
        let (Some(a), Some(b)) = (self.set_elem_shape(s), self.set_elem_shape(t)) else {
            return None;
        };
        if !typed::shapes_comparable(&a, &b) {
            return None;
        }
        let s = self.strip_set_witness(s.clone());
        let t = self.strip_set_witness(t.clone());
        let (s, t, sid) = self.same_bitsets(&s, &t, true, true).or_else(|| self.converted_bitsets(&s, &t, false))?;
        let outside = Expr::new(Ty::Enc(sid), ExprKind::BitSetOp(SetOp::Diff, s, t));
        Some(eq(outside, self.zero_enc(sid)))
    }

    /// Element shape of an encoded set or constant set/interval expression.
    pub(super) fn set_elem_shape(&self, x: &Expr) -> Option<Shape> {
        if let Some(Shape::Set { elem, .. }) = self.shape_of(x.ty) {
            return Some((**elem).clone());
        }
        match &*x.kind {
            ExprKind::Const(v @ Value::Set(_)) => match Shape::of(v) {
                Shape::Set { elem, .. } => Some(*elem),
                _ => None,
            },
            ExprKind::Const(Value::Interval(lo, hi)) => Some(if hi < lo { Shape::Never } else { Shape::Int { lo: *lo, hi: *hi } }),
            _ => None,
        }
    }

    pub(super) fn is_bitset(&self, t: Ty) -> bool {
        matches!(
            self.shape_of(t),
            Some(Shape::Set { elem, witness, .. }) if *witness != tlx_layout::SetWitness::Dynamic && bitset_universe(elem).is_some()
        )
    }

    /// Element shape id, element words and max cardinality of a sorted-array set.
    pub(super) fn sorted_elem(&mut self, t: Ty) -> Option<(ShapeId, u32, u32)> {
        let Some(Shape::Set { elem, max_card, witness }) = self.shape_of(t).cloned() else { return None };
        if witness == tlx_layout::SetWitness::Dynamic || bitset_universe(&elem).is_some() || elem.has_dynamic_witness() {
            return None;
        }
        let esid = self.sid(&elem);
        let ew = self.words_of(&elem);
        Some((esid, ew, max_card as u32))
    }

    /// `x` (a bitset) as a bitset of shape `sid` over the same element
    /// universe and witness: the same words (bitset encodings do not depend on
    /// the maximum cardinality).
    pub(super) fn bitset_retype(&self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        let (Some(Shape::Set { elem: a, witness: wa, .. }), Some(Shape::Set { elem: b, witness: wb, .. })) =
            (self.shape_of(x.ty), self.shape_of(Ty::Enc(sid)))
        else {
            return None;
        };
        if a != b || wa != wb || !self.is_bitset(x.ty) || !self.is_bitset(Ty::Enc(sid)) {
            return None;
        }
        Some(Expr::new(Ty::Enc(sid), ExprKind::Slice { base: x.clone(), loc: FieldLoc::Words(0) }))
    }

    /// `x`, a bitset that may hold up to `bound` elements (None: any number),
    /// checked against the maximal cardinality of its set shape. A bitset
    /// can represent any subset of its universe, but one with more elements
    /// than the shape admits is not an encoding of the shape: re-encoding it
    /// (in a widened layout, through the layout functions) fails, and so
    /// would the encoding of the same value by the interpreter. As for
    /// sorted arrays (`SortedInsert`, `SortedOp`), such a value is a
    /// runtime layout miss: the evaluation falls back to the interpreter,
    /// whose state encoding reports it.
    ///
    /// Only for the shapes of the state and materialized definitions: the
    /// maximal cardinality of other shapes (of intermediate values, e.g. the
    /// parameter of a compiled function inferred from a call with a
    /// singleton) matters to no encoding, compiled code ranks a set element
    /// only when its shape admits every subset (`bit_rank`), and the
    /// interpreter never encodes such a value, so a failed check would make
    /// every evaluation that exceeds it fall back to the interpreter without
    /// a layout miss that widens the shape (TLCSailfish1 ran 10x slower).
    pub(super) fn card_checked(&mut self, x: Expr, bound: Option<u64>) -> Expr {
        let Ty::Enc(sid) = x.ty else { return x };
        if !self.typing.in_layout(sid) {
            return x;
        }
        let Some(Shape::Set { elem, max_card, .. }) = self.shape_of(x.ty).cloned() else { return x };
        let Some(n) = bitset_universe(&elem) else { return x };
        if max_card as u64 >= n.min(bound.unwrap_or(u64::MAX)) {
            return x;
        }
        let ty = x.ty;
        let (xs, bind) = self.share(x);
        let card_src = self.strip_set_witness(xs.clone());
        let card = Expr::new(Ty::Int, ExprKind::BitCard(card_src));
        let fits = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, card, int_lit(max_card as i64)));
        let fail = Expr::new(ty, ExprKind::Fail("set larger than the layout allows".into()));
        let_in(bind, Expr::new(ty, ExprKind::If(fits, xs, fail)))
    }

    /// Wrap a native set construction in TLC's `-maxSetSize` check. The
    /// interpreter materializes the set, so a result over the bound is
    /// "too many elements" there; an encoded set is never materialized, so
    /// the check is emitted for the layout: only a capacity wider than the
    /// bound can hold such a set, and a default run (bound 10^6) emits
    /// nothing.
    pub(super) fn within_set_bound(&mut self, x: Expr) -> Expr {
        let Ty::Enc(sid) = x.ty else { return x };
        let Some(Shape::Set { elem, max_card, .. }) = self.shape_of(x.ty).cloned() else { return x };
        let limit = tlx_value::limits::growth_limit();
        if max_card as i64 <= limit {
            return x;
        }
        // (Decided before `share`: returning a shared temporary without its
        // `let` binding is an IR verifier error.)
        let bitset = bitset_universe(&elem).is_some();
        if !bitset && !self.typing.in_layout(sid) {
            return x;
        }
        let (xs, bind) = self.share(x);
        let card = if bitset {
            let card_src = self.strip_set_witness(xs.clone());
            Expr::new(Ty::Int, ExprKind::BitCard(card_src))
        } else {
            self.int_word(xs.clone(), 0, max_card as i64)
        };
        let fits = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, card, int_lit(limit)));
        let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail(tlx_value::limits::too_many_elements().into_message().into()));
        let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(fits, xs, fail)))
    }

    /// The maximal number of elements of a bitset of the type `t`.
    pub(super) fn bitset_bound(&self, t: Ty) -> Option<u64> {
        match self.shape_of(t) {
            Some(Shape::Set { elem, max_card, .. }) => Some(bitset_universe(elem)?.min(*max_card as u64)),
            _ => None,
        }
    }

    /// Both operands as bitsets of the same shape (encoding a constant one).
    /// `left_semantic` / `right_semantic` allow semantic encoding only when the
    /// corresponding constant operand's elements cannot appear in the result
    /// (e.g. `s \subseteq t` for both sides, or the right operand of `\cap`/`\`).
    pub(super) fn same_bitsets(&self, a: &Expr, b: &Expr, left_semantic: bool, right_semantic: bool) -> Option<(Expr, Expr, ShapeId)> {
        let enc_const = |v: &Value, sid: ShapeId, semantic: bool| {
            if semantic {
                self.const_words_semantic(v, sid)
            } else {
                self.const_set_words_exact_elems(v, sid)
            }
        };
        match (a.ty, b.ty) {
            (Ty::Enc(x), Ty::Enc(y)) if x == y && self.is_bitset(a.ty) => Some((a.clone(), b.clone(), x)),
            (Ty::Enc(x), Ty::Enc(_)) if self.is_bitset(a.ty) => Some((a.clone(), self.bitset_retype(b, x)?, x)),
            (Ty::Enc(x), _) if self.is_bitset(a.ty) => {
                let ExprKind::Const(v) = &*b.kind else { return None };
                Some((a.clone(), enc_const(v, x, right_semantic)?, x))
            }
            (_, Ty::Enc(y)) if self.is_bitset(b.ty) => {
                let ExprKind::Const(v) = &*a.kind else { return None };
                Some((enc_const(v, y, left_semantic)?, b.clone(), y))
            }
            _ => None,
        }
    }

    /// `s /= {}` for an encoded set.
    pub(super) fn nonempty(&mut self, s: Expr) -> Option<Expr> {
        if let Some(m) = self.peel_sorted_map_domain(&s) {
            if let Some((_, _, max_card, _, _)) = self.sorted_map_info(m.ty) {
                let card = self.int_word(m, 0, max_card as i64);
                return Some(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, card, int_lit(0))));
            }
        }
        let s = self.strip_set_witness(s);
        let Some(Shape::Set { elem, max_card, .. }) = self.shape_of(s.ty).cloned() else { return None };
        let card = if bitset_universe(&elem).is_some() {
            Expr::new(Ty::Int, ExprKind::BitCard(s))
        } else {
            // Sorted-array sets start with their length.
            self.int_word(s, 0, max_card as i64)
        };
        Some(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, card, int_lit(0))))
    }

    /// How to iterate over `set`: an encoded set (or a constant set that can
    /// be encoded) yields encoded elements when the encoded order is TLC's
    /// order; otherwise elements are boxed values.
    pub(super) fn typed_iter(&mut self, set: Expr) -> (Expr, Ty) {
        let s = self.typed_iter_policy(set, OrderPolicy::TlcOrder);
        (s.expr, s.ty)
    }

    /// `pure`: the iteration result does not depend on the order (caller has
    /// proven totality, non-volatility, and string-creation freedom), so sets
    /// may be iterated in raw encoded order.
    pub(super) fn typed_iter_in(&mut self, set: Expr, pure: bool) -> (Expr, Ty) {
        let s = self.typed_iter_policy(set, if pure { OrderPolicy::OrderInsensitive } else { OrderPolicy::TlcOrder });
        (s.expr, s.ty)
    }

    /// Select an iteration source under `policy`, reporting whether the chosen
    /// source already preserves TLC order (`in_tlc_order`) so callers never
    /// duplicate source-dispatch prediction for ordered retries.
    pub(super) fn typed_iter_policy(&mut self, set: Expr, policy: OrderPolicy) -> IterSource {
        let pure = policy == OrderPolicy::OrderInsensitive;
        // A stored set: its elements (normalized, so TLC's order for every
        // consumer) as handles.
        if self.is_ref(set.ty) {
            let h = set.ty;
            return IterSource { expr: Expr::new(Ty::Val, ExprKind::RefElems(set)), ty: h, in_tlc_order: true };
        }
        let set = self.set_operand(set);
        let set = self.strip_set_witness(set);
        if let Some(m) = self.peel_sorted_map_domain(&set) {
            if let Some((key, _, _, _, _)) = self.sorted_map_info(m.ty) {
                let ksid = self.sid(&key);
                let safe = Self::elem_iter_order_safe(&key);
                if safe || pure {
                    return IterSource {
                        expr: Expr::new(Ty::Val, ExprKind::SortedMapKeys { map: m, plan: None }),
                        ty: Ty::Enc(ksid),
                        in_tlc_order: safe,
                    };
                }
                let plan = self.order_plans.entry((key.clone(), false)).or_insert_with(|| crate::encoded_order::plan(&key)).clone();
                if let Some(plan) = plan {
                    return IterSource {
                        expr: Expr::new(Ty::Val, ExprKind::SortedMapKeys { map: m, plan: Some(plan) }),
                        ty: Ty::Enc(ksid),
                        in_tlc_order: true,
                    };
                }
                return IterSource { expr: to_val(set), ty: Ty::Val, in_tlc_order: true };
            }
        }
        if let Some(Shape::Set { elem, .. }) = self.shape_of(set.ty).cloned() {
            let safe = Self::elem_iter_order_safe(&elem);
            if (safe || pure) && !is_composite_bitset_elem(&elem) {
                let esid = self.sid(&elem);
                return IterSource { expr: set, ty: Ty::Enc(esid), in_tlc_order: safe };
            }
            if !is_composite_bitset_elem(&elem) {
                let plan = self
                    .order_plans
                    .entry(((*elem).clone(), true))
                    .or_insert_with(|| {
                        crate::encoded_order::plan(&elem).map(|p| match bitset_universe(&elem) {
                            Some(n) => crate::encoded_order::with_rank_keys(p, &elem, n),
                            None => p,
                        })
                    })
                    .clone();
                if let Some(plan) = plan {
                    let esid = self.sid(&elem);
                    return IterSource {
                        expr: Expr::new(Ty::Val, ExprKind::OrderedSet { set, plan }),
                        ty: Ty::Enc(esid),
                        in_tlc_order: true,
                    };
                }
            }
            return IterSource { expr: to_val(set), ty: Ty::Val, in_tlc_order: true };
        }
        if let Some(x) = self.subsets_source_info(&set, pure) {
            return x;
        }
        if let ExprKind::ValOp { op: B::DotDot, args } = &*set.kind {
            if !self.ip.is_builtin_overridden(B::DotDot) {
                if let (Ok(lo), Ok(hi)) = (self.as_int(args[0].clone()), self.as_int(args[1].clone())) {
                    return IterSource { expr: Expr::new(Ty::Val, ExprKind::IntRange(lo, hi)), ty: Ty::Int, in_tlc_order: true };
                }
            }
        }
        if let ExprKind::Const(v) = &*set.kind {
            if let Some((expr, ty)) = self.const_iter(v) {
                return IterSource { expr, ty, in_tlc_order: true };
            }
        }
        IterSource { expr: to_val(set), ty: Ty::Val, in_tlc_order: true }
    }

    /// `SUBSET s` of an encoded bitset `s` as an iteration source of
    /// bitsets of `s`'s shape (in TLC's order if the encoded order of the
    /// elements is TLC's order).
    pub(super) fn subsets_source(&mut self, set: &Expr, pure: bool) -> Option<(Expr, Ty)> {
        self.subsets_source_info(set, pure).map(|s| (s.expr, s.ty))
    }

    fn subsets_source_info(&mut self, set: &Expr, pure: bool) -> Option<IterSource> {
        let ExprKind::ValOp { op: B::Subset, args } = &*set.kind else { return None };
        if self.ip.is_builtin_overridden(B::Subset) {
            return None;
        }
        let base = match &*args[0].kind {
            ExprKind::Convert(x) => x.clone(),
            _ => args[0].clone(),
        };
        let base = self.set_operand(base);
        let base = self.strip_set_witness(base);
        let Some(Shape::Set { elem, .. }) = self.shape_of(base.ty).cloned() else { return None };
        let safe = Self::elem_iter_order_safe(&elem);
        if !self.is_bitset(base.ty) || !(safe || pure) {
            return None;
        }
        let ty = base.ty;
        Some(IterSource {
            expr: Expr::new(Ty::Val, ExprKind::Subsets { set: base, min_card: 0, max_card: u32::MAX }),
            ty,
            in_tlc_order: safe,
        })
    }

    /// `{x \in S : P}` over an encoded `S` (not a bitset of composites).
    pub(super) fn typed_filter(&mut self, bound: &hir::Bound, pred: &hir::Expr, env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        self.try_speculative(|this| {
            let extensional = mode.is_extensional();
            let set = this.expr(&bound.set, env, st);
            if this.expr_unwind {
                return None;
            }
            // Quorum filters over a small powerset: retain the subset's bitset
            // type, so later quantification does not box every voter. The
            // element encoding admits the full base universe (its rank is the
            // bitmask), even if the observed set cardinality was smaller.
            if extensional {
                if let Some((_, ety)) = this.subsets_source(&set, true) {
                    let Shape::Set { elem, .. } = this.shape_of(ety)?.clone() else { return None };
                    let universe = bitset_universe(&elem)?;
                    let subset =
                        Shape::Set { elem, max_card: usize::try_from(universe).ok()?, witness: tlx_layout::SetWitness::Enumerated };
                    let count = subset.cardinality()?;
                    // Same inferred-universe budget as computed interval filters;
                    // a lazy powerset filter whose universe exceeds `-maxSetSize`
                    // stays boxed so the surrounding expression decides whether to
                    // materialize or stream it.
                    if count > 4096 || count as i64 > tlx_value::limits::growth_limit() {
                        return None;
                    }
                    let sid = this.sid(&Shape::Set {
                        elem: Box::new(subset.clone()),
                        max_card: count as usize,
                        witness: tlx_layout::SetWitness::Enumerated,
                    });
                    let mapped = this.set_filter_into(bound, pred, &subset, env, st, sid)?;
                    // SUBSET filters are lazy. Materialize only a total predicate:
                    // no errors or effects may appear beyond an early quantifier hit.
                    return this.total_map_set_cond(&mapped).then_some(mapped);
                }
            }
            if let ExprKind::Const(v) = &*set.kind {
                let reducible = tlx_value::ops::is_reducible(v);
                if !typed::const_preserves_lazy(v, mode) || (!extensional && !reducible) {
                    return None;
                }
                // A filter over a constant set: a bitset over its universe.
                let enc = this.const_bitset(v)?;
                let Ty::Enc(sid) = enc.ty else { return None };
                let Some(Shape::Set { elem, max_card, .. }) = this.shape_of(enc.ty).cloned() else { return None };
                if !reducible && max_card as i64 > tlx_value::limits::growth_limit() {
                    return None;
                }
                let mapped = this.set_filter_into(bound, pred, &elem, env, st, sid)?;
                if !reducible {
                    if !this.total_map_set_cond(&mapped) {
                        return None;
                    }
                    return Some(mapped);
                }
                return Some(this.within_set_bound(mapped));
            }
            if let ExprKind::ValOp { op: B::DotDot, args } = &*set.kind {
                // A filter over a computed interval: a bitset over the integers
                // the bounds can take.
                if this.ip.is_builtin_overridden(B::DotDot) {
                    return None;
                }
                let (lo, hi) = (this.as_int(args[0].clone()).ok()?, this.as_int(args[1].clone()).ok()?);
                let (lo, hi) = (this.int_range(&lo)?.0, this.int_range(&hi)?.1);
                if hi < lo || hi - lo >= 4096 {
                    return None;
                }
                let elem = Shape::Int { lo, hi };
                let sid = this.sid(&Shape::Set {
                    elem: Box::new(elem.clone()),
                    max_card: (hi - lo + 1) as usize,
                    witness: tlx_layout::SetWitness::Enumerated,
                });
                return this.set_filter_into(bound, pred, &elem, env, st, sid).map(|m| this.within_set_bound(m));
            }
            let (set, lazy_domain) = match set.ty {
                Ty::Enc(_) => (set, false),
                _ if extensional => (this.expr_with_mode(&bound.set, env, st, mode), true),
                _ => return None,
            };
            if this.expr_unwind {
                return None;
            }
            let set = this.strip_set_witness(set);
            let Ty::Enc(sid) = set.ty else { return None };
            let Some(Shape::Set { elem, .. }) = this.shape_of(set.ty).cloned() else { return None };
            if is_composite_bitset_elem(&elem) {
                return None;
            }
            let esid = this.sid(&elem);
            let t = this.temp(Ty::Enc(esid));
            let (env2, check) = this.bind_elem(&bound.vars, &temp_ref(Ty::Enc(esid), t), env)?;
            let p = binders::checked(check, this.with_guarded_branch(true, |this| this.bool_expr(pred, &env2, st)));
            if this.expr_unwind || (lazy_domain && !this.total_filter_predicate(&p)) {
                return None;
            }
            if !(Self::elem_iter_order_safe(&elem) || (this.hir_order_insensitive_pure(pred, env) && this.total_filter_predicate(&p))) {
                return this.set_filter_into(bound, pred, &elem, env, st, sid).map(|m| this.within_set_bound(m));
            }
            let f = Expr::new(Ty::Enc(sid), ExprKind::Filter { bind: t, set, pred: p });
            // TLC's `{x \in S : P}` appends the kept elements, so the bound applies
            // to the result's size (unlike a set former, which appends per
            // iteration).
            Some(this.within_set_bound(f))
        })
    }

    /// `S \subseteq T` for an encoded S: `\A x \in S : x \in T`.
    pub(super) fn typed_subseteq(&mut self, s: &hir::Expr, t: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let s = self.extensional_set_expr(s, env, st);
        match self.subseteq_lowered(s.clone(), t, env, st) {
            Some(x) => x,
            None => {
                let t = self.extensional_set_expr(t, env, st);
                self.val_op(B::SubsetEq, vec![s, t])
            }
        }
    }

    /// `s \subseteq t` for a lowered, encoded `s`; None if `s` is not an
    /// iterable encoded set.
    pub(super) fn subseteq_lowered(&mut self, s: Expr, t: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        self.try_speculative(|this| {
            let s = this.set_operand(s);
            let tset = this.extensional_set_expr(t, env, st);
            if this.expr_unwind {
                return None;
            }
            let tset = this.set_operand(tset);
            // A small integer set against a constant interval already has native
            // short-circuit range tests. Keep that established path: replacing it
            // with a difference adds no native coverage and can regress the whole
            // predicate even when the C compiler folds away the temporary bitset.
            // Lowered powersets still use native_bit_subset directly when they
            // have no structural interval path to retain.
            let prefer_interval = matches!(&*tset.kind, ExprKind::Const(Value::Interval(..)))
                && matches!(this.shape_of(s.ty), Some(Shape::Set { elem, .. })
                    if matches!(&**elem, Shape::Int { .. }) && bitset_universe(elem).is_some_and(|n| n <= 64));
            if !prefer_interval {
                if let Some(m) = this.native_bit_subset(&s, &tset) {
                    return Some(m);
                }
            }
            if !matches!(this.shape_of(s.ty), Some(Shape::Set { .. })) {
                return None;
            }
            let (s, bind_s) = this.share(s);
            let raw_s = s.clone();
            let mut src = this.typed_iter_policy(s, OrderPolicy::OrderInsensitive);
            if !src.expr.is_typed_source() {
                return None;
            }
            // Construct both operands even when the left set is empty. A lazy
            // powerset/filter remains lazy; an eager finite filter must still
            // evaluate its predicate and preserve any errors or effects.
            let (tset, bind_t) = this.share(tset);
            let x = this.temp(src.ty);
            let m = this.member_lowered(temp_ref(src.ty, x), None, tset, env, st);
            if this.expr_unwind {
                return None;
            }
            let body = to_bool(m);
            if !src.in_tlc_order && !this.total_filter_predicate(&body) {
                let ord = this.typed_iter_policy(raw_s, OrderPolicy::TlcOrder);
                if !ord.expr.is_typed_source() || ord.ty != src.ty {
                    return None;
                }
                src = ord;
            }
            let result = Expr::new(Ty::Bool, ExprKind::Forall { bind: x, set: src.expr, body });
            Some(let_in(bind_t.into_iter().chain(bind_s), result))
        })
    }

    /// Coerce an encoded set `x` (sorted-array or bitset) into sorted-array
    /// set shape `sid`:
    /// - same element shape: zero-pad when growing, length-checked prefix when
    ///   shrinking;
    /// - compatible subtype / bitset element shape: iterate `x` and insert each
    ///   natively coerced element into `sid` via `MapSet` (capacity overflow
    ///   triggers a runtime layout miss for clean widening).
    pub(super) fn sorted_set_coerce(&mut self, x: &Expr, sid: ShapeId) -> Option<Expr> {
        let Ty::Enc(from) = x.ty else { return None };
        let (Shape::Set { elem: e1, max_card: m1, witness: w1 }, Shape::Set { elem: e2, max_card: m2, witness: w2 }) =
            (self.shape_of(Ty::Enc(from))?.clone(), self.shape_of(Ty::Enc(sid))?.clone())
        else {
            return None;
        };
        if w1 != w2 || w2 == tlx_layout::SetWitness::Dynamic || self.is_bitset(Ty::Enc(sid)) {
            return None;
        }
        if e1 == e2 && !self.is_bitset(x.ty) {
            return if m2 >= m1 {
                let pad = self.words(sid) as usize - self.words(from) as usize;
                let mut parts = vec![x.clone()];
                parts.extend(self.zero_pad(pad));
                Some(Expr::new(Ty::Enc(sid), ExprKind::Concat(parts)))
            } else {
                let (xs, bind) = self.share(x.clone());
                let len = self.int_word(xs.clone(), 0, m1 as i64);
                let fits = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, len, int_lit(m2 as i64)));
                let prefix = Expr::new(Ty::Enc(sid), ExprKind::Slice { base: xs, loc: FieldLoc::Words(0) });
                let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail("set larger than the layout allows".into()));
                Some(let_in(bind, Expr::new(Ty::Enc(sid), ExprKind::If(fits, prefix, fail))))
            };
        }
        if e1.cardinality() == Some(0) {
            return Some(self.after_eval(x.clone(), self.zero_enc(sid)));
        }
        if e2.has_dynamic_witness() || !typed::shapes_comparable(&e2, &e2) || !typed::shapes_comparable(&e1, &e2) {
            return None;
        }
        let mark = self.frame.snapshot();
        let (src, ety) = self.typed_iter_in(x.clone(), true);
        if !src.is_typed_source() {
            self.frame.restore(mark);
            return None;
        }
        let t = self.temp(ety);
        let e2sid = self.sid(&e2);
        let coerced = self.coerce_enc(temp_ref(ety, t), e2sid);
        if coerced.ty != Ty::Enc(e2sid) || !is_native_coercion(&coerced) {
            self.frame.restore(mark);
            return None;
        }
        Some(Expr::new(Ty::Enc(sid), ExprKind::MapSet { bind: t, set: src, elem: coerced, cond: None }))
    }

    /// `A \cup B` built into the sorted-array set shape `sid`: both operands
    /// in that encoding (including subtype / bitset operands coerced natively
    /// into `sid`), merged up to its maximal cardinality (None: an operand does
    /// not lower natively into it).
    pub(super) fn sorted_union_into(&mut self, a: &hir::Expr, b: &hir::Expr, env: &LEnv, st: &St, sid: ShapeId) -> Option<Expr> {
        if !matches!(self.shape_of(Ty::Enc(sid)), Some(Shape::Set { witness: tlx_layout::SetWitness::Enumerated, .. })) {
            return None;
        }
        let (esid, ew, max_card) = self.sorted_elem(Ty::Enc(sid))?;
        let elem = self.shape_of(Ty::Enc(esid))?;
        if !typed::shapes_comparable(elem, elem) {
            return None;
        }
        self.try_speculative(|this| {
            let la = this.expr_into(a, env, st, sid);
            if this.expr_unwind || la.ty != Ty::Enc(sid) || !is_native_coercion(&la) {
                return None;
            }
            if let Some((bp, bpenv)) = this.peel(b, env) {
                if let H::SetEnum(es) = &*bp.kind {
                    let mut out = la;
                    for x in es {
                        let elem = this.expr_into(x, &bpenv, st, esid);
                        if this.expr_unwind {
                            return None;
                        }
                        let elem = this.coerce_enc(elem, esid);
                        out = Expr::new(Ty::Enc(sid), ExprKind::SortedInsert { set: out, elem, elem_words: ew, max_card });
                    }
                    return Some(this.within_set_bound(out));
                }
            }
            let lb = this.expr_into(b, env, st, sid);
            if this.expr_unwind || lb.ty != Ty::Enc(sid) || !is_native_coercion(&lb) {
                return None;
            }
            let union = Expr::new(Ty::Enc(sid), ExprKind::SortedOp { op: SetOp::Union, a: la, b: lb, elem_words: ew, max_card });
            Some(this.within_set_bound(union))
        })
    }

    /// Whether the encoded set shape of `ty` is guaranteed not to exceed TLC's
    /// `-maxSetSize` bound (so lowering a lazy operand under `SetMode::SetExt`
    /// cannot diverge from TLC's lazy bound checks).
    pub(super) fn set_shape_within_growth_limit(&self, ty: Ty) -> bool {
        let limit = tlx_value::limits::growth_limit();
        match self.shape_of(ty) {
            Some(Shape::Set { elem, max_card, .. }) => match bitset_universe(elem) {
                Some(n) => (n as i64) <= limit,
                None => (*max_card as i64) <= limit,
            },
            _ => false,
        }
    }

    /// Whether lowered `x` (from `src` in `env`) is guaranteed to evaluate at
    /// run time to a reducible set (`Value::Set`, `Value::Interval`, or
    /// `LazySet::Enum`).
    fn is_reducible_operand(&self, x: &Expr, src: &hir::Expr, env: &LEnv) -> bool {
        matches!(self.shape_of(x.ty), Some(Shape::Set { .. }))
            || matches!(&*x.kind, ExprKind::ValOp { op: B::DotDot, .. } if !self.ip.is_builtin_overridden(B::DotDot))
            || matches!(&*x.kind, ExprKind::Const(v) if tlx_value::ops::is_reducible(v))
            || self.constructs_eager_set(src, env, EAGER_DEPTH)
    }

    /// Whether lowered `x` is acceptable as an operand of a set operation
    /// under `mode` (`SetExt` or `ActionIter`) without risking `-maxSetSize`
    /// divergence or (for `ActionIter`) losing enumeration multiplicity.
    fn is_ext_set_operand(&self, x: &Expr, src: &hir::Expr, env: &LEnv, mode: expr::SetMode) -> bool {
        let limit = tlx_value::limits::growth_limit();
        if matches!(self.shape_of(x.ty), Some(Shape::Set { .. })) {
            return self.set_shape_within_growth_limit(x.ty);
        }
        matches!(&*x.kind, ExprKind::ValOp { op: B::DotDot, .. } if !self.ip.is_builtin_overridden(B::DotDot))
            || matches!(
                &*x.kind,
                ExprKind::Const(v)
                    if v.is_set()
                        && typed::const_preserves_lazy(v, mode)
                        && tlx_value::ops::size_if_known(v).is_some_and(|n| n <= limit)
            )
            || self.constructs_eager_set(src, env, EAGER_DEPTH)
    }

    /// Lower both operands of `\cup`, `\cap`, or `\` (`op`), returning `Err`
    /// with the boxed `val_op` fallback whenever either operand cannot be
    /// proven reducible (or, for `\cup`, when the right operand is not
    /// guaranteed to be an enumerated `Value::Set`, since `{} \cup (a..b)`
    /// yields `Value::Interval`). Under `SetMode::SetExt`, both operands are
    /// lowered extensionally and `Shape::Set` / total lazy sets within
    /// `-maxSetSize` are accepted. Under `SetMode::ActionIter`, `\` and `\cap`
    /// accept a duplicate-free `ActionIter` left operand and a `SetExt` right
    /// operand (never relaxing `\cup`, whose lazy enumeration preserves
    /// duplicates).
    fn reducible_set_operands(
        &mut self,
        op: B,
        a: &hir::Expr,
        b: &hir::Expr,
        env: &LEnv,
        st: &St,
        mode: expr::SetMode,
    ) -> Result<(Expr, Expr), Expr> {
        let relaxed = mode == expr::SetMode::SetExt || (mode == expr::SetMode::ActionIter && matches!(op, B::SetMinus | B::Cap));
        if relaxed {
            let mark = self.frame.snapshot();
            let la = self.expr_with_mode(a, env, st, mode);
            let la = self.set_operand(la);
            if !self.is_ext_set_operand(&la, a, env, mode) {
                self.frame.restore(mark);
                return self.reducible_set_operands(op, a, b, env, st, expr::SetMode::Exact);
            }
            let lb = self.extensional_set_expr(b, env, st);
            let lb = self.set_operand(lb);
            if !self.is_ext_set_operand(&lb, b, env, expr::SetMode::SetExt) {
                self.frame.restore(mark);
                return self.reducible_set_operands(op, a, b, env, st, expr::SetMode::Exact);
            }
            return Ok((self.strip_set_witness(la), self.strip_set_witness(lb)));
        }
        let la = self.expr(a, env, st);
        let la = self.set_operand(la);
        if !self.is_reducible_operand(&la, a, env) {
            let lb = self.expr(b, env, st);
            return Err(self.val_op(op, vec![la, lb]));
        }
        let lb = self.expr(b, env, st);
        let lb = self.set_operand(lb);
        let b_ok = if op == B::Cup {
            matches!(self.shape_of(lb.ty), Some(Shape::Set { witness: tlx_layout::SetWitness::Enumerated, .. }))
                || matches!(&*lb.kind, ExprKind::Const(Value::Set(_)))
                || self.constructs_eager_set(b, env, EAGER_DEPTH)
        } else {
            self.is_reducible_operand(&lb, b, env)
        };
        if !b_ok {
            return Err(self.val_op(op, vec![la, lb]));
        }
        Ok((self.strip_set_witness(la), self.strip_set_witness(lb)))
    }

    /// `A \cup B`: inserting enumerated elements into a sorted-array set,
    /// or a bitset union.
    pub(super) fn typed_union(&mut self, a: &hir::Expr, b: &hir::Expr, env: &LEnv, st: &St, mode: expr::SetMode) -> Expr {
        let (ha, hb) = (a, b);
        let ext = mode == expr::SetMode::SetExt;
        let mark = ext.then(|| self.frame.snapshot());
        let (a, lb) = match self.reducible_set_operands(B::Cup, a, b, env, st, mode) {
            Ok(p) => p,
            Err(e) => return e,
        };
        let finish = |me: &mut Self, res: Expr| {
            if ext && (!matches!(res.ty, Ty::Enc(_)) || !me.set_shape_within_growth_limit(res.ty)) {
                if let Some(m) = mark {
                    me.frame.restore(m);
                }
                me.typed_union(ha, hb, env, st, expr::SetMode::Exact)
            } else {
                res
            }
        };
        // A union universe can encode values whose TLC comparisons fail
        // (e.g. an integer and a string). Word-wise union would omit
        // the merge's required comparisons, even for a subset RHS.
        if [&a, &lb].into_iter().any(|x| self.set_elem_shape(x).is_some_and(|elem| !typed::shapes_comparable(&elem, &elem))) {
            return finish(self, self.val_op(B::Cup, vec![a, lb]));
        }
        // A constructed sorted-array operand (e.g. `{x} \cup S`) has room
        // for its own elements only: the union is built into a shape with
        // room for both operands (otherwise it fails at run time as soon
        // as `B` adds an element).
        if let (Some((_, _, ma)), true) = (self.sorted_elem(a.ty), builds_set(ha)) {
            let mb = match &*b.kind {
                H::SetEnum(es) => Some(es.len()),
                _ => match (self.shape_of(lb.ty), self.shape_of(a.ty)) {
                    (Some(Shape::Set { elem: eb, .. }), Some(Shape::Set { elem: ea, .. })) if eb == ea => self.iter_bound(&lb),
                    _ => None,
                },
            };
            if let Some(mb) = mb {
                let total = ma as usize + mb;
                if total > ma as usize && total <= MAX_UNION_CARD {
                    let Some(Shape::Set { elem, .. }) = self.shape_of(a.ty).cloned() else { unreachable!() };
                    let wshape = Shape::Set { elem, max_card: total, witness: tlx_layout::SetWitness::Enumerated };
                    if self.preserves_lazy_into(ha, env, &wshape, st) && self.preserves_lazy_into(b, env, &wshape, st) {
                        let wsid = self.sid(&wshape);
                        if let Some(x) = self.sorted_union_into(ha, b, env, st, wsid) {
                            return finish(self, x);
                        }
                    }
                }
            }
        }
        if let (Some((esid, ew, max_card)), H::SetEnum(es)) = (self.sorted_elem(a.ty), &*b.kind) {
            if es.iter().all(|x| self.preserves_lazy_into(x, env, self.typing.shape(esid), st)) {
                let ty = a.ty;
                let mut out = a;
                for x in es {
                    let elem = self.expr_into(x, env, st, esid);
                    out = Expr::new(ty, ExprKind::SortedInsert { set: out, elem, elem_words: ew, max_card });
                }
                // TLC's `SetEnumValue.cup` copies `s` into a fresh growing
                // vector, so the bound applies to the union's size even when
                // the right operand adds nothing or an existing element.
                let out = self.within_set_bound(out);
                return finish(self, out);
            }
            return finish(self, self.val_op(B::Cup, vec![a, lb]));
        }
        let b_eager_ctor = self.constructs_eager_set(b, env, EAGER_DEPTH);
        if let Some(r) = self.sorted_union_pair(ha, &a, b, &lb, b_eager_ctor, env, st) {
            return finish(self, r);
        }
        if self.sorted_elem(a.ty).is_some() {
            return finish(self, self.val_op(B::Cup, vec![a, lb]));
        }
        let b = if b_eager_ctor { self.bitset_operand(b, lb, a.ty, env, st) } else { lb };
        // Bitsets of different element shapes: one converted into the
        // other's universe, where every element fits; else a computed set
        // into a variable's universe, where its elements are expected to
        // fit (an element that does not is a runtime failure, as when the
        // union is stored in that variable).
        let same = self
            .same_bitsets(&a, &b, false, false)
            .or_else(|| self.converted_bitsets(&a, &b, false))
            .or_else(|| self.converted_bitsets(&a, &b, true));
        match same {
            Some((a, b, sid)) => {
                let bound = self.bitset_bound(a.ty).zip(self.bitset_bound(b.ty)).map(|(x, y)| x + y);
                let u = Expr::new(Ty::Enc(sid), ExprKind::BitSetOp(SetOp::Union, a, b));
                // (Layout capacity first, then TLC's materialization bound.)
                let u = self.card_checked(u, bound);
                let u = self.within_set_bound(u);
                finish(self, u)
            }
            None => finish(self, self.val_op(B::Cup, vec![a, b])),
        }
    }

    /// Merge two lowered set operands when at least one is a sorted-array set,
    /// handling symmetric subtype merges (e.g. `Set(Record_arm) \cup Set(Union)`
    /// as well as `Set(Union) \cup Set(Record_arm)`).
    #[allow(clippy::too_many_arguments)]
    fn sorted_union_pair(
        &mut self,
        ha: &hir::Expr,
        a: &Expr,
        hb: &hir::Expr,
        lb: &Expr,
        b_eager_ctor: bool,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let a_sorted = self.sorted_elem(a.ty);
        let b_sorted = self.sorted_elem(lb.ty);
        // Prefer `lb`'s sorted shape when `lb` is sorted and `a` is either a
        // bitset or a sorted set whose element shape is strictly covered by
        // `lb`'s element shape (e.g. `armSet \cup unionMessages`).
        let prefer_b = match (a_sorted, b_sorted) {
            (None, Some(_)) => true,
            (Some((easid, _, _)), Some((ebsid, _, _))) if easid != ebsid => {
                let (ea, eb) = (self.typing.shape(easid), self.typing.shape(ebsid));
                tlx_layout::infer::bound_covers(eb, ea) && !tlx_layout::infer::bound_covers(ea, eb)
            }
            _ => false,
        };
        if prefer_b {
            let (_, ew, max_card) = b_sorted?;
            let Ty::Enc(sid) = lb.ty else { unreachable!() };
            let ca = if self.constructs_eager_set(ha, env, EAGER_DEPTH) && self.preserves_lazy_into(ha, env, self.typing.shape(sid), st) {
                let mark = self.frame.snapshot();
                let built = self.expr_into(ha, env, st, sid);
                if built.ty == Ty::Enc(sid) && is_native_coercion(&built) {
                    built
                } else {
                    self.frame.restore(mark);
                    self.coerce_enc(a.clone(), sid)
                }
            } else {
                self.coerce_enc(a.clone(), sid)
            };
            if ca.ty != Ty::Enc(sid) || !is_native_coercion(&ca) {
                return None;
            }
            let r = Expr::new(Ty::Enc(sid), ExprKind::SortedOp { op: SetOp::Union, a: ca, b: lb.clone(), elem_words: ew, max_card });
            return Some(self.within_set_bound(r));
        }
        let (_, ew, max_card) = a_sorted?;
        let Ty::Enc(sid) = a.ty else { unreachable!() };
        let b = if b_eager_ctor && self.preserves_lazy_into(hb, env, self.typing.shape(sid), st) {
            self.expr_into(hb, env, st, sid)
        } else {
            lb.clone()
        };
        let b = if b.ty == a.ty { b } else { self.coerce_enc(b, sid) };
        if b.ty != Ty::Enc(sid) || !is_native_coercion(&b) {
            return None;
        }
        let r = Expr::new(a.ty, ExprKind::SortedOp { op: SetOp::Union, a: a.clone(), b, elem_words: ew, max_card });
        Some(self.within_set_bound(r))
    }

    /// Two encoded sets with different element shapes as bitsets of one
    /// shape: one converted into the bitset shape of the other,
    /// if every element of its shape fits (or, with `lenient`, a computed
    /// set converted into the shape of a state variable: an element that
    /// does not fit is then a runtime failure).
    pub(super) fn converted_bitsets(&mut self, a: &Expr, b: &Expr, lenient: bool) -> Option<(Expr, Expr, ShapeId)> {
        let (Ty::Enc(x), Ty::Enc(y)) = (a.ty, b.ty) else { return None };
        let (Some(Shape::Set { elem: ea, .. }), Some(Shape::Set { elem: eb, .. })) =
            (self.shape_of(a.ty).cloned(), self.shape_of(b.ty).cloned())
        else {
            return None;
        };
        if ea == eb {
            return None;
        }
        for (into, sid, from_elem, into_elem) in [(true, x, &eb, &ea), (false, y, &ea, &eb)] {
            let (other, target) = if into { (b, a) } else { (a, b) };
            let var = |e: &Expr| matches!(&*e.kind, ExprKind::Var(_) | ExprKind::NextVar(_));
            let fits = if lenient { var(target) && !var(other) } else { tlx_layout::infer::bound_covers(into_elem, from_elem) };
            if !self.is_bitset(Ty::Enc(sid)) || !fits {
                continue;
            }
            let c = self.coerce_enc(other.clone(), sid);
            if c.ty != Ty::Enc(sid) || matches!(&*c.kind, ExprKind::Convert(_)) {
                continue;
            }
            return Some(if into { (a.clone(), c, sid) } else { (c, b.clone(), sid) });
        }
        None
    }

    /// `A \cap B` / `A \ B` (`op`) as a bitset or sorted-set operation where
    /// both operands are provably reducible (or extensional `Shape::Set`s /
    /// duplicate-free `ActionIter` sets within `-maxSetSize` under
    /// `SetMode::SetExt` / `SetMode::ActionIter`).
    pub(super) fn typed_set_op(&mut self, op: B, a: &hir::Expr, b: &hir::Expr, env: &LEnv, st: &St, mode: expr::SetMode) -> Expr {
        let (ha, hb) = (a, b);
        let ext = mode.is_extensional();
        let mark = ext.then(|| self.frame.snapshot());
        let (a, lb) = match self.reducible_set_operands(op, a, b, env, st, mode) {
            Ok(p) => p,
            Err(e) => return e,
        };
        let finish = |me: &mut Self, res: Expr| {
            if ext && (!matches!(res.ty, Ty::Enc(_)) || !me.set_shape_within_growth_limit(res.ty)) {
                if let Some(m) = mark {
                    me.frame.restore(m);
                }
                me.typed_set_op(op, ha, hb, env, st, expr::SetMode::Exact)
            } else {
                res
            }
        };
        if ext && [&a, &lb].into_iter().any(|x| self.set_elem_shape(x).is_some_and(|elem| !typed::shapes_comparable(&elem, &elem))) {
            return finish(self, self.val_op(op, vec![a, lb]));
        }
        let b_eager_ctor = self.constructs_eager_set(b, env, EAGER_DEPTH);
        let b_enum =
            b_eager_ctor || matches!(self.shape_of(lb.ty), Some(Shape::Set { .. })) || matches!(&*lb.kind, ExprKind::Const(Value::Set(_)));
        if let (Some((_, ew, max_card)), true) = (self.sorted_elem(a.ty), b_enum) {
            let Ty::Enc(sid) = a.ty else { unreachable!() };
            let b = if b_eager_ctor && self.preserves_lazy_into(b, env, self.typing.shape(sid), st) {
                self.expr_into(b, env, st, sid)
            } else {
                lb
            };
            let b = if b.ty == a.ty { b } else { self.coerce_enc(b, sid) };
            let sop = if op == B::Cap { SetOp::Inter } else { SetOp::Diff };
            let ty = a.ty;
            let r = Expr::new(ty, ExprKind::SortedOp { op: sop, a, b, elem_words: ew, max_card });
            let r = self.within_set_bound(r);
            return finish(self, r);
        }
        let orig_a = a.clone();
        // A reducible constant left operand: encode it like the right operand
        // when that is a bitset, else as a bitset over a universe shared with
        // the state. Keep `orig_a` untouched if bitset lowering falls back.
        let (a, b) = match &*a.kind {
            ExprKind::Const(v) if a.ty == Ty::Val && b_eager_ctor => {
                let ac = self.const_bitset(v).unwrap_or(a.clone());
                let bl = self.bitset_operand(b, lb, ac.ty, env, st);
                (ac, bl)
            }
            ExprKind::Const(v) if a.ty == Ty::Val => match lb.ty {
                Ty::Enc(bsid) if self.is_bitset(lb.ty) => match self.const_set_words_exact_elems(v, bsid) {
                    Some(ac) => (ac, lb),
                    None => (self.const_bitset(v).unwrap_or(a), lb),
                },
                _ => (self.const_bitset(v).unwrap_or(a), lb),
            },
            _ => {
                let bl = if b_eager_ctor { self.bitset_operand(b, lb, a.ty, env, st) } else { lb };
                (a, bl)
            }
        };
        // (Converted only where every element fits: an element outside the
        // other universe would be dropped, not fail.)
        match self.same_bitsets(&a, &b, false, true).or_else(|| self.converted_bitsets(&a, &b, false)) {
            Some((a, b, sid)) => {
                let sop = if op == B::Cap { SetOp::Inter } else { SetOp::Diff };
                let r = Expr::new(Ty::Enc(sid), ExprKind::BitSetOp(sop, a, b));
                let r = self.within_set_bound(r);
                finish(self, r)
            }
            None => finish(self, self.val_op(op, vec![orig_a, b])),
        }
    }

    /// The right operand of a set operator whose left operand has type
    /// `aty`: a constructor is built directly into a bitset encoding,
    /// reusing the already lowered `lb` when direct construction does not
    /// apply.
    fn bitset_operand(&mut self, e: &hir::Expr, lb: Expr, aty: Ty, env: &LEnv, st: &St) -> Expr {
        match aty {
            Ty::Enc(sid)
                if self.is_bitset(aty) && self.constructs(e, env) && self.preserves_lazy_into(e, env, self.typing.shape(sid), st) =>
            {
                self.expr_into(e, env, st, sid)
            }
            _ => lb,
        }
    }

    /// `UNION S` as a bitset (see the three cases below). The listed form is
    /// tried first: it unrolls a constant domain at compile time.
    ///
    /// Members are lowered with `SetMode::SetExt` only when the union's own
    /// consumer ignores multiplicity (`SetMode::SetExt`), and with
    /// `SetMode::Exact` otherwise (e.g. `ActionIter` in `x' \in UNION {a \X a, a \X b}`),
    /// because TLC only eagerly deduplicates `UNION` when every member is an
    /// enumerated set.
    pub(super) fn typed_big_union(&mut self, arg: &hir::Expr, env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        let inner_mode = if mode == expr::SetMode::SetExt { expr::SetMode::SetExt } else { expr::SetMode::Exact };
        self.big_union_listed(arg, env, st, inner_mode)
            .or_else(|| self.big_union_set_map(arg, None, env, st, inner_mode))
            .or_else(|| self.big_union_of_bitsets(arg, env, st, inner_mode))
    }

    /// `UNION {f(x) : x \in S}` built directly into bitset destination `sid`
    /// (keeps recursive operator bodies encoded to their unrolling limit).
    pub(super) fn big_union_into(&mut self, arg: &hir::Expr, sid: ShapeId, env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        self.big_union_set_map(arg, Some(sid), env, st, mode)
    }

    /// `UNION {f(x1, ..., xk) : x1 \in S1, ..., xk \in Sk}` for independent
    /// typed domains whose members are bitsets of one shape (`into: None`
    /// infers the member shape; `into: Some(sid)` lowers directly into the
    /// destination bitset `sid`). Every element is evaluated so errors in any
    /// member are reported, and nested `UnionFold`s OR the bitset words.
    fn big_union_set_map(&mut self, arg: &hir::Expr, into: Option<ShapeId>, env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        if let Some(sid) = into {
            if !matches!(self.shape_of(Ty::Enc(sid)), Some(Shape::Set { witness: tlx_layout::SetWitness::Enumerated, .. }))
                || !self.is_bitset(Ty::Enc(sid))
            {
                return None;
            }
        }
        let (p, penv) = self.peel(arg, env)?;
        let H::SetMap { expr: f, bounds } = &*p.kind else { return None };
        self.lower_independent_map_body(bounds, f, &penv, st, false, |this, prepared| {
            let raw = this.with_guarded_branch(true, |this| match into {
                Some(sid) => this.expr_into(f, &prepared.env_map, st, sid),
                None => this.expr_with_mode(f, &prepared.env_map, st, mode),
            });
            if this.expr_unwind {
                return None;
            }
            let (sid, x) = match into {
                Some(sid) => {
                    let x = if mode == expr::SetMode::SetExt {
                        this.strip_set_witness(raw)
                    } else if matches!(this.shape_of(raw.ty), Some(Shape::Set { witness, .. }) if *witness != tlx_layout::SetWitness::Enumerated)
                    {
                        return None;
                    } else {
                        raw
                    };
                    let x = this.coerce_enc(x, sid);
                    if x.ty != Ty::Enc(sid) {
                        return None;
                    }
                    (sid, x)
                }
                None => {
                    let x = if mode == expr::SetMode::SetExt {
                        this.strip_set_witness(raw)
                    } else if matches!(this.shape_of(raw.ty), Some(Shape::Set { witness: tlx_layout::SetWitness::Enumerated, .. })) {
                        raw
                    } else {
                        return None;
                    };
                    let Ty::Enc(sid) = x.ty else { return None };
                    if !this.is_bitset(x.ty) {
                        return None;
                    }
                    let Some(Shape::Set { elem, max_card, witness }) = this.shape_of(x.ty).cloned() else { return None };
                    let u = bitset_universe(&elem)?;
                    let union_card = max_card.saturating_mul(prepared.total_iters).min(u as usize).max(max_card);
                    if union_card > max_card {
                        let wsid = this.sid(&Shape::Set { elem, max_card: union_card, witness });
                        (wsid, this.bitset_retype(&x, wsid)?)
                    } else {
                        (sid, x)
                    }
                }
            };
            let body_total = prepared.all_in_tlc_order || this.total_filter_predicate(&x);
            let folded = prepared.slots.into_iter().fold(x, |acc, (bind, set, check)| {
                let body = binders::checked(check, acc);
                Expr::new(Ty::Enc(sid), ExprKind::UnionFold { bind, set, body })
            });
            let guarded = this.guard_map_nonempty(&prepared.lowered, folded, |this| this.zero_enc(sid));
            let out = let_in(prepared.upfront.into_iter().rev(), guarded);
            let out = if into.is_some() { this.card_checked(out, None) } else { out };
            Some((this.within_set_bound(out), body_total))
        })
    }

    /// `UNION S` of an encoded set `S` of bitsets with a small element
    /// universe: the elements of the universe in some member of `S` (a
    /// bitset of the universe).
    fn big_union_of_bitsets(&mut self, arg: &hir::Expr, env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        const MAX_UNIVERSE: u64 = 256;
        let extensional = mode == expr::SetMode::SetExt;
        self.try_speculative(|this| {
            let s = this.expr_with_mode(arg, env, st, mode);
            let s = this.set_operand(s);
            let Some(Shape::Set { elem: inner, .. }) = this.shape_of(s.ty).cloned() else { return None };
            let Shape::Set { elem, witness: inner_witness, .. } = &*inner else { return None };
            if !extensional && *inner_witness != tlx_layout::SetWitness::Enumerated {
                return None;
            }
            let n = bitset_universe(elem).filter(|&n| n <= MAX_UNIVERSE)?;
            let (src, ity) = this.typed_iter_in(s, true);
            if !src.is_typed_source() || ity != Ty::Enc(this.sid(&inner)) {
                return None;
            }
            let rsid = this.sid(&Shape::Set { elem: elem.clone(), max_card: n as usize, witness: tlx_layout::SetWitness::Enumerated });
            let esid = this.sid(elem);
            let mut full = vec![0u64; this.words(rsid) as usize];
            for r in 0..n as usize {
                full[r / 64] |= 1 << (r % 64);
            }
            let (src, bind) = this.share(src);
            let (u, x) = (this.temp(Ty::Enc(esid)), this.temp(ity));
            let x_set = if extensional { this.strip_set_witness(temp_ref(ity, x)) } else { temp_ref(ity, x) };
            let rank = this.bit_rank(&x_set, &temp_ref(Ty::Enc(esid), u), true)?;
            let member = Expr::new(Ty::Bool, ExprKind::BitMember { set: x_set, rank });
            let some = Expr::new(Ty::Bool, ExprKind::Exists { bind: x, set: src, body: member });
            let full = Expr::new(Ty::Enc(rsid), ExprKind::ConstWords(full.into()));
            let r = Expr::new(Ty::Enc(rsid), ExprKind::Filter { bind: u, set: full, pred: some });
            // TLC's eager `UNION` appends each distinct element.
            Some(let_in(bind, this.within_set_bound(r)))
        })
    }

    /// `UNION {f(x) : x \in S}` / `UNION {a, b, ...}` for a constant `S`
    /// whose members are bitsets of one shape: their union, unrolled (every
    /// member is evaluated, as TLC builds the set of sets first).
    fn big_union_listed(&mut self, arg: &hir::Expr, env: &LEnv, st: &St, mode: expr::SetMode) -> Option<Expr> {
        let extensional = mode.is_extensional();
        let (p, penv) = self.peel(arg, env)?;
        self.try_speculative(|this| {
            let mut members = Vec::new();
            match &*p.kind {
                H::SetMap { expr: f, bounds } => {
                    let [b] = &bounds[..] else { return None };
                    if !binders::single_binder(b) {
                        return None;
                    }
                    let dom = this.const_domain(&b.set, &penv, st)?;
                    let elems = consts::with_const_fuel(|| tlx_value::ops::enumerate(&dom)).ok()?;
                    // TLC builds the family first: one append per element, before
                    // the union deduplicates.
                    if elems.is_empty() || elems.len() > 64 || elems.len() as i64 > tlx_value::limits::growth_limit() {
                        return None;
                    }
                    for (i, x) in elems.into_iter().enumerate() {
                        if this.expr_unwind {
                            return None;
                        }
                        let env2 = binders::bind_const(&b.vars, &x, &penv)?;
                        let m = this.with_guarded_branch(i > 0, |this| this.expr_with_mode(f, &env2, st, mode));
                        if this.expr_unwind || (m.ty == Ty::Val && !matches!(&*m.kind, ExprKind::Const(_))) {
                            return None;
                        }
                        let m = if extensional {
                            this.strip_set_witness(m)
                        } else if matches!(this.shape_of(m.ty), Some(Shape::Set { witness, .. }) if *witness != tlx_layout::SetWitness::Enumerated)
                        {
                            return None;
                        } else {
                            m
                        };
                        members.push(m);
                    }
                }
                H::SetEnum(es) if !es.is_empty() && es.len() <= 64 => {
                    for (i, e) in es.iter().enumerate() {
                        if this.expr_unwind {
                            return None;
                        }
                        let m = this.with_guarded_branch(i > 0, |this| this.expr_with_mode(e, &penv, st, mode));
                        if this.expr_unwind {
                            return None;
                        }
                        let m = if extensional {
                            this.strip_set_witness(m)
                        } else if matches!(this.shape_of(m.ty), Some(Shape::Set { witness, .. }) if *witness != tlx_layout::SetWitness::Enumerated)
                        {
                            return None;
                        } else {
                            m
                        };
                        members.push(m);
                    }
                }
                _ => return None,
            }
            let sid = members.iter().find_map(|m| match m.ty {
                Ty::Enc(s) if this.is_bitset(m.ty) => Some(s),
                _ => None,
            })?;
            let mut acc: Option<Expr> = None;
            for m in members {
                let m = match m.ty {
                    Ty::Enc(s) if s == sid => m,
                    _ => {
                        let v = typed::const_of(&m)?;
                        if !typed::const_preserves_lazy(&v, mode) || (!extensional && v.enum_elements().is_none()) {
                            return None;
                        }
                        this.const_words(&v, sid)?
                    }
                };
                acc = Some(match acc {
                    None => m,
                    Some(a) => Expr::new(Ty::Enc(sid), ExprKind::BitSetOp(SetOp::Union, a, m)),
                });
            }
            let acc = this.card_checked(acc?, None);
            Some(this.within_set_bound(acc))
        })
    }

    /// `{e1, ..., en}` without a target encoding: the elements in a common
    /// encoding (see `common_shape`), as a bitset when the element universe
    /// is small, else a sorted array of capacity n.
    pub(super) fn typed_set_enum(&mut self, es: &[hir::Expr], env: &LEnv, st: &St) -> Option<Expr> {
        if es.is_empty() || es.len() > 64 {
            return None;
        }
        self.try_speculative(|this| {
            let mut xs: Vec<Expr> = Vec::new();
            for e in es {
                let x = this.expr(e, env, st);
                if this.expr_unwind || (x.ty == Ty::Val && !matches!(&*x.kind, ExprKind::Const(_))) {
                    return None;
                }
                xs.push(x);
            }
            let elem = this.common_shape(&mut xs)?;
            // Encoded insertion compares raw words; it cannot preserve a deferred
            // comparison error or semantically deduplicate dynamic-witness elements.
            if !typed::shapes_comparable(&elem, &elem) || elem.has_dynamic_witness() {
                return None;
            }
            let esid = this.sid(&elem);
            let xs: Vec<Expr> = xs.into_iter().map(|x| this.coerce_enc(x, esid)).collect();
            if xs.iter().any(|x| matches!(&*x.kind, ExprKind::Convert(y) if y.ty == Ty::Val)) {
                return None;
            }
            let n = es.len();
            let max_card = elem.cardinality().map_or(n, |c| (c.min(n as u64)) as usize);
            let sid = this.sid(&Shape::Set { elem: Box::new(elem.clone()), max_card, witness: tlx_layout::SetWitness::Enumerated });
            if this.is_bitset(Ty::Enc(sid)) {
                if is_composite_bitset_elem(&elem) {
                    return None;
                }
                let probe = this.zero_enc(sid);
                let ranks = xs.iter().map(|x| this.bit_rank(&probe, x, false)).collect::<Option<Vec<_>>>()?;
                return Some(Expr::new(Ty::Enc(sid), ExprKind::BitSet(ranks)));
            }
            let ew = this.words(esid);
            let mut out = this.zero_enc(sid);
            for x in xs {
                out = Expr::new(Ty::Enc(sid), ExprKind::SortedInsert { set: out, elem: x, elem_words: ew, max_card: max_card as u32 });
            }
            Some(out)
        })
    }

    /// `Cardinality(s)`.
    pub(super) fn typed_cardinality(&mut self, s: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let s = self.extensional_set_expr(s, env, st);
        if self.is_ref(s.ty) {
            return self.ref_op(crate::ir::RefOp::Cardinality, vec![s]);
        }
        let s = self.set_operand(s);
        let s = self.strip_set_witness(s);
        if self.is_bitset(s.ty) {
            return Expr::new(Ty::Int, ExprKind::BitCard(s));
        }
        if let Some(m) = self.peel_sorted_map_domain(&s) {
            if let Some((_, _, max_card, _, _)) = self.sorted_map_info(m.ty) {
                return self.int_word(m, 0, max_card as i64);
            }
        }
        if let Some(Shape::Set { max_card, .. }) = self.shape_of(s.ty).cloned() {
            // Sorted-array sets start with their length.
            return self.int_word(s, 0, max_card as i64);
        }
        self.val_op(B::Cardinality, vec![s])
    }

    /// `{f(x1, ..., xk) : x1 \in S1, ..., xk \in Sk}` with no target encoding:
    /// the element encoding is that of `f`, and the capacity is the product of
    /// domain iterations (multi-bound lowers to bitsets via `MapSet` + outer
    /// `UnionFold`s; single-bound also supports sorted-array sets).
    pub(super) fn typed_set_map(&mut self, f: &hir::Expr, bounds: &[hir::Bound], env: &LEnv, st: &St) -> Option<Expr> {
        self.lower_independent_map_body(bounds, f, env, st, false, |this, prepared| {
            let mut x = this.with_guarded_branch(true, |this| this.expr(f, &prepared.env_map, st));
            if this.expr_unwind {
                return None;
            }
            if x.ty == Ty::Int {
                // Unboxed integers: encode them in their static range.
                let (lo, hi) = this.int_range(&x)?;
                let isid = this.sid(&Shape::Int { lo, hi });
                x = this.coerce_enc(x, isid);
            }
            let Ty::Enc(_) = x.ty else { return None };
            let elem = this.shape_of(x.ty)?.clone();
            if !typed::shapes_comparable(&elem, &elem) || elem.has_dynamic_witness() {
                return None;
            }
            let bound = prepared.total_iters;
            let max_card = elem.cardinality().map_or(bound, |c| (c.min(usize::MAX as u64) as usize).min(bound)).max(1);
            let sid = this.sid(&Shape::Set { elem: Box::new(elem), max_card, witness: tlx_layout::SetWitness::Enumerated });
            let mut slots = prepared.slots.into_iter();
            let (t0, set0, chk0) = slots.next()?;
            let body_total = prepared.all_in_tlc_order || this.total_filter_predicate(&x);
            let body = if this.is_bitset(Ty::Enc(sid)) {
                let probe = this.zero_enc(sid);
                let rank = this.bit_rank(&probe, &x, false)?;
                let inner =
                    Expr::new(Ty::Enc(sid), ExprKind::MapSet { bind: t0, set: set0, elem: binders::checked(chk0, rank), cond: None });
                let folded = slots.fold(inner, |acc, (bind, set, check)| {
                    let body = binders::checked(check, acc);
                    Expr::new(Ty::Enc(sid), ExprKind::UnionFold { bind, set, body })
                });
                this.guard_map_nonempty(&prepared.lowered, folded, |this| this.zero_enc(sid))
            } else if slots.len() == 0 {
                Expr::new(Ty::Enc(sid), ExprKind::MapSet { bind: t0, set: set0, elem: binders::checked(chk0, x), cond: None })
            } else {
                return None;
            };
            Some((let_in(prepared.upfront.into_iter().rev(), body), body_total))
        })
    }

    /// Upper bound on the number of elements an iteration source yields.
    pub(super) fn iter_bound(&self, src: &Expr) -> Option<usize> {
        let shape = self.shape_bound(src);
        match self.card_bound(src) {
            Some(n) => Some(shape.map_or(n, |m| m.min(n))),
            None => shape,
        }
    }

    /// A bound of the number of elements of the encoded set `x` that
    /// follows from how it is computed (tighter than its shape's maximal
    /// cardinality): a map or filter has at most as many elements as its
    /// source.
    pub(super) fn card_bound(&self, x: &Expr) -> Option<usize> {
        match &*x.kind {
            ExprKind::Temp(t) => self.temp_cards.get(t).copied(),
            ExprKind::MapSet { set, .. } | ExprKind::Filter { set, .. } => self.iter_bound(set),
            ExprKind::Let { body, .. } => self.card_bound(body),
            _ => None,
        }
    }

    /// Conservative integer bounds of `x` from its shape and expression kind
    /// without mutating the lowerer's shape table.
    fn expr_int_bounds(&self, x: &Expr) -> Option<(i64, i64)> {
        if let Some(Shape::Int { lo, hi }) = self.shape_of(x.ty) {
            return Some((*lo, *hi));
        }
        match &*x.kind {
            ExprKind::Const(Value::Int(i)) => Some((*i, *i)),
            ExprKind::Convert(inner) => match self.shape_of(inner.ty) {
                Some(Shape::Int { lo, hi }) => Some((*lo, *hi)),
                _ => None,
            },
            ExprKind::SeqLen(s) => match self.shape_of(s.ty) {
                Some(Shape::Seq { max_len, .. }) => Some((0, *max_len as i64)),
                _ => None,
            },
            ExprKind::Let { body, .. } => self.expr_int_bounds(body),
            ExprKind::If(_, a, b) => {
                let (a, b) = (self.expr_int_bounds(a)?, self.expr_int_bounds(b)?);
                Some((a.0.min(b.0), a.1.max(b.1)))
            }
            _ => None,
        }
    }

    /// `iter_bound` from the source's kind and shape alone.
    fn shape_bound(&self, src: &Expr) -> Option<usize> {
        match &*src.kind {
            ExprKind::ConstElems { count, .. } => Some(*count as usize),
            ExprKind::OrderedSet { set, .. } => self.iter_bound(set),
            ExprKind::SortedMapKeys { map, .. } => match self.shape_of(map.ty) {
                Some(Shape::Map { max_card, .. }) => Some(*max_card),
                _ => None,
            },
            ExprKind::IntRange(lo, hi) => match (&*lo.kind, &*hi.kind) {
                (ExprKind::Const(Value::Int(a)), ExprKind::Const(Value::Int(b))) => Some((b - a + 1).max(0) as usize),
                (ExprKind::Const(Value::Int(1)), ExprKind::SeqLen(s)) => match self.shape_of(s.ty) {
                    Some(Shape::Seq { max_len, .. }) => Some(*max_len),
                    _ => None,
                },
                _ => {
                    let (a, _) = self.expr_int_bounds(lo)?;
                    let (_, b) = self.expr_int_bounds(hi)?;
                    usize::try_from((b.saturating_sub(a).saturating_add(1)).max(0)).ok()
                }
            },
            ExprKind::ValOp { op: B::DotDot, args } if args.len() == 2 => {
                let (a, _) = self.expr_int_bounds(&args[0])?;
                let (_, b) = self.expr_int_bounds(&args[1])?;
                usize::try_from((b.saturating_sub(a).saturating_add(1)).max(0)).ok()
            }
            ExprKind::Const(v) => tlx_value::ops::size_if_known(v).and_then(|n| usize::try_from(n).ok()),
            _ => match self.shape_of(src.ty) {
                Some(Shape::Set { elem, max_card, .. }) => Some(match bitset_universe(elem) {
                    // The bitsets of the layout's shapes respect their
                    // cardinality (`card_checked`); other bitsets
                    // may hold any subset of their universe.
                    Some(n) if matches!(src.ty, Ty::Enc(sid) if self.typing.in_layout(sid)) => (n as usize).min(*max_card),
                    Some(n) => n as usize,
                    None => *max_card,
                }),
                _ => None,
            },
        }
    }

    /// `SelectSeq(s, Test)` on an encoded sequence.
    pub(super) fn typed_select_seq(&mut self, s: &hir::Expr, test: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        self.try_speculative(|this| {
            let s = this.expr(s, env, st);
            let Some(Shape::Seq { elem, .. }) = this.shape_of(s.ty).cloned() else { return None };
            let op = this.op_arg(test, env).ok()?;
            let esid = this.sid(&elem);
            let slot = SlotLayout::of(&elem);
            let t = this.temp(Ty::Enc(esid));
            let pred = this.with_guarded_branch(true, |this| this.apply_op_to(&op, temp_ref(Ty::Enc(esid), t), env, st))?;
            let ty = s.ty;
            Some(Expr::new(ty, ExprKind::SeqFilter { bind: t, seq: s, pred: to_bool(pred), slot }))
        })
    }

    /// A one-argument operator (argument) applied to a lowered value.
    fn apply_op_to(&mut self, op: &LOp, arg: Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let (params, body, base) = match op {
            LOp::Ref(OpRef::Def(d)) => {
                let (params, body, base, _) = self.def_target(*d, env)?;
                (params.to_vec(), body, base)
            }
            LOp::Lambda(params, body, lenv) => (params.to_vec(), body.clone(), lenv.clone()),
            _ => return None,
        };
        if matches!(&*body.kind, H::Num(_) | H::Str(_)) {
            return None;
        }
        let [p] = &params[..] else { return None };
        let env2 = base.bind(*p, LBind::Ir(arg));
        Some(self.expr(&body, &env2, st))
    }
}

/// A set constructed syntactically, possibly joined with others by `\cup`
/// (`{x} \cup S \cup T`): `expr_into` builds it in a given encoding.
fn builds_set(e: &hir::Expr) -> bool {
    match &*e.kind {
        H::Builtin { op: B::Cup, args } => builds_set(&args[0]),
        _ => super::construct::is_constructor(e),
    }
}

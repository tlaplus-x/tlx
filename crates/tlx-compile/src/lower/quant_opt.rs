//! Pure boolean quantifier simplifications for `\E` / `\A` in expression
//! position (sound in both default and `-tlc` compatibility modes):
//!
//! 1. **Unused binder elimination:** drop unused variables from multi-variable
//!    bounds (`\E x, y \in S : P(y)` -> `\E y \in S : P(y)`), and replace an
//!    entire unused binder whose domain is a provably valid non-empty constant
//!    set or encoded runtime set with `nonempty(S)` (or nothing for a non-empty
//!    constant).
//! 2. **Binder-invariant conjunct/disjunct hoisting:** hoist conjuncts (for
//!    `\E`) or disjuncts / implication antecedents (for `\A`) independent of
//!    bound variables outside the quantifier loop, guarded by domain
//!    nonemptiness so an empty domain never evaluates hoisted guards; later
//!    invariant items hoist only when both they and all earlier dependent items
//!    are provably total (`total_filter_predicate`). Multi-bound quantifiers
//!    peel outer loops recursively (in exact TLC order, or any total order when
//!    the whole quantifier is total) so outer-binder guards hoist out of inner
//!    loops.
//! 3. **Encoded subset domain narrowing:** rewrite
//!    `\E x \in BigSet : (x \in SmallSet) /\ Rest(x)` (and dual
//!    `\A x \in BigSet : (x \in SmallSet) => Rest(x)`) to iterate `SmallSet`
//!    directly when `BigSet` is an infallible enumerable set, `SmallSet` is a
//!    smaller/dynamic encoded `Shape::Set` or `SortedMapDom`, `x \in BigSet`
//!    is comparable and total on `SmallSet`'s element shape, and `Rest(x)` is
//!    total or visited in matching TLC order.

use tlx_layout::layout::bitset_universe;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, DefKind, ExprKind as H, LocalId, OpRef, QuantKind};
use tlx_value::{LazySet, Value};

use super::binder_narrow::local_used_in_body;
use super::expr::wrap_quant_slots;
use super::*;

/// Maximum cardinality for compile-time enumeration check on lazy constant sets.
const MAX_CONST_CHECK_CARD: i64 = 4096;

/// One flattened conjunct (for `\E`) or disjunct (for `\A`) of a quantifier
/// body, evaluated in the enclosing quantifier environment.
#[derive(Clone)]
struct FlatItem {
    expr: hir::Expr,
    /// Only `true` for `\A`, representing `~expr` produced from `lhs => rhs`.
    negated: bool,
}

/// A quantifier bound paired with an optional already-evaluated domain (shared
/// temp or constant) so domains are evaluated at most once in left-to-right
/// order.
#[derive(Clone)]
struct OptBound {
    vars: BoundVars,
    set_hir: hir::Expr,
    prelowered: Option<Expr>,
}

/// Extracted metadata for a constant or encoded set domain.
struct SetInfo {
    expr: Expr,
    elem: Option<Shape>,
    max_card: usize,
    is_const: bool,
    const_val: Option<Value>,
    always_nonempty: bool,
    in_tlc_order: bool,
}

impl Lowerer<'_> {
    /// Simplify a pure boolean `\E`/`\A` expression when any of unused-binder
    /// elimination, invariant guard hoisting, or subset domain narrowing
    /// applies. Returns `None` if no rewrite applies (caller falls back to
    /// `quant_expr_plain`).
    pub(super) fn opt_quant_expr(&mut self, kind: QuantKind, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        if bounds.is_empty()
            || self.hir_volatile(body, env, 0)
            || self.expr_makes_strings(body, env)
            || bounds.iter().any(|b| self.hir_volatile(&b.set, env, 0) || self.expr_makes_strings(&b.set, env))
        {
            return None;
        }
        let mark = self.frame.snapshot();
        let (opt_bounds, upfront, elided_nonempty, elided_any) = self.prune_unused_bounds(bounds, body, env, st);
        if opt_bounds.is_empty() {
            let b = self.bool_expr(body, env, st);
            let out = combine_guards(kind, elided_nonempty, b);
            return Some(let_in(upfront.into_iter().rev(), out));
        }
        let items = self.flatten_quant_body(kind, body, 0);
        let Some(inner) = self.lower_opt_quant(kind, &opt_bounds, &items, body.span, env, st, elided_any) else {
            self.frame.restore(mark);
            return None;
        };
        let out = combine_guards(kind, elided_nonempty, inner);
        Some(let_in(upfront.into_iter().rev(), out))
    }

    /// Rewrite 1: drop unused variables from `Many` bounds and elide fully
    /// unused bounds whose domains are infallible non-empty constants or
    /// encoded runtime sets (evaluating domains strictly left-to-right).
    fn prune_unused_bounds(
        &mut self,
        bounds: &[hir::Bound],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> (Vec<OptBound>, Vec<(Temp, Expr)>, Vec<Expr>, bool) {
        let var_used =
            |l: LocalId| local_used_in_body(&self.ip.prog, body, l) || bounds.iter().any(|b| local_used_in_body(&self.ip.prog, &b.set, l));
        let need_runtime_prelower = bounds
            .iter()
            .any(|b| b.vars.locals().iter().all(|&l| !var_used(l)) && !self.const_infallible_nonempty_bound(&b.vars, &b.set, env));
        if need_runtime_prelower {
            let rt_mark = self.frame.snapshot();
            if let Some(res) = self.prune_unused_bounds_pass(bounds, &var_used, env, st, true) {
                return res;
            }
            self.frame.restore(rt_mark);
        }
        self.prune_unused_bounds_pass(bounds, &var_used, env, st, false).expect("non-runtime pass is infallible")
    }

    fn prune_unused_bounds_pass(
        &mut self,
        bounds: &[hir::Bound],
        var_used: &impl Fn(LocalId) -> bool,
        env: &LEnv,
        st: &St,
        allow_runtime_elide: bool,
    ) -> Option<(Vec<OptBound>, Vec<(Temp, Expr)>, Vec<Expr>, bool)> {
        let mut out_bounds = Vec::with_capacity(bounds.len());
        let mut upfront = Vec::new();
        let mut nonempty_guards = Vec::new();
        let mut changed = false;

        for b in bounds {
            let locals = b.vars.locals();
            let used: Vec<LocalId> = locals.iter().copied().filter(|&l| var_used(l)).collect();
            if used.is_empty() {
                if self.const_infallible_nonempty_bound(&b.vars, &b.set, env) {
                    changed = true;
                    continue;
                }
                if allow_runtime_elide {
                    let s_ref = self.prelower_domain(&b.set, env, st, &mut upfront);
                    if !self.is_valid_opt_domain(&s_ref) {
                        return None;
                    }
                    let tuple_ok = match &b.vars {
                        BoundVars::Many(_) => true,
                        BoundVars::Tuple(ls) => self.shape_has_tuple_elems(&s_ref, ls.len()),
                    };
                    if tuple_ok {
                        if let Some(ne) = self.bound_nonempty(&s_ref) {
                            nonempty_guards.push(ne);
                            changed = true;
                            continue;
                        }
                    }
                    out_bounds.push(OptBound { vars: b.vars.clone(), set_hir: b.set.clone(), prelowered: Some(s_ref) });
                    continue;
                }
            }
            let vars = match &b.vars {
                BoundVars::Many(ls) if used.len() < ls.len() && !used.is_empty() => {
                    changed = true;
                    BoundVars::Many(used)
                }
                _ => b.vars.clone(),
            };
            let prelowered = if allow_runtime_elide {
                let s_ref = self.prelower_domain(&b.set, env, st, &mut upfront);
                if !self.is_valid_opt_domain(&s_ref) {
                    return None;
                }
                Some(s_ref)
            } else {
                None
            };
            out_bounds.push(OptBound { vars, set_hir: b.set.clone(), prelowered });
        }
        if allow_runtime_elide && nonempty_guards.is_empty() {
            return None;
        }
        Some((out_bounds, upfront, nonempty_guards, changed))
    }

    /// Recursively apply outer hoisting (Rewrite 2), multi-bound partial
    /// hoisting, and single-bound subset domain narrowing (Rewrite 3).
    #[allow(clippy::too_many_arguments)]
    fn lower_opt_quant(
        &mut self,
        kind: QuantKind,
        bounds: &[OptBound],
        items: &[FlatItem],
        span: tlx_front::ast::Span,
        env: &LEnv,
        st: &St,
        changed_so_far: bool,
    ) -> Option<Expr> {
        // Step 1: Hoist items independent of all `bounds` locals.
        let all_locals: Vec<LocalId> = bounds.iter().flat_map(|b| b.vars.locals().iter().copied()).collect();
        let has_inv = items.iter().any(|it| !self.item_uses_any(&it.expr, &all_locals));
        if has_inv {
            if let Some(out) = self.try_hoist_outer_invariants(kind, bounds, items, &all_locals, span, env, st) {
                return Some(out);
            }
        }

        // Step 2: Multi-bound partial hoisting (peel one outer bound and recurse).
        if bounds.len() >= 2 && items.len() >= 2 {
            if let Some(out) = self.try_peel_multi_bound(kind, bounds, items, span, env, st) {
                return Some(out);
            }
        }

        // Step 3: Single-bound encoded subset domain narrowing (`BigSet -> SmallSet`).
        if bounds.len() == 1 && !items.is_empty() {
            if let Some(out) = self.try_narrow_subset_bound(kind, &bounds[0], items, env, st) {
                return Some(out);
            }
        }

        // Base case: emit simplified quantifier or decline if nothing changed.
        if !changed_so_far {
            return None;
        }
        if bounds.iter().all(|b| b.prelowered.is_none()) {
            let hir_bounds: Vec<hir::Bound> = bounds.iter().map(|b| hir::Bound { vars: b.vars.clone(), set: b.set_hir.clone() }).collect();
            let rebuilt = rebuild_flat_items(kind, items, span);
            return self.quant_expr_plain(kind, &hir_bounds, &rebuilt, env, st);
        }
        self.lower_prelowered_quant(kind, bounds, items, env, st)
    }

    /// Rewrite 2 (outer level): hoist leading items independent of `all_locals`
    /// (and later total independent items when all earlier dependent items are
    /// total) outside `bounds`, guarded by `nonempty(bounds)`.
    #[allow(clippy::too_many_arguments)]
    fn try_hoist_outer_invariants(
        &mut self,
        kind: QuantKind,
        bounds: &[OptBound],
        items: &[FlatItem],
        all_locals: &[LocalId],
        span: tlx_front::ast::Span,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let mark = self.frame.snapshot();
        let (pre_bounds, upfront, nonempty_guards) = self.prepare_nonempty_bounds(bounds, env, st)?;

        let mut hoisted = Vec::new();
        let mut remaining: Vec<FlatItem> = Vec::with_capacity(items.len());
        let mut seen_dep = false;
        let mut prefix_total_checked: Option<bool> = None;

        for it in items {
            if !self.item_uses_any(&it.expr, all_locals) {
                if !seen_dep {
                    hoisted.push(self.lower_flat_item(it, env, st));
                    continue;
                }
                // Later invariant item: safe to hoist only if both this item
                // and every preceding dependent item are provably total.
                let cand_mark = self.frame.snapshot();
                let cand = self.lower_flat_item(it, env, st);
                if self.total_filter_predicate(&cand) {
                    let earlier_total =
                        *prefix_total_checked.get_or_insert_with(|| self.items_total_under_bounds(&pre_bounds, &remaining, env, st));
                    if earlier_total {
                        hoisted.push(cand);
                        continue;
                    }
                }
                self.frame.restore(cand_mark);
                // Either `cand` itself is fallible or the existing prefix is
                // already fallible; either way, no later item may hoist past it.
                prefix_total_checked = Some(false);
                remaining.push(it.clone());
            } else {
                seen_dep = true;
                if prefix_total_checked != Some(false) {
                    prefix_total_checked = None;
                }
                remaining.push(it.clone());
            }
        }
        if hoisted.is_empty() {
            self.frame.restore(mark);
            return None;
        }
        let inner = if remaining.is_empty() {
            bool_lit(kind == QuantKind::Exists)
        } else {
            self.lower_opt_quant(kind, &pre_bounds, &remaining, span, env, st, true)?
        };
        let mut out = combine_items_with(kind, hoisted, inner);
        out = combine_guards(kind, nonempty_guards, out);
        Some(let_in(upfront.into_iter().rev(), out))
    }

    /// Multi-bound partial hoisting: peel one bound `pick` into an outer loop
    /// and recurse on the remaining bounds so guards depending only on `pick`
    /// hoist out of the inner loops.
    fn try_peel_multi_bound(
        &mut self,
        kind: QuantKind,
        bounds: &[OptBound],
        items: &[FlatItem],
        span: tlx_front::ast::Span,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let last = bounds.len() - 1;
        // Candidate A: peel the outermost loop (`last`) without reordering
        // (only for `Many` binders so an empty inner bound cannot be bypassed
        // by a tuple-destructuring error on `last`).
        let last_locals = bounds[last].vars.locals();
        let rest_last_locals: Vec<LocalId> = bounds[..last].iter().flat_map(|b| b.vars.locals().iter().copied()).collect();
        let can_hoist_from_last = matches!(bounds[last].vars, BoundVars::Many(_))
            && items.iter().any(|it| self.item_uses_any(&it.expr, last_locals) && !self.item_uses_any(&it.expr, &rest_last_locals));

        let pick = if can_hoist_from_last {
            Some(last)
        } else {
            // Candidate B: peel an earlier bound when the whole quantifier is
            // provably total (iteration order cannot observe any error).
            let candidate = (0..last).find(|&i| {
                if !matches!(bounds[i].vars, BoundVars::Many(_)) {
                    return false;
                }
                let my_locals = bounds[i].vars.locals();
                let other_locals: Vec<LocalId> =
                    bounds.iter().enumerate().filter(|&(j, _)| j != i).flat_map(|(_, b)| b.vars.locals().iter().copied()).collect();
                items.iter().any(|it| self.item_uses_any(&it.expr, my_locals) && !self.item_uses_any(&it.expr, &other_locals))
            });
            match candidate {
                Some(i) if self.quant_fully_total(bounds, items, env, st) => Some(i),
                _ => None,
            }
        }?;

        let mark = self.frame.snapshot();
        // Evaluate ALL domains left-to-right in the outer environment first.
        let mut upfront = Vec::new();
        let mut pre: Vec<OptBound> = Vec::with_capacity(bounds.len());
        for b in bounds {
            let s_ref = match &b.prelowered {
                Some(s) => s.clone(),
                None => self.prelower_domain(&b.set_hir, env, st, &mut upfront),
            };
            if !self.is_valid_opt_domain(&s_ref) {
                self.frame.restore(mark);
                return None;
            }
            pre.push(OptBound { vars: b.vars.clone(), set_hir: b.set_hir.clone(), prelowered: Some(s_ref) });
        }

        let outer = pre.remove(pick);
        let outer_set = outer.prelowered.clone().expect("prelowered");
        let mut src = self.typed_iter_policy(outer_set.clone(), sets::OrderPolicy::OrderInsensitive);
        if pick == last && !src.in_tlc_order && !self.quant_fully_total(bounds, items, env, st) {
            src = self.typed_iter_policy(outer_set, sets::OrderPolicy::TlcOrder);
        }
        let (iter_set, ety) = (src.expr, src.ty);
        if !self.bound_is_valid_set(&iter_set) {
            self.frame.restore(mark);
            return None;
        }
        let mut outer_slots = Vec::new();
        let mut env2 = env.clone();
        if self.push_quant_slots(&outer.vars, iter_set, ety, &mut env2, &mut outer_slots).is_none() {
            self.frame.restore(mark);
            return None;
        }
        // Only commit the peel if the inner bounds actually simplify (hoist or
        // narrow); otherwise fall back cleanly without changing loop nesting.
        let Some(inner) = self.lower_opt_quant(kind, &pre, items, span, &env2, st, false) else {
            self.frame.restore(mark);
            return None;
        };
        let looped = wrap_quant_slots(kind, &outer_slots, inner);
        Some(let_in(upfront.into_iter().rev(), looped))
    }

    /// Rewrite 3: narrow `\E x \in BigSet : (x \in SmallSet) /\ Rest(x)` (and
    /// dual `\A x \in BigSet : (x \in SmallSet) => Rest(x)`) to iterate
    /// `SmallSet` directly when sound and profitable.
    fn try_narrow_subset_bound(&mut self, kind: QuantKind, bound: &OptBound, items: &[FlatItem], env: &LEnv, st: &St) -> Option<Expr> {
        let BoundVars::Many(ls) = &bound.vars else { return None };
        let [x] = ls.as_slice() else { return None };
        let small_hir = self.match_lead_subset_guard(kind, *x, &items[0])?;
        if local_used_in_body(&self.ip.prog, &small_hir, *x)
            || self.hir_volatile(&small_hir, env, 0)
            || self.expr_makes_strings(&small_hir, env)
        {
            return None;
        }

        let mark = self.frame.snapshot();
        let Some(big) = self.classify_big_set(bound, env, st) else {
            self.frame.restore(mark);
            return None;
        };
        // Evaluate `BigSet` upfront (preserving domain evaluation order),
        // then evaluate `SmallSet`.
        let (big_ref, big_bind) = self.share(big.expr.clone());
        let small_raw = self.extensional_set_expr(&small_hir, env, st);
        let Some((small_elem, small_max_card)) = self.encoded_set_elem_and_card(&small_raw) else {
            self.frame.restore(mark);
            return None;
        };
        let small_is_const = matches!(&*small_raw.kind, ExprKind::Const(_) | ExprKind::ConstWords(_));
        let small_bitset_words = bitset_universe(&small_elem).map(|u| u.div_ceil(64) as usize);
        let profitable = if big.is_const && !small_is_const {
            // Layout headroom can widen a dynamic runtime set's `Shape::Set`
            // universe/max_card beyond `|BigSet|`, while iterating a runtime
            // bitset/sorted-set visits only its live elements.
            big.max_card >= 2
                && (small_max_card <= big.max_card.saturating_mul(4) || small_bitset_words.is_some_and(|w| w <= 4 && w * 2 <= big.max_card))
        } else {
            small_max_card < big.max_card
        };
        if !profitable || !self.big_comparable_with(&big, &small_elem) {
            self.frame.restore(mark);
            return None;
        }
        let (small_ref, small_bind) = self.share(small_raw);
        // Sound under `OrderInsensitive`: `in_big` is verified total below, and
        // `rest_ir` is accepted only when either `rest_ir` is total or
        // `order_safe(&small_elem)` already holds.
        let small_src = self.typed_iter_policy(small_ref.clone(), sets::OrderPolicy::OrderInsensitive);
        let (small_iter, small_ety) = (small_src.expr, small_src.ty);
        if !small_iter.is_typed_source() {
            self.frame.restore(mark);
            return None;
        }

        let t = self.iter_temp(small_ety, &small_iter);
        let env2 = env.bind(*x, LBind::Ir(temp_ref(small_ety, t)));
        let in_big = self.member_lowered(temp_ref(small_ety, t), None, big_ref.clone(), env, st);
        if in_big.ty != Ty::Bool || !self.total_filter_predicate(&in_big) {
            self.frame.restore(mark);
            return None;
        }

        let rest_items = &items[1..];
        let rest_ir = if rest_items.is_empty() {
            None
        } else {
            let lowered: Vec<Expr> = rest_items.iter().map(|it| self.lower_flat_item(it, &env2, st)).collect();
            let combined = match kind {
                QuantKind::Exists => and(lowered),
                QuantKind::Forall => or(lowered),
            };
            let order_ok = self.total_filter_predicate(&combined) || (crate::encoded_order::order_safe(&small_elem) && big.in_tlc_order);
            if !order_ok {
                self.frame.restore(mark);
                return None;
            }
            Some(combined)
        };

        let in_big_always_true = matches!(&*in_big.kind, ExprKind::Const(Value::Bool(true)));
        let narrowed = match (kind, in_big_always_true, rest_ir) {
            (QuantKind::Exists, true, None) => match self.nonempty(small_ref) {
                Some(ne) => ne,
                None => Expr::new(Ty::Bool, ExprKind::Exists { bind: t, set: small_iter, body: bool_lit(true) }),
            },
            (QuantKind::Forall, true, None) => match self.nonempty(small_ref) {
                Some(ne) => not(ne),
                None => Expr::new(Ty::Bool, ExprKind::Forall { bind: t, set: small_iter, body: bool_lit(false) }),
            },
            (QuantKind::Exists, true, Some(r)) => Expr::new(Ty::Bool, ExprKind::Exists { bind: t, set: small_iter, body: r }),
            (QuantKind::Forall, true, Some(r)) => Expr::new(Ty::Bool, ExprKind::Forall { bind: t, set: small_iter, body: r }),
            (QuantKind::Exists, false, None) => Expr::new(Ty::Bool, ExprKind::Exists { bind: t, set: small_iter, body: in_big }),
            (QuantKind::Forall, false, None) => Expr::new(Ty::Bool, ExprKind::Forall { bind: t, set: small_iter, body: not(in_big) }),
            (QuantKind::Exists, false, Some(r)) => {
                Expr::new(Ty::Bool, ExprKind::Exists { bind: t, set: small_iter, body: and(vec![in_big, r]) })
            }
            (QuantKind::Forall, false, Some(r)) => {
                Expr::new(Ty::Bool, ExprKind::Forall { bind: t, set: small_iter, body: or(vec![not(in_big), r]) })
            }
        };

        // Guard evaluating `SmallSet` by `nonempty(BigSet)` when `BigSet` is
        // not statically non-empty (so an empty `BigSet` never evaluates a
        // potentially fallible `SmallSet`).
        let guarded_small = let_in(small_bind, narrowed);
        let guarded = if big.always_nonempty {
            guarded_small
        } else {
            let Some(big_ne) = self.bound_nonempty(&big_ref) else {
                self.frame.restore(mark);
                return None;
            };
            match kind {
                QuantKind::Exists => and(vec![big_ne, guarded_small]),
                QuantKind::Forall => or(vec![not(big_ne), guarded_small]),
            }
        };
        Some(let_in(big_bind, guarded))
    }

    /// Lower a quantifier whose domains may already have been evaluated
    /// upfront via the shared `quant_loops_with` builder in `expr.rs`.
    fn lower_prelowered_quant(&mut self, kind: QuantKind, bounds: &[OptBound], items: &[FlatItem], env: &LEnv, st: &St) -> Option<Expr> {
        let raw_sets: Vec<Expr> = bounds
            .iter()
            .map(|b| match &b.prelowered {
                Some(s) => s.clone(),
                None => self.extensional_set_expr(&b.set_hir, env, st),
            })
            .collect();
        let mut srcs: Vec<sets::IterSource> =
            raw_sets.iter().map(|s| self.typed_iter_policy(s.clone(), sets::OrderPolicy::OrderInsensitive)).collect();
        if !srcs.iter().all(|s| s.in_tlc_order) && !self.items_total_under_bounds(bounds, items, env, st) {
            srcs = raw_sets.into_iter().map(|s| self.typed_iter_policy(s, sets::OrderPolicy::TlcOrder)).collect();
        }
        let bound_sets: Vec<(BoundVars, (Expr, Ty))> = bounds.iter().zip(srcs).map(|(b, s)| (b.vars.clone(), (s.expr, s.ty))).collect();
        self.quant_loops_with(kind, bound_sets, env, |this, env2| {
            let body_exprs: Vec<Expr> = items.iter().map(|it| this.lower_flat_item(it, env2, st)).collect();
            match kind {
                QuantKind::Exists => and(body_exprs),
                QuantKind::Forall => or(body_exprs),
            }
        })
    }

    // ---- helpers ----

    fn flatten_quant_body(&self, kind: QuantKind, e: &hir::Expr, depth: usize) -> Vec<FlatItem> {
        let mut out = Vec::new();
        self.flatten_into(kind, e, depth, &mut out);
        out
    }

    fn flatten_into(&self, kind: QuantKind, e: &hir::Expr, depth: usize, out: &mut Vec<FlatItem>) {
        if depth > 8 {
            out.push(FlatItem { expr: e.clone(), negated: false });
            return;
        }
        // Peel 0-ary non-LET pure definitions (cannot capture local binders).
        if let H::Apply { op: OpRef::Def(d), args } = &*e.kind {
            if args.is_empty() {
                let rd = self.ip.redirect_def(*d);
                if !self.ip.prog.def_is_let(rd)
                    && !self.ip.has_def_value(rd)
                    && self.ip.prog.defs[rd.idx()].builtin.is_none()
                    && !self.ip.is_recursive(rd)
                    && !self.inline_stack.contains(&rd)
                {
                    if let DefKind::Op(body) = &self.ip.prog.defs[rd.idx()].kind {
                        self.flatten_into(kind, body, depth + 1, out);
                        return;
                    }
                }
            }
        }
        match (kind, &*e.kind) {
            (QuantKind::Exists, H::And(es)) => {
                for c in es {
                    self.flatten_into(kind, c, depth + 1, out);
                }
            }
            (QuantKind::Forall, H::Or(es)) => {
                for d in es {
                    self.flatten_into(kind, d, depth + 1, out);
                }
            }
            (QuantKind::Forall, H::Builtin { op: B::Implies, args }) if args.len() == 2 => {
                self.flatten_negated_conjuncts(&args[0], depth + 1, out);
                self.flatten_into(kind, &args[1], depth + 1, out);
            }
            _ => out.push(FlatItem { expr: e.clone(), negated: false }),
        }
    }

    fn flatten_negated_conjuncts(&self, e: &hir::Expr, depth: usize, out: &mut Vec<FlatItem>) {
        if depth <= 8 {
            if let H::And(es) = &*e.kind {
                for c in es {
                    self.flatten_negated_conjuncts(c, depth + 1, out);
                }
                return;
            }
        }
        out.push(FlatItem { expr: e.clone(), negated: true });
    }

    fn lower_flat_item(&mut self, it: &FlatItem, env: &LEnv, st: &St) -> Expr {
        let e = self.bool_expr(&it.expr, env, st);
        if it.negated {
            not(e)
        } else {
            e
        }
    }

    fn item_uses_any(&self, e: &hir::Expr, locals: &[LocalId]) -> bool {
        locals.iter().any(|&l| local_used_in_body(&self.ip.prog, e, l))
    }

    fn match_lead_subset_guard(&self, kind: QuantKind, x: LocalId, item: &FlatItem) -> Option<hir::Expr> {
        let is_x = |e: &hir::Expr| matches!(&*e.kind, H::Local(l) if *l == x);
        match kind {
            QuantKind::Exists if !item.negated => match &*item.expr.kind {
                H::Builtin { op: B::In, args } if args.len() == 2 && is_x(&args[0]) => Some(args[1].clone()),
                _ => None,
            },
            QuantKind::Forall if item.negated => match &*item.expr.kind {
                H::Builtin { op: B::In, args } if args.len() == 2 && is_x(&args[0]) => Some(args[1].clone()),
                _ => None,
            },
            QuantKind::Forall if !item.negated => match &*item.expr.kind {
                H::Builtin { op: B::NotIn, args } if args.len() == 2 && is_x(&args[0]) => Some(args[1].clone()),
                H::Builtin { op: B::Not, args } if args.len() == 1 => match &*args[0].kind {
                    H::Builtin { op: B::In, args: in_args } if in_args.len() == 2 && is_x(&in_args[0]) => Some(in_args[1].clone()),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// Prelower domains (if needed) and verify every bound is tuple-safe and
    /// provides a cheap nonemptiness check.
    fn prepare_nonempty_bounds(
        &mut self,
        bounds: &[OptBound],
        env: &LEnv,
        st: &St,
    ) -> Option<(Vec<OptBound>, Vec<(Temp, Expr)>, Vec<Expr>)> {
        let all_const_nonempty =
            bounds.iter().all(|b| b.prelowered.is_none() && self.const_infallible_nonempty_bound(&b.vars, &b.set_hir, env));
        if all_const_nonempty {
            return Some((bounds.to_vec(), Vec::new(), Vec::new()));
        }
        let mut out_bounds = Vec::with_capacity(bounds.len());
        let mut upfront = Vec::new();
        let mut nonempty_guards = Vec::new();
        for b in bounds {
            if b.prelowered.is_none() && self.const_infallible_nonempty_bound(&b.vars, &b.set_hir, env) {
                out_bounds.push(b.clone());
                continue;
            }
            let s_ref = match &b.prelowered {
                Some(s) => s.clone(),
                None => self.prelower_domain(&b.set_hir, env, st, &mut upfront),
            };
            let tuple_ok = match &b.vars {
                BoundVars::Many(_) => true,
                BoundVars::Tuple(ls) => self.shape_has_tuple_elems(&s_ref, ls.len()),
            };
            if !tuple_ok {
                return None;
            }
            if !self.const_infallible_nonempty_bound(&b.vars, &b.set_hir, env) {
                nonempty_guards.push(self.bound_nonempty(&s_ref)?);
            }
            out_bounds.push(OptBound { vars: b.vars.clone(), set_hir: b.set_hir.clone(), prelowered: Some(s_ref) });
        }
        Some((out_bounds, upfront, nonempty_guards))
    }

    /// Conservative check: all `items` are `total_filter_predicate` when
    /// evaluated under `bounds` (run inside a temporary frame snapshot).
    fn items_total_under_bounds(&mut self, bounds: &[OptBound], items: &[FlatItem], env: &LEnv, st: &St) -> bool {
        let mark = self.frame.snapshot();
        let prev_unwind = self.expr_unwind;
        let ok = (|| -> Option<bool> {
            let mut env2 = env.clone();
            let mut slots = Vec::new();
            for b in bounds {
                let s = match &b.prelowered {
                    Some(s) => s.clone(),
                    None => self.extensional_set_expr(&b.set_hir, env, st),
                };
                let iter_src = self.typed_iter_policy(s, sets::OrderPolicy::OrderInsensitive);
                let (iter_s, ety) = (iter_src.expr, iter_src.ty);
                if self.expr_unwind || !self.is_total_iter_source(&iter_s) {
                    return Some(false);
                }
                self.push_quant_slots(&b.vars, iter_s, ety, &mut env2, &mut slots)?;
            }
            let all_ok = items.iter().all(|it| {
                let lowered = self.lower_flat_item(it, &env2, st);
                if self.expr_unwind {
                    return false;
                }
                let probe = wrap_quant_slots(QuantKind::Forall, &slots, lowered);
                self.total_filter_predicate(&probe)
            });
            Some(all_ok)
        })()
        .unwrap_or(false);
        self.expr_unwind = prev_unwind;
        self.frame.restore(mark);
        ok
    }

    /// Whether the entire quantifier (`bounds` + `items`) is provably total so
    /// binder loop order cannot observe any error.
    fn quant_fully_total(&mut self, bounds: &[OptBound], items: &[FlatItem], env: &LEnv, st: &St) -> bool {
        self.items_total_under_bounds(bounds, items, env, st)
    }

    fn classify_big_set(&mut self, bound: &OptBound, env: &LEnv, st: &St) -> Option<SetInfo> {
        if let Some(v) = self.const_value(&bound.set_hir, env) {
            let (card, elem_opt, in_tlc_order) = self.check_const_infallible_set(&v)?;
            let expr = match &bound.prelowered {
                Some(s) => s.clone(),
                None => const_expr(v.clone()),
            };
            return Some(SetInfo {
                expr,
                elem: elem_opt,
                max_card: usize::try_from(card).unwrap_or(usize::MAX),
                is_const: true,
                const_val: Some(v),
                always_nonempty: card > 0,
                in_tlc_order,
            });
        }
        let s = match &bound.prelowered {
            Some(s) => s.clone(),
            None => self.extensional_set_expr(&bound.set_hir, env, st),
        };
        let (elem, max_card) = self.encoded_set_elem_and_card(&s)?;
        let in_tlc_order = crate::encoded_order::order_safe(&elem);
        Some(SetInfo { expr: s, elem: Some(elem), max_card, is_const: false, const_val: None, always_nonempty: false, in_tlc_order })
    }

    fn encoded_set_elem_and_card(&self, s: &Expr) -> Option<(Shape, usize)> {
        if let Some(m) = self.peel_sorted_map_domain(s) {
            let (key, _, max_card, _, _) = self.sorted_map_info(m.ty)?;
            return Some((key, max_card));
        }
        let Shape::Set { elem, max_card, .. } = self.shape_of(s.ty)? else { return None };
        let cap = bitset_universe(elem).and_then(|u| usize::try_from(u).ok()).map_or(*max_card, |u| (*max_card).min(u));
        Some(((**elem).clone(), cap))
    }

    fn big_comparable_with(&self, big: &SetInfo, small_elem: &Shape) -> bool {
        if let Some(ref big_elem) = big.elem {
            return typed::shapes_comparable(big_elem, small_elem);
        }
        let Some(ref v) = big.const_val else { return false };
        if matches!(v, Value::Interval(..)) {
            return typed::shapes_comparable(&Shape::Int { lo: 0, hi: 0 }, small_elem);
        }
        if big.max_card <= MAX_CONST_CHECK_CARD as usize {
            if let Ok(elems) = consts::with_const_fuel(|| tlx_value::ops::enumerate(v)) {
                return elems.iter().all(|e| consts::with_const_fuel(|| e.normalize()).is_ok_and(|n| typed::comparable(small_elem, &n)));
            }
        }
        false
    }

    /// Evaluate `set_hir` once upfront into `upfront` while preserving
    /// top-level `SortedMapDom` and `DotDot` forms so `nonempty`, `typed_iter_in`,
    /// and `member_lowered` keep their native fast paths.
    fn prelower_domain(&mut self, set_hir: &hir::Expr, env: &LEnv, st: &St, upfront: &mut Vec<(Temp, Expr)>) -> Expr {
        let s = self.extensional_set_expr(set_hir, env, st);
        if let Some(m) = self.peel_sorted_map_domain(&s) {
            let (m_ref, bind) = self.share(m);
            upfront.extend(bind);
            return Expr::new(s.ty, ExprKind::SortedMapDom(m_ref));
        }
        if !self.ip.is_builtin_overridden(B::DotDot) {
            if let ExprKind::ValOp { op: B::DotDot, args } = &*s.kind {
                if args.len() == 2 {
                    if let (Ok(lo), Ok(hi)) = (self.as_int(args[0].clone()), self.as_int(args[1].clone())) {
                        let (lo_ref, b1) = self.share(lo);
                        let (hi_ref, b2) = self.share(hi);
                        upfront.extend(b1);
                        upfront.extend(b2);
                        return Expr::new(Ty::Val, ExprKind::ValOp { op: B::DotDot, args: vec![to_val(lo_ref), to_val(hi_ref)] });
                    }
                }
            }
        }
        let (s_ref, bind) = self.share(s);
        upfront.extend(bind);
        s_ref
    }

    /// Whether `s` (a prelowered or lowered domain expression) is statically
    /// known to be a valid finite enumerable set that cannot fail enumeration
    /// at runtime.
    fn is_valid_opt_domain(&self, s: &Expr) -> bool {
        if let Some(m) = self.peel_sorted_map_domain(s) {
            if self.sorted_map_info(m.ty).is_some() {
                return true;
            }
        }
        if !self.ip.is_builtin_overridden(B::DotDot) {
            if let ExprKind::ValOp { op: B::DotDot, args } = &*s.kind {
                if args.len() == 2 && args.iter().all(|a| self.as_int(a.clone()).is_ok()) {
                    return true;
                }
            }
        }
        match &*s.kind {
            ExprKind::Const(v) => self.check_const_infallible_set(v).is_some(),
            ExprKind::RefElems(_) => false,
            _ => self.bound_is_valid_set(s),
        }
    }

    fn bound_nonempty(&mut self, s: &Expr) -> Option<Expr> {
        if let Some(ne) = self.nonempty(s.clone()) {
            return Some(ne);
        }
        match &*s.kind {
            ExprKind::ConstElems { count, .. } => Some(bool_lit(*count > 0)),
            ExprKind::IntRange(lo, hi) => Some(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, lo.clone(), hi.clone()))),
            ExprKind::ValOp { op: B::DotDot, args } if !self.ip.is_builtin_overridden(B::DotDot) && args.len() == 2 => {
                let lo = self.as_int(args[0].clone()).ok()?;
                let hi = self.as_int(args[1].clone()).ok()?;
                Some(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, lo, hi)))
            }
            _ => None,
        }
    }

    fn shape_has_tuple_elems(&self, s: &Expr, arity: usize) -> bool {
        match self.encoded_set_elem_and_card(s) {
            Some((Shape::Tuple(es), _)) => es.len() == arity,
            _ => false,
        }
    }

    /// Whether `set_hir` is a constant infallible non-empty set whose elements
    /// match `vars` (including tuple arity for `BoundVars::Tuple`).
    fn const_infallible_nonempty_bound(&self, vars: &BoundVars, set_hir: &hir::Expr, env: &LEnv) -> bool {
        let Some(v) = self.const_value(set_hir, env) else { return false };
        let Some((card, _, _)) = self.check_const_infallible_set(&v) else { return false };
        if card <= 0 {
            return false;
        }
        match vars {
            BoundVars::Many(_) => true,
            BoundVars::Tuple(ls) => {
                if card > MAX_CONST_CHECK_CARD {
                    return false;
                }
                consts::with_const_fuel(|| tlx_value::ops::enumerate(&v))
                    .is_ok_and(|es| es.iter().all(|e| matches!(e, Value::Tuple(ts) if ts.len() == ls.len())))
            }
        }
    }

    /// Verify that constant value `v` is a valid set that enumerates cleanly
    /// without runtime error, returning `(cardinality, optional_elem_shape,
    /// in_tlc_order)`.
    fn check_const_infallible_set(&self, v: &Value) -> Option<(i64, Option<Shape>, bool)> {
        if !v.is_set() || consts::with_const_fuel(|| tlx_value::ops::materialization_error(v)).is_some() {
            return None;
        }
        match v {
            Value::Set(es) => {
                let elem = if es.is_empty() { None } else { self.fit_shape(es) };
                Some((es.len() as i64, elem, true))
            }
            Value::Interval(lo, hi) => {
                let card = if hi < lo {
                    0
                } else {
                    let span = hi.checked_sub(*lo)?.checked_add(1)?;
                    if span > tlx_value::limits::growth_limit() {
                        return None;
                    }
                    span
                };
                Some((card, Some(Shape::Int { lo: *lo, hi: *hi }), true))
            }
            Value::LazySet(ls) => {
                let card = consts::with_const_fuel(|| tlx_value::ops::cardinality(v)).ok()?;
                if card > MAX_CONST_CHECK_CARD {
                    // Only accept large lazy sets known to be structurally
                    // infallible (no predicates/maps that can error).
                    return match ls.as_ref() {
                        LazySet::Enum(es) => Some((card, self.fit_shape(es), false)),
                        _ => None,
                    };
                }
                let elems = consts::with_const_fuel(|| tlx_value::ops::enumerate(v)).ok()?;
                let elem = if elems.is_empty() { None } else { self.fit_shape(&elems) };
                Some((card, elem, false))
            }
            _ => None,
        }
    }
}

fn combine_guards(kind: QuantKind, guards: Vec<Expr>, inner: Expr) -> Expr {
    if guards.is_empty() {
        return inner;
    }
    match kind {
        QuantKind::Exists => {
            let mut xs = guards;
            xs.push(inner);
            and(xs)
        }
        QuantKind::Forall => {
            let mut xs: Vec<Expr> = guards.into_iter().map(not).collect();
            xs.push(inner);
            or(xs)
        }
    }
}

fn combine_items_with(kind: QuantKind, mut items: Vec<Expr>, tail: Expr) -> Expr {
    items.push(tail);
    match kind {
        QuantKind::Exists => and(items),
        QuantKind::Forall => or(items),
    }
}

fn rebuild_flat_items(kind: QuantKind, items: &[FlatItem], span: tlx_front::ast::Span) -> hir::Expr {
    let mut exprs: Vec<hir::Expr> = items
        .iter()
        .map(|it| {
            if it.negated {
                hir::Expr::new(H::Builtin { op: B::Not, args: vec![it.expr.clone()] }, it.expr.span)
            } else {
                it.expr.clone()
            }
        })
        .collect();
    if exprs.is_empty() {
        return hir::Expr::new(H::Bool(kind == QuantKind::Exists), span);
    }
    if exprs.len() == 1 {
        return exprs.pop().unwrap();
    }
    match kind {
        QuantKind::Exists => hir::Expr::new(H::And(exprs), span),
        QuantKind::Forall => hir::Expr::new(H::Or(exprs), span),
    }
}

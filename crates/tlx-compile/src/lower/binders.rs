//! Tuple binders `<<x, y, ...>> \in S` and independent multi-bound `SetMap`
//! slot preparation (shared by `union_map_quant`, `big_union_set_map`, and
//! `typed_set_map`): locals are bound to typed elements, with static tuple
//! projections or runtime sequence-length checks and TLC `ContextEnumerator`
//! empty-domain short-circuiting.

use tlx_sema::hir::{self, BoundVars, LocalId};
use tlx_value::Value;

use super::*;

/// Error of a tuple binder bound to a value of another kind / length.
pub(super) const TUPLE_BINDER: &str = "A tuple binder was bound to a value that is not a tuple of its length.";

/// Prepared independent `SetMap` bounds shared across `union_map_quant`,
/// `big_union_set_map`, and `typed_set_map`.
pub(super) struct PreparedMapSlots {
    /// Hoisted domain sub-expressions evaluated left-to-right before any loop.
    pub(super) upfront: Vec<(Temp, Expr)>,
    /// Validated, hoisted `(vars, set, elem_ty)` bounds in declaration order.
    pub(super) lowered: Vec<(BoundVars, Expr, Ty)>,
    /// Expanded `(bind_temp, iter_set, tuple_check)` loop slots (first slot
    /// innermost, matching TLC's `ContextEnumerator`).
    pub(super) slots: Vec<(Temp, Expr, Option<Expr>)>,
    /// Environment extending the outer `SetMap` env with every bound local.
    pub(super) env_map: LEnv,
    /// Conservative upper bound on the Cartesian product of domain iterations.
    pub(super) total_iters: usize,
    /// Whether every bound domain already iterated in exact TLC order.
    pub(super) all_in_tlc_order: bool,
}

impl Lowerer<'_> {
    /// The components of the typed element `x` (trivial, e.g. a temp) for a
    /// tuple binder of `n` locals, and the check that `x` is a tuple of
    /// length `n` (None: statically true). None if `x` has no typed
    /// components.
    pub(super) fn tuple_parts(&mut self, n: usize, x: &Expr) -> Option<(Vec<Expr>, Option<Expr>)> {
        match self.shape_of(x.ty)?.clone() {
            Shape::Tuple(parts) if parts.len() == n => {
                let fl = FieldLayout::of_shapes(parts.iter());
                let mut out = Vec::with_capacity(n);
                for (p, &loc) in parts.iter().zip(fl.locs.iter()) {
                    let psid = self.sid(p);
                    out.push(Expr::new(Ty::Enc(psid), ExprKind::Slice { base: x.clone(), loc }));
                }
                Some((out, None))
            }
            Shape::Seq { elem, max_len } if max_len >= n && n > 0 => {
                let esid = self.sid(&elem);
                let slot = SlotLayout::of(&elem);
                let out = (1..=n as i64)
                    .map(|i| Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: x.clone(), arg: int_lit(i), slot }))
                    .collect();
                let len = Expr::new(Ty::Int, ExprKind::SeqLen(x.clone()));
                Some((out, Some(eq(len, int_lit(n as i64)))))
            }
            _ => None,
        }
    }

    /// `env` with the locals of binder `vars` bound to element `x` (a
    /// single local, or the components of a tuple binder) and the check
    /// that a tuple binder fits `x` (None: statically true). None if a tuple
    /// binder cannot be bound to `x`'s representation.
    pub(super) fn bind_elem(&mut self, vars: &BoundVars, x: &Expr, env: &LEnv) -> Option<(LEnv, Option<Expr>)> {
        match vars {
            BoundVars::Many(ls) => {
                let [l] = &ls[..] else { return None };
                Some((env.bind(*l, LBind::Ir(x.clone())), None))
            }
            BoundVars::Tuple(ls) => {
                let (parts, check) = self.tuple_parts(ls.len(), x)?;
                let env2 = ls.iter().zip(parts).fold(env.clone(), |e, (l, p)| e.bind(*l, LBind::Ir(p)));
                Some((env2, check))
            }
        }
    }

    /// Upper bound on the elements of iteration source `ms`, falling back to
    /// `interval_span` for dynamic `IntRange(lo, hi)` bounds like `0..(n - 1)`.
    pub(super) fn bound_card(&mut self, ms: &Expr) -> Option<usize> {
        if let Some(n) = self.iter_bound(ms) {
            return Some(n);
        }
        if let ExprKind::IntRange(lo, hi) = &*ms.kind {
            return self.interval_span(lo, hi);
        }
        None
    }

    /// Expand one quantifier or `SetMap` binder `vars` over lowered domain
    /// `(set, ety)` into `(temp, set, tuple_check)` slots, updating `env`.
    pub(super) fn push_quant_slots(
        &mut self,
        vars: &BoundVars,
        set: Expr,
        ety: Ty,
        env: &mut LEnv,
        slots: &mut Vec<(Temp, Expr, Option<Expr>)>,
    ) -> Option<()> {
        match vars {
            BoundVars::Many(ls) => {
                for l in ls {
                    let t = self.iter_temp(ety, &set);
                    *env = env.bind(*l, LBind::Ir(temp_ref(ety, t)));
                    slots.push((t, set.clone(), None));
                }
            }
            BoundVars::Tuple(_) => {
                let t = self.temp(ety);
                let (e3, check) = self.bind_elem(vars, &temp_ref(ety, t), env)?;
                *env = e3;
                slots.push((t, set, check));
            }
        }
        Some(())
    }

    /// Allocate fresh iteration temps and bind `lowered` `SetMap` bounds over
    /// `base_env`, returning `(slots, env2)` in binding order.
    pub(super) fn bind_map_slots(
        &mut self,
        lowered: &[(BoundVars, Expr, Ty)],
        base_env: &LEnv,
    ) -> Option<(Vec<(Temp, Expr, Option<Expr>)>, LEnv)> {
        let mut slots = Vec::new();
        let mut env2 = base_env.clone();
        for (vars, set, ety) in lowered {
            self.push_quant_slots(vars, set.clone(), *ety, &mut env2, &mut slots)?;
        }
        Some((slots, env2))
    }

    /// Validate, hoist, and bind independent `SetMap` domains left-to-right,
    /// rejecting dependent later bounds and enforcing TLC's eager `-maxSetSize`
    /// product bound across all bound variables.
    ///
    /// When `hoist_single` is false, a single-bound, single-variable domain is
    /// kept inline (avoiding an extra `Let` wrapper when the caller visits the
    /// bound only once); multi-bound and multi-variable domains are always
    /// hoisted into `upfront` so every domain evaluates once left-to-right.
    pub(super) fn prepare_independent_map_slots(
        &mut self,
        map_bounds: &[hir::Bound],
        menv: &LEnv,
        st: &St,
        hoist_single: bool,
        policy: sets::OrderPolicy,
    ) -> Option<PreparedMapSlots> {
        if map_bounds.is_empty() {
            return None;
        }
        let multi = map_bounds.len() > 1;
        let mut bound_locals: Vec<LocalId> = Vec::new();
        let mut upfront = Vec::new();
        let mut lowered = Vec::with_capacity(map_bounds.len());
        let mut total_iters: usize = 1;
        let mut all_in_tlc_order = true;
        for mb in map_bounds {
            if bound_locals.iter().any(|&l| super::expr::local_uses(&self.ip.prog, &mb.set, l) > 0) {
                return None;
            }
            let raw = self.extensional_set_expr(&mb.set, menv, st);
            if self.expr_unwind {
                return None;
            }
            let src = self.typed_iter_policy(raw, policy);
            all_in_tlc_order &= src.in_tlc_order;
            let (ms, mety) = (src.expr, src.ty);
            if !self.bound_is_valid_set(&ms) || !ms.is_typed_source() {
                return None;
            }
            let card = self.bound_card(&ms)?;
            let mult = match &mb.vars {
                BoundVars::Many(ls) => {
                    if ls.is_empty() {
                        return None;
                    }
                    ls.len()
                }
                BoundVars::Tuple(_) => 1,
            };
            let mut next_card = total_iters;
            for _ in 0..mult {
                next_card = next_card.checked_mul(card)?;
            }
            total_iters = checked_set_op_card(&[Some(card)], Some(next_card), None)?;
            let ms = if hoist_single || multi || mult > 1 { self.hoist_valid_bound(ms, &mut upfront) } else { ms };
            lowered.push((mb.vars.clone(), ms, mety));
            match &mb.vars {
                BoundVars::Many(ls) | BoundVars::Tuple(ls) => bound_locals.extend_from_slice(ls),
            }
        }
        let (slots, env_map) = self.bind_map_slots(&lowered, menv)?;
        Some(PreparedMapSlots { upfront, lowered, slots, env_map, total_iters, all_in_tlc_order })
    }

    /// Lower an independent `SetMap` consumer with [`sets::OrderPolicy`]:
    /// tries `OrderInsensitive` first when `body_hir` is pure/string-free, and
    /// retries once with `TlcOrder` only if a bound was not already TLC-ordered
    /// and the lowered body is not provably total (including any tuple checks).
    pub(super) fn lower_independent_map_body<T>(
        &mut self,
        bounds: &[hir::Bound],
        body_hir: &hir::Expr,
        env: &LEnv,
        st: &St,
        hoist_single: bool,
        mut build: impl FnMut(&mut Self, PreparedMapSlots) -> Option<(T, bool)>,
    ) -> Option<T> {
        let hir_pure = self.hir_order_insensitive_pure(body_hir, env);
        let init_policy = if hir_pure { sets::OrderPolicy::OrderInsensitive } else { sets::OrderPolicy::TlcOrder };
        let mut retry_ordered = false;
        let first = self.try_speculative(|this| {
            let prepared = this.prepare_independent_map_slots(bounds, env, st, hoist_single, init_policy)?;
            let all_ordered = prepared.all_in_tlc_order;
            let checks_none = prepared.slots.iter().all(|(_, _, chk)| chk.is_none());
            let (out, body_total) = build(this, prepared)?;
            if hir_pure && !all_ordered && !(checks_none && body_total) {
                retry_ordered = true;
                return None;
            }
            Some(out)
        });
        if first.is_some() || !retry_ordered {
            return first;
        }
        self.try_speculative(|this| {
            let prepared = this.prepare_independent_map_slots(bounds, env, st, hoist_single, sets::OrderPolicy::TlcOrder)?;
            build(this, prepared).map(|(out, _)| out)
        })
    }

    /// Guard a multi-domain `SetMap` fold so any empty domain immediately
    /// produces `empty_val` without running outer tuple-destructuring checks or
    /// inner loops (matching TLC's `ContextEnumerator`).
    pub(super) fn guard_map_nonempty(
        &mut self,
        lowered: &[(BoundVars, Expr, Ty)],
        body: Expr,
        empty_val: impl FnOnce(&mut Self) -> Expr,
    ) -> Expr {
        if lowered.len() <= 1 {
            return body;
        }
        let mut checks = Vec::with_capacity(lowered.len());
        for (_, set, ety) in lowered {
            match &*set.kind {
                ExprKind::ConstElems { count: 0, .. } => return empty_val(self),
                ExprKind::ConstElems { count, .. } if *count > 0 => continue,
                ExprKind::ConstWords(ws) if self.is_bitset(set.ty) => {
                    if ws.iter().all(|&w| w == 0) {
                        return empty_val(self);
                    }
                    continue;
                }
                _ if matches!(self.shape_of(set.ty), Some(Shape::Set { elem, .. }) if matches!(&**elem, Shape::Never)) => {
                    return empty_val(self);
                }
                _ => {
                    let dummy = self.temp(*ety);
                    checks.push(Expr::new(Ty::Bool, ExprKind::Exists { bind: dummy, set: set.clone(), body: bool_lit(true) }));
                }
            }
        }
        if checks.is_empty() {
            body
        } else {
            let ty = body.ty;
            Expr::new(ty, ExprKind::If(and(checks), body, empty_val(self)))
        }
    }
}

/// `env` with the locals of binder `vars` (a single local or a tuple
/// binder) bound to the constant `v` (None if a tuple binder does not fit
/// `v`: the interpreter reports the error).
pub(super) fn bind_const(vars: &BoundVars, v: &Value, env: &LEnv) -> Option<LEnv> {
    match vars {
        BoundVars::Many(ls) => {
            let [l] = &ls[..] else { return None };
            Some(env.bind(*l, LBind::Ir(const_expr(v.clone()))))
        }
        BoundVars::Tuple(ls) => {
            let Value::Tuple(parts) = v else { return None };
            if parts.len() != ls.len() {
                return None;
            }
            Some(ls.iter().zip(parts.iter()).fold(env.clone(), |e, (l, p)| e.bind(*l, LBind::Ir(const_expr(p.clone())))))
        }
    }
}

/// A bound with a single binder: one local or a tuple binder.
pub(super) fn single_binder(b: &hir::Bound) -> bool {
    match &b.vars {
        BoundVars::Many(ls) => ls.len() == 1,
        BoundVars::Tuple(_) => true,
    }
}

/// `body` if `check` (a tuple binder fits its element) holds, else a
/// runtime error.
pub(super) fn checked(check: Option<Expr>, body: Expr) -> Expr {
    match check {
        None => body,
        Some(c) => {
            let fail = Expr::new(body.ty, ExprKind::Fail(TUPLE_BINDER.into()));
            Expr::new(body.ty, ExprKind::If(c, body, fail))
        }
    }
}

/// Statement form of `checked`.
pub(super) fn checked_stmt(check: Option<Expr>, body: Stmt) -> Stmt {
    match check {
        None => body,
        Some(c) => if_stmt(c, body, Stmt::Error(TUPLE_BINDER.into())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Typing;
    use std::sync::Arc;
    use tlx_sema::builtins::Builtin as B;
    use tlx_sema::hir::{Bound, DefKind, ExprKind as H, Span};

    #[test]
    fn prepare_independent_map_slots_declines_dependent_and_shadowed_bounds() {
        let src = tlx_testkit::module(
            "BindersDepShadow",
            "EXTENDS Integers\nVARIABLE v\nInit == v = 1\nNext == v' = v\nP == \\E x \\in 1..3 : \\E y \\in 1..x : y = v\n",
        );
        let cfg = "INIT Init\nNEXT Next\n";
        let model = tlx_testkit::spec::load(&src, cfg);
        let p_def = model.ip.prog.defs.iter().find(|d| &*d.name == "P").expect("P def");
        let DefKind::Op(p_body) = &p_def.kind else { panic!("P op") };
        let H::Quant { bounds: outer_b, body: inner_q, .. } = &*p_body.kind else { panic!("outer quant") };
        let H::Quant { bounds: inner_b, .. } = &*inner_q.kind else { panic!("inner quant") };
        let BoundVars::Many(xs) = &outer_b[0].vars else { panic!("x local") };
        let x_local = xs[0];

        let dep_bounds = vec![outer_b[0].clone(), inner_b[0].clone()];
        let indep_bounds = vec![
            outer_b[0].clone(),
            Bound {
                vars: inner_b[0].vars.clone(),
                set: hir::Expr::new(
                    H::Builtin {
                        op: B::DotDot,
                        args: vec![hir::Expr::new(H::Num(1), Span::default()), hir::Expr::new(H::Num(2), Span::default())],
                    },
                    Span::default(),
                ),
            },
        ];

        let mut lw = Lowerer::with_typing(&model.ip, Typing::new(Arc::new(tlx_layout::Layout::new(vec![Shape::Int { lo: 1, hi: 3 }]))));
        let st = St::new(1, false, false);
        let empty_env = LEnv::new(Env::default());

        // 1. Independent multi-bound succeeds with exact product count (3 * 2 = 6).
        let ok = lw.try_speculative(|this| {
            this.prepare_independent_map_slots(&indep_bounds, &empty_env, &st, false, sets::OrderPolicy::OrderInsensitive)
        });
        let prepared = ok.expect("independent bounds should succeed");
        assert_eq!(prepared.slots.len(), 2);
        assert_eq!(prepared.total_iters, 6);

        // 2. Dependent second bound (`y \in 1..x`) cleanly declines and restores frame.
        let temps_before = lw.frame.temps.len();
        let dep = lw.try_speculative(|this| {
            this.prepare_independent_map_slots(&dep_bounds, &empty_env, &st, false, sets::OrderPolicy::OrderInsensitive)
        });
        assert!(dep.is_none(), "dependent second bound must decline");
        assert_eq!(lw.frame.temps.len(), temps_before, "try_speculative must restore temps on decline");

        // 3. Even if an outer environment already binds `x_local` (shadowing),
        //    `prepare_independent_map_slots` must still decline instead of reading
        //    the outer binding of `x_local` when lowering `y \in 1..x`.
        let shadowed_env = empty_env.bind(x_local, LBind::Ir(int_lit(1)));
        let shadowed = lw.try_speculative(|this| {
            this.prepare_independent_map_slots(&dep_bounds, &shadowed_env, &st, false, sets::OrderPolicy::OrderInsensitive)
        });
        assert!(shadowed.is_none(), "shadowed dependent LocalId must decline instead of reading outer env");
        assert_eq!(lw.frame.temps.len(), temps_before, "try_speculative must restore temps on shadowed decline");
    }
}

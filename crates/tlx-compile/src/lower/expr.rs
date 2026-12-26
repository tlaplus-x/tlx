//! Expression lowering with value semantics: constant folding, the typed
//! fast paths (see `typed`) when lowering for encoded states, boxed
//! operations otherwise, operator inlining, and the interpreter fallback
//! (`ExprKind::Interp`) for everything else.
//!
//! Variables read the current state, the next state when primed (only once
//! assigned on the path; otherwise the interpreter reports the error), and
//! in Init the state being built.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, DefKind, ExprKind as H, LocalId, OpRef, QuantKind};

use super::*;

/// How much of a set expression's representation the consumer observes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum SetMode {
    /// Full value semantics: representation (`LazySet` vs `Value::Set`),
    /// multiplicity, and lazy filter behavior are all observable.
    Exact,
    /// Action/statement iteration (`x' \in S`, `\E x \in S : Next`, `\A`
    /// action bounds): duplicate-free lazy sets (`A \X B`, total `SUBSET`
    /// filters) may be encoded, while element representations and
    /// `UNION`/`\cup` enumeration multiplicity must be preserved.
    ActionIter,
    /// Pure extensional expression consumer (`=`, `\in`, `\subseteq`,
    /// `Cardinality`, `CHOOSE`, expression quantifiers): top-level set
    /// representation and multiplicity are unobserved, while element
    /// representations and lazy filter side effects/errors are preserved.
    SetExt,
}

impl SetMode {
    pub(super) fn is_extensional(self) -> bool {
        self != SetMode::Exact
    }
}

impl Lowerer<'_> {
    pub(super) fn bool_expr(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let x = self.expr(e, env, st);
        if self.is_ref(x.ty) {
            return self.ref_op(crate::ir::RefOp::ToBool, vec![x]);
        }
        to_bool(x)
    }

    pub(super) fn val_expr(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let x = self.expr(e, env, st);
        to_val(x)
    }

    /// `UNCHANGED e` as a boolean expression.
    pub(super) fn unchanged_expr(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let u = hir::Expr::new(H::Builtin { op: B::Unchanged, args: vec![e.clone()] }, e.span);
        self.bool_expr(&u, env, st)
    }

    /// Lower `e` as if primed (`e'`).
    pub(super) fn primed_expr(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let saved = std::mem::replace(&mut self.primed, true);
        let x = self.expr(e, env, st);
        self.primed = saved;
        x
    }

    /// Run `f` with `self.primed` set to `self.primed || primed`, restoring on exit.
    fn with_primed<T>(&mut self, primed: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.primed;
        self.primed = prev || primed;
        let out = f(self);
        self.primed = prev;
        out
    }

    /// Lower an expression (value semantics).
    pub(super) fn expr(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        self.expr_with_mode(e, env, st, SetMode::Exact)
    }

    /// Lower `e` for an action/statement iteration bound where enumeration
    /// multiplicity is observable (`x' \in S`, `\E x \in S : Next`).
    pub(super) fn action_iter_set_expr(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        self.expr_with_mode(e, env, st, SetMode::ActionIter)
    }

    /// Lower `e` where only its extensional set elements/membership are
    /// observed (`LazySet` vs `Value::Set` and multiplicity cannot affect the
    /// result).
    pub(super) fn extensional_set_expr(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        self.expr_with_mode(e, env, st, SetMode::SetExt)
    }

    pub(super) fn expr_with_mode(&mut self, e: &hir::Expr, env: &LEnv, st: &St, mode: SetMode) -> Expr {
        self.with_root_expr_guard(e, env, None, |this| {
            let x = this.expr_lowered(e, env, st, mode);
            if this.expr_unwind {
                x
            } else {
                this.regions_post(e, env, x)
            }
        })
    }

    fn expr_lowered(&mut self, e: &hir::Expr, env: &LEnv, st: &St, mode: SetMode) -> Expr {
        if self.step_expr_work() {
            return Expr::new(Ty::Val, ExprKind::Fail("expression lowering unwind".into()));
        }
        if let Some(v) = self.const_value(e, env) {
            return const_expr(v);
        }
        if let Some(x) = self.typed_expr(e, env, st, mode) {
            return x;
        }
        match &*e.kind {
            H::Var(v) if !st.init && self.primed => {
                if st.assigned[v.idx()] {
                    self.next_var_expr(v.idx())
                } else {
                    self.interp(e, env)
                }
            }
            H::Var(v) if !st.init => self.var_expr(v.idx()),
            // In Init, variables read the state being built.
            H::Var(v) if st.assigned[v.idx()] && !self.primed => self.next_var_expr(v.idx()),
            H::Builtin { op: B::Prime, args } if !st.init && !self.primed => self.prime_expr(e, &args[0], env, st),
            H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Ir(x)) => x,
                Some(LBind::Thunk(te, tenv)) => self.expr_with_mode(&te, &tenv, st, mode),
                _ => self.interp(e, env),
            },
            H::And(es) => {
                and(es.iter().enumerate().map(|(i, c)| self.with_guarded_branch(i > 0, |this| this.bool_expr(c, env, st))).collect())
            }
            H::Or(es) => {
                or(es.iter().enumerate().map(|(i, c)| self.with_guarded_branch(i > 0, |this| this.bool_expr(c, env, st))).collect())
            }
            H::Builtin { op: B::Not, args } => not(self.bool_expr(&args[0], env, st)),
            H::Builtin { op: B::Implies, args } => {
                let a = self.bool_expr(&args[0], env, st);
                let b = self.with_guarded_branch(true, |this| this.bool_expr(&args[1], env, st));
                or(vec![not(a), b])
            }
            H::Builtin { op: B::Eq, args } => {
                let a = self.val_expr(&args[0], env, st);
                let b = self.val_expr(&args[1], env, st);
                eq(a, b)
            }
            H::Builtin { op: B::Neq, args } => {
                let a = self.val_expr(&args[0], env, st);
                let b = self.val_expr(&args[1], env, st);
                not(eq(a, b))
            }
            H::Quant { kind, bounds, body } => match self.quant_expr(*kind, bounds, body, env, st) {
                Some(x) => x,
                None => self.interp(e, env),
            },
            H::Choose { vars, set: Some(set_hir), body } if !matches!(vars, BoundVars::Many(ls) if ls.len() != 1) => {
                if let Some(x) = self.typed_choose_fn(vars, set_hir, body, env, st) {
                    return x;
                }
                let set = self.extensional_set_expr(set_hir, env, st);
                let raw_set = set.clone();
                let unique = self.unique_choice(vars, set_hir, &set, body, env);
                if !unique {
                    if let Some(x) = self.verified_choose(vars, &set, body, env, st) {
                        return x;
                    }
                }
                let init_policy = if unique { sets::OrderPolicy::OrderInsensitive } else { sets::OrderPolicy::TlcOrder };
                let lower_attempt = |this: &mut Self, set_expr: Expr, policy: sets::OrderPolicy| {
                    let mark = this.frame.snapshot();
                    let src = this.typed_iter_policy(set_expr, policy);
                    let t = this.iter_temp(src.ty, &src.expr);
                    let Some((env2, check)) = this.bind_elem(vars, &temp_ref(src.ty, t), env) else {
                        this.frame.restore(mark);
                        return Err(this.interp(e, env));
                    };
                    let b = this.with_guarded_branch(true, |this| this.bool_expr(body, &env2, st));
                    Ok((mark, src, t, binders::checked(check, b)))
                };
                let (mark, src, t, checked_b) = match lower_attempt(self, set, init_policy) {
                    Ok(v) => v,
                    Err(fallback) => return fallback,
                };
                if unique && !src.in_tlc_order && !self.total_filter_predicate(&checked_b) {
                    self.frame.restore(mark);
                    match lower_attempt(self, raw_set, sets::OrderPolicy::TlcOrder) {
                        Ok((_, src, t, checked_b)) => Expr::new(src.ty, ExprKind::Choose { bind: t, set: src.expr, body: checked_b }),
                        Err(fallback) => fallback,
                    }
                } else {
                    Expr::new(src.ty, ExprKind::Choose { bind: t, set: src.expr, body: checked_b })
                }
            }
            // A native insertion sort over an encoded sequence when the
            // comparator compiles (lower/maps.rs; one-line hook).
            H::Builtin { op: B::SortSeq, args } if args.len() == 2 => {
                self.typed_sort_seq(&args[0], &args[1], env, st).unwrap_or_else(|| self.interp(e, env))
            }
            H::Builtin { op, args } if is_strict_value_op(*op) => {
                let args = args.iter().map(|a| self.val_expr(a, env, st)).collect();
                self.val_op(*op, args)
            }
            H::Apply { op, args } => match self.inline_apply_mode(*op, args, e.span, env, st, mode) {
                Some(x) => x,
                None => self.interp(e, env),
            },
            H::Let { defs, body } => {
                let (env2, lets) = self.let_temps(defs, body, env, st, Some(mode));
                if self.expr_unwind {
                    return Expr::new(Ty::Val, ExprKind::Fail("expression lowering unwind".into()));
                }
                let out = self.expr_with_mode(body, &env2, st, mode);
                let_in(lets.into_iter().rev(), out)
            }
            _ => self.interp(e, env),
        }
    }

    /// `arg'` (the prime expression `e`) outside a primed context, in Next.
    fn prime_expr(&mut self, e: &hir::Expr, arg: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        if let Some(v) = self.var_of(arg, env) {
            if st.assigned[v] {
                return self.next_var_expr(v);
            }
            return self.interp(e, env);
        }
        let x = self.primed_expr(arg, env, st);
        if !contains_interp(&x) {
            return x;
        }
        self.interp(e, env)
    }

    /// `\A`/`\E x \in S, y \in T : P` as nested quantifiers (sets are
    /// evaluated outside the binders, as in TLA+).
    /// Tuple binders bind the components of typed elements (None if an
    /// element has no typed components).
    fn quant_expr(&mut self, kind: QuantKind, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        if self.some_bound_empty(bounds, env) {
            return Some(bool_lit(kind == QuantKind::Forall));
        }
        if let Some(opt) =
            self.try_speculative(|this| this.with_guarded_branch(true, |this| this.opt_quant_expr(kind, bounds, body, env, st)))
        {
            return Some(opt);
        }
        self.quant_expr_plain(kind, bounds, body, env, st)
    }

    /// Lower a boolean quantifier without high-level binder simplifications.
    pub(super) fn quant_expr_plain(
        &mut self,
        kind: QuantKind,
        bounds: &[hir::Bound],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let plain_mark = self.frame.snapshot();
        let plain = self.quant_loops(kind, bounds, body, env, st);
        if self.expr_unwind {
            self.frame.restore(plain_mark);
            return None;
        }
        if plain.is_none() {
            self.frame.restore(plain_mark);
        }
        // A boxed body over a set that depends on an outer binder: unrolled
        // over that binder's constant set if that leaves fewer boxed nodes.
        if let Some(ref p) = plain {
            let boxed = regions::count_boxed(p);
            if boxed > 0 {
                if let Some(u) = self.try_speculative(|this| {
                    let u = this.unrolled_quant(kind, bounds, body, env, st)?;
                    (regions::count_boxed(&u) < boxed).then_some(u)
                }) {
                    return Some(u);
                }
            }
        }
        // A boxed domain that can still be iterated natively: a constant
        // function applied to a computed index, an integer interval (with
        // `\cap` / `\`), or a flattened `UNION {F(p) : ...}`. Only a loop
        // the code generators can iterate is taken: the generic lowering is
        // kept whenever it already loops natively (a boxed body alone makes
        // its regions of its own).
        if plain.as_ref().is_none_or(|p| !loops_native(p)) {
            for attempt in [Self::const_fn_quant, Self::interval_quant, Self::union_map_quant] {
                if let Some(u) = self.try_speculative(|this| {
                    let u = attempt(this, kind, bounds, body, env, st)?;
                    loops_native(&u).then_some(u)
                }) {
                    return Some(u);
                }
            }
        }
        plain
    }

    /// `\A`/`\E x \in C[i] : P` with a *constant* function `C` (a table
    /// stored in the spec) and a computed integer index: one typed loop per
    /// key of `C`, guarded by the index, and `None` for an index outside
    /// `C`'s domain.
    ///
    /// The generic lowering boxes the whole quantifier instead. A constant
    /// function is one `Val` (its values need not share an encoding: an
    /// empty set and a set of atoms do not), and C cannot loop over a boxed
    /// set, so a table lookup in a domain costs a host region twice - in the
    /// domain of the quantifier and in every `e \in C[i]` of its body.
    /// TLC evaluates the index and then the one set it selects; the chain
    /// does the same, so a key that is not an integer, or not a set, keeps
    /// the generic lowering.
    fn const_fn_quant(&mut self, kind: QuantKind, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        /// One branch per key: a longer table costs the body once per key.
        const MAX_KEYS: usize = 8;
        let [b] = bounds else { return None };
        let BoundVars::Many(ls) = &b.vars else { return None };
        let [l] = ls.as_slice() else { return None };
        let H::FnApp { func, args } = &*b.set.kind else { return None };
        let [idx] = args.as_slice() else { return None };
        let f = self.const_value(func, env)?;
        let keys: Vec<(i64, Value)> = match &f {
            Value::Tuple(vs) => vs.iter().enumerate().map(|(k, v)| (k as i64 + 1, v.clone())).collect(),
            Value::Fcn(ps, _) => ps
                .iter()
                .map(|(k, v)| match k {
                    Value::Int(i) => Some((*i, v.clone())),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?,
            _ => return None,
        };
        if keys.is_empty() || keys.len() > MAX_KEYS {
            return None;
        }
        // The guards compare integers: an index that is not one statically
        // may still be no key at all, and the generic lowering reports that.
        let ix = self.expr(idx, env, st);
        let ii = self.as_int(ix).ok()?;
        let (ii, bind) = self.share(ii);
        let mut branches = Vec::with_capacity(keys.len());
        for (k, v) in &keys {
            if self.expr_unwind {
                return None;
            }
            // An empty value: nothing is bound, and the body is not
            // evaluated at all (TLC enumerates no element).
            if Self::const_enumerable_bound_card(v) == Some(0) {
                branches.push((eq(ii.clone(), int_lit(*k)), bool_lit(kind == QuantKind::Forall)));
                continue;
            }
            let (set, ety) = self.const_iter(v)?;
            let t = self.iter_temp(ety, &set);
            let env2 = env.bind(*l, LBind::Ir(temp_ref(ety, t)));
            let bd = self.with_guarded_branch(true, |this| this.bool_expr(body, &env2, st));
            if self.expr_unwind {
                return None;
            }
            let q = match kind {
                QuantKind::Exists => ExprKind::Exists { bind: t, set, body: bd },
                QuantKind::Forall => ExprKind::Forall { bind: t, set, body: bd },
            };
            branches.push((eq(ii.clone(), int_lit(*k)), Expr::new(Ty::Bool, q)));
        }
        let mut out = Expr::new(Ty::Bool, ExprKind::Fail("Attempted to apply function to an argument not in its domain.".into()));
        for (guard, q) in branches.into_iter().rev() {
            out = Expr::new(Ty::Bool, ExprKind::If(guard, q, out));
        }
        Some(let_in(bind, out))
    }

    /// `\A`/`\E x \in D : P` where `D` is an integer set the generic
    /// lowering boxes but whose elements are still enumerable: an interval
    /// `a..b` with computed bounds, `\cap` of such (the
    /// `(1..Len(x)) \cap (1..Len(y))` of the trace-validation specs) and
    /// `\` of two of them. One typed loop per interval, in ascending order,
    /// so the elements are visited in TLC's order.
    fn interval_quant(&mut self, kind: QuantKind, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let [b] = bounds else { return None };
        let BoundVars::Many(ls) = &b.vars else { return None };
        let [l] = ls.as_slice() else { return None };
        let plan = self.int_intervals(&b.set, env, st)?;
        let (out, _) = self.interval_loops(kind, *l, &plan.visit, &plan.skip, body, env, st);
        // The bounds are evaluated once each, in the order the set
        // expression evaluates them, before the first element is visited.
        Some(let_in(plan.binds.into_iter().rev(), out))
    }

    /// Emit `kind` loops over `visit` intervals, skipping `skip` intervals,
    /// binding `l` in `env` for `body`. Also returns the raw lowered body
    /// expressions (for totality checking when flattening `UNION`).
    #[allow(clippy::too_many_arguments)]
    fn interval_loops(
        &mut self,
        kind: QuantKind,
        l: LocalId,
        visit: &[(Expr, Expr)],
        skip: &[(Expr, Expr)],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> (Expr, Vec<Expr>) {
        let mut loops = Vec::with_capacity(visit.len());
        let mut raw_bodies = Vec::with_capacity(visit.len());
        for (lo, hi) in visit {
            if self.expr_unwind {
                break;
            }
            let set = Expr::new(Ty::Val, ExprKind::IntRange(lo.clone(), hi.clone()));
            let t = self.iter_temp(Ty::Int, &set);
            let body_env = env.bind(l, LBind::Ir(temp_ref(Ty::Int, t)));
            let raw_bd = self.with_guarded_branch(true, |this| this.bool_expr(body, &body_env, st));
            raw_bodies.push(raw_bd.clone());
            // The removed intervals are a guard, not a piece: the elements
            // are visited where TLC visits them, and only the ones the
            // difference keeps reach the body.
            let bd = match self.skip_guard(skip, &temp_ref(Ty::Int, t)) {
                Some(g) if kind == QuantKind::Forall => or(vec![not(g), raw_bd]),
                Some(g) => and(vec![g, raw_bd]),
                None => raw_bd,
            };
            let q = match kind {
                QuantKind::Exists => ExprKind::Exists { bind: t, set, body: bd },
                QuantKind::Forall => ExprKind::Forall { bind: t, set, body: bd },
            };
            loops.push(Expr::new(Ty::Bool, q));
        }
        let out = match kind {
            QuantKind::Forall => and(loops),
            QuantKind::Exists => or(loops),
        };
        (out, raw_bodies)
    }

    /// Flatten `\E`/`\A x \in UNION {F(p1, ..., pm) : p1 \in S1, ..., pm \in Sm} : Body(x)`
    /// into nested loops over `S1..Sm` and `F(p)` when `F(p)` lowers to dynamic
    /// intervals (`int_intervals`) or an encoded `Shape::Set` and `Body(x)` is
    /// total and effect-free (so reordering or repeating elements across
    /// overlapping `F(p)` cannot change errors or side effects). Emits an
    /// upfront validation pass whenever `F(p)` is not statically proven total.
    fn union_map_quant(&mut self, kind: QuantKind, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let [b] = bounds else { return None };
        let (u, uenv) = self.peel_call(&b.set, env)?;
        let H::Builtin { op: B::Union, args } = &*u.kind else { return None };
        if args.len() != 1 || self.ip.is_builtin_overridden(B::Union) {
            return None;
        }
        let (m, menv) = self.peel_call(&args[0], &uenv)?;
        let H::SetMap { expr: f, bounds: map_bounds } = &*m.kind else { return None };
        if map_bounds.is_empty() || !self.hir_order_insensitive_pure(f, &menv) || !self.hir_order_insensitive_pure(body, env) {
            return None;
        }
        self.lower_independent_map_body(map_bounds, f, &menv, st, true, |this, prepared| {
            let outer_card = prepared.total_iters;
            let map_slots = prepared.slots;
            let lowered = prepared.lowered;
            let upfront = prepared.upfront;
            let env_map = prepared.env_map;
            let (inner_out, validate_all, body_only) = this.with_guarded_branch(true, |this| {
                if let Some(plan) = this.int_intervals(f, &env_map, st) {
                    let BoundVars::Many(ls) = &b.vars else { return None };
                    let [l] = ls.as_slice() else { return None };
                    // Every interval in `{F(p) : ...}` must fit TLC's 32-bit
                    // `interval_len` limit (`<= i32::MAX`), and `UNION` materializes
                    // the combined quantifier domain under `-maxSetSize` even when
                    // each element is a plain `Value::Interval`.
                    checked_set_op_card(&[plan.result_card], plan.result_card.and_then(|c| outer_card.checked_mul(c)), None)?;
                    let (inner, raw_bodies) = this.interval_loops(kind, *l, &plan.visit, &plan.skip, body, env, st);
                    let inner = let_in(plan.binds.iter().rev().cloned(), inner);
                    let dummy = this.temp(Ty::Int);
                    let probes: Vec<Expr> = plan
                        .visit
                        .iter()
                        .chain(plan.skip.iter())
                        .map(|(lo, hi)| {
                            Expr::new(
                                Ty::Bool,
                                ExprKind::Forall {
                                    bind: dummy,
                                    set: Expr::new(Ty::Val, ExprKind::IntRange(lo.clone(), hi.clone())),
                                    body: bool_lit(true),
                                },
                            )
                        })
                        .collect();
                    let probe = wrap_quant_slots(QuantKind::Forall, &map_slots, let_in(plan.binds.into_iter().rev(), and(probes)));
                    let validate = if this.total_filter_predicate(&probe) {
                        None
                    } else {
                        let (val_slots, val_env) = this.bind_map_slots(&lowered, &menv)?;
                        let v_plan = this.int_intervals(f, &val_env, st)?;
                        Some(wrap_quant_slots(QuantKind::Forall, &val_slots, let_in(v_plan.binds.into_iter().rev(), bool_lit(true))))
                    };
                    Some((inner, validate, and(raw_bodies)))
                } else {
                    let f_expr = this.extensional_set_expr(f, &env_map, st);
                    let Some(Shape::Set { elem, .. }) = this.shape_of(f_expr.ty).cloned() else { return None };
                    if !typed::shapes_comparable(&elem, &elem) {
                        return None;
                    }
                    checked_set_op_card(&[], outer_card.checked_mul(this.iter_bound(&f_expr)?), None)?;
                    let inner_src = this.typed_iter_policy(f_expr, sets::OrderPolicy::OrderInsensitive);
                    let (inner_set, ety) = (inner_src.expr, inner_src.ty);
                    if !inner_set.is_typed_source() {
                        return None;
                    }
                    let t = this.iter_temp(ety, &inner_set);
                    let (body_env, check) = this.bind_elem(&b.vars, &temp_ref(ety, t), env)?;
                    let bd = binders::checked(check, this.bool_expr(body, &body_env, st));
                    let inner_k = match kind {
                        QuantKind::Exists => ExprKind::Exists { bind: t, set: inner_set.clone(), body: bd.clone() },
                        QuantKind::Forall => ExprKind::Forall { bind: t, set: inner_set.clone(), body: bd.clone() },
                    };
                    let dummy = this.temp(ety);
                    let probe_inner = Expr::new(Ty::Bool, ExprKind::Forall { bind: dummy, set: inner_set, body: bool_lit(true) });
                    let probe = wrap_quant_slots(QuantKind::Forall, &map_slots, probe_inner);
                    let validate = if this.total_filter_predicate(&probe) {
                        None
                    } else {
                        let (val_slots, val_env) = this.bind_map_slots(&lowered, &menv)?;
                        let f_val = this.extensional_set_expr(f, &val_env, st);
                        let (_, bf) = this.share(f_val);
                        Some(wrap_quant_slots(QuantKind::Forall, &val_slots, let_in(bf, bool_lit(true))))
                    };
                    Some((Expr::new(Ty::Bool, inner_k), validate, bd))
                }
            })?;
            let looped = wrap_quant_slots(kind, &map_slots, inner_out);
            // Flattening can visit elements in a different order than TLC's
            // normalized `UNION` (or repeat overlapping elements), so require the
            // predicate body to be provably total before accepting the flattening.
            let body_total = if validate_all.is_none() {
                this.total_filter_predicate(&looped)
            } else {
                let body_probe = wrap_quant_slots(QuantKind::Forall, &map_slots, body_only);
                this.total_filter_predicate(&body_probe)
            };
            if !body_total {
                return None;
            }
            let f_total = validate_all.is_none();
            let guarded = match validate_all {
                Some(v) => and(vec![v, looped]),
                None => looped,
            };
            let guarded = this.guard_map_nonempty(&lowered, guarded, |_| bool_lit(kind == QuantKind::Forall));
            Some((let_in(upfront.into_iter().rev(), guarded), f_total))
        })
    }

    /// `x \notin (the union of `skip`)` for the element expression `x`, or
    /// `None` when nothing is removed.
    fn skip_guard(&mut self, skip: &[(Expr, Expr)], x: &Expr) -> Option<Expr> {
        let mut inside = Vec::with_capacity(skip.len());
        for (lo, hi) in skip {
            let lo = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, lo.clone(), x.clone()));
            let hi = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, x.clone(), hi.clone()));
            inside.push(and(vec![lo, hi]));
        }
        (!inside.is_empty()).then(|| not(or(inside)))
    }

    /// The intervals to visit for the integer set `e`, the intervals to skip
    /// (the difference removes them from the visited ones), and a binding
    /// for every bound, in the order the set expression evaluates them
    /// (`let_in` takes them the other way round).
    ///
    /// Only an interval `a..b`, an intersection of such, and a difference of
    /// such from such: the intersection of two ascending lists of disjoint
    /// intervals, taken in the order of the factors, is ascending again (a
    /// later interval of one factor is above every element of an earlier
    /// one), and a difference visits its left side, so the pieces may be
    /// visited one after the other. A *union* can need an order that only
    /// the values decide - a later piece of the left operand may sit above
    /// an earlier one of the right - and visiting them out of order would
    /// move where a `\E` stops and where an error is reported.
    fn int_intervals(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Option<IntervalPlan> {
        if self.hir_volatile(e, env, 0) {
            return None;
        }
        let mut binds = Vec::new();
        let part = self.interval_parts(e, env, st, &mut binds, 0)?;
        Some(IntervalPlan { visit: part.visit, skip: part.skip, binds, result_card: part.result_card })
    }

    fn interval_parts(&mut self, e: &hir::Expr, env: &LEnv, st: &St, binds: &mut Vec<(Temp, Expr)>, depth: usize) -> Option<IntervalPart> {
        /// One loop per piece; `\cap` multiplies the pieces of its factors.
        const MAX_INTERVALS: usize = 8;
        if depth > 6 {
            return None;
        }
        let (e, env) = self.peel_call(e, env)?;
        if let H::Let { defs, body } = &*e.kind {
            let (env2, lets) = self.let_temps(defs, body, &env, st, Some(SetMode::SetExt));
            binds.extend(lets);
            return self.interval_parts(body, &env2, st, binds, depth + 1);
        }
        let H::Builtin { op, args } = &*e.kind else { return None };
        let [a, b] = args.as_slice() else { return None };
        if self.ip.is_builtin_overridden(*op) {
            return None;
        }
        match op {
            B::DotDot => {
                let lo = self.int_bound(a, &env, st, binds)?;
                let hi = self.int_bound(b, &env, st, binds)?;
                let result_card = self.interval_span(&lo, &hi);
                Some(IntervalPart { visit: vec![(lo, hi)], skip: Vec::new(), result_card })
            }
            B::Cap => {
                let pa = self.interval_parts(a, &env, st, binds, depth + 1)?;
                let pb = self.interval_parts(b, &env, st, binds, depth + 1)?;
                // Only two exact lists intersect by pieces; a factor that
                // already removes intervals would need their difference.
                if !pa.skip.is_empty() || !pb.skip.is_empty() {
                    return None;
                }
                let mut out = Vec::with_capacity(pa.visit.len() * pb.visit.len());
                let mut out_card: Option<usize> = Some(0);
                for (alo, ahi) in &pa.visit {
                    for (blo, bhi) in &pb.visit {
                        let lo = imax(alo.clone(), blo.clone());
                        let hi = imin(ahi.clone(), bhi.clone());
                        out_card = out_card.zip(self.interval_span(&lo, &hi)).and_then(|(s, c)| s.checked_add(c));
                        out.push((lo, hi));
                        if out.len() > MAX_INTERVALS {
                            return None;
                        }
                    }
                }
                // `\cap` materializes an eager `Value::Set` in TLC: both input
                // intervals must fit 32-bit `interval_len` and the output must
                // stay within `-maxSetSize`.
                let cap_card = checked_set_op_card(
                    &[pa.result_card, pb.result_card],
                    pa.result_card.zip(pb.result_card).map(|(ca, cb)| ca.min(cb)),
                    out_card,
                )?;
                Some(IntervalPart { visit: out, skip: Vec::new(), result_card: Some(cap_card) })
            }
            B::SetMinus => {
                let pa = self.interval_parts(a, &env, st, binds, depth + 1)?;
                let pb = self.interval_parts(b, &env, st, binds, depth + 1)?;
                // `(V \ S) \ B` is `V \ (S \cup B)`: the visited intervals
                // stay the left one's and everything removed accumulates.
                if !pb.skip.is_empty() || pa.skip.len() + pb.visit.len() > MAX_INTERVALS {
                    return None;
                }
                // `\` materializes an eager `Value::Set` of at most `|A|` elements;
                // right-hand intervals stay as skip guards rather than enumerations.
                let diff_card = checked_set_op_card(&[pa.result_card], pa.result_card, None)?;
                let mut skip = pa.skip;
                skip.extend(pb.visit);
                Some(IntervalPart { visit: pa.visit, skip, result_card: Some(diff_card) })
            }
            _ => None,
        }
    }

    /// One bound of an interval, shared so that the pieces of an
    /// intersection evaluate it once, in this order.
    fn int_bound(&mut self, x: &hir::Expr, env: &LEnv, st: &St, binds: &mut Vec<(Temp, Expr)>) -> Option<Expr> {
        let v = self.expr(x, env, st);
        let i = self.as_int(v).ok()?;
        let (i, bind) = self.share(i);
        binds.extend(bind);
        Some(i)
    }

    /// `quant_expr` as nested loops.
    fn quant_loops(&mut self, kind: QuantKind, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let (narrow, narrowed_body);
        let body = if kind == QuantKind::Exists {
            (narrow, narrowed_body) = self.narrow_exists(bounds, body, env, st, &Cont::default(), true);
            &narrowed_body
        } else {
            narrow = Vec::new();
            body
        };
        if bounds.len() == 1 {
            if let Some(pw) = narrow.first().and_then(|n| n.pinned_witness.as_ref()) {
                let BoundVars::Many(ls) = &bounds[0].vars else { unreachable!() };
                let [x] = ls.as_slice() else { unreachable!() };
                let env2 = env.bind(*x, LBind::Ir(temp_ref(pw.witness.ty, pw.witness_temp)));
                let body_ir = self.with_guarded_branch(true, |this| this.bool_expr(body, &env2, st));
                let guarded = match &pw.base_guard {
                    Some(g) => and(vec![g.clone(), body_ir]),
                    None => body_ir,
                };
                let bound = Expr::new(Ty::Bool, ExprKind::Let { temp: pw.witness_temp, value: pw.witness.clone(), body: guarded });
                return Some(let_in(pw.upfront.iter().rev().cloned(), bound));
            }
        }
        let hir_pure = self.hir_order_insensitive_pure(body, env);
        let init_policy = if hir_pure { sets::OrderPolicy::OrderInsensitive } else { sets::OrderPolicy::TlcOrder };
        let mut retry_ordered = false;
        let first = self.try_speculative(|this| {
            let (bound_sets, all_in_tlc_order, no_tuple_checks) = this.build_quant_bounds(bounds, &narrow, init_policy, env, st);
            let check_totality = hir_pure && !all_in_tlc_order;
            let mut body_total = !check_totality;
            let out = this.quant_loops_with(kind, bound_sets, env, |this, env2| {
                let bd = this.with_guarded_branch(true, |this| this.bool_expr(body, env2, st));
                if check_totality {
                    body_total = no_tuple_checks && !this.expr_unwind && this.total_filter_predicate(&bd);
                }
                bd
            })?;
            if check_totality && !body_total {
                retry_ordered = true;
                return None;
            }
            Some(out)
        });
        if first.is_some() || !retry_ordered {
            return first;
        }
        let (bound_sets, _, _) = self.build_quant_bounds(bounds, &narrow, sets::OrderPolicy::TlcOrder, env, st);
        self.quant_loops_with(kind, bound_sets, env, |this, env2| this.with_guarded_branch(true, |this| this.bool_expr(body, env2, st)))
    }

    /// Build `(BoundVars, (Expr, Ty))` pairs for `bounds` using any narrowed
    /// sources and `policy`, returning `(bound_sets, all_in_tlc_order, no_tuple_checks)`.
    fn build_quant_bounds(
        &mut self,
        bounds: &[hir::Bound],
        narrow: &[binder_narrow::BoundNarrow],
        policy: sets::OrderPolicy,
        env: &LEnv,
        st: &St,
    ) -> (Vec<(BoundVars, (Expr, Ty))>, bool, bool) {
        let mut all_in_tlc_order = true;
        let mut no_tuple_checks = true;
        let bound_sets = bounds
            .iter()
            .enumerate()
            .map(|(i, b)| {
                let n = narrow.get(i);
                let (typed, ety) = match n.and_then(|n| n.source.as_ref()) {
                    Some((source, ety)) => (source.clone(), *ety),
                    None => {
                        let set = self.extensional_set_expr(&b.set, env, st);
                        let src = self.typed_iter_policy(set, policy);
                        all_in_tlc_order &= src.in_tlc_order;
                        (src.expr, src.ty)
                    }
                };
                if matches!(&b.vars, BoundVars::Tuple(_)) && !matches!(self.shape_of(ety), Some(Shape::Tuple(_))) {
                    no_tuple_checks = false;
                }
                let typed = match n {
                    Some(n) => n.clamp_subsets(typed),
                    None => typed,
                };
                (b.vars.clone(), (typed, ety))
            })
            .collect();
        (bound_sets, all_in_tlc_order, no_tuple_checks)
    }

    /// Build nested `Exists`/`Forall` loops over already-typed `(vars, (set, ety))`
    /// bounds, handling left-to-right domain validation, streamed-domain probes,
    /// slot binding, and empty-domain guards in one shared owner.
    pub(super) fn quant_loops_with(
        &mut self,
        kind: QuantKind,
        bound_sets: Vec<(BoundVars, (Expr, Ty))>,
        env: &LEnv,
        lower_body: impl FnOnce(&mut Self, &LEnv) -> Expr,
    ) -> Option<Expr> {
        // (temp, set, tuple binder check) per slot, in binding order.
        let mut slots = Vec::new();
        let mut env2 = env.clone();
        let multi = bound_sets.len() > 1;
        // When multiple bounds include a streamed (`SUBSET`/`kSubset`),
        // powerset, or dynamically boxed domain, probe earlier domains upfront
        // so a dynamically empty earlier bound skips outer streamed loops while
        // preserving left-to-right domain evaluation and validation order.
        let check_empty = multi && bound_sets.iter().any(|(_, (s, _))| self.bound_may_stream(s));
        let mut guards = super::stmt::BoundGuards::new(multi, check_empty);
        let len = bound_sets.len();
        for (idx, (vars, (set, ety))) in bound_sets.into_iter().enumerate() {
            let is_last = idx + 1 == len;
            // Fall back to the interpreter when an earlier bound is not
            // statically a valid enumerable set or when a constant final bound
            // is invalid.
            if !self.bound_is_valid_set(&set) && ((multi && !is_last) || matches!(&*set.kind, ExprKind::Const(_))) {
                return None;
            }
            let set = self.hoist_bound_set(set, ety, is_last, &mut guards);
            self.push_quant_slots(&vars, set, ety, &mut env2, &mut slots)?;
        }
        let body = lower_body(self, &env2);
        // First slot fastest = innermost loop, matching TLC's ContextEnumerator
        // and `tlx_eval::Interp::for_each_binding`.
        let looped = wrap_quant_slots(kind, &slots, body);
        let guarded = if guards.earlier_guards.is_empty() {
            looped
        } else {
            let empty_val = bool_lit(kind == QuantKind::Forall);
            let empty_branch = match guards.last_probe {
                Some((temp, value)) => Expr::new(Ty::Bool, ExprKind::Let { temp, value, body: empty_val }),
                None => empty_val,
            };
            Expr::new(Ty::Bool, ExprKind::If(and(guards.earlier_guards), looped, empty_branch))
        };
        Some(let_in(guards.upfront.into_iter().rev(), guarded))
    }

    /// `\A x \in C : \A y \in S(x) : P` (or `\E`) over a small constant `C`
    /// where the set of an inner binder depends on `x` and is constant once
    /// `x` is (`\A len \in 1..N : \A data \in [1..len -> T] : P`): one
    /// conjunct (disjunct) per element of `C`, in TLC's order, so each inner
    /// set is a constant with typed elements. (`\A`/`\E` in expressions do
    /// not depend on the order, see `typed_iter_in`.)
    fn unrolled_quant(&mut self, kind: QuantKind, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        const MAX_UNROLL: usize = 8;
        let first = bounds.first()?;
        let BoundVars::Many(ls) = &first.vars else { return None };
        let l = *ls.first()?;
        // The binders after `x`: the rest of this bound, the other bounds,
        // or (for the last binder) those of a quantifier body of the same kind.
        let mut rest: Vec<hir::Bound> = Vec::new();
        if ls.len() > 1 {
            rest.push(hir::Bound { vars: BoundVars::Many(ls[1..].to_vec()), set: first.set.clone() });
        }
        rest.extend(bounds[1..].iter().cloned());
        let inner_sets: Vec<&hir::Expr> = match (&rest[..], &*body.kind) {
            ([], H::Quant { kind: k, bounds: ib, .. }) if *k == kind => ib.iter().map(|b| &b.set).collect(),
            ([], _) => return None,
            (r, _) => r.iter().map(|b| &b.set).collect(),
        };
        let dependent: Vec<&hir::Expr> = inner_sets
            .into_iter()
            .filter(|s| {
                let mut used = Vec::new();
                self.free_locals(s, &mut used, &mut Vec::new());
                used.contains(&l)
            })
            .collect();
        if dependent.is_empty() {
            return None;
        }
        let set = self.const_value(&first.set, env)?;
        if Self::const_enumerable_bound_card(&set)? > MAX_UNROLL as i64 {
            return None;
        }
        let elems = consts::with_const_fuel(|| tlx_value::ops::enumerate(&set)).ok()?;
        // Unrolling only helps when the dependent sets become constants.
        let probe = binders::bind_const(&first.vars, elems.first()?, env)?;
        if dependent.iter().any(|s| self.const_value(s, &probe).is_none()) {
            return None;
        }
        let mut parts = Vec::with_capacity(elems.len());
        for (i, v) in elems.iter().enumerate() {
            if self.expr_unwind {
                return None;
            }
            let env2 = env.bind(l, LBind::Ir(const_expr(v.clone())));
            let part = self.with_guarded_branch(i > 0, |this| {
                if rest.is_empty() {
                    this.bool_expr(body, &env2, st)
                } else {
                    let q = hir::Expr::new(H::Quant { kind, bounds: rest.clone(), body: body.clone() }, body.span);
                    this.bool_expr(&q, &env2, st)
                }
            });
            if self.expr_unwind {
                return None;
            }
            parts.push(part);
        }
        Some(match kind {
            QuantKind::Forall => and(parts),
            QuantKind::Exists => or(parts),
        })
    }

    /// Inline a user-defined operator application in expression position.
    /// Arguments are passed by name in action-level contexts (as TLC
    /// does), by value (bound to temps) otherwise.
    fn inline_apply_mode(
        &mut self,
        op: OpRef,
        args: &[hir::Expr],
        span: tlx_sema::hir::Span,
        env: &LEnv,
        st: &St,
        mode: SetMode,
    ) -> Option<Expr> {
        self.inline_with_mode(op, args, span, env, st, None, mode)
    }

    /// Inline an operator application; with `into`, its body is built
    /// directly in that encoding (destination-driven construction), preserving
    /// `mode`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn inline_with_mode(
        &mut self,
        op: OpRef,
        args: &[hir::Expr],
        span: tlx_sema::hir::Span,
        env: &LEnv,
        st: &St,
        into: Option<ShapeId>,
        mode: SetMode,
    ) -> Option<Expr> {
        // A LET definition computed once at its LET (see `let_temps`).
        if let (OpRef::Def(d), true, false) = (op, args.is_empty(), self.primed) {
            if let Some(LBind::Ir(x)) = env.lookup(tlx_eval::env::let_cache_key(d), &self.ip.prog) {
                return Some(match into {
                    Some(sid) => self.coerce_enc(x, sid),
                    None => x,
                });
            }
        }
        let call_expr = hir::Expr::new(H::Apply { op, args: args.to_vec() }, span);
        self.with_expr_call_guard(&call_expr, env, into, |this| {
            let (params, body, base, def) = if let Some(d) = this.resolve_peel_def(op, env) {
                this.def_target(d, env)?
            } else if let OpRef::Param(l) = op {
                match env.lookup(l, &this.ip.prog)? {
                    LBind::Op(LOp::Lambda(params, body, lenv)) => (params.to_vec(), body, lenv, None),
                    _ => return None,
                }
            } else {
                return None;
            };
            if params.len() != args.len() || this.inline_stack.len() >= INLINE_DEPTH {
                return None;
            }
            let by_name = !st.init && def.is_none_or(|d| this.ip.is_action_level(d));
            // Definitions TLC overrides by Java methods (standard and community
            // modules) evaluate every argument, used or not (the
            // interpreter's `bind_params` without `defer_errors`).
            let eager = !by_name && !this.defers_arg_errors(def);
            let skip_refine = def.is_some_and(|d| this.calls.compiling(d));
            let mut defer_plan = (!eager && !by_name).then(|| this.prepare_defer_plan(&params, args, &body, env, &base, st, skip_refine));
            if this.expr_unwind {
                return None;
            }
            if let Some(d) = def {
                if let Some(x) = this.set_rec_call(d, &params, &body, &base, args, env, st, into) {
                    return Some(x);
                }
                if this.expr_unwind {
                    return None;
                }
                if let Some(x) = this.recursive_call(d, &params, &body, &base, args, env, st, into, mode, defer_plan.as_mut()) {
                    return Some(x);
                }
                if this.expr_unwind {
                    return None;
                }
                if mode != SetMode::ActionIter {
                    if let Some(x) = this.helper_call(d, &params, &body, &base, args, env, st, into, mode, defer_plan.as_mut()) {
                        return Some(x);
                    }
                    if this.expr_unwind {
                        return None;
                    }
                }
            }
            if let Some(d) = def {
                // RECURSIVE operators that do not compile to a function are
                // unrolled a few levels; a deeper call is evaluated by the
                // interpreter. Only linear recursion (one self-call) is
                // unrolled: otherwise the unrolled code grows exponentially. (A
                // definition that cannot call itself is on the stack again when
                // an application of it was passed to it as a lazily lowered
                // argument, `Wrap(Wrap(x))`: that is no recursion.)
                let depth = this.inline_stack.iter().filter(|x| **x == d).count();
                let limit = this.expr_unroll_limit(d);
                let deep = depth >= limit && !(depth < CONST_RECURSION_UNROLL && this.const_driven(&params, args, env));
                if depth > 0 && this.ip.is_recursive(d) && (deep || tlx_sema::visit::def_calls(&this.ip.prog, &body, d) != 1) {
                    let x = this.interp(&call_expr, env);
                    return Some(match into {
                        Some(sid) => this.coerce_enc(x, sid),
                        None => x,
                    });
                }
            }
            let (env2, lets) = this.bind_inline_params(&params, args, &body, defer_plan.as_mut(), by_name, eager, env, base, st)?;
            if this.expr_unwind {
                return None;
            }
            if let Some(d) = def {
                this.inline_stack.push(d);
            }
            let out = match into {
                Some(sid) => this.expr_into_mode(&body, &env2, st, sid, mode),
                None => this.expr_with_mode(&body, &env2, st, mode),
            };
            if def.is_some() {
                this.inline_stack.pop();
            }
            Some(let_in(lets.into_iter().rev(), out))
        })
    }

    /// `f[a]` / `f[a, b, ...]` for a function definition
    /// `f[x \in S, y \in T, ...] == body` (not precomputed): inlined with
    /// the binders bound to the arguments (checked to be in their domains;
    /// the function is applied lazily, as TLC does). Recursive definitions
    /// are compiled functions (see `recursive_fn_call`), else unrolled like
    /// RECURSIVE operators (linear recursion only; deeper
    /// applications are evaluated by the interpreter).
    pub(super) fn inline_fn_def(&mut self, func: &hir::Expr, args: &[hir::Expr], env: &LEnv, st: &St) -> Option<Expr> {
        self.inline_fn_def_into(func, args, env, st, None)
    }

    /// `inline_fn_def`; with `into`, a recursive definition is compiled to
    /// a function returning that encoding. Handles both function definitions
    /// (`DefKind::Fn`) and direct function constructors (`H::FnConstruct`)
    /// through the shared binder/domain/body lowering in `inline_fn_level`.
    pub(super) fn inline_fn_def_into(
        &mut self,
        func: &hir::Expr,
        args: &[hir::Expr],
        env: &LEnv,
        st: &St,
        into: Option<ShapeId>,
    ) -> Option<Expr> {
        let app_expr = hir::Expr::new(H::FnApp { func: func.clone(), args: args.to_vec() }, func.span);
        self.with_expr_call_guard(&app_expr, env, into, |this| {
            let (target, primed_target) = this.fn_target_of(func, env, !st.init)?;
            let (bounds, body, base_env, def_id) = match &target {
                FnTarget::Def(d, denv) => {
                    let DefKind::Fn { bounds, body } = &this.ip.prog.defs[d.idx()].kind else { return None };
                    (bounds.as_slice(), body, this.def_env(*d, denv), Some(*d))
                }
                FnTarget::Construct(bounds, body, cenv) => (bounds.as_slice(), body, cenv.clone(), None),
            };
            let (vars, bound_args) = this.match_fn_bounds_and_args(bounds, args, env)?;
            let Some(d) = def_id else {
                let out = this.inline_fn_level(None, &vars, body, &bound_args, &base_env, primed_target, st)?;
                return Some(match into {
                    Some(sid) => this.coerce_enc(out, sid),
                    None => out,
                });
            };
            let denv = match &target {
                FnTarget::Def(_, denv) => denv,
                FnTarget::Construct(..) => unreachable!(),
            };
            let calls = tlx_sema::visit::def_calls(&this.ip.prog, body, d);
            if calls > 0 {
                if primed_target {
                    return None;
                }
                if let Some(x) = this.recursive_fn_call(d, &vars, body, &bound_args, denv, calls, into, st) {
                    return Some(x);
                }
                if this.expr_unwind {
                    return None;
                }
            }
            // Else linear recursion only (possibly through LET definitions).
            if calls > 1 {
                return None;
            }
            let depth = this.inline_stack.iter().filter(|x| **x == d).count();
            if calls == 0 && depth > 0 {
                return None;
            }
            let limit = this.expr_unroll_limit(d);
            let const_args = depth < CONST_RECURSION_UNROLL && bound_args.iter().all(|(a, aenv)| this.const_value(a, aenv).is_some());
            if depth >= limit && !const_args {
                // Deeper applications are evaluated by the interpreter,
                // in the result representation the unrolling assumes.
                let ty = match this.fn_result.iter_mut().rev().find(|(x, _, _)| *x == d) {
                    Some((_, t, used)) => {
                        *used = true;
                        *t
                    }
                    None => Ty::Val,
                };
                let x = this.interp(&app_expr, env);
                return Some(match ty {
                    Ty::Val => x,
                    Ty::Int | Ty::Bool => Expr::new(ty, ExprKind::Convert(x)),
                    Ty::Enc(sid) => this.coerce_enc(x, sid),
                });
            }
            if depth == 0 && calls == 1 {
                // The result type is not known before lowering the body: assume
                // a scalar one when the body could produce an Int/Bool and keep
                // the first assumption that either was never consulted or matches
                // the lowered result, restoring the frame on every retry/abort.
                let non_scalar_into = into.is_some_and(|sid| !matches!(this.typing.shape(sid), Shape::Int { .. } | Shape::Bool));
                let mut ty = if non_scalar_into || this.expr_clearly_non_scalar(body) { Ty::Val } else { Ty::Int };
                loop {
                    let mark = this.frame.snapshot();
                    this.fn_result.push((d, ty, false));
                    let out = this.inline_fn_level(Some(d), &vars, body, &bound_args, &base_env, primed_target, st);
                    let (_, _, used) = this.fn_result.pop().expect("balanced fn_result");
                    if this.expr_unwind {
                        this.frame.restore(mark);
                        return None;
                    }
                    match out.as_ref().map(|x| x.ty) {
                        None => {
                            this.frame.restore(mark);
                            return None;
                        }
                        Some(t) if !used || t == ty || ty == Ty::Val => return out,
                        // Retry with the type the unrolling produced (if scalar).
                        Some(Ty::Bool) if ty == Ty::Int => {
                            this.frame.restore(mark);
                            ty = Ty::Bool;
                        }
                        _ => {
                            this.frame.restore(mark);
                            ty = Ty::Val;
                        }
                    }
                }
            }
            this.inline_fn_level(Some(d), &vars, body, &bound_args, &base_env, primed_target, st)
        })
    }

    /// Flatten function binders and match them to application arguments
    /// (`f[a, b]` or `f[<<a, b>>]`).
    fn match_fn_bounds_and_args(
        &self,
        bounds: &[hir::Bound],
        args: &[hir::Expr],
        env: &LEnv,
    ) -> Option<(Vec<(BoundVars, hir::Expr)>, Vec<(hir::Expr, LEnv)>)> {
        let mut vars: Vec<(BoundVars, hir::Expr)> = Vec::new();
        for b in bounds {
            match &b.vars {
                BoundVars::Many(vs) => vars.extend(vs.iter().map(|v| (BoundVars::Many(vec![*v]), b.set.clone()))),
                BoundVars::Tuple(_) => vars.push((b.vars.clone(), b.set.clone())),
            }
        }
        let bound_args: Vec<(hir::Expr, LEnv)> = if args.len() == vars.len() {
            args.iter().map(|a| (a.clone(), env.clone())).collect()
        } else if args.len() == 1 && vars.len() > 1 {
            let (t, tenv) = self.peel(&args[0], env)?;
            let H::Tuple(es) = &*t.kind else { return None };
            if es.len() != vars.len() {
                return None;
            }
            es.iter().map(|a| (a.clone(), tenv.clone())).collect()
        } else {
            return None;
        };
        Some((vars, bound_args))
    }

    /// Maximum non-constant unroll depth for recursive definition `d`, scaled
    /// down when already nested inside distinct enclosing recursive definitions
    /// on `inline_stack` to prevent multiplicative `RECURSION_UNROLL^k` blowup.
    fn expr_unroll_limit(&self, d: hir::DefId) -> usize {
        let mut outer_rec = 0usize;
        for (i, &x) in self.inline_stack.iter().enumerate() {
            if x != d && (self.ip.is_recursive(x) || self.ip.is_recursive_fn(x)) && !self.inline_stack[..i].contains(&x) {
                outer_rec += 1;
            }
        }
        match outer_rec {
            0 => RECURSION_UNROLL,
            1 => 2,
            _ => 1,
        }
    }

    /// Whether recursive unrolling of a `RECURSIVE` definition at `depth` has
    /// reached its limit (`RECURSION_UNROLL`, or `CONST_RECURSION_UNROLL` when
    /// all non-operator arguments are compile-time constants or passed through
    /// unchanged).
    pub(super) fn recursion_limit_hit(&self, depth: usize, params: &[LocalId], args: &[hir::Expr], env: &LEnv) -> bool {
        depth >= RECURSION_UNROLL && !(depth < CONST_RECURSION_UNROLL && self.const_driven(params, args, env))
    }

    /// The arguments of a recursive call are compile-time constants, passed
    /// through unchanged (`params[i]` as argument `i`) or operators.
    fn const_driven(&self, params: &[LocalId], args: &[hir::Expr], env: &LEnv) -> bool {
        params.iter().zip(args).all(|(p, a)| {
            self.ip.prog.locals[p.idx()].arity > 0 || matches!(&*a.kind, H::Local(l) if l == p) || self.const_value(a, env).is_some()
        })
    }

    /// `e` denotes a function definition (see `fn_def_of`) with constant
    /// domains: passing it by name cannot skip an error.
    pub(super) fn is_lazy_fn_ref(&self, e: &hir::Expr, env: &LEnv) -> bool {
        let Some((d, denv)) = self.fn_def_of(e, env) else { return false };
        let DefKind::Fn { bounds, .. } = &self.ip.prog.defs[d.idx()].kind else { return false };
        let benv = self.def_env(d, &denv);
        bounds.iter().all(|b| self.const_value(&b.set, &benv).is_some())
    }

    /// Whether `e` denotes any non-precomputed function definition (`DefKind::Fn`,
    /// constant or dynamic bounds) or function constructor (`H::FnConstruct`)
    /// behind 0-ary definitions, thunks, or prime.
    pub(super) fn is_lazy_fn_target(&self, e: &hir::Expr, env: &LEnv) -> bool {
        self.fn_target_of(e, env, true).is_some()
    }

    /// The function definition `f[x \in S] == ...` (not precomputed) that
    /// `func` denotes (through 0-ary definitions and by-name arguments), and
    /// the environment of its use.
    fn fn_def_of(&self, func: &hir::Expr, env: &LEnv) -> Option<(hir::DefId, LEnv)> {
        match self.fn_target_of(func, env, false)? {
            (FnTarget::Def(d, denv), false) => Some((d, denv)),
            _ => None,
        }
    }

    /// The function definition `f[x \in S] == ...` or function constructor
    /// `[x \in S |-> body]` that `func` denotes through 0-ary definitions and
    /// by-name arguments, together with the environment of its use and whether
    /// an enclosing `'` primes its domain and body.
    fn fn_target_of(&self, func: &hir::Expr, env: &LEnv, allow_prime: bool) -> Option<(FnTarget, bool)> {
        let (mut e, mut env) = (func.clone(), env.clone());
        let mut primed = false;
        for _ in 0..16 {
            match &*e.kind {
                H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                    Some(LBind::Thunk(x, xenv)) => (e, env) = (x, xenv),
                    _ => return None,
                },
                H::Builtin { op: B::Prime, args }
                    if allow_prime && !primed && !self.primed && args.len() == 1 && !self.ip.is_builtin_overridden(B::Prime) =>
                {
                    primed = true;
                    e = args[0].clone();
                }
                H::FnConstruct { bounds, body } => return Some((FnTarget::Construct(bounds.clone(), body.clone(), env), primed)),
                H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                    let d = self.ip.redirect_def(*d);
                    if self.ip.has_def_value(d) || self.ip.prog.defs[d.idx()].builtin.is_some() {
                        return None;
                    }
                    match &self.ip.prog.defs[d.idx()].kind {
                        DefKind::Fn { .. } => return Some((FnTarget::Def(d, env), primed)),
                        DefKind::Op(body) if !self.inline_stack.contains(&d) => {
                            let base = self.def_env(d, &env);
                            (e, env) = (body.clone(), base);
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        None
    }

    /// One level of `inline_fn_def`: `body` with the binders bound to `args`
    /// (each in its environment); `base_env` is the environment of the
    /// function's domain and body. Arguments and `body` lower under the
    /// caller's `self.keep_lazy`, while domain membership checks lower under
    /// `keep_lazy = true` (matching TLC `OPCODE_fa` + `OPCODE_fc`/`OPCODE_rfs`).
    /// When `primed_target` is set (`(f')[args]`), arguments lower in the
    /// caller's state while domain checks and `body` lower primed.
    #[allow(clippy::too_many_arguments)]
    fn inline_fn_level(
        &mut self,
        def: Option<hir::DefId>,
        vars: &[(BoundVars, hir::Expr)],
        body: &hir::Expr,
        args: &[(hir::Expr, LEnv)],
        base_env: &LEnv,
        primed_target: bool,
        st: &St,
    ) -> Option<Expr> {
        self.try_speculative(|this| {
            let mut benv = base_env.clone();
            let mut binds = Vec::new();
            let mut checks = Vec::new();
            for ((vars, set), (arg, aenv)) in vars.iter().zip(args) {
                if let BoundVars::Tuple(ls) = vars {
                    let in_dom = this.bind_tuple_arg(ls, set, arg, aenv, &mut benv, &mut binds, primed_target, st)?;
                    checks.push(in_dom);
                    continue;
                }
                let v = vars.locals()[0];
                let a = this.expr(arg, aenv, st);
                if this.expr_unwind || (a.ty == Ty::Val && !matches!(&*a.kind, ExprKind::Const(_))) {
                    return None;
                }
                let (a, bind) = this.share(a);
                binds.extend(bind);
                benv = benv.bind(v, LBind::Ir(a));
                let x = hir::Expr::new(H::Local(v), set.span);
                let in_dom = this.with_primed(primed_target, |this| this.with_keep_lazy(true, |this| this.typed_in(&x, set, &benv, st)));
                if this.expr_unwind || in_dom.ty != Ty::Bool {
                    return None;
                }
                checks.push(in_dom);
            }
            if let Some(d) = def {
                this.inline_stack.push(d);
            }
            let out = this.with_primed(primed_target, |this| this.with_guarded_branch(true, |this| this.expr(body, &benv, st)));
            if def.is_some() {
                this.inline_stack.pop();
            }
            if this.expr_unwind {
                return None;
            }
            let fail = Expr::new(out.ty, ExprKind::Fail("Attempted to apply function to an argument not in its domain.".into()));
            let in_dom = if checks.len() == 1 { checks.pop().unwrap() } else { and(checks) };
            Some(let_in(binds.into_iter().rev(), Expr::new(out.ty, ExprKind::If(in_dom, out, fail))))
        })
    }

    /// Bind the tuple binder `ls` (of domain `set`) of a function definition
    /// or constructor to the argument `arg`: a tuple literal binds its lowered
    /// components, a constant its components, an encoded tuple its slots.
    /// Returns the domain check (`arg \in set`, lowered under `keep_lazy = true`,
    /// after which the argument is known to be a tuple of the binder's length).
    #[allow(clippy::too_many_arguments)]
    fn bind_tuple_arg(
        &mut self,
        ls: &[LocalId],
        set: &hir::Expr,
        arg: &hir::Expr,
        aenv: &LEnv,
        benv: &mut LEnv,
        binds: &mut Vec<(Temp, Expr)>,
        primed_target: bool,
        st: &St,
    ) -> Option<Expr> {
        if let Some((t, tenv)) = self.peel(arg, aenv) {
            if let H::Tuple(es) = &*t.kind {
                if es.len() != ls.len() {
                    return None;
                }
                // The components, then `<<l1, ..., ln>> \in set`.
                for (l, c) in ls.iter().zip(es) {
                    let x = self.expr(c, &tenv, st);
                    if self.expr_unwind || (x.ty == Ty::Val && !matches!(&*x.kind, ExprKind::Const(_))) {
                        return None;
                    }
                    let (x, bind) = self.share(x);
                    binds.extend(bind);
                    *benv = benv.bind(*l, LBind::Ir(x));
                }
                let span = set.span;
                let tuple = hir::Expr::new(H::Tuple(ls.iter().map(|l| hir::Expr::new(H::Local(*l), span)).collect()), span);
                let in_dom = self.with_primed(primed_target, |this| this.with_keep_lazy(true, |this| this.typed_in(&tuple, set, benv, st)));
                if self.expr_unwind {
                    return None;
                }
                return (in_dom.ty == Ty::Bool).then_some(in_dom);
            }
        }
        let a = self.expr(arg, aenv, st);
        if self.expr_unwind {
            return None;
        }
        let (a, bind) = self.share(a);
        binds.extend(bind);
        let parts: Vec<Expr> = match &*a.kind {
            ExprKind::Const(Value::Tuple(vs)) if vs.len() == ls.len() => vs.iter().map(|v| const_expr(v.clone())).collect(),
            _ if a.ty == Ty::Val => return None,
            // Once in the domain, the argument is a tuple of the binder's
            // length (or the definition's domain is not made of such
            // tuples: then binding is an error the check does not make).
            _ => match self.tuple_parts(ls.len(), &a)? {
                (parts, None) => parts,
                (_, Some(_)) => return None,
            },
        };
        for (l, p) in ls.iter().zip(parts) {
            *benv = benv.bind(*l, LBind::Ir(p));
        }
        let in_dom = self.with_primed(primed_target, |this| this.with_keep_lazy(true, |this| this.member_of(a, set, benv, st)));
        if self.expr_unwind {
            return None;
        }
        (in_dom.ty == Ty::Bool).then_some(in_dom)
    }

    /// Whether the operator (definition `def`, else a LAMBDA) takes its
    /// arguments lazily, so that an unused failing argument is no error
    /// (see `Interp::defers_arg_errors`).
    pub(super) fn defers_arg_errors(&self, def: Option<hir::DefId>) -> bool {
        def.is_none_or(|d| self.ip.defers_arg_errors(d))
    }

    /// A record or tuple literal (behind definitions / by-name arguments):
    /// projections of it select components without building it.
    pub(super) fn is_product_literal(&self, e: &hir::Expr, env: &LEnv) -> bool {
        self.peel(e, env).is_some_and(|(p, _)| matches!(&*p.kind, H::Record(_) | H::Tuple(_)))
    }
}

/// Target of an inlinable function application (`fn_target_of`).
enum FnTarget {
    Def(hir::DefId, LEnv),
    Construct(Vec<hir::Bound>, hir::Expr, LEnv),
}

/// Builtins that are pure functions of their (evaluated) arguments.
fn is_strict_value_op(op: B) -> bool {
    op.is_strict_value_op()
}

fn contains_interp(e: &Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::Interp { .. });
    if !found {
        e.for_each_child(&mut |c| found |= contains_interp(c));
    }
    found
}

/// Number of references to local `l` in `e`, including the bodies of the
/// LET definitions of `e` (each lowered where it is applied).
pub(super) fn local_uses(prog: &tlx_sema::Program, e: &hir::Expr, l: LocalId) -> usize {
    tlx_sema::visit::local_uses(prog, e, l)
}

/// `max(a, b)` of two integer expressions, both evaluated (in order).
fn imax(a: Expr, b: Expr) -> Expr {
    let lt = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, a.clone(), b.clone()));
    Expr::new(Ty::Int, ExprKind::If(lt, b, a))
}

/// `min(a, b)` of two integer expressions, both evaluated (in order).
fn imin(a: Expr, b: Expr) -> Expr {
    let lt = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Lt, a.clone(), b.clone()));
    Expr::new(Ty::Int, ExprKind::If(lt, a, b))
}

/// Lowered interval decomposition for `interval_quant` and `union_map_quant`.
struct IntervalPlan {
    visit: Vec<(Expr, Expr)>,
    skip: Vec<(Expr, Expr)>,
    binds: Vec<(Temp, Expr)>,
    /// Upper bound on the resulting set's cardinality, if statically known.
    result_card: Option<usize>,
}

struct IntervalPart {
    visit: Vec<(Expr, Expr)>,
    skip: Vec<(Expr, Expr)>,
    result_card: Option<usize>,
}

/// Wrap `body` in nested `Exists`/`Forall` quantifiers over `slots` (first
/// slot innermost, matching TLC's `ContextEnumerator`).
pub(super) fn wrap_quant_slots(kind: QuantKind, slots: &[(Temp, Expr, Option<Expr>)], body: Expr) -> Expr {
    slots.iter().fold(body, |body, (bind, set, check)| {
        let body = binders::checked(check.clone(), body);
        let k = match kind {
            QuantKind::Exists => ExprKind::Exists { bind: *bind, set: set.clone(), body },
            QuantKind::Forall => ExprKind::Forall { bind: *bind, set: set.clone(), body },
        };
        Expr::new(Ty::Bool, k)
    })
}

/// Whether every quantifier of `e` loops over a source the code generators
/// can iterate: a boxed source makes the whole quantifier one host region,
/// whatever its body (a boxed body alone becomes regions of its own).
fn loops_native(e: &Expr) -> bool {
    let here = match &*e.kind {
        ExprKind::Exists { set, .. } | ExprKind::Forall { set, .. } | ExprKind::Choose { set, .. } => set.is_typed_source(),
        _ => true,
    };
    let mut ok = here;
    e.for_each_child(&mut |c| ok = ok && loops_native(c));
    ok
}

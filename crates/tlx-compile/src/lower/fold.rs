//! Folds (`MapThenFoldSet` from the Folds module, which `FoldSet`,
//! `FoldFunction`, `SumSet`, ... are built on), unrolled when the order of
//! the elements is known at compile time.
//!
//! `MapThenFoldSet(op, base, f, choose, S)` takes x1 = choose(S),
//! x2 = choose(S \ {x1}), ... and computes op(f(x1), op(f(x2), ... base)).
//! With the usual `choose(s) == CHOOSE x \in s : TRUE` the elements come in
//! ascending (TLC) order, so the fold is unrolled from the largest element
//! down. `S` may be a constant set or `1..Len(s)` of an encoded sequence
//! (unrolled up to its capacity, each step guarded by the length).
//!
//! `FoldFunction(op, base, fun)` / `FoldSeq(op, base, seq)` (Java overrides
//! in TLC: `acc = op(fun[i], acc)` for `i` in `DOMAIN fun` in TLC order) are
//! unrolled over the domain of an encoded function, tuple, record or
//! sequence (up to its capacity, each step guarded by the length).

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, ExprKind as H, OpRef};
use tlx_value::Value;

use super::*;

impl Lowerer<'_> {
    /// Maximum element/slot count unrolled by a fold at the current nesting
    /// depth (`fold_unroll_depth`), bounding multiplicative unrolling across
    /// nested `MapThenFoldSet` / `FoldFunction` / `FoldSeq` / `FoldFunctionOnSet`
    /// calls (mirroring `expr_unroll_limit`).
    fn max_fold_unroll_elems(&self) -> usize {
        match self.fold_unroll_depth {
            0 => 64,
            1 => 8,
            _ => 1,
        }
    }

    /// Run `f` with `fold_unroll_depth` incremented by 1, restoring the
    /// previous depth on every return path (`CODE-12`).
    fn with_fold_unroll<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.fold_unroll_depth += 1;
        let out = f(self);
        self.fold_unroll_depth -= 1;
        out
    }

    pub(super) fn typed_fold(&mut self, args: &[hir::Expr], env: &LEnv, st: &St) -> Option<Expr> {
        let [op, base, f, choose, set] = args else { return None };
        if !self.is_min_chooser(choose, env) {
            return None;
        }
        let op = self.op_arg(op, env).ok()?;
        let f = self.op_arg(f, env).ok()?;
        if self.is_non_operator_arg(&op, env) || self.is_non_operator_arg(&f, env) {
            return None;
        }
        self.try_speculative(|this| {
            let max_elems = this.max_fold_unroll_elems();
            let s = this.expr(set, env, st);
            if this.expr_unwind {
                return None;
            }
            // The elements, in ascending order, each with an optional guard.
            let mut len_bind = None;
            let elems: Vec<(Expr, Option<Expr>)> = match &*s.kind {
                ExprKind::Const(v) => {
                    if tlx_value::ops::size_if_known(v).is_some_and(|n| n > max_elems as i64) {
                        return None;
                    }
                    let es = consts::with_const_fuel(|| tlx_value::ops::enumerate_normalized(v)).ok()?;
                    if es.len() > max_elems {
                        return None;
                    }
                    es.into_iter().map(|e| (const_expr(e), None)).collect()
                }
                ExprKind::ValOp { op: B::DotDot, args } => {
                    let lo = this.as_int(args[0].clone()).ok()?;
                    let hi = this.as_int(args[1].clone()).ok()?;
                    let (ExprKind::Const(Value::Int(1)), ExprKind::SeqLen(seq)) = (&*lo.kind, &*hi.kind) else { return None };
                    let Some(Shape::Seq { max_len, .. }) = this.shape_of(seq.ty).cloned() else { return None };
                    if max_len > max_elems {
                        return None;
                    }
                    let (len, bind) = this.share(hi.clone());
                    len_bind = bind;
                    (1..=max_len as i64)
                        .map(|i| (int_lit(i), Some(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, int_lit(i), len.clone())))))
                        .collect()
                }
                _ => return this.sum_fold(&op, base, Some(&f), s, env, st),
            };
            // The accumulator takes the encoding of f(x). Probe inside a
            // nested rollback so probe temps and materialized defs never leak.
            let (first, first_guard) = elems.first()?;
            let mut sid = None;
            let _ = this.with_fold_unroll(|this| {
                this.try_speculative(|this| {
                    let probe = this
                        .with_guarded_branch(first_guard.is_some(), |this| this.apply_op_lowered(&f, vec![first.clone()], env, st, None))?;
                    if !this.expr_unwind {
                        if let Ty::Enc(s) = probe.ty {
                            sid = Some(s);
                        }
                    }
                    None::<()>
                })
            });
            let sid = sid?;
            let b = this.expr_into(base, env, st, sid);
            if this.expr_unwind {
                return None;
            }
            let acc = this.coerce_enc(b, sid);
            let acc = this.with_fold_unroll(|this| {
                let mut acc = acc;
                for (x, guard) in elems.into_iter().rev() {
                    if this.expr_unwind {
                        return None;
                    }
                    let guarded = guard.is_some();
                    let fx = this.with_guarded_branch(guarded, |this| this.apply_op_lowered(&f, vec![x], env, st, None))?;
                    if this.expr_unwind {
                        return None;
                    }
                    let (prev, bind) = this.share(acc);
                    let step =
                        this.with_guarded_branch(guarded, |this| this.apply_op_lowered(&op, vec![fx, prev.clone()], env, st, Some(sid)))?;
                    if this.expr_unwind {
                        return None;
                    }
                    let step = this.coerce_enc(step, sid);
                    let next = match guard {
                        Some(g) => Expr::new(Ty::Enc(sid), ExprKind::If(g, step, prev)),
                        None => step,
                    };
                    acc = let_in(bind, next);
                }
                Some(acc)
            })?;
            Some(let_in(len_bind, acc))
        })
    }

    /// `FoldSet(op, base, S)` (FiniteSetsExt): `acc = op(x, acc)` over S in
    /// TLC's order; a sum over an encoded set (see `sum_fold`).
    pub(super) fn typed_fold_set(&mut self, args: &[hir::Expr], env: &LEnv, st: &St) -> Option<Expr> {
        let [op, base, set] = args else { return None };
        let op = self.op_arg(op, env).ok()?;
        if self.is_non_operator_arg(&op, env) {
            return None;
        }
        self.try_speculative(|this| {
            let s = this.expr(set, env, st);
            this.sum_fold(&op, base, None, s, env, st)
        })
    }

    /// `base + f(x1) + f(x2) + ...` over the elements of the encoded set
    /// `s` (`f` absent: the elements themselves) when `op` is the integer
    /// `+`: a `Fold` in the encoded order. Only when the base and every
    /// addend have the same sign by their static ranges: the partial sums
    /// then grow monotonically, so they overflow in any order exactly when
    /// the total does (as it does in TLC's order).
    fn sum_fold(&mut self, op: &LOp, base: &hir::Expr, f: Option<&LOp>, s: Expr, env: &LEnv, st: &St) -> Option<Expr> {
        if !matches!(op, LOp::Ref(OpRef::Builtin(B::Plus))) || self.ip.is_builtin_overridden(B::Plus) {
            return None;
        }
        let s = self.set_operand(s);
        if !matches!(self.shape_of(s.ty), Some(Shape::Set { .. })) {
            return None;
        }
        let (src, ety) = self.typed_iter_in(s, true);
        if !src.is_typed_source() {
            return None;
        }
        let t = self.iter_temp(ety, &src);
        let x = temp_ref(ety, t);
        let body = match f {
            Some(f) => self.with_guarded_branch(true, |this| this.apply_op_lowered(f, vec![x], env, st, None))?,
            None => x,
        };
        let body = self.as_int(body).ok()?;
        let b = self.expr(base, env, st);
        let b = self.as_int(b).ok()?;
        let (br, xr) = (self.int_range(&b)?, self.int_range(&body)?);
        if !same_sign_sum(br, xr) {
            return None;
        }
        let sum = Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: t, set: src, body });
        Some(Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, b, sum)))
    }

    /// `FoldFunctionOnSet(op, base, fun, indices)` over a fixed-domain encoded
    /// `fun` (`Shape::Fcn` without `FcnWitness::Dynamic`, `Shape::Tuple`,
    /// `Shape::Record`, `<= max_fold_unroll_elems()` slots):
    /// - Case 1: `indices` peels to `{i \in S : P(i)}` with constant `S \subseteq dom`
    ///   (evaluates `P(i)` in TLC order without materializing an intermediate set);
    /// - Case 2: `indices` lowers to a constant subset `iv \subseteq dom`;
    /// - Case 3: `indices` lowers to `lo..hi` or an encoded `Shape::Set`
    ///   (emits an upfront `indices \subseteq dom` check preserving out-of-domain
    ///   errors, then guards each slot in ascending TLC order).
    pub(super) fn typed_fold_function_on_set(&mut self, args: &[hir::Expr], env: &LEnv, st: &St) -> Option<Expr> {
        let [op, base, fun, indices] = args else { return None };
        let op = self.op_arg(op, env).ok()?;
        if self.is_non_operator_arg(&op, env) {
            return None;
        }
        self.try_speculative(|this| this.typed_fold_function_on_set_inner(&op, base, fun, indices, env, st))
    }

    fn typed_fold_function_on_set_inner(
        &mut self,
        op: &LOp,
        base: &hir::Expr,
        fun: &hir::Expr,
        indices: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> Option<Expr> {
        let f = self.expr(fun, env, st);
        if self.expr_unwind {
            return None;
        }
        let f = self.encode_const_fn(f);
        let shape = self.shape_of(f.ty)?.clone();
        let fixed_ok = match &shape {
            Shape::Fcn { witness, .. } => *witness != tlx_layout::FcnWitness::Dynamic,
            Shape::Tuple(_) | Shape::Record(_) => true,
            _ => false,
        };
        if !fixed_ok {
            return None;
        }
        let (f, f_bind) = self.share(f);
        let ordered = self.ordered_fixed_slots(&f, &shape)?;
        let mut pre_binds: Vec<(Temp, Expr)> = f_bind.into_iter().collect();

        // Case 1: HIR `{i \in S : P(i)}` over a constant subset `S \subseteq dom`.
        let saved_len = pre_binds.len();
        let (subset_ok, elems) = if let Some(elems) = self.try_speculative(|this| {
            let res = this.fold_on_set_filter(indices, env, st, &ordered, &mut pre_binds);
            if res.is_none() || this.expr_unwind {
                pre_binds.truncate(saved_len);
                return None;
            }
            res
        }) {
            (None, elems)
        } else {
            pre_binds.truncate(saved_len);
            self.fold_on_set_lowered(indices, env, st, &ordered, &mut pre_binds)?
        };
        let mut acc = self.unroll_guarded_fold(op, base, elems, env, st)?;
        if let Some(ok) = subset_ok {
            let fail = Expr::new(acc.ty, ExprKind::Fail("Attempted to apply function to an argument not in its domain.".into()));
            acc = Expr::new(acc.ty, ExprKind::If(ok, acc, fail));
        }
        Some(let_in(pre_binds.into_iter().rev(), acc))
    }

    /// Case 1 of `typed_fold_function_on_set`: `indices` peels to
    /// `{i \in S : P(i)}` with a single binder over constant `S \subseteq dom`.
    /// Pre-binds every `P(k)` in ascending TLC order before the fold loop so
    /// predicate errors run eagerly before fold steps, matching TLC.
    fn fold_on_set_filter(
        &mut self,
        indices: &hir::Expr,
        env: &LEnv,
        st: &St,
        ordered: &[(Value, Expr)],
        pre_binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<Vec<(Expr, Option<Expr>)>> {
        let (p, penv) = self.peel_call(indices, env)?;
        let H::SetFilter { bound, pred } = &*p.kind else { return None };
        if !binders::single_binder(bound) || self.volatile_expr(pred, &penv) {
            return None;
        }
        let sv = self.const_value(&bound.set, &penv)?;
        let limit = (ordered.len() as i64).min(tlx_value::limits::growth_limit());
        let s_elems = enumerate_bounded_subset(&sv, limit)?;
        let mut matched = Vec::with_capacity(s_elems.len());
        for k in &s_elems {
            if !tlx_value::order::self_comparison_is_inert(k) {
                return None;
            }
            let (_, slot) = ordered.iter().find(|(d, _)| tlx_value::order::eq_tlc(d, k) == Ok(true))?;
            matched.push((k, slot));
        }
        let saved_len = pre_binds.len();
        self.with_fold_unroll(|this| {
            let mut elems = Vec::with_capacity(matched.len());
            for (i, (k, slot)) in matched.into_iter().enumerate() {
                if this.expr_unwind {
                    pre_binds.truncate(saved_len);
                    return None;
                }
                let Some(kenv) = binders::bind_const(&bound.vars, k, &penv) else {
                    pre_binds.truncate(saved_len);
                    return None;
                };
                let g = this.with_guarded_branch(i > 0, |this| this.bool_expr(pred, &kenv, st));
                if this.expr_unwind {
                    pre_binds.truncate(saved_len);
                    return None;
                }
                let (g, bg) = this.share(g);
                pre_binds.extend(bg);
                if is_false(&g) {
                    continue;
                }
                let guard = (!matches!(&*g.kind, ExprKind::Const(Value::Bool(true)))).then_some(g);
                elems.push((slot.clone(), guard));
            }
            Some(elems)
        })
    }

    /// Cases 2 & 3 of `typed_fold_function_on_set`: lowered constant subset,
    /// `lo..hi` interval, or encoded `Shape::Set`.
    fn fold_on_set_lowered(
        &mut self,
        indices: &hir::Expr,
        env: &LEnv,
        st: &St,
        ordered: &[(Value, Expr)],
        pre_binds: &mut Vec<(Temp, Expr)>,
    ) -> Option<(Option<Expr>, Vec<(Expr, Option<Expr>)>)> {
        let mut idx = self.extensional_set_expr(indices, env, st);
        while let ExprKind::Let { temp, value, body } = &*idx.kind {
            pre_binds.push((*temp, value.clone()));
            idx = body.clone();
        }
        // Case 2: compile-time constant subset `iv \subseteq dom`.
        if let ExprKind::Const(iv) = &*idx.kind {
            let iv_elems = enumerate_bounded_subset(iv, ordered.len() as i64)?;
            let mut elems = Vec::with_capacity(iv_elems.len());
            for k in &iv_elems {
                if !tlx_value::order::self_comparison_is_inert(k) {
                    return None;
                }
                let (_, slot) = ordered.iter().find(|(d, _)| tlx_value::order::eq_tlc(d, k) == Ok(true))?;
                elems.push((slot.clone(), None));
            }
            return Some((None, elems));
        }
        // Case 3a: dynamic integer interval `lo..hi`.
        if !self.ip.is_builtin_overridden(B::DotDot) {
            if let ExprKind::ValOp { op: B::DotDot, args } = &*idx.kind {
                let dom_ints: Vec<i64> = ordered
                    .iter()
                    .map(|(k, _)| match k {
                        Value::Int(n) => Some(*n),
                        _ => None,
                    })
                    .collect::<Option<_>>()?;
                let lo = self.as_int(args[0].clone()).ok()?;
                let hi = self.as_int(args[1].clone()).ok()?;
                let (lo, blo) = self.share(lo);
                let (hi, bhi) = self.share(hi);
                pre_binds.extend(blo);
                pre_binds.extend(bhi);
                let mut disj = vec![Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Gt, lo.clone(), hi.clone()))];
                for (r_lo, r_hi) in contiguous_int_runs(&dom_ints) {
                    disj.push(and(vec![
                        Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, lo.clone(), int_lit(r_lo))),
                        Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, hi.clone(), int_lit(r_hi))),
                    ]));
                }
                let elems = dom_ints
                    .into_iter()
                    .zip(ordered.iter())
                    .map(|(k, (_, slot))| {
                        let g = and(vec![
                            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, lo.clone(), int_lit(k))),
                            Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, int_lit(k), hi.clone())),
                        ]);
                        (slot.clone(), Some(g))
                    })
                    .collect();
                return Some((Some(or(disj)), elems));
            }
        }
        // Case 3b: encoded `Shape::Set` subset.
        let Ty::Enc(isid) = idx.ty else { return None };
        let idx_shape = self.typing.shape(isid).clone();
        if !matches!(idx_shape, Shape::Set { .. }) {
            return None;
        }
        let dom_val = Value::set_from(ordered.iter().map(|(k, _)| k.clone()).collect()).ok()?;
        let (idx, b_idx) = self.share(idx);
        pre_binds.extend(b_idx);
        let subset_ok = self.member_subset(&idx, &idx_shape, &dom_val, 0)?;
        let mut elems = Vec::with_capacity(ordered.len());
        for (k, slot) in ordered {
            if self.expr_unwind {
                return None;
            }
            let g = to_bool(self.member_lowered(const_expr(k.clone()), None, idx.clone(), env, st));
            if self.expr_unwind || member::has_boxed_member(&g) {
                return None;
            }
            if is_false(&g) {
                continue;
            }
            let guard = (!matches!(&*g.kind, ExprKind::Const(Value::Bool(true)))).then_some(g);
            elems.push((slot.clone(), guard));
        }
        Some((Some(subset_ok), elems))
    }

    /// `FoldFunction(op, base, fun)` and `FoldSeq(op, base, fun)`: unrolled
    /// over the domain of `fun` when its encoding fixes the domain (or
    /// bounds a sequence's length). The accumulator takes the encoding of
    /// the range (an integer when the range is one).
    pub(super) fn typed_fold_function(&mut self, args: &[hir::Expr], env: &LEnv, st: &St) -> Option<Expr> {
        let [op, base, fun] = args else { return None };
        let op = self.op_arg(op, env).ok()?;
        if self.is_non_operator_arg(&op, env) {
            return None;
        }
        self.try_speculative(|this| {
            let max_elems = this.max_fold_unroll_elems();
            let f = this.expr(fun, env, st);
            if this.expr_unwind {
                return None;
            }
            let f = this.encode_const_fn(f);
            let shape = this.shape_of(f.ty)?.clone();
            let (f, f_bind) = this.share(f);
            // The elements f[i] in TLC's order of the domain, each with an
            // optional guard.
            let mut len_bind = None;
            let elems: Vec<(Expr, Option<Expr>)> = match &shape {
                Shape::Seq { elem, max_len } => {
                    if *max_len > max_elems {
                        return None;
                    }
                    let (len, bind) = this.share(Expr::new(Ty::Int, ExprKind::SeqLen(f.clone())));
                    len_bind = bind;
                    (1..=*max_len as i64)
                        .map(|i| {
                            let x = this.seq_index(f.clone(), int_lit(i), elem);
                            (x, Some(Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, int_lit(i), len.clone()))))
                        })
                        .collect()
                }
                Shape::Fcn { .. } | Shape::Tuple(_) | Shape::Record(_) => {
                    let ordered = this.ordered_fixed_slots(&f, &shape)?;
                    ordered.into_iter().map(|(_, slot)| (slot, None)).collect()
                }
                _ => return None,
            };
            let acc = this.unroll_guarded_fold(&op, base, elems, env, st)?;
            Some(let_in(f_bind.into_iter().chain(len_bind), acc))
        })
    }

    /// Slots `(key, slice_expr)` of a fixed-domain encoded function, tuple, or
    /// record (`<= max_fold_unroll_elems()` slots), ordered in ascending TLC
    /// domain order.
    fn ordered_fixed_slots(&mut self, f: &Expr, shape: &Shape) -> Option<Vec<(Value, Expr)>> {
        let slots = self.slots(shape)?;
        if slots.len() > self.max_fold_unroll_elems() {
            return None;
        }
        let dom = Value::set_from(slots.iter().map(|(d, _, _)| d.clone()).collect()).ok()?;
        let order = tlx_value::ops::enumerate_normalized(&dom).ok()?;
        let mut out = Vec::with_capacity(order.len());
        for k in order {
            let (_, loc, sh) = slots.iter().find(|(d, _, _)| *d == k)?;
            let ssid = self.sid(sh);
            out.push((k, Expr::new(Ty::Enc(ssid), ExprKind::Slice { base: f.clone(), loc: *loc })));
        }
        Some(out)
    }

    /// Unroll `acc = op(x_i, acc)` over `elems` in order, skipping any element
    /// whose optional guard evaluates to `FALSE`, starting from `base`.
    /// Shared by `typed_fold_function` and `typed_fold_function_on_set`.
    fn unroll_guarded_fold(&mut self, op: &LOp, base: &hir::Expr, elems: Vec<(Expr, Option<Expr>)>, env: &LEnv, st: &St) -> Option<Expr> {
        if elems.len() > self.max_fold_unroll_elems() {
            return None;
        }
        let Some((first, _)) = elems.first() else {
            return Some(self.expr(base, env, st));
        };
        let Ty::Enc(esid) = first.ty else { return None };
        // The accumulator: an unboxed integer or boolean when the base is
        // one; otherwise the encoding of the elements (or of the base, if
        // of another kind) with its integers widened to all TLC integers:
        // the accumulated values leave the ranges of the elements (e.g.
        // DyadicRationals sums).
        let b = self.expr(base, env, st);
        if self.expr_unwind {
            return None;
        }
        let kind = |l: &Self, s: ShapeId| l.typing.shape(s).kind_key();
        let acc_ty = match (b.ty, &*b.kind) {
            (Ty::Int, _) | (Ty::Val, ExprKind::Const(Value::Int(_))) => Ty::Int,
            (Ty::Bool, _) | (Ty::Val, ExprKind::Const(Value::Bool(_))) => Ty::Bool,
            (Ty::Enc(bs), _) if kind(self, bs) != kind(self, esid) => Ty::Enc(bs),
            _ => Ty::Enc(esid),
        };
        let acc_ty = match acc_ty {
            Ty::Enc(s) if matches!(self.typing.shape(s), Shape::Int { .. }) => Ty::Int,
            Ty::Enc(s) => {
                let wide = widen_ints(self.typing.shape(s));
                Ty::Enc(self.sid(&wide))
            }
            t => t,
        };
        let fit = |l: &mut Self, x: Expr| -> Option<Expr> {
            match acc_ty {
                Ty::Int => l.as_int(x).ok(),
                Ty::Bool => l.as_bool(x).ok(),
                Ty::Enc(s) => Some(l.coerce_enc(x, s)),
                _ => None,
            }
        };
        let acc = fit(self, b)?;
        self.with_fold_unroll(|this| {
            let mut acc = acc;
            for (x, guard) in elems {
                if this.expr_unwind {
                    return None;
                }
                let (prev, bind) = this.share(acc);
                let into = match acc_ty {
                    Ty::Enc(s) => Some(s),
                    _ => None,
                };
                let step =
                    this.with_guarded_branch(guard.is_some(), |this| this.apply_op_lowered(op, vec![x, prev.clone()], env, st, into))?;
                if this.expr_unwind {
                    return None;
                }
                let step = fit(this, step)?;
                let next = match guard {
                    Some(g) => Expr::new(step.ty, ExprKind::If(g, step, prev)),
                    None => step,
                };
                acc = let_in(bind, next);
            }
            Some(acc)
        })
    }

    /// `op` is a lambda/user operator whose body is a bare numeric or string
    /// literal, or a `.cfg` value-bound operator reference — all of which
    /// TLC's native overrides reject upfront (`Interp::native_op_val`).
    pub(super) fn is_non_operator_arg(&self, op: &LOp, env: &LEnv) -> bool {
        match op {
            LOp::Lambda(_, body, _) => matches!(&*body.kind, H::Num(_) | H::Str(_)),
            LOp::Ref(r) => {
                self.ip.fixed_op_value(*r).is_some()
                    || matches!(r, OpRef::Def(d) if self.def_target(*d, env).is_some_and(|(_, body, _, _)| matches!(&*body.kind, H::Num(_) | H::Str(_))))
            }
        }
    }

    /// `LAMBDA s : CHOOSE x \in s : TRUE` (or an operator defined so).
    fn is_min_chooser(&self, choose: &hir::Expr, env: &LEnv) -> bool {
        let (params, body) = match &*choose.kind {
            H::Lambda { params, body } => (params.clone(), body.clone()),
            _ => match self.op_arg(choose, env) {
                Ok(LOp::Ref(OpRef::Def(d))) => match self.def_target(d, env) {
                    Some((params, body, _, _)) => (params.to_vec(), body),
                    None => return false,
                },
                Ok(LOp::Lambda(params, body, _)) => (params.to_vec(), body),
                _ => return false,
            },
        };
        let [p] = &params[..] else { return false };
        let H::Choose { vars: BoundVars::Many(vs), set: Some(set), body } = &*body.kind else { return false };
        vs.len() == 1 && matches!(&*set.kind, H::Local(l) if l == p) && matches!(self.const_value(body, env), Some(Value::Bool(true)))
    }

    /// An operator (argument) applied to lowered values; with `into`, its
    /// body is built in that encoding.
    pub(super) fn apply_op_lowered(&mut self, op: &LOp, args: Vec<Expr>, env: &LEnv, st: &St, into: Option<ShapeId>) -> Option<Expr> {
        let (params, body, base) = match op {
            LOp::Ref(OpRef::Def(d)) => {
                let (params, body, base, _) = self.def_target(*d, env)?;
                (params.to_vec(), body, base)
            }
            LOp::Lambda(params, body, lenv) => (params.to_vec(), body.clone(), lenv.clone()),
            // Integer `+`, `-`, `*` of the standard modules (e.g. `FoldFunction(+, 0, f)`).
            LOp::Ref(OpRef::Builtin(b @ (B::Plus | B::Minus | B::Mul))) if args.len() == 2 && !self.ip.is_builtin_overridden(*b) => {
                let iop = match b {
                    B::Plus => IntOp::Add,
                    B::Minus => IntOp::Sub,
                    _ => IntOp::Mul,
                };
                let mut it = args.into_iter();
                let (x, y) = (it.next()?, it.next()?);
                let (x, y) = (self.as_int(x).ok()?, self.as_int(y).ok()?);
                return Some(Expr::new(Ty::Int, ExprKind::IntBin(iop, x, y)));
            }
            _ => return None,
        };
        if params.len() != args.len() {
            return None;
        }
        let mut env2 = base;
        let mut binds = Vec::new();
        for (p, a) in params.iter().zip(args) {
            let (a, b) = self.share(a);
            binds.extend(b);
            env2 = env2.bind(*p, LBind::Ir(a));
        }
        let out = match into {
            Some(sid) => self.expr_into(&body, &env2, st, sid),
            None => self.expr(&body, &env2, st),
        };
        Some(let_in(binds.into_iter().rev(), out))
    }
}

/// Whether every partial sum `base + x_1 + ... + x_k` stays monotonic
/// (all non-negative or all non-positive), so reordered accumulation
/// overflows if and only if the original sum does.
pub(super) fn same_sign_sum(base: (i64, i64), addend: (i64, i64)) -> bool {
    (base.0 >= 0 && addend.0 >= 0) || (base.1 <= 0 && addend.1 <= 0)
}

/// Enumerate `v` in TLC's normalized order only when its size is statically
/// known without materializing it (`size_if_known`) and at most `max_len`.
fn enumerate_bounded_subset(v: &Value, max_len: i64) -> Option<Vec<Value>> {
    let n = tlx_value::ops::size_if_known(v)?;
    if n > max_len {
        return None;
    }
    let elems = consts::with_const_fuel(|| tlx_value::ops::enumerate_normalized(v)).ok()?;
    (elems.len() as i64 <= max_len).then_some(elems)
}

/// Decompose a strictly ascending slice of integers into maximal contiguous
/// inclusive runs `[lo, hi]`.
fn contiguous_int_runs(ints: &[i64]) -> Vec<(i64, i64)> {
    let mut runs = Vec::new();
    let Some(&first) = ints.first() else { return runs };
    let (mut lo, mut hi) = (first, first);
    for &n in &ints[1..] {
        if hi.checked_add(1) == Some(n) {
            hi = n;
        } else {
            runs.push((lo, hi));
            lo = n;
            hi = n;
        }
    }
    runs.push((lo, hi));
    runs
}

/// `s` with the integer ranges of its record and tuple components widened
/// to all TLC integers.
pub(super) fn widen_ints(s: &Shape) -> Shape {
    match s {
        Shape::Int { .. } => Shape::Int { lo: i32::MIN as i64, hi: i32::MAX as i64 },
        Shape::Record(fs) => Shape::Record(fs.iter().map(|(n, f)| (*n, widen_ints(f))).collect()),
        Shape::Tuple(es) => Shape::Tuple(es.iter().map(widen_ints).collect()),
        _ => s.clone(),
    }
}

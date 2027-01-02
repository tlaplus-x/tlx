//! Operator parameter binding and strict-prefix refinement for action and
//! expression lowering (shifted-state taint analysis lives in [`super::shifted`]).

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefKind, ExprKind as H, LocalId, OpRef};

use super::super::*;

impl Lowerer<'_> {
    /// Bind operator parameters: operator arguments as operators, the
    /// others by name (TLC passes arguments lazily in actions).
    pub(in super::super) fn bind_params(&mut self, params: &[LocalId], args: &[hir::Expr], env: &LEnv, base: LEnv) -> LResult<LEnv> {
        let mut out = base;
        for (p, a) in params.iter().zip(args) {
            let b =
                if self.ip.prog.locals[p.idx()].arity > 0 { LBind::Op(self.op_arg(a, env)?) } else { LBind::Thunk(a.clone(), env.clone()) };
            out = out.bind(*p, b);
        }
        Ok(out)
    }

    /// Bind operator parameters for an expanded action body, sharing pure
    /// multi-use value arguments that `body` evaluates unconditionally at entry
    /// (in exact left-to-right evaluation order before any guard, short-circuit,
    /// assignment, or other fallible evaluation) via `Stmt::Let` temporaries.
    pub(super) fn bind_params_for_body(
        &mut self,
        params: &[LocalId],
        args: &[hir::Expr],
        body: &hir::Expr,
        env: &LEnv,
        base: LEnv,
        st: &St,
    ) -> LResult<(LEnv, Vec<(Temp, Expr)>)> {
        let mut op_binds: Vec<(LocalId, LOp)> = Vec::new();
        for (p, a) in params.iter().zip(args) {
            if self.ip.prog.locals[p.idx()].arity > 0 {
                op_binds.push((*p, self.op_arg(a, env)?));
            }
        }
        let mut eligible: Vec<(LocalId, usize)> = Vec::new();
        if !self.primed {
            for (idx, (p, a)) in params.iter().zip(args).enumerate() {
                if self.ip.prog.locals[p.idx()].arity == 0
                    && super::super::expr::local_uses(&self.ip.prog, body, *p) >= 2
                    && self.var_of(a, env).is_none()
                    && !self.constructs(a, env)
                    && !self.is_lazy_fn_ref(a, env)
                    && !self.may_assign(a, env, st)
                    && !self.may_branch(a, env, 0)
                    && !self.volatile_expr(a, env)
                    && !self.expr_makes_strings(a, env)
                    && !self.local_used_in_shifted_state(body, *p)
                {
                    eligible.push((*p, idx));
                }
            }
        }
        let mut strict_order = Vec::new();
        if !eligible.is_empty() {
            walk_strict_stmt(self.ip, body, !st.init, &eligible, &mut strict_order);
        }
        let mut hoisted: Vec<(LocalId, LBind)> = Vec::new();
        let mut lets: Vec<(Temp, Expr)> = Vec::new();
        let param_modes = (!strict_order.is_empty()).then(|| self.call_param_set_modes(params, body, true, &base, st));
        for idx in strict_order {
            let p = params[idx];
            let a = &args[idx];
            let arg_mode = param_modes.as_ref().map_or(expr::SetMode::Exact, |ms| ms[idx]);
            let mark = self.frame.snapshot();
            let x = self.expr_with_mode(a, env, st, arg_mode);
            if x.ty == Ty::Val {
                // Keep `p` and every later strict parameter as thunks so evaluation
                // order relative to `p` is never reordered and boxed temps are avoided.
                self.frame.restore(mark);
                break;
            }
            let bind = if is_trivial(&x) {
                LBind::Ir(x)
            } else {
                let ty = x.ty;
                let t = self.temp(ty);
                self.note_temp(t, &x);
                lets.push((t, x));
                LBind::Ir(temp_ref(ty, t))
            };
            hoisted.push((p, bind));
        }
        let mut out = base;
        for (p, a) in params.iter().zip(args) {
            let b = if let Some((_, op)) = op_binds.iter().find(|(op_p, _)| op_p == p) {
                LBind::Op(op.clone())
            } else if let Some((_, bind)) = hoisted.iter().find(|(hp, _)| hp == p) {
                bind.clone()
            } else {
                LBind::Thunk(a.clone(), env.clone())
            };
            out = out.bind(*p, b);
        }
        Ok((out, lets))
    }

    /// Collect value-parameter indices of `params` guaranteed to be evaluated
    /// unconditionally at entry of value expression `body`, in exact
    /// left-to-right evaluation order before any branch, guard, short-circuit,
    /// or other fallible evaluation.
    pub(in super::super) fn strict_expr_params(&self, body: &hir::Expr, params: &[LocalId], st: &St) -> Vec<usize> {
        let eligible: Vec<(LocalId, usize)> = params
            .iter()
            .enumerate()
            .filter(|(_, p)| self.ip.prog.locals[p.idx()].arity == 0 && !self.local_used_in_shifted_state(body, **p))
            .map(|(idx, p)| (*p, idx))
            .collect();
        let mut out = Vec::new();
        if !eligible.is_empty() {
            let ctx = StrictCtx { ip: self.ip, vars_defined: !st.init, eligible: &eligible, known_ir: &[], keep_lazy_safe: &[] };
            let _ = walk_strict_expr(&ctx, body, &mut out, None, false, 0);
        }
        out
    }

    /// Collect value-parameter indices of `params` guaranteed to be evaluated
    /// unconditionally (unshifted) at entry of `body`, in exact left-to-right
    /// order. Unlike [`Self::strict_expr_params`], does not exclude parameters
    /// that may also appear under a shifted-state construct later in `body`,
    /// because callers that only trace strict entry evaluation do not replace
    /// later shifted uses with an unshifted temp.
    pub(in super::super) fn strict_entry_params(&self, body: &hir::Expr, params: &[LocalId], st: &St) -> Vec<usize> {
        let eligible: Vec<(LocalId, usize)> =
            params.iter().enumerate().filter(|(_, p)| self.ip.prog.locals[p.idx()].arity == 0).map(|(idx, p)| (*p, idx)).collect();
        let mut out = Vec::new();
        if !eligible.is_empty() {
            let ctx = StrictCtx { ip: self.ip, vars_defined: !st.init, eligible: &eligible, known_ir: &[], keep_lazy_safe: &[] };
            let _ = walk_strict_expr(&ctx, body, &mut out, None, false, 0);
        }
        out
    }

    /// Whether evaluating `e` in `env` yields the exact same value or error
    /// under `keep_lazy = true` and `keep_lazy = false` (cannot construct,
    /// carry, or short-circuit a `LazyFcn` differently between modes).
    fn is_keep_lazy_invariant(&self, e: &hir::Expr, env: &LEnv, st: &St, safe_locals: &[LocalId], depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        match &*e.kind {
            H::Bool(_) | H::Num(_) | H::Str(_) | H::CfgLiteral(_) => true,
            H::Var(v) => !st.init || st.assigned[v.idx()],
            H::Const(_) => self.const_value(e, env).is_some(),
            H::Local(l) => {
                if safe_locals.contains(l) {
                    return true;
                }
                match env.lookup(*l, &self.ip.prog) {
                    Some(LBind::Ir(x)) => x.ty != Ty::Val,
                    Some(LBind::Thunk(te, tenv)) => self.is_keep_lazy_invariant(&te, &tenv, st, &[], depth + 1),
                    _ => false,
                }
            }
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let rd = self.ip.redirect_def(*d);
                if self.ip.has_def_value(rd)
                    || (!self.primed
                        && matches!(env.lookup(tlx_eval::env::let_cache_key(rd), &self.ip.prog), Some(LBind::Ir(x)) if x.ty != Ty::Val))
                {
                    return true;
                }
                if self.ip.prog.def_is_let(rd) && !self.ip.is_recursive(rd) {
                    if let DefKind::Op(b) = &self.ip.prog.defs[rd.idx()].kind {
                        return self.is_keep_lazy_invariant(b, env, st, safe_locals, depth + 1);
                    }
                }
                false
            }
            H::Field { record, .. } => self.is_keep_lazy_invariant(record, env, st, safe_locals, depth + 1),
            H::FnApp { func, args } => {
                self.is_keep_lazy_invariant(func, env, st, safe_locals, depth + 1)
                    && args.iter().all(|a| self.is_keep_lazy_invariant(a, env, st, safe_locals, depth + 1))
            }
            H::Builtin { op, args }
                if !self.ip.is_builtin_overridden(*op)
                    && matches!(
                        op,
                        B::Plus
                            | B::Minus
                            | B::Neg
                            | B::Mul
                            | B::Div
                            | B::Mod
                            | B::Pow
                            | B::Lt
                            | B::Le
                            | B::Gt
                            | B::Ge
                            | B::Eq
                            | B::Neq
                            | B::Not
                            | B::Len
                            | B::Head
                            | B::Tail
                            | B::Cardinality
                    ) =>
            {
                args.iter().all(|a| self.is_keep_lazy_invariant(a, env, st, safe_locals, depth + 1))
            }
            _ => false,
        }
    }

    /// Build the per-call-site deferred-argument plan (`strict_order`,
    /// pre-lowered `SetMode::Exact` expressions, and cached totality results)
    /// once in `inline_apply_mode`, refining conditional `IF`/`CASE` and
    /// `FnApp` strictness using already-lowered strict or statically total
    /// non-lazy-fn arguments when safe.
    #[allow(clippy::too_many_arguments)]
    pub(in super::super) fn prepare_defer_plan(
        &mut self,
        params: &[LocalId],
        args: &[hir::Expr],
        body: &hir::Expr,
        env: &LEnv,
        base: &LEnv,
        st: &St,
        skip_refine: bool,
    ) -> DeferPlan {
        let mut plan = DeferPlan {
            strict_order: self.strict_expr_params(body, params, st),
            prelowered: vec![None; params.len()],
            arg_total: vec![None; params.len()],
        };
        let eligible: Vec<(LocalId, usize)> = params
            .iter()
            .enumerate()
            .filter(|(_, p)| self.ip.prog.locals[p.idx()].arity == 0 && !self.local_used_in_shifted_state(body, **p))
            .map(|(idx, p)| (*p, idx))
            .collect();
        let value_count = eligible.len();
        if skip_refine
            || self.probing_totality
            || self.expr_unwind
            || plan.strict_order.len() >= value_count
            || !has_refinable_spine(self.ip, body, 0)
        {
            return plan;
        }
        let mut seeded_total: Vec<usize> = Vec::new();
        let mut seeded = false;
        let keep_lazy_safe: Vec<LocalId> =
            eligible.iter().filter(|(_, idx)| self.is_keep_lazy_invariant(&args[*idx], env, st, &[], 0)).map(|(p, _)| *p).collect();
        let base_bound = collect_bound_ir_locals(base);
        for _ in 0..=value_count {
            for &idx in &plan.strict_order {
                if plan.prelowered[idx].is_some() {
                    continue;
                }
                let p = params[idx];
                let a = &args[idx];
                let uses = super::super::expr::local_uses(&self.ip.prog, body, p);
                if (self.constructs(a, env) && (uses <= 1 || self.is_product_literal(a, env))) || self.is_lazy_fn_target(a, env) {
                    continue;
                }
                plan.prelowered[idx] = Some(self.expr(a, env, st));
                if self.expr_unwind {
                    return plan;
                }
            }
            if !seeded && plan.strict_order.is_empty() && base_bound.is_empty() {
                seeded = true;
                self.seed_total_non_strict_args(&eligible, args, body, env, st, &mut plan, &mut seeded_total);
                if seeded_total.is_empty() {
                    break;
                }
            }
            let prev_len = plan.strict_order.len();
            let mark = self.frame.snapshot();
            let mut probe_env = base.clone();
            let mut probe_bound = base_bound.clone();
            for &idx in plan.strict_order.iter().chain(&seeded_total) {
                if probe_bound.contains(&params[idx]) {
                    continue;
                }
                if let Some(x) = &plan.prelowered[idx] {
                    let t = self.temp(x.ty);
                    self.note_temp(t, x);
                    probe_env = probe_env.bind(params[idx], LBind::Ir(temp_ref(x.ty, t)));
                    probe_bound.push(params[idx]);
                }
            }
            let mut next_order = plan.strict_order.clone();
            let mut oracle =
                TotalOracle { lowerer: self, probe_env: &probe_env, bound_locals: &probe_bound, keep_lazy_safe: &keep_lazy_safe, st };
            let ctx = StrictCtx {
                ip: oracle.lowerer.ip,
                vars_defined: !st.init,
                eligible: &eligible,
                known_ir: &probe_bound,
                keep_lazy_safe: &keep_lazy_safe,
            };
            let _ = walk_strict_expr(&ctx, body, &mut next_order, Some(&mut oracle), false, 0);
            self.frame.restore(mark);
            plan.strict_order = next_order;
            if plan.strict_order.len() >= value_count {
                break;
            }
            if plan.strict_order.len() == prev_len {
                if seeded {
                    break;
                }
                seeded = true;
                let before_seed = seeded_total.len();
                self.seed_total_non_strict_args(&eligible, args, body, env, st, &mut plan, &mut seeded_total);
                if seeded_total.len() == before_seed {
                    break;
                }
            }
        }
        plan
    }

    /// Probe non-strict eligible call-site arguments for static totality
    /// (excluding unused params, deferred constructors, lazy function targets,
    /// volatile expressions, and string-creating expressions), caching total
    /// results in `plan` and recording their indices in `seeded_total`.
    #[allow(clippy::too_many_arguments)]
    fn seed_total_non_strict_args(
        &mut self,
        eligible: &[(LocalId, usize)],
        args: &[hir::Expr],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        plan: &mut DeferPlan,
        seeded_total: &mut Vec<usize>,
    ) {
        for &(p, idx) in eligible {
            if plan.strict_order.contains(&idx) || seeded_total.contains(&idx) {
                continue;
            }
            let a = &args[idx];
            let uses = super::super::expr::local_uses(&self.ip.prog, body, p);
            if uses == 0 {
                continue;
            }
            if (self.constructs(a, env) && (uses <= 1 || self.is_product_literal(a, env))) || self.is_lazy_fn_target(a, env) {
                continue;
            }
            if !self.volatile_expr(a, env) && !self.expr_makes_strings(a, env) && self.probe_arg_total(idx, a, env, st, plan) {
                seeded_total.push(idx);
            }
        }
    }

    /// Speculatively lower `f` strictly (`keep_lazy = false`) inside a
    /// totality probe, returning `Some(x)` (retaining allocated frame temps)
    /// only when lowering finishes without unwinding and satisfies
    /// `total_filter_predicate`. Restores `keep_lazy`, `expr_unwind`, and (on
    /// refusal) `frame` on every exit (`CODE-12`).
    fn try_probe_total_expr(&mut self, f: impl FnOnce(&mut Self) -> Expr) -> Option<Expr> {
        if self.probing_totality {
            return None;
        }
        self.try_speculative(|this| {
            let x = this.with_keep_lazy(false, |this| this.with_guarded_branch(true, |this| this.with_totality_probe(f)));
            (!this.expr_unwind && this.total_filter_predicate(&x)).then_some(x)
        })
    }

    /// Probe once whether pure non-strict argument `args[idx]` is statically
    /// total, caching both the verdict and (when total) the lowered expression
    /// in `plan` so later outlining/inlining never lowers it again.
    fn probe_arg_total(&mut self, idx: usize, a: &hir::Expr, env: &LEnv, st: &St, plan: &mut DeferPlan) -> bool {
        if let Some(ok) = plan.arg_total[idx] {
            return ok;
        }
        if self.probing_totality || self.expr_unwind {
            return false;
        }
        let ok = if let Some(x) = self.try_probe_total_expr(|this| this.expr(a, env, st)) {
            plan.prelowered[idx] = Some(x);
            true
        } else {
            false
        };
        plan.arg_total[idx] = Some(ok);
        ok
    }

    /// Whether eager evaluation of `args` before an outlined `Call` (evaluating
    /// `plan.strict_order` in exact strict order when reordered) preserves
    /// `defers_arg_errors` laziness and error order.
    pub(in super::super) fn outline_args_defer_safe(
        &mut self,
        params: &[LocalId],
        args: &[hir::Expr],
        body: &hir::Expr,
        plan: &mut DeferPlan,
        env: &LEnv,
        st: &St,
    ) -> bool {
        for (idx, (p, a)) in params.iter().zip(args).enumerate() {
            if self.ip.prog.locals[p.idx()].arity > 0 {
                continue;
            }
            if self.local_used_in_shifted_state(body, *p) {
                return false;
            }
            if plan.strict_order.contains(&idx) {
                continue;
            }
            if self.const_value(a, env).is_some() {
                continue;
            }
            if !self.volatile_expr(a, env) && !self.expr_makes_strings(a, env) && self.probe_arg_total(idx, a, env, st, plan) {
                continue;
            }
            return false;
        }
        true
    }

    /// Share a lowered inline argument into `lets`, keeping `lo..hi`
    /// structurally visible as `ValOp(DotDot, ..)` by sharing its integer bounds.
    fn share_inline_arg(&mut self, x: Expr, lets: &mut Vec<(Temp, Expr)>) -> LBind {
        if !self.ip.is_builtin_overridden(B::DotDot) {
            if let ExprKind::ValOp { op: B::DotDot, args } = &*x.kind {
                if let (Ok(lo), Ok(hi)) = (self.as_int(args[0].clone()), self.as_int(args[1].clone())) {
                    let (lo, blo) = self.share(lo);
                    let (hi, bhi) = self.share(hi);
                    lets.extend(blo);
                    lets.extend(bhi);
                    let iv = Expr::new(Ty::Val, ExprKind::ValOp { op: B::DotDot, args: vec![to_val(lo), to_val(hi)] });
                    return LBind::Ir(iv);
                }
            }
        }
        let (x, binding) = self.share(x);
        lets.extend(binding);
        LBind::Ir(x)
    }

    /// Bind parameters for an inlined expression call, preserving
    /// `defers_arg_errors` laziness by evaluating pure deferred arguments
    /// eagerly only when they lie in `plan.strict_order` (in exact
    /// left-to-right order) or are statically infallible (`total_filter_predicate`).
    #[allow(clippy::too_many_arguments)]
    pub(in super::super) fn bind_inline_params(
        &mut self,
        params: &[LocalId],
        args: &[hir::Expr],
        body: &hir::Expr,
        mut plan: Option<&mut DeferPlan>,
        by_name: bool,
        eager: bool,
        env: &LEnv,
        base: LEnv,
        st: &St,
    ) -> Option<(LEnv, Vec<(Temp, Expr)>)> {
        let mut binds: Vec<Option<LBind>> = vec![None; params.len()];
        let mut lets: Vec<(Temp, Expr)> = Vec::new();
        let param_modes = (!by_name).then(|| self.call_param_set_modes(params, body, false, &base, st));
        for (idx, (p, a)) in params.iter().zip(args).enumerate() {
            let arg_mode = param_modes.as_ref().map_or(expr::SetMode::Exact, |ms| ms[idx]);
            if self.ip.prog.locals[p.idx()].arity > 0 {
                binds[idx] = Some(LBind::Op(self.op_arg(a, env).ok()?));
            } else if eager {
                let x = self.expr_with_mode(a, env, st, arg_mode);
                binds[idx] = Some(self.share_inline_arg(x, &mut lets));
            } else {
                let uses = super::super::expr::local_uses(&self.ip.prog, body, *p);
                let pure = !self.volatile_expr(a, env) && !self.expr_makes_strings(a, env);
                if by_name
                    || self.local_used_in_shifted_state(body, *p)
                    || (uses == 0 && pure)
                    || (self.constructs(a, env) && (uses <= 1 || self.is_product_literal(a, env)))
                    || self.is_lazy_fn_ref(a, env)
                {
                    binds[idx] = Some(LBind::Thunk(a.clone(), env.clone()));
                }
            }
        }
        if !eager {
            let strict_order: Vec<usize> = plan.as_ref().map_or_else(Vec::new, |p| p.strict_order.clone());
            for idx in strict_order {
                if binds[idx].is_none() {
                    let arg_mode = param_modes.as_ref().map_or(expr::SetMode::Exact, |ms| ms[idx]);
                    let x = if arg_mode == expr::SetMode::Exact {
                        plan.as_deref_mut().and_then(|p| p.prelowered[idx].take()).unwrap_or_else(|| self.expr(&args[idx], env, st))
                    } else {
                        self.expr_with_mode(&args[idx], env, st, arg_mode)
                    };
                    binds[idx] = Some(self.share_inline_arg(x, &mut lets));
                }
            }
            for (idx, a) in args.iter().enumerate() {
                if binds[idx].is_some() {
                    continue;
                }
                let arg_mode = param_modes.as_ref().map_or(expr::SetMode::Exact, |ms| ms[idx]);
                if !self.volatile_expr(a, env) && !self.expr_makes_strings(a, env) {
                    let is_total = match plan.as_deref_mut() {
                        Some(p) => self.probe_arg_total(idx, a, env, st, p),
                        None => {
                            if let Some(x) = self.try_probe_total_expr(|this| this.expr_with_mode(a, env, st, arg_mode)) {
                                binds[idx] = Some(self.share_inline_arg(x, &mut lets));
                                continue;
                            }
                            false
                        }
                    };
                    if is_total {
                        let x = if arg_mode == expr::SetMode::Exact {
                            plan.as_deref_mut().and_then(|p| p.prelowered[idx].take()).unwrap_or_else(|| self.expr(a, env, st))
                        } else {
                            self.try_probe_total_expr(|this| this.expr_with_mode(a, env, st, arg_mode)).unwrap_or_else(|| {
                                plan.as_deref_mut().and_then(|p| p.prelowered[idx].take()).unwrap_or_else(|| self.expr(a, env, st))
                            })
                        };
                        binds[idx] = Some(self.share_inline_arg(x, &mut lets));
                    } else {
                        binds[idx] = Some(LBind::Thunk(a.clone(), env.clone()));
                    }
                } else {
                    let x = self.expr_with_mode(a, env, st, arg_mode);
                    binds[idx] = Some(self.share_inline_arg(x, &mut lets));
                }
            }
        }
        let mut env2 = base;
        for (p, b) in params.iter().zip(binds) {
            env2 = env2.bind(*p, b.expect("every parameter bound"));
        }
        Some((env2, lets))
    }

    /// Share pure call-by-name `LBind::Thunk` locals across or within the
    /// branches of an `IF cond THEN then ELSE els` expression after `cond_ir`
    /// has been evaluated:
    /// - Thunks in the common strict entry prefix of BOTH `then` and `els` are
    ///   evaluated once immediately after `cond_ir` (preserving `cond_ir`'s
    ///   errors first while preventing `2^N` duplication across branches).
    /// - Compound multi-use thunks in the strict entry prefix of a single
    ///   branch are bound once at entry of that branch (never evaluated when
    ///   the branch is not taken, while preventing `K^N` duplication inside
    ///   the branch).
    pub(in super::super) fn share_if_thunks(
        &mut self,
        cond_ir: Expr,
        then: &hir::Expr,
        els: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> IfThunkPlan {
        let mut candidates: Vec<(LocalId, hir::Expr, LEnv)> = Vec::new();
        let mut known_ir: Vec<LocalId> = Vec::new();
        if !self.primed && env.binds.iter().any(|(_, b)| matches!(b, LBind::Thunk(..))) {
            let mut seen = Vec::new();
            for (l, b) in env.binds.iter().rev() {
                if seen.contains(l) {
                    continue;
                }
                seen.push(*l);
                match b {
                    LBind::Ir(_) => known_ir.push(*l),
                    LBind::Thunk(te, tenv)
                        if self.var_of(te, tenv).is_none()
                            && self.const_value(te, tenv).is_none()
                            && !self.is_product_literal(te, tenv)
                            && !self.is_lazy_fn_ref(te, tenv)
                            && !self.volatile_expr(te, tenv)
                            && !self.expr_makes_strings(te, tenv) =>
                    {
                        candidates.push((*l, te.clone(), tenv.clone()));
                    }
                    _ => {}
                }
            }
        }
        if candidates.is_empty() {
            return IfThunkPlan {
                outer_lets: Vec::new(),
                cond: cond_ir,
                then_lets: Vec::new(),
                then_env: env.clone(),
                else_lets: Vec::new(),
                else_env: env.clone(),
            };
        }
        let eligible: Vec<(LocalId, usize)> = candidates.iter().enumerate().map(|(i, (l, ..))| (*l, i)).collect();
        let mut then_strict = Vec::new();
        let mut else_strict = Vec::new();
        let ctx = StrictCtx { ip: self.ip, vars_defined: !st.init, eligible: &eligible, known_ir: &known_ir, keep_lazy_safe: &[] };
        let _ = walk_strict_expr(&ctx, then, &mut then_strict, None, false, 0);
        let _ = walk_strict_expr(&ctx, els, &mut else_strict, None, false, 0);
        let joint_len = then_strict.iter().zip(&else_strict).take_while(|(a, b)| a == b).count();
        let mut outer_lets = Vec::new();
        let mut env_both = env.clone();
        let mut cond = cond_ir;
        let mut cond_shared = false;
        let mut joint_bound = 0usize;
        for &idx in &then_strict[..joint_len] {
            let (l, ref te, ref tenv) = candidates[idx];
            if self.local_used_in_shifted_state(then, l) || self.local_used_in_shifted_state(els, l) {
                // Stop at the first shifted local so later locals are never
                // evaluated ahead of an earlier fallible thunk.
                break;
            }
            if !cond_shared {
                let (c, c_bind) = self.share(cond);
                outer_lets.extend(c_bind);
                cond = c;
                cond_shared = true;
            }
            let x = self.with_guarded_branch(true, |this| this.expr(te, tenv, st));
            let b = self.share_inline_arg(x, &mut outer_lets);
            env_both = env_both.bind(l, b);
            joint_bound += 1;
        }
        let mut bind_branch = |branch: &hir::Expr, strict: &[usize]| -> (Vec<(Temp, Expr)>, LEnv) {
            let mut blets = Vec::new();
            let mut benv = env_both.clone();
            for &idx in &strict[joint_bound..] {
                let (l, ref te, ref tenv) = candidates[idx];
                let uses = super::super::expr::local_uses(&self.ip.prog, branch, l);
                if uses < 2 || self.local_used_in_shifted_state(branch, l) || !expr_is_compound(&self.ip.prog, te, tenv, 0) {
                    // Stop at the first skipped strict local so later locals
                    // are never evaluated ahead of an earlier fallible thunk.
                    break;
                }
                let x = self.with_guarded_branch(true, |this| this.expr(te, tenv, st));
                let b = self.share_inline_arg(x, &mut blets);
                benv = benv.bind(l, b);
            }
            (blets, benv)
        };
        let (then_lets, then_env) = bind_branch(then, &then_strict);
        let (else_lets, else_env) = bind_branch(els, &else_strict);
        IfThunkPlan { outer_lets, cond, then_lets, then_env, else_lets, else_env }
    }

    /// The operator passed as argument `e`.
    pub(in super::super) fn op_arg(&self, e: &hir::Expr, env: &LEnv) -> LResult<LOp> {
        match &*e.kind {
            H::OpArg(OpRef::Param(l)) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Op(o)) => Ok(o),
                _ => unsupported("operator parameter not bound to an operator"),
            },
            // A LET definition closes over the current lexical environment
            // (matching `tlx_eval::Interp::op_val`).
            H::OpArg(OpRef::Def(d)) if self.ip.prog.def_is_let(*d) => match &self.ip.prog.defs[d.idx()].kind {
                DefKind::Op(body) => Ok(LOp::Lambda(self.ip.prog.defs[d.idx()].params.clone().into(), body.clone(), env.clone())),
                _ => Ok(LOp::Ref(OpRef::Def(*d))),
            },
            H::OpArg(r) => Ok(LOp::Ref(*r)),
            H::Lambda { params, body } => Ok(LOp::Lambda(params.clone().into(), body.clone(), env.clone())),
            _ => unsupported("unexpected operator argument"),
        }
    }
}

/// Per-call-site strictness and totality plan for a deferred-error expression
/// call (`!eager && !by_name`), shared across outlining and inlining.
pub(in super::super) struct DeferPlan {
    pub(in super::super) strict_order: Vec<usize>,
    pub(in super::super) prelowered: Vec<Option<Expr>>,
    pub(in super::super) arg_total: Vec<Option<bool>>,
}

/// Shared result of `Lowerer::share_if_thunks` for `typed_if` and `expr_into_mode`.
pub(in super::super) struct IfThunkPlan {
    pub(in super::super) outer_lets: Vec<(Temp, Expr)>,
    pub(in super::super) cond: Expr,
    pub(in super::super) then_lets: Vec<(Temp, Expr)>,
    pub(in super::super) then_env: LEnv,
    pub(in super::super) else_lets: Vec<(Temp, Expr)>,
    pub(in super::super) else_env: LEnv,
}

/// Read-only context threaded through strict-prefix expression walks.
struct StrictCtx<'a> {
    ip: &'a tlx_eval::Interp,
    vars_defined: bool,
    eligible: &'a [(LocalId, usize)],
    known_ir: &'a [LocalId],
    /// Eligible locals whose call-site expressions are provably invariant
    /// across `keep_lazy = true` and `keep_lazy = false`, so they may be
    /// recorded as strict even when encountered inside an `H::FnApp` receiver.
    keep_lazy_safe: &'a [LocalId],
}

/// Collect locals whose active binding in `env.binds` is an already-evaluated
/// `LBind::Ir(_)` (scanning in reverse to respect lexical shadowing).
fn collect_bound_ir_locals(env: &LEnv) -> Vec<LocalId> {
    let mut seen = Vec::new();
    let mut bound = Vec::new();
    for (l, b) in env.binds.iter().rev() {
        if seen.contains(l) {
            continue;
        }
        seen.push(*l);
        if matches!(b, LBind::Ir(_)) {
            bound.push(*l);
        }
    }
    bound
}

/// Typed-condition and subexpression totality oracle used during call-site
/// strictness refinement in `prepare_defer_plan`.
struct TotalOracle<'a, 'b> {
    lowerer: &'a mut Lowerer<'b>,
    probe_env: &'a LEnv,
    bound_locals: &'a [LocalId],
    keep_lazy_safe: &'a [LocalId],
    st: &'a St,
}

impl TotalOracle<'_, '_> {
    /// Whether `e` only references locals in `bound_locals`, is pure, and
    /// lowers to a statically total expression (`as_bool` for conditions).
    fn is_total(&mut self, e: &hir::Expr, as_bool: bool) -> bool {
        if !expr_locals_subset(self.lowerer.ip, e, self.bound_locals) {
            return false;
        }
        if self.lowerer.volatile_expr(e, self.probe_env) || self.lowerer.expr_makes_strings(e, self.probe_env) {
            return false;
        }
        let probe_env = self.probe_env;
        let st = self.st;
        let mark = self.lowerer.frame.snapshot();
        let ok = self
            .lowerer
            .try_probe_total_expr(|this| if as_bool { this.bool_expr(e, probe_env, st) } else { this.expr(e, probe_env, st) })
            .is_some();
        self.lowerer.frame.restore(mark);
        ok
    }
}

/// Whether every free local or operator parameter referenced by `e` — including
/// inside nested `H::Let` definitions and `LET` operators reached through
/// `H::Apply { op: OpRef::Def, .. }` or `H::OpArg(OpRef::Def)` — is in `allowed`.
fn expr_locals_subset(ip: &tlx_eval::Interp, e: &hir::Expr, allowed: &[LocalId]) -> bool {
    tlx_eval::check_let_scoped(
        ip,
        e,
        tlx_eval::LetWalkLimits::let_depth(Some(8)),
        &mut |node| !matches!(&*node.kind, H::QuantUnbounded { .. } | H::TemporalQuant { .. } | H::Choose { set: None, .. }),
        &mut |_| true,
        &mut |l| allowed.contains(&l),
    )
}

/// Whether `e` has an `H::If`, `H::Case`, or `H::FnApp` reachable along its
/// strict spine (so call-site strictness refinement may discover additional
/// strict parameters).
fn has_refinable_spine(ip: &tlx_eval::Interp, e: &hir::Expr, depth: usize) -> bool {
    use super::super::analysis::strict::{strict_expr_prefix, ExprPrefix};

    if depth > 12 {
        return false;
    }
    match &*e.kind {
        H::If { .. } | H::Case { .. } | H::FnApp { .. } => true,
        H::Let { body, .. } => has_refinable_spine(ip, body, depth + 1),
        H::Apply { op: OpRef::Def(d), args } => {
            let rd = ip.redirect_def(*d);
            let def = &ip.prog.defs[rd.idx()];
            if args.is_empty() && ip.prog.def_is_let(rd) {
                return matches!(&def.kind, DefKind::Op(b) if has_refinable_spine(ip, b, depth + 1));
            }
            if args.iter().any(|a| has_refinable_spine(ip, a, depth)) {
                return true;
            }
            def.builtin.is_none()
                && !ip.has_def_value(rd)
                && !ip.is_const_def(rd)
                && !ip.is_recursive(rd)
                && matches!(&def.kind, DefKind::Op(b) if has_refinable_spine(ip, b, depth + 1))
        }
        _ => match strict_expr_prefix(e) {
            ExprPrefix::Single(child) | ExprPrefix::Field { record: child, .. } => has_refinable_spine(ip, child, depth),
            ExprPrefix::Implies(child) if !ip.is_builtin_overridden(B::Implies) => has_refinable_spine(ip, child, depth),
            ExprPrefix::Builtin { op, args }
                if !ip.is_builtin_overridden(op) && (op.is_strict_value_op() || matches!(op, B::Not | B::Eq | B::Neq)) =>
            {
                args.iter().any(|a| has_refinable_spine(ip, a, depth))
            }
            ExprPrefix::SeqLiteral(es) => es.iter().any(|a| has_refinable_spine(ip, a, depth)),
            ExprPrefix::RecordLiteral(fs) => fs.iter().any(|(_, v)| has_refinable_spine(ip, v, depth)),
            ExprPrefix::FnApp { .. } => true,
            ExprPrefix::Implies(_) | ExprPrefix::Builtin { .. } | ExprPrefix::None => false,
        },
    }
}

/// Refine a non-recursive callee's strict parameter order using the caller's
/// `TotalOracle` so wrapper/CASE/indexed-helper calls like `WrapAdd(a, b) ==
/// Add(a, b)` or `Helper(ledger, h) == ledger[h].balance` inherit conditional
/// and `FnApp` strictness compositionally from the callee.
#[allow(clippy::too_many_arguments)]
fn refine_callee_strict(
    caller: &mut TotalOracle<'_, '_>,
    callee_def: hir::DefId,
    callee_params: &[LocalId],
    callee_body: &hir::Expr,
    args: &[hir::Expr],
    vars_defined: bool,
    callee_elig: &[(LocalId, usize)],
    callee_strict: &mut Vec<usize>,
    in_keep_lazy: bool,
    depth: usize,
) {
    if depth > 12 || caller.lowerer.expr_unwind {
        return;
    }
    let ip = caller.lowerer.ip;
    let mark = caller.lowerer.frame.snapshot();
    let prev_unwind = caller.lowerer.expr_unwind;
    let mut callee_env = caller.lowerer.def_env(callee_def, caller.probe_env);
    let mut callee_bound = collect_bound_ir_locals(&callee_env);
    let mut callee_keep_lazy_safe: Vec<LocalId> = Vec::new();
    for &(cp, i) in callee_elig {
        let a = &args[i];
        if caller.lowerer.is_keep_lazy_invariant(a, caller.probe_env, caller.st, caller.keep_lazy_safe, 0) {
            callee_keep_lazy_safe.push(cp);
        }
        if callee_strict.contains(&i) || callee_bound.contains(&cp) {
            continue;
        }
        if super::super::expr::local_uses(&ip.prog, callee_body, cp) == 0 {
            continue;
        }
        if !expr_locals_subset(ip, a, caller.bound_locals)
            || caller.lowerer.is_lazy_fn_target(a, caller.probe_env)
            || caller.lowerer.volatile_expr(a, caller.probe_env)
            || caller.lowerer.expr_makes_strings(a, caller.probe_env)
        {
            continue;
        }
        if let Some(x) = caller.lowerer.try_probe_total_expr(|this| this.expr(a, caller.probe_env, caller.st)) {
            let t = caller.lowerer.temp(x.ty);
            caller.lowerer.note_temp(t, &x);
            callee_env = callee_env.bind(cp, LBind::Ir(temp_ref(x.ty, t)));
            callee_bound.push(cp);
        }
    }
    for _ in 0..callee_params.len() {
        let prev_len = callee_strict.len();
        for &i in callee_strict.iter() {
            let cp = callee_params[i];
            if callee_bound.contains(&cp) {
                continue;
            }
            let a = &args[i];
            if !expr_locals_subset(ip, a, caller.bound_locals)
                || caller.lowerer.is_lazy_fn_target(a, caller.probe_env)
                || caller.lowerer.volatile_expr(a, caller.probe_env)
                || caller.lowerer.expr_makes_strings(a, caller.probe_env)
            {
                continue;
            }
            let arg_mark = caller.lowerer.frame.snapshot();
            let x = caller.lowerer.with_keep_lazy(false, |this| this.with_totality_probe(|this| this.expr(a, caller.probe_env, caller.st)));
            if caller.lowerer.expr_unwind {
                caller.lowerer.expr_unwind = prev_unwind;
                caller.lowerer.frame.restore(arg_mark);
                continue;
            }
            let t = caller.lowerer.temp(x.ty);
            caller.lowerer.note_temp(t, &x);
            callee_env = callee_env.bind(cp, LBind::Ir(temp_ref(x.ty, t)));
            callee_bound.push(cp);
        }
        let mut next_strict = callee_strict.clone();
        let mut child_oracle = TotalOracle {
            lowerer: caller.lowerer,
            probe_env: &callee_env,
            bound_locals: &callee_bound,
            keep_lazy_safe: &callee_keep_lazy_safe,
            st: caller.st,
        };
        let child_ctx =
            StrictCtx { ip, vars_defined, eligible: callee_elig, known_ir: &callee_bound, keep_lazy_safe: &callee_keep_lazy_safe };
        let _ = walk_strict_expr(&child_ctx, callee_body, &mut next_strict, Some(&mut child_oracle), in_keep_lazy, depth + 1);
        *callee_strict = next_strict;
        if callee_strict.len() == prev_len || callee_strict.len() >= callee_params.len() {
            break;
        }
    }
    caller.lowerer.expr_unwind = prev_unwind;
    caller.lowerer.frame.restore(mark);
}

/// Whether `e` is compound enough that duplicating it inside a branch risks
/// that duplicating it inside a branch risks nested call/loop/recursion blowup.
fn expr_is_compound(prog: &tlx_sema::Program, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
    if depth > 8 {
        return true;
    }
    match &*e.kind {
        H::Local(l) => {
            return matches!(env.lookup(*l, prog), Some(LBind::Thunk(te, tenv)) if expr_is_compound(prog, &te, &tenv, depth + 1));
        }
        H::Apply { .. }
        | H::FnApp { .. }
        | H::Quant { .. }
        | H::Choose { .. }
        | H::Let { .. }
        | H::If { .. }
        | H::Case { .. }
        | H::SetFilter { .. }
        | H::SetMap { .. }
        | H::FnConstruct { .. } => return true,
        _ => {}
    }
    let mut found = false;
    tlx_sema::visit::children(e, &mut |c| found = found || expr_is_compound(prog, c, env, depth));
    found
}

/// Collect eligible parameter indices guaranteed to be evaluated as values at
/// entry of action statement `e`, in exact left-to-right evaluation order before
/// any branch, guard, short-circuit, assignment, or other fallible evaluation.
fn walk_strict_stmt(ip: &tlx_eval::Interp, e: &hir::Expr, vars_defined: bool, eligible: &[(LocalId, usize)], out: &mut Vec<usize>) {
    use super::super::analysis::strict::{strict_stmt_entry, StmtEntry};

    let ctx = StrictCtx { ip, vars_defined, eligible, known_ir: &[], keep_lazy_safe: &[] };
    match strict_stmt_entry(e) {
        StmtEntry::AndFirst(first) => walk_strict_stmt(ip, first, vars_defined, eligible, out),
        StmtEntry::Expr(x) => {
            let _ = walk_strict_expr(&ctx, x, out, None, false, 0);
        }
        StmtEntry::Implies(x) if !ip.is_builtin_overridden(B::Implies) => {
            let _ = walk_strict_expr(&ctx, x, out, None, false, 0);
        }
        StmtEntry::AssignOrRel { op, lhs, rhs } if !ip.is_builtin_overridden(op) => {
            let primed_var = vars_defined
                && matches!(&*lhs.kind, H::Builtin { op: B::Prime, args: p } if matches!(p.first().map(|x| &*x.kind), Some(H::Var(_))));
            if primed_var {
                let _ = walk_strict_expr(&ctx, rhs, out, None, false, 0);
            } else {
                let _ = walk_strict_expr(&ctx, e, out, None, false, 0);
            }
        }
        StmtEntry::StrictBuiltin(op) if !ip.is_builtin_overridden(op) => {
            let _ = walk_strict_expr(&ctx, e, out, None, false, 0);
        }
        StmtEntry::Implies(_) | StmtEntry::AssignOrRel { .. } | StmtEntry::StrictBuiltin(_) | StmtEntry::LetBody(_) | StmtEntry::None => {}
    }
}

/// Walk a `Def` application in `walk_strict_expr`: follows 0-ary `LET` defs,
/// eager overrides, and non-recursive user operators (inheriting conditional
/// and `FnApp` strictness through `oracle` when present).
fn walk_strict_apply(
    ctx: &StrictCtx<'_>,
    d: hir::DefId,
    args: &[hir::Expr],
    out: &mut Vec<usize>,
    mut oracle: Option<&mut TotalOracle<'_, '_>>,
    in_keep_lazy: bool,
    depth: usize,
) {
    let ip = ctx.ip;
    let rd = ip.redirect_def(d);
    let def = &ip.prog.defs[rd.idx()];
    if args.is_empty() && ip.prog.def_is_let(rd) {
        if let DefKind::Op(b) = &def.kind {
            let _ = walk_strict_expr(ctx, b, out, oracle, in_keep_lazy, depth + 1);
        }
    } else if !ip.defers_arg_errors(rd)
        && !ip.has_def_value(rd)
        && def.builtin.is_none_or(|b| ip.prog.is_original_clone(rd) || !ip.is_builtin_overridden(b))
        && def.params.len() == args.len()
        && def.params.iter().all(|p| ip.prog.locals[p.idx()].arity == 0)
    {
        for a in args {
            if !walk_strict_expr(ctx, a, out, oracle.as_deref_mut(), in_keep_lazy, depth + 1) {
                break;
            }
        }
    } else if def.builtin.is_none()
        && !ip.has_def_value(rd)
        && !ip.is_const_def(rd)
        && !ip.is_recursive(rd)
        && def.params.len() == args.len()
        && def.params.iter().all(|p| ip.prog.locals[p.idx()].arity == 0)
    {
        if let DefKind::Op(b) = &def.kind {
            let callee_elig: Vec<(LocalId, usize)> = def.params.iter().enumerate().map(|(i, p)| (*p, i)).collect();
            let mut callee_strict = Vec::new();
            let callee_ctx = StrictCtx { ip, vars_defined: ctx.vars_defined, eligible: &callee_elig, known_ir: &[], keep_lazy_safe: &[] };
            let _ = walk_strict_expr(&callee_ctx, b, &mut callee_strict, None, in_keep_lazy, depth + 1);
            if let Some(o) = oracle.as_deref_mut() {
                if callee_strict.len() < def.params.len() && has_refinable_spine(ip, b, 0) {
                    refine_callee_strict(
                        o,
                        rd,
                        &def.params,
                        b,
                        args,
                        ctx.vars_defined,
                        &callee_elig,
                        &mut callee_strict,
                        in_keep_lazy,
                        depth + 1,
                    );
                }
            }
            for i in callee_strict {
                if !walk_strict_expr(ctx, &args[i], out, oracle.as_deref_mut(), in_keep_lazy, depth + 1) {
                    break;
                }
            }
        }
    }
}

/// Append the longest common strict prefix shared across every exhaustive
/// branch of an `IF` or `CASE` whose guards were proven total by `oracle`.
fn walk_strict_branches<'a>(
    ctx: &StrictCtx<'_>,
    branches: impl IntoIterator<Item = &'a hir::Expr>,
    out: &mut Vec<usize>,
    oracle: &mut TotalOracle<'_, '_>,
    in_keep_lazy: bool,
    depth: usize,
) {
    let start = out.len();
    let mut common: Option<Vec<usize>> = None;
    for body in branches {
        let mut b_out = out.clone();
        let _ = walk_strict_expr(ctx, body, &mut b_out, Some(oracle), in_keep_lazy, depth + 1);
        let branch = b_out[start..].to_vec();
        common = Some(match common {
            None => branch,
            Some(prev) => prev.into_iter().zip(branch).take_while(|(a, b)| a == b).map(|(a, _)| a).collect(),
        });
        if common.as_ref().is_some_and(Vec::is_empty) {
            break;
        }
    }
    if let Some(xs) = common {
        out.extend(xs);
    }
}

/// Walk the strict left-to-right evaluation prefix of value expression `e`.
/// Returns `true` only when `e` is guaranteed to finish without failing before
/// subsequent sibling operands (or is itself an eligible/already-bound local).
fn walk_strict_expr(
    ctx: &StrictCtx<'_>,
    e: &hir::Expr,
    out: &mut Vec<usize>,
    mut oracle: Option<&mut TotalOracle<'_, '_>>,
    in_keep_lazy: bool,
    depth: usize,
) -> bool {
    use super::super::analysis::strict::{strict_expr_prefix, ExprPrefix};

    if depth > 12 {
        return false;
    }
    let before = out.len();
    let done = match &*e.kind {
        H::Bool(_) => true,
        H::Num(n) => i32::try_from(*n).is_ok(),
        H::Var(_) => ctx.vars_defined,
        H::Local(l) => {
            if let Some(&(_, idx)) = ctx.eligible.iter().find(|(p, _)| p == l) {
                if !in_keep_lazy || ctx.keep_lazy_safe.contains(l) {
                    if !out.contains(&idx) {
                        out.push(idx);
                    }
                    true
                } else {
                    ctx.known_ir.contains(l)
                }
            } else {
                ctx.known_ir.contains(l)
            }
        }
        H::Let { body, .. } => {
            let _ = walk_strict_expr(ctx, body, out, oracle.as_deref_mut(), in_keep_lazy, depth + 1);
            false
        }
        H::Apply { op: OpRef::Def(d), args } => {
            walk_strict_apply(ctx, *d, args, out, oracle.as_deref_mut(), in_keep_lazy, depth);
            false
        }
        _ => {
            match strict_expr_prefix(e) {
                ExprPrefix::Single(child) => {
                    let _ = walk_strict_expr(ctx, child, out, oracle.as_deref_mut(), in_keep_lazy, depth);
                    if let Some(o) = oracle.as_deref_mut() {
                        match &*e.kind {
                            H::If { cond, then, els } if o.is_total(cond, true) => {
                                walk_strict_branches(ctx, [then, els], out, o, in_keep_lazy, depth);
                            }
                            H::Case { arms, other: Some(other_body) } if arms.iter().all(|(g, _)| o.is_total(g, true)) => {
                                let bodies = arms.iter().map(|(_, b)| b).chain(std::iter::once(other_body));
                                walk_strict_branches(ctx, bodies, out, o, in_keep_lazy, depth);
                            }
                            _ => {}
                        }
                    }
                }
                ExprPrefix::Field { record, .. } => {
                    let _ = walk_strict_expr(ctx, record, out, oracle.as_deref_mut(), in_keep_lazy, depth);
                }
                ExprPrefix::Implies(lhs) if !ctx.ip.is_builtin_overridden(B::Implies) => {
                    let _ = walk_strict_expr(ctx, lhs, out, oracle.as_deref_mut(), in_keep_lazy, depth);
                }
                ExprPrefix::Builtin { op, args }
                    if !ctx.ip.is_builtin_overridden(op) && (op.is_strict_value_op() || matches!(op, B::Not | B::Eq | B::Neq)) =>
                {
                    for a in args {
                        if !walk_strict_expr(ctx, a, out, oracle.as_deref_mut(), in_keep_lazy, depth) {
                            break;
                        }
                    }
                }
                ExprPrefix::FnApp { func, args } => {
                    // `func` is evaluated under `KeepLazy = true`, so bare
                    // parameter receivers `H::Local(p)` must never be pushed
                    // into `out`; compound receivers (e.g. `f[k1][k2]` or
                    // `LET row == f[k] IN row[1]`) may still record inner
                    // `keep_lazy_safe` operands. Continue into `args` only when
                    // `func` is guaranteed total without forcing a lazy fn.
                    if !matches!(&*func.kind, H::Var(_) | H::Local(_)) {
                        let _ = walk_strict_expr(ctx, func, out, oracle.as_deref_mut(), true, depth + 1);
                    }
                    let func_strict_total = match &*func.kind {
                        H::Var(_) => ctx.vars_defined,
                        H::Local(l) => ctx.known_ir.contains(l),
                        _ => oracle.as_deref_mut().is_some_and(|o| o.is_total(func, false)),
                    };
                    if func_strict_total {
                        for a in args {
                            if !walk_strict_expr(ctx, a, out, oracle.as_deref_mut(), in_keep_lazy, depth) {
                                break;
                            }
                        }
                    }
                }
                ExprPrefix::SeqLiteral(es) => {
                    for x in es {
                        if !walk_strict_expr(ctx, x, out, oracle.as_deref_mut(), in_keep_lazy, depth) {
                            break;
                        }
                    }
                }
                ExprPrefix::RecordLiteral(fs) => {
                    for (_, v) in fs {
                        if !walk_strict_expr(ctx, v, out, oracle.as_deref_mut(), in_keep_lazy, depth) {
                            break;
                        }
                    }
                }
                ExprPrefix::Implies(_) | ExprPrefix::Builtin { .. } | ExprPrefix::None => {}
            }
            false
        }
    };
    if done {
        return true;
    }
    if out.len() == before {
        if let Some(o) = oracle {
            return o.is_total(e, false);
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_testkit::{module, spec};

    fn def_body_and_params(ip: &tlx_eval::Interp, name: &str) -> (Vec<LocalId>, hir::Expr) {
        let def = ip.prog.defs.iter().find(|d| &*d.name == name).expect("definition exists");
        let DefKind::Op(body) = &def.kind else { panic!("expected Op def for {name}") };
        (def.params.clone(), body.clone())
    }

    #[test]
    fn expr_locals_subset_tracks_higher_order_let_captures_and_params() {
        let src = module(
            "LetSubsetCheck",
            r#"EXTENDS Naturals
ApplyHO(Op(_), v) == Op(v)
HOOpArg(a, x) ==
    LET F(y) == y + x
        H == ApplyHO(F, a)
    IN H
ParamLet(a, x) ==
    LET F(y) == y + x
    IN F(a)
ParamLetClosed(a, x) ==
    LET F(y) == y + a
    IN F(1)
NestedLet(a, x) ==
    LET F(y) == y + x
    IN LET G(z) == F(z) + 1
           H == ApplyHO(G, a)
       IN H
LambdaHO(a, x) == ApplyHO(LAMBDA y : y + x, a)
LetFnCapture(a, x) ==
    LET f[k \in {x}] == k + a
    IN f[a]
RecLet(a) ==
    LET RECURSIVE R(_)
        R(n) == IF n = 0 THEN a ELSE R(n - 1)
    IN R(a)
UnboundedChoose(a) == CHOOSE y : y = a
Init == TRUE
Next == TRUE
"#,
        );
        let m = spec::load(&src, "INIT Init\nNEXT Next\n");
        let ip = &m.ip;

        let (p, body) = def_body_and_params(ip, "HOOpArg");
        assert!(!expr_locals_subset(ip, &body, &[p[0]]), "must detect x captured via OpArg(Def(F))");
        assert!(expr_locals_subset(ip, &body, &[p[0], p[1]]));

        let (p, body) = def_body_and_params(ip, "ParamLet");
        assert!(!expr_locals_subset(ip, &body, &[p[0]]), "must detect x captured via parameterized LET call");
        assert!(expr_locals_subset(ip, &body, &[p[0], p[1]]));

        let (p, body) = def_body_and_params(ip, "ParamLetClosed");
        assert!(expr_locals_subset(ip, &body, &[p[0]]), "formal param y of F is locally bound");

        let (p, body) = def_body_and_params(ip, "NestedLet");
        assert!(!expr_locals_subset(ip, &body, &[p[0]]), "must detect x across nested LETs and OpArg");
        assert!(expr_locals_subset(ip, &body, &[p[0], p[1]]));

        let (p, body) = def_body_and_params(ip, "LambdaHO");
        assert!(!expr_locals_subset(ip, &body, &[p[0]]), "must detect x captured by LAMBDA");
        assert!(expr_locals_subset(ip, &body, &[p[0], p[1]]));

        let (p, body) = def_body_and_params(ip, "LetFnCapture");
        assert!(!expr_locals_subset(ip, &body, &[p[0]]), "must detect x in LET Fn bound domain");
        assert!(expr_locals_subset(ip, &body, &[p[0], p[1]]));

        let (p, body) = def_body_and_params(ip, "RecLet");
        assert!(!expr_locals_subset(ip, &body, &[p[0]]), "cyclic RECURSIVE LET must fail closed");

        let (p, body) = def_body_and_params(ip, "UnboundedChoose");
        assert!(!expr_locals_subset(ip, &body, &[p[0]]), "unbounded CHOOSE must fail closed");
    }

    #[test]
    fn check_let_scoped_memoizes_under_binder_and_evicts_on_scope_exit() {
        // 24-level 3-use LET chain inside `\A k`: would require > 3^24 visits
        // without scoped memoization; must finish in < 500 node visits while
        // still detecting a forbidden outer local `x` at the leaf.
        let make_spec = |leaf: &str| {
            let mut chain = format!("LET a0 == {leaf} IN\n");
            for i in 1..=24 {
                chain.push_str(&format!("        LET a{i} == IF a{} > 5 THEN a{} ELSE a{} + 1 IN\n", i - 1, i - 1, i - 1));
            }
            chain.push_str("        a24 <= 6");
            module(
                "QuantLetMemo",
                &format!(
                    r#"EXTENDS Integers
Check(p, x) == \A k \in 1..2 :
    {chain}
Init == TRUE
Next == TRUE
"#
                ),
            )
        };
        let m_clean = spec::load(&make_spec("k"), "INIT Init\nNEXT Next\n");
        let (p, body) = def_body_and_params(&m_clean.ip, "Check");
        let mut visits = 0usize;
        let ok = tlx_eval::check_let_scoped(
            &m_clean.ip,
            &body,
            tlx_eval::LetWalkLimits::let_depth(None),
            &mut |_| {
                visits += 1;
                true
            },
            &mut |_| true,
            &mut |l| l != p[0],
        );
        assert!(ok, "p is not mentioned in chain");
        assert!(visits < 1_000, "expected linear memoized visits on N=24 chain, got {visits}");

        let m_tainted = spec::load(&make_spec("k + x"), "INIT Init\nNEXT Next\n");
        let (p, body) = def_body_and_params(&m_tainted.ip, "Check");
        let ok = tlx_eval::check_let_scoped(
            &m_tainted.ip,
            &body,
            tlx_eval::LetWalkLimits::let_depth(None),
            &mut |_| true,
            &mut |_| true,
            &mut |l| l != p[1],
        );
        assert!(!ok, "outer x captured at leaf of quantified LET chain must be detected");
    }

    #[test]
    fn keep_lazy_totality_probes_do_not_leak_expr_unwind() {
        let src = module(
            "KeepLazyProbeHygiene",
            r#"EXTENDS Naturals, Sequences
VARIABLE y
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V(z) == VariantGetOrElse("A", Variant("B", CASE z = 99 -> <<1>>), <<1, 2, 3>>)
Mk(i, v) == [t \in {i} |-> v]
Call == Mk(1, V(y))
Init == y = 0
Next == y' = y
"#,
        );
        let m = spec::load(&src, "INIT Init\nNEXT Next\n");
        let mut lw = Lowerer::with_typing(&m.ip, Typing::new(Arc::new(tlx_layout::Layout::new(vec![Shape::Int { lo: 0, hi: 1 }]))));
        let (params, body) = def_body_and_params(&m.ip, "Mk");
        let (_, call) = def_body_and_params(&m.ip, "Call");
        let H::Apply { args, .. } = &*call.kind else { panic!("expected Apply in Call") };
        let env = LEnv::new(Env::default());
        let st = St { init: false, assigned: vec![false; m.ip.prog.vars.len()], depth: 0, partial: false, pending_volatile: false };

        // Under `keep_lazy = true`, probing the non-total argument `V(y)` via
        // both `probe_arg_total` (with a `DeferPlan`) and `bind_inline_params`
        // (`plan = None`) must decline cleanly, restore `keep_lazy` and
        // `expr_unwind`, and bind `v` as an unforced `LBind::Thunk`.
        lw.with_keep_lazy(true, |lw| {
            let mut plan = lw.prepare_defer_plan(&params, args, &body, &env, &env, &st, false);
            assert!(!lw.expr_unwind, "prepare_defer_plan must not leak expr_unwind");
            assert!(!lw.probe_arg_total(1, &args[1], &env, &st, &mut plan));
            assert!(lw.keep_lazy, "probe_arg_total must preserve keep_lazy");
            assert!(!lw.expr_unwind, "probe_arg_total must not leak expr_unwind");

            let (env2, _lets) = lw.bind_inline_params(&params, args, &body, None, false, false, &env, env.clone(), &st).unwrap();
            assert!(lw.keep_lazy, "bind_inline_params must preserve keep_lazy");
            assert!(!lw.expr_unwind, "bind_inline_params must not leak expr_unwind");
            assert!(
                matches!(env2.lookup(params[1], &m.ip.prog), Some(LBind::Thunk(..))),
                "non-total argument under keep_lazy must remain a Thunk"
            );
        });
        assert!(!lw.keep_lazy);
        assert!(!lw.expr_unwind);
    }
}

//! Operator parameter binding, strict-prefix analysis, and shifted-state
//! taint analysis for action statement lowering.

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

    /// Whether local `l` can ever be evaluated in a shifted state context
    /// (`'`, `UNCHANGED`, `ENABLED`, `\cdot` right-hand side, action brackets,
    /// temporal operators, or inside an operator that shifts its parameter).
    fn local_used_in_shifted_state(&self, body: &hir::Expr, l: LocalId) -> bool {
        let mut seen = Vec::new();
        let mut clean = tlx_base::hash::FxSet::default();
        self.local_shifted_in(body, l, false, &[], &mut seen, &mut clean)
    }

    /// Whether `e` mentions local `l` (as a value or higher-order operator
    /// parameter) or any tainted `LET` definition (including enclosing `LET`
    /// definitions not listed in `taint`) closing over `l`.
    fn expr_mentions_tainted(&self, e: &hir::Expr, l: LocalId, taint: &[hir::DefId]) -> bool {
        !tlx_eval::check_let_scoped(
            self.ip,
            e,
            tlx_eval::LetWalkLimits::let_depth(None),
            &mut |_| true,
            &mut |rd| !taint.contains(&rd),
            &mut |x| x != l,
        )
    }

    /// Check whether an enclosing `LET` definition `rd` references `l` in a
    /// shifted state (or under `shifted == true`, references `l` at all).
    fn let_def_shifted(
        &self,
        rd: hir::DefId,
        l: LocalId,
        shifted: bool,
        taint: &[hir::DefId],
        seen: &mut Vec<(hir::DefId, usize)>,
        clean: &mut tlx_base::hash::FxSet<(hir::DefId, bool)>,
    ) -> bool {
        if !self.ip.prog.def_is_let(rd) || clean.contains(&(rd, shifted)) {
            return false;
        }
        let key = (rd, usize::MAX);
        if seen.contains(&key) {
            return shifted;
        }
        seen.push(key);
        let hit = match &self.ip.prog.defs[rd.idx()].kind {
            DefKind::Op(b) => self.local_shifted_in(b, l, shifted, taint, seen, clean),
            DefKind::Fn { bounds, body: b } => {
                bounds.iter().any(|bnd| self.local_shifted_in(&bnd.set, l, shifted, taint, seen, clean))
                    || self.local_shifted_in(b, l, shifted, taint, seen, clean)
            }
            DefKind::Pending => true,
        };
        seen.pop();
        if !hit {
            clean.insert((rd, shifted));
        }
        hit
    }

    #[allow(clippy::too_many_arguments)] // internal recursive walker threading `(l, shifted, taint, seen, clean)`
    fn builtin_shifted_in(
        &self,
        op: B,
        args: &[hir::Expr],
        l: LocalId,
        shifted: bool,
        taint: &[hir::DefId],
        seen: &mut Vec<(hir::DefId, usize)>,
        clean: &mut tlx_base::hash::FxSet<(hir::DefId, bool)>,
    ) -> bool {
        match op {
            B::Prime | B::Unchanged | B::Enabled | B::Always | B::Eventually | B::LeadsTo | B::WhilePlus => {
                args.iter().any(|a| self.local_shifted_in(a, l, true, taint, seen, clean))
            }
            B::Compose => {
                args.first().is_some_and(|a| self.local_shifted_in(a, l, shifted, taint, seen, clean))
                    || args[1..].iter().any(|a| self.local_shifted_in(a, l, true, taint, seen, clean))
            }
            _ => args.iter().any(|a| self.local_shifted_in(a, l, shifted, taint, seen, clean)),
        }
    }

    fn local_shifted_in(
        &self,
        e: &hir::Expr,
        l: LocalId,
        shifted: bool,
        taint: &[hir::DefId],
        seen: &mut Vec<(hir::DefId, usize)>,
        clean: &mut tlx_base::hash::FxSet<(hir::DefId, bool)>,
    ) -> bool {
        match &*e.kind {
            H::Local(x) | H::OpArg(OpRef::Param(x)) if *x == l => return shifted,
            H::OpArg(OpRef::Def(d)) => {
                let rd = self.ip.redirect_def(*d);
                return if taint.contains(&rd) { shifted } else { self.let_def_shifted(rd, l, shifted, taint, seen, clean) };
            }
            H::Builtin { op, args } => return self.builtin_shifted_in(*op, args, l, shifted, taint, seen, clean),
            H::BoxAction { action, sub } | H::AngleAction { action, sub } => {
                return self.local_shifted_in(action, l, shifted, taint, seen, clean)
                    || self.local_shifted_in(sub, l, true, taint, seen, clean);
            }
            H::Fairness { action, sub, enabled, .. } => {
                return self.local_shifted_in(action, l, true, taint, seen, clean)
                    || self.local_shifted_in(sub, l, true, taint, seen, clean)
                    || enabled.as_ref().is_some_and(|x| self.local_shifted_in(x, l, true, taint, seen, clean));
            }
            H::TemporalQuant { body, .. } => return self.local_shifted_in(body, l, true, taint, seen, clean),
            H::Let { defs, body } => {
                // Compute the transitive closure of LET definitions that mention
                // `l` or an already-tainted LET definition so chained LETs,
                // LET functions, and LETs forwarded to helpers stay tracked.
                let mut next_taint = taint.to_vec();
                loop {
                    let before = next_taint.len();
                    for &d in defs {
                        let rd = self.ip.redirect_def(d);
                        if next_taint.contains(&rd) {
                            continue;
                        }
                        let mentions = match &self.ip.prog.defs[rd.idx()].kind {
                            DefKind::Op(b) => self.expr_mentions_tainted(b, l, &next_taint),
                            DefKind::Fn { bounds, body: b } => {
                                bounds.iter().any(|bnd| self.expr_mentions_tainted(&bnd.set, l, &next_taint))
                                    || self.expr_mentions_tainted(b, l, &next_taint)
                            }
                            DefKind::Pending => true,
                        };
                        if mentions {
                            next_taint.push(rd);
                        }
                    }
                    if next_taint.len() == before {
                        break;
                    }
                }
                let mut inner_clean = tlx_base::hash::FxSet::default();
                let active_clean = if next_taint.len() == taint.len() { clean } else { &mut inner_clean };
                for &d in defs {
                    let rd = self.ip.redirect_def(d);
                    if active_clean.contains(&(rd, shifted)) {
                        continue;
                    }
                    match &self.ip.prog.defs[rd.idx()].kind {
                        DefKind::Op(b) => {
                            if self.local_shifted_in(b, l, shifted, &next_taint, seen, active_clean) {
                                return true;
                            }
                        }
                        DefKind::Fn { bounds, body: b } => {
                            if bounds.iter().any(|bnd| self.local_shifted_in(&bnd.set, l, shifted, &next_taint, seen, active_clean))
                                || self.local_shifted_in(b, l, shifted, &next_taint, seen, active_clean)
                            {
                                return true;
                            }
                        }
                        DefKind::Pending => return true,
                    }
                    active_clean.insert((rd, shifted));
                }
                return self.local_shifted_in(body, l, shifted, &next_taint, seen, active_clean);
            }
            H::Apply { op: OpRef::Builtin(op), args } => return self.builtin_shifted_in(*op, args, l, shifted, taint, seen, clean),
            H::Apply { op: OpRef::Def(d), args } => {
                let rd = self.ip.redirect_def(*d);
                if taint.contains(&rd) {
                    if shifted {
                        return true;
                    }
                } else if self.let_def_shifted(rd, l, shifted, taint, seen, clean) {
                    return true;
                }
                let def = &self.ip.prog.defs[rd.idx()];
                for (i, arg) in args.iter().enumerate() {
                    if self.local_shifted_in(arg, l, shifted, taint, seen, clean) {
                        return true;
                    }
                    if !shifted && self.expr_mentions_tainted(arg, l, taint) {
                        if def.builtin.is_some() || self.ip.has_def_value(rd) {
                            continue;
                        }
                        let (DefKind::Op(dbody), Some(&param)) = (&def.kind, def.params.get(i)) else {
                            return true;
                        };
                        if seen.contains(&(rd, i)) {
                            return false;
                        }
                        seen.push((rd, i));
                        let mut callee_clean = tlx_base::hash::FxSet::default();
                        let bad = self.local_shifted_in(dbody, param, false, &[], seen, &mut callee_clean);
                        seen.pop();
                        if bad {
                            return true;
                        }
                    }
                }
                return false;
            }
            H::Apply { op: OpRef::Param(x), args } => {
                if shifted && *x == l {
                    return true;
                }
                return args.iter().any(|arg| {
                    self.local_shifted_in(arg, l, shifted, taint, seen, clean) || (!shifted && self.expr_mentions_tainted(arg, l, taint))
                });
            }
            H::Apply { op: OpRef::Const(_), args } => {
                return args.iter().any(|arg| {
                    self.local_shifted_in(arg, l, shifted, taint, seen, clean) || (!shifted && self.expr_mentions_tainted(arg, l, taint))
                });
            }
            _ => {}
        }
        let mut found = false;
        tlx_sema::visit::children(e, &mut |c| found = found || self.local_shifted_in(c, l, shifted, taint, seen, clean));
        found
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
            let _ = walk_strict_expr(self.ip, body, !st.init, &eligible, &[], &mut out, None, 0);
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
            let _ = walk_strict_expr(self.ip, body, !st.init, &eligible, &[], &mut out, None, 0);
        }
        out
    }

    /// Build the per-call-site deferred-argument plan (`strict_order`,
    /// pre-lowered `SetMode::Exact` expressions, and cached totality results)
    /// once in `inline_apply_mode`, refining conditional `IF`/`CASE` strictness
    /// using the already-lowered types of strict parameters when safe.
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
        let mut strict_order = self.strict_expr_params(body, params, st);
        let mut prelowered: Vec<Option<Expr>> = vec![None; params.len()];
        let arg_total: Vec<Option<bool>> = vec![None; params.len()];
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
            || strict_order.len() >= value_count
            || !has_conditional_on_spine(self.ip, body, 0)
        {
            return DeferPlan { strict_order, prelowered, arg_total };
        }
        for _ in 0..value_count {
            for &idx in &strict_order {
                if prelowered[idx].is_some() {
                    continue;
                }
                let p = params[idx];
                let a = &args[idx];
                let uses = super::super::expr::local_uses(&self.ip.prog, body, p);
                if (self.constructs(a, env) && (uses <= 1 || self.is_product_literal(a, env))) || self.is_lazy_fn_ref(a, env) {
                    continue;
                }
                prelowered[idx] = Some(self.expr(a, env, st));
                if self.expr_unwind {
                    return DeferPlan { strict_order, prelowered, arg_total };
                }
            }
            let prev_len = strict_order.len();
            let mark = self.frame.snapshot();
            let mut probe_env = base.clone();
            let mut probe_bound = Vec::new();
            for (l, b) in base.binds.iter() {
                if matches!(b, LBind::Ir(_)) && !probe_bound.contains(l) {
                    probe_bound.push(*l);
                }
            }
            for &idx in &strict_order {
                if let Some(x) = &prelowered[idx] {
                    let t = self.temp(x.ty);
                    self.note_temp(t, x);
                    probe_env = probe_env.bind(params[idx], LBind::Ir(temp_ref(x.ty, t)));
                    if !probe_bound.contains(&params[idx]) {
                        probe_bound.push(params[idx]);
                    }
                }
            }
            let mut next_order = strict_order.clone();
            let mut oracle = TotalOracle { lowerer: self, probe_env: &probe_env, bound_locals: &probe_bound, st };
            let _ = walk_strict_expr(oracle.lowerer.ip, body, !st.init, &eligible, &probe_bound, &mut next_order, Some(&mut oracle), 0);
            self.frame.restore(mark);
            strict_order = next_order;
            if strict_order.len() == prev_len || strict_order.len() >= value_count {
                break;
            }
        }
        DeferPlan { strict_order, prelowered, arg_total }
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
        let _ = walk_strict_expr(self.ip, then, !st.init, &eligible, &known_ir, &mut then_strict, None, 0);
        let _ = walk_strict_expr(self.ip, els, !st.init, &eligible, &known_ir, &mut else_strict, None, 0);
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

/// Typed-condition and subexpression totality oracle used during call-site
/// strictness refinement in `prepare_defer_plan`.
struct TotalOracle<'a, 'b> {
    lowerer: &'a mut Lowerer<'b>,
    probe_env: &'a LEnv,
    bound_locals: &'a [LocalId],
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

/// Whether `e` has an `H::If` or `H::Case` reachable along its strict spine
/// (so conditional strictness refinement may discover additional strict params).
fn has_conditional_on_spine(ip: &tlx_eval::Interp, e: &hir::Expr, depth: usize) -> bool {
    if depth > 12 {
        return false;
    }
    match &*e.kind {
        H::If { .. } | H::Case { .. } => true,
        H::Let { body, .. } => has_conditional_on_spine(ip, body, depth + 1),
        H::Apply { op: OpRef::Def(d), args } => {
            let rd = ip.redirect_def(*d);
            let def = &ip.prog.defs[rd.idx()];
            if args.is_empty() && ip.prog.def_is_let(rd) {
                return matches!(&def.kind, DefKind::Op(b) if has_conditional_on_spine(ip, b, depth + 1));
            }
            if args.iter().any(|a| has_conditional_on_spine(ip, a, depth + 1)) {
                return true;
            }
            def.builtin.is_none()
                && !ip.has_def_value(rd)
                && !ip.is_const_def(rd)
                && !ip.is_recursive(rd)
                && matches!(&def.kind, DefKind::Op(b) if has_conditional_on_spine(ip, b, depth + 1))
        }
        H::Builtin { args, .. } | H::Tuple(args) | H::SetEnum(args) => args.iter().any(|a| has_conditional_on_spine(ip, a, depth + 1)),
        H::Field { record, .. } => has_conditional_on_spine(ip, record, depth + 1),
        H::Record(fs) => fs.iter().any(|(_, v)| has_conditional_on_spine(ip, v, depth + 1)),
        _ => false,
    }
}

/// Refine a non-recursive callee's strict parameter order using the caller's
/// `TotalOracle` so wrapper/CASE calls like `WrapAdd(a, b) == Add(a, b)` or
/// `CASE p = Zero -> q [] OTHER -> Add(p, q)` inherit conditional strictness
/// compositionally from the callee.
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
    depth: usize,
) {
    if depth > 12 || caller.lowerer.expr_unwind {
        return;
    }
    let ip = caller.lowerer.ip;
    let mark = caller.lowerer.frame.snapshot();
    let prev_unwind = caller.lowerer.expr_unwind;
    let mut callee_env = caller.lowerer.def_env(callee_def, caller.probe_env);
    let mut callee_bound: Vec<LocalId> = Vec::new();
    for (l, b) in callee_env.binds.iter() {
        if matches!(b, LBind::Ir(_)) && !callee_bound.contains(l) {
            callee_bound.push(*l);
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
        let mut child_oracle = TotalOracle { lowerer: caller.lowerer, probe_env: &callee_env, bound_locals: &callee_bound, st: caller.st };
        let _ = walk_strict_expr(
            ip,
            callee_body,
            vars_defined,
            callee_elig,
            &callee_bound,
            &mut next_strict,
            Some(&mut child_oracle),
            depth + 1,
        );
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

    match strict_stmt_entry(e) {
        StmtEntry::AndFirst(first) => walk_strict_stmt(ip, first, vars_defined, eligible, out),
        StmtEntry::Expr(x) | StmtEntry::Implies(x) => {
            let _ = walk_strict_expr(ip, x, vars_defined, eligible, &[], out, None, 0);
        }
        StmtEntry::AssignOrRel { lhs, rhs, .. } => {
            let primed_var = vars_defined
                && matches!(&*lhs.kind, H::Builtin { op: B::Prime, args: p } if matches!(p.first().map(|x| &*x.kind), Some(H::Var(_))));
            if primed_var {
                let _ = walk_strict_expr(ip, rhs, vars_defined, eligible, &[], out, None, 0);
            } else {
                let _ = walk_strict_expr(ip, e, vars_defined, eligible, &[], out, None, 0);
            }
        }
        StmtEntry::StrictBuiltin(_) => {
            let _ = walk_strict_expr(ip, e, vars_defined, eligible, &[], out, None, 0);
        }
        StmtEntry::LetBody(_) | StmtEntry::None => {}
    }
}

/// Walk a `Def` application in `walk_strict_expr`: follows 0-ary `LET` defs,
/// eager overrides, and non-recursive user operators (inheriting conditional
/// strictness through `oracle` when present).
#[allow(clippy::too_many_arguments)]
fn walk_strict_apply(
    ip: &tlx_eval::Interp,
    d: hir::DefId,
    args: &[hir::Expr],
    vars_defined: bool,
    eligible: &[(LocalId, usize)],
    known_ir: &[LocalId],
    out: &mut Vec<usize>,
    mut oracle: Option<&mut TotalOracle<'_, '_>>,
    depth: usize,
) {
    let rd = ip.redirect_def(d);
    let def = &ip.prog.defs[rd.idx()];
    if args.is_empty() && ip.prog.def_is_let(rd) {
        if let DefKind::Op(b) = &def.kind {
            let _ = walk_strict_expr(ip, b, vars_defined, eligible, known_ir, out, oracle, depth + 1);
        }
    } else if !ip.defers_arg_errors(rd)
        && !ip.has_def_value(rd)
        && def.params.len() == args.len()
        && def.params.iter().all(|p| ip.prog.locals[p.idx()].arity == 0)
    {
        for a in args {
            if !walk_strict_expr(ip, a, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth + 1) {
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
            let _ = walk_strict_expr(ip, b, vars_defined, &callee_elig, &[], &mut callee_strict, None, depth + 1);
            if let Some(o) = oracle.as_deref_mut() {
                if callee_strict.len() < def.params.len() && has_conditional_on_spine(ip, b, 0) {
                    refine_callee_strict(o, rd, &def.params, b, args, vars_defined, &callee_elig, &mut callee_strict, depth + 1);
                }
            }
            for i in callee_strict {
                if !walk_strict_expr(ip, &args[i], vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth + 1) {
                    break;
                }
            }
        }
    }
}

/// Append the longest common strict prefix shared across every exhaustive
/// branch of an `IF` or `CASE` whose guards were proven total by `oracle`.
#[allow(clippy::too_many_arguments)]
fn walk_strict_branches<'a>(
    ip: &tlx_eval::Interp,
    branches: impl IntoIterator<Item = &'a hir::Expr>,
    vars_defined: bool,
    eligible: &[(LocalId, usize)],
    known_ir: &[LocalId],
    out: &mut Vec<usize>,
    oracle: &mut TotalOracle<'_, '_>,
    depth: usize,
) {
    let start = out.len();
    let mut common: Option<Vec<usize>> = None;
    for body in branches {
        let mut b_out = out.clone();
        let _ = walk_strict_expr(ip, body, vars_defined, eligible, known_ir, &mut b_out, Some(oracle), depth + 1);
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
#[allow(clippy::too_many_arguments)]
fn walk_strict_expr(
    ip: &tlx_eval::Interp,
    e: &hir::Expr,
    vars_defined: bool,
    eligible: &[(LocalId, usize)],
    known_ir: &[LocalId],
    out: &mut Vec<usize>,
    mut oracle: Option<&mut TotalOracle<'_, '_>>,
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
        H::Var(_) => vars_defined,
        H::Local(l) => {
            if let Some(&(_, idx)) = eligible.iter().find(|(p, _)| p == l) {
                if !out.contains(&idx) {
                    out.push(idx);
                }
                true
            } else {
                known_ir.contains(l)
            }
        }
        H::Let { body, .. } => {
            let _ = walk_strict_expr(ip, body, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth + 1);
            false
        }
        H::Apply { op: OpRef::Def(d), args } => {
            walk_strict_apply(ip, *d, args, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth);
            false
        }
        _ => {
            match strict_expr_prefix(e) {
                ExprPrefix::Single(child) => {
                    let _ = walk_strict_expr(ip, child, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth);
                    if let Some(o) = oracle.as_deref_mut() {
                        match &*e.kind {
                            H::If { cond, then, els } if o.is_total(cond, true) => {
                                walk_strict_branches(ip, [then, els], vars_defined, eligible, known_ir, out, o, depth);
                            }
                            H::Case { arms, other: Some(other_body) } if arms.iter().all(|(g, _)| o.is_total(g, true)) => {
                                let bodies = arms.iter().map(|(_, b)| b).chain(std::iter::once(other_body));
                                walk_strict_branches(ip, bodies, vars_defined, eligible, known_ir, out, o, depth);
                            }
                            _ => {}
                        }
                    }
                }
                ExprPrefix::Field { record, .. } => {
                    let _ = walk_strict_expr(ip, record, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth);
                }
                ExprPrefix::Implies(lhs) => {
                    let _ = walk_strict_expr(ip, lhs, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth);
                }
                ExprPrefix::Builtin { op, args } if op.is_strict_value_op() || matches!(op, B::Not | B::Eq | B::Neq) => {
                    for a in args {
                        if !walk_strict_expr(ip, a, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth) {
                            break;
                        }
                    }
                }
                ExprPrefix::FnApp { func, args } => {
                    // `func` is evaluated under `KeepLazy = true`, so parameters
                    // appearing inside `func` must not be eagerly forced strictly;
                    // only when `func` is trivially total without reading an eligible
                    // parameter may strict analysis continue into `args`.
                    let func_strict_total = match &*func.kind {
                        H::Var(_) => vars_defined,
                        H::Local(l) => !eligible.iter().any(|(p, _)| p == l) && known_ir.contains(l),
                        _ => false,
                    };
                    if func_strict_total {
                        for a in args {
                            if !walk_strict_expr(ip, a, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth) {
                                break;
                            }
                        }
                    }
                }
                ExprPrefix::SeqLiteral(es) => {
                    for x in es {
                        if !walk_strict_expr(ip, x, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth) {
                            break;
                        }
                    }
                }
                ExprPrefix::RecordLiteral(fs) => {
                    for (_, v) in fs {
                        if !walk_strict_expr(ip, v, vars_defined, eligible, known_ir, out, oracle.as_deref_mut(), depth) {
                            break;
                        }
                    }
                }
                ExprPrefix::Builtin { .. } | ExprPrefix::None => {}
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
        let st = St { init: false, assigned: vec![false; m.ip.prog.vars.len()], depth: 0, partial: false };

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

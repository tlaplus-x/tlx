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
            walk_strict_stmt(&self.ip.prog, body, !st.init, &eligible, &mut strict_order);
        }
        let mut hoisted: Vec<(LocalId, LBind)> = Vec::new();
        let mut lets: Vec<(Temp, Expr)> = Vec::new();
        for idx in strict_order {
            let p = params[idx];
            let a = &args[idx];
            let mark = self.frame.snapshot();
            let x = self.expr(a, env, st);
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
        self.local_shifted_in(body, l, false, &[], &mut seen)
    }

    /// Whether `e` mentions local `l` (as a value or higher-order operator
    /// parameter) or any tainted `LET` definition closing over `l`.
    fn expr_mentions_tainted(&self, e: &hir::Expr, l: LocalId, taint: &[hir::DefId]) -> bool {
        match &*e.kind {
            H::Local(x) | H::OpArg(OpRef::Param(x)) => return *x == l,
            H::OpArg(OpRef::Def(d)) => return taint.contains(&self.ip.redirect_def(*d)),
            H::Apply { op, args } => {
                let op_hit = match op {
                    OpRef::Param(x) => *x == l,
                    OpRef::Def(d) => taint.contains(&self.ip.redirect_def(*d)),
                    OpRef::Const(_) | OpRef::Builtin(_) => false,
                };
                return op_hit || args.iter().any(|a| self.expr_mentions_tainted(a, l, taint));
            }
            H::Let { defs, body } => {
                for &d in defs {
                    let rd = self.ip.redirect_def(d);
                    let hit = match &self.ip.prog.defs[rd.idx()].kind {
                        DefKind::Op(b) => self.expr_mentions_tainted(b, l, taint),
                        DefKind::Fn { bounds, body: b } => {
                            bounds.iter().any(|bnd| self.expr_mentions_tainted(&bnd.set, l, taint))
                                || self.expr_mentions_tainted(b, l, taint)
                        }
                        DefKind::Pending => true,
                    };
                    if hit {
                        return true;
                    }
                }
                return self.expr_mentions_tainted(body, l, taint);
            }
            _ => {}
        }
        let mut found = false;
        tlx_sema::visit::children(e, &mut |c| found = found || self.expr_mentions_tainted(c, l, taint));
        found
    }

    fn builtin_shifted_in(
        &self,
        op: B,
        args: &[hir::Expr],
        l: LocalId,
        shifted: bool,
        taint: &[hir::DefId],
        seen: &mut Vec<(hir::DefId, usize)>,
    ) -> bool {
        match op {
            B::Prime | B::Unchanged | B::Enabled | B::Always | B::Eventually | B::LeadsTo | B::WhilePlus => {
                args.iter().any(|a| self.local_shifted_in(a, l, true, taint, seen))
            }
            B::Compose => {
                args.first().is_some_and(|a| self.local_shifted_in(a, l, shifted, taint, seen))
                    || args[1..].iter().any(|a| self.local_shifted_in(a, l, true, taint, seen))
            }
            _ => args.iter().any(|a| self.local_shifted_in(a, l, shifted, taint, seen)),
        }
    }

    fn local_shifted_in(
        &self,
        e: &hir::Expr,
        l: LocalId,
        shifted: bool,
        taint: &[hir::DefId],
        seen: &mut Vec<(hir::DefId, usize)>,
    ) -> bool {
        match &*e.kind {
            H::Local(x) | H::OpArg(OpRef::Param(x)) if *x == l => return shifted,
            H::OpArg(OpRef::Def(d)) if taint.contains(&self.ip.redirect_def(*d)) => return shifted,
            H::Builtin { op, args } => return self.builtin_shifted_in(*op, args, l, shifted, taint, seen),
            H::BoxAction { action, sub } | H::AngleAction { action, sub } => {
                return self.local_shifted_in(action, l, shifted, taint, seen) || self.local_shifted_in(sub, l, true, taint, seen);
            }
            H::Fairness { action, sub, enabled, .. } => {
                return self.local_shifted_in(action, l, true, taint, seen)
                    || self.local_shifted_in(sub, l, true, taint, seen)
                    || enabled.as_ref().is_some_and(|x| self.local_shifted_in(x, l, true, taint, seen));
            }
            H::TemporalQuant { body, .. } => return self.local_shifted_in(body, l, true, taint, seen),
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
                for &d in defs {
                    let rd = self.ip.redirect_def(d);
                    match &self.ip.prog.defs[rd.idx()].kind {
                        DefKind::Op(b) => {
                            if self.local_shifted_in(b, l, shifted, &next_taint, seen) {
                                return true;
                            }
                        }
                        DefKind::Fn { bounds, body: b } => {
                            if bounds.iter().any(|bnd| self.local_shifted_in(&bnd.set, l, shifted, &next_taint, seen))
                                || self.local_shifted_in(b, l, shifted, &next_taint, seen)
                            {
                                return true;
                            }
                        }
                        DefKind::Pending => return true,
                    }
                }
                return self.local_shifted_in(body, l, shifted, &next_taint, seen);
            }
            H::Apply { op: OpRef::Builtin(op), args } => return self.builtin_shifted_in(*op, args, l, shifted, taint, seen),
            H::Apply { op: OpRef::Def(d), args } => {
                let rd = self.ip.redirect_def(*d);
                if shifted && taint.contains(&rd) {
                    return true;
                }
                let def = &self.ip.prog.defs[rd.idx()];
                for (i, arg) in args.iter().enumerate() {
                    if self.local_shifted_in(arg, l, shifted, taint, seen) {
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
                            return true;
                        }
                        seen.push((rd, i));
                        let bad = self.local_shifted_in(dbody, param, false, &[], seen);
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
                    self.local_shifted_in(arg, l, shifted, taint, seen) || (!shifted && self.expr_mentions_tainted(arg, l, taint))
                });
            }
            H::Apply { op: OpRef::Const(_), args } => {
                return args.iter().any(|arg| {
                    self.local_shifted_in(arg, l, shifted, taint, seen) || (!shifted && self.expr_mentions_tainted(arg, l, taint))
                });
            }
            _ => {}
        }
        let mut found = false;
        tlx_sema::visit::children(e, &mut |c| found = found || self.local_shifted_in(c, l, shifted, taint, seen));
        found
    }

    /// Collect value-parameter indices of `params` guaranteed to be evaluated
    /// unconditionally at entry of value expression `body`, in exact
    /// left-to-right evaluation order before any branch, guard, short-circuit,
    /// or other fallible evaluation.
    pub(in super::super) fn strict_expr_params(&self, body: &hir::Expr, params: &[LocalId], st: &St) -> Vec<usize> {
        let eligible: Vec<(LocalId, usize)> =
            params.iter().enumerate().filter(|(_, p)| self.ip.prog.locals[p.idx()].arity == 0).map(|(idx, p)| (*p, idx)).collect();
        let mut out = Vec::new();
        if !eligible.is_empty() {
            let _ = walk_strict_expr(&self.ip.prog, body, !st.init, &eligible, &mut out, 0);
        }
        out
    }

    /// Whether eager parameter-order evaluation of `args` before an outlined
    /// `Call` preserves `defers_arg_errors` laziness and error order.
    pub(in super::super) fn outline_args_defer_safe(
        &mut self,
        params: &[LocalId],
        args: &[hir::Expr],
        strict_order: &[usize],
        env: &LEnv,
        st: &St,
    ) -> bool {
        let mut next_strict_pos = 0usize;
        for (idx, (p, a)) in params.iter().zip(args).enumerate() {
            if self.ip.prog.locals[p.idx()].arity > 0 {
                continue;
            }
            // Fast path: argument is next in the unconditional strict prefix,
            // so eager parameter-order evaluation matches body evaluation order
            // without speculative lowering.
            if strict_order.get(next_strict_pos) == Some(&idx) {
                next_strict_pos += 1;
                continue;
            }
            if self.const_value(a, env).is_some() {
                continue;
            }
            if !self.volatile_expr(a, env) && !self.expr_makes_strings(a, env) {
                let mark = self.frame.snapshot();
                let x = self.expr(a, env, st);
                let ok = self.total_filter_predicate(&x);
                self.frame.restore(mark);
                if ok {
                    continue;
                }
            }
            // Fallible or effectful arguments must appear in `strict_order`
            // without being reordered ahead of an earlier fallible argument.
            let Some(rel) = strict_order[next_strict_pos..].iter().position(|&s| s == idx) else {
                return false;
            };
            next_strict_pos += rel + 1;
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
    /// eagerly only when they lie in `strict_order` (in exact left-to-right
    /// order) or are statically infallible (`cannot_fail`).
    #[allow(clippy::too_many_arguments)]
    pub(in super::super) fn bind_inline_params(
        &mut self,
        params: &[LocalId],
        args: &[hir::Expr],
        body: &hir::Expr,
        strict_order: &[usize],
        by_name: bool,
        eager: bool,
        env: &LEnv,
        base: LEnv,
        st: &St,
    ) -> Option<(LEnv, Vec<(Temp, Expr)>)> {
        let mut binds: Vec<Option<LBind>> = vec![None; params.len()];
        let mut lets: Vec<(Temp, Expr)> = Vec::new();
        for (idx, (p, a)) in params.iter().zip(args).enumerate() {
            if self.ip.prog.locals[p.idx()].arity > 0 {
                binds[idx] = Some(LBind::Op(self.op_arg(a, env).ok()?));
            } else if eager {
                let x = self.expr(a, env, st);
                binds[idx] = Some(self.share_inline_arg(x, &mut lets));
            } else {
                let uses = super::super::expr::local_uses(&self.ip.prog, body, *p);
                let pure = !self.volatile_expr(a, env) && !self.expr_makes_strings(a, env);
                if by_name
                    || (uses == 0 && pure)
                    || (self.constructs(a, env) && (uses <= 1 || self.is_product_literal(a, env)))
                    || self.is_lazy_fn_ref(a, env)
                {
                    binds[idx] = Some(LBind::Thunk(a.clone(), env.clone()));
                }
            }
        }
        if !eager {
            for &idx in strict_order {
                if binds[idx].is_none() {
                    let x = self.expr(&args[idx], env, st);
                    binds[idx] = Some(self.share_inline_arg(x, &mut lets));
                }
            }
            for (idx, a) in args.iter().enumerate() {
                if binds[idx].is_some() {
                    continue;
                }
                if !self.volatile_expr(a, env) && !self.expr_makes_strings(a, env) {
                    let mark = self.frame.snapshot();
                    let x = self.expr(a, env, st);
                    if self.total_filter_predicate(&x) {
                        binds[idx] = Some(self.share_inline_arg(x, &mut lets));
                    } else {
                        self.frame.restore(mark);
                        binds[idx] = Some(LBind::Thunk(a.clone(), env.clone()));
                    }
                } else {
                    let x = self.expr(a, env, st);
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

/// Collect eligible parameter indices guaranteed to be evaluated as values at
/// entry of action statement `e`, in exact left-to-right evaluation order before
/// any branch, guard, short-circuit, assignment, or other fallible evaluation.
fn walk_strict_stmt(prog: &tlx_sema::Program, e: &hir::Expr, vars_defined: bool, eligible: &[(LocalId, usize)], out: &mut Vec<usize>) {
    match &*e.kind {
        H::And(es) if !es.is_empty() => walk_strict_stmt(prog, &es[0], vars_defined, eligible, out),
        H::If { cond, .. } => {
            let _ = walk_strict_expr(prog, cond, vars_defined, eligible, out, 0);
        }
        H::Case { arms, .. } if !arms.is_empty() => {
            let _ = walk_strict_expr(prog, &arms[0].0, vars_defined, eligible, out, 0);
        }
        H::Builtin { op: B::Implies, args } if !args.is_empty() => {
            let _ = walk_strict_expr(prog, &args[0], vars_defined, eligible, out, 0);
        }
        H::Builtin { op: B::Eq | B::In | B::SubsetEq, args } if args.len() == 2 => {
            let primed_var = vars_defined
                && matches!(&*args[0].kind, H::Builtin { op: B::Prime, args: p } if matches!(p.first().map(|x| &*x.kind), Some(H::Var(_))));
            if primed_var {
                let _ = walk_strict_expr(prog, &args[1], vars_defined, eligible, out, 0);
            } else {
                let _ = walk_strict_expr(prog, e, vars_defined, eligible, out, 0);
            }
        }
        H::Quant { bounds, .. } if !bounds.is_empty() => {
            let _ = walk_strict_expr(prog, &bounds[0].set, vars_defined, eligible, out, 0);
        }
        H::Builtin { op, .. } if op.is_strict_value_op() || matches!(op, B::Not | B::Neq) => {
            let _ = walk_strict_expr(prog, e, vars_defined, eligible, out, 0);
        }
        _ => {}
    }
}

/// Walk the strict left-to-right evaluation prefix of value expression `e`.
/// Returns `true` only when `e` is guaranteed to finish without failing before
/// subsequent sibling operands (or is itself an eligible parameter hoisted here
/// in exact evaluation order).
fn walk_strict_expr(
    prog: &tlx_sema::Program,
    e: &hir::Expr,
    vars_defined: bool,
    eligible: &[(LocalId, usize)],
    out: &mut Vec<usize>,
    depth: usize,
) -> bool {
    if depth > 8 {
        return false;
    }
    match &*e.kind {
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
                false
            }
        }
        H::Let { body, .. } => {
            let _ = walk_strict_expr(prog, body, vars_defined, eligible, out, depth + 1);
            false
        }
        H::Apply { op: OpRef::Def(d), args } if args.is_empty() && prog.def_is_let(*d) => {
            if let DefKind::Op(b) = &prog.defs[d.idx()].kind {
                let _ = walk_strict_expr(prog, b, vars_defined, eligible, out, depth + 1);
            }
            false
        }
        H::And(es) | H::Or(es) if !es.is_empty() => {
            let _ = walk_strict_expr(prog, &es[0], vars_defined, eligible, out, depth);
            false
        }
        H::If { cond, .. } => {
            let _ = walk_strict_expr(prog, cond, vars_defined, eligible, out, depth);
            false
        }
        H::Case { arms, .. } if !arms.is_empty() => {
            let _ = walk_strict_expr(prog, &arms[0].0, vars_defined, eligible, out, depth);
            false
        }
        H::Builtin { op: B::Implies, args } if !args.is_empty() => {
            let _ = walk_strict_expr(prog, &args[0], vars_defined, eligible, out, depth);
            false
        }
        H::Builtin { op, args } if op.is_strict_value_op() || matches!(op, B::Not | B::Eq | B::Neq) => {
            for a in args {
                if !walk_strict_expr(prog, a, vars_defined, eligible, out, depth) {
                    return false;
                }
            }
            false
        }
        H::Field { record, .. } => {
            let _ = walk_strict_expr(prog, record, vars_defined, eligible, out, depth);
            false
        }
        H::FnApp { func, args } => {
            if walk_strict_expr(prog, func, vars_defined, eligible, out, depth) {
                for a in args {
                    if !walk_strict_expr(prog, a, vars_defined, eligible, out, depth) {
                        return false;
                    }
                }
            }
            false
        }
        H::Tuple(es) | H::SetEnum(es) => {
            for x in es {
                if !walk_strict_expr(prog, x, vars_defined, eligible, out, depth) {
                    return false;
                }
            }
            false
        }
        H::Record(fs) => {
            for (_, v) in fs {
                if !walk_strict_expr(prog, v, vars_defined, eligible, out, depth) {
                    return false;
                }
            }
            false
        }
        H::Quant { bounds, .. } | H::SetMap { bounds, .. } | H::FnConstruct { bounds, .. } if !bounds.is_empty() => {
            let _ = walk_strict_expr(prog, &bounds[0].set, vars_defined, eligible, out, depth);
            false
        }
        H::SetFilter { bound, .. } => {
            let _ = walk_strict_expr(prog, &bound.set, vars_defined, eligible, out, depth);
            false
        }
        H::Choose { set: Some(set), .. } => {
            let _ = walk_strict_expr(prog, set, vars_defined, eligible, out, depth);
            false
        }
        _ => false,
    }
}

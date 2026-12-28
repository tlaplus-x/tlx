//! Path counting: a conjunct of an action that cannot assign but may branch
//! (`\/`, `\E`, expanded definitions and lazily applied functions in
//! statement position) only multiplies its continuation: TLC continues once
//! per successful path through it, every path leaving the same state. When
//! enumerating such a conjunct as statements would exceed the statement
//! budget (e.g. VoteProof's recursive `SafeAt`), its number of paths is
//! computed as an integer expression mirroring `go` (sums for disjunctions
//! and `\E`, products for conjunctions and `\A`, unrolled recursion) and the
//! continuation is run that many times.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, ExprKind as H, OpRef, QuantKind};

use super::*;

impl Lowerer<'_> {
    /// The number of paths through the non-assigning conjunct `e` (an
    /// integer expression), as `go` would enumerate them.
    pub(super) fn path_count(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> LResult<Expr> {
        self.count()?;
        if st.depth > INLINE_DEPTH {
            return unsupported("operator inlining too deep");
        }
        match &*e.kind {
            H::And(es) => {
                // Later conjuncts are only enumerated on the paths of the
                // earlier ones: a product that stops at zero.
                // (`pending[i]`: `st` for conjunct `i`, which the rest follows.)
                let mut pending = vec![st.clone(); es.len()];
                for i in (1..es.len()).rev() {
                    pending[i - 1].pending_volatile = pending[i].pending_volatile || self.hir_volatile(&es[i], env, 0);
                }
                let mut acc = self.path_count(&es[0], env, &pending[0])?;
                for (c, st) in es.iter().zip(&pending).skip(1) {
                    let n = self.path_count(c, env, st)?;
                    let (a, bind) = self.share(acc);
                    let zero = eq(a.clone(), int_lit(0));
                    let prod = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Mul, a, n));
                    acc = let_in(bind, Expr::new(Ty::Int, ExprKind::If(zero, int_lit(0), prod)));
                }
                Ok(acc)
            }
            H::Or(es) => {
                let mut acc: Option<Expr> = None;
                for c in es {
                    let n = self.path_count(c, env, st)?;
                    acc = Some(match acc {
                        None => n,
                        Some(a) => Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, a, n)),
                    });
                }
                Ok(acc.unwrap_or_else(|| int_lit(0)))
            }
            H::Quant { kind, bounds, body } => {
                let product = *kind == QuantKind::Forall;
                if product && !self.may_branch(body, env, 0) {
                    return Ok(self.test_count(e, env, st));
                }
                if self.some_bound_empty(bounds, env) {
                    return Ok(int_lit(product as i64));
                }
                // Evaluate and validate all domains upfront in binding order
                // when there are multiple bounds (matching `bind_bounds` / TLC,
                // so an empty earlier domain never hides an error in a later
                // one), using `action_iter_set_expr` to preserve union
                // multiplicity.
                let mut slots = Vec::new();
                let mut upfront: Vec<(Temp, Expr)> = Vec::new();
                let mut env2 = env.clone();
                let multi = bounds.len() > 1;
                // Default mode: unused leading binders are dropped as `go`
                // and the interpreter drop them, every domain checked first.
                let dropped = if product { 0 } else { self.elided_prefix(bounds, body, env, st) };
                let mut nonempty = Vec::new();
                for (i, b) in bounds.iter().enumerate() {
                    let set = self.action_iter_set_expr(&b.set, env, st);
                    let (set, ety) = self.typed_iter(set);
                    let set = if multi {
                        if self.bound_is_valid_set(&set) {
                            self.hoist_valid_bound(set, &mut upfront)
                        } else {
                            let (s, bnd) = self.share(set);
                            upfront.extend(bnd);
                            let dummy = self.temp(Ty::Val);
                            let chk = self.temp(Ty::Bool);
                            let probe = Expr::new(Ty::Bool, ExprKind::Exists { bind: dummy, set: s.clone(), body: bool_lit(true) });
                            upfront.push((chk, probe));
                            s
                        }
                    } else {
                        set
                    };
                    if dropped > 0 {
                        let probe = self.elision_probe(&set, ety, i < dropped);
                        let chk = self.temp(Ty::Bool);
                        upfront.push((chk, probe));
                        nonempty.push(temp_ref(Ty::Bool, chk));
                    }
                    if i < dropped {
                        continue;
                    }
                    match &b.vars {
                        BoundVars::Many(ls) => {
                            for l in ls {
                                let t = self.temp(ety);
                                env2 = env2.bind(*l, LBind::Ir(temp_ref(ety, t)));
                                slots.push((t, set.clone(), None));
                            }
                        }
                        BoundVars::Tuple(_) => {
                            let t = self.temp(ety);
                            let Some((e3, check)) = self.bind_elem(&b.vars, &temp_ref(ety, t), &env2) else {
                                return unsupported("tuple binder over boxed elements");
                            };
                            env2 = e3;
                            slots.push((t, set, check));
                        }
                    }
                }
                let n = self.path_count(body, &env2, st)?;
                let folded = slots.into_iter().rev().fold(n, |n, (bind, set, check)| {
                    let body = binders::checked(check, n);
                    Expr::new(Ty::Int, ExprKind::Fold { product, bind, set, body })
                });
                let counted = if dropped > 0 { Expr::new(Ty::Int, ExprKind::If(and(nonempty), folded, int_lit(0))) } else { folded };
                Ok(let_in(upfront.into_iter().rev(), counted))
            }
            H::If { cond, then, els } => {
                if let Some(b) = self.const_bool(cond, env) {
                    return self.path_count(if b { then } else { els }, env, st);
                }
                let c = self.bool_expr(cond, env, st);
                let t = self.path_count(then, env, st)?;
                let f = self.path_count(els, env, st)?;
                Ok(Expr::new(Ty::Int, ExprKind::If(c, t, f)))
            }
            H::Case { arms, other } => {
                let (arms, other) = self.live_case_arms(arms, other.as_ref(), env);
                let mut acc = match other {
                    Some(o) => self.path_count(o, env, st)?,
                    None => Expr::new(Ty::Int, ExprKind::Fail("Attempted to evaluate a CASE with no conditions true.".into())),
                };
                for (g, v) in arms.iter().rev() {
                    let c = self.bool_expr(g, env, st);
                    let n = self.path_count(v, env, st)?;
                    acc = Expr::new(Ty::Int, ExprKind::If(c, n, acc));
                }
                Ok(acc)
            }
            H::Let { defs, body } => {
                let (env2, lets) = self.let_temps(defs, body, env, st, None);
                let n = self.path_count(body, &env2, st)?;
                Ok(let_in(lets.into_iter().rev(), n))
            }
            H::Builtin { op: B::Implies, args } => {
                let c = self.bool_expr(&args[0], env, st);
                let n = self.path_count(&args[1], env, st)?;
                Ok(Expr::new(Ty::Int, ExprKind::If(c, n, int_lit(1))))
            }
            H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Thunk(te, tenv)) => self.path_count(&te, &tenv, st),
                _ => Ok(self.test_count(e, env, st)),
            },
            H::Apply { op, args } => self.count_apply(e, *op, args, env, st),
            H::FnApp { func, args } => match self.lambda_of(func, env) {
                Some((bounds, body, fenv)) => self.count_fn_app(args, bounds, body, fenv, env, st),
                None => Ok(self.test_count(e, env, st)),
            },
            _ => Ok(self.test_count(e, env, st)),
        }
    }

    /// A conjunct that does not branch: one path if it holds.
    fn test_count(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        let c = self.bool_expr(e, env, st);
        Expr::new(Ty::Int, ExprKind::If(c, int_lit(1), int_lit(0)))
    }

    /// `go_apply` for path counting: non-branching pure calls lower directly as
    /// `test_count`; branching definitions are expanded by name, bounding
    /// `RECURSIVE` definitions at `RECURSION_UNROLL` (or `CONST_RECURSION_UNROLL`
    /// when constant-driven) with a runtime fallback `Fail` beyond the bound.
    fn count_apply(&mut self, e: &hir::Expr, op: OpRef, args: &[hir::Expr], env: &LEnv, st: &St) -> LResult<Expr> {
        let target = match op {
            OpRef::Def(d) => Some(d),
            OpRef::Const(c) => match self.ip.const_op_ref(c) {
                Some(OpRef::Def(d)) => Some(d),
                Some(OpRef::Builtin(b)) => {
                    let call = hir::Expr::new(H::Builtin { op: b, args: args.to_vec() }, e.span);
                    return self.path_count(&call, env, st);
                }
                _ => None,
            },
            OpRef::Param(l) => match env.lookup(l, &self.ip.prog) {
                Some(LBind::Op(LOp::Ref(OpRef::Def(d)))) => Some(d),
                Some(LBind::Op(LOp::Ref(OpRef::Builtin(b)))) => {
                    let call = hir::Expr::new(H::Builtin { op: b, args: args.to_vec() }, e.span);
                    return self.path_count(&call, env, st);
                }
                Some(LBind::Op(LOp::Ref(OpRef::Const(c)))) => return self.count_apply(e, OpRef::Const(c), args, env, st),
                Some(LBind::Op(LOp::Lambda(params, body, lenv))) => {
                    if !self.may_branch(e, env, 0) && !self.volatile_expr(e, env) && !self.expr_makes_strings(e, env) {
                        return Ok(self.test_count(e, env, st));
                    }
                    let env2 = self.bind_params(&params, args, env, lenv)?;
                    return self.path_count(&body, &env2, &st.deeper());
                }
                _ => None,
            },
            OpRef::Builtin(b) => {
                let call = hir::Expr::new(H::Builtin { op: b, args: args.to_vec() }, e.span);
                return self.path_count(&call, env, st);
            }
        };
        let Some(d) = target else { return Ok(self.test_count(e, env, st)) };
        let Some((d, def, body)) = self.action_op_body(d) else {
            return Ok(self.test_count(e, env, st));
        };
        if !self.may_branch(e, env, 0) && !self.volatile_expr(e, env) && !self.expr_makes_strings(e, env) {
            return Ok(self.test_count(e, env, st));
        }
        let params = def.params.clone();
        let body = body.clone();
        let recursive = self.ip.is_recursive(d);
        if recursive {
            let depth = self.count_stack.iter().filter(|f| **f == RecFrame::Def(d)).count();
            if self.recursion_limit_hit(depth, &params, args, env) {
                return Ok(Expr::new(Ty::Int, ExprKind::Fail("recursion deeper than the compiled unrolling".into())));
            }
        }
        let base = self.def_env(d, env);
        let env2 = self.bind_params(&params, args, env, base)?;
        if recursive {
            self.with_count_frame(RecFrame::Def(d), |this| this.path_count(&body, &env2, &st.deeper()))
        } else {
            self.path_count(&body, &env2, &st.deeper())
        }
    }

    /// `go_fn_app` for path counting: the body of a lazily applied function
    /// with its binders bound to the arguments (recursion unrolled a few
    /// levels; deeper is a runtime failure).
    fn count_fn_app(
        &mut self,
        args: &[hir::Expr],
        bounds: Vec<hir::Bound>,
        body: hir::Expr,
        fenv: LEnv,
        env: &LEnv,
        st: &St,
    ) -> LResult<Expr> {
        let key = RecFrame::FnBody(std::sync::Arc::as_ptr(&body.kind) as usize);
        let depth = self.count_stack.iter().filter(|f| **f == key).count();
        if depth >= RECURSION_UNROLL {
            return Ok(Expr::new(Ty::Int, ExprKind::Fail("recursion deeper than the compiled unrolling".into())));
        }
        let mark = self.frame.snapshot();
        let prep = match self.prepare_fn_app(&bounds, args, &fenv, env, st) {
            Ok(prep) => prep,
            Err(err) => {
                self.frame.restore(mark);
                return Err(err);
            }
        };
        match prep {
            stmt::FnAppPrep::Fail { lets, msg } => Ok(let_in(lets.into_iter().rev(), Expr::new(Ty::Int, ExprKind::Fail(msg.into())))),
            stmt::FnAppPrep::Ready { lets, domain_check, tuple_check, env: env2 } => {
                let body_expr = match tuple_check {
                    stmt::FnAppChecks::AlwaysFalse => Expr::new(Ty::Int, ExprKind::Fail(binders::TUPLE_BINDER.into())),
                    stmt::FnAppChecks::AlwaysTrue => self.with_count_frame(key, |this| this.path_count(&body, &env2, &st.deeper()))?,
                    stmt::FnAppChecks::Cond(tc) => {
                        let inner = self.with_count_frame(key, |this| this.path_count(&body, &env2, &st.deeper()))?;
                        let fail = Expr::new(Ty::Int, ExprKind::Fail(binders::TUPLE_BINDER.into()));
                        Expr::new(Ty::Int, ExprKind::If(tc, inner, fail))
                    }
                };
                let guarded = match domain_check {
                    stmt::FnAppChecks::AlwaysTrue => body_expr,
                    stmt::FnAppChecks::AlwaysFalse => Expr::new(Ty::Int, ExprKind::Fail(stmt::FN_DOMAIN_ERR.into())),
                    stmt::FnAppChecks::Cond(dc) => {
                        let fail = Expr::new(Ty::Int, ExprKind::Fail(stmt::FN_DOMAIN_ERR.into()));
                        Expr::new(Ty::Int, ExprKind::If(dc, body_expr, fail))
                    }
                };
                Ok(let_in(lets.into_iter().rev(), guarded))
            }
        }
    }

    /// Whether `e` (a conjunct) should be counted rather than enumerated:
    /// counting is enabled, `e` cannot assign, may branch, and evaluating it
    /// a different number of times than TLC cannot be observed.
    pub(super) fn counts_paths(&self, e: &hir::Expr, env: &LEnv, st: &St) -> bool {
        self.count_branches
            && !self.may_assign(e, env, st)
            && self.may_branch(e, env, 0)
            && !self.volatile_expr(e, env)
            && !self.expr_makes_strings(e, env)
    }
}

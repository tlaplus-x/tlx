//! Statement lowering: an action (or Init) becomes a CPS statement tree
//! that enumerates successors exactly like `tlx_eval::enumerate` (TLC's
//! next-state enumeration). Keep the two in sync: the order of the checks
//! in `go`/`cont` encodes TLC semantics, including deliberate quirks such as
//! duplicate successors from overlapping disjuncts, the "all variables
//! assigned" shortcut, the expansion of `\A`, lazily expanded function
//! constructors and call-by-name operator arguments.
//!
//! The assigned next-state variables are tracked statically (`St`); the
//! pending conjuncts form a persistent continuation (`Cont`) that every
//! branch gets a copy of, bounded by `STMT_BUDGET`.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, DefKind, ExprKind as H, LocalId, OpRef, QuantKind};
use tlx_value::Value;

use super::binder_narrow::BoundNarrow;
use super::*;

/// Shared upfront-hoisting and empty-product guard state for multi-bound
/// quantifier lowering (`Lowerer::quant_loops` and `Lowerer::bind_bounds`).
pub(super) struct BoundGuards {
    multi: bool,
    check_empty: bool,
    pub(super) upfront: Vec<(Temp, Expr)>,
    pub(super) earlier_guards: Vec<Expr>,
    pub(super) last_probe: Option<(Temp, Expr)>,
}

impl BoundGuards {
    pub(super) fn new(multi: bool, check_empty: bool) -> Self {
        Self { multi, check_empty, upfront: Vec::new(), earlier_guards: Vec::new(), last_probe: None }
    }
}

impl Lowerer<'_> {
    /// Continue with the pending conjuncts `k`.
    pub(super) fn cont(&mut self, k: &Cont, st: &St) -> LResult<Stmt> {
        self.count()?;
        // TLC: in Next, once every variable is assigned the remaining
        // conjuncts are only evaluated as predicates.
        if !st.init && k.0.is_some() && st.all_assigned() {
            return Ok(self.cont_as_guards(k, st));
        }
        let Some(node) = &k.0 else { return Ok(self.end_of_path(st)) };
        let (item, rest) = &**node;
        match item {
            Item::Expr(e, env) => self.go(e, env, rest, st),
            Item::Count(id) => Ok(Stmt::Count(*id)),
            Item::MustChange(e, env) => {
                let c = self.must_change(e, env, st);
                self.guarded(c, rest, st)
            }
        }
    }

    /// `ENABLED a` (outside Init and primes): the statement tree of `a`
    /// over a fresh next state. None if it cannot be lowered, or if a value
    /// bound in the environment reads the (outer) next state.
    pub(super) fn typed_enabled(&mut self, a: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        fn reads_next(e: &Expr) -> bool {
            let mut found = matches!(&*e.kind, ExprKind::NextVar(_));
            if !found {
                e.for_each_child(&mut |c| found |= reads_next(c));
            }
            found
        }
        if env.binds.iter().any(|(_, b)| matches!(b, LBind::Ir(x) if reads_next(x))) {
            return None;
        }
        // (The variables of an instantiated module that ENABLED quantifies
        // over have no place in the compiled next state: the interpreter.)
        if !self.ip.prog.inst_vars.is_empty() && self.ip.prog.mentions_inst_var(a) {
            return None;
        }
        let mut st2 = St::new(self.nvars(), false, false);
        st2.partial = true;
        st2.depth = st.depth;
        let saved_at = self.at.take();
        let r = self.go(a, env, &Cont::default(), &st2);
        self.at = saved_at;
        Some(Expr::new(Ty::Bool, ExprKind::Enabled(Box::new(r.ok()?))))
    }

    /// The rest of a path once every variable is assigned: each pending
    /// conjunct is a guard.
    fn cont_as_guards(&mut self, k: &Cont, st: &St) -> Stmt {
        let mut conds = Vec::new();
        let mut cur = k;
        let mut end = Stmt::Emit;
        while let Some(node) = &cur.0 {
            let (item, rest) = &**node;
            match item {
                Item::Expr(e, env) => conds.push(self.bool_expr(e, env, st)),
                Item::MustChange(e, env) => conds.push(self.must_change(e, env, st)),
                Item::Count(id) => {
                    end = Stmt::Count(*id);
                    break;
                }
            }
            cur = rest;
        }
        conds.into_iter().rev().fold(end, |s, c| guard(c, s))
    }

    /// The end of a path: emit the state, or report unassigned variables.
    fn end_of_path(&self, st: &St) -> Stmt {
        if st.all_assigned() || st.partial {
            return Stmt::Emit;
        }
        let missing: Vec<&str> = st.assigned.iter().enumerate().filter(|(_, a)| !**a).map(|(i, _)| &*self.ip.prog.vars[i].name).collect();
        let what = if st.init { "The initial state" } else { "Successor state" };
        Stmt::Error(
            format!("{what} is not completely specified. The following variable(s) are not defined: {}.", missing.join(", ")).into(),
        )
    }

    /// `~UNCHANGED e` (for `<<A>>_e`).
    fn must_change(&mut self, e: &hir::Expr, env: &LEnv, st: &St) -> Expr {
        not(self.unchanged_expr(e, env, st))
    }

    /// Enumerate `e` as an action conjunct, then continue with `k`.
    pub(super) fn go(&mut self, e: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        self.count()?;
        if st.depth > INLINE_DEPTH {
            return unsupported("operator inlining too deep");
        }
        // TLC (Init): once every variable is assigned, conjuncts are predicates.
        if st.init && st.all_assigned() {
            return self.test(e, env, k, st);
        }
        if self.counts_paths(e, env, st) {
            // The continuation, once per path through `e`.
            let n = self.path_count(e, env, st)?;
            let rest = self.cont(k, st)?;
            let t = self.temp(Ty::Int);
            let set = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), n));
            return Ok(Stmt::ForEach { bind: t, set, iter: IterMode::Enumerate, body: Box::new(rest) });
        }
        if !st.partial
            && self.cont_nontrivial(k, st)
            && !self.may_assign(e, env, st)
            && self.may_branch(e, env, 0)
            && !self.volatile_expr(e, env)
            && !self.expr_makes_strings(e, env)
        {
            let mark = self.frame.snapshot();
            let saved_stmts = self.stmts;
            match self.path_count(e, env, st) {
                Ok(n) if native_path_count(&n) => {
                    let rest = self.cont(k, st)?;
                    let t = self.temp(Ty::Int);
                    let set = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), n));
                    return Ok(Stmt::ForEach { bind: t, set, iter: IterMode::Enumerate, body: Box::new(rest) });
                }
                Ok(_) | Err(_) => {
                    self.frame.restore(mark);
                    self.stmts = saved_stmts;
                }
            }
        }
        match &*e.kind {
            H::And(es) => {
                let k2 = es[1..].iter().rev().fold(k.clone(), |k2, c| k2.push(Item::Expr(c.clone(), env.clone())));
                self.go(&es[0], env, &k2, st)
            }
            H::Or(es) => {
                let branches = es.iter().map(|c| self.go(c, env, k, st)).collect::<LResult<_>>()?;
                Ok(Stmt::Branches(branches))
            }
            H::Quant { kind: QuantKind::Exists, bounds, body } => {
                if self.some_bound_empty(bounds, env) || self.some_typed_bound_empty(bounds, env, st) {
                    return Ok(Stmt::Stop);
                }
                let (narrow, body) = self.narrow_exists(bounds, body, env, st, k)?;
                let (env2, wrap) = self.bind_bounds(bounds, env, st, &narrow)?;
                let inner = self.go(&body, &env2, k, st)?;
                Ok(wrap(inner))
            }
            H::Quant { kind: QuantKind::Forall, bounds, body } => self.go_forall(e, bounds, body, env, k, st),
            H::If { cond, then, els } => {
                if let Some(b) = self.const_bool(cond, env) {
                    return self.go(if b { then } else { els }, env, k, st);
                }
                if let Some(s) = self.try_then(e, env, k, st)? {
                    return Ok(s);
                }
                let c = self.bool_expr(cond, env, st);
                let t = self.go(then, env, k, st)?;
                let f = self.go(els, env, k, st)?;
                Ok(if_stmt(c, t, f))
            }
            H::Case { arms, other } => {
                if let Some(s) = self.try_then(e, env, k, st)? {
                    return Ok(s);
                }
                self.go_case(arms, other.as_ref(), env, k, st)
            }
            H::Let { defs, body } => {
                let (env2, lets) = self.let_temps(defs, body, env, st, None);
                let mut s = self.go(body, &env2, k, st)?;
                for (t, v) in lets.into_iter().rev() {
                    s = sink_stmt_let(t, v, s);
                }
                Ok(s)
            }
            H::Apply { op, args } => self.go_apply(e, *op, args, env, k, st),
            H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Thunk(te, tenv)) => self.go(&te, &tenv, k, st),
                _ => self.test(e, env, k, st),
            },
            H::Builtin { op: B::Eq, args } => match self.unassigned_target(&args[0], env, st) {
                Some(v) => self.go_assign_eq(v, &args[1], env, k, st),
                None => self.test(e, env, k, st),
            },
            H::Builtin { op: B::In, args } => match self.unassigned_target(&args[0], env, st) {
                Some(v) => self.go_assign_in(v, &args[1], env, k, st),
                None => self.test(e, env, k, st),
            },
            H::Builtin { op: B::SubsetEq, args } => match self.unassigned_target(&args[0], env, st) {
                Some(v) => self.go_assign_subset(v, &args[1], env, k, st),
                None => self.test(e, env, k, st),
            },
            H::Builtin { op: B::Unchanged, args } if !st.init => self.go_unchanged(&args[0], env, k, st),
            H::Builtin { op: B::Compose, args } if !st.init => self.go_compose(&args[0], &args[1], env, k, st),
            H::Builtin { op: B::Implies, args } => {
                if let Some(s) = self.try_then(e, env, k, st)? {
                    return Ok(s);
                }
                let c = self.bool_expr(&args[0], env, st);
                let t = self.go(&args[1], env, k, st)?;
                let f = self.cont(k, st)?;
                Ok(if_stmt(c, t, f))
            }
            H::BoxAction { action, sub } if !st.init => {
                let a = self.go(action, env, k, st)?;
                let u = self.go_unchanged(sub, env, k, st)?;
                Ok(Stmt::Branches(vec![a, u]))
            }
            H::AngleAction { action, sub } if !st.init => {
                let k2 = k.push(Item::MustChange(sub.clone(), env.clone()));
                self.go(action, env, &k2, st)
            }
            H::FnApp { func, args } => match self.lambda_of(func, env) {
                Some(lambda) => self.go_fn_app(args, lambda, env, k, st),
                None => self.test(e, env, k, st),
            },
            _ => self.test(e, env, k, st),
        }
    }

    /// Lower each step independently. The continuation sees the original
    /// current state, not the intermediate one (compatibility D-19).
    fn go_compose(&mut self, a: &hir::Expr, b: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        let mut inner = St::new(self.nvars(), false, false);
        inner.partial = true;
        inner.depth = st.depth;
        let first = self.go(a, env, &Cont::default(), &inner)?;
        let second = self.go(b, env, &Cont::default(), &inner)?;
        let masks = second.emitted_assignments(self.nvars()).expect("lowered variable indices");
        let mut paths = Vec::new();
        for assigned in masks {
            let mut after = st.clone();
            for (a, b) in after.assigned.iter_mut().zip(&assigned) {
                *a |= *b;
            }
            paths.push(ComposePath { assigned, rest: self.cont(k, &after)? });
        }
        Ok(Stmt::Compose { first: Box::new(first), second: Box::new(second), paths, count: !st.partial })
    }

    /// `\A` in an action: TLC expands it into a conjunction over the
    /// elements. A body that can neither assign nor branch is just a test;
    /// a non-assigning body that may branch (`\/`, `\E`, expanded
    /// definitions) becomes a `Repeat`; otherwise the domains must be
    /// compile-time constants and the conjunction is expanded statically.
    fn go_forall(&mut self, e: &hir::Expr, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        if !self.may_assign(body, env, st) {
            if !self.may_branch(body, env, 0) {
                return self.test(e, env, k, st);
            }
            if let Some(s) = self.repeat_forall(bounds, body, env, k, st)? {
                return Ok(s);
            }
        }
        let instances = self.forall_instances(bounds, env)?;
        let k2 = instances.into_iter().rev().fold(k.clone(), |k2, e2| k2.push(Item::Expr(body.clone(), e2)));
        self.cont(&k2, st)
    }

    /// Environments binding each combination of elements of the constant
    /// `\A` domains, first variable varying fastest.
    fn forall_instances(&self, bounds: &[hir::Bound], env: &LEnv) -> LResult<Vec<LEnv>> {
        let mut domains = Vec::new();
        let mut constant = true;
        for b in bounds {
            match self.const_value(&b.set, env).map(|set| tlx_value::ops::enumerate(&set)) {
                Some(Ok(xs)) => domains.push((&b.vars, xs)),
                _ => constant = false,
            }
        }
        if !constant {
            return unsupported("\\A with a state-dependent domain over an assigning body");
        }
        let mut combos: Vec<LEnv> = vec![env.clone()];
        for (vars, xs) in domains {
            // The choices of each binder; a tuple binder binds all its
            // components at once.
            let binders: Vec<Vec<Vec<(LocalId, Value)>>> = match vars {
                BoundVars::Tuple(ls) => vec![xs.iter().map(|x| destructure(ls, x)).collect::<LResult<_>>()?],
                BoundVars::Many(ls) => ls.iter().map(|l| xs.iter().map(|x| vec![(*l, x.clone())]).collect()).collect(),
            };
            for choices in binders {
                let mut next = Vec::with_capacity(choices.len() * combos.len());
                for choice in &choices {
                    for base in &combos {
                        next.push(choice.iter().fold(base.clone(), |e2, (l, v)| e2.bind(*l, LBind::Ir(val_lit(v.clone())))));
                    }
                }
                combos = next;
            }
        }
        Ok(combos)
    }

    /// `\A` over a non-assigning, branching body as a `Repeat` (one binder
    /// at a time; further binders become an inner `\A`).
    fn repeat_forall(&mut self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Option<Stmt>> {
        let Some((b, more)) = bounds.split_first() else { return Ok(None) };
        let BoundVars::Many(ls) = &b.vars else { return Ok(None) };
        let Some((l, ls_rest)) = ls.split_first() else { return Ok(None) };
        let mut inner_bounds = Vec::new();
        if !ls_rest.is_empty() {
            inner_bounds.push(hir::Bound { vars: BoundVars::Many(ls_rest.to_vec()), set: b.set.clone() });
        }
        inner_bounds.extend(more.iter().cloned());
        let inner = if inner_bounds.is_empty() {
            body.clone()
        } else {
            hir::Expr::new(H::Quant { kind: QuantKind::Forall, bounds: inner_bounds, body: body.clone() }, body.span)
        };
        let set = self.action_iter_set_expr(&b.set, env, st);
        let (set, ety) = self.typed_iter(set);
        let t = self.iter_temp(ety, &set);
        let id = self.repeats;
        self.repeats += 1;
        let env2 = env.bind(*l, LBind::Ir(temp_ref(ety, t)));
        let kb = Cont::default().push(Item::Count(id));
        let body_s = self.go(&inner, &env2, &kb, st)?;
        let rest = self.cont(k, st)?;
        Ok(Some(Stmt::Repeat { id, bind: t, set, body: Box::new(body_s), rest: Box::new(rest) }))
    }

    /// CASE: the first true guard, in order; none true is an error.
    fn go_case(&mut self, arms: &[(hir::Expr, hir::Expr)], other: Option<&hir::Expr>, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        let (arms, other) = self.live_case_arms(arms, other, env);
        let mut tail = match other {
            Some(o) => self.go(o, env, k, st)?,
            None => Stmt::Error("Attempted to evaluate a CASE with no conditions true.".into()),
        };
        for (g, v) in arms.iter().rev() {
            let c = self.bool_expr(g, env, st);
            let body = self.go(v, env, k, st)?;
            tail = if_stmt(c, body, tail);
        }
        Ok(tail)
    }

    /// `x' = e` (`x = e` in Init) for an unassigned `x`.
    fn go_assign_eq(&mut self, v: usize, rhs: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        let sid = self.var_sid(v);
        let val = self.expr_into(rhs, env, st, sid);
        self.assign(v, val, k, st)
    }

    /// `x' \in S` for an unassigned `x`: a branch per element.
    fn go_assign_in(&mut self, v: usize, set: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        let set = self.action_iter_set_expr(set, env, st);
        // A constant domain: list its elements directly in the variable's
        // encoding.
        let direct = match (&*set.kind, self.var_ty(v)) {
            (ExprKind::Const(c), Ty::Enc(vsid)) => {
                let es = self.shape_of(Ty::Enc(vsid)).cloned();
                es.and_then(|es| self.const_elems(c, &es))
            }
            _ => None,
        };
        let (set, ety) = match direct {
            Some(x) => x,
            None => self.typed_iter(set),
        };
        // An encoded set iterated as a boxed one (the encoded order of its
        // elements is not TLC's): computed into a temp first, so that only
        // the conversion is a boxed region, not the computation of the set.
        let (set, outer) = match &*set.kind {
            ExprKind::Convert(x) if ety == Ty::Val && matches!(x.ty, Ty::Enc(_)) && !is_trivial(x) => {
                let (s, bind) = self.share(x.clone());
                (to_val(s), bind)
            }
            _ => (set, None),
        };
        let t = self.temp(ety);
        let body = self.assign(v, temp_ref(ety, t), k, st)?;
        let each = Stmt::ForEach { bind: t, set, iter: IterMode::Enumerate, body: Box::new(body) };
        Ok(match outer {
            Some((temp, value)) => Stmt::Let { temp, value, body: Box::new(each) },
            None => each,
        })
    }

    /// `x' \subseteq S` for an unassigned `x`: a branch per subset, in
    /// normalized (TLC) order.
    fn go_assign_subset(&mut self, v: usize, set: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        let set = self.val_expr(set, env, st);
        let subsets = Expr::new(Ty::Val, ExprKind::ValOp { op: B::Subset, args: vec![set] });
        let t = self.temp(Ty::Val);
        let body = self.assign(v, temp_ref(Ty::Val, t), k, st)?;
        Ok(Stmt::ForEach { bind: t, set: subsets, iter: IterMode::Normalized, body: Box::new(body) })
    }

    /// Application of a lazily expanded function constructor (TLC
    /// enumerates its body with the argument bound).
    fn go_fn_app(
        &mut self,
        args: &[hir::Expr],
        lambda: (Vec<hir::Bound>, hir::Expr, LEnv),
        env: &LEnv,
        k: &Cont,
        st: &St,
    ) -> LResult<Stmt> {
        let (bounds, body, fenv) = lambda;
        // One argument per (non-tuple) binder: bind each to its lowered
        // argument (evaluated in order, before the body).
        let locals: Vec<Option<LocalId>> = bounds
            .iter()
            .flat_map(|b| match &b.vars {
                BoundVars::Many(ls) => ls.iter().map(|l| Some(*l)).collect::<Vec<_>>(),
                BoundVars::Tuple(_) => vec![None],
            })
            .collect();
        if locals.len() == args.len() && locals.iter().all(|l| l.is_some()) {
            let mut env2 = fenv.clone();
            let mut lets = Vec::new();
            for (l, a) in locals.iter().zip(args) {
                let x = self.expr(a, env, st);
                if is_trivial(&x) {
                    env2 = env2.bind(l.unwrap(), LBind::Ir(x));
                    continue;
                }
                let t = self.temp(x.ty);
                env2 = env2.bind(l.unwrap(), LBind::Ir(temp_ref(x.ty, t)));
                lets.push((t, x));
            }
            let mut out = self.go(&body, &env2, k, st)?;
            for (temp, value) in lets.into_iter().rev() {
                out = Stmt::Let { temp, value, body: Box::new(out) };
            }
            return Ok(out);
        }
        let arg = if args.len() == 1 {
            self.val_expr(&args[0], env, st)
        } else {
            let parts = args.iter().map(|a| self.val_expr(a, env, st)).collect();
            Expr::new(Ty::Val, ExprKind::Tuple(parts))
        };
        let t = self.temp(Ty::Val);
        let env2 = bind_fn_arg(&bounds, temp_ref(Ty::Val, t), &fenv);
        let body = self.go(&body, &env2, k, st)?;
        Ok(Stmt::Let { temp: t, value: arg, body: Box::new(body) })
    }

    /// An operator application in an action: user definitions are expanded
    /// (operator parameters as operators, unconditionally-evaluated pure
    /// multi-use value arguments shared via `Stmt::Let`, others by name),
    /// everything else is a test.
    fn go_apply(&mut self, e: &hir::Expr, op: OpRef, args: &[hir::Expr], env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        match op {
            OpRef::Def(d) => {
                let ip = self.ip;
                let d = ip.redirect_def(d);
                let def = &ip.prog.defs[d.idx()];
                // Not a definition TLC overrides by a Java method (evaluated
                // with its arguments, see `Enumerator::go_call`).
                let expandable = def.builtin.is_none()
                    && !ip.has_def_value(d)
                    && !ip.is_const_def(d)
                    && (ip.defers_arg_errors(d) || ip.is_action_level(d));
                let (true, DefKind::Op(body)) = (expandable, &def.kind) else { return self.test(e, env, k, st) };
                let base = self.def_env(d, env);
                let (env2, lets) = self.bind_params_for_body(&def.params, args, body, env, base, st)?;
                let mut out = self.go(body, &env2, k, &st.deeper())?;
                for (temp, value) in lets.into_iter().rev() {
                    out = Stmt::Let { temp, value, body: Box::new(out) };
                }
                Ok(out)
            }
            OpRef::Const(c) => match self.ip.const_op_ref(c) {
                Some(OpRef::Def(d)) => self.go_call(d, args, e, env, k, st),
                Some(OpRef::Builtin(b)) => self.go_builtin_ref(b, args, e, env, k, st),
                _ => self.test(e, env, k, st),
            },
            OpRef::Param(l) => match env.lookup(l, &self.ip.prog) {
                Some(LBind::Op(LOp::Ref(OpRef::Def(d)))) => self.go_call(d, args, e, env, k, st),
                Some(LBind::Op(LOp::Ref(OpRef::Builtin(b)))) => self.go_builtin_ref(b, args, e, env, k, st),
                Some(LBind::Op(LOp::Ref(OpRef::Const(c)))) => self.go_apply(e, OpRef::Const(c), args, env, k, st),
                Some(LBind::Op(LOp::Lambda(params, body, lenv))) => {
                    let (env2, lets) = self.bind_params_for_body(&params, args, &body, env, lenv, st)?;
                    let mut out = self.go(&body, &env2, k, &st.deeper())?;
                    for (temp, value) in lets.into_iter().rev() {
                        out = Stmt::Let { temp, value, body: Box::new(out) };
                    }
                    Ok(out)
                }
                _ => self.test(e, env, k, st),
            },
            OpRef::Builtin(b) => self.go_builtin_ref(b, args, e, env, k, st),
        }
    }

    /// Enumerate `d(args)` (for an operator reached through a constant
    /// override or an operator argument).
    fn go_call(&mut self, d: hir::DefId, args: &[hir::Expr], at: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        let call = hir::Expr::new(H::Apply { op: OpRef::Def(d), args: args.to_vec() }, at.span);
        self.go(&call, env, k, st)
    }

    /// Enumerate builtin `op(args)` (when reached through an operator
    /// parameter or constant override).
    fn go_builtin_ref(&mut self, op: B, args: &[hir::Expr], at: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        let call = hir::Expr::new(H::Builtin { op, args: args.to_vec() }, at.span);
        self.go(&call, env, k, st)
    }

    /// `UNCHANGED e` in an action: assigns unassigned variables (through
    /// tuples and 0-ary definitions), otherwise a guard.
    fn go_unchanged(&mut self, e: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        if let Some(v) = self.var_of(e, env) {
            if !st.assigned[v] {
                let cur = self.var_expr(v);
                return self.assign(v, cur, k, st);
            }
            // Assigned: must equal the current value (else the branch is pruned).
            let next = self.next_var_expr(v);
            let cur = self.var_expr(v);
            let same = to_bool(self.typed_eq(next, cur));
            return self.guarded(same, k, st);
        }
        match &*e.kind {
            H::Tuple(es) => {
                let k2 = es.iter().rev().fold(k.clone(), |k2, c| {
                    let u = hir::Expr::new(H::Builtin { op: B::Unchanged, args: vec![c.clone()] }, c.span);
                    k2.push(Item::Expr(u, env.clone()))
                });
                self.cont(&k2, st)
            }
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => match self.op_body(*d) {
                Some((d, body)) => {
                    let base = self.def_env(d, env);
                    self.go_unchanged(&body, &base, k, st)
                }
                None => {
                    let u = self.unchanged_expr(e, env, st);
                    self.guarded(u, k, st)
                }
            },
            H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Thunk(te, tenv)) => self.go_unchanged(&te, &tenv, k, st),
                _ => {
                    let u = self.unchanged_expr(e, env, st);
                    self.guarded(u, k, st)
                }
            },
            H::Let { defs, body } => {
                let (env2, lets) = self.let_temps(defs, body, env, st, None);
                let mut s = self.go_unchanged(body, &env2, k, st)?;
                for (t, v) in lets.into_iter().rev() {
                    s = sink_stmt_let(t, v, s);
                }
                Ok(s)
            }
            _ => {
                let u = self.unchanged_expr(e, env, st);
                self.guarded(u, k, st)
            }
        }
    }

    /// Assign next-state variable `v` (in its encoding) and continue.
    fn assign(&mut self, v: usize, value: Expr, k: &Cont, st: &St) -> LResult<Stmt> {
        let sid = self.var_sid(v);
        let value = self.coerce_enc(value, sid);
        let mut st2 = st.clone();
        st2.assigned[v] = true;
        let body = self.cont(k, &st2)?;
        Ok(Stmt::Assign { var: v as u32, value, body: Box::new(body) })
    }

    /// `e` as a guard on the rest of the path.
    fn test(&mut self, e: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        let c = self.bool_expr(e, env, st);
        self.guarded(c, k, st)
    }

    /// Continue with `k` if `cond` holds.
    fn guarded(&mut self, cond: Expr, k: &Cont, st: &St) -> LResult<Stmt> {
        if is_false(&cond) {
            return Ok(Stmt::Stop);
        }
        let then = self.cont(k, st)?;
        Ok(guard(cond, then))
    }

    /// Factor a deterministic conditional (`IF`/`CASE`/`=>`) before a
    /// non-empty continuation `k` into `Stmt::Then { first, paths }` so `k`
    /// is lowered once per distinct assignment mask (up to 4 masks) instead
    /// of duplicated across every syntactic branch.
    fn try_then(&mut self, e: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Option<Stmt>> {
        const MAX_THEN_MASKS: usize = 4;
        if k.0.is_none() || matches!(&k.0, Some(node) if matches!(node.0, Item::Count(_))) {
            return Ok(None);
        }
        let mark = self.frame.snapshot();
        let saved_stmts = self.stmts;
        let mut st1 = st.clone();
        st1.partial = true;
        let first = self.go(e, env, &Cont::default(), &st1)?;
        if !first.is_deterministic() {
            self.frame.restore(mark);
            self.stmts = saved_stmts;
            return Ok(None);
        }
        let Some(masks) = first.emitted_assignments_from(&st.assigned) else {
            self.frame.restore(mark);
            self.stmts = saved_stmts;
            return Ok(None);
        };
        if masks.is_empty() {
            return Ok(Some(first));
        }
        if masks.len() > MAX_THEN_MASKS || (masks.len() > 1 && first.outer_emit_count() <= masks.len()) {
            self.frame.restore(mark);
            self.stmts = saved_stmts;
            return Ok(None);
        }
        let mut paths = Vec::with_capacity(masks.len());
        for assigned in masks {
            let mut st2 = st.clone();
            st2.assigned = assigned.clone();
            let rest = self.cont(k, &st2)?;
            paths.push(ComposePath { assigned, rest });
        }
        Ok(Some(Stmt::Then { first: Box::new(first), paths }))
    }

    /// Whether `k` has remaining work that would be costly to duplicate
    /// across every branch of a non-assigning branching conjunct.
    fn cont_nontrivial(&self, k: &Cont, st: &St) -> bool {
        let Some(first) = &k.0 else { return false };
        if matches!(first.0, Item::Count(_)) {
            return false;
        }
        if first.1 .0.is_some() {
            return true;
        }
        match &first.0 {
            Item::Expr(c, cenv) => self.may_assign(c, cenv, st) || self.may_branch(c, cenv, 0),
            Item::MustChange(_, _) | Item::Count(_) => false,
        }
    }

    /// Bind the variables of `\E` bounds: returns the extended environment and
    /// a function wrapping a body into the corresponding loops (first
    /// variable varies fastest, like TLC's ContextEnumerator).
    /// All the domains of `bounds` are constant valid finite sets and at least
    /// one is empty (there is nothing to enumerate, and no domain raises an
    /// error).
    pub(super) fn some_bound_empty(&self, bounds: &[hir::Bound], env: &LEnv) -> bool {
        let Some(sets): Option<Vec<Value>> = bounds.iter().map(|b| self.const_value(&b.set, env)).collect() else {
            return false;
        };
        let mut empty = false;
        for s in &sets {
            if tlx_value::ops::bound_kind(s) == tlx_value::ops::BoundKind::Stream {
                match tlx_value::ops::for_each_enumerated(s, &mut |_| Ok(false)) {
                    Ok(true) => empty = true,
                    Ok(false) => {}
                    Err(_) => return false,
                }
                continue;
            }
            if !s.is_set() || tlx_value::ops::materialization_error(s).is_some() {
                return false;
            }
            let Ok(card) = tlx_value::ops::cardinality(s) else {
                return false;
            };
            if card == 0 {
                empty = true;
            }
        }
        empty
    }

    /// All domains of `bounds` are pure, total, valid encoded sets under the
    /// current layout and at least one has static cardinality bound 0 (e.g. a
    /// state variable currently shaped `Set { elem: Never, max_card: 0 }`).
    pub(super) fn some_typed_bound_empty(&mut self, bounds: &[hir::Bound], env: &LEnv, st: &St) -> bool {
        if bounds.is_empty() || bounds.iter().any(|b| self.hir_volatile(&b.set, env, 0)) {
            return false;
        }
        let mark = self.frame.snapshot();
        let mut empty = false;
        let mut ok = true;
        for b in bounds {
            let raw = self.extensional_set_expr(&b.set, env, st);
            if self.bound_is_valid_set(&raw) && self.total_empty_domain(&raw) && self.iter_bound(&raw) == Some(0) {
                empty = true;
                continue;
            }
            let (typed, _) = self.typed_iter_in(raw, true);
            if !self.bound_is_valid_set(&typed) || !self.total_empty_domain(&typed) {
                ok = false;
                break;
            }
            if self.iter_bound(&typed) == Some(0) {
                empty = true;
            }
        }
        self.frame.restore(mark);
        ok && empty
    }

    /// `set` is statically known to be a valid finite enumerable set (cannot
    /// fail with a non-set / non-enumerable bound error when iterated).
    pub(super) fn bound_is_valid_set(&self, set: &Expr) -> bool {
        match &*set.kind {
            ExprKind::Const(v) => {
                v.is_set() && tlx_value::ops::materialization_error(v).is_none() && tlx_value::ops::cardinality(v).is_ok()
            }
            ExprKind::IntRange(_, _)
            | ExprKind::ConstElems { .. }
            | ExprKind::Subsets { .. }
            | ExprKind::OrderedSet { .. }
            | ExprKind::SortedMapKeys { .. }
            | ExprKind::RefElems(_) => true,
            _ => matches!(self.shape_of(set.ty), Some(Shape::Set { .. })),
        }
    }

    /// Whether `set` is a streamed (`SUBSET` / `kSubset`), powerset, or
    /// dynamically boxed bound whose iteration can be exponentially large.
    pub(super) fn bound_may_stream(&self, set: &Expr) -> bool {
        match &*set.kind {
            ExprKind::Const(v) => tlx_value::ops::bound_kind(v) == tlx_value::ops::BoundKind::Stream,
            ExprKind::Subsets { .. } => true,
            _ => !self.bound_is_valid_set(set),
        }
    }

    /// Hoist the value sub-expressions of a statically-valid bound `set` into
    /// `upfront` so they are evaluated before an outer loop (which may be
    /// empty), without ever binding an iteration-source-only IR node as a
    /// first-class `Let` value.
    pub(super) fn hoist_valid_bound(&mut self, set: Expr, upfront: &mut Vec<(Temp, Expr)>) -> Expr {
        match &*set.kind {
            ExprKind::ConstElems { .. } => set,
            ExprKind::IntRange(lo, hi) => {
                let (lo, b1) = self.share(lo.clone());
                let (hi, b2) = self.share(hi.clone());
                upfront.extend(b1);
                upfront.extend(b2);
                Expr::new(Ty::Val, ExprKind::IntRange(lo, hi))
            }
            ExprKind::Subsets { set: x, min_card, max_card } => {
                let (x, b) = self.share(x.clone());
                upfront.extend(b);
                Expr::new(set.ty, ExprKind::Subsets { set: x, min_card: *min_card, max_card: *max_card })
            }
            ExprKind::OrderedSet { set: inner, plan } => {
                let (inner, b) = self.share(inner.clone());
                upfront.extend(b);
                Expr::new(set.ty, ExprKind::OrderedSet { set: inner, plan: plan.clone() })
            }
            ExprKind::SortedMapKeys { map: inner, plan } => {
                let (inner, b) = self.share(inner.clone());
                upfront.extend(b);
                Expr::new(set.ty, ExprKind::SortedMapKeys { map: inner, plan: plan.clone() })
            }
            ExprKind::RefElems(x) => {
                let (x, b) = self.share(x.clone());
                upfront.extend(b);
                Expr::new(set.ty, ExprKind::RefElems(x))
            }
            _ => {
                let (s, b) = self.share(set);
                upfront.extend(b);
                s
            }
        }
    }

    /// Hoist `set` (with element type `ety`) into `guards.upfront` when needed
    /// for multi-bound left-to-right domain evaluation/validation, recording
    /// earlier non-emptiness guards and an optional empty-branch probe for an
    /// unvalidated final domain when `guards.check_empty` is active.
    pub(super) fn hoist_bound_set(&mut self, set: Expr, ety: Ty, is_last: bool, guards: &mut BoundGuards) -> Expr {
        let need_upfront = guards.check_empty || (guards.multi && !is_last);
        if !need_upfront {
            return set;
        }
        let valid = self.bound_is_valid_set(&set);
        let s = if valid {
            self.hoist_valid_bound(set, &mut guards.upfront)
        } else {
            let (s, bnd) = self.share(set);
            guards.upfront.extend(bnd);
            s
        };
        if !is_last && (guards.check_empty || !valid) {
            let dummy = self.iter_temp(ety, &s);
            let chk = self.temp(Ty::Bool);
            let probe = Expr::new(Ty::Bool, ExprKind::Exists { bind: dummy, set: s.clone(), body: bool_lit(true) });
            guards.upfront.push((chk, probe));
            if guards.check_empty {
                guards.earlier_guards.push(temp_ref(Ty::Bool, chk));
            }
        } else if is_last && guards.check_empty && !valid {
            let dummy = self.iter_temp(ety, &s);
            let chk = self.temp(Ty::Bool);
            let probe = Expr::new(Ty::Bool, ExprKind::Exists { bind: dummy, set: s.clone(), body: bool_lit(true) });
            guards.last_probe = Some((chk, probe));
        }
        s
    }

    fn bind_bounds(
        &mut self,
        bounds: &[hir::Bound],
        env: &LEnv,
        st: &St,
        narrow: &[BoundNarrow],
    ) -> LResult<(LEnv, Box<dyn FnOnce(Stmt) -> Stmt>)> {
        // (temp, set, tuple binder check) per enumerated slot, in binding order.
        let mut slots: Vec<(Temp, Expr, Option<Expr>)> = Vec::new();
        let mut env2 = env.clone();
        // The raw set (for tuple binders), the typed iteration source, and
        // its element type, per bound.
        let sets: Vec<(Expr, Expr, Ty)> = bounds
            .iter()
            .zip(narrow)
            .map(|(b, n)| {
                let (raw, typed, ety) = match &n.source {
                    Some((source, ety)) => (source.clone(), source.clone(), *ety),
                    None => {
                        let raw = self.action_iter_set_expr(&b.set, env, st);
                        let (typed, ety) = self.typed_iter(raw.clone());
                        (raw, typed, ety)
                    }
                };
                let typed = match &*typed.kind {
                    ExprKind::Subsets { set, min_card, max_card }
                        if (n.min_card > 0 && n.min_card > *min_card) || (n.max_card < *max_card) =>
                    {
                        Expr::new(
                            typed.ty,
                            ExprKind::Subsets {
                                set: set.clone(),
                                min_card: (*min_card).max(n.min_card),
                                max_card: (*max_card).min(n.max_card),
                            },
                        )
                    }
                    _ => typed,
                };
                (raw, typed, ety)
            })
            .collect();
        let multi = bounds.len() > 1;
        // When multiple bounds include a streamed (`SUBSET`/`kSubset`),
        // powerset, or dynamically boxed domain, probe earlier domains upfront
        // so any dynamically empty earlier bound skips outer streamed
        // iterations (while still validating an unvalidated final bound on the
        // empty branch).
        let check_empty = multi && sets.iter().any(|(_, s, _)| self.bound_may_stream(s));
        let mut guards = BoundGuards::new(multi, check_empty);
        // A dropped binder runs the body once instead of once per element, so
        // every bound domain is validated first, in binding order (as
        // `binding_slots` does): an error in a later domain is observable even
        // when an earlier domain is empty, and an empty domain prunes the
        // whole existential. The probes stop at the first element, which
        // validates a streamed base in O(base).
        // A binder may only be dropped when its domain is statically a
        // materialized finite set (the same rule the interpreter applies): a
        // streamed or lazily materialized domain cannot be validated by a
        // bounded probe, and an exhaustive validation of a powerset is
        // exponential. The whole unused prefix shares one decision: if any
        // candidate domain is not statically finite, none of the prefix is
        // dropped (a per-binder decision would elide a different multiset of
        // bindings than the interpreter).
        let mut elide_flags: Vec<bool> = narrow.iter().map(|n| n.elide).collect();
        let prefix_len = elide_flags.iter().take_while(|&&e| e).count();
        if prefix_len > 0 && !bounds[..prefix_len].iter().all(|b| self.ip.bound_is_static_finite(&b.set)) {
            elide_flags[..prefix_len].fill(false);
        }
        let elide = elide_flags.iter().any(|&e| e);
        for (idx, (b, (raw, tset, ety))) in bounds.iter().zip(sets).enumerate() {
            let is_last = idx + 1 == bounds.len();
            if elide {
                let dummy = self.iter_temp(ety, &tset);
                let chk = self.temp(Ty::Bool);
                // A dropped binder must both validate the whole domain (not
                // just its first element, so a later element's error is not
                // hidden) and be non-empty (an empty domain yields no
                // successor). A kept binder only needs the bounded probe that
                // validates a streamed base and preserves the empty-product
                // order.
                let probe = if elide_flags[idx] {
                    Expr::new(
                        Ty::Bool,
                        ExprKind::And(vec![
                            Expr::new(Ty::Bool, ExprKind::Forall { bind: dummy, set: tset.clone(), body: bool_lit(true) }),
                            Expr::new(Ty::Bool, ExprKind::Exists { bind: dummy, set: tset.clone(), body: bool_lit(true) }),
                        ]),
                    )
                } else {
                    Expr::new(Ty::Bool, ExprKind::Exists { bind: dummy, set: tset.clone(), body: bool_lit(true) })
                };
                guards.upfront.push((chk, probe));
                guards.earlier_guards.push(temp_ref(Ty::Bool, chk));
            }
            if elide_flags[idx] {
                continue;
            }
            match &b.vars {
                BoundVars::Many(ls) => {
                    let set = self.hoist_bound_set(tset, ety, is_last, &mut guards);
                    for l in ls {
                        let t = self.iter_temp(ety, &set);
                        env2 = env2.bind(*l, LBind::Ir(temp_ref(ety, t)));
                        slots.push((t, set.clone(), None));
                    }
                }
                BoundVars::Tuple(ls) => {
                    let t = self.temp(ety);
                    if let Some((e3, check)) = self.bind_elem(&b.vars, &temp_ref(ety, t), &env2) {
                        let tset = self.hoist_bound_set(tset, ety, is_last, &mut guards);
                        env2 = e3;
                        slots.push((t, tset, check));
                        continue;
                    }
                    // Boxed elements: components by application (the
                    // interpreter checks that the element is a tuple of
                    // the binder's length).
                    let set = self.hoist_bound_set(to_val(raw), Ty::Val, is_last, &mut guards);
                    let t = self.temp(Ty::Val);
                    for (i, l) in ls.iter().enumerate() {
                        env2 = env2.bind(*l, LBind::Ir(tuple_component(temp_ref(Ty::Val, t), i)));
                    }
                    let len = Expr::new(Ty::Val, ExprKind::ValOp { op: B::Len, args: vec![temp_ref(Ty::Val, t)] });
                    slots.push((t, set, Some(eq(len, val_lit(Value::Int(ls.len() as i64))))));
                }
            }
        }
        // First slot fastest = innermost loop; upfront domain checks run
        // outside all loops in binding order.
        let wrap = move |inner: Stmt| {
            let looped = slots.into_iter().fold(inner, |s, (t, set, check)| Stmt::ForEach {
                bind: t,
                set,
                // A quantifier's bound domain is TLC's normalized enumeration,
                // not a streamed assignment: `-maxSetSize` applies where TLC
                // materializes it (`x' \in S` stays default-order streaming).
                iter: IterMode::Bound,
                body: Box::new(binders::checked_stmt(check, s)),
            });
            let guarded = if guards.earlier_guards.is_empty() {
                looped
            } else {
                let empty_branch = match guards.last_probe {
                    Some((temp, value)) => Stmt::Let { temp, value, body: Box::new(Stmt::Stop) },
                    None => Stmt::Stop,
                };
                if_stmt(and(guards.earlier_guards), looped, empty_branch)
            };
            guards.upfront.into_iter().rev().fold(guarded, |body, (temp, value)| Stmt::Let { temp, value, body: Box::new(body) })
        };
        Ok((env2, Box::new(wrap)))
    }

    /// Bind operator parameters: operator arguments as operators, the
    /// others by name (TLC passes arguments lazily in actions).
    pub(super) fn bind_params(&mut self, params: &[LocalId], args: &[hir::Expr], env: &LEnv, base: LEnv) -> LResult<LEnv> {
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
    fn bind_params_for_body(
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
                    && super::expr::local_uses(&self.ip.prog, body, *p) >= 2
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
            walk_strict_stmt(body, !st.init, &eligible, &mut strict_order);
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

    /// The operator passed as argument `e`.
    pub(super) fn op_arg(&self, e: &hir::Expr, env: &LEnv) -> LResult<LOp> {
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
fn walk_strict_stmt(e: &hir::Expr, vars_defined: bool, eligible: &[(LocalId, usize)], out: &mut Vec<usize>) {
    match &*e.kind {
        H::And(es) if !es.is_empty() => walk_strict_stmt(&es[0], vars_defined, eligible, out),
        H::If { cond, .. } => {
            let _ = walk_strict_expr(cond, vars_defined, eligible, out);
        }
        H::Case { arms, .. } if !arms.is_empty() => {
            let _ = walk_strict_expr(&arms[0].0, vars_defined, eligible, out);
        }
        H::Builtin { op: B::Implies, args } if !args.is_empty() => {
            let _ = walk_strict_expr(&args[0], vars_defined, eligible, out);
        }
        H::Builtin { op: B::Eq | B::In | B::SubsetEq, args } if args.len() == 2 => {
            let primed_var = vars_defined
                && matches!(&*args[0].kind, H::Builtin { op: B::Prime, args: p } if matches!(p.first().map(|x| &*x.kind), Some(H::Var(_))));
            if primed_var {
                let _ = walk_strict_expr(&args[1], vars_defined, eligible, out);
            } else {
                let _ = walk_strict_expr(e, vars_defined, eligible, out);
            }
        }
        H::Quant { bounds, .. } if !bounds.is_empty() => {
            let _ = walk_strict_expr(&bounds[0].set, vars_defined, eligible, out);
        }
        H::Builtin { op, .. } if op.is_strict_value_op() || matches!(op, B::Not | B::Neq) => {
            let _ = walk_strict_expr(e, vars_defined, eligible, out);
        }
        _ => {}
    }
}

/// Walk the strict left-to-right evaluation prefix of value expression `e`.
/// Returns `true` only when `e` is guaranteed to finish without failing before
/// subsequent sibling operands (or is itself an eligible parameter hoisted here
/// in exact evaluation order).
fn walk_strict_expr(e: &hir::Expr, vars_defined: bool, eligible: &[(LocalId, usize)], out: &mut Vec<usize>) -> bool {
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
        H::And(es) | H::Or(es) if !es.is_empty() => {
            let _ = walk_strict_expr(&es[0], vars_defined, eligible, out);
            false
        }
        H::If { cond, .. } => {
            let _ = walk_strict_expr(cond, vars_defined, eligible, out);
            false
        }
        H::Case { arms, .. } if !arms.is_empty() => {
            let _ = walk_strict_expr(&arms[0].0, vars_defined, eligible, out);
            false
        }
        H::Builtin { op: B::Implies, args } if !args.is_empty() => {
            let _ = walk_strict_expr(&args[0], vars_defined, eligible, out);
            false
        }
        H::Builtin { op, args } if op.is_strict_value_op() || matches!(op, B::Not | B::Eq | B::Neq) => {
            for a in args {
                if !walk_strict_expr(a, vars_defined, eligible, out) {
                    return false;
                }
            }
            false
        }
        H::Field { record, .. } => {
            let _ = walk_strict_expr(record, vars_defined, eligible, out);
            false
        }
        H::FnApp { func, args } => {
            if walk_strict_expr(func, vars_defined, eligible, out) {
                for a in args {
                    if !walk_strict_expr(a, vars_defined, eligible, out) {
                        return false;
                    }
                }
            }
            false
        }
        H::Tuple(es) | H::SetEnum(es) => {
            for x in es {
                if !walk_strict_expr(x, vars_defined, eligible, out) {
                    return false;
                }
            }
            false
        }
        H::Record(fs) => {
            for (_, v) in fs {
                if !walk_strict_expr(v, vars_defined, eligible, out) {
                    return false;
                }
            }
            false
        }
        H::Quant { bounds, .. } | H::SetMap { bounds, .. } | H::FnConstruct { bounds, .. } if !bounds.is_empty() => {
            let _ = walk_strict_expr(&bounds[0].set, vars_defined, eligible, out);
            false
        }
        H::SetFilter { bound, .. } => {
            let _ = walk_strict_expr(&bound.set, vars_defined, eligible, out);
            false
        }
        H::Choose { set: Some(set), .. } => {
            let _ = walk_strict_expr(set, vars_defined, eligible, out);
            false
        }
        _ => false,
    }
}

/// Bind the bound variables of a function constructor to argument `arg`
/// (a tuple of the components when there are several).
fn bind_fn_arg(bounds: &[hir::Bound], arg: Expr, env: &LEnv) -> LEnv {
    let n: usize = bounds
        .iter()
        .map(|b| match &b.vars {
            BoundVars::Many(ls) => ls.len(),
            BoundVars::Tuple(_) => 1,
        })
        .sum();
    let component = |i: usize| if n == 1 { arg.clone() } else { tuple_component(arg.clone(), i) };
    let mut out = env.clone();
    let mut i = 0;
    for b in bounds {
        match &b.vars {
            BoundVars::Many(ls) => {
                for l in ls {
                    out = out.bind(*l, LBind::Ir(component(i)));
                    i += 1;
                }
            }
            BoundVars::Tuple(ls) => {
                let x = component(i);
                i += 1;
                for (j, l) in ls.iter().enumerate() {
                    out = out.bind(*l, LBind::Ir(tuple_component(x.clone(), j)));
                }
            }
        }
    }
    out
}

/// Bind the components of tuple `x` to the locals of a tuple binder.
fn destructure(ls: &[LocalId], x: &Value) -> LResult<Vec<(LocalId, Value)>> {
    let Value::Tuple(parts) = x else {
        return unsupported("tuple binder over non-tuple");
    };
    if parts.len() != ls.len() {
        return unsupported("tuple binder length mismatch");
    }
    Ok(ls.iter().copied().zip(parts.iter().cloned()).collect())
}

/// Component `i` (0-based) of a boxed tuple.
fn tuple_component(t: Expr, i: usize) -> Expr {
    Expr::new(Ty::Val, ExprKind::Apply(t, val_lit(Value::Int(i as i64 + 1))))
}

/// Whether a path-count expression is eligible for eager path counting:
/// - rejects `Fold { product: true, .. }` (branching `\A`, whether direct or
///   behind an expanded operator), because `Fold` nests binders with the last
///   binder varying fastest whereas action enumeration varies the first binder
///   fastest (and `go_forall` handles branching `\A` via `Repeat`/unrolling),
/// - requires typed sources for `Fold`/`Exists`/`Forall` so eager path
///   counting never introduces boxed iterations that C/JIT would reject or
///   that cannot preserve lazy-union multiplicity.
fn native_path_count(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Fold { product: true, .. } => return false,
        ExprKind::Fold { set, .. } | ExprKind::IterFold { set, .. } | ExprKind::Exists { set, .. } | ExprKind::Forall { set, .. }
            if !set.is_typed_source() =>
        {
            return false;
        }
        _ => {}
    }
    let mut ok = true;
    e.for_each_child(&mut |c| ok = ok && native_path_count(c));
    ok
}

/// Whether a pending conjunct can observe or change ambient evaluation state.
/// Dropping a binder multiplies the pending conjuncts' evaluations, so an
/// effectful continuation forbids the elision.
pub(super) fn cont_volatile(lw: &Lowerer<'_>, k: &Cont) -> bool {
    match &k.0 {
        None => false,
        Some(node) => {
            let here = match &node.0 {
                Item::Expr(e, env) | Item::MustChange(e, env) => lw.hir_volatile(e, env, 0),
                Item::Count(_) => false,
            };
            here || cont_volatile(lw, &node.1)
        }
    }
}

/// Whether `e` references temporary `temp`.
pub(super) fn expr_uses_temp(e: &Expr, temp: Temp) -> bool {
    if matches!(&*e.kind, ExprKind::Temp(t) if *t == temp) {
        return true;
    }
    let mut found = false;
    e.for_each_child(&mut |c| {
        if !found && expr_uses_temp(c, temp) {
            found = true;
        }
    });
    found
}

/// Whether `s` references temporary `temp` anywhere in its expressions or sub-statements.
fn stmt_uses_temp(s: &Stmt, temp: Temp) -> bool {
    if s.expr().is_some_and(|e| expr_uses_temp(e, temp)) {
        return true;
    }
    let mut found = false;
    s.for_each_sub_stmt(&mut |b| {
        if !found && stmt_uses_temp(b, temp) {
            found = true;
        }
    });
    found
}

/// Whether `e` reads any next-state variable (`ExprKind::NextVar`).
fn expr_has_next_var(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::NextVar(_)) {
        return true;
    }
    let mut found = false;
    e.for_each_child(&mut |c| {
        if !found && expr_has_next_var(c) {
            found = true;
        }
    });
    found
}

/// Sink a pure, state-level `LET` binding (`let_cacheable`: deterministic,
/// side-effect-free, no next-state references) past leading guards, independent
/// `Let`/`Assign` nodes, and into a single using branch of `Branches`.
///
/// Matches TLC's lazy `LET` evaluation order: a binding like `LET t == m.to IN
/// m.kind = "prep" /\ phase[t] = "serving"` is not evaluated until after
/// `m.kind = "prep"` passes, avoiding spurious `TLX_ERR` interpreter fallbacks
/// on union arms that lack `.to` and skipping unused work on rejected guards.
fn sink_stmt_let(temp: Temp, value: Expr, body: Stmt) -> Stmt {
    match body {
        Stmt::Stop => Stmt::Stop,
        Stmt::Emit => Stmt::Emit,
        Stmt::Guard { cond, then } if !expr_uses_temp(&cond, temp) => {
            Stmt::Guard { cond, then: Box::new(sink_stmt_let(temp, value, *then)) }
        }
        Stmt::Let { temp: t2, value: v2, body: inner } if t2 != temp && !expr_uses_temp(&v2, temp) && !expr_uses_temp(&value, t2) => {
            Stmt::Let { temp: t2, value: v2, body: Box::new(sink_stmt_let(temp, value, *inner)) }
        }
        Stmt::Assign { var, value: aval, body: inner } if !expr_uses_temp(&aval, temp) && !expr_has_next_var(&value) => {
            Stmt::Assign { var, value: aval, body: Box::new(sink_stmt_let(temp, value, *inner)) }
        }
        Stmt::Branches(mut branches) => {
            let mut using: Option<usize> = None;
            let mut count = 0usize;
            for (i, b) in branches.iter().enumerate() {
                if stmt_uses_temp(b, temp) {
                    using = Some(i);
                    count += 1;
                    if count > 1 {
                        break;
                    }
                }
            }
            if count == 0 {
                Stmt::Branches(branches)
            } else if count == 1 {
                let idx = using.unwrap();
                let arm = std::mem::replace(&mut branches[idx], Stmt::Stop);
                branches[idx] = sink_stmt_let(temp, value, arm);
                Stmt::Branches(branches)
            } else {
                Stmt::Let { temp, value, body: Box::new(Stmt::Branches(branches)) }
            }
        }
        other => Stmt::Let { temp, value, body: Box::new(other) },
    }
}

//! The binders of the next-state relation: `\E`, `\A`, `IF/THEN/ELSE`,
//! `CASE`, `LET` and a lazily represented function applied (moved out of
//! `enumerate.rs`). An existential enumerates its body once per binding of
//! its variables; a universal is expanded into a conjunction over them.

use super::*;

use tlx_value::{ops, LazySet};

use crate::eval::{BoundElems, Elems};
use crate::exists_subset;

impl<'a> Enumerator<'a> {
    /// `\E x \in S : P`: enumerate `P` once per binding of `x`.
    pub(super) fn exists(&mut self, bounds: &[Bound], body: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let ip: &'a Arc<Interp> = self.ip;
        // Default mode: an unused leading binder only multiplies identical
        // body evaluations (`c1cs`'s `sndr \in Proc`). The body, the pending
        // conjuncts and every binder domain must be effect-free (each binding
        // would otherwise run its effects again), and all domains are
        // validated first, in binding order, exactly as `binding_slots` does
        // before the product's emptiness is decided.
        if !self.random
            && !self.enabled
            && !ip.compatibility()
            && !has_effects(ip, body, env, 0)
            && !cont_has_effects(ip, k)
            && !bounds.iter().any(|b| domain_has_effects(ip, b, env))
        {
            let mut n = 0;
            while n < bounds.len() {
                let BoundVars::Many(ls) = &bounds[n].vars else { break };
                let [l] = ls.as_slice() else { break };
                if expr_uses(&ip.prog, body, *l) || bounds[n + 1..].iter().any(|later| expr_uses(&ip.prog, &later.set, *l)) {
                    break;
                }
                n += 1;
            }
            // Only domains statically known to be materialized finite sets
            // are elided: a streamed or lazily materialized domain cannot be
            // fully validated cheaply, so the binder is retained and the
            // normal path enumerates it (both tiers decide the same way).
            if n > 0 && !bounds[..n].iter().all(|b| ip.bound_is_static_finite(&b.set)) {
                return self.exists_bounds(bounds, body, env, k);
            }
            if n > 0 {
                // Evaluate every domain in order (a later domain's error is
                // observable even when an earlier one is empty); streams are
                // probed only for their first element, which validates the
                // set and detects emptiness in O(base). Only a streamed
                // *dropped* slot vetoes elision: a streamed retained suffix is
                // traversed normally by `exists_bounds`.
                let (slots, any_empty, _) = ip.binding_slots(bounds, env, &self.cx())?;
                if any_empty {
                    return Ok(true);
                }
                let dropped_slots: usize = bounds[..n]
                    .iter()
                    .map(|b| match &b.vars {
                        BoundVars::Many(ls) => ls.len(),
                        BoundVars::Tuple(_) => 1,
                    })
                    .sum();
                let dropped_stream = slots[..dropped_slots].iter().any(|(_, _, elems)| matches!(elems, BoundElems::Stream(_)));
                if dropped_stream {
                    return self.exists_bounds(bounds, body, env, k);
                }
                let rest = &bounds[n..];
                if rest.is_empty() {
                    return self.go(body, env, k);
                }
                return self.exists_bounds(rest, body, env, k);
            }
        }
        self.exists_bounds(bounds, body, env, k)
    }

    /// The binders of an existential (the fast single-binder path, or the
    /// generic product enumeration).
    fn exists_bounds(&mut self, bounds: &[Bound], body: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let ip: &'a Arc<Interp> = self.ip;
        // One variable over one set: its elements are evaluated
        // first, then the binding is updated in place
        // (`for_each_binding`'s common case).
        if let ([Bound { vars, set }], false) = (bounds, self.random) {
            if let BoundVars::Many(ls) = vars {
                if let [l] = ls.as_slice() {
                    let stream = match ip.bound_elems(set, env, &self.cx())? {
                        BoundElems::Elems(mut elems) => {
                            let filtered = if self.ip.is_reference_eval() { None } else { self.leading_test_filter(*l, &elems, body, env) };
                            return match filtered {
                                Some(kept) => self.exists_elems(*l, &mut kept.into_iter(), body, env, k),
                                None => self.exists_elems(*l, &mut elems, body, env, k),
                            };
                        }
                        // The domain cannot be materialized: stream it
                        // (`for_each_enumerated`; see `BoundElems`) and stop
                        // when the continuation does.
                        BoundElems::Stream(v) => v,
                    };
                    // `\E E \in SUBSET B : body`: prune the powerset with the
                    // body's leading pure subset constraints before evaluating
                    // it (see `exists_subset::ExistsSubsetPlan`). A small
                    // powerset is materialized above (bounded by the
                    // `-maxSetSize` cache cap), so only the streamed case is
                    // pruned.
                    if !ip.is_reference_eval() && is_subset_bound(set) {
                        if let Value::LazySet(lazy) = &stream {
                            if matches!(&**lazy, LazySet::Subset(_)) {
                                if let Some(plan) = exists_subset::ExistsSubsetPlan::compile(ip, vars, body, env) {
                                    let mut visitor = ExistsSubsetVisitor { en: self, var: *l, body, env, k, plan: &plan, err: None };
                                    let done = ops::for_each_enumerated_subsets(&stream, &mut visitor)?;
                                    return match visitor.err {
                                        Some(e) => Err(e),
                                        None => Ok(done),
                                    };
                                }
                            }
                        }
                    }
                    return self.exists_stream(*l, &stream, body, env, k);
                }
            }
        }
        // The body is enumerated while the bindings are: evaluate the
        // bounds over a snapshot of the target state.
        let s1 = self.s1.clone();
        let cache = self.cache.clone();
        let cx = ctx_over(self.s0, self.level, &s1, &cache);
        if self.random {
            let mut envs = Vec::new();
            ip.for_each_binding(bounds, env, &cx, &mut |env2| {
                envs.push(env2.clone());
                Ok(true)
            })?;
            return self.try_randomly(envs, |en, env2| en.go(body, &env2, k));
        }
        let mut go_on = true;
        ip.for_each_binding(bounds, env, &cx, &mut |env2| {
            go_on = self.go(body, env2, k)?;
            Ok(go_on)
        })?;
        Ok(go_on)
    }

    /// Enumerate `body` for each element of a materialized domain, reusing the
    /// binding's environment frame.
    fn exists_elems(&mut self, l: LocalId, elems: &mut impl Iterator<Item = Value>, body: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let Some(first) = elems.next() else {
            return Ok(true);
        };
        let mut env2 = env.bind_val(l, first);
        loop {
            if !self.go(body, &env2, k)? {
                return Ok(false);
            }
            let Some(x) = elems.next() else {
                return Ok(true);
            };
            if let Err(x) = env2.rebind_head(x) {
                env2 = env.bind_val(l, x);
            }
        }
    }

    /// Filter a materialized domain by the body's leading pure test when it
    /// is effect-free and succeeds on every element: elements it rejects
    /// would short-circuit the body at its first conjunct, so they can be
    /// skipped without changing a successor or an error. `None` keeps the
    /// plain enumeration.
    fn leading_test_filter(&self, l: LocalId, elems: &Elems, body: &Expr, env: &Env) -> Option<Vec<Value>> {
        let first = match &*body.kind {
            ExprKind::And(es) => es.first()?,
            _ => body,
        };
        if !self.is_pure_test(first, env, 0) || has_effects(self.ip, first, env, 0) {
            return None;
        }
        if elems.len() > MAX_DOMAIN_FILTER {
            return None;
        }
        let mut kept = Vec::with_capacity(elems.len());
        for i in 0..elems.len() {
            let v = elems.get(i);
            let env2 = env.bind_val(l, v.clone());
            if self.eval_bool(first, &env2).ok()? {
                kept.push(v);
            }
        }
        Some(kept)
    }

    /// Enumerate `body` over a streamed domain, propagating the first error
    /// and stopping when the continuation does.
    fn exists_stream(&mut self, l: LocalId, v: &Value, body: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let mut go_on = true;
        let mut err = None;
        ops::for_each_enumerated(v, &mut |x| match self.go(body, &env.bind_val(l, x), k) {
            Ok(cont) => {
                go_on = cont;
                Ok(cont)
            }
            Err(e) => {
                err = Some(e);
                Ok(false)
            }
        })?;
        match err {
            Some(e) => Err(e),
            None => Ok(go_on),
        }
    }

    /// `\A x \in S : P`: expanded into a conjunction over the bindings, or
    /// evaluated directly as a predicate when `body` can neither assign an
    /// unassigned variable nor branch (matching `Lowerer::go_forall` so
    /// streamed `SUBSET`/`kSubset` bounds short-circuit without materializing
    /// all bindings into a `Vec`).
    pub(super) fn forall(&mut self, e: &Expr, bounds: &[Bound], body: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        if self.is_pure_test(body, env, 0) {
            return self.test(e, env, k);
        }
        let ip: &'a Arc<Interp> = self.ip;
        // Expanded into a conjunction over the elements.
        let mut envs = Vec::new();
        ip.for_each_binding(bounds, env, &self.cx(), &mut |env2| {
            envs.push(env2.clone());
            Ok(true)
        })?;
        let k2 = Cont::push(Seg::Forall(body, &envs), k);
        self.cont(&k2)
    }

    /// Whether enumerating `e` in `env` can neither assign an unassigned
    /// variable nor branch into multiple paths (so `self.go(e, env, k)` is
    /// equivalent to `self.test(e, env, k)`).
    pub(super) fn is_pure_test(&self, e: &Expr, env: &Env, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        match &*e.kind {
            ExprKind::And(es) => es.iter().all(|c| self.is_pure_test(c, env, depth)),
            ExprKind::Or(_) | ExprKind::Quant { kind: QuantKind::Exists, .. } => false,
            ExprKind::Quant { kind: QuantKind::Forall, body, .. } => self.is_pure_test(body, env, depth),
            ExprKind::If { then, els, .. } => self.is_pure_test(then, env, depth) && self.is_pure_test(els, env, depth),
            ExprKind::Case { .. } if self.random => false,
            ExprKind::Case { arms, other } => {
                arms.iter().all(|(_, v)| self.is_pure_test(v, env, depth))
                    && other.as_ref().is_none_or(|o| self.is_pure_test(o, env, depth))
            }
            ExprKind::Let { body, .. } => self.is_pure_test(body, env, depth),
            ExprKind::Builtin { op: B::Implies, args } => self.is_pure_test(&args[1], env, depth),
            ExprKind::Builtin { op: B::Eq | B::In | B::SubsetEq, args } => !self.lhs_may_assign(&args[0], env, depth),
            ExprKind::Builtin { op: B::Unchanged | B::Compose, .. } | ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. }
                if !self.init() =>
            {
                false
            }
            ExprKind::FnApp { func, .. } => !self.may_be_lambda(func, env, depth),
            ExprKind::Apply { op: OpRef::Const(_) | OpRef::Param(_), .. } => false,
            ExprKind::Apply { op: OpRef::Builtin(b), .. } => {
                !matches!(b, B::Eq | B::In | B::SubsetEq | B::Implies | B::Unchanged | B::Compose)
            }
            ExprKind::Apply { op: OpRef::Def(d), args } => {
                let d = self.ip.redirect_def(*d);
                let def = &self.ip.prog.defs[d.idx()];
                let expand = self.ip.def_defer_errors[d.idx()] || self.ip.def_by_name[d.idx()];
                match &def.kind {
                    DefKind::Op(body)
                        if expand && def.builtin.is_none() && !self.ip.def_value.contains_key(&d) && !self.ip.def_const[d.idx()] =>
                    {
                        if args.iter().any(|a| !self.arg_is_value_only(a, env, depth + 1)) {
                            return false;
                        }
                        self.is_pure_test(body, &self.ip.def_env(d, env), depth + 1)
                    }
                    _ => true,
                }
            }
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(b) => match b.by_name(&self.ip.prog) {
                    Some((a, aenv)) => self.is_pure_test(a, aenv, depth + 1),
                    None => true,
                },
                None => true,
            },
            _ => true,
        }
    }

    /// Whether a call-by-name argument `a` can neither assign/branch in
    /// statement position, act as an assignment target on the LHS of
    /// `=`/`\in`/`\subseteq`, nor expand as a syntactic lambda in `fn_app`.
    fn arg_is_value_only(&self, a: &Expr, env: &Env, depth: usize) -> bool {
        !self.lhs_may_assign(a, env, depth) && !self.may_be_lambda(a, env, depth) && self.is_pure_test(a, env, depth)
    }

    /// Conservative check matching `Enumerator::lambda_of`: whether `f` could
    /// expand as a lazily represented function in `Enumerator::fn_app`.
    fn may_be_lambda(&self, f: &Expr, env: &Env, depth: usize) -> bool {
        if depth > 8 {
            return true;
        }
        match &*f.kind {
            ExprKind::FnConstruct { .. } => true,
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(b) => b.by_name(&self.ip.prog).is_some_and(|(a, aenv)| self.may_be_lambda(a, aenv, depth + 1)),
                None => false,
            },
            ExprKind::Apply { op: OpRef::Def(_), args } if args.is_empty() => self.lambda_of(f, env).is_some(),
            ExprKind::Apply { op: OpRef::Const(_) | OpRef::Param(_), args } if args.is_empty() => true,
            _ => false,
        }
    }

    /// Conservative check matching `Enumerator::target` / `unassigned_target`.
    fn lhs_may_assign(&self, lhs: &Expr, env: &Env, depth: usize) -> bool {
        if depth > 8 {
            return true;
        }
        if self.init() {
            return self.may_be_var(lhs, env, depth);
        }
        match &*lhs.kind {
            ExprKind::Builtin { op: B::Prime, args } => self.may_be_var(&args[0], env, depth),
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(b) => b.by_name(&self.ip.prog).is_some_and(|(a, aenv)| self.lhs_may_assign(a, aenv, depth + 1)),
                None => false,
            },
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => match self.ip.plain_op_body(*d) {
                Some((_, body)) => self.lhs_may_assign(body, env, depth + 1),
                None => false,
            },
            ExprKind::Apply { op: OpRef::Const(_) | OpRef::Param(_), args } if args.is_empty() => true,
            ExprKind::Let { body, .. } => self.lhs_may_assign(body, env, depth),
            _ => false,
        }
    }

    /// Conservative check matching `Enumerator::var_of` for unassigned vars.
    fn may_be_var(&self, e: &Expr, env: &Env, depth: usize) -> bool {
        if depth > 8 {
            return true;
        }
        match &*e.kind {
            ExprKind::Var(v) => self.s1[v.idx()].is_none(),
            ExprKind::InstVar { slot, .. } => {
                let v = self.ip.inst_var(*slot);
                v.idx() < self.s1.len() && self.s1[v.idx()].is_none()
            }
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(b) => b.by_name(&self.ip.prog).is_some_and(|(a, aenv)| self.may_be_var(a, aenv, depth + 1)),
                // Inside a stepped-into operator body (`depth > 0`), an unbound
                // formal parameter might receive a state variable (e.g.
                // `Assign(v) == v' = 1`). At `depth == 0`, an unbound local is
                // a quantifier value variable, never a state variable.
                None => depth > 0,
            },
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => match self.ip.plain_op_body(*d) {
                Some((_, body)) => self.may_be_var(body, env, depth + 1),
                None => false,
            },
            ExprKind::Apply { op: OpRef::Const(_) | OpRef::Param(_), args } if args.is_empty() => true,
            ExprKind::Let { body, .. } => self.may_be_var(body, env, depth),
            _ => false,
        }
    }

    /// `IF c THEN t ELSE e`: enumerate the branch `c` picks.
    pub(super) fn conditional(&mut self, cond: &Expr, then: &Expr, els: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        if self.eval_bool(cond, env)? {
            self.go(then, env, k)
        } else {
            self.go(els, env, k)
        }
    }

    /// `CASE`: enumerate the value of the first arm whose guard holds.
    pub(super) fn case_expr(&mut self, arms: &[(Expr, Expr)], other: &Option<Expr>, env: &Env, k: &Cont) -> EResult<bool> {
        for (g, v) in arms {
            if self.eval_bool(g, env)? {
                return self.go(v, env, k);
            }
        }
        match other {
            Some(o) => self.go(o, env, k),
            None => Err(EvalError::new("Attempted to evaluate a CASE with no conditions true.")),
        }
    }

    /// `LET d IN e`: enumerate `e` in the extended environment.
    pub(super) fn let_expr(&mut self, defs: &[DefId], body: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let (env2, _frame) = self.ip.let_env(defs, env);
        self.go(body, &env2, k)
    }

    /// `f[a]` for a lazily represented `f`: expand its body with its
    /// arguments bound.
    pub(super) fn fn_app(&mut self, func: &Expr, args: &[Expr], e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let ip: &'a Arc<Interp> = self.ip;
        // TLC expands the body of a lazily represented function
        // (FcnLambdaValue: `[x \in S |-> e]` or a recursive function
        // definition) applied in an action (Tool.java getNextStates).
        let Some((bounds, body, fenv)) = self.lambda_of(func, env) else {
            return self.test(e, env, k);
        };
        let arg = ip.eval_args(args, env, &self.cx())?;
        let env2 = ip.bind_fn_args(&bounds, &arg, &fenv)?;
        self.go(&body, &env2, k)
    }
}

/// Streams the pruned powerset of a `\E E \in SUBSET B : body` binder into
/// the body enumeration. When the plan cannot apply at runtime (a probe fails
/// or the base is too large), `ops::for_each_enumerated_subsets` falls back to
/// visiting every subset through `elem`, unchanged.
struct ExistsSubsetVisitor<'a, 'b, 'c, 'd> {
    en: &'b mut Enumerator<'a>,
    var: LocalId,
    body: &'c Expr,
    env: &'c Env,
    k: &'c Cont<'c>,
    plan: &'d exists_subset::ExistsSubsetPlan,
    err: Option<EvalError>,
}

impl ExistsSubsetVisitor<'_, '_, '_, '_> {
    fn visit(&mut self, subset: Value) -> tlx_value::Result<bool> {
        match self.en.go(self.body, &self.env.bind_val(self.var, subset), self.k) {
            Ok(go_on) => Ok(go_on),
            Err(e) => {
                self.err = Some(e);
                Ok(false)
            }
        }
    }
}

impl ops::SubsetVisitor for ExistsSubsetVisitor<'_, '_, '_, '_> {
    fn elem(&mut self, v: Value) -> tlx_value::Result<bool> {
        self.visit(v)
    }

    fn subsets(&mut self, base: &ops::SubsetBase<'_>) -> tlx_value::Result<Option<bool>> {
        let narrowed = {
            let cx = self.en.cx();
            self.plan.narrow(self.en.ip, &cx, base)?
        };
        let Some(narrowed) = narrowed else { return Ok(None) };
        if narrowed.is_empty() {
            return Ok(Some(true));
        }
        let done = ops::for_each_constrained_subset(
            base,
            &narrowed.required,
            &narrowed.optional,
            narrowed.min_card,
            narrowed.max_card,
            &mut |subset| self.visit(subset),
        )?;
        Ok(Some(done))
    }
}

/// Whether `set` is syntactically `SUBSET S`, whose bound the executable plan
/// can prune (`SUBSET` is a keyword, so no definition override hides it).
fn is_subset_bound(set: &Expr) -> bool {
    matches!(&*set.kind, ExprKind::Builtin { op: B::Subset, args } | ExprKind::Apply { op: OpRef::Builtin(B::Subset), args } if args.len() == 1)
}

/// The largest materialized binder domain whose leading test is evaluated to
/// filter it (`c1cs`'s message set is 16 elements).
const MAX_DOMAIN_FILTER: usize = 65536;

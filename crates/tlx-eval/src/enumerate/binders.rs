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
            && !ip.bypass_fast_paths()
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
                        BoundElems::Elems(elems) => {
                            let filtered = if self.ip.bypass_fast_paths() { None } else { self.leading_test_filter(*l, &elems, body, env) };
                            return match filtered {
                                Some(kept) => Interp::for_each_rebound_elems(*l, kept.into_iter(), env, |env2| self.go(body, env2, k)),
                                None => Interp::for_each_rebound_elems(*l, elems, env, |env2| self.go(body, env2, k)),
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
                    if exists_subset::is_subset_bound(set) {
                        if let Value::LazySet(lazy) = &stream {
                            if matches!(&**lazy, LazySet::Subset(_)) {
                                if let Some(plan) = exists_subset::plan_for(ip, vars, body, env) {
                                    let s1 = self.s1.clone();
                                    let cache = self.cache.clone();
                                    let cx = ctx_over(self.origin, &s1, &cache, self.frame_id);
                                    return stream_pruned_subsets(ip, &cx, &stream, &plan, &mut |subset| {
                                        self.go(body, &env.bind_val(*l, subset), k)
                                    });
                                }
                            }
                        }
                    }
                    return Interp::for_each_rebound_stream(*l, &stream, env, |env2| self.go(body, env2, k));
                }
            }
        }
        // The body is enumerated while the bindings are: evaluate the
        // bounds over a snapshot of the target state.
        let s1 = self.s1.clone();
        let cache = self.cache.clone();
        let cx = ctx_over(self.origin, &s1, &cache, self.frame_id);
        if self.random {
            let mut envs = Vec::new();
            ip.for_each_binding(bounds, env, &cx, &mut |env2| {
                envs.push(env2.clone());
                Ok(true)
            })?;
            return self.try_randomly(envs, |en, env2| en.go(body, &env2, k));
        }
        let mut go_on = true;
        if !ip.bypass_fast_paths() && bounds.iter().any(|b| exists_subset::is_subset_bound(&b.set)) {
            let prune = |l: LocalId,
                         v: &Value,
                         rest: &[(&BoundVars, Option<LocalId>, BoundElems)],
                         cur_env: &Env,
                         step: &mut dyn FnMut(Value) -> EResult<bool>|
             -> Option<EResult<bool>> {
                if !matches!(v, Value::LazySet(z) if matches!(&**z, LazySet::Subset(_)))
                    || !rest.iter().all(|(_, inner_l, _)| inner_l.is_some())
                {
                    return None;
                }
                let inner_locals: Vec<LocalId> = rest.iter().filter_map(|(_, inner_l, _)| *inner_l).collect();
                let plan = exists_subset::plan_for_local(ip, l, body, cur_env, &inner_locals)?;
                Some(stream_pruned_subsets(ip, &cx, v, &plan, step))
            };
            ip.for_each_binding_with(bounds, env, &cx, &prune, &mut |env2| {
                go_on = self.go(body, env2, k)?;
                Ok(go_on)
            })?;
        } else {
            ip.for_each_binding(bounds, env, &cx, &mut |env2| {
                go_on = self.go(body, env2, k)?;
                Ok(go_on)
            })?;
        }
        Ok(go_on)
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
        let (env2, _frame) = {
            let cx = self.cx();
            self.ip.let_env(defs, env, &cx)
        };
        self.go(body, &env2, k)
    }

    /// `f[a]` for a lazily represented `f`: validate domains, evaluate args,
    /// check domain membership and tuple-destructuring arity, and expand `body`.
    pub(super) fn fn_app(&mut self, func: &Expr, args: &[Expr], e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let ip: &'a Arc<Interp> = self.ip;
        // TLC expands the body of a lazily represented function
        // (FcnLambdaValue: `[x \in S |-> e]` or a recursive function
        // definition) applied in an action (Tool.java getNextStates).
        let Some((bounds, body, fenv)) = self.lambda_of(func, env) else {
            return self.test(e, env, k);
        };
        let _depth = crate::depth::Guard::enter(e.span)?;
        let env2 = ip.check_and_bind_fn_args(&bounds, args, &fenv, env, &self.cx())?;
        self.go(&body, &env2, k)
    }
}

/// Streams the pruned powerset of a `\E E \in SUBSET B : body` binder into
/// `visit_fn`. When the plan cannot apply at runtime (a probe fails or the
/// base is too large), `ops::for_each_enumerated_subsets` falls back to
/// visiting every subset through `elem`, unchanged.
fn stream_pruned_subsets(
    ip: &Arc<Interp>,
    cx: &Ctx<'_>,
    stream: &Value,
    plan: &exists_subset::ExistsSubsetPlan,
    visit_fn: &mut dyn FnMut(Value) -> EResult<bool>,
) -> EResult<bool> {
    struct Visitor<'a, 'b> {
        ip: &'a Arc<Interp>,
        cx: &'b Ctx<'b>,
        plan: &'b exists_subset::ExistsSubsetPlan,
        err: Option<EvalError>,
        visit_fn: &'b mut dyn FnMut(Value) -> EResult<bool>,
    }

    impl Visitor<'_, '_> {
        fn visit(&mut self, subset: Value) -> tlx_value::Result<bool> {
            match (self.visit_fn)(subset) {
                Ok(go_on) => Ok(go_on),
                Err(e) => {
                    self.err = Some(e);
                    Ok(false)
                }
            }
        }
    }

    impl ops::SubsetVisitor for Visitor<'_, '_> {
        fn elem(&mut self, v: Value) -> tlx_value::Result<bool> {
            self.visit(v)
        }

        fn subsets(&mut self, base: &ops::SubsetBase<'_>) -> tlx_value::Result<Option<bool>> {
            let Some(narrowed) = self.plan.narrow(self.ip, self.cx, base)? else { return Ok(None) };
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

    let mut visitor = Visitor { ip, cx, plan, err: None, visit_fn };
    let done = ops::for_each_enumerated_subsets(stream, &mut visitor)?;
    match visitor.err {
        Some(e) => Err(e),
        None => Ok(done),
    }
}

/// Diagnostic (CODE-19 test seam): whether the single-binder existential path
/// would apply `leading_test_filter` for `\E l \in set : body` on `s0` at
/// `level`. Uses the exact enumerator gate and filter predicate.
pub(crate) fn would_leading_test_filter(ip: &Arc<Interp>, s0: &[Value], level: u32, bound: &Bound, body: &Expr, env: &Env) -> bool {
    if ip.bypass_fast_paths() {
        return false;
    }
    let BoundVars::Many(ls) = &bound.vars else { return false };
    let [l] = ls.as_slice() else { return false };
    let mut noop = |_: &[Option<Value>]| Ok(true);
    let en = Enumerator::new(ip, Some(StateOrigin::full(s0, level)), &mut noop);
    let Ok(BoundElems::Elems(elems)) = ip.bound_elems(&bound.set, env, &en.cx()) else {
        return false;
    };
    en.leading_test_filter(*l, &elems, body, env).is_some()
}

/// The largest materialized binder domain whose leading test is evaluated to
/// filter it (`c1cs`'s message set is 16 elements).
const MAX_DOMAIN_FILTER: usize = 65536;

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_value::Value;

    use crate::interp::Interp;
    use crate::InterpModel;

    fn load_model(body: &str, cfg: &str, paranoid: bool) -> InterpModel {
        let dir = tlx_testkit::TempDir::new("binders-paranoid");
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let prog = tlx_sema::Program::load(&path, &[]).expect("load");
        let parsed = tlx_front::cfg::parse_cfg(cfg).expect("cfg");
        let mut ip = Interp::new(prog, parsed).expect("interp");
        Arc::get_mut(&mut ip).expect("unique").set_paranoid(paranoid);
        InterpModel::new(ip).expect("model")
    }

    fn successors(model: &InterpModel, s0: &[Value]) -> Vec<Vec<Value>> {
        let state = crate::model::State::new(Arc::from(s0), 0, 0);
        let mut out = Vec::new();
        for i in 0..model.actions().len() {
            model.successor_values_of(&state, i, &mut |t| out.push(t.to_vec())).expect("successors");
        }
        out
    }

    #[test]
    fn paranoid_bypasses_unused_leading_binder_elision() {
        let body = r#"
EXTENDS Integers, FiniteSets
CONSTANT Proc, Msg
VARIABLES pc, bcastMsg, rcvdMsg
Init == pc = "RUN" /\ bcastMsg = {1, 3, 5} /\ rcvdMsg = {}
Receive ==
  pc # "STOP"
  /\ \E sndr \in Proc, msg \in Msg :
    /\ msg \in bcastMsg
    /\ msg \notin rcvdMsg
    /\ rcvdMsg' = rcvdMsg \cup {msg}
    /\ bcastMsg' = bcastMsg
    /\ pc' = pc
Next == Receive
"#;
        let cfg = "CONSTANT Proc = {1, 2, 3, 4}\nCONSTANT Msg = {1, 2, 3, 4, 5, 6}\nINIT Init\nNEXT Next\n";
        let s0 = vec![
            Value::str("RUN"),
            Value::set_from(vec![Value::Int(1), Value::Int(3), Value::Int(5)]).unwrap(),
            Value::set_from(vec![]).unwrap(),
        ];

        let fast = load_model(body, cfg, false);
        let paranoid = load_model(body, cfg, true);

        let fast_succs = successors(&fast, &s0);
        let paranoid_succs = successors(&paranoid, &s0);
        let ref_succs = fast.ip.without_effects(|| successors(&fast, &s0));

        assert_eq!(fast_succs.len(), 3, "normal default mode elides unused sndr binder (3 transitions)");
        assert_eq!(paranoid_succs.len(), 12, "set_paranoid(true) must bypass unused-leading-binder elision (12 transitions)");
        assert_eq!(ref_succs.len(), 12, "without_effects must bypass unused-leading-binder elision (12 transitions)");
        assert_eq!(paranoid_succs, ref_succs, "paranoid and without_effects must emit identical transitions");

        let mut dedup = paranoid_succs;
        dedup.sort();
        dedup.dedup();
        let mut fast_sorted = fast_succs;
        fast_sorted.sort();
        assert_eq!(dedup, fast_sorted, "distinct successors must match across normal and paranoid modes");
    }
}

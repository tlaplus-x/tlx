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

mod params;
pub(super) use params::DeferPlan;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, ExprKind as H, LocalId, OpRef, QuantKind};
use tlx_value::Value;

use super::binder_narrow::BoundNarrow;
use super::*;

/// Error raised when a lazily expanded function is applied outside its domain.
pub(super) const FN_DOMAIN_ERR: &str = "Attempted to apply function to an argument not in its domain.";

/// Error raised when a function binder domain does not evaluate to a set.
const FN_NON_SET_DOMAIN_ERR: &str = "Attempted to construct a function with a non-set domain.";

#[derive(Clone, Copy, PartialEq, Eq)]
enum SetValidity {
    AlwaysSet,
    NeverSet,
    Dynamic,
}

#[derive(Clone)]
enum LoweredDomain {
    /// Dynamic `lo..hi` interval whose bounds are already evaluated into `lets`.
    DotDot(Expr, Expr),
    /// Any other domain expression (constant, encoded set, or shared temp),
    /// already evaluated and validated to be a set.
    Expr(Expr),
}

enum TupleSlots {
    Mismatch,
    Slots(Vec<Expr>, Option<Expr>),
}

/// Simplified result of combining boolean validation checks.
pub(super) enum FnAppChecks {
    AlwaysTrue,
    AlwaysFalse,
    Cond(Expr),
}

/// Shared lowered preparation for action-level `FnApp` (`go_fn_app` and
/// `count_fn_app`), preserving TLC's `Tool.getFcnContext` evaluation order:
/// domains (left-to-right, set-validated) -> args (left-to-right) -> domain
/// membership -> nested tuple-destructuring arity -> body.
pub(super) enum FnAppPrep {
    /// Static domain or argument-arity failure after evaluating `lets`.
    Fail { lets: Vec<(Temp, Expr)>, msg: &'static str },
    /// Domains validated, arguments evaluated into `lets`, with `domain_check`
    /// (`FN_DOMAIN_ERR`), `tuple_check` (`binders::TUPLE_BINDER`), and bound
    /// environment `env`.
    Ready { lets: Vec<(Temp, Expr)>, domain_check: FnAppChecks, tuple_check: FnAppChecks, env: LEnv },
}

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
                Ok(_) => {
                    self.frame.restore(mark);
                    self.stmts = saved_stmts;
                }
                Err(err) => {
                    self.frame.restore(mark);
                    self.stmts = saved_stmts;
                    if self.total_work > WORK_BUDGET {
                        return Err(err);
                    }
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
                if self.some_bound_empty(bounds, env) {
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
                let (env2, lets) = self.let_temps_stmt(defs, body, env, st);
                let mut s = self.go(body, &env2, k, st)?;
                for (t, v) in lets.into_iter().rev() {
                    s = Stmt::Let { temp: t, value: v, body: Box::new(s) };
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
                Some(lambda) => self.go_fn_app(e, args, lambda, env, k, st),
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
    pub(super) fn forall_instances(&self, bounds: &[hir::Bound], env: &LEnv) -> LResult<Vec<LEnv>> {
        if self.expr_unwind {
            return unsupported("shadowed expression fallback");
        }
        let max_combos = STMT_BUDGET.saturating_sub(self.stmts).min(WORK_BUDGET.saturating_sub(self.total_work));
        let budget_err = || unsupported(if self.count_branches { "action lowering work budget exceeded" } else { BUDGET_EXCEEDED });
        let mut domains = Vec::new();
        let mut constant = true;
        for b in bounds {
            match self.const_value(&b.set, env).map(|set| consts::with_const_fuel(|| tlx_value::ops::enumerate(&set))) {
                Some(Ok(xs)) => domains.push((&b.vars, xs)),
                _ => constant = false,
            }
        }
        if !constant {
            return unsupported("\\A with a state-dependent domain over an assigning body");
        }
        let mut combos: Vec<LEnv> = vec![env.clone()];
        for (vars, xs) in domains {
            match vars {
                BoundVars::Tuple(ls) => {
                    let Some(next_len) = xs.len().checked_mul(combos.len()).filter(|&n| n <= max_combos) else {
                        return budget_err();
                    };
                    let choices: Vec<Vec<(LocalId, Value)>> = xs.iter().map(|x| destructure(ls, x)).collect::<LResult<_>>()?;
                    let mut next = Vec::with_capacity(next_len);
                    for choice in &choices {
                        for base in &combos {
                            next.push(choice.iter().fold(base.clone(), |e2, (l, v)| e2.bind(*l, LBind::Ir(val_lit(v.clone())))));
                        }
                    }
                    combos = next;
                }
                BoundVars::Many(ls) => {
                    for l in ls {
                        let Some(next_len) = xs.len().checked_mul(combos.len()).filter(|&n| n <= max_combos) else {
                            return budget_err();
                        };
                        let mut next = Vec::with_capacity(next_len);
                        for x in &xs {
                            for base in &combos {
                                next.push(base.bind(*l, LBind::Ir(val_lit(x.clone()))));
                            }
                        }
                        combos = next;
                    }
                }
            }
        }
        Ok(combos)
    }

    /// `\A` over a non-assigning, branching body as nested `Stmt::Repeat`
    /// loops, evaluating and validating all bound domains upfront in binding
    /// order and short-circuiting the entire product when any domain is empty.
    fn repeat_forall(&mut self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, k: &Cont, st: &St) -> LResult<Option<Stmt>> {
        if bounds.is_empty() || bounds.iter().any(|b| !matches!(&b.vars, BoundVars::Many(ls) if !ls.is_empty())) {
            return Ok(None);
        }
        // In partial contexts (`ENABLED`, `Compose`), nested `Stmt::Repeat`
        // loops would multiply inner path counts via `Stmt::Count` before the
        // outermost loop can emit its first witness; fall back to the
        // interpreter, which stops on the first witness at every nesting depth.
        if st.partial && bounds.iter().map(|b| b.vars.locals().len()).sum::<usize>() > 1 {
            return unsupported("multi-slot branching \\A in partial context");
        }
        let multi = bounds.len() > 1;
        // Probing every bound upfront would replay a volatile lazy-filter
        // domain when the product is non-empty; decline so `forall_instances`
        // / interpreter handles volatile multi-bound domains without replay.
        if multi && bounds.iter().any(|b| self.hir_volatile(&b.set, env, 0)) {
            return Ok(None);
        }
        let (mut upfront, mut nonempty_guards, mut slots) = (Vec::new(), Vec::new(), Vec::new());
        let mut env2 = env.clone();
        for b in bounds {
            let BoundVars::Many(ls) = &b.vars else { unreachable!() };
            let raw = self.action_iter_set_expr(&b.set, env, st);
            let (set, ety) = self.typed_iter(raw);
            let set = if multi || ls.len() > 1 { self.hoist_valid_bound(set, &mut upfront) } else { set };
            if multi {
                let (chk, probe) = self.probe_bound_nonempty(&set, ety);
                upfront.push((chk, probe));
                nonempty_guards.push(temp_ref(Ty::Bool, chk));
            }
            for &l in ls {
                let t = self.iter_temp(ety, &set);
                env2 = env2.bind(l, LBind::Ir(temp_ref(ety, t)));
                slots.push((t, set.clone()));
            }
        }
        let n = slots.len();
        let base_id = self.repeats;
        self.repeats += n as u32;
        let slot_id = |idx: usize| base_id + (n - 1 - idx) as u32;
        let mut s = self.go(body, &env2, &Cont::default().push(Item::Count(slot_id(0))), st)?;
        let mut rest = Some(self.cont(k, st)?);
        // First slot varies fastest (innermost loop), matching TLC's
        // ContextEnumerator. Keep `rest` directly on the outermost `Repeat`
        // so early-stopping consumers like `ENABLED` terminate on the first
        // witness without exhausting path-count increments.
        for (idx, (t, set)) in slots.into_iter().enumerate() {
            let loop_rest = if idx + 1 == n { rest.take().unwrap() } else { Stmt::Count(slot_id(idx + 1)) };
            s = Stmt::Repeat { id: slot_id(idx), bind: t, set, body: Box::new(s), rest: Box::new(loop_rest) };
        }
        if multi {
            // Skip the entire product in O(1) when any domain is empty, running
            // the continuation once directly after all domains are validated.
            let empty_rest = self.cont(k, st)?;
            s = if_stmt(and(nonempty_guards), s, empty_rest);
        }
        Ok(Some(upfront.into_iter().rev().fold(s, |body, (temp, value)| Stmt::Let { temp, value, body: Box::new(body) })))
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
    /// enumerates its body with the argument bound), bounding recursive
    /// function bodies at `RECURSION_UNROLL`.
    fn go_fn_app(
        &mut self,
        e: &hir::Expr,
        args: &[hir::Expr],
        lambda: (Vec<hir::Bound>, hir::Expr, LEnv),
        env: &LEnv,
        k: &Cont,
        st: &St,
    ) -> LResult<Stmt> {
        let (bounds, body, fenv) = lambda;
        let key = RecFrame::FnBody(std::sync::Arc::as_ptr(&body.kind) as usize);
        let depth = self.stmt_stack.iter().filter(|f| **f == key).count();
        if depth >= RECURSION_UNROLL {
            if !self.count_branches && !self.may_assign(e, env, st) {
                return unsupported(BUDGET_EXCEEDED);
            }
            return unsupported("recursive action deeper than compiled unrolling");
        }
        let mark = self.frame.snapshot();
        let prep = match self.prepare_fn_app(&bounds, args, &fenv, env, st) {
            Ok(prep) => prep,
            Err(err) => {
                self.frame.restore(mark);
                if !self.may_assign(e, env, st) && !self.may_branch(e, env, 0) {
                    return self.test(e, env, k, st);
                }
                return Err(err);
            }
        };
        let (lets, mut out) = match prep {
            FnAppPrep::Fail { lets, msg } => (lets, Stmt::Error(msg.into())),
            FnAppPrep::Ready { lets, domain_check, tuple_check, env: env2 } => {
                let body_stmt = match tuple_check {
                    FnAppChecks::AlwaysFalse => Stmt::Error(binders::TUPLE_BINDER.into()),
                    FnAppChecks::AlwaysTrue => self.with_stmt_frame(key, |this| this.go(&body, &env2, k, &st.deeper()))?,
                    FnAppChecks::Cond(tc) => {
                        let inner = self.with_stmt_frame(key, |this| this.go(&body, &env2, k, &st.deeper()))?;
                        if_stmt(tc, inner, Stmt::Error(binders::TUPLE_BINDER.into()))
                    }
                };
                let guarded = match domain_check {
                    FnAppChecks::AlwaysTrue => body_stmt,
                    FnAppChecks::AlwaysFalse => Stmt::Error(FN_DOMAIN_ERR.into()),
                    FnAppChecks::Cond(dc) => if_stmt(dc, body_stmt, Stmt::Error(FN_DOMAIN_ERR.into())),
                };
                (lets, guarded)
            }
        };
        for (temp, value) in lets.into_iter().rev() {
            out = Stmt::Let { temp, value, body: Box::new(out) };
        }
        Ok(out)
    }

    /// Lower domain validation, argument evaluation, membership guards, and
    /// tuple-destructuring checks for a lazily applied function. Shared by
    /// `go_fn_app` and `count_fn_app`.
    pub(super) fn prepare_fn_app(
        &mut self,
        bounds: &[hir::Bound],
        args: &[hir::Expr],
        fenv: &LEnv,
        env: &LEnv,
        st: &St,
    ) -> LResult<FnAppPrep> {
        let total_slots: usize = bounds
            .iter()
            .map(|b| match &b.vars {
                BoundVars::Many(ls) => ls.len(),
                BoundVars::Tuple(_) => 1,
            })
            .sum();
        let mut lets: Vec<(Temp, Expr)> = Vec::new();
        let mut slot_domains: Vec<LoweredDomain> = Vec::with_capacity(total_slots);
        // 1. Evaluate and validate every binder domain in `fenv` left-to-right.
        for b in bounds {
            let Some(dom) = self.lower_fn_domain(&b.set, fenv, st, &mut lets)? else {
                return Ok(FnAppPrep::Fail { lets, msg: FN_NON_SET_DOMAIN_ERR });
            };
            let n = match &b.vars {
                BoundVars::Many(ls) => ls.len(),
                BoundVars::Tuple(_) => 1,
            };
            slot_domains.extend(std::iter::repeat_n(dom, n));
        }
        // 2. Evaluate arguments in caller `env` left-to-right and unpack slots.
        let mut domain_checks: Vec<Expr> = Vec::new();
        let slot_args: Vec<Expr> = if args.len() == total_slots {
            let mut out = Vec::with_capacity(total_slots);
            for a in args {
                let raw = self.expr(a, env, st);
                let (x, bind) = self.share(raw);
                lets.extend(bind);
                out.push(x);
            }
            out
        } else if total_slots == 1 && args.len() > 1 {
            let tup = hir::Expr::new(H::Tuple(args.to_vec()), args[0].span);
            let raw = self.expr(&tup, env, st);
            let (x, bind) = self.share(raw);
            lets.extend(bind);
            vec![x]
        } else if total_slots > 1 && args.len() == 1 {
            let raw = self.expr(&args[0], env, st);
            let (p, bind) = self.share(raw);
            lets.extend(bind);
            match self.unpack_tuple_slots(&p, total_slots) {
                TupleSlots::Mismatch => return Ok(FnAppPrep::Fail { lets, msg: FN_DOMAIN_ERR }),
                TupleSlots::Slots(parts, check) => {
                    if let Some(c) = check {
                        domain_checks.push(c);
                    }
                    parts
                }
            }
        } else {
            for a in args {
                let raw = self.expr(a, env, st);
                let (_, bind) = self.share(raw);
                lets.extend(bind);
            }
            return Ok(FnAppPrep::Fail { lets, msg: FN_DOMAIN_ERR });
        };
        // 3. Check per-slot domain membership in declaration order.
        for (arg, dom) in slot_args.iter().zip(&slot_domains) {
            domain_checks.push(self.domain_member(arg.clone(), dom, env, st));
        }
        let domain_check = combine_checks(domain_checks);
        if matches!(domain_check, FnAppChecks::AlwaysFalse) {
            return Ok(FnAppPrep::Fail { lets, msg: FN_DOMAIN_ERR });
        }
        // 4. Bind variables and check nested `BoundVars::Tuple` arity.
        let mut env2 = fenv.clone();
        let mut tuple_checks: Vec<Expr> = Vec::new();
        let mut tuple_mismatch = false;
        let mut slot_idx = 0;
        for b in bounds {
            match &b.vars {
                BoundVars::Many(ls) => {
                    for l in ls {
                        env2 = env2.bind(*l, LBind::Ir(slot_args[slot_idx].clone()));
                        slot_idx += 1;
                    }
                }
                BoundVars::Tuple(ls) => {
                    let v = &slot_args[slot_idx];
                    slot_idx += 1;
                    match self.unpack_tuple_slots(v, ls.len()) {
                        TupleSlots::Mismatch => tuple_mismatch = true,
                        TupleSlots::Slots(parts, check) => {
                            if let Some(c) = check {
                                tuple_checks.push(c);
                            }
                            for (l, p) in ls.iter().zip(parts) {
                                env2 = env2.bind(*l, LBind::Ir(p));
                            }
                        }
                    }
                }
            }
        }
        let tuple_check = if tuple_mismatch { FnAppChecks::AlwaysFalse } else { combine_checks(tuple_checks) };
        Ok(FnAppPrep::Ready { lets, domain_check, tuple_check, env: env2 })
    }

    /// Lower and validate one function binder domain `set` into `lets` under
    /// `keep_lazy = true` (matching TLC `OPCODE_fa` in actions).
    /// Returns `Ok(None)` when `set` is statically known not to be a set
    /// (after hoisting `set` into `lets` so any evaluation error inside it
    /// fires first), and `Err(unsupported)` when `set` requires a `KeepLazy`
    /// interpreter fallback so the enclosing action application falls back as
    /// a whole.
    fn lower_fn_domain(&mut self, set: &hir::Expr, fenv: &LEnv, st: &St, lets: &mut Vec<(Temp, Expr)>) -> LResult<Option<LoweredDomain>> {
        let was_unwinding = self.expr_unwind;
        let mark = (!was_unwinding).then(|| self.frame.snapshot());
        let raw = self.with_keep_lazy(true, |this| this.extensional_set_expr(set, fenv, st));
        if self.expr_unwind {
            if let Some(mark) = mark {
                self.frame.restore(mark);
                self.expr_unwind = false;
            }
            return unsupported("function domain requires KeepLazy interpreter fallback");
        }
        if !self.ip.is_builtin_overridden(B::DotDot) {
            if let ExprKind::ValOp { op: B::DotDot, args } = &*raw.kind {
                if let (Ok(lo), Ok(hi)) = (self.as_int(args[0].clone()), self.as_int(args[1].clone())) {
                    let (lo, b1) = self.share(lo);
                    let (hi, b2) = self.share(hi);
                    lets.extend(b1);
                    lets.extend(b2);
                    return Ok(Some(LoweredDomain::DotDot(lo, hi)));
                }
            }
        }
        match self.set_validity(&raw) {
            SetValidity::AlwaysSet => {
                let (s, bind) = self.share(raw);
                lets.extend(bind);
                Ok(Some(LoweredDomain::Expr(s)))
            }
            SetValidity::NeverSet => {
                let (_, bind) = self.share(raw);
                lets.extend(bind);
                Ok(None)
            }
            SetValidity::Dynamic => {
                if self.ip.is_builtin_overridden(B::KSubset) {
                    return unsupported("dynamic function domain with overridden kSubset");
                }
                let (s, bind) = self.share(raw);
                lets.extend(bind);
                let k_tmp = self.temp(Ty::Val);
                let validate =
                    Expr::new(Ty::Val, ExprKind::ValOp { op: B::KSubset, args: vec![val_lit(Value::Int(0)), to_val(s.clone())] });
                let chk = self.temp(Ty::Bool);
                lets.push((chk, let_in([(k_tmp, validate)], bool_lit(true))));
                Ok(Some(LoweredDomain::Expr(s)))
            }
        }
    }

    /// Whether lowered `set` is statically always a set, never a set, or dynamic.
    fn set_validity(&self, set: &Expr) -> SetValidity {
        match &*set.kind {
            ExprKind::Const(v) => {
                if v.is_set() {
                    SetValidity::AlwaysSet
                } else {
                    SetValidity::NeverSet
                }
            }
            ExprKind::Let { body, .. } => self.set_validity(body),
            ExprKind::Fail(_)
            | ExprKind::IntRange(_, _)
            | ExprKind::ConstElems { .. }
            | ExprKind::Subsets { .. }
            | ExprKind::OrderedSet { .. }
            | ExprKind::SortedMapKeys { .. }
            | ExprKind::RefElems(_) => SetValidity::AlwaysSet,
            ExprKind::ValOp { op, .. }
                if !self.ip.is_builtin_overridden(*op)
                    && matches!(
                        op,
                        B::DotDot
                            | B::Cup
                            | B::Cap
                            | B::SetMinus
                            | B::Union
                            | B::Subset
                            | B::Times
                            | B::Boolean
                            | B::StringSet
                            | B::Nat
                            | B::Int
                            | B::Seq
                            | B::KSubset
                            | B::Domain
                    ) =>
            {
                SetValidity::AlwaysSet
            }
            _ => match set.ty {
                Ty::Int | Ty::Bool => SetValidity::NeverSet,
                Ty::Enc(_) => match self.shape_of(set.ty) {
                    Some(Shape::Set { .. }) => SetValidity::AlwaysSet,
                    Some(Shape::Union(arms)) => {
                        if arms.iter().all(|a| matches!(a, Shape::Set { .. })) {
                            SetValidity::AlwaysSet
                        } else if arms.iter().all(|a| !matches!(a, Shape::Set { .. } | Shape::Dyn | Shape::Ref(_) | Shape::Union(_))) {
                            SetValidity::NeverSet
                        } else {
                            SetValidity::Dynamic
                        }
                    }
                    Some(Shape::Dyn | Shape::Ref(_)) | None => SetValidity::Dynamic,
                    Some(_) => SetValidity::NeverSet,
                },
                Ty::Val => SetValidity::Dynamic,
            },
        }
    }

    /// Membership of an already-evaluated argument `arg` in a lowered domain.
    fn domain_member(&mut self, arg: Expr, dom: &LoweredDomain, env: &LEnv, st: &St) -> Expr {
        match dom {
            LoweredDomain::DotDot(lo, hi) => {
                if let Some(m) = self.member_dotdot_expr(&arg, lo.clone(), hi.clone()) {
                    return m;
                }
                let set = Expr::new(Ty::Val, ExprKind::ValOp { op: B::DotDot, args: vec![to_val(lo.clone()), to_val(hi.clone())] });
                to_bool(self.member_lowered(arg, None, set, env, st))
            }
            LoweredDomain::Expr(set) => {
                if self.is_ref(set.ty) && self.is_ref(arg.ty) {
                    return self.ref_op(crate::ir::RefOp::Member, vec![arg, set.clone()]);
                }
                to_bool(self.member_lowered(arg, None, set.clone(), env, st))
            }
        }
    }

    /// Extract `n` tuple components from an already-evaluated expression `p`,
    /// returning a static mismatch or the component expressions with an
    /// optional runtime tuple/arity check.
    fn unpack_tuple_slots(&mut self, p: &Expr, n: usize) -> TupleSlots {
        if let Some((parts, check)) = self.tuple_parts(n, p) {
            return TupleSlots::Slots(parts, check);
        }
        if let ExprKind::Const(v) = &*p.kind {
            if !matches!(v, Value::LazyFcn(_)) {
                return match v {
                    Value::Tuple(vs) if vs.len() == n => TupleSlots::Slots(vs.iter().map(|c| const_expr(c.clone())).collect(), None),
                    _ => TupleSlots::Mismatch,
                };
            }
        }
        match p.ty {
            Ty::Int | Ty::Bool => return TupleSlots::Mismatch,
            Ty::Enc(_) => match self.shape_of(p.ty) {
                Some(
                    Shape::Int { .. }
                    | Shape::Bool
                    | Shape::Atom(_)
                    | Shape::Set { .. }
                    | Shape::Record(_)
                    | Shape::Fcn { .. }
                    | Shape::Map { .. },
                ) => {
                    return TupleSlots::Mismatch;
                }
                Some(Shape::Tuple(ps)) if ps.len() != n => return TupleSlots::Mismatch,
                Some(Shape::Seq { max_len, .. }) if *max_len < n => return TupleSlots::Mismatch,
                _ => {}
            },
            Ty::Val => {}
        }
        let pv = to_val(p.clone());
        let any_tuple = Value::LazySet(std::sync::Arc::new(tlx_value::LazySet::Product(vec![
            Value::LazySet(std::sync::Arc::new(
                tlx_value::LazySet::Any
            ));
            n
        ])));
        let check = to_bool(self.val_op(B::In, vec![pv.clone(), val_lit(any_tuple)]));
        let parts = (0..n).map(|i| tuple_component(pv.clone(), i)).collect();
        TupleSlots::Slots(parts, Some(check))
    }

    /// An operator application in an action: pure non-assigning, non-branching
    /// calls lower directly as a single guard (`test`); otherwise user
    /// definitions are expanded (operator parameters as operators,
    /// unconditionally-evaluated pure multi-use value arguments shared via
    /// `Stmt::Let`, others by name), bounding `RECURSIVE` definitions at
    /// `RECURSION_UNROLL` (or `CONST_RECURSION_UNROLL` when constant-driven).
    fn go_apply(&mut self, e: &hir::Expr, op: OpRef, args: &[hir::Expr], env: &LEnv, k: &Cont, st: &St) -> LResult<Stmt> {
        match op {
            OpRef::Def(d) => {
                // Not a definition TLC overrides by a Java method (evaluated
                // with its arguments, see `Enumerator::go_call`).
                let Some((d, def, body)) = self.action_op_body(d) else {
                    return self.test(e, env, k, st);
                };
                if !self.may_assign(e, env, st)
                    && !self.may_branch(e, env, 0)
                    && !self.volatile_expr(e, env)
                    && !self.expr_makes_strings(e, env)
                {
                    return self.test(e, env, k, st);
                }
                let params = def.params.clone();
                let body = body.clone();
                let recursive = self.ip.is_recursive(d);
                if recursive {
                    let depth = self.stmt_stack.iter().filter(|x| **x == RecFrame::Def(d)).count();
                    if self.recursion_limit_hit(depth, &params, args, env) {
                        if !self.count_branches && !self.may_assign(e, env, st) {
                            return unsupported(BUDGET_EXCEEDED);
                        }
                        return unsupported("recursive action deeper than compiled unrolling");
                    }
                }
                let base = self.def_env(d, env);
                let (env2, lets) = self.bind_params_for_body(&params, args, &body, env, base, st)?;
                let mut out = if recursive {
                    self.with_stmt_frame(RecFrame::Def(d), |this| this.go(&body, &env2, k, &st.deeper()))?
                } else {
                    self.go(&body, &env2, k, &st.deeper())?
                };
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
                    if !self.may_assign(e, env, st)
                        && !self.may_branch(e, env, 0)
                        && !self.volatile_expr(e, env)
                        && !self.expr_makes_strings(e, env)
                    {
                        return self.test(e, env, k, st);
                    }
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
                let (env2, lets) = self.let_temps(defs, body, env, st, Some(expr::SetMode::Exact));
                let mut s = self.go_unchanged(body, &env2, k, st)?;
                for (t, v) in lets.into_iter().rev() {
                    s = Stmt::Let { temp: t, value: v, body: Box::new(s) };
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

    /// Return `Some(card)` when constant value `v` is a valid enumerable
    /// quantifier bound with known cardinality `card`, matching TLC's upfront
    /// `Enumerable.elements()` validation (e.g. `[Int -> {1}]` has cardinality
    /// 1 yet is not enumerable, while `[Int -> {}]` is empty and enumerable)
    /// and `-maxSetSize` materialization bound.
    pub(super) fn const_enumerable_bound_card(v: &Value) -> Option<i64> {
        consts::with_const_fuel(|| {
            if !v.is_set() || tlx_value::ops::materialization_error(v).is_some() || tlx_value::ops::check_enumerable(v).is_err() {
                return None;
            }
            let card = tlx_value::ops::cardinality(v).ok()?;
            if tlx_value::ops::materializes_under_growth_limit(v) && card > tlx_value::limits::growth_limit() {
                return None;
            }
            Some(card)
        })
    }

    /// All the domains of `bounds` are constant valid enumerable finite sets
    /// and at least one is empty (there is nothing to enumerate, and no domain
    /// raises an error).
    pub(super) fn some_bound_empty(&self, bounds: &[hir::Bound], env: &LEnv) -> bool {
        let Some(sets): Option<Vec<Value>> = bounds.iter().map(|b| self.const_value(&b.set, env)).collect() else {
            return false;
        };
        let mut empty = false;
        for s in &sets {
            if tlx_value::ops::bound_kind(s) == tlx_value::ops::BoundKind::Stream {
                match consts::with_const_fuel(|| tlx_value::ops::for_each_enumerated(s, &mut |_| Ok(false))) {
                    Ok(true) => empty = true,
                    Ok(false) => {}
                    Err(_) => return false,
                }
                continue;
            }
            let Some(card) = Self::const_enumerable_bound_card(s) else {
                return false;
            };
            if card == 0 {
                empty = true;
            }
        }
        empty
    }

    /// `set` is statically known to be a valid finite enumerable set (cannot
    /// fail with a non-set / non-enumerable bound error when iterated).
    pub(super) fn bound_is_valid_set(&self, set: &Expr) -> bool {
        match &*set.kind {
            ExprKind::Const(v) => Self::const_enumerable_bound_card(v).is_some(),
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

    /// Build a bounded `Exists _ \in set : TRUE` probe validating `set`'s
    /// enumerability and checking non-emptiness in one O(1) / O(|base|) pass.
    fn probe_bound_nonempty(&mut self, set: &Expr, ety: Ty) -> (Temp, Expr) {
        let dummy = self.iter_temp(ety, set);
        let chk = self.temp(Ty::Bool);
        (chk, Expr::new(Ty::Bool, ExprKind::Exists { bind: dummy, set: set.clone(), body: bool_lit(true) }))
    }

    /// Hoist `set` (with element type `ety`) into `guards.upfront` when needed
    /// for multi-bound left-to-right domain evaluation/validation, recording
    /// earlier non-emptiness guards and an optional empty-branch probe for an
    /// unvalidated final domain when `guards.check_empty` is active.
    pub(super) fn hoist_bound_set(&mut self, set: Expr, ety: Ty, is_last: bool, guards: &mut BoundGuards) -> Expr {
        if !(guards.check_empty || (guards.multi && !is_last)) {
            return set;
        }
        let valid = self.bound_is_valid_set(&set);
        let s = self.hoist_valid_bound(set, &mut guards.upfront);
        if !is_last && (guards.check_empty || !valid) {
            let (chk, probe) = self.probe_bound_nonempty(&s, ety);
            guards.upfront.push((chk, probe));
            if guards.check_empty {
                guards.earlier_guards.push(temp_ref(Ty::Bool, chk));
            }
        } else if is_last && guards.check_empty && !valid {
            guards.last_probe = Some(self.probe_bound_nonempty(&s, ety));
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
}

/// Simplify a conjunction of boolean validation checks while preserving
/// left-to-right runtime errors before any literal `false`.
fn combine_checks(checks: Vec<Expr>) -> FnAppChecks {
    let mut kept = Vec::with_capacity(checks.len());
    for c in checks {
        match &*c.kind {
            ExprKind::Const(Value::Bool(true)) => {}
            ExprKind::Const(Value::Bool(false)) => {
                if kept.is_empty() {
                    return FnAppChecks::AlwaysFalse;
                }
                kept.push(c);
                return FnAppChecks::Cond(and(kept));
            }
            _ => kept.push(c),
        }
    }
    match kept.len() {
        0 => FnAppChecks::AlwaysTrue,
        1 => FnAppChecks::Cond(kept.pop().unwrap()),
        _ => FnAppChecks::Cond(and(kept)),
    }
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

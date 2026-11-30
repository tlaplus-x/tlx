//! Quantifiers over several bound variables: the product enumeration
//! (`Interp::for_each_binding`), its positional fast path, and the cache of
//! guard conjuncts whose value depends only on the outer binders.
//!
//! TLC's `ContextEnumerator` varies the first variable fastest (the general
//! enumeration's slot 0). A conjunct of the body, or of the antecedent of an
//! `=>` body, whose value reads only slots `>= 1` is therefore the same for
//! every value of slot 0; `QuantGuards` evaluates it only when control first
//! reaches it and reuses that `bool` while the outer binders it reads stay
//! put. That preserves the tree-walker's evaluation order and error order: a
//! conjunct is still evaluated exactly where the short-circuiting evaluation
//! reaches it, and a guard never forces a later conjunct early.

use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_value::ops;

use super::{Code, Node};
use crate::env::{Binding, Env};
use crate::error::EResult;
use crate::eval::{BoundElems, Ctx};
use crate::interp::Interp;

/// `Node::Quant`'s plan for the guard conjuncts of its body.
pub(super) struct QuantGuards {
    kind: GuardKind,
    /// One entry per conjunct of the body (or of the antecedent).
    guards: Box<[Option<Guard>]>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GuardKind {
    /// The quantifier body is the conjunction.
    Body,
    /// The quantifier body is `antecedent => rhs`; the conjuncts are the
    /// antecedent's.
    Antecedent,
}

/// A conjunct whose value can be reused across the innermost binder's
/// iterations.
struct Guard {
    /// The expression (its effect-freedom is checked when the environment is
    /// known).
    expr: Expr,
    /// The deepest binder slot the conjunct reads (`0`: none).
    slot: usize,
    /// The binder slots it reads (bit `i`: slot `i`).
    mask: u32,
}

/// A guard that passed the runtime effect checks of one evaluation.
#[derive(Clone, Copy)]
struct ActiveGuard {
    /// The deepest binder slot the conjunct reads.
    slot: usize,
    /// The binder slots it reads (bit `i`: slot `i`).
    mask: u32,
}

/// The number of variable slots of a plan or a cache (a flat frame's slots).
const SLOTS: usize = Env::FLAT_SLOTS;

impl Interp {
    /// The guard plan of `body`, when the quantifier's bindings are two to
    /// four single-variable slots (the positional flat path) and the body is a
    /// conjunction, or an `=>` whose antecedent is a conjunction or a single
    /// expression, with at least one conjunct that reads only outer binders.
    pub(super) fn quant_guards(&self, bounds: &[Bound], body: &Expr) -> Option<Box<QuantGuards>> {
        let slots = binder_slots(bounds)?;
        if !(2..=SLOTS).contains(&slots.len()) {
            return None;
        }
        let (kind, conjuncts): (GuardKind, &[Expr]) = match &*body.kind {
            ExprKind::And(cs) => (GuardKind::Body, cs.as_slice()),
            ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => match &*args[0].kind {
                ExprKind::And(cs) => (GuardKind::Antecedent, cs.as_slice()),
                _ => (GuardKind::Antecedent, std::slice::from_ref(&args[0])),
            },
            _ => return None,
        };
        let mut any = false;
        let mut guards = Vec::with_capacity(conjuncts.len());
        for c in conjuncts {
            let guard = self.guard_mask(c, &slots).map(|mask| Guard {
                expr: c.clone(),
                slot: if mask == 0 { 0 } else { u32::BITS as usize - 1 - mask.leading_zeros() as usize },
                mask,
            });
            any |= guard.is_some();
            guards.push(guard);
        }
        any.then(|| Box::new(QuantGuards { kind, guards: guards.into_boxed_slice() }))
    }

    /// `\E` / `\A` (`eval_inner`'s `Quant`; `for_each_binding`'s order).
    #[inline(never)]
    pub(super) fn exec_quant(
        self: &Arc<Self>,
        exists: bool,
        bounds: &[Bound],
        body: &Code,
        guards: Option<&QuantGuards>,
        env: &Env,
        cx: &Ctx,
    ) -> EResult<bool> {
        // One variable over one set: the binding is updated in place
        // (`for_each_binding`'s common case).
        if let [Bound { vars: BoundVars::Many(ls), set }] = bounds {
            if let [l] = ls.as_slice() {
                let mut elems = match self.bound_elems(set, env, cx)? {
                    BoundElems::Elems(elems) => elems,
                    // The domain cannot be materialized: stream it
                    // (`for_each_enumerated`; see `BoundElems` on how this
                    // relates to TLC's materializing bound) and stop at the
                    // first witness.
                    BoundElems::Stream(v) => {
                        let mut found = !exists;
                        let mut err = None;
                        ops::for_each_enumerated(&v, &mut |x| {
                            let r = self.exec_bool(body, &env.bind_val(*l, x), cx);
                            match r {
                                Ok(want) if want == exists => {
                                    found = exists;
                                    Ok(false)
                                }
                                Ok(_) => Ok(true),
                                Err(e) => {
                                    err = Some(e);
                                    Ok(false)
                                }
                            }
                        })?;
                        return match err {
                            Some(e) => Err(e),
                            None => Ok(found),
                        };
                    }
                };
                let Some(first) = elems.next() else {
                    return Ok(!exists);
                };
                let mut env2 = env.bind_val(*l, first);
                loop {
                    if self.exec_bool(body, &env2, cx)? == exists {
                        return Ok(exists);
                    }
                    let Some(x) = elems.next() else {
                        return Ok(!exists);
                    };
                    if let Err(x) = env2.rebind_head(x) {
                        env2 = env.bind_val(*l, x);
                    }
                }
            }
        }
        // Several single-variable binders: the guard conjuncts that read only
        // outer binders are evaluated once per outer tuple.
        if let Some(plan) = guards {
            if let Some(active) = binder_slots(bounds).and_then(|slots| self.active_guards(&slots, plan, env, cx).map(|a| (a, slots))) {
                let (active, slots) = active;
                let mut run = GuardRun::new(active, slots);
                let mut found = !exists;
                let mut visit = |env2: &Env, pos: &[usize]| -> EResult<bool> {
                    if self.exec_guarded_body(body, plan, &mut run, pos, env2, cx)? == exists {
                        found = exists;
                        return Ok(false);
                    }
                    Ok(true)
                };
                if let Some(done) = self.for_each_binding_pos(bounds, env, cx, &mut visit)? {
                    return Ok(if done { !exists } else { found });
                }
                // (Not positional: the general enumeration, without a cache.)
            }
        }
        let mut found = !exists;
        self.for_each_binding(bounds, env, cx, &mut |env2| {
            if self.exec_bool(body, env2, cx)? == exists {
                found = exists;
                return Ok(false);
            }
            Ok(true)
        })?;
        Ok(found)
    }

    /// The conjuncts of `plan` whose cached value may be reused; `None` when
    /// the bindings are not two to four single-variable slots or no conjunct
    /// is effect-free in the current evaluation.
    ///
    /// The lazy-value check covers the expression, every state variable and
    /// every binding of `env` (`expr_or_state_has_lazy_callable`, like
    /// `FilterSet::can_memoize`): a guard may reach a lazy function or custom
    /// lazy set through a user-defined operator, and applying it could have
    /// effects. Values a *bound domain* hands to an outer binder are not in
    /// `env` yet; `outer_values_are_plain` checks them when an entry is
    /// filled.
    fn active_guards(&self, slots: &[LocalId], plan: &QuantGuards, env: &Env, cx: &Ctx) -> Option<Vec<Option<ActiveGuard>>> {
        if !(2..=SLOTS).contains(&slots.len()) {
            return None;
        }
        // (The state and environment scan is shared by the plan's guards.)
        let context = crate::subsetfilter::state_or_env_has_lazy_callable(self, env, cx);
        let mut any = false;
        let mut active = Vec::with_capacity(plan.guards.len());
        for guard in plan.guards.iter() {
            let active_guard = guard.as_ref().and_then(|g| {
                (self.is_strictly_effect_free_in(&g.expr, env)
                    && !context
                    && !crate::subsetfilter::expr_reads_lazy_callable(self, &g.expr, env, cx))
                .then_some(ActiveGuard { slot: g.slot, mask: g.mask })
            });
            any |= active_guard.is_some();
            active.push(active_guard);
        }
        any.then_some(active)
    }

    /// The quantifier's body, reusing the cached guard conjuncts of `plan`.
    fn exec_guarded_body(
        self: &Arc<Self>,
        body: &Code,
        plan: &QuantGuards,
        run: &mut GuardRun,
        pos: &[usize],
        env: &Env,
        cx: &Ctx,
    ) -> EResult<bool> {
        match (&body.node, plan.kind) {
            (Node::And(cs), GuardKind::Body) => self.exec_conjuncts(cs, run, pos, env, cx),
            (Node::Implies(ab), GuardKind::Antecedent) => {
                let conj: &[Code] = match &ab[0].node {
                    Node::And(cs) => cs,
                    _ => std::slice::from_ref(&ab[0]),
                };
                if self.exec_conjuncts(conj, run, pos, env, cx)? {
                    self.exec_bool(&ab[1], env, cx)
                } else {
                    // (`antecedent => rhs` with a false antecedent.)
                    Ok(true)
                }
            }
            // (A body compiled another way: evaluate it plainly.)
            _ => self.exec_bool(body, env, cx),
        }
    }

    /// A conjunction (or single Expression, for a one-conjunct antecedent)
    /// with the guard cache; `false` at the first false conjunct.
    fn exec_conjuncts(self: &Arc<Self>, cs: &[Code], run: &mut GuardRun, pos: &[usize], env: &Env, cx: &Ctx) -> EResult<bool> {
        for (k, c) in cs.iter().enumerate() {
            // (A streamed domain reports no position, and a conjunct the plan
            // does not cover is evaluated every time.)
            let guard = if pos.is_empty() { None } else { run.active.get(k).copied().flatten() };
            let b = match guard {
                Some(g) => match run.cache.get(k, g.slot, pos) {
                    Some(b) => b,
                    None => {
                        let b = self.exec_bool(c, env, cx)?;
                        // A bound domain can hand a lazy function or custom
                        // lazy set to an outer binder; applying it could have
                        // effects, so such a value is never cached.
                        if outer_values_are_plain(&run.slots, g.mask, env) {
                            run.cache.put(k, pos, b);
                        }
                        b
                    }
                },
                None => self.exec_bool(c, env, cx)?,
            };
            if !b {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The binder local of each slot of `bounds`, in slot order: one per variable
/// (`\A i, j, k \in S` is one bound of three variables); `None` when a bound
/// binds a tuple (`<<x, y>> \in S`).
fn binder_slots(bounds: &[Bound]) -> Option<Vec<LocalId>> {
    let mut slots = Vec::new();
    for b in bounds {
        match &b.vars {
            BoundVars::Many(ls) => slots.extend_from_slice(ls),
            BoundVars::Tuple(_) => return None,
        }
    }
    Some(slots)
}

/// The binder slots `e` reads (bit `i`: slot `i`), if every local it mentions
/// is bound by the quantifier or inside `e`; `None` if it reads no usable
/// outer position (it mentions another local, a LET definition, a primed or
/// action construct, or the innermost slot 0).
impl Interp {
    fn guard_mask(&self, e: &Expr, slots: &[LocalId]) -> Option<u32> {
        let mut mask = 0;
        if !self.mask_in(e, slots, &mut Vec::new(), &mut mask) {
            return None;
        }
        (mask & 1 == 0).then_some(mask)
    }

    fn mask_in(&self, e: &Expr, slots: &[LocalId], bound: &mut Vec<LocalId>, mask: &mut u32) -> bool {
        match &*e.kind {
            ExprKind::Local(l) => match slots.iter().position(|s| s == l) {
                Some(i) => {
                    *mask |= 1 << i;
                    true
                }
                None => bound.contains(l),
            },
            // (A LET definition's body may capture the bound variables around
            // it, so it is opaque here.)
            ExprKind::Apply { op: OpRef::Def(d), .. } | ExprKind::OpArg(OpRef::Def(d)) if self.prog.def_is_let(*d) => false,
            ExprKind::At | ExprKind::InstVar { .. } | ExprKind::Let { .. } | ExprKind::QuantUnbounded { .. } => false,
            ExprKind::Quant { bounds, body, .. } => {
                if !bounds.iter().all(|b| self.mask_in(&b.set, slots, bound, mask)) {
                    return false;
                }
                let n = bound.len();
                for b in bounds {
                    bound.extend(b.vars.locals());
                }
                let ok = self.mask_in(body, slots, bound, mask);
                bound.truncate(n);
                ok
            }
            ExprKind::Choose { vars, set, body } => {
                if let Some(set) = set {
                    if !self.mask_in(set, slots, bound, mask) {
                        return false;
                    }
                }
                let n = bound.len();
                bound.extend(vars.locals());
                let ok = self.mask_in(body, slots, bound, mask);
                bound.truncate(n);
                ok
            }
            ExprKind::SetFilter { bound: b, pred } => {
                if !self.mask_in(&b.set, slots, bound, mask) {
                    return false;
                }
                let n = bound.len();
                bound.extend(b.vars.locals());
                let ok = self.mask_in(pred, slots, bound, mask);
                bound.truncate(n);
                ok
            }
            ExprKind::SetMap { expr, bounds } | ExprKind::FnConstruct { bounds, body: expr } => {
                if !bounds.iter().all(|b| self.mask_in(&b.set, slots, bound, mask)) {
                    return false;
                }
                let n = bound.len();
                for b in bounds {
                    bound.extend(b.vars.locals());
                }
                let ok = self.mask_in(expr, slots, bound, mask);
                bound.truncate(n);
                ok
            }
            ExprKind::Lambda { params, body } => {
                let n = bound.len();
                bound.extend(params);
                let ok = self.mask_in(body, slots, bound, mask);
                bound.truncate(n);
                ok
            }
            _ => {
                let mut ok = true;
                tlx_sema::visit::children(e, &mut |c| ok = ok && self.mask_in(c, slots, bound, mask));
                ok
            }
        }
    }
}

/// One evaluation's guard cache: the cacheable conjuncts that passed the
/// effect checks, and their cached values.
struct GuardRun {
    active: Vec<Option<ActiveGuard>>,
    /// The binder local of each slot (`binder_slots`), to read the values an
    /// outer guard depends on.
    slots: Vec<LocalId>,
    cache: GuardCache,
}

impl GuardRun {
    fn new(active: Vec<Option<ActiveGuard>>, slots: Vec<LocalId>) -> GuardRun {
        let cache = GuardCache::new(active.len());
        GuardRun { active, slots, cache }
    }
}

/// Whether every value the conjunct reads through its binder slots is free of
/// lazy callables (`value_has_lazy_callable`): a bound domain may hand the
/// binder a lazy function or custom lazy set whose application has effects.
fn outer_values_are_plain(slots: &[LocalId], mask: u32, env: &Env) -> bool {
    (0..slots.len())
        .filter(|i| mask & (1 << i) != 0)
        .all(|i| matches!(env.lookup(slots[i]), Some(Binding::Val(v)) if !crate::subsetfilter::value_has_lazy_callable(v, 0)))
}

/// The cached `bool` of each plan conjunct and the binder position of the
/// outer slots it reads (an empty range compares equal for a guard that reads
/// no binder at all, so it is reused for the whole quantifier).
struct GuardCache {
    entries: Vec<Option<([usize; SLOTS], bool)>>,
}

impl GuardCache {
    fn new(n: usize) -> GuardCache {
        GuardCache { entries: vec![None; n] }
    }

    fn get(&self, k: usize, slot: usize, pos: &[usize]) -> Option<bool> {
        let (snapshot, b) = self.entries.get(k)?.as_ref()?;
        (snapshot[1..=slot] == pos[1..=slot]).then_some(*b)
    }

    fn put(&mut self, k: usize, pos: &[usize], b: bool) {
        let mut snapshot = [0; SLOTS];
        let n = pos.len().min(SLOTS);
        snapshot[..n].copy_from_slice(&pos[..n]);
        self.entries[k] = Some((snapshot, b));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_sema::hir::RootSymbol;
    use tlx_value::Value;

    /// The compiled body of `name` in a one-definition module.
    fn def_body(source: &str, name: &str) -> (Arc<Interp>, Expr) {
        let dir = tlx_testkit::TempDir::new("quant_plan");
        let path = dir.write("QuantPlan.tla", source);
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let Some(RootSymbol::Def(def)) = prog.lookup_root(name) else { panic!("{name}") };
        let DefKind::Op(body) = &prog.defs[def.idx()].kind else { panic!("body") };
        let body = body.clone();
        (Interp::new(prog, Default::default()).unwrap(), body)
    }

    /// A foreign copy of `e` (no arena id) makes the walker evaluate it, which
    /// is the reference semantics (no compiled tier, no guard cache).
    pub(super) fn walked(e: &Expr) -> Expr {
        Expr::new(e.kind.as_ref().clone(), e.span)
    }

    fn plan_slots(plan: &QuantGuards) -> Vec<Option<usize>> {
        plan.guards.iter().map(|g| g.as_ref().map(|g| g.slot)).collect()
    }

    #[test]
    fn plan_caches_only_conjuncts_that_read_outer_slots() {
        let (ip, body) = def_body(
            "---- MODULE QuantPlan ----\n\
             EXTENDS Naturals\n\
             VARIABLE v\n\
             S == 1..3\n\
             \\* A variable keeps the quantifier out of the closed/hoisted path.\n\
             Inv ==\n\
                 \\A i, j, k \\in S :\n\
                     /\\ i > 0\n\
                     /\\ j > 1\n\
                     /\\ k > 2\n\
                     /\\ i # k\n\
                     => v = v\n\
             ====\n",
            "Inv",
        );
        let code = ip.code_of(&body).expect("an arena expression");
        let Node::Quant(_, _, _, Some(plan)) = &code.node else { panic!("a guard plan") };
        // The innermost binder (`i`) and the mixed `i # k` cannot be cached;
        // the outer-only conjuncts can (with their deepest slot).
        assert_eq!(plan_slots(plan), vec![None, Some(1), Some(2), None]);
        let ExprKind::Quant { bounds, .. } = &*body.kind else { panic!("quant") };
        // The conjuncts are pure in the current environment, so the plan
        // activates.
        let slots = binder_slots(bounds).expect("three slots");
        let active = ip.active_guards(&slots, plan, &Env::default(), &Ctx::NONE).expect("active guards");
        assert_eq!(active.iter().map(|g| g.map(|g| g.slot)).collect::<Vec<_>>(), vec![None, Some(1), Some(2), None]);
    }

    #[test]
    fn a_cached_guard_is_reused_until_its_outer_slots_move() {
        let (ip, _) = def_body("---- MODULE QuantPlan ----\nOp == TRUE\n====\n", "Op");
        let literal = |b: bool| Code { node: Node::Lit(Value::Bool(b)), span: Span::default() };
        // Both conjuncts would evaluate to `true`; the cached `false` at
        // conjunct 0 shows whether the evaluation consults the cache.
        let cs = [literal(true), literal(true)];
        let slots = vec![LocalId(0), LocalId(1), LocalId(2)];
        let mut run = GuardRun::new(vec![Some(ActiveGuard { slot: 1, mask: 2 }), None], slots);
        let eval = |run: &mut GuardRun, pos: &[usize]| ip.exec_conjuncts(&cs, run, pos, &Env::default(), &Ctx::NONE);
        run.cache.put(0, &[0, 0, 0], false);
        // The cached value is reused while the outer slots it reads hold,
        // including when only the innermost binder moves.
        assert!(!eval(&mut run, &[0, 0, 0]).unwrap());
        assert!(!eval(&mut run, &[2, 0, 0]).unwrap());
        // The outer slot moved: the stale value is dropped and the conjunct is
        // evaluated again.
        assert!(eval(&mut run, &[0, 1, 0]).unwrap());
    }

    #[test]
    fn two_binder_plan_caches_outer_guard_and_invalidates_when_outer_moves() {
        let (ip, body) = def_body(
            "---- MODULE QuantPlan ----\n\
             EXTENDS Naturals\n\
             VARIABLE v\n\
             S == 1..3\n\
             Inv ==\n\
                 \\A i \\in S, j \\in S :\n\
                     /\\ i > 0\n\
                     /\\ j > 1\n\
                     => v = v\n\
             ====\n",
            "Inv",
        );
        let code = ip.code_of(&body).expect("an arena expression");
        let Node::Quant(_, _, _, Some(plan)) = &code.node else { panic!("expected 2-binder guard plan") };
        assert_eq!(plan_slots(plan), vec![None, Some(1)]);
        let ExprKind::Quant { bounds, .. } = &*body.kind else { panic!("quant") };
        let slots = binder_slots(bounds).expect("two slots");
        let active = ip.active_guards(&slots, plan, &Env::default(), &Ctx::NONE).expect("active 2-binder guards");
        assert_eq!(active.iter().map(|g| g.map(|g| g.slot)).collect::<Vec<_>>(), vec![None, Some(1)]);

        // Cache reuses across slot-0 moves and invalidates on slot-1 move.
        let literal = |b: bool| Code { node: Node::Lit(Value::Bool(b)), span: Span::default() };
        let cs = [literal(true), literal(true)];
        let mut run = GuardRun::new(vec![None, Some(ActiveGuard { slot: 1, mask: 2 })], vec![LocalId(0), LocalId(1)]);
        let eval = |run: &mut GuardRun, pos: &[usize]| ip.exec_conjuncts(&cs, run, pos, &Env::default(), &Ctx::NONE);
        run.cache.put(1, &[0, 0], false);
        assert!(!eval(&mut run, &[0, 0]).unwrap());
        assert!(!eval(&mut run, &[2, 0]).unwrap());
        assert!(eval(&mut run, &[0, 1]).unwrap());
    }
}

#[cfg(test)]
mod lazy_tests {
    use super::*;
    use tlx_sema::hir::RootSymbol;
    use tlx_value::Value;

    const GUARDS: &str = "---- MODULE QuantGuards2 ----\n\
        EXTENDS Naturals, TLC, TLCExt\n\
        VARIABLE f, v\n\
        Reset == TLCSet(1, 0)\n\
        LazyVal == [x \\in Nat |-> TLCSet(1, TLCGetOrDefault(1, 0) + 1) /\\ TLCGetOrDefault(1, 0) = 1]\n\
        LazyDom == {LazyVal}\n\
        Check(x) == f[x]\n\
        ByOperator == \\A i, j, k \\in {1, 2} : (i > 0 /\\ Check(j) /\\ k > 0) => (i = 1)\n\
        ByDomain == \\A i \\in {1, 2}, j \\in LazyDom, k \\in {1, 2} : (i > 0 /\\ j[1] /\\ k > 0) => (i = 1)\n\
        ====\n";

    fn bodies(names: &[&str]) -> (Arc<Interp>, Vec<Expr>) {
        let dir = tlx_testkit::TempDir::new("quant_lazy");
        let path = dir.write("QuantGuards2.tla", GUARDS);
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let mut out = Vec::new();
        for name in names {
            let Some(RootSymbol::Def(def)) = prog.lookup_root(name) else { panic!("{name}") };
            let DefKind::Op(body) = &prog.defs[def.idx()].kind else { panic!("body of {name}") };
            out.push(body.clone());
        }
        (Interp::new(prog, Default::default()).unwrap(), out)
    }

    fn reset(ip: &Arc<Interp>, reset: &Expr) {
        ip.eval(reset, &Env::default(), &Ctx::NONE).unwrap();
    }

    #[test]
    fn a_lazy_callable_in_the_state_is_not_cached() {
        let (ip, bodies) = bodies(&["Reset", "LazyVal", "ByOperator"]);
        let (reset_body, lazy_body, inv) = (&bodies[0], &bodies[1], &bodies[2]);
        let lazy = ip.eval(lazy_body, &Env::default(), &Ctx::NONE).unwrap();
        assert!(matches!(lazy, Value::LazyFcn(_)), "the test needs a lazy function value: {lazy}");
        let state = [lazy, Value::Int(0)];
        let cx = Ctx { s0: Some(&state), ..Ctx::NONE };
        reset(&ip, reset_body);
        let walked = ip.eval_tree(&super::tests::walked(inv), &Env::default(), &cx).unwrap();
        reset(&ip, reset_body);
        let compiled = ip.exec(ip.code_of(inv).expect("arena expr"), &Env::default(), &cx).unwrap();
        assert_eq!(walked, Value::Bool(true));
        assert_eq!(compiled, walked);
    }

    #[test]
    fn a_lazy_callable_in_a_bound_domain_is_not_cached() {
        let (ip, bodies) = bodies(&["Reset", "ByDomain"]);
        let (reset_body, inv) = (&bodies[0], &bodies[1]);
        let state = [Value::Set(Arc::from([])), Value::Int(0)];
        let cx = Ctx { s0: Some(&state), ..Ctx::NONE };
        reset(&ip, reset_body);
        let walked = ip.eval_tree(&super::tests::walked(inv), &Env::default(), &cx).unwrap();
        reset(&ip, reset_body);
        let compiled = ip.exec(ip.code_of(inv).expect("arena expr"), &Env::default(), &cx).unwrap();
        assert_eq!(walked, Value::Bool(true));
        assert_eq!(compiled, walked);
    }
}

#[cfg(test)]
mod let_tests {
    use super::*;
    use tlx_sema::hir::RootSymbol;
    use tlx_value::Value;

    const SPEC: &str = "---- MODULE QuantLet ----\n\
        EXTENDS Naturals, TLC, TLCExt\n\
        VARIABLE v\n\
        Reset == TLCSet(2, 0)\n\
        Op(p) ==\n\
            LET F(y) == p /\\ y > 0 IN\n\
            /\\ v' = v\n\
            /\\ \\A i, j, k \\in {1, 2} : (i > 0 /\\ F(j) /\\ k > 0) => (i = 1)\n\
        Next == Op(TLCSet(2, TLCGetOrDefault(2, 0) + 1) /\\ TLCGetOrDefault(2, 0) = 1)\n\
        ====\n";

    #[test]
    fn a_let_definition_called_from_a_guard_is_not_cached() {
        let dir = tlx_testkit::TempDir::new("quant_let");
        let path = dir.write("QuantLet.tla", SPEC);
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let mut body = |name: &str| -> Expr {
            let Some(RootSymbol::Def(def)) = prog.lookup_root(name) else { panic!("{name}") };
            let DefKind::Op(body) = &prog.defs[def.idx()].kind else { panic!("body of {name}") };
            body.clone()
        };
        let (reset, next) = (body("Reset"), body("Next"));
        let ip = Interp::new(prog, Default::default()).unwrap();
        let (s0, s1) = ([Value::Int(0)], [Some(Value::Int(0))]);
        let cx = Ctx { s0: Some(&s0), s1: Some(&s1), ..Ctx::NONE };
        let reset_it = || ip.eval(&reset, &Env::default(), &Ctx::NONE).unwrap();
        reset_it();
        let walked = ip.eval(&super::tests::walked(&next), &Env::default(), &cx).unwrap();
        reset_it();
        let compiled = ip.eval(&next, &Env::default(), &cx).unwrap();
        assert_eq!(walked, Value::Bool(true));
        assert_eq!(compiled, walked);
    }
}

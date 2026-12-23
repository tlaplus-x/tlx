//! `Env`-relative static expression queries built on top of the call-graph
//! tables and shared callee resolver in `interp/analysis`.

use std::collections::HashSet;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_value::Value;

use super::{ExprRef, PrimedVarPolicy, ResolvedTarget};
use crate::env::{Binding, Env, AT};
use crate::interp::{ConstVal, Interp};

/// Per-`Env` traversal state shared by `interp::analysis::expr_query` and
/// `eval::defer` walkers. Creating a fresh `EnvScope` whenever switching to a
/// different `Env` ensures shadowed locals, active `LET` recursion guards
/// (`seen_lets`), and verified-clean `LET` definitions (`clean_lets`) never
/// leak across environment boundaries.
///
/// The memo vectors are indexed by `in_enabled as usize` (`[0]` outside
/// `ENABLED`, `[1]` inside native `ENABLED`; single-mode walkers use `[0]`) so
/// action-level definitions proven clean inside `ENABLED` never leak to outer
/// siblings. Whenever `shadowed` grows within an `Env`, callers truncate both
/// `clean_lets` slots back to their pre-shadow lengths on exit so `LET`
/// definitions that only appear clean under extra shadowed locals never leak to
/// outer siblings.
pub(crate) struct EnvScope<T = ()> {
    pub(crate) shadowed: Vec<LocalId>,
    pub(crate) seen_lets: [Vec<DefId>; 2],
    pub(crate) clean_lets: [Vec<(DefId, T)>; 2],
    /// Unshadowed locals in this `Env` already verified during the current
    /// traversal (separated by `in_enabled as usize`), preventing exponential
    /// rescans when `LET` definitions reference the same `Binding::Name` local
    /// multiple times (e.g. `T == S \ {w}` where `w == CHOOSE x \in S : TRUE`).
    pub(crate) clean_locals: [Vec<(LocalId, T)>; 2],
}

impl<T> Default for EnvScope<T> {
    fn default() -> Self {
        Self {
            shadowed: Vec::new(),
            seen_lets: [Vec::new(), Vec::new()],
            clean_lets: [Vec::new(), Vec::new()],
            clean_locals: [Vec::new(), Vec::new()],
        }
    }
}

impl<T: Copy> EnvScope<T> {
    pub(crate) fn with_shadowed(locals: &[LocalId]) -> Self {
        Self { shadowed: locals.to_vec(), ..Self::default() }
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.shadowed.clear();
        self.seen_lets[0].clear();
        self.seen_lets[1].clear();
        self.clean_lets[0].clear();
        self.clean_lets[1].clear();
        self.clean_locals[0].clear();
        self.clean_locals[1].clear();
    }

    #[inline]
    fn marks_of(clean_lets: &[Vec<(DefId, T)>; 2]) -> [usize; 2] {
        [clean_lets[0].len(), clean_lets[1].len()]
    }

    #[inline]
    fn truncate_of(clean_lets: &mut [Vec<(DefId, T)>; 2], marks: [usize; 2]) {
        clean_lets[0].truncate(marks[0]);
        clean_lets[1].truncate(marks[1]);
    }

    #[inline]
    pub(crate) fn lookup_clean_let(&self, mode: usize, d: DefId) -> Option<T> {
        self.clean_lets[mode].iter().find_map(|&(id, v)| (id == d).then_some(v))
    }

    #[inline]
    pub(crate) fn lookup_clean_local(&self, mode: usize, l: LocalId) -> Option<T> {
        self.clean_locals[mode].iter().find_map(|&(id, v)| (id == l).then_some(v))
    }

    /// Visit direct scoped children of `e`, returning `true` as soon as
    /// `pred` returns `true` for any child. Handles `ExprKind::Except` by
    /// visiting `base` and key index expressions in the current scope and
    /// shadowing [`AT`] only while visiting each update value. Truncates both
    /// `clean_lets` slots whenever a child introduces extra shadowed locals so
    /// shadow-dependent clean-LET entries never leak to outer siblings
    /// (`clean_locals` only records unshadowed lookups whose cross-environment
    /// walks use fresh `EnvScope`s, so it is shadow-independent within this
    /// `Env`).
    pub(crate) fn any_scoped_child(&mut self, e: &Expr, mut pred: impl FnMut(&Expr, &mut EnvScope<T>) -> bool) -> bool {
        if let ExprKind::Except { base, updates } = &*e.kind {
            if pred(base, self) {
                return true;
            }
            for (keys, val) in updates {
                for k in keys {
                    if let ExceptKey::Index(ix) = k {
                        for x in ix {
                            if pred(x, self) {
                                return true;
                            }
                        }
                    }
                }
                self.shadowed.push(AT);
                let clean_marks = Self::marks_of(&self.clean_lets);
                let hit = pred(val, self);
                Self::truncate_of(&mut self.clean_lets, clean_marks);
                self.shadowed.pop();
                if hit {
                    return true;
                }
            }
            return false;
        }
        let base_shadowed = self.shadowed.len();
        !tlx_sema::visit::for_each_scoped_child(e, &mut self.shadowed, &mut |c, sh| {
            let grew = sh.len() > base_shadowed;
            let clean_lets_marks = Self::marks_of(&self.clean_lets);
            let mut child_scope = EnvScope {
                shadowed: std::mem::take(sh),
                seen_lets: std::mem::take(&mut self.seen_lets),
                clean_lets: std::mem::take(&mut self.clean_lets),
                clean_locals: std::mem::take(&mut self.clean_locals),
            };
            let hit = pred(c, &mut child_scope);
            *sh = child_scope.shadowed;
            self.seen_lets = child_scope.seen_lets;
            self.clean_lets = child_scope.clean_lets;
            self.clean_locals = child_scope.clean_locals;
            if grew {
                Self::truncate_of(&mut self.clean_lets, clean_lets_marks);
            }
            !hit
        })
    }

    /// Visit the expressions of `def` (`DefKind::Op(body)` or
    /// `DefKind::Fn { bounds, body }`) under `def.params` and sequential
    /// function-bound shadowing (`b.set` is visited before `b.vars` are
    /// shadowed), returning `Some(true)` as soon as `pred` returns `true`,
    /// `Some(false)` if every expression returned `false`, or `None` for
    /// `DefKind::Pending`.
    ///
    /// Restores `self.shadowed` and, whenever `def` introduced parameter or
    /// function-bound shadowing, truncates both `clean_lets` slots back to
    /// their pre-call lengths on exit so shadow-dependent `LET` entries never
    /// leak to outer siblings.
    pub(crate) fn any_scoped_def_expr<'e>(
        &mut self,
        def: &'e Def,
        mut pred: impl FnMut(&'e Expr, &mut EnvScope<T>) -> bool,
    ) -> Option<bool> {
        let mark = self.shadowed.len();
        let clean_marks = Self::marks_of(&self.clean_lets);
        self.shadowed.extend_from_slice(&def.params);
        let res = match &def.kind {
            DefKind::Op(body) => Some(pred(body, self)),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if pred(&b.set, self) {
                        hit = true;
                        break;
                    }
                    self.shadowed.extend_from_slice(b.vars.locals());
                }
                Some(hit || pred(body, self))
            }
            DefKind::Pending => None,
        };
        let grew = self.shadowed.len() > mark;
        self.shadowed.truncate(mark);
        if grew {
            Self::truncate_of(&mut self.clean_lets, clean_marks);
        }
        res
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExprQueryMode {
    /// Constant-level (TLC level 0), deterministic, and effect-free.
    Constant,
    /// Strictly deterministic and effect-free across user operators (permits
    /// state variables for a fixed snapshot while rejecting `InstVar`,
    /// `def_by_name`, `def_effectful_strict`, and lazy callables).
    StrictlyEffectFree,
}

impl Interp {
    /// Whether `e` has the same value wherever it is evaluated: constant-level
    /// and deterministic (`is_constant_in`), and it mentions no bound
    /// variable or operator parameter, directly or through a LET definition
    /// (whose body may refer to the bound variables around it).
    pub(crate) fn is_closed_constant(&self, e: &Expr) -> bool {
        fn closed(ip: &Interp, e: &Expr) -> bool {
            let here = match &*e.kind {
                ExprKind::Local(_) | ExprKind::At | ExprKind::Var(_) | ExprKind::Let { .. } | ExprKind::Lambda { .. } => false,
                ExprKind::Apply { op: OpRef::Param(_), .. } | ExprKind::OpArg(OpRef::Param(_)) => false,
                ExprKind::Apply { op: OpRef::Def(d), .. } | ExprKind::OpArg(OpRef::Def(d)) => !ip.prog.def_is_let(*d),
                _ => true,
            };
            let mut ok = here;
            tlx_sema::visit::children(e, &mut |c| ok = ok && closed(ip, c));
            ok
        }
        closed(self, e) && self.is_constant_in(e, &Env::default())
    }

    /// Whether `e`, in `env`, is constant-level (TLC: level 0): it mentions
    /// no variable, prime, ENABLED, action or temporal operator and nothing
    /// nondeterministic or effectful, neither directly nor through
    /// definitions, `LET` bindings, `@`, or by-name arguments bound in `env`.
    pub(crate) fn is_constant_in(&self, e: &Expr, env: &Env) -> bool {
        self.expr_query_in(e, env, ExprQueryMode::Constant)
    }

    fn expr_query_in(&self, e: &Expr, env: &Env, mode: ExprQueryMode) -> bool {
        // Follow cross-environment `Binding::Name` / `Binding::Thunk` chains on
        // an explicit heap worklist deduplicated by `(expr_ptr, env_ptr)` so
        // both `is_constant_in` and `is_strictly_effect_free_in` resolve
        // arbitrarily deep finite thunk chains (e.g. recursive temporal `IF`
        // guards up to `MAX_EXPANSION_DEPTH = 2000`) and diamond thunk DAGs in
        // O(1) Rust stack and linear time in reachable `(Expr, Env)` nodes.
        // `Env` chains are strictly acyclic DAGs, and syntactic `LET` cycles
        // are broken per-`Env` by `seen_lets`.
        let mut work: Vec<(&Expr, &Env)> = Vec::new();
        let mut scope = EnvScope::<bool>::default();
        let mut hit_cycle = false;
        if !self.expr_query_walk(e, env, &mut scope, &mut hit_cycle, mode, &mut work) {
            return false;
        }
        if work.is_empty() {
            return true;
        }
        let mut seen = HashSet::new();
        seen.insert((e as *const Expr as usize, env.ptr_id()));
        while let Some((cur_e, cur_env)) = work.pop() {
            if !seen.insert((cur_e as *const Expr as usize, cur_env.ptr_id())) {
                continue;
            }
            scope.clear();
            hit_cycle = false;
            if !self.expr_query_walk(cur_e, cur_env, &mut scope, &mut hit_cycle, mode, &mut work) {
                return false;
            }
        }
        true
    }

    fn query_value_ok(&self, v: &Value, mode: ExprQueryMode) -> bool {
        match mode {
            ExprQueryMode::Constant => !self.value_may_have_effects(v),
            ExprQueryMode::StrictlyEffectFree => !v.has_lazy_callable(),
        }
    }

    fn query_local<'a>(
        &'a self,
        id: LocalId,
        allow_unbound: bool,
        env: &'a Env,
        scope: &mut EnvScope<bool>,
        mode: ExprQueryMode,
        work: &mut Vec<(&'a Expr, &'a Env)>,
    ) -> bool {
        if scope.shadowed.contains(&id) {
            return true;
        }
        if let Some(cached) = scope.lookup_clean_local(0, id) {
            return cached;
        }
        let ok = match env.lookup(id) {
            None => allow_unbound,
            Some(Binding::Val(v)) => self.query_value_ok(v, mode),
            Some(b) => match b.by_name(&self.prog) {
                Some((a, aenv)) => {
                    work.push((a, aenv));
                    true
                }
                None => false,
            },
        };
        if ok {
            scope.clean_locals[0].push((id, true));
        }
        ok
    }

    fn query_target<'a>(
        &'a self,
        target: ResolvedTarget<'a>,
        env: &'a Env,
        scope: &mut EnvScope<bool>,
        hit_cycle: &mut bool,
        mode: ExprQueryMode,
        work: &mut Vec<(&'a Expr, &'a Env)>,
    ) -> bool {
        match target {
            ResolvedTarget::Value(v) => self.query_value_ok(v, mode),
            ResolvedTarget::Builtin(b) => self.constant_level_builtin(b),
            ResolvedTarget::Def(d) => {
                if self.prog.def_is_let(d) {
                    return self.query_let_def(d, env, scope, hit_cycle, mode, work);
                }
                match mode {
                    ExprQueryMode::Constant => self.def_pure[d.idx()],
                    ExprQueryMode::StrictlyEffectFree => !self.def_effectful_strict[d.idx()] && !self.def_by_name[d.idx()],
                }
            }
        }
    }

    fn query_let_def<'a>(
        &'a self,
        d: DefId,
        env: &'a Env,
        scope: &mut EnvScope<bool>,
        hit_cycle: &mut bool,
        mode: ExprQueryMode,
        work: &mut Vec<(&'a Expr, &'a Env)>,
    ) -> bool {
        if let Some(cached) = scope.lookup_clean_let(0, d) {
            return cached;
        }
        if scope.seen_lets[0].contains(&d) {
            *hit_cycle = true;
            return true;
        }
        let prev_cycle = *hit_cycle;
        *hit_cycle = false;
        scope.seen_lets[0].push(d);
        let ok = scope
            .any_scoped_def_expr(&self.prog.defs[d.idx()], |e, s| !self.expr_query_walk(e, env, s, hit_cycle, mode, work))
            .is_some_and(|failed| !failed);
        scope.seen_lets[0].pop();
        let local_cycle = *hit_cycle;
        let closed = scope.seen_lets[0].is_empty();
        *hit_cycle = prev_cycle || (local_cycle && !closed);
        if !local_cycle || closed || !ok {
            scope.clean_lets[0].push((d, ok));
        }
        ok
    }

    fn expr_query_walk<'a>(
        &'a self,
        e: &Expr,
        env: &'a Env,
        scope: &mut EnvScope<bool>,
        hit_cycle: &mut bool,
        mode: ExprQueryMode,
        work: &mut Vec<(&'a Expr, &'a Env)>,
    ) -> bool {
        match &*e.kind {
            ExprKind::Var(_) => mode == ExprQueryMode::StrictlyEffectFree,
            ExprKind::InstVar { .. }
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::TemporalQuant { .. } => false,
            ExprKind::Local(id) => self.query_local(*id, true, env, scope, mode, work),
            ExprKind::At => self.query_local(AT, false, env, scope, mode, work),
            ExprKind::Let { defs, body } => {
                defs.iter().all(|d| self.query_target(self.resolve_def_target(*d), env, scope, hit_cycle, mode, work))
                    && self.expr_query_walk(body, env, scope, hit_cycle, mode, work)
            }
            _ => {
                let here = match self.expr_ref(e) {
                    Some(ExprRef::Def(d)) => self.query_target(self.resolve_def_target(d), env, scope, hit_cycle, mode, work),
                    Some(ExprRef::Builtin(b)) => self.query_target(self.resolve_builtin_target(b), env, scope, hit_cycle, mode, work),
                    Some(ExprRef::ConstValue(v)) => self.query_value_ok(v, mode),
                    Some(ExprRef::Param) => false,
                    Some(ExprRef::OpaqueConst(cv)) => match mode {
                        ExprQueryMode::Constant => match cv {
                            None => true,
                            Some(ConstVal::Table(rows)) => {
                                !self.program_has_effects
                                    || !rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(Value::has_lazy_callable))
                            }
                            Some(ConstVal::Op(OpRef::Param(_))) => false,
                            Some(_) => true,
                        },
                        ExprQueryMode::StrictlyEffectFree => false,
                    },
                    None => true,
                };
                if !here {
                    return false;
                }
                !scope.any_scoped_child(e, |c, s| !self.expr_query_walk(c, env, s, hit_cycle, mode, work))
            }
        }
    }

    /// Whether `e`, in `env`, is deterministic and free of side effects,
    /// higher-order operator parameters, and action/temporal constructs.
    /// Unlike `is_constant_in`, state variables are permitted (for a fixed
    /// evaluation snapshot `Ctx`), and `primed` controls whether `Prime` over
    /// already-assigned next-state variables is allowed.
    pub(crate) fn is_effect_free_in(&self, e: &Expr, env: &crate::env::Env, primed: PrimedVarPolicy<'_>) -> bool {
        fn check(ip: &Interp, e: &Expr, env: &crate::env::Env, primed: PrimedVarPolicy<'_>, in_prime: bool, depth: usize) -> bool {
            if depth > 16 {
                return false;
            }
            // Only inspect calls whose implementation is known here. User
            // operators and LET bodies can force captured lazy values, including
            // cached constants, or invoke higher-order parameters.
            let builtin = |op| ip.builtin_override(op).is_none() && ip.constant_level_builtin(op);
            if let PrimedVarPolicy::AllowAssignedExcept { exclude, s1 } = primed {
                match &*e.kind {
                    ExprKind::Builtin { op: B::Prime, args } if !in_prime && args.len() == 1 && ip.builtin_override(B::Prime).is_none() => {
                        return check(ip, &args[0], env, primed, true, depth);
                    }
                    ExprKind::Var(w) => return !in_prime || (*w != exclude && s1.get(w.idx()).is_some_and(Option::is_some)),
                    ExprKind::InstVar { .. } => return false,
                    _ => {}
                }
            }
            let here = match &*e.kind {
                ExprKind::Apply { op: OpRef::Def(d), .. } | ExprKind::OpArg(OpRef::Def(d)) => {
                    !ip.has_def_value(*d) && ip.redirect_def(*d) == *d && ip.prog.defs[d.idx()].builtin.is_some_and(builtin)
                }
                ExprKind::Const(c) => matches!(ip.consts[c.idx()], Some(ConstVal::Value(_))),
                ExprKind::Apply { op: OpRef::Const(_), .. } | ExprKind::OpArg(OpRef::Const(_)) | ExprKind::Let { .. } => false,
                ExprKind::Local(id) => match env.lookup(*id) {
                    None | Some(crate::env::Binding::Val(_)) => true,
                    Some(b) => match b.by_name(&ip.prog) {
                        Some((a, aenv)) => check(ip, a, aenv, primed, in_prime, depth + 1),
                        None => false,
                    },
                },
                ExprKind::Apply { op: OpRef::Param(_), .. }
                | ExprKind::OpArg(OpRef::Param(_))
                | ExprKind::BoxAction { .. }
                | ExprKind::AngleAction { .. }
                | ExprKind::Fairness { .. }
                | ExprKind::TemporalQuant { .. } => false,
                ExprKind::Builtin { op, .. } | ExprKind::Apply { op: OpRef::Builtin(op), .. } | ExprKind::OpArg(OpRef::Builtin(op)) => {
                    builtin(*op)
                }
                _ => true,
            };
            if !here {
                return false;
            }
            let mut ok = true;
            tlx_sema::visit::children(e, &mut |c| ok = ok && check(ip, c, env, primed, in_prime, depth));
            ok
        }
        check(self, e, env, primed, false, 0)
    }

    /// Whether `e` is statically a materialized, finite, non-streamed set:
    /// a set literal, an interval, a cfg-bound set value, or a constant-level
    /// definition resolving to one. Anything not proven finite here (a state
    /// variable, a lazy filter, a `SUBSET`/`kSubset` value, a function
    /// application) may stream or be lazily materialized at runtime, so
    /// unused-binder elision must retain it: both tiers then enumerate the
    /// domain exactly as TLC does.
    pub fn bound_is_static_finite(&self, e: &Expr) -> bool {
        self.static_finite(e, &mut std::collections::HashSet::new(), 0)
    }

    fn static_finite(&self, e: &Expr, seen: &mut std::collections::HashSet<DefId>, depth: usize) -> bool {
        use tlx_value::ops::BoundKind;
        if depth > 8 {
            return false;
        }
        match &*e.kind {
            ExprKind::SetEnum(_) => true,
            ExprKind::Builtin { op: B::DotDot, .. } | ExprKind::Apply { op: OpRef::Builtin(B::DotDot), .. } => true,
            ExprKind::Builtin { op: B::Subset | B::KSubset, .. } | ExprKind::Apply { op: OpRef::Builtin(B::Subset | B::KSubset), .. } => {
                false
            }
            ExprKind::Const(c) => match &self.consts[c.idx()] {
                Some(ConstVal::Value(v)) => v.is_set() && tlx_value::ops::bound_kind(v) != BoundKind::Stream,
                Some(ConstVal::Def(d) | ConstVal::Op(OpRef::Def(d))) => self.static_finite_def(*d, seen, depth),
                _ => false,
            },
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => self.static_finite_def(*d, seen, depth),
            ExprKind::Apply { op: OpRef::Const(c), args } if args.is_empty() => match self.const_op_ref(*c) {
                Some(OpRef::Def(d)) => self.static_finite_def(d, seen, depth),
                _ => false,
            },
            _ => false,
        }
    }

    fn static_finite_def(&self, d: DefId, seen: &mut std::collections::HashSet<DefId>, depth: usize) -> bool {
        use tlx_value::ops::BoundKind;
        let d = self.redirect_def(d);
        if !seen.insert(d) {
            return false;
        }
        if let Some(v) = self.def_value.get(&d) {
            return v.is_set() && tlx_value::ops::bound_kind(v) != BoundKind::Stream;
        }
        let def = &self.prog.defs[d.idx()];
        if !def.params.is_empty() || !self.def_const[d.idx()] {
            return false;
        }
        match &def.kind {
            DefKind::Op(b) => self.static_finite(b, seen, depth + 1),
            DefKind::Fn { .. } | DefKind::Pending => false,
        }
    }

    /// Whether `e`, in `env`, is strictly deterministic and effect-free across
    /// user-defined operators (via `def_effectful_strict`, which also tracks
    /// volatile builtins inside `def_const` and `builtin_override`s) and
    /// `LET` definitions capturing `env` bindings. Permits state variables for
    /// a fixed evaluation snapshot `Ctx`, while rejecting higher-order operator
    /// parameters, action/temporal constructs, `InstVar`, unbound/impure `@`,
    /// and lazy callables captured in runtime values (`Value::has_lazy_callable`).
    pub(crate) fn is_strictly_effect_free_in(&self, e: &Expr, env: &Env) -> bool {
        self.expr_query_in(e, env, ExprQueryMode::StrictlyEffectFree)
    }

    /// A deterministic state argument can retain its unprimed value while
    /// keeping its expression for a later prime. Be conservative about
    /// higher-order calls and LET definitions with captured bindings.
    pub(crate) fn state_argument_in(&self, e: &Expr, env: &crate::env::Env) -> bool {
        use crate::env::Binding;
        let def = |d: DefId| {
            let d = self.redirect_def(d);
            self.def_value.contains_key(&d) || (!self.def_by_name[d.idx()] && !self.def_effectful[d.idx()] && !self.prog.def_is_let(d))
        };
        let here = match &*e.kind {
            ExprKind::Apply { op: OpRef::Def(d), .. } => def(*d),
            ExprKind::Const(c) | ExprKind::Apply { op: OpRef::Const(c), .. } => match &self.consts[c.idx()] {
                Some(ConstVal::Def(d) | ConstVal::Op(OpRef::Def(d))) => def(*d),
                Some(ConstVal::Op(_)) => false,
                _ => true,
            },
            ExprKind::Local(id) => match env.lookup(*id) {
                Some(Binding::Val(v)) => !matches!(v, tlx_value::Value::LazyFcn(_) | tlx_value::Value::LazySet(_)),
                Some(Binding::Thunk(t))
                    if t.memo.as_ref().is_some_and(|m| m.proven_purity() != Some(crate::env::DeferPurity::FrameAction)) =>
                {
                    true
                }
                Some(b) => b.by_name(&self.prog).is_some_and(|(a, aenv)| self.state_argument_in(a, aenv)),
                None => false,
            },
            ExprKind::Apply { op: OpRef::Param(_), .. }
            | ExprKind::Lambda { .. }
            | ExprKind::OpArg(_)
            | ExprKind::Let { .. }
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::TemporalQuant { .. } => false,
            ExprKind::Builtin { op, .. } | ExprKind::Apply { op: OpRef::Builtin(op), .. } => self.constant_level_builtin(*op),
            _ => true,
        };
        let mut ok = here;
        tlx_sema::visit::children(e, &mut |c| ok = ok && self.state_argument_in(c, env));
        ok
    }

    /// Whether `TLCCache(expr, closure)` is semantically recomputable on
    /// eviction: evicting and re-evaluating `expr` at an equal `closure` value
    /// can neither execute side effects nor produce a representation-different
    /// result observable directly or via downstream callers (`ToString`, etc.,
    /// `CODE-09`).
    ///
    /// Sufficient conditions:
    /// 1. `expr` is strictly effect-free, has no state variables (`Var`,
    ///    `InstVar`), `LET` definitions, `At`, `Lambda`, or operator
    ///    parameters, and references only non-LET `def_pure &&
    ///    !def_effectful_strict` definitions and `constant_level_builtin`
    ///    builtins.
    /// 2. Every free `LocalId` in `expr` is structurally exposed by an
    ///    injective `closure` expression (`Local`, `Tuple`, `Record`) AND bound
    ///    in `env` to an atomic scalar `Binding::Val(v)` with a unique TLA+
    ///    representation (`Bool`, `Int`, `Str`, `ModelValue`), so any equal
    ///    `closure` value guarantees representation-identical inputs for every
    ///    free local `expr` can observe (preventing e.g. `1..2` vs `{1, 2}`
    ///    from changing `Show(k) == ToString(k)` or `ToString(TLCCache(k, k))`).
    pub(crate) fn tlc_cache_recomputable(&self, expr: &Expr, closure: &Expr, env: &crate::env::Env) -> bool {
        fn is_unique_repr(v: &tlx_value::Value) -> bool {
            matches!(v, tlx_value::Value::Bool(_) | tlx_value::Value::Int(_) | tlx_value::Value::Str(_) | tlx_value::Value::ModelValue(_))
        }

        fn collect_exposed_locals(e: &Expr, out: &mut Vec<LocalId>) {
            match &*e.kind {
                ExprKind::Local(l) => out.push(*l),
                ExprKind::Tuple(es) => {
                    for elem in es {
                        collect_exposed_locals(elem, out);
                    }
                }
                ExprKind::Record(fs) => {
                    for (_, val) in fs {
                        collect_exposed_locals(val, out);
                    }
                }
                _ => {}
            }
        }

        fn check(ip: &Interp, e: &Expr, env: &crate::env::Env, exposed: &[LocalId], shadowed: &mut Vec<LocalId>) -> bool {
            let check_target = |t: ResolvedTarget<'_>| match t {
                ResolvedTarget::Value(v) => !v.has_lazy_callable(),
                ResolvedTarget::Builtin(b) => ip.constant_level_builtin(b),
                ResolvedTarget::Def(d) => !ip.prog.def_is_let(d) && ip.def_pure[d.idx()] && !ip.def_effectful_strict[d.idx()],
            };
            let here = match &*e.kind {
                ExprKind::Local(l) => {
                    shadowed.contains(l)
                        || (exposed.contains(l) && matches!(env.lookup(*l), Some(crate::env::Binding::Val(v)) if is_unique_repr(v)))
                }
                ExprKind::At
                | ExprKind::Var(_)
                | ExprKind::InstVar { .. }
                | ExprKind::Let { .. }
                | ExprKind::Lambda { .. }
                | ExprKind::BoxAction { .. }
                | ExprKind::AngleAction { .. }
                | ExprKind::Fairness { .. }
                | ExprKind::TemporalQuant { .. } => false,
                _ => match ip.expr_ref(e) {
                    Some(ExprRef::Def(d)) => !ip.prog.def_is_let(d) && check_target(ip.resolve_def_target(d)),
                    Some(ExprRef::Builtin(b)) => check_target(ip.resolve_builtin_target(b)),
                    Some(ExprRef::ConstValue(v)) => !v.has_lazy_callable(),
                    Some(ExprRef::Param | ExprRef::OpaqueConst(_)) => false,
                    None => true,
                },
            };
            if !here {
                return false;
            }
            tlx_sema::visit::for_each_scoped_child(e, shadowed, &mut |child, shadowed| check(ip, child, env, exposed, shadowed))
        }

        let mut exposed = Vec::new();
        collect_exposed_locals(closure, &mut exposed);
        let mut shadowed = Vec::new();
        check(self, expr, env, &exposed, &mut shadowed)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_front::ast::Span;
    use tlx_front::cfg::Config;
    use tlx_sema::hir::{DefKind, Expr, ExprKind, LocalId};
    use tlx_sema::Program;
    use tlx_value::Value;

    use crate::env::{Binding, Env, AT};
    use crate::eval::Ctx;
    use crate::interp::Interp;

    fn load_interp(body: &str) -> Arc<Interp> {
        let dir = tlx_testkit::TempDir::new("expr-query-let-purity");
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        Interp::new(Program::load(&path, &[]).unwrap(), Config::default()).unwrap()
    }

    fn op_body<'a>(ip: &'a Interp, name: &str) -> (&'a Expr, &'a [LocalId]) {
        let d = ip.root_def(name).unwrap_or_else(|| panic!("missing def {name}"));
        let def = &ip.prog.defs[d.idx()];
        let DefKind::Op(e) = &def.kind else { panic!("{name} is not Op") };
        (e, &def.params)
    }

    #[test]
    fn let_capturing_by_name_state_or_effect_is_not_constant_or_effect_free() {
        let ip = load_interp(
            r#"EXTENDS Integers, TLC
VARIABLE x
UseInFn(a) == LET L == a IN [k \in 1..2 |-> L + k]
UseInFilter(a) == LET L == a IN {k \in 1..2 : L = k}
InnerLet(a) == [k \in 1..2 |-> LET L == a IN L + k]
MutualLet(a) == LET RECURSIVE A, B A == B B == A \/ (a = 1) IN A
ShadowParam(a) == LET F(p) == p + 1 IN [k \in 1..2 |-> F(k)]
StateExpr == x
EffectExpr == TLCSet(1, 2)
RandExpr == RandomElement({1, 2})
ConstExpr == 42
LazyFnExpr == [i \in 1..2 |-> i + 1]
"#,
        );
        let (state_e, _) = op_body(&ip, "StateExpr");
        let (eff_e, _) = op_body(&ip, "EffectExpr");
        let (rand_e, _) = op_body(&ip, "RandExpr");
        let (const_e, _) = op_body(&ip, "ConstExpr");
        let (lazy_e, _) = op_body(&ip, "LazyFnExpr");
        let lazy_val = ip.eval(lazy_e, &Env::default(), &Ctx::NONE.lazy(true)).unwrap();
        assert!(lazy_val.has_lazy_callable());

        // Inspect both the outer `Let` and the inner `[k \in 1..2 |-> L + k]` / `{k \in 1..2 : L = k}` body.
        fn extract_fn_or_filter_body(e: &Expr) -> &Expr {
            let inner = match &*e.kind {
                ExprKind::Let { body, .. } => body,
                _ => e,
            };
            match &*inner.kind {
                ExprKind::FnConstruct { body, .. } | ExprKind::SetFilter { pred: body, .. } => body,
                _ => inner,
            }
        }

        for name in ["UseInFn", "UseInFilter", "InnerLet", "MutualLet"] {
            let (outer, params) = op_body(&ip, name);
            let inner = extract_fn_or_filter_body(outer);
            let p = params[0];

            let env_state = Env::default().bind(p, ip.bind_by_name(state_e, &Env::default()));
            assert!(!ip.is_constant_in(outer, &env_state), "{name} outer with state arg must not be constant");
            assert!(!ip.is_constant_in(inner, &env_state), "{name} inner with state arg must not be constant");
            assert!(ip.is_strictly_effect_free_in(inner, &env_state), "{name} with state var stays effect-free");

            for (label, arg_e) in [("TLCSet", eff_e), ("RandomElement", rand_e)] {
                let env_eff = Env::default().bind(p, ip.bind_by_name(arg_e, &Env::default()));
                assert!(!ip.is_constant_in(outer, &env_eff), "{name} outer with {label} must not be constant");
                assert!(!ip.is_constant_in(inner, &env_eff), "{name} inner with {label} must not be constant");
                assert!(!ip.is_strictly_effect_free_in(outer, &env_eff), "{name} outer with {label} must not be effect-free");
                assert!(!ip.is_strictly_effect_free_in(inner, &env_eff), "{name} inner with {label} must not be effect-free");
            }

            let env_const = Env::default().bind(p, ip.bind_by_name(const_e, &Env::default()));
            assert!(ip.is_constant_in(inner, &env_const), "{name} with pure constant arg must stay constant");
            assert!(ip.is_strictly_effect_free_in(inner, &env_const), "{name} with pure constant arg must stay effect-free");

            let env_lazy = Env::default().bind_val(p, lazy_val.clone());
            assert!(
                !ip.is_strictly_effect_free_in(inner, &env_lazy),
                "{name} with Binding::Val(LazyFcn) must be rejected by is_strictly_effect_free_in"
            );
        }

        // Shadowed LET parameter must not observe outer effectful `a`.
        let (shadow_outer, shadow_params) = op_body(&ip, "ShadowParam");
        let shadow_inner = extract_fn_or_filter_body(shadow_outer);
        let env_eff = Env::default().bind(shadow_params[0], ip.bind_by_name(eff_e, &Env::default()));
        assert!(ip.is_constant_in(shadow_inner, &env_eff));
        assert!(ip.is_strictly_effect_free_in(shadow_inner, &env_eff));
    }

    #[test]
    fn at_expr_respects_except_scope_and_rejects_unbound_or_impure_bindings() {
        let ip = load_interp(
            r#"EXTENDS Integers, TLC
VARIABLE x
ExceptPure == [([i \in 1..2 |-> i]) EXCEPT ![1] = @ + 1]
ExceptImpureBase == [([i \in 1..2 |-> TLCSet(1, i)]) EXCEPT ![1] = @]
StateExpr == x
EffectExpr == TLCSet(1, 2)
"#,
        );
        let (pure_exc, _) = op_body(&ip, "ExceptPure");
        let (impure_exc, _) = op_body(&ip, "ExceptImpureBase");
        let (state_e, _) = op_body(&ip, "StateExpr");
        let (eff_e, _) = op_body(&ip, "EffectExpr");

        assert!(ip.is_constant_in(pure_exc, &Env::default()));
        assert!(ip.is_strictly_effect_free_in(pure_exc, &Env::default()));
        assert!(!ip.is_constant_in(impure_exc, &Env::default()));
        assert!(!ip.is_strictly_effect_free_in(impure_exc, &Env::default()));

        let bare_at = Expr::new(ExprKind::At, Span::default());
        assert!(!ip.is_constant_in(&bare_at, &Env::default()), "unbound @ must be rejected");
        assert!(!ip.is_strictly_effect_free_in(&bare_at, &Env::default()), "unbound @ must be rejected");

        let env_at_state = Env::default().bind(AT, ip.bind_by_name(state_e, &Env::default()));
        assert!(!ip.is_constant_in(&bare_at, &env_at_state));
        assert!(ip.is_strictly_effect_free_in(&bare_at, &env_at_state));

        let env_at_eff = Env::default().bind(AT, ip.bind_by_name(eff_e, &Env::default()));
        assert!(!ip.is_constant_in(&bare_at, &env_at_eff));
        assert!(!ip.is_strictly_effect_free_in(&bare_at, &env_at_eff));

        let env_at_val = Env::default().bind(AT, Binding::Val(Value::Int(5)));
        assert!(ip.is_constant_in(&bare_at, &env_at_val));
        assert!(ip.is_strictly_effect_free_in(&bare_at, &env_at_val));
    }

    #[test]
    fn expr_query_handles_deep_diamond_thunk_dag_in_linear_time() {
        let ip = load_interp(
            r#"EXTENDS Integers, TLC
VARIABLE x
Sum(a, b) == a + b
ConstLeaf == 1
StateLeaf == x
EffectLeaf == TLCSet(1, 2)
"#,
        );
        let (sum_e, params) = op_body(&ip, "Sum");
        let (const_e, _) = op_body(&ip, "ConstLeaf");
        let (state_e, _) = op_body(&ip, "StateLeaf");
        let (eff_e, _) = op_body(&ip, "EffectLeaf");
        let (pa, pb) = (params[0], params[1]);

        let build_diamond = |leaf: &Expr| {
            let mut env =
                Env::default().bind_all([(pa, ip.bind_by_name(leaf, &Env::default())), (pb, ip.bind_by_name(leaf, &Env::default()))]);
            for _ in 0..80 {
                let next_a = ip.bind_by_name(sum_e, &env);
                let next_b = ip.bind_by_name(sum_e, &env);
                env = Env::default().bind_all([(pa, next_a), (pb, next_b)]);
            }
            env
        };

        let env_const = build_diamond(const_e);
        assert!(ip.is_constant_in(sum_e, &env_const));
        assert!(ip.is_strictly_effect_free_in(sum_e, &env_const));

        let env_state = build_diamond(state_e);
        assert!(!ip.is_constant_in(sum_e, &env_state));
        assert!(ip.is_strictly_effect_free_in(sum_e, &env_state));

        let env_eff = build_diamond(eff_e);
        assert!(!ip.is_constant_in(sum_e, &env_eff));
        assert!(!ip.is_strictly_effect_free_in(sum_e, &env_eff));
    }
}

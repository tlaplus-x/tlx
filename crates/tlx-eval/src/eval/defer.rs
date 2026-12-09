//! Deferred-error argument binding, higher-order call-by-need binding, and
//! poisoned-thunk pre-deferral.
//!
//! Non-strict user definitions (`def_defer_errors[d]`) evaluate arguments
//! eagerly on the fast path and defer non-depth failures to call-by-name
//! bindings so unused failing arguments match TLC's lazy semantics. To avoid
//! exponential re-evaluation across nested folds (`ApaFoldSet`,
//! `ApaFoldSeqLeft`, `Repeat`, or recursive user folds) in both strict
//! (`!keep_lazy`) and `keep_lazy` (`FnApp` receiver) contexts:
//!
//! - [`Interp::try_bind_ho_recursive_arg`] binds pure, unprimed, unshifted
//!   value arguments that apply an operator parameter inside a higher-order
//!   recursive definition (`def_ho_recursive[d]`) directly as call-by-need
//!   `Binding::Thunk`s with `ThunkMemo::effect_free()`, avoiding O(2^D)
//!   Step-1 + Step-K re-evaluation when a fold body fails before reading its
//!   accumulator while preserving eager execution for effectful fold operators.
//! - [`Interp::bind_deferred_err`] records unprimed, unshifted, non-effectful
//!   failures in `ThunkMemo::from_err(cx.keep_lazy, err)`.
//! - [`Interp::pre_defer_poisoned_arg`] skips eager evaluation when an
//!   effect-free argument mentions a local already bound to a poisoned `Thunk`
//!   in the same `cx.keep_lazy` mode (forwarding a direct `Local` in O(1), or
//!   binding a compound expression with
//!   `ThunkMemo::poisoned_pending(cx.keep_lazy)` so subsequent fold steps also
//!   pre-defer without re-forcing).
//! - [`Interp::expr_effectful_in`] treats deterministic native `ENABLED A` as
//!   state-level pure (action operators inside `A` bind to `ENABLED`'s own
//!   existential target state while volatile and temporal constructs remain
//!   rejected), short-circuits `ThunkMemo::is_proven_effect_free` in O(1), and
//!   caches mode-separated `Ctx`-independent `OpVal::Lambda` scans in
//!   `Lambda::effect_cache`, keeping K-step folds strictly O(K).
//!
//! Under `env.has_poisoned_thunk_in(cx.keep_lazy) == false` (every normal
//! error-free call), `pre_defer_poisoned_arg` returns `None` after a single
//! bitmask check.

use std::sync::Arc;

use tlx_sema::builtins::Builtin;
use tlx_sema::hir::{ConstId, Def, DefId, DefKind, ExceptKey, Expr, ExprKind, LocalId, OpRef};
use tlx_value::Value;

use crate::env::{Binding, Env, OpVal, Thunk, ThunkMemo, AT};
use crate::error::{EResult, EvalError};
use crate::eval::Ctx;
use crate::interp::{ConstVal, Interp};

/// Depth limit for cross-environment / closure indirections (`Binding::Name`,
/// `Binding::Thunk`, `OpVal::Lambda`, `OpRef::Param`). Intra-AST `LET`
/// definitions do not consume this budget and are bounded per `Env` by
/// `EnvScope::seen_lets` and `EnvScope::clean_lets`.
const MAX_SCAN_DEPTH: usize = 64;

/// Per-`Env` traversal state for `defer.rs` walkers. Creating a fresh
/// `EnvScope` whenever switching to a different `Env` ensures shadowed locals,
/// active `LET` recursion guards (`seen_lets`), and verified-clean `LET`
/// definitions (`clean_lets`) never leak across environment boundaries.
///
/// The memo vectors are indexed by `in_enabled as usize` (`[0]` outside
/// `ENABLED`, `[1]` inside native `ENABLED`; single-mode walkers use `[0]`) so
/// action-level definitions proven clean inside `ENABLED` never leak to outer
/// siblings. Whenever `shadowed` grows within an `Env`, callers truncate both
/// `clean_lets` slots back to their pre-shadow lengths on exit so `LET`
/// definitions that only appear clean under extra shadowed locals never leak to
/// outer siblings.
#[derive(Default)]
struct EnvScope {
    shadowed: Vec<LocalId>,
    seen_lets: [Vec<DefId>; 2],
    clean_lets: [Vec<DefId>; 2],
    /// Unshadowed locals in this `Env` already verified clean (`false`) during
    /// the current traversal (separated by `in_enabled as usize`), preventing
    /// exponential rescans when `LET` definitions reference the same
    /// `Binding::Name` local multiple times (e.g. `T == S \ {w}` where
    /// `w == CHOOSE x \in S : TRUE`).
    clean_locals: [Vec<LocalId>; 2],
}

impl EnvScope {
    fn with_shadowed(locals: &[LocalId]) -> Self {
        Self { shadowed: locals.to_vec(), ..Self::default() }
    }

    #[inline]
    fn clean_lets_marks(&self) -> [usize; 2] {
        Self::marks_of(&self.clean_lets)
    }

    #[inline]
    fn truncate_clean_lets(&mut self, marks: [usize; 2]) {
        Self::truncate_of(&mut self.clean_lets, marks);
    }

    #[inline]
    fn marks_of(clean_lets: &[Vec<DefId>; 2]) -> [usize; 2] {
        [clean_lets[0].len(), clean_lets[1].len()]
    }

    #[inline]
    fn truncate_of(clean_lets: &mut [Vec<DefId>; 2], marks: [usize; 2]) {
        clean_lets[0].truncate(marks[0]);
        clean_lets[1].truncate(marks[1]);
    }

    /// Visit direct scoped children of `e`, returning `true` as soon as
    /// `pred` returns `true` for any child. Truncates both `clean_lets` slots
    /// whenever a child introduces extra shadowed locals so shadow-dependent
    /// clean-LET entries never leak to outer siblings (`clean_locals` only
    /// records unshadowed lookups whose cross-environment walks use fresh
    /// `EnvScope`s, so it is shadow-independent within this `Env`).
    fn any_scoped_child(&mut self, e: &Expr, mut pred: impl FnMut(&Expr, &mut EnvScope) -> bool) -> bool {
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
}

impl Interp {
    /// Whether `v` may hide latent volatile effects inside a `LazyFcn` or
    /// `LazySet::Custom`. O(1) `false` when the program references no
    /// effectful builtins (`!self.program_has_effects`).
    #[inline]
    fn value_may_have_effects(&self, v: &Value) -> bool {
        self.program_has_effects && v.has_lazy_callable()
    }

    /// If `a` is an effect-free argument that references an already-poisoned
    /// local in `env` for mode `cx.keep_lazy`, return a deferred
    /// `Binding::Thunk` without eagerly forcing `a`.
    ///
    /// Returns `None` in O(1) when `env` contains no poisoned thunks in mode
    /// `cx.keep_lazy`, or under `primed` / `shifted` contexts.
    #[inline]
    pub(crate) fn pre_defer_poisoned_arg(&self, a: &Expr, env: &Env, cx: &Ctx) -> Option<Binding> {
        if !env.has_poisoned_thunk_in(cx.keep_lazy) || cx.primed || cx.shifted {
            return None;
        }
        self.pre_defer_poisoned_arg_slow(a, env, cx)
    }

    #[inline(never)]
    fn pre_defer_poisoned_arg_slow(&self, a: &Expr, env: &Env, cx: &Ctx) -> Option<Binding> {
        if let ExprKind::Local(l) = &*a.kind {
            match env.lookup(*l) {
                Some(b @ Binding::Thunk(t)) if t.is_poisoned_in(cx.keep_lazy) => return Some(b.clone()),
                Some(Binding::Name(_, aenv)) if aenv.has_poisoned_thunk_in(cx.keep_lazy) => {}
                _ => return None,
            }
        }
        if self.expr_mentions_poisoned_local(a, env, cx.keep_lazy) && !self.expr_effectful_in(a, env, cx) {
            return Some(Binding::Thunk(Arc::new(Thunk {
                expr: a.clone(),
                env: env.clone(),
                memo: Some(ThunkMemo::poisoned_pending(cx.keep_lazy)),
            })));
        }
        None
    }

    /// Bind an argument `a` whose eager evaluation failed with a non-depth
    /// error `err`.
    ///
    /// When `!cx.primed && !cx.shifted` and `a` is deterministic and
    /// effect-free in `(env, cx)`, pre-populates
    /// `ThunkMemo::from_err(cx.keep_lazy, err)` so later reads in the same
    /// mode fail in O(1) without leaking across strict vs. `keep_lazy` mode
    /// boundaries. Otherwise falls back to an unmemoized `bind_by_name`.
    #[inline(never)]
    pub(crate) fn bind_deferred_err(&self, a: &Expr, env: &Env, cx: &Ctx, err: EvalError) -> Binding {
        if !cx.primed && !cx.shifted && !self.expr_effectful_in(a, env, cx) {
            if let ExprKind::Local(l) = &*a.kind {
                if let Some(b @ Binding::Thunk(t)) = env.lookup(*l) {
                    if t.has_err_in(cx.keep_lazy) {
                        return b.clone();
                    }
                }
            }
            return Binding::Thunk(Arc::new(Thunk {
                expr: a.clone(),
                env: env.clone(),
                memo: Some(ThunkMemo::from_err(cx.keep_lazy, err)),
            }));
        }
        self.bind_by_name(a, env)
    }

    /// If `a` is a direct local already bound in `env` to a proven-effect-free
    /// call-by-need `Thunk` (and `!cx.primed && !cx.shifted`), forward it
    /// without forcing: returns `Some(Binding::Val(v))` if already evaluated
    /// to `Ok(v)` in mode `cx.keep_lazy`, or `Some(b.clone())` if still
    /// unforced or failed so non-strict callers (`defer_errors`, including
    /// `call_def_memo_with`) never force a fold accumulator before its body
    /// actually reads it.
    ///
    /// Returns `None` in O(1) via a single bitmask check when `env` holds no
    /// proven-effect-free thunks.
    #[inline]
    pub(crate) fn forward_effect_free_thunk(&self, a: &Expr, env: &Env, cx: &Ctx) -> Option<Binding> {
        if !env.has_effect_free_thunk() || cx.primed || cx.shifted {
            return None;
        }
        let ExprKind::Local(l) = &*a.kind else { return None };
        let Some(b @ Binding::Thunk(t)) = env.lookup(*l) else { return None };
        let memo = t.memo.as_ref()?;
        if !memo.is_proven_effect_free() {
            return None;
        }
        if let Some(Ok(v)) = memo.get(cx.keep_lazy) {
            return Some(Binding::Val(v.clone()));
        }
        Some(b.clone())
    }

    /// If `ho_recursive && defer_errors`, and `a` is an unprimed, unshifted,
    /// pure value argument of a higher-order recursive call, bind it
    /// call-by-need with `ThunkMemo::effect_free()`.
    ///
    /// When `require_op_param` is `true` (the eager `bind_eager_arg` path),
    /// only arguments that apply (or pass) an operator parameter (e.g.
    /// `__Op(__v, __w)` in `ApaFoldSet`/`ApaFoldSeqLeft`) are bound lazily so
    /// remaining arguments (`__T`, `Tail(__s)`, `__N - 1`) stay eager. When
    /// `require_op_param` is `false` (the `lazy` by-name path), any pure
    /// argument of a higher-order recursive call gets call-by-need memoization
    /// so inline step expressions like `Tail(s)` or `rem \ {w}` stay O(K)
    /// instead of re-evaluating unmemoized `Binding::Name` chains.
    #[inline]
    pub(crate) fn try_bind_ho_recursive_arg(
        &self,
        a: &Expr,
        env: &Env,
        cx: &Ctx,
        defer_errors: bool,
        ho_recursive: bool,
        require_op_param: bool,
    ) -> Option<Binding> {
        if ho_recursive
            && defer_errors
            && !cx.primed
            && !cx.shifted
            && (!require_op_param || self.expr_applies_op_param(a))
            && !self.expr_effectful_in(a, env, cx)
        {
            return Some(Binding::Thunk(Arc::new(Thunk { expr: a.clone(), env: env.clone(), memo: Some(ThunkMemo::effect_free()) })));
        }
        None
    }

    /// Shared eager-argument binding helper for `bind_params` (`eval.rs`) and
    /// `exec_call` (`code.rs`).
    ///
    /// With `defer_errors`, pre-defers arguments referencing a poisoned local,
    /// forwards unforced proven-effect-free call-by-need thunks without
    /// forcing, binds pure operator-parameter applications call-by-need when
    /// `ho_recursive` is set, and defers non-depth evaluation failures via
    /// [`Self::bind_deferred_err`].
    #[inline]
    pub(crate) fn bind_eager_arg(
        self: &Arc<Self>,
        a: &Expr,
        env: &Env,
        cx: &Ctx,
        defer_errors: bool,
        ho_recursive: bool,
        eval: impl FnOnce() -> EResult<Value>,
    ) -> EResult<Binding> {
        if defer_errors {
            if let Some(b) = self.pre_defer_poisoned_arg(a, env, cx) {
                return Ok(b);
            }
            if let Some(b) = self.forward_effect_free_thunk(a, env, cx) {
                return Ok(b);
            }
            if let Some(b) = self.try_bind_ho_recursive_arg(a, env, cx, defer_errors, ho_recursive, true) {
                return Ok(b);
            }
        }
        match eval() {
            Ok(v) => Ok(Binding::Val(v)),
            Err(e) if defer_errors && !crate::depth::is_depth_error(&e) => Ok(self.bind_deferred_err(a, env, cx, e)),
            Err(e) => Err(e),
        }
    }

    /// Whether `e` applies (or passes) an unshadowed operator parameter,
    /// traversing lazily into referenced `LET` definitions (e.g.
    /// `__Op(__v, __w)`, `ApplyHelper(__Op, __v, __w)`, or
    /// `LET next == __Op(__v, __w) IN next`).
    pub(crate) fn expr_applies_op_param(&self, e: &Expr) -> bool {
        let mut scope = EnvScope::default();
        self.expr_applies_op_param_in(e, &mut scope)
    }

    /// Whether `LET` definition `d` applies (or passes) an enclosing operator
    /// parameter outside its own parameter list. Used by `analyze_defs` to
    /// mark `LET RECURSIVE` fold helpers (`def_ho_recursive`).
    pub(crate) fn def_uses_enclosing_op_param(&self, d: DefId) -> bool {
        let def = &self.prog.defs[d.idx()];
        let mut scope = EnvScope::with_shadowed(&def.params);
        scope.seen_lets[0].push(d);
        self.def_body_applies_op_param(def, &mut scope)
    }

    fn expr_applies_op_param_in(&self, e: &Expr, scope: &mut EnvScope) -> bool {
        match &*e.kind {
            ExprKind::Apply { op: OpRef::Param(l), args } => {
                !scope.shadowed.contains(l) || args.iter().any(|a| self.expr_applies_op_param_in(a, scope))
            }
            ExprKind::OpArg(OpRef::Param(l)) => !scope.shadowed.contains(l),
            ExprKind::Apply { op: OpRef::Def(d), args } if self.prog.def_is_let(*d) => {
                self.let_def_applies_op_param(*d, scope) || args.iter().any(|a| self.expr_applies_op_param_in(a, scope))
            }
            ExprKind::OpArg(OpRef::Def(d)) if self.prog.def_is_let(*d) => self.let_def_applies_op_param(*d, scope),
            // TLA+ LET definitions are lazy: inspect a LET DefId only when
            // referenced by `Apply` or `OpArg` in `body` (or transitively).
            ExprKind::Let { body, .. } => self.expr_applies_op_param_in(body, scope),
            _ => scope.any_scoped_child(e, |c, s| self.expr_applies_op_param_in(c, s)),
        }
    }

    fn let_def_applies_op_param(&self, d: DefId, scope: &mut EnvScope) -> bool {
        if scope.clean_lets[0].contains(&d) || scope.seen_lets[0].contains(&d) {
            return false;
        }
        scope.seen_lets[0].push(d);
        let def = &self.prog.defs[d.idx()];
        let mark = scope.shadowed.len();
        let clean_marks = scope.clean_lets_marks();
        let grew = !def.params.is_empty() || matches!(def.kind, DefKind::Fn { .. });
        scope.shadowed.extend_from_slice(&def.params);
        let found = self.def_body_applies_op_param(def, scope);
        scope.shadowed.truncate(mark);
        if grew {
            scope.truncate_clean_lets(clean_marks);
        }
        scope.seen_lets[0].pop();
        if !found {
            scope.clean_lets[0].push(d);
        }
        found
    }

    fn def_body_applies_op_param(&self, def: &Def, scope: &mut EnvScope) -> bool {
        match &def.kind {
            DefKind::Op(body) => self.expr_applies_op_param_in(body, scope),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if self.expr_applies_op_param_in(&b.set, scope) {
                        hit = true;
                        break;
                    }
                    scope.shadowed.extend_from_slice(b.vars.locals());
                }
                hit || self.expr_applies_op_param_in(body, scope)
            }
            DefKind::Pending => false,
        }
    }

    /// Whether `e` syntactically references a free local (directly, through a
    /// referenced `LET` definition, through an `OpVal::Lambda` closure, or
    /// through a `Binding::Name` indirection) whose binding in `env` is a
    /// poisoned `Thunk` in mode `keep_lazy`.
    fn expr_mentions_poisoned_local(&self, e: &Expr, env: &Env, keep_lazy: bool) -> bool {
        let mut scope = EnvScope::default();
        self.expr_mentions_poisoned_in(e, env, keep_lazy, &mut scope, 0)
    }

    fn local_mentions_poisoned(&self, l: LocalId, env: &Env, keep_lazy: bool, scope: &mut EnvScope, depth: usize) -> bool {
        if scope.shadowed.contains(&l) || scope.clean_locals[0].contains(&l) {
            return false;
        }
        let hit = match env.lookup(l) {
            Some(Binding::Thunk(t)) => t.is_poisoned_in(keep_lazy),
            Some(Binding::Name(id, aenv)) if aenv.has_poisoned_thunk_in(keep_lazy) => {
                let mut inner = EnvScope::default();
                self.expr_mentions_poisoned_in(self.prog.arena_expr(*id), aenv, keep_lazy, &mut inner, depth + 1)
            }
            Some(Binding::Op(OpVal::Lambda(lam))) if lam.env.has_poisoned_thunk_in(keep_lazy) => {
                let mut inner = EnvScope::with_shadowed(&lam.params);
                self.expr_mentions_poisoned_in(&lam.body, &lam.env, keep_lazy, &mut inner, depth + 1)
            }
            _ => false,
        };
        if !hit {
            scope.clean_locals[0].push(l);
        }
        hit
    }

    fn expr_mentions_poisoned_in(&self, e: &Expr, env: &Env, keep_lazy: bool, scope: &mut EnvScope, depth: usize) -> bool {
        if depth > MAX_SCAN_DEPTH || !env.has_poisoned_thunk_in(keep_lazy) {
            return false;
        }
        match &*e.kind {
            ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) => self.local_mentions_poisoned(*l, env, keep_lazy, scope, depth),
            ExprKind::At => self.local_mentions_poisoned(AT, env, keep_lazy, scope, depth),
            ExprKind::Apply { op: OpRef::Param(l), args } => {
                self.local_mentions_poisoned(*l, env, keep_lazy, scope, depth)
                    || args.iter().any(|a| self.expr_mentions_poisoned_in(a, env, keep_lazy, scope, depth))
            }
            ExprKind::Apply { op: OpRef::Def(d), args } if self.prog.def_is_let(*d) => {
                self.let_def_mentions_poisoned(*d, env, keep_lazy, scope, depth)
                    || args.iter().any(|a| self.expr_mentions_poisoned_in(a, env, keep_lazy, scope, depth))
            }
            ExprKind::OpArg(OpRef::Def(d)) if self.prog.def_is_let(*d) => self.let_def_mentions_poisoned(*d, env, keep_lazy, scope, depth),
            // TLA+ LET definitions are lazy: inspect a LET DefId only when
            // referenced by `Apply` or `OpArg` in `body` (or transitively).
            ExprKind::Let { body, .. } => self.expr_mentions_poisoned_in(body, env, keep_lazy, scope, depth),
            ExprKind::Except { base, updates } => {
                if self.expr_mentions_poisoned_in(base, env, keep_lazy, scope, depth) {
                    return true;
                }
                for (keys, val) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            if ix.iter().any(|x| self.expr_mentions_poisoned_in(x, env, keep_lazy, scope, depth)) {
                                return true;
                            }
                        }
                    }
                    scope.shadowed.push(AT);
                    let clean_marks = scope.clean_lets_marks();
                    let hit = self.expr_mentions_poisoned_in(val, env, keep_lazy, scope, depth);
                    scope.truncate_clean_lets(clean_marks);
                    scope.shadowed.pop();
                    if hit {
                        return true;
                    }
                }
                false
            }
            _ => scope.any_scoped_child(e, |c, s| self.expr_mentions_poisoned_in(c, env, keep_lazy, s, depth)),
        }
    }

    fn let_def_mentions_poisoned(&self, d: DefId, env: &Env, keep_lazy: bool, scope: &mut EnvScope, depth: usize) -> bool {
        if scope.clean_lets[0].contains(&d) || scope.seen_lets[0].contains(&d) {
            return false;
        }
        scope.seen_lets[0].push(d);
        let def = &self.prog.defs[d.idx()];
        let mark = scope.shadowed.len();
        let clean_marks = scope.clean_lets_marks();
        let grew = !def.params.is_empty() || matches!(def.kind, DefKind::Fn { .. });
        scope.shadowed.extend_from_slice(&def.params);
        let found = match &def.kind {
            DefKind::Op(body) => self.expr_mentions_poisoned_in(body, env, keep_lazy, scope, depth),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if self.expr_mentions_poisoned_in(&b.set, env, keep_lazy, scope, depth) {
                        hit = true;
                        break;
                    }
                    scope.shadowed.extend_from_slice(b.vars.locals());
                }
                hit || self.expr_mentions_poisoned_in(body, env, keep_lazy, scope, depth)
            }
            DefKind::Pending => false,
        };
        scope.shadowed.truncate(mark);
        if grew {
            scope.truncate_clean_lets(clean_marks);
        }
        scope.seen_lets[0].pop();
        if !found {
            scope.clean_lets[0].push(d);
        }
        found
    }

    /// Whether `e` in `(env, cx)` may have side effects, nondeterminism,
    /// free outer-action / temporal dependence, or runtime lazy callables that
    /// could hide effects.
    ///
    /// Native (non-`.cfg`-overridden) `ENABLED A` is state-level: it reads only
    /// the current state and quantifies existentially over its own fresh target
    /// state, so action operators (`Prime`, `Unchanged`, `Compose`, `InstVar`,
    /// `BoxAction`, `AngleAction`) inside `A` do not depend on the enclosing
    /// context's next state, while volatile and temporal constructs remain
    /// rejected. Fails closed (`true`) on depth limits or unresolved
    /// definitions so effectful arguments are never cached or skipped.
    pub(crate) fn expr_effectful_in(&self, e: &Expr, env: &Env, cx: &Ctx) -> bool {
        if self.program_has_effects
            && (cx.s0.is_some_and(|s| s.any(Value::has_lazy_callable))
                || cx.s1.is_some_and(|s| s.iter().flatten().any(Value::has_lazy_callable)))
        {
            return true;
        }
        let mut scope = EnvScope::default();
        let mut seen_defs = [Vec::new(), Vec::new()];
        self.expr_effectful_walk(e, env, &mut scope, &mut seen_defs, 0, false)
    }

    /// Whether `op` resolves to native (non-`.cfg`-overridden) `Builtin::Enabled`.
    fn op_is_native_enabled(&self, op: OpRef, env: &Env, scope: &EnvScope, depth: usize) -> bool {
        if depth > MAX_SCAN_DEPTH || self.builtin_override(Builtin::Enabled).is_some() {
            return false;
        }
        match op {
            OpRef::Builtin(b) => b == Builtin::Enabled,
            OpRef::Def(d) => {
                if self.def_value.contains_key(&d) {
                    return false;
                }
                let t = self.redirect_def(d);
                !self.def_value.contains_key(&t) && self.prog.defs[t.idx()].builtin == Some(Builtin::Enabled)
            }
            OpRef::Const(c) => match &self.consts[c.idx()] {
                Some(ConstVal::Op(r)) => self.op_is_native_enabled(*r, env, scope, depth + 1),
                _ => false,
            },
            OpRef::Param(l) => {
                if scope.shadowed.contains(&l) {
                    return false;
                }
                match env.lookup(l) {
                    Some(Binding::Op(OpVal::Ref(r))) => self.op_is_native_enabled(*r, env, scope, depth + 1),
                    _ => false,
                }
            }
        }
    }

    fn expr_effectful_walk(
        &self,
        e: &Expr,
        env: &Env,
        scope: &mut EnvScope,
        seen_defs: &mut [Vec<DefId>; 2],
        depth: usize,
        in_enabled: bool,
    ) -> bool {
        if depth > MAX_SCAN_DEPTH {
            return true;
        }
        match &*e.kind {
            ExprKind::Builtin { op, args } => {
                if *op == Builtin::Enabled && self.builtin_override(Builtin::Enabled).is_none() {
                    args.iter().any(|a| self.expr_effectful_walk(a, env, scope, seen_defs, depth, true))
                } else {
                    self.builtin_effectful_or_action(*op, seen_defs, depth, in_enabled)
                        || args.iter().any(|a| self.expr_effectful_walk(a, env, scope, seen_defs, depth, in_enabled))
                }
            }
            ExprKind::Apply { op, args } => {
                if self.op_is_native_enabled(*op, env, scope, depth) {
                    args.iter().any(|a| self.expr_effectful_walk(a, env, scope, seen_defs, depth, true))
                } else {
                    self.op_ref_effectful(*op, env, scope, seen_defs, depth, in_enabled)
                        || args.iter().any(|a| self.expr_effectful_walk(a, env, scope, seen_defs, depth, in_enabled))
                }
            }
            ExprKind::OpArg(op) => self.op_ref_effectful(*op, env, scope, seen_defs, depth, in_enabled),
            ExprKind::Const(c) => self.const_effectful(*c, env, scope, seen_defs, depth, in_enabled),
            ExprKind::Local(l) => self.local_effectful(*l, env, scope, seen_defs, depth, in_enabled),
            ExprKind::At => self.local_effectful(AT, env, scope, seen_defs, depth, in_enabled),
            // TLA+ LET definitions are lazy: inspect a LET DefId only when
            // referenced by `Apply` or `OpArg` in `body` (or transitively).
            ExprKind::Let { body, .. } => self.expr_effectful_walk(body, env, scope, seen_defs, depth, in_enabled),
            ExprKind::Except { base, updates } => {
                if self.expr_effectful_walk(base, env, scope, seen_defs, depth, in_enabled) {
                    return true;
                }
                for (keys, val) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            if ix.iter().any(|x| self.expr_effectful_walk(x, env, scope, seen_defs, depth, in_enabled)) {
                                return true;
                            }
                        }
                    }
                    scope.shadowed.push(AT);
                    let clean_marks = scope.clean_lets_marks();
                    let eff = self.expr_effectful_walk(val, env, scope, seen_defs, depth, in_enabled);
                    scope.truncate_clean_lets(clean_marks);
                    scope.shadowed.pop();
                    if eff {
                        return true;
                    }
                }
                false
            }
            ExprKind::Fairness { .. } | ExprKind::TemporalQuant { .. } => true,
            ExprKind::InstVar { .. } | ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. } if !in_enabled => true,
            _ => scope.any_scoped_child(e, |c, s| self.expr_effectful_walk(c, env, s, seen_defs, depth, in_enabled)),
        }
    }

    fn builtin_effectful_or_action(&self, b: Builtin, seen_defs: &mut [Vec<DefId>; 2], depth: usize, in_enabled: bool) -> bool {
        if let Some(ov) = self.builtin_override(b) {
            if depth > MAX_SCAN_DEPTH {
                return true;
            }
            let mut empty = EnvScope::default();
            return self.def_effectful_walk(ov, &Env::EMPTY, &mut empty, seen_defs, depth + 1, in_enabled);
        }
        if self.is_effectful_builtin(b) || matches!(b, Builtin::Always | Builtin::Eventually | Builtin::LeadsTo | Builtin::WhilePlus) {
            return true;
        }
        !in_enabled && matches!(b, Builtin::Prime | Builtin::Unchanged | Builtin::Compose)
    }

    fn local_effectful(
        &self,
        l: LocalId,
        env: &Env,
        scope: &mut EnvScope,
        seen_defs: &mut [Vec<DefId>; 2],
        depth: usize,
        in_enabled: bool,
    ) -> bool {
        let mode = in_enabled as usize;
        if scope.shadowed.contains(&l) || scope.clean_locals[mode].contains(&l) {
            return false;
        }
        let eff = match env.lookup(l) {
            None => false,
            Some(Binding::Val(v)) => self.value_may_have_effects(v),
            Some(Binding::Thunk(t)) => {
                // Any thunk created by `defer.rs` (`ThunkMemo::effect_free`,
                // `from_err`, or `poisoned_pending`) was already proven
                // deterministic, effect-free, and state-level via
                // `!expr_effectful_in` (at `in_enabled = false`, which strictly
                // implies clean at `in_enabled = true`); returning in O(1)
                // avoids O(K^2) rescans down K-step fold chains.
                if t.memo.as_ref().is_some_and(ThunkMemo::is_proven_effect_free) {
                    false
                } else {
                    let mut inner = EnvScope::default();
                    self.expr_effectful_walk(&t.expr, &t.env, &mut inner, seen_defs, depth + 1, in_enabled)
                }
            }
            Some(Binding::Name(id, aenv)) => {
                let mut inner = EnvScope::default();
                self.expr_effectful_walk(self.prog.arena_expr(*id), aenv, &mut inner, seen_defs, depth + 1, in_enabled)
            }
            Some(Binding::Op(_) | Binding::LetCache(_)) => true,
        };
        if !eff {
            scope.clean_locals[mode].push(l);
        }
        eff
    }

    fn op_ref_effectful(
        &self,
        op: OpRef,
        env: &Env,
        scope: &mut EnvScope,
        seen_defs: &mut [Vec<DefId>; 2],
        depth: usize,
        in_enabled: bool,
    ) -> bool {
        if depth > MAX_SCAN_DEPTH {
            return true;
        }
        match op {
            OpRef::Def(d) => self.def_effectful_walk(d, env, scope, seen_defs, depth, in_enabled),
            OpRef::Builtin(b) => self.builtin_effectful_or_action(b, seen_defs, depth, in_enabled),
            OpRef::Const(c) => self.const_effectful(c, env, scope, seen_defs, depth, in_enabled),
            OpRef::Param(l) => {
                if scope.shadowed.contains(&l) {
                    return false;
                }
                match env.lookup(l) {
                    Some(Binding::Op(OpVal::Ref(r))) => self.op_ref_effectful(*r, env, scope, seen_defs, depth + 1, in_enabled),
                    Some(Binding::Op(OpVal::Lambda(lam))) => {
                        if let Some(eff) = lam.cached_effect(in_enabled) {
                            return eff;
                        }
                        let mut inner = EnvScope::with_shadowed(&lam.params);
                        let mut lam_seen = [Vec::new(), Vec::new()];
                        let eff = self.expr_effectful_walk(&lam.body, &lam.env, &mut inner, &mut lam_seen, depth + 1, in_enabled);
                        // Never persist a deep-nesting depth-cutoff `true`
                        // as permanent; `eff == false` is exact at any
                        // depth, and `depth == 0` had the full budget.
                        if !eff || depth == 0 {
                            lam.store_cached_effect(in_enabled, eff);
                        }
                        eff
                    }
                    _ => true,
                }
            }
        }
    }

    fn const_effectful(
        &self,
        c: ConstId,
        env: &Env,
        scope: &mut EnvScope,
        seen_defs: &mut [Vec<DefId>; 2],
        depth: usize,
        in_enabled: bool,
    ) -> bool {
        match &self.consts[c.idx()] {
            None => false,
            Some(ConstVal::Value(v)) => self.value_may_have_effects(v),
            Some(ConstVal::Def(d)) => self.def_effectful_walk(*d, env, scope, seen_defs, depth, in_enabled),
            Some(ConstVal::Op(r)) => self.op_ref_effectful(*r, env, scope, seen_defs, depth + 1, in_enabled),
            Some(ConstVal::Table(rows)) => {
                self.program_has_effects && rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(Value::has_lazy_callable))
            }
        }
    }

    fn def_effectful_walk(
        &self,
        d: DefId,
        env: &Env,
        scope: &mut EnvScope,
        seen_defs: &mut [Vec<DefId>; 2],
        depth: usize,
        in_enabled: bool,
    ) -> bool {
        if let Some(v) = self.def_value.get(&d) {
            return self.value_may_have_effects(v);
        }
        let t = self.redirect_def(d);
        if let Some(v) = self.def_value.get(&t) {
            return self.value_may_have_effects(v);
        }
        if let Some(b) = self.prog.defs[t.idx()].builtin {
            return self.builtin_effectful_or_action(b, seen_defs, depth, in_enabled);
        }
        let def = &self.prog.defs[t.idx()];
        let mode = in_enabled as usize;
        if self.prog.def_is_let(t) {
            if scope.clean_lets[mode].contains(&t) || scope.seen_lets[mode].contains(&t) {
                return false;
            }
            scope.seen_lets[mode].push(t);
            let mark = scope.shadowed.len();
            let clean_marks = scope.clean_lets_marks();
            let grew = !def.params.is_empty() || matches!(def.kind, DefKind::Fn { .. });
            scope.shadowed.extend_from_slice(&def.params);
            let eff = self.def_body_effectful(def, env, scope, seen_defs, depth, in_enabled);
            scope.shadowed.truncate(mark);
            if grew {
                scope.truncate_clean_lets(clean_marks);
            }
            scope.seen_lets[mode].pop();
            if !eff {
                scope.clean_lets[mode].push(t);
            }
            return eff;
        }
        if self.def_const[t.idx()]
            && self.const_cache[t.idx()].get().is_some_and(|r| r.as_ref().is_ok_and(|v| self.value_may_have_effects(v)))
        {
            return true;
        }
        if self.def_effectful[t.idx()] {
            return true;
        }
        // Non-LET defs are closed over `&Env::EMPTY`: walk their body under
        // `seen_defs[mode]` so `Compose`, temporal operators, `InstVar`, and
        // `ENABLED` wrappers are classified identically to inline expressions
        // without relying on `def_effectful_strict` / `def_by_name` omissions,
        // while keeping diamond and recursive call graphs linear.
        if seen_defs[mode].contains(&t) {
            return false;
        }
        seen_defs[mode].push(t);
        let mut inner = EnvScope::with_shadowed(&def.params);
        self.def_body_effectful(def, &Env::EMPTY, &mut inner, seen_defs, depth, in_enabled)
    }

    fn def_body_effectful(
        &self,
        def: &Def,
        env: &Env,
        scope: &mut EnvScope,
        seen_defs: &mut [Vec<DefId>; 2],
        depth: usize,
        in_enabled: bool,
    ) -> bool {
        match &def.kind {
            DefKind::Op(body) => self.expr_effectful_walk(body, env, scope, seen_defs, depth, in_enabled),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if self.expr_effectful_walk(&b.set, env, scope, seen_defs, depth, in_enabled) {
                        hit = true;
                        break;
                    }
                    scope.shadowed.extend_from_slice(b.vars.locals());
                }
                hit || self.expr_effectful_walk(body, env, scope, seen_defs, depth, in_enabled)
            }
            DefKind::Pending => true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::Ordering;
    use tlx_front::ast::Span;
    use tlx_sema::hir::{FairnessKind, QuantKind, RootSymbol};

    fn lookup_def(prog: &mut tlx_sema::Program, name: &str) -> DefId {
        match prog.lookup_root(name) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("missing definition {name}"),
        }
    }

    fn op_body(ip: &Interp, d: DefId) -> &Expr {
        match &ip.prog.defs[d.idx()].kind {
            DefKind::Op(e) => e,
            _ => panic!("expected Op def"),
        }
    }

    #[test]
    fn lambda_effect_cache_separates_outer_and_enabled_modes() {
        let OpVal::Lambda(lam) = OpVal::lambda(Arc::from([]), Expr::new(ExprKind::Bool(true), Span::default()), Env::default()) else {
            panic!("Lambda");
        };
        assert_eq!(lam.cached_effect(false), None);
        assert_eq!(lam.cached_effect(true), None);

        // Populating `in_enabled = true` leaves `in_enabled = false` unknown.
        lam.store_cached_effect(true, false);
        assert_eq!(lam.cached_effect(true), Some(false));
        assert_eq!(lam.cached_effect(false), None);

        // Subsequent write to the same slot does not corrupt `0b01` into `0b11`.
        lam.store_cached_effect(true, true);
        assert_eq!(lam.cached_effect(true), Some(false));
        assert_eq!((lam.effect_cache.load(Ordering::Relaxed) >> 2) & 0b11, 0b01);

        // Populating `in_enabled = false` independently preserves the enabled slot.
        lam.store_cached_effect(false, true);
        assert_eq!(lam.cached_effect(false), Some(true));
        assert_eq!(lam.cached_effect(true), Some(false));
        assert_eq!(lam.effect_cache.load(Ordering::Relaxed), 0b0110);
    }

    #[test]
    fn expr_effectful_in_enabled_operators() {
        let dir = tlx_testkit::TempDir::new("defer_enabled_ops");
        let path = dir.write(
            "DeferEnabledOps.tla",
            "---- MODULE DeferEnabledOps ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLES x, y\n\
             Act == x' = x + 1 /\\ UNCHANGED y\n\
             CanStep == ENABLED Act\n\
             EnBox == ENABLED [x' = x]_x\n\
             EnAngle == ENABLED <<x' /= x>>_x\n\
             EnCompose == ENABLED ((x' = 1) \\cdot (x' = 2))\n\
             EnVolatile == ENABLED (TLCSet(1, TLCGet(1) + 1) /\\ x' = 1)\n\
             EnVolatileBox == ENABLED [TLCSet(1, 1) /\\ x' = x]_x\n\
             OuterAlways == [] (x = 1)\n\
             OuterCompose == (x' = 1) \\cdot (x' = 2)\n\
             UnprimedCompose == (x = 1) \\cdot (x = 1)\n\
             BinCompose(A, B) == A \\cdot B\n\
             OuterWhilePlus == (x = 1) -+-> (x = 2)\n\
             CleanLet == LET A == x' = 1 IN ENABLED A\n\
             EffOv(a) == TLCSet(1, 1)\n\
             ====\n",
        );
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ids: Vec<(&str, DefId)> = [
            "Act",
            "CanStep",
            "EnBox",
            "EnAngle",
            "EnCompose",
            "EnVolatile",
            "EnVolatileBox",
            "OuterAlways",
            "OuterCompose",
            "UnprimedCompose",
            "BinCompose",
            "OuterWhilePlus",
            "CleanLet",
            "EffOv",
        ]
        .into_iter()
        .map(|n| (n, lookup_def(&mut prog, n)))
        .collect();
        let ip = Interp::new(prog, Default::default()).unwrap();
        let get = |name: &str| ids.iter().find(|(n, _)| *n == name).unwrap().1;

        for name in ["CanStep", "EnBox", "EnAngle", "EnCompose", "CleanLet"] {
            assert!(!ip.expr_effectful_in(op_body(&ip, get(name)), &Env::default(), &Ctx::NONE), "{name} must be clean");
        }
        for name in ["Act", "EnVolatile", "EnVolatileBox", "OuterAlways", "OuterCompose", "UnprimedCompose", "OuterWhilePlus"] {
            assert!(ip.expr_effectful_in(op_body(&ip, get(name)), &Env::default(), &Ctx::NONE), "{name} must be effectful");
        }
        // Calling module-level defs via `Apply { op: OpRef::Def(_) }` must not
        // bypass `Compose` or temporal checks even when `def_by_name` is false.
        let apply0 = |d: DefId| Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Span::default());
        let en_of = |e: Expr| Expr::new(ExprKind::Builtin { op: Builtin::Enabled, args: vec![e] }, Span::default());
        let unprimed_comp_call = apply0(get("UnprimedCompose"));
        assert!(ip.expr_effectful_in(&unprimed_comp_call, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_effectful_in(&en_of(unprimed_comp_call), &Env::default(), &Ctx::NONE));
        let bin_comp_call = Expr::new(
            ExprKind::Apply {
                op: OpRef::Def(get("BinCompose")),
                args: vec![Expr::new(ExprKind::Bool(true), Span::default()), Expr::new(ExprKind::Bool(true), Span::default())],
            },
            Span::default(),
        );
        assert!(ip.expr_effectful_in(&bin_comp_call, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_effectful_in(&en_of(bin_comp_call), &Env::default(), &Ctx::NONE));
        // Temporal builtins (inline and through `OpRef::Def`) stay rejected even inside ENABLED.
        for name in ["OuterAlways", "OuterWhilePlus"] {
            let call = apply0(get(name));
            assert!(ip.expr_effectful_in(&call, &Env::default(), &Ctx::NONE), "Apply({name}) must be effectful");
            assert!(ip.expr_effectful_in(&en_of(call), &Env::default(), &Ctx::NONE), "ENABLED(Apply({name})) must be effectful");
            assert!(ip.expr_effectful_in(&en_of(op_body(&ip, get(name)).clone()), &Env::default(), &Ctx::NONE));
        }

        // InstVar, Fairness, TemporalQuant inside vs outside ENABLED.
        let pure_inst = Expr::new(ExprKind::InstVar { slot: 0, subst: Expr::new(ExprKind::Num(1), Span::default()) }, Span::default());
        assert!(ip.expr_effectful_in(&pure_inst, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_effectful_in(&en_of(pure_inst), &Env::default(), &Ctx::NONE));

        let vol_inst = Expr::new(ExprKind::InstVar { slot: 0, subst: op_body(&ip, get("EffOv")).clone() }, Span::default());
        assert!(ip.expr_effectful_in(&en_of(vol_inst), &Env::default(), &Ctx::NONE));

        let fair = Expr::new(
            ExprKind::Fairness {
                kind: FairnessKind::Weak,
                sub: Expr::new(ExprKind::Num(1), Span::default()),
                action: Expr::new(ExprKind::Bool(true), Span::default()),
                enabled: None,
            },
            Span::default(),
        );
        assert!(ip.expr_effectful_in(&fair, &Env::default(), &Ctx::NONE));
        assert!(ip.expr_effectful_in(&en_of(fair), &Env::default(), &Ctx::NONE));

        let tq = Expr::new(
            ExprKind::TemporalQuant { kind: QuantKind::Exists, vars: vec![], body: Expr::new(ExprKind::Bool(true), Span::default()) },
            Span::default(),
        );
        assert!(ip.expr_effectful_in(&tq, &Env::default(), &Ctx::NONE));
        assert!(ip.expr_effectful_in(&en_of(tq), &Env::default(), &Ctx::NONE));
    }

    #[test]
    fn expr_effectful_in_enabled_apply_and_overrides() {
        let dir = tlx_testkit::TempDir::new("defer_enabled_ov");
        let path = dir.write(
            "DeferEnabledOv.tla",
            "---- MODULE DeferEnabledOv ----\n\
             EXTENDS Naturals, TLC\n\
             CONSTANT OpC(_)\n\
             VARIABLE x\n\
             Act == x' = x + 1\n\
             EnAlias(a) == TRUE\n\
             PureOv(a) == TRUE\n\
             EffOv(a) == TLCSet(1, 1)\n\
             ====\n",
        );
        let load = |cfg_src: &str| {
            let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
            let op_const = match prog.lookup_root("OpC") {
                Some(RootSymbol::Const(c)) => c,
                _ => panic!("missing OpC"),
            };
            let act = lookup_def(&mut prog, "Act");
            let en_alias = lookup_def(&mut prog, "EnAlias");
            let pure_ov = lookup_def(&mut prog, "PureOv");
            prog.defs[en_alias.idx()].builtin = Some(Builtin::Enabled);
            let mut ip = Interp::new(prog, tlx_front::cfg::parse_cfg(cfg_src).unwrap()).unwrap();
            Arc::get_mut(&mut ip).unwrap().consts[op_const.idx()] = Some(ConstVal::Op(OpRef::Builtin(Builtin::Enabled)));
            (ip, op_const, act, en_alias, pure_ov)
        };
        let (ip, op_const, act, en_alias, pure_ov) = load("");

        // `ExprKind::Apply` targeting native `Builtin::Enabled` via Builtin, Def, Const, and Param.
        let act_expr = op_body(&ip, act).clone();
        let param_l = ip.prog.defs[pure_ov.idx()].params[0];
        let apply_builtin_en =
            Expr::new(ExprKind::Apply { op: OpRef::Builtin(Builtin::Enabled), args: vec![act_expr.clone()] }, Span::default());
        let apply_def_en = Expr::new(ExprKind::Apply { op: OpRef::Def(en_alias), args: vec![act_expr.clone()] }, Span::default());
        let apply_const_en = Expr::new(ExprKind::Apply { op: OpRef::Const(op_const), args: vec![act_expr.clone()] }, Span::default());
        let apply_param_en = Expr::new(ExprKind::Apply { op: OpRef::Param(param_l), args: vec![act_expr.clone()] }, Span::default());
        let env_en_param = Env::default().bind(param_l, Binding::Op(OpVal::Ref(OpRef::Builtin(Builtin::Enabled))));
        assert!(!ip.expr_effectful_in(&apply_builtin_en, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_effectful_in(&apply_def_en, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_effectful_in(&apply_const_en, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_effectful_in(&apply_param_en, &env_en_param, &Ctx::NONE));

        // `.cfg`-overridden `ENABLED` must NOT flip `in_enabled = true`.
        let en_act = Expr::new(ExprKind::Builtin { op: Builtin::Enabled, args: vec![act_expr] }, Span::default());
        let en_true = Expr::new(
            ExprKind::Builtin { op: Builtin::Enabled, args: vec![Expr::new(ExprKind::Bool(true), Span::default())] },
            Span::default(),
        );
        let (ip_pure_ov, ..) = load("CONSTANT EnAlias <- PureOv\n");
        assert!(ip_pure_ov.expr_effectful_in(&en_act, &Env::default(), &Ctx::NONE), "overridden ENABLED must not flip in_enabled");
        assert!(ip_pure_ov.expr_effectful_in(&apply_builtin_en, &Env::default(), &Ctx::NONE));
        assert!(ip_pure_ov.expr_effectful_in(&apply_def_en, &Env::default(), &Ctx::NONE));
        assert!(ip_pure_ov.expr_effectful_in(&apply_const_en, &Env::default(), &Ctx::NONE));
        assert!(ip_pure_ov.expr_effectful_in(&apply_param_en, &env_en_param, &Ctx::NONE));
        assert!(!ip_pure_ov.expr_effectful_in(&en_true, &Env::default(), &Ctx::NONE));

        let (ip_eff_ov, ..) = load("CONSTANT EnAlias <- EffOv\n");
        assert!(ip_eff_ov.expr_effectful_in(&en_true, &Env::default(), &Ctx::NONE), "effectful ENABLED override must be effectful");
    }

    #[test]
    fn expr_effectful_in_enabled_mode_isolation() {
        let dir = tlx_testkit::TempDir::new("defer_enabled_iso");
        let path = dir.write(
            "DeferEnabledIso.tla",
            "---- MODULE DeferEnabledIso ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLES x, y\n\
             Act == x' = x + 1 /\\ UNCHANGED y\n\
             SiblingDef == ENABLED Act /\\ Act\n\
             SiblingLet == LET A == x' = 1 IN ENABLED A /\\ A\n\
             UseParam(a) == ENABLED a /\\ a\n\
             UseOp(F(_)) == ENABLED F(1) /\\ F(2)\n\
             UseOpOnlyEnabled(F(_)) == ENABLED F(1)\n\
             ShadowedLetInEnabled ==\n\
                 LET RECURSIVE Outer(_)\n\
                     Outer(v) ==\n\
                         LET a == v\n\
                         IN << ENABLED (IF FALSE THEN Outer(0) ELSE a), ENABLED a >>\n\
                 IN Outer(TLCSet(1, 1))\n\
             Eff == TLCSet(1, 1)\n\
             ====\n",
        );
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let act_d = lookup_def(&mut prog, "Act");
        let sib_def = lookup_def(&mut prog, "SiblingDef");
        let sib_let = lookup_def(&mut prog, "SiblingLet");
        let use_param_d = lookup_def(&mut prog, "UseParam");
        let use_op_d = lookup_def(&mut prog, "UseOp");
        let use_op_en_d = lookup_def(&mut prog, "UseOpOnlyEnabled");
        let shadow_d = lookup_def(&mut prog, "ShadowedLetInEnabled");
        let eff_d = lookup_def(&mut prog, "Eff");
        let ip = Interp::new(prog, Default::default()).unwrap();

        // Sibling Def and sibling LET must stay effectful outside ENABLED.
        assert!(ip.expr_effectful_in(op_body(&ip, sib_def), &Env::default(), &Ctx::NONE));
        assert!(ip.expr_effectful_in(op_body(&ip, sib_let), &Env::default(), &Ctx::NONE));

        // EnvScope::clean_locals isolation: `ENABLED a /\ a` with `a` bound to `Act`.
        let param_l = ip.prog.defs[use_param_d.idx()].params[0];
        let act_expr = op_body(&ip, act_d).clone();
        let env_param = Env::default().bind(param_l, ip.bind_by_name(&act_expr, &Env::default()));
        assert!(ip.expr_effectful_in(op_body(&ip, use_param_d), &env_param, &Ctx::NONE));

        // Shared `OpVal::Lambda`: scanning inside `ENABLED` caches mode 1 = clean
        // without poisoning mode 0 = dirty on the sibling call outside `ENABLED`.
        let f_param = ip.prog.defs[use_op_d.idx()].params[0];
        let f_param_en = ip.prog.defs[use_op_en_d.idx()].params[0];
        let lam_op = OpVal::lambda(Arc::from([param_l]), act_expr, Env::default());
        let OpVal::Lambda(lam_arc) = &lam_op else { unreachable!() };
        assert!(!ip.expr_effectful_in(
            op_body(&ip, use_op_en_d),
            &Env::default().bind(f_param_en, Binding::Op(lam_op.clone())),
            &Ctx::NONE
        ));
        assert_eq!(lam_arc.cached_effect(true), Some(false));
        assert_eq!(lam_arc.cached_effect(false), None);
        assert!(ip.expr_effectful_in(op_body(&ip, use_op_d), &Env::default().bind(f_param, Binding::Op(lam_op.clone())), &Ctx::NONE));
        assert_eq!(lam_arc.cached_effect(false), Some(true));
        assert_eq!(lam_arc.cached_effect(true), Some(false));

        // CleanLets truncation inside ENABLED when shadowed locals grow.
        let ExprKind::Let { defs: sh_defs, .. } = &*op_body(&ip, shadow_d).kind else { panic!("Let") };
        let outer_def = &ip.prog.defs[sh_defs[0].idx()];
        let v_l = outer_def.params[0];
        let DefKind::Op(outer_body) = &outer_def.kind else { panic!("Op") };
        let eff_env = Env::default().bind(v_l, ip.bind_by_name(op_body(&ip, eff_d), &Env::default()));
        assert!(ip.expr_effectful_in(outer_body, &eff_env, &Ctx::NONE));
    }
}

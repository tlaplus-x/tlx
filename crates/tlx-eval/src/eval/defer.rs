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
//! - [`Interp::expr_effectful_in`] short-circuits `ThunkMemo::is_proven_effect_free`
//!   in O(1) and caches `Ctx`-independent `OpVal::Lambda` scans in
//!   `Lambda::effect_cache`, keeping K-step folds strictly O(K).
//!
//! Under `env.has_poisoned_thunk_in(cx.keep_lazy) == false` (every normal
//! error-free call), `pre_defer_poisoned_arg` returns `None` after a single
//! bitmask check.

use std::sync::atomic::Ordering;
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
/// Whenever `shadowed` grows within an `Env`, callers truncate `clean_lets`
/// back to its pre-shadow length on exit so `LET` definitions that only appear
/// clean under extra shadowed locals never leak to outer siblings.
#[derive(Default)]
struct EnvScope {
    shadowed: Vec<LocalId>,
    seen_lets: Vec<DefId>,
    clean_lets: Vec<DefId>,
    /// Unshadowed locals in this `Env` already verified clean (`false`) during
    /// the current traversal, preventing exponential rescans when `LET`
    /// definitions reference the same `Binding::Name` local multiple times
    /// (e.g. `T == S \ {w}` where `w == CHOOSE x \in S : TRUE`).
    clean_locals: Vec<LocalId>,
}

impl EnvScope {
    fn with_shadowed(locals: &[LocalId]) -> Self {
        Self { shadowed: locals.to_vec(), seen_lets: Vec::new(), clean_lets: Vec::new(), clean_locals: Vec::new() }
    }

    /// Visit direct scoped children of `e`, returning `true` as soon as
    /// `pred` returns `true` for any child. Truncates `clean_lets` whenever a
    /// child introduces extra shadowed locals so shadow-dependent clean-LET
    /// entries never leak to outer siblings (`clean_locals` only records
    /// unshadowed lookups whose cross-environment walks use fresh `EnvScope`s,
    /// so it is shadow-independent within this `Env`).
    fn any_scoped_child(&mut self, e: &Expr, mut pred: impl FnMut(&Expr, &mut EnvScope) -> bool) -> bool {
        let base_shadowed = self.shadowed.len();
        !tlx_sema::visit::for_each_scoped_child(e, &mut self.shadowed, &mut |c, sh| {
            let grew = sh.len() > base_shadowed;
            let clean_lets_mark = self.clean_lets.len();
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
                self.clean_lets.truncate(clean_lets_mark);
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
        scope.seen_lets.push(d);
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
        if scope.clean_lets.contains(&d) || scope.seen_lets.contains(&d) {
            return false;
        }
        scope.seen_lets.push(d);
        let def = &self.prog.defs[d.idx()];
        let mark = scope.shadowed.len();
        let clean_mark = scope.clean_lets.len();
        let grew = !def.params.is_empty() || matches!(def.kind, DefKind::Fn { .. });
        scope.shadowed.extend_from_slice(&def.params);
        let found = self.def_body_applies_op_param(def, scope);
        scope.shadowed.truncate(mark);
        if grew {
            scope.clean_lets.truncate(clean_mark);
        }
        scope.seen_lets.pop();
        if !found {
            scope.clean_lets.push(d);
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
        if scope.shadowed.contains(&l) || scope.clean_locals.contains(&l) {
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
            scope.clean_locals.push(l);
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
                    let clean_mark = scope.clean_lets.len();
                    let hit = self.expr_mentions_poisoned_in(val, env, keep_lazy, scope, depth);
                    scope.clean_lets.truncate(clean_mark);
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
        if scope.clean_lets.contains(&d) || scope.seen_lets.contains(&d) {
            return false;
        }
        scope.seen_lets.push(d);
        let def = &self.prog.defs[d.idx()];
        let mark = scope.shadowed.len();
        let clean_mark = scope.clean_lets.len();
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
            scope.clean_lets.truncate(clean_mark);
        }
        scope.seen_lets.pop();
        if !found {
            scope.clean_lets.push(d);
        }
        found
    }

    /// Whether `e` in `(env, cx)` may have side effects, nondeterminism,
    /// action/temporal dependence, or runtime lazy callables that could hide
    /// effects. Fails closed (`true`) on depth limits or unresolved
    /// definitions so effectful arguments are never cached or skipped.
    pub(crate) fn expr_effectful_in(&self, e: &Expr, env: &Env, cx: &Ctx) -> bool {
        if self.program_has_effects
            && (cx.s0.is_some_and(|s| s.any(Value::has_lazy_callable))
                || cx.s1.is_some_and(|s| s.iter().flatten().any(Value::has_lazy_callable)))
        {
            return true;
        }
        let mut scope = EnvScope::default();
        let mut seen_defs = Vec::new();
        self.expr_effectful_walk(e, env, &mut scope, &mut seen_defs, 0)
    }

    fn expr_effectful_walk(&self, e: &Expr, env: &Env, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if depth > MAX_SCAN_DEPTH {
            return true;
        }
        match &*e.kind {
            ExprKind::Builtin { op, args } => {
                self.builtin_effectful_or_action(*op, seen_defs, depth)
                    || args.iter().any(|a| self.expr_effectful_walk(a, env, scope, seen_defs, depth))
            }
            ExprKind::Apply { op, args } => {
                self.op_ref_effectful(*op, env, scope, seen_defs, depth)
                    || args.iter().any(|a| self.expr_effectful_walk(a, env, scope, seen_defs, depth))
            }
            ExprKind::OpArg(op) => self.op_ref_effectful(*op, env, scope, seen_defs, depth),
            ExprKind::Const(c) => self.const_effectful(*c, env, scope, seen_defs, depth),
            ExprKind::Local(l) => self.local_effectful(*l, env, scope, seen_defs, depth),
            ExprKind::At => self.local_effectful(AT, env, scope, seen_defs, depth),
            // TLA+ LET definitions are lazy: inspect a LET DefId only when
            // referenced by `Apply` or `OpArg` in `body` (or transitively).
            ExprKind::Let { body, .. } => self.expr_effectful_walk(body, env, scope, seen_defs, depth),
            ExprKind::Except { base, updates } => {
                if self.expr_effectful_walk(base, env, scope, seen_defs, depth) {
                    return true;
                }
                for (keys, val) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            if ix.iter().any(|x| self.expr_effectful_walk(x, env, scope, seen_defs, depth)) {
                                return true;
                            }
                        }
                    }
                    scope.shadowed.push(AT);
                    let clean_mark = scope.clean_lets.len();
                    let eff = self.expr_effectful_walk(val, env, scope, seen_defs, depth);
                    scope.clean_lets.truncate(clean_mark);
                    scope.shadowed.pop();
                    if eff {
                        return true;
                    }
                }
                false
            }
            ExprKind::InstVar { .. }
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::TemporalQuant { .. } => true,
            _ => scope.any_scoped_child(e, |c, s| self.expr_effectful_walk(c, env, s, seen_defs, depth)),
        }
    }

    fn builtin_effectful_or_action(&self, b: Builtin, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if let Some(ov) = self.builtin_override(b) {
            let mut empty = EnvScope::default();
            return self.def_effectful_walk(ov, &Env::EMPTY, &mut empty, seen_defs, depth);
        }
        !self.constant_level_builtin(b)
    }

    fn local_effectful(&self, l: LocalId, env: &Env, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if scope.shadowed.contains(&l) || scope.clean_locals.contains(&l) {
            return false;
        }
        let eff = match env.lookup(l) {
            None => false,
            Some(Binding::Val(v)) => self.value_may_have_effects(v),
            Some(Binding::Thunk(t)) => {
                // Any thunk created by `defer.rs` (`ThunkMemo::effect_free`,
                // `from_err`, or `poisoned_pending`) was already proven
                // deterministic, effect-free, and non-action-level via
                // `!expr_effectful_in`; returning in O(1) avoids O(K^2)
                // rescans down K-step fold chains.
                if t.memo.as_ref().is_some_and(ThunkMemo::is_proven_effect_free) {
                    false
                } else {
                    let mut inner = EnvScope::default();
                    self.expr_effectful_walk(&t.expr, &t.env, &mut inner, seen_defs, depth + 1)
                }
            }
            Some(Binding::Name(id, aenv)) => {
                let mut inner = EnvScope::default();
                self.expr_effectful_walk(self.prog.arena_expr(*id), aenv, &mut inner, seen_defs, depth + 1)
            }
            Some(Binding::Op(_) | Binding::LetCache(_)) => true,
        };
        if !eff {
            scope.clean_locals.push(l);
        }
        eff
    }

    fn op_ref_effectful(&self, op: OpRef, env: &Env, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        match op {
            OpRef::Def(d) => self.def_effectful_walk(d, env, scope, seen_defs, depth),
            OpRef::Builtin(b) => self.builtin_effectful_or_action(b, seen_defs, depth),
            OpRef::Const(c) => self.const_effectful(c, env, scope, seen_defs, depth),
            OpRef::Param(l) => {
                if scope.shadowed.contains(&l) {
                    return false;
                }
                match env.lookup(l) {
                    Some(Binding::Op(OpVal::Ref(r))) => self.op_ref_effectful(*r, env, scope, seen_defs, depth + 1),
                    Some(Binding::Op(OpVal::Lambda(lam))) => match lam.effect_cache.load(Ordering::Relaxed) {
                        1 => false,
                        2 => true,
                        _ => {
                            let mut inner = EnvScope::with_shadowed(&lam.params);
                            let mut lam_seen = Vec::new();
                            let eff = self.expr_effectful_walk(&lam.body, &lam.env, &mut inner, &mut lam_seen, depth + 1);
                            // Never persist a deep-nesting depth-cutoff `true`
                            // as permanent; `eff == false` is exact at any
                            // depth, and `depth == 0` had the full budget.
                            if !eff || depth == 0 {
                                lam.effect_cache.store(1 + eff as u8, Ordering::Relaxed);
                            }
                            eff
                        }
                    },
                    _ => true,
                }
            }
        }
    }

    fn const_effectful(&self, c: ConstId, env: &Env, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        match &self.consts[c.idx()] {
            None => false,
            Some(ConstVal::Value(v)) => self.value_may_have_effects(v),
            Some(ConstVal::Def(d)) => self.def_effectful_walk(*d, env, scope, seen_defs, depth),
            Some(ConstVal::Op(r)) => self.op_ref_effectful(*r, env, scope, seen_defs, depth),
            Some(ConstVal::Table(rows)) => {
                self.program_has_effects && rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(Value::has_lazy_callable))
            }
        }
    }

    fn def_effectful_walk(&self, d: DefId, env: &Env, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if let Some(v) = self.def_value.get(&d) {
            return self.value_may_have_effects(v);
        }
        let t = self.redirect_def(d);
        if let Some(v) = self.def_value.get(&t) {
            return self.value_may_have_effects(v);
        }
        if let Some(b) = self.prog.defs[t.idx()].builtin {
            return self.builtin_effectful_or_action(b, seen_defs, depth);
        }
        let def = &self.prog.defs[t.idx()];
        if self.prog.def_is_let(t) {
            if scope.clean_lets.contains(&t) || scope.seen_lets.contains(&t) {
                return false;
            }
            scope.seen_lets.push(t);
            let mark = scope.shadowed.len();
            let clean_mark = scope.clean_lets.len();
            let grew = !def.params.is_empty() || matches!(def.kind, DefKind::Fn { .. });
            scope.shadowed.extend_from_slice(&def.params);
            let eff = self.def_body_effectful(def, env, scope, seen_defs, depth);
            scope.shadowed.truncate(mark);
            if grew {
                scope.clean_lets.truncate(clean_mark);
            }
            scope.seen_lets.pop();
            if !eff {
                scope.clean_lets.push(t);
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
        if !self.def_effectful_strict[t.idx()] {
            return self.def_by_name[t.idx()];
        }
        // Non-LET defs are closed over `&Env::EMPTY`: once proven effect-free,
        // keep them in `seen_defs` so diamond call graphs stay linear.
        if seen_defs.contains(&t) {
            return false;
        }
        seen_defs.push(t);
        let mut inner = EnvScope::with_shadowed(&def.params);
        self.def_body_effectful(def, &Env::EMPTY, &mut inner, seen_defs, depth)
    }

    fn def_body_effectful(&self, def: &Def, env: &Env, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        match &def.kind {
            DefKind::Op(body) => self.expr_effectful_walk(body, env, scope, seen_defs, depth),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if self.expr_effectful_walk(&b.set, env, scope, seen_defs, depth) {
                        hit = true;
                        break;
                    }
                    scope.shadowed.extend_from_slice(b.vars.locals());
                }
                hit || self.expr_effectful_walk(body, env, scope, seen_defs, depth)
            }
            DefKind::Pending => true,
        }
    }
}

//! Deferred-error argument binding and poisoned-thunk pre-deferral.
//!
//! Non-strict user definitions (`def_defer_errors[d]`) evaluate arguments
//! eagerly on the fast path and defer non-depth failures to call-by-name
//! bindings so unused failing arguments match TLC's lazy semantics. To avoid
//! exponential re-evaluation across nested folds (`ApaFoldSet`,
//! `ApaFoldSeqLeft`, or recursive user folds) in both strict (`!keep_lazy`)
//! and `keep_lazy` (`FnApp` receiver) contexts:
//!
//! - [`Interp::bind_deferred_err`] records unprimed, unshifted, non-effectful
//!   failures in `ThunkMemo::from_err(cx.keep_lazy, err)`.
//! - [`Interp::pre_defer_poisoned_arg`] skips eager evaluation when an
//!   effect-free argument mentions a local already bound to a poisoned `Thunk`
//!   in the same `cx.keep_lazy` mode (forwarding a direct `Local` in O(1), or
//!   binding a compound expression with
//!   `ThunkMemo::poisoned_pending(cx.keep_lazy)` so subsequent fold steps also
//!   pre-defer without re-forcing).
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
/// Whenever `shadowed` grows within an `Env`, callers truncate `clean_lets`
/// back to its pre-shadow length on exit so `LET` definitions that only appear
/// clean under extra shadowed locals never leak to outer siblings.
#[derive(Default)]
struct EnvScope {
    shadowed: Vec<LocalId>,
    seen_lets: Vec<DefId>,
    clean_lets: Vec<DefId>,
}

impl EnvScope {
    fn with_shadowed(locals: &[LocalId]) -> Self {
        Self { shadowed: locals.to_vec(), seen_lets: Vec::new(), clean_lets: Vec::new() }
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

    /// Shared eager-argument binding helper for `bind_params` (`eval.rs`) and
    /// `exec_call` (`code.rs`).
    #[inline]
    pub(crate) fn bind_eager_arg(
        self: &Arc<Self>,
        a: &Expr,
        env: &Env,
        cx: &Ctx,
        defer_errors: bool,
        eval: impl FnOnce() -> EResult<Value>,
    ) -> EResult<Binding> {
        if defer_errors {
            if let Some(b) = self.pre_defer_poisoned_arg(a, env, cx) {
                return Ok(b);
            }
        }
        match eval() {
            Ok(v) => Ok(Binding::Val(v)),
            Err(e) if defer_errors && !crate::depth::is_depth_error(&e) => Ok(self.bind_deferred_err(a, env, cx, e)),
            Err(e) => Err(e),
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

    fn local_mentions_poisoned(&self, l: LocalId, env: &Env, keep_lazy: bool, shadowed: &[LocalId], depth: usize) -> bool {
        if shadowed.contains(&l) {
            return false;
        }
        match env.lookup(l) {
            Some(Binding::Thunk(t)) => t.is_poisoned_in(keep_lazy),
            Some(Binding::Name(id, aenv)) if aenv.has_poisoned_thunk_in(keep_lazy) => {
                let mut inner = EnvScope::default();
                self.expr_mentions_poisoned_in(self.prog.arena_expr(*id), aenv, keep_lazy, &mut inner, depth + 1)
            }
            Some(Binding::Op(OpVal::Lambda { params, body, env: lenv })) if lenv.has_poisoned_thunk_in(keep_lazy) => {
                let mut inner = EnvScope::with_shadowed(params);
                self.expr_mentions_poisoned_in(body, lenv, keep_lazy, &mut inner, depth + 1)
            }
            _ => false,
        }
    }

    fn expr_mentions_poisoned_in(&self, e: &Expr, env: &Env, keep_lazy: bool, scope: &mut EnvScope, depth: usize) -> bool {
        if depth > MAX_SCAN_DEPTH || !env.has_poisoned_thunk_in(keep_lazy) {
            return false;
        }
        match &*e.kind {
            ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) => {
                self.local_mentions_poisoned(*l, env, keep_lazy, &scope.shadowed, depth)
            }
            ExprKind::At => self.local_mentions_poisoned(AT, env, keep_lazy, &scope.shadowed, depth),
            ExprKind::Apply { op: OpRef::Param(l), args } => {
                self.local_mentions_poisoned(*l, env, keep_lazy, &scope.shadowed, depth)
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
            _ => {
                let base_shadowed = scope.shadowed.len();
                !tlx_sema::visit::for_each_scoped_child(e, &mut scope.shadowed, &mut |c, sh| {
                    let grew = sh.len() > base_shadowed;
                    let clean_mark = scope.clean_lets.len();
                    let mut child_scope = EnvScope {
                        shadowed: std::mem::take(sh),
                        seen_lets: std::mem::take(&mut scope.seen_lets),
                        clean_lets: std::mem::take(&mut scope.clean_lets),
                    };
                    let hit = self.expr_mentions_poisoned_in(c, env, keep_lazy, &mut child_scope, depth);
                    *sh = child_scope.shadowed;
                    scope.seen_lets = child_scope.seen_lets;
                    scope.clean_lets = child_scope.clean_lets;
                    if grew {
                        scope.clean_lets.truncate(clean_mark);
                    }
                    !hit
                })
            }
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
        self.expr_effectful_walk(e, env, cx, &mut scope, &mut seen_defs, 0)
    }

    fn expr_effectful_walk(&self, e: &Expr, env: &Env, cx: &Ctx, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if depth > MAX_SCAN_DEPTH {
            return true;
        }
        match &*e.kind {
            ExprKind::Builtin { op, args } => {
                self.builtin_effectful_or_action(*op, cx, seen_defs, depth)
                    || args.iter().any(|a| self.expr_effectful_walk(a, env, cx, scope, seen_defs, depth))
            }
            ExprKind::Apply { op, args } => {
                self.op_ref_effectful(*op, env, cx, scope, seen_defs, depth)
                    || args.iter().any(|a| self.expr_effectful_walk(a, env, cx, scope, seen_defs, depth))
            }
            ExprKind::OpArg(op) => self.op_ref_effectful(*op, env, cx, scope, seen_defs, depth),
            ExprKind::Const(c) => self.const_effectful(*c, env, cx, scope, seen_defs, depth),
            ExprKind::Local(l) => self.local_effectful(*l, env, cx, &scope.shadowed, seen_defs, depth),
            ExprKind::At => self.local_effectful(AT, env, cx, &scope.shadowed, seen_defs, depth),
            // TLA+ LET definitions are lazy: inspect a LET DefId only when
            // referenced by `Apply` or `OpArg` in `body` (or transitively).
            ExprKind::Let { body, .. } => self.expr_effectful_walk(body, env, cx, scope, seen_defs, depth),
            ExprKind::Except { base, updates } => {
                if self.expr_effectful_walk(base, env, cx, scope, seen_defs, depth) {
                    return true;
                }
                for (keys, val) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            if ix.iter().any(|x| self.expr_effectful_walk(x, env, cx, scope, seen_defs, depth)) {
                                return true;
                            }
                        }
                    }
                    scope.shadowed.push(AT);
                    let clean_mark = scope.clean_lets.len();
                    let eff = self.expr_effectful_walk(val, env, cx, scope, seen_defs, depth);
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
            _ => {
                let base_shadowed = scope.shadowed.len();
                !tlx_sema::visit::for_each_scoped_child(e, &mut scope.shadowed, &mut |c, sh| {
                    let grew = sh.len() > base_shadowed;
                    let clean_mark = scope.clean_lets.len();
                    let mut child_scope = EnvScope {
                        shadowed: std::mem::take(sh),
                        seen_lets: std::mem::take(&mut scope.seen_lets),
                        clean_lets: std::mem::take(&mut scope.clean_lets),
                    };
                    let eff = self.expr_effectful_walk(c, env, cx, &mut child_scope, seen_defs, depth);
                    *sh = child_scope.shadowed;
                    scope.seen_lets = child_scope.seen_lets;
                    scope.clean_lets = child_scope.clean_lets;
                    if grew {
                        scope.clean_lets.truncate(clean_mark);
                    }
                    !eff
                })
            }
        }
    }

    fn builtin_effectful_or_action(&self, b: Builtin, cx: &Ctx, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if let Some(ov) = self.builtin_override(b) {
            let mut empty = EnvScope::default();
            return self.def_effectful_walk(ov, &Env::EMPTY, cx, &mut empty, seen_defs, depth);
        }
        !self.constant_level_builtin(b)
    }

    fn local_effectful(&self, l: LocalId, env: &Env, cx: &Ctx, shadowed: &[LocalId], seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if shadowed.contains(&l) {
            return false;
        }
        match env.lookup(l) {
            None => false,
            Some(Binding::Val(v)) => self.value_may_have_effects(v),
            Some(Binding::Thunk(t)) => {
                // A poisoned deferred-error thunk was already proven
                // effect-free when created; checking in O(1) avoids quadratic
                // rescans over fold chains.
                if t.is_poisoned_in(cx.keep_lazy) && (!self.program_has_effects || t.has_pending_poison_in(cx.keep_lazy)) {
                    return false;
                }
                if let Some(Ok(v)) = t.memo.as_ref().and_then(|m| m.get(cx.keep_lazy)) {
                    return self.value_may_have_effects(v);
                }
                let mut inner = EnvScope::default();
                self.expr_effectful_walk(&t.expr, &t.env, cx, &mut inner, seen_defs, depth + 1)
            }
            Some(Binding::Name(id, aenv)) => {
                let mut inner = EnvScope::default();
                self.expr_effectful_walk(self.prog.arena_expr(*id), aenv, cx, &mut inner, seen_defs, depth + 1)
            }
            Some(Binding::Op(_) | Binding::LetCache(_)) => true,
        }
    }

    fn op_ref_effectful(&self, op: OpRef, env: &Env, cx: &Ctx, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        match op {
            OpRef::Def(d) => self.def_effectful_walk(d, env, cx, scope, seen_defs, depth),
            OpRef::Builtin(b) => self.builtin_effectful_or_action(b, cx, seen_defs, depth),
            OpRef::Const(c) => self.const_effectful(c, env, cx, scope, seen_defs, depth),
            OpRef::Param(l) => {
                if scope.shadowed.contains(&l) {
                    return false;
                }
                match env.lookup(l) {
                    Some(Binding::Op(OpVal::Ref(r))) => self.op_ref_effectful(*r, env, cx, scope, seen_defs, depth + 1),
                    Some(Binding::Op(OpVal::Lambda { params, body, env: lenv })) => {
                        let mut inner = EnvScope::with_shadowed(params);
                        self.expr_effectful_walk(body, lenv, cx, &mut inner, seen_defs, depth + 1)
                    }
                    _ => true,
                }
            }
        }
    }

    fn const_effectful(&self, c: ConstId, env: &Env, cx: &Ctx, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        match &self.consts[c.idx()] {
            None => false,
            Some(ConstVal::Value(v)) => self.value_may_have_effects(v),
            Some(ConstVal::Def(d)) => self.def_effectful_walk(*d, env, cx, scope, seen_defs, depth),
            Some(ConstVal::Op(r)) => self.op_ref_effectful(*r, env, cx, scope, seen_defs, depth),
            Some(ConstVal::Table(rows)) => {
                self.program_has_effects && rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(Value::has_lazy_callable))
            }
        }
    }

    fn def_effectful_walk(&self, d: DefId, env: &Env, cx: &Ctx, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if let Some(v) = self.def_value.get(&d) {
            return self.value_may_have_effects(v);
        }
        let t = self.redirect_def(d);
        if let Some(v) = self.def_value.get(&t) {
            return self.value_may_have_effects(v);
        }
        if let Some(b) = self.prog.defs[t.idx()].builtin {
            return self.builtin_effectful_or_action(b, cx, seen_defs, depth);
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
            let eff = self.def_body_effectful(def, env, cx, scope, seen_defs, depth);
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
        self.def_body_effectful(def, &Env::EMPTY, cx, &mut inner, seen_defs, depth)
    }

    fn def_body_effectful(&self, def: &Def, env: &Env, cx: &Ctx, scope: &mut EnvScope, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        match &def.kind {
            DefKind::Op(body) => self.expr_effectful_walk(body, env, cx, scope, seen_defs, depth),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if self.expr_effectful_walk(&b.set, env, cx, scope, seen_defs, depth) {
                        hit = true;
                        break;
                    }
                    scope.shadowed.extend_from_slice(b.vars.locals());
                }
                hit || self.expr_effectful_walk(body, env, cx, scope, seen_defs, depth)
            }
            DefKind::Pending => true,
        }
    }
}

//! Deferred-error argument binding and poisoned-thunk pre-deferral.
//!
//! Non-strict user definitions (`def_defer_errors[d]`) evaluate arguments
//! eagerly on the fast path and defer non-depth failures to call-by-name
//! bindings so unused failing arguments match TLC's lazy semantics. To avoid
//! exponential re-evaluation across nested folds (`ApaFoldSet`,
//! `ApaFoldSeqLeft`, or recursive user folds):
//!
//! - [`Interp::bind_deferred_err`] records strict (`!keep_lazy`), unprimed,
//!   unshifted, non-effectful failures in `ThunkMemo::from_err(err)`.
//! - [`Interp::pre_defer_poisoned_arg`] skips eager evaluation when an
//!   effect-free argument mentions a local already bound to a poisoned
//!   `Thunk` (forwarding a direct `Local` in O(1), or binding a compound
//!   expression with `ThunkMemo::poisoned_pending()` so subsequent fold steps
//!   also pre-defer without re-forcing).
//!
//! Under `env.has_poisoned_thunk() == false` (every normal error-free call),
//! `pre_defer_poisoned_arg` returns `None` after a single boolean check.

use std::sync::Arc;

use tlx_sema::builtins::Builtin;
use tlx_sema::hir::{ConstId, DefId, DefKind, ExceptKey, Expr, ExprKind, LocalId, OpRef};
use tlx_value::Value;

use crate::env::{Binding, Env, OpVal, Thunk, ThunkMemo, AT};
use crate::error::{EResult, EvalError};
use crate::eval::Ctx;
use crate::interp::{ConstVal, Interp};

/// Depth limit for indirect closure / by-name / `LET` scans (module-level
/// definitions are bounded directly by `seen_defs`).
const MAX_SCAN_DEPTH: usize = 16;

impl Interp {
    /// If `a` is an effect-free argument that references an already-poisoned
    /// local in `env`, return a deferred `Binding::Thunk` without eagerly
    /// forcing `a`.
    ///
    /// Returns `None` in O(1) when `env` contains no poisoned thunks, or under
    /// `keep_lazy`, `primed`, or `shifted` contexts.
    #[inline]
    pub(crate) fn pre_defer_poisoned_arg(&self, a: &Expr, env: &Env, cx: &Ctx) -> Option<Binding> {
        if !env.has_poisoned_thunk() || cx.keep_lazy || cx.primed || cx.shifted {
            return None;
        }
        self.pre_defer_poisoned_arg_slow(a, env, cx)
    }

    #[inline(never)]
    fn pre_defer_poisoned_arg_slow(&self, a: &Expr, env: &Env, cx: &Ctx) -> Option<Binding> {
        if let ExprKind::Local(l) = &*a.kind {
            match env.lookup(*l) {
                Some(b @ Binding::Thunk(t)) if t.is_poisoned() => return Some(b.clone()),
                Some(Binding::Name(_, aenv)) if aenv.has_poisoned_thunk() => {}
                _ => return None,
            }
        }
        if self.expr_mentions_poisoned_local(a, env) && !self.expr_effectful_in(a, env, cx) {
            return Some(Binding::Thunk(Arc::new(Thunk { expr: a.clone(), env: env.clone(), memo: Some(ThunkMemo::poisoned_pending()) })));
        }
        None
    }

    /// Bind an argument `a` whose eager evaluation failed with a non-depth
    /// error `err`.
    ///
    /// When `!cx.keep_lazy && !cx.primed && !cx.shifted` and `a` is
    /// deterministic and effect-free in `(env, cx)`, pre-populates a strict
    /// `ThunkMemo::from_err(err)` so later strict reads fail in O(1) while
    /// `keep_lazy` reads still re-evaluate lazily. Otherwise falls back to an
    /// unmemoized `bind_by_name`.
    #[inline(never)]
    pub(crate) fn bind_deferred_err(&self, a: &Expr, env: &Env, cx: &Ctx, err: EvalError) -> Binding {
        if !cx.keep_lazy && !cx.primed && !cx.shifted && !self.expr_effectful_in(a, env, cx) {
            if let ExprKind::Local(l) = &*a.kind {
                if let Some(b @ Binding::Thunk(t)) = env.lookup(*l) {
                    if t.has_strict_err() {
                        return b.clone();
                    }
                }
            }
            return Binding::Thunk(Arc::new(Thunk { expr: a.clone(), env: env.clone(), memo: Some(ThunkMemo::from_err(err)) }));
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
    /// `LET` definition, through an `OpVal::Lambda` closure, or through a
    /// `Binding::Name` indirection) whose binding in `env` is a poisoned
    /// `Thunk`.
    fn expr_mentions_poisoned_local(&self, e: &Expr, env: &Env) -> bool {
        let mut shadowed = Vec::new();
        let mut seen_defs = Vec::new();
        self.expr_mentions_poisoned_in(e, env, &mut shadowed, &mut seen_defs, 0)
    }

    fn local_mentions_poisoned(&self, l: LocalId, env: &Env, shadowed: &[LocalId], seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if shadowed.contains(&l) {
            return false;
        }
        match env.lookup(l) {
            Some(Binding::Thunk(t)) => t.is_poisoned(),
            Some(Binding::Name(id, aenv)) if aenv.has_poisoned_thunk() => {
                let mut inner = Vec::new();
                self.expr_mentions_poisoned_in(self.prog.arena_expr(*id), aenv, &mut inner, seen_defs, depth + 1)
            }
            Some(Binding::Op(OpVal::Lambda { params, body, env: lenv })) if lenv.has_poisoned_thunk() => {
                let mut inner = params.to_vec();
                self.expr_mentions_poisoned_in(body, lenv, &mut inner, seen_defs, depth + 1)
            }
            _ => false,
        }
    }

    fn expr_mentions_poisoned_in(
        &self,
        e: &Expr,
        env: &Env,
        shadowed: &mut Vec<LocalId>,
        seen_defs: &mut Vec<DefId>,
        depth: usize,
    ) -> bool {
        if depth > MAX_SCAN_DEPTH || !env.has_poisoned_thunk() {
            return false;
        }
        match &*e.kind {
            ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) => self.local_mentions_poisoned(*l, env, shadowed, seen_defs, depth),
            ExprKind::At => self.local_mentions_poisoned(AT, env, shadowed, seen_defs, depth),
            ExprKind::Apply { op: OpRef::Param(l), args } => {
                self.local_mentions_poisoned(*l, env, shadowed, seen_defs, depth)
                    || args.iter().any(|a| self.expr_mentions_poisoned_in(a, env, shadowed, seen_defs, depth))
            }
            ExprKind::Apply { op: OpRef::Def(d), args } if self.prog.def_is_let(*d) => {
                self.let_def_mentions_poisoned(*d, env, shadowed, seen_defs, depth + 1)
                    || args.iter().any(|a| self.expr_mentions_poisoned_in(a, env, shadowed, seen_defs, depth))
            }
            ExprKind::OpArg(OpRef::Def(d)) if self.prog.def_is_let(*d) => {
                self.let_def_mentions_poisoned(*d, env, shadowed, seen_defs, depth + 1)
            }
            ExprKind::Let { defs, body } => {
                defs.iter().any(|d| self.let_def_mentions_poisoned(*d, env, shadowed, seen_defs, depth + 1))
                    || self.expr_mentions_poisoned_in(body, env, shadowed, seen_defs, depth)
            }
            ExprKind::Except { base, updates } => {
                if self.expr_mentions_poisoned_in(base, env, shadowed, seen_defs, depth) {
                    return true;
                }
                for (keys, val) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            if ix.iter().any(|x| self.expr_mentions_poisoned_in(x, env, shadowed, seen_defs, depth)) {
                                return true;
                            }
                        }
                    }
                    shadowed.push(AT);
                    let hit = self.expr_mentions_poisoned_in(val, env, shadowed, seen_defs, depth);
                    shadowed.pop();
                    if hit {
                        return true;
                    }
                }
                false
            }
            _ => !tlx_sema::visit::for_each_scoped_child(e, shadowed, &mut |c, sh| {
                !self.expr_mentions_poisoned_in(c, env, sh, seen_defs, depth)
            }),
        }
    }

    fn let_def_mentions_poisoned(
        &self,
        d: DefId,
        env: &Env,
        shadowed: &mut Vec<LocalId>,
        seen_defs: &mut Vec<DefId>,
        depth: usize,
    ) -> bool {
        if depth > MAX_SCAN_DEPTH || seen_defs.contains(&d) {
            return false;
        }
        seen_defs.push(d);
        let def = &self.prog.defs[d.idx()];
        let mark = shadowed.len();
        shadowed.extend_from_slice(&def.params);
        let found = match &def.kind {
            DefKind::Op(body) => self.expr_mentions_poisoned_in(body, env, shadowed, seen_defs, depth),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if self.expr_mentions_poisoned_in(&b.set, env, shadowed, seen_defs, depth) {
                        hit = true;
                        break;
                    }
                    shadowed.extend_from_slice(b.vars.locals());
                }
                hit || self.expr_mentions_poisoned_in(body, env, shadowed, seen_defs, depth)
            }
            DefKind::Pending => false,
        };
        shadowed.truncate(mark);
        seen_defs.pop();
        found
    }

    /// Whether `e` in `(env, cx)` may have side effects, nondeterminism,
    /// action/temporal dependence, or runtime lazy callables that could hide
    /// effects. Fails closed (`true`) on depth limits or unresolved
    /// definitions so effectful arguments are never cached or skipped.
    pub(crate) fn expr_effectful_in(&self, e: &Expr, env: &Env, cx: &Ctx) -> bool {
        if cx.s0.is_some_and(|s| s.any(Value::has_lazy_callable)) || cx.s1.is_some_and(|s| s.iter().flatten().any(Value::has_lazy_callable))
        {
            return true;
        }
        let mut shadowed = Vec::new();
        let mut seen_defs = Vec::new();
        self.expr_effectful_walk(e, env, cx, &mut shadowed, &mut seen_defs, 0)
    }

    fn expr_effectful_walk(
        &self,
        e: &Expr,
        env: &Env,
        cx: &Ctx,
        shadowed: &mut Vec<LocalId>,
        seen_defs: &mut Vec<DefId>,
        depth: usize,
    ) -> bool {
        if depth > MAX_SCAN_DEPTH {
            return true;
        }
        match &*e.kind {
            ExprKind::Builtin { op, args } => {
                self.builtin_effectful_or_action(*op, env, cx, seen_defs, depth + 1)
                    || args.iter().any(|a| self.expr_effectful_walk(a, env, cx, shadowed, seen_defs, depth))
            }
            ExprKind::Apply { op, args } => {
                self.op_ref_effectful(*op, env, cx, shadowed, seen_defs, depth)
                    || args.iter().any(|a| self.expr_effectful_walk(a, env, cx, shadowed, seen_defs, depth))
            }
            ExprKind::OpArg(op) => self.op_ref_effectful(*op, env, cx, shadowed, seen_defs, depth),
            ExprKind::Const(c) => self.const_effectful(*c, env, cx, shadowed, seen_defs, depth),
            ExprKind::Local(l) => self.local_effectful(*l, env, cx, shadowed, seen_defs, depth + 1),
            ExprKind::At => self.local_effectful(AT, env, cx, shadowed, seen_defs, depth + 1),
            ExprKind::Let { defs, body } => {
                defs.iter().any(|d| self.def_effectful_walk(*d, env, cx, shadowed, seen_defs, depth + 1))
                    || self.expr_effectful_walk(body, env, cx, shadowed, seen_defs, depth)
            }
            ExprKind::Except { base, updates } => {
                if self.expr_effectful_walk(base, env, cx, shadowed, seen_defs, depth) {
                    return true;
                }
                for (keys, val) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            if ix.iter().any(|x| self.expr_effectful_walk(x, env, cx, shadowed, seen_defs, depth)) {
                                return true;
                            }
                        }
                    }
                    shadowed.push(AT);
                    let eff = self.expr_effectful_walk(val, env, cx, shadowed, seen_defs, depth);
                    shadowed.pop();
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
            _ => !tlx_sema::visit::for_each_scoped_child(e, shadowed, &mut |c, sh| {
                !self.expr_effectful_walk(c, env, cx, sh, seen_defs, depth)
            }),
        }
    }

    fn builtin_effectful_or_action(&self, b: Builtin, env: &Env, cx: &Ctx, seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if let Some(ov) = self.builtin_override(b) {
            return self.def_effectful_walk(ov, env, cx, &[], seen_defs, depth);
        }
        !self.constant_level_builtin(b)
    }

    fn local_effectful(&self, l: LocalId, env: &Env, cx: &Ctx, shadowed: &[LocalId], seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if shadowed.contains(&l) {
            return false;
        }
        match env.lookup(l) {
            None => false,
            Some(Binding::Val(v)) => v.has_lazy_callable(),
            Some(Binding::Thunk(t)) => {
                // A poisoned thunk was already proven effect-free when created;
                // checking in O(1) avoids quadratic rescans over fold chains.
                if t.is_poisoned() {
                    return false;
                }
                if let Some(Ok(v)) = t.memo.as_ref().and_then(ThunkMemo::get) {
                    return v.has_lazy_callable();
                }
                self.expr_effectful_walk(&t.expr, &t.env, cx, &mut Vec::new(), seen_defs, depth)
            }
            Some(Binding::Name(id, aenv)) => {
                self.expr_effectful_walk(self.prog.arena_expr(*id), aenv, cx, &mut Vec::new(), seen_defs, depth)
            }
            Some(Binding::Op(_) | Binding::LetCache(_)) => true,
        }
    }

    fn op_ref_effectful(&self, op: OpRef, env: &Env, cx: &Ctx, shadowed: &[LocalId], seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        match op {
            OpRef::Def(d) => self.def_effectful_walk(d, env, cx, shadowed, seen_defs, depth),
            OpRef::Builtin(b) => self.builtin_effectful_or_action(b, env, cx, seen_defs, depth),
            OpRef::Const(c) => self.const_effectful(c, env, cx, shadowed, seen_defs, depth),
            OpRef::Param(l) => {
                if shadowed.contains(&l) {
                    return false;
                }
                match env.lookup(l) {
                    Some(Binding::Op(OpVal::Ref(r))) => self.op_ref_effectful(*r, env, cx, shadowed, seen_defs, depth + 1),
                    Some(Binding::Op(OpVal::Lambda { params, body, env: lenv })) => {
                        let mut lshadowed = params.to_vec();
                        self.expr_effectful_walk(body, lenv, cx, &mut lshadowed, seen_defs, depth + 1)
                    }
                    _ => true,
                }
            }
        }
    }

    fn const_effectful(&self, c: ConstId, env: &Env, cx: &Ctx, shadowed: &[LocalId], seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        match &self.consts[c.idx()] {
            None => false,
            Some(ConstVal::Value(v)) => v.has_lazy_callable(),
            Some(ConstVal::Def(d)) => self.def_effectful_walk(*d, env, cx, shadowed, seen_defs, depth),
            Some(ConstVal::Op(r)) => self.op_ref_effectful(*r, env, cx, shadowed, seen_defs, depth),
            Some(ConstVal::Table(rows)) => rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(Value::has_lazy_callable)),
        }
    }

    fn def_effectful_walk(&self, d: DefId, env: &Env, cx: &Ctx, shadowed: &[LocalId], seen_defs: &mut Vec<DefId>, depth: usize) -> bool {
        if let Some(v) = self.def_value.get(&d) {
            return v.has_lazy_callable();
        }
        let t = self.redirect_def(d);
        if let Some(v) = self.def_value.get(&t) {
            return v.has_lazy_callable();
        }
        if let Some(b) = self.prog.defs[t.idx()].builtin {
            return self.builtin_effectful_or_action(b, env, cx, seen_defs, depth);
        }
        let is_let = self.prog.def_is_let(t);
        if is_let && depth > MAX_SCAN_DEPTH {
            return true;
        }
        if !is_let {
            if self.def_const[t.idx()] && self.const_cache[t.idx()].get().is_some_and(|r| r.as_ref().is_ok_and(Value::has_lazy_callable)) {
                return true;
            }
            if self.def_effectful[t.idx()] {
                return true;
            }
            if !self.def_effectful_strict[t.idx()] {
                return self.def_by_name[t.idx()];
            }
        }
        if seen_defs.contains(&t) {
            return false;
        }
        seen_defs.push(t);
        let def = &self.prog.defs[t.idx()];
        let mut inner_shadowed = if is_let { shadowed.to_vec() } else { Vec::new() };
        inner_shadowed.extend_from_slice(&def.params);
        let body_env = if is_let { env } else { &Env::EMPTY };
        let next_depth = if is_let { depth + 1 } else { depth };
        let eff = match &def.kind {
            DefKind::Op(body) => self.expr_effectful_walk(body, body_env, cx, &mut inner_shadowed, seen_defs, next_depth),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if self.expr_effectful_walk(&b.set, body_env, cx, &mut inner_shadowed, seen_defs, next_depth) {
                        hit = true;
                        break;
                    }
                    inner_shadowed.extend_from_slice(b.vars.locals());
                }
                hit || self.expr_effectful_walk(body, body_env, cx, &mut inner_shadowed, seen_defs, next_depth)
            }
            DefKind::Pending => true,
        };
        // Non-LET defs are closed over `&Env::EMPTY`: once proven effect-free,
        // keep them in `seen_defs` so diamond call graphs stay linear.
        if is_let {
            seen_defs.pop();
        }
        eff
    }
}

//! Deferred-error argument binding, higher-order call-by-need binding, and
//! poisoned-thunk pre-deferral.
//!
//! Non-strict user definitions (`def_defer_errors[d]`) evaluate arguments
//! eagerly on the fast path and defer non-depth failures to call-by-name
//! bindings so unused failing arguments match TLC's lazy semantics. To avoid
//! exponential re-evaluation across nested folds (`ApaFoldSet`,
//! `ApaFoldSeqLeft`, `Repeat`, or recursive user folds) across unprimed,
//! primed (`(e)'`), shifted (`ENABLED`, `A \cdot B`), and fixed-frame action
//! (`x'`, `UNCHANGED y`) contexts in both strict (`!keep_lazy`) and
//! `keep_lazy` (`FnApp` receiver) modes:
//!
//! - Every `ThunkMemo` is stamped with a monotonic `owner_frame_id` (`0` for
//!   constant-level expressions, or `cx.state_frame_id()` for state-level /
//!   fixed-frame `Prime`/`Unchanged` expressions) and only hits when
//!   `memo.matches_frame(cx.state_frame_id())`, preventing stale reads across
//!   nested `ENABLED`, `A \cdot B`, `e'`, or `Enumerator` `s1` backtracks.
//! - [`Interp::try_bind_ho_recursive_arg`] binds pure value arguments that
//!   apply an operator parameter inside a higher-order recursive definition
//!   (`def_ho_recursive[d]`) directly as call-by-need `Binding::Thunk`s with
//!   frame-stamped `ThunkMemo::effect_free`, avoiding O(2^D) Step-1 + Step-K
//!   re-evaluation when a fold body fails before reading its accumulator while
//!   preserving eager execution for effectful fold operators.
//! - [`Interp::bind_deferred_err`] records deterministic, effect-free failures
//!   in frame-stamped `ThunkMemo::from_err`.
//! - [`Interp::pre_defer_poisoned_arg`] skips eager evaluation when an
//!   effect-free argument mentions a local already bound to a poisoned `Thunk`
//!   in the same `(cx.keep_lazy(), cx.state_frame_id())` frame (forwarding a
//!   direct `Local` in O(1), or binding a compound expression with
//!   `ThunkMemo::poisoned_pending` so subsequent fold steps also pre-defer
//!   without re-forcing).
//! - [`Interp::expr_purity_in`] separates pure side effects (`DeferPurity::Impure`)
//!   from fixed-frame action reads (`DeferPurity::FrameAction`: non-overridden
//!   `Prime`/`Unchanged`), state-level expressions (`DeferPurity::StateLevel`,
//!   including native `ENABLED A`), and constant-level expressions
//!   (`DeferPurity::Constant`), short-circuiting `ThunkMemo::proven_purity`
//!   and caching mode-separated `OpVal::Lambda` scans in
//!   `Lambda::effect_cache`, keeping K-step folds strictly O(K).
//!
//! Under `env.has_poisoned_thunk_in(cx.keep_lazy()) == false` (every normal
//! error-free call), `pre_defer_poisoned_arg` returns `None` after a single
//! bitmask check.

use std::sync::Arc;

use tlx_sema::builtins::Builtin;
use tlx_sema::hir::{ConstId, Def, DefId, DefKind, ExceptKey, Expr, ExprKind, LocalId, OpRef};
use tlx_value::Value;

use crate::env::{Binding, DeferPurity, Env, OpVal, Thunk, ThunkMemo, AT};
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
struct EnvScope<T = ()> {
    shadowed: Vec<LocalId>,
    seen_lets: [Vec<DefId>; 2],
    clean_lets: [Vec<(DefId, T)>; 2],
    /// Unshadowed locals in this `Env` already verified during the current
    /// traversal (separated by `in_enabled as usize`), preventing exponential
    /// rescans when `LET` definitions reference the same `Binding::Name` local
    /// multiple times (e.g. `T == S \ {w}` where `w == CHOOSE x \in S : TRUE`).
    clean_locals: [Vec<(LocalId, T)>; 2],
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
    fn marks_of(clean_lets: &[Vec<(DefId, T)>; 2]) -> [usize; 2] {
        [clean_lets[0].len(), clean_lets[1].len()]
    }

    #[inline]
    fn truncate_of(clean_lets: &mut [Vec<(DefId, T)>; 2], marks: [usize; 2]) {
        clean_lets[0].truncate(marks[0]);
        clean_lets[1].truncate(marks[1]);
    }

    #[inline]
    fn lookup_clean_let(&self, mode: usize, d: DefId) -> Option<T> {
        self.clean_lets[mode].iter().find_map(|&(id, v)| (id == d).then_some(v))
    }

    #[inline]
    fn lookup_clean_local(&self, mode: usize, l: LocalId) -> Option<T> {
        self.clean_locals[mode].iter().find_map(|&(id, v)| (id == l).then_some(v))
    }

    /// Visit direct scoped children of `e`, returning `true` as soon as
    /// `pred` returns `true` for any child. Truncates both `clean_lets` slots
    /// whenever a child introduces extra shadowed locals so shadow-dependent
    /// clean-LET entries never leak to outer siblings (`clean_locals` only
    /// records unshadowed lookups whose cross-environment walks use fresh
    /// `EnvScope`s, so it is shadow-independent within this `Env`).
    fn any_scoped_child(&mut self, e: &Expr, mut pred: impl FnMut(&Expr, &mut EnvScope<T>) -> bool) -> bool {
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

/// Recursion and completion state for non-LET definitions during
/// [`Interp::expr_purity_in`].
#[derive(Default)]
struct DefPurityState {
    active: [Vec<DefId>; 2],
    done: [Vec<(DefId, DeferPurity)>; 2],
    /// Whether the current sub-walk encountered a recursion back-edge. Entries
    /// computed under an open cycle are not memoized into `done`/`clean_lets`
    /// until the cycle closes so mutual recursion cannot under-approximate
    /// purity for sibling calls.
    hit_cycle: bool,
}

impl Interp {
    /// Whether `v` may hide latent volatile effects inside a `LazyFcn` or
    /// `LazySet::Custom`. O(1) `false` when the program references no
    /// effectful builtins (`!self.program_has_effects`).
    #[inline]
    fn value_may_have_effects(&self, v: &Value) -> bool {
        self.program_has_effects && v.has_lazy_callable()
    }

    /// Compute `(owner_frame_id, purity)` for a `ThunkMemo` over `e` in
    /// `(env, cx)`, or `None` if `e` must not be memoized.
    ///
    /// - `Constant` -> `Some((0, Constant))` (state-independent, valid across
    ///   every `state_frame_id`).
    /// - `StateLevel` | `FrameAction` -> `Some((cx.state_frame_id(), purity))`
    ///   when `cx.state_frame_id() != 0`; `None` when `cx.state_frame_id() == 0`
    ///   (`Ctx::NONE`) so a state/action expression evaluated without a state
    ///   never receives wildcard frame `0`.
    /// - `Impure` -> `None`.
    #[inline]
    fn thunk_memo_owner(&self, e: &Expr, env: &Env, cx: &Ctx) -> Option<(u64, DeferPurity)> {
        match self.expr_purity_in(e, env, cx) {
            DeferPurity::Constant => Some((0, DeferPurity::Constant)),
            p @ (DeferPurity::StateLevel | DeferPurity::FrameAction) if cx.state_frame_id() != 0 => Some((cx.state_frame_id(), p)),
            _ => None,
        }
    }

    /// If `a` is an effect-free argument that references an already-poisoned
    /// local in `env` for `(cx.keep_lazy(), cx.state_frame_id())`, return a
    /// deferred `Binding::Thunk` without eagerly forcing `a`.
    ///
    /// Returns `None` in O(1) when `env` contains no poisoned thunks in mode
    /// `cx.keep_lazy()`.
    #[inline]
    pub(crate) fn pre_defer_poisoned_arg(&self, a: &Expr, env: &Env, cx: &Ctx) -> Option<Binding> {
        if !env.has_poisoned_thunk_in(cx.keep_lazy()) {
            return None;
        }
        self.pre_defer_poisoned_arg_slow(a, env, cx)
    }

    #[inline(never)]
    fn pre_defer_poisoned_arg_slow(&self, a: &Expr, env: &Env, cx: &Ctx) -> Option<Binding> {
        if let ExprKind::Local(l) = &*a.kind {
            match env.lookup(*l) {
                Some(b @ Binding::Thunk(t)) if t.is_poisoned_in_frame(cx.keep_lazy(), cx.state_frame_id()) => return Some(b.clone()),
                Some(Binding::Thunk(t)) if t.env.has_poisoned_thunk_in(cx.keep_lazy()) => {}
                Some(Binding::Name(_, aenv)) if aenv.has_poisoned_thunk_in(cx.keep_lazy()) => {}
                _ => return None,
            }
        }
        if self.expr_mentions_poisoned_local(a, env, cx.keep_lazy(), cx.state_frame_id()) {
            if let Some((owner_frame_id, purity)) = self.thunk_memo_owner(a, env, cx) {
                return Some(Binding::Thunk(Arc::new(Thunk {
                    expr: a.clone(),
                    env: env.clone(),
                    memo: Some(ThunkMemo::poisoned_pending(owner_frame_id, cx.keep_lazy(), purity)),
                })));
            }
        }
        None
    }

    /// Bind an argument `a` whose eager evaluation failed with a non-depth
    /// error `err`.
    ///
    /// When `a` is deterministic and effect-free in `(env, cx)`, pre-populates
    /// a frame-stamped `ThunkMemo::from_err` so later reads in the same
    /// `(state_frame_id, keep_lazy)` fail in O(1) without leaking across
    /// frames or strict vs. `keep_lazy` mode boundaries. Otherwise falls back
    /// to an unmemoized `bind_by_name`.
    #[inline(never)]
    pub(crate) fn bind_deferred_err(&self, a: &Expr, env: &Env, cx: &Ctx, err: EvalError) -> Binding {
        if err.is_non_cacheable_abort() {
            return self.bind_by_name(a, env);
        }
        if let Some((owner_frame_id, purity)) = self.thunk_memo_owner(a, env, cx) {
            if let ExprKind::Local(l) = &*a.kind {
                if let Some(b @ Binding::Thunk(t)) = env.lookup(*l) {
                    if t.has_err_in_frame(cx.keep_lazy(), cx.state_frame_id()) {
                        return b.clone();
                    }
                }
            }
            return Binding::Thunk(Arc::new(Thunk {
                expr: a.clone(),
                env: env.clone(),
                memo: Some(ThunkMemo::from_err(owner_frame_id, cx.keep_lazy(), err, purity)),
            }));
        }
        self.bind_by_name(a, env)
    }

    /// If `a` is a direct local already bound in `env` to a proven-effect-free
    /// call-by-need `Thunk` whose `owner_frame_id` matches `cx.state_frame_id()`,
    /// forward it without forcing: returns `Some(Binding::Val(v))` if already
    /// evaluated to `Ok(v)` in mode `cx.keep_lazy()`, or `Some(b.clone())` if
    /// still unforced or failed so non-strict callers (`defer_errors`,
    /// including `call_def_memo_with`) never force a fold accumulator before
    /// its body actually reads it.
    ///
    /// Returns `None` in O(1) via a single bitmask check when `env` holds no
    /// proven-effect-free thunks.
    #[inline]
    pub(crate) fn forward_effect_free_thunk(self: &Arc<Self>, a: &Expr, env: &Env, cx: &Ctx) -> Option<Binding> {
        if !env.has_effect_free_thunk() {
            return None;
        }
        let ExprKind::Local(l) = &*a.kind else { return None };
        let Some(b @ Binding::Thunk(t)) = env.lookup(*l) else { return None };
        let memo = t.memo.as_ref()?;
        if !memo.is_proven_effect_free() || !memo.matches_frame(cx.state_frame_id()) {
            return None;
        }
        if let Some(Ok(v)) = memo.get(cx.keep_lazy()) {
            let v = if v.has_lazy_callable() { self.lazy_handles.reattach_value(self, v.clone()) } else { v.clone() };
            return Some(Binding::Val(v));
        }
        Some(b.clone())
    }

    /// If `ho_recursive && defer_errors`, and `a` is a pure value argument of
    /// a higher-order recursive call, bind it call-by-need with a
    /// frame-stamped `ThunkMemo::effect_free`.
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
        if ho_recursive && defer_errors && (!require_op_param || self.expr_applies_op_param(a)) {
            if let Some((owner_frame_id, purity)) = self.thunk_memo_owner(a, env, cx) {
                return Some(Binding::Thunk(Arc::new(Thunk {
                    expr: a.clone(),
                    env: env.clone(),
                    memo: Some(ThunkMemo::effect_free(owner_frame_id, purity)),
                })));
            }
        }
        None
    }

    /// Whether `a` is an atomic constant literal (`i32`-range `Num`, `Bool`,
    /// `Str`), a concrete `ConstVal::Value` constant, a defined state variable
    /// outside `Init`, or a `Local` already resolved to `Binding::Val` in
    /// `env`, whose value is mode-invariant across `keep_lazy` and strict
    /// evaluation.
    #[inline]
    pub(crate) fn is_keep_lazy_invariant_arg(&self, a: &Expr, env: &Env, cx: &Ctx) -> bool {
        match &*a.kind {
            ExprKind::Num(n) => i32::try_from(*n).is_ok(),
            ExprKind::Bool(_) | ExprKind::Str(_) => true,
            ExprKind::Const(c) => matches!(&self.consts[c.idx()], Some(ConstVal::Value(_))),
            ExprKind::Var(v) => !cx.is_init() && cx.var_value(*v).is_some(),
            ExprKind::Local(l) => matches!(env.lookup(*l), Some(Binding::Val(_))),
            _ => false,
        }
    }

    /// Bind an argument of a non-strict operator call (`defer_errors`) under
    /// `cx.keep_lazy() == true` without eagerly evaluating non-trivial
    /// expressions in lazy mode (matching TLC's `Spec.getOpContext` `LazyValue`
    /// binding).
    ///
    /// Atomic literals, concrete config constants, defined non-`Init` state
    /// variables, and already-resolved `Binding::Val` locals bind directly to
    /// `Binding::Val`; locals already bound to a frame-compatible or
    /// active-frame `Binding::Thunk` forward that shared thunk (preserving
    /// single-`LazyValue` cross-mode sharing across helper wrappers); poisoned
    /// arguments pre-defer in O(1); all other pure expressions get an unforced
    /// frame-stamped `ThunkMemo::effect_free`, and effectful/unmemoizable
    /// expressions fall back to `bind_by_name`.
    #[inline]
    fn bind_keep_lazy_arg(&self, a: &Expr, env: &Env, cx: &Ctx) -> Binding {
        match &*a.kind {
            ExprKind::Num(n) => {
                if let Ok(v) = i32::try_from(*n) {
                    return Binding::Val(Value::Int(i64::from(v)));
                }
            }
            ExprKind::Bool(b) => return Binding::Val(Value::Bool(*b)),
            ExprKind::Str(s) => return Binding::Val(Value::Str(self.syms.get(s))),
            ExprKind::Const(c) => {
                if let Some(ConstVal::Value(v)) = &self.consts[c.idx()] {
                    return Binding::Val(v.clone());
                }
            }
            ExprKind::Var(v) if !cx.is_init() => {
                if let Some(val) = cx.var_value(*v) {
                    return Binding::Val(val.clone());
                }
            }
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(Binding::Val(v)) => return Binding::Val(v.clone()),
                Some(b @ Binding::Thunk(t))
                    if t.memo.as_ref().is_some_and(|m| m.is_active_frame() || m.matches_frame(cx.state_frame_id())) =>
                {
                    return b.clone();
                }
                _ => {}
            },
            _ => {}
        }
        if let Some(b) = self.pre_defer_poisoned_arg(a, env, cx) {
            return b;
        }
        if let Some((owner_frame_id, purity)) = self.thunk_memo_owner(a, env, cx) {
            return Binding::Thunk(Arc::new(Thunk {
                expr: a.clone(),
                env: env.clone(),
                memo: Some(ThunkMemo::effect_free(owner_frame_id, purity)),
            }));
        }
        self.bind_by_name(a, env)
    }

    /// Shared eager-argument binding helper for `bind_params` (`eval.rs`) and
    /// `exec_call` (`code.rs`).
    ///
    /// With `defer_errors`:
    /// - Under `cx.keep_lazy() == true`, binds non-trivial arguments lazily via
    ///   [`Self::bind_keep_lazy_arg`] so values unused while `keep_lazy` is
    ///   active (e.g. a `LambdaFcn` body value `v` in `[t \in {i} |-> v]`) are
    ///   forced under the eventual caller's strictness rather than pre-baked in
    ///   lazy mode.
    /// - Under `!cx.keep_lazy()`, pre-defers arguments referencing a poisoned
    ///   local, forwards unforced proven-effect-free call-by-need thunks
    ///   without forcing, binds pure operator-parameter applications
    ///   call-by-need when `ho_recursive` is set, and defers non-depth
    ///   evaluation failures via [`Self::bind_deferred_err`].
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
            if cx.keep_lazy() {
                return Ok(self.bind_keep_lazy_arg(a, env, cx));
            }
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
            Err(e) if defer_errors && !e.is_non_cacheable_abort() => Ok(self.bind_deferred_err(a, env, cx, e)),
            Err(e) => Err(e),
        }
    }

    /// Whether `e` applies (or passes) an unshadowed operator parameter,
    /// traversing lazily into referenced `LET` definitions (e.g.
    /// `__Op(__v, __w)`, `ApplyHelper(__Op, __v, __w)`, or
    /// `LET next == __Op(__v, __w) IN next`).
    pub(crate) fn expr_applies_op_param(&self, e: &Expr) -> bool {
        let mut scope = EnvScope::<()>::default();
        self.expr_applies_op_param_in(e, &mut scope)
    }

    /// Whether `LET` definition `d` applies (or passes) an enclosing operator
    /// parameter outside its own parameter list. Used by `analyze_defs` to
    /// mark `LET RECURSIVE` fold helpers (`def_ho_recursive`).
    pub(crate) fn def_uses_enclosing_op_param(&self, d: DefId) -> bool {
        let def = &self.prog.defs[d.idx()];
        let mut scope = EnvScope::<()>::with_shadowed(&def.params);
        scope.seen_lets[0].push(d);
        self.def_body_applies_op_param(def, &mut scope)
    }

    fn expr_applies_op_param_in(&self, e: &Expr, scope: &mut EnvScope<()>) -> bool {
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

    fn let_def_applies_op_param(&self, d: DefId, scope: &mut EnvScope<()>) -> bool {
        if scope.lookup_clean_let(0, d).is_some() || scope.seen_lets[0].contains(&d) {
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
            scope.clean_lets[0].push((d, ()));
        }
        found
    }

    fn def_body_applies_op_param(&self, def: &Def, scope: &mut EnvScope<()>) -> bool {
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
    /// through a `Binding::Name` / foreign-frame `Binding::Thunk` indirection)
    /// whose binding in `env` is a poisoned `Thunk` valid for
    /// `(keep_lazy, frame_id)`.
    fn expr_mentions_poisoned_local(&self, e: &Expr, env: &Env, keep_lazy: bool, frame_id: u64) -> bool {
        let mut scope = EnvScope::<()>::default();
        self.expr_mentions_poisoned_in(e, env, keep_lazy, frame_id, &mut scope, 0)
    }

    fn local_mentions_poisoned(
        &self,
        l: LocalId,
        env: &Env,
        keep_lazy: bool,
        frame_id: u64,
        scope: &mut EnvScope<()>,
        depth: usize,
    ) -> bool {
        if scope.shadowed.contains(&l) || scope.lookup_clean_local(0, l).is_some() {
            return false;
        }
        let hit = match env.lookup(l) {
            Some(Binding::Thunk(t)) if t.is_poisoned_in_frame(keep_lazy, frame_id) => true,
            Some(Binding::Thunk(t)) if t.env.has_poisoned_thunk_in(keep_lazy) => {
                let mut inner = EnvScope::<()>::default();
                self.expr_mentions_poisoned_in(&t.expr, &t.env, keep_lazy, frame_id, &mut inner, depth + 1)
            }
            Some(Binding::Name(id, aenv)) if aenv.has_poisoned_thunk_in(keep_lazy) => {
                let mut inner = EnvScope::<()>::default();
                self.expr_mentions_poisoned_in(self.prog.arena_expr(*id), aenv, keep_lazy, frame_id, &mut inner, depth + 1)
            }
            Some(Binding::Op(OpVal::Lambda(lam))) if lam.env.has_poisoned_thunk_in(keep_lazy) => {
                let mut inner = EnvScope::<()>::with_shadowed(&lam.params);
                self.expr_mentions_poisoned_in(&lam.body, &lam.env, keep_lazy, frame_id, &mut inner, depth + 1)
            }
            _ => false,
        };
        if !hit {
            scope.clean_locals[0].push((l, ()));
        }
        hit
    }

    fn expr_mentions_poisoned_in(
        &self,
        e: &Expr,
        env: &Env,
        keep_lazy: bool,
        frame_id: u64,
        scope: &mut EnvScope<()>,
        depth: usize,
    ) -> bool {
        if depth > MAX_SCAN_DEPTH || !env.has_poisoned_thunk_in(keep_lazy) {
            return false;
        }
        match &*e.kind {
            ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) => {
                self.local_mentions_poisoned(*l, env, keep_lazy, frame_id, scope, depth)
            }
            ExprKind::At => self.local_mentions_poisoned(AT, env, keep_lazy, frame_id, scope, depth),
            ExprKind::Apply { op: OpRef::Param(l), args } => {
                self.local_mentions_poisoned(*l, env, keep_lazy, frame_id, scope, depth)
                    || args.iter().any(|a| self.expr_mentions_poisoned_in(a, env, keep_lazy, frame_id, scope, depth))
            }
            ExprKind::Apply { op: OpRef::Def(d), args } if self.prog.def_is_let(*d) => {
                self.let_def_mentions_poisoned(*d, env, keep_lazy, frame_id, scope, depth)
                    || args.iter().any(|a| self.expr_mentions_poisoned_in(a, env, keep_lazy, frame_id, scope, depth))
            }
            ExprKind::OpArg(OpRef::Def(d)) if self.prog.def_is_let(*d) => {
                self.let_def_mentions_poisoned(*d, env, keep_lazy, frame_id, scope, depth)
            }
            // TLA+ LET definitions are lazy: inspect a LET DefId only when
            // referenced by `Apply` or `OpArg` in `body` (or transitively).
            ExprKind::Let { body, .. } => self.expr_mentions_poisoned_in(body, env, keep_lazy, frame_id, scope, depth),
            ExprKind::Except { base, updates } => {
                if self.expr_mentions_poisoned_in(base, env, keep_lazy, frame_id, scope, depth) {
                    return true;
                }
                for (keys, val) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            if ix.iter().any(|x| self.expr_mentions_poisoned_in(x, env, keep_lazy, frame_id, scope, depth)) {
                                return true;
                            }
                        }
                    }
                    scope.shadowed.push(AT);
                    let clean_marks = scope.clean_lets_marks();
                    let hit = self.expr_mentions_poisoned_in(val, env, keep_lazy, frame_id, scope, depth);
                    scope.truncate_clean_lets(clean_marks);
                    scope.shadowed.pop();
                    if hit {
                        return true;
                    }
                }
                false
            }
            _ => scope.any_scoped_child(e, |c, s| self.expr_mentions_poisoned_in(c, env, keep_lazy, frame_id, s, depth)),
        }
    }

    fn let_def_mentions_poisoned(
        &self,
        d: DefId,
        env: &Env,
        keep_lazy: bool,
        frame_id: u64,
        scope: &mut EnvScope<()>,
        depth: usize,
    ) -> bool {
        if scope.lookup_clean_let(0, d).is_some() || scope.seen_lets[0].contains(&d) {
            return false;
        }
        scope.seen_lets[0].push(d);
        let def = &self.prog.defs[d.idx()];
        let mark = scope.shadowed.len();
        let clean_marks = scope.clean_lets_marks();
        let grew = !def.params.is_empty() || matches!(def.kind, DefKind::Fn { .. });
        scope.shadowed.extend_from_slice(&def.params);
        let found = match &def.kind {
            DefKind::Op(body) => self.expr_mentions_poisoned_in(body, env, keep_lazy, frame_id, scope, depth),
            DefKind::Fn { bounds, body } => {
                let mut hit = false;
                for b in bounds {
                    if self.expr_mentions_poisoned_in(&b.set, env, keep_lazy, frame_id, scope, depth) {
                        hit = true;
                        break;
                    }
                    scope.shadowed.extend_from_slice(b.vars.locals());
                }
                hit || self.expr_mentions_poisoned_in(body, env, keep_lazy, frame_id, scope, depth)
            }
            DefKind::Pending => false,
        };
        scope.shadowed.truncate(mark);
        if grew {
            scope.truncate_clean_lets(clean_marks);
        }
        scope.seen_lets[0].pop();
        if !found {
            scope.clean_lets[0].push((d, ()));
        }
        found
    }

    /// Classify `e` in `(env, cx)` into [`DeferPurity`] (`Constant`,
    /// `StateLevel`, `FrameAction`, or `Impure`).
    ///
    /// - Non-overridden `Builtin::Prime` and `Builtin::Unchanged` classify as
    ///   `FrameAction` outside `ENABLED` (pure deterministic reads of a fixed
    ///   `(s0, s1)` frame, never `Constant`), and `StateLevel` inside native
    ///   `ENABLED`.
    /// - Native (non-`.cfg`-overridden) `ENABLED A` is `StateLevel`: action
    ///   operators (`Prime`, `Unchanged`, `Compose`, `InstVar`, `BoxAction`,
    ///   `AngleAction`) inside `A` bind to `ENABLED`'s own existential target
    ///   state while volatile and temporal constructs remain `Impure`.
    /// - Fails closed (`DeferPurity::Impure`) on depth limits or unresolved
    ///   definitions so effectful arguments are never cached or skipped.
    pub(crate) fn expr_purity_in(&self, e: &Expr, env: &Env, cx: &Ctx) -> DeferPurity {
        if self.program_has_effects && cx.any_state_value(Value::has_lazy_callable) {
            return DeferPurity::Impure;
        }
        let mut scope = EnvScope::<DeferPurity>::default();
        let mut defs = DefPurityState::default();
        self.expr_purity_walk(e, env, &mut scope, &mut defs, 0, false)
    }

    /// Whether `e` in `(env, cx)` has impure side effects, nondeterminism,
    /// temporal operators, or unsupported outer-action constructs (`Compose`,
    /// `InstVar`, `BoxAction`, `AngleAction`) that disallow single-frame
    /// `ThunkMemo` caching. Permits non-overridden `Prime` and `Unchanged`
    /// inside a fixed `state_frame_id`.
    #[cfg(test)]
    pub(crate) fn expr_has_effects_in(&self, e: &Expr, env: &Env, cx: &Ctx) -> bool {
        self.expr_purity_in(e, env, cx).is_impure()
    }

    /// Whether `e` in `(env, cx)` has outer action operators (`Prime`,
    /// `Unchanged`, `Compose`, `InstVar`, `BoxAction`, `AngleAction` outside
    /// `ENABLED`) or impure effects, so it is not state-level (`s0`-only) pure.
    #[cfg(test)]
    pub(crate) fn expr_has_action_ops_in(&self, e: &Expr, env: &Env, cx: &Ctx) -> bool {
        self.expr_purity_in(e, env, cx).has_action_ops_or_effects()
    }

    /// Whether `op` resolves to native (non-`.cfg`-overridden) `Builtin::Enabled`.
    fn op_is_native_enabled<T>(&self, op: OpRef, env: &Env, scope: &EnvScope<T>, depth: usize) -> bool {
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

    fn enabled_args_purity(
        &self,
        args: &[Expr],
        env: &Env,
        scope: &mut EnvScope<DeferPurity>,
        defs: &mut DefPurityState,
        depth: usize,
    ) -> DeferPurity {
        let mut acc = DeferPurity::StateLevel;
        for a in args {
            let p = self.expr_purity_walk(a, env, scope, defs, depth, true);
            if p.is_impure() {
                return DeferPurity::Impure;
            }
            acc = acc.max(if p == DeferPurity::FrameAction { DeferPurity::StateLevel } else { p });
        }
        acc
    }

    fn expr_purity_walk(
        &self,
        e: &Expr,
        env: &Env,
        scope: &mut EnvScope<DeferPurity>,
        defs: &mut DefPurityState,
        depth: usize,
        in_enabled: bool,
    ) -> DeferPurity {
        if depth > MAX_SCAN_DEPTH {
            return DeferPurity::Impure;
        }
        match &*e.kind {
            ExprKind::Var(_) => DeferPurity::StateLevel,
            ExprKind::Builtin { op, args } => {
                if *op == Builtin::Enabled && self.builtin_override(Builtin::Enabled).is_none() {
                    self.enabled_args_purity(args, env, scope, defs, depth)
                } else {
                    let mut acc = self.builtin_purity(*op, defs, depth, in_enabled);
                    if acc.is_impure() {
                        return DeferPurity::Impure;
                    }
                    for a in args {
                        acc = acc.max(self.expr_purity_walk(a, env, scope, defs, depth, in_enabled));
                        if acc.is_impure() {
                            return DeferPurity::Impure;
                        }
                    }
                    acc
                }
            }
            ExprKind::Apply { op, args } => {
                if self.op_is_native_enabled(*op, env, scope, depth) {
                    self.enabled_args_purity(args, env, scope, defs, depth)
                } else {
                    let mut acc = self.op_ref_purity(*op, env, scope, defs, depth, in_enabled);
                    if acc.is_impure() {
                        return DeferPurity::Impure;
                    }
                    for a in args {
                        acc = acc.max(self.expr_purity_walk(a, env, scope, defs, depth, in_enabled));
                        if acc.is_impure() {
                            return DeferPurity::Impure;
                        }
                    }
                    acc
                }
            }
            ExprKind::OpArg(op) => self.op_ref_purity(*op, env, scope, defs, depth, in_enabled),
            ExprKind::Const(c) => self.const_purity(*c, env, scope, defs, depth, in_enabled),
            ExprKind::Local(l) => self.local_purity(*l, env, scope, defs, depth, in_enabled),
            ExprKind::At => self.local_purity(AT, env, scope, defs, depth, in_enabled),
            // TLA+ LET definitions are lazy: inspect a LET DefId only when
            // referenced by `Apply` or `OpArg` in `body` (or transitively).
            ExprKind::Let { body, .. } => self.expr_purity_walk(body, env, scope, defs, depth, in_enabled),
            ExprKind::Except { base, updates } => {
                let mut acc = self.expr_purity_walk(base, env, scope, defs, depth, in_enabled);
                if acc.is_impure() {
                    return DeferPurity::Impure;
                }
                for (keys, val) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            for x in ix {
                                acc = acc.max(self.expr_purity_walk(x, env, scope, defs, depth, in_enabled));
                                if acc.is_impure() {
                                    return DeferPurity::Impure;
                                }
                            }
                        }
                    }
                    scope.shadowed.push(AT);
                    let clean_marks = scope.clean_lets_marks();
                    acc = acc.max(self.expr_purity_walk(val, env, scope, defs, depth, in_enabled));
                    scope.truncate_clean_lets(clean_marks);
                    scope.shadowed.pop();
                    if acc.is_impure() {
                        return DeferPurity::Impure;
                    }
                }
                acc
            }
            ExprKind::Fairness { .. } | ExprKind::TemporalQuant { .. } => DeferPurity::Impure,
            ExprKind::InstVar { .. } | ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. } => {
                if !in_enabled {
                    return DeferPurity::Impure;
                }
                let mut acc = DeferPurity::StateLevel;
                scope.any_scoped_child(e, |c, s| {
                    acc = acc.max(self.expr_purity_walk(c, env, s, defs, depth, true));
                    acc.is_impure()
                });
                if acc == DeferPurity::FrameAction {
                    DeferPurity::StateLevel
                } else {
                    acc
                }
            }
            _ => {
                let mut acc = DeferPurity::Constant;
                scope.any_scoped_child(e, |c, s| {
                    acc = acc.max(self.expr_purity_walk(c, env, s, defs, depth, in_enabled));
                    acc.is_impure()
                });
                acc
            }
        }
    }

    fn builtin_purity(&self, b: Builtin, defs: &mut DefPurityState, depth: usize, in_enabled: bool) -> DeferPurity {
        if let Some(ov) = self.builtin_override(b) {
            if depth > MAX_SCAN_DEPTH {
                return DeferPurity::Impure;
            }
            let mut empty = EnvScope::<DeferPurity>::default();
            return self.def_purity_walk(ov, &Env::EMPTY, &mut empty, defs, depth + 1, in_enabled);
        }
        if self.is_effectful_builtin(b) || matches!(b, Builtin::Always | Builtin::Eventually | Builtin::LeadsTo | Builtin::WhilePlus) {
            return DeferPurity::Impure;
        }
        match b {
            Builtin::Prime | Builtin::Unchanged => {
                if in_enabled {
                    DeferPurity::StateLevel
                } else {
                    DeferPurity::FrameAction
                }
            }
            Builtin::Compose => {
                if in_enabled {
                    DeferPurity::StateLevel
                } else {
                    DeferPurity::Impure
                }
            }
            Builtin::Enabled => DeferPurity::StateLevel,
            _ => DeferPurity::Constant,
        }
    }

    fn local_purity(
        &self,
        l: LocalId,
        env: &Env,
        scope: &mut EnvScope<DeferPurity>,
        defs: &mut DefPurityState,
        depth: usize,
        in_enabled: bool,
    ) -> DeferPurity {
        let mode = in_enabled as usize;
        if scope.shadowed.contains(&l) {
            return DeferPurity::Constant;
        }
        if let Some(cached) = scope.lookup_clean_local(mode, l) {
            return cached;
        }
        let prev_cycle = defs.hit_cycle;
        defs.hit_cycle = false;
        let purity = match env.lookup(l) {
            None => DeferPurity::Constant,
            Some(Binding::Val(v)) => {
                if self.value_may_have_effects(v) {
                    DeferPurity::Impure
                } else {
                    DeferPurity::Constant
                }
            }
            Some(Binding::Thunk(t)) => {
                // Any thunk created by `defer.rs` already carries its exact
                // `DeferPurity` (`Constant`, `StateLevel`, or `FrameAction`);
                // returning in O(1) avoids O(K^2) rescans down K-step folds
                // while preserving `StateLevel` / `FrameAction` distinctions.
                if let Some(p) = t.memo.as_ref().and_then(ThunkMemo::proven_purity) {
                    if in_enabled && p == DeferPurity::FrameAction {
                        DeferPurity::StateLevel
                    } else {
                        p
                    }
                } else {
                    let mut inner = EnvScope::<DeferPurity>::default();
                    self.expr_purity_walk(&t.expr, &t.env, &mut inner, defs, depth + 1, in_enabled)
                }
            }
            Some(Binding::Name(id, aenv)) => {
                let mut inner = EnvScope::<DeferPurity>::default();
                self.expr_purity_walk(self.prog.arena_expr(*id), aenv, &mut inner, defs, depth + 1, in_enabled)
            }
            Some(Binding::Op(_) | Binding::LetCache(_)) => DeferPurity::Impure,
        };
        let local_cycle = defs.hit_cycle;
        defs.hit_cycle = prev_cycle || local_cycle;
        if !local_cycle || purity.is_impure() {
            scope.clean_locals[mode].push((l, purity));
        }
        purity
    }

    fn op_ref_purity(
        &self,
        op: OpRef,
        env: &Env,
        scope: &mut EnvScope<DeferPurity>,
        defs: &mut DefPurityState,
        depth: usize,
        in_enabled: bool,
    ) -> DeferPurity {
        if depth > MAX_SCAN_DEPTH {
            return DeferPurity::Impure;
        }
        match op {
            OpRef::Def(d) => self.def_purity_walk(d, env, scope, defs, depth, in_enabled),
            OpRef::Builtin(b) => self.builtin_purity(b, defs, depth, in_enabled),
            OpRef::Const(c) => self.const_purity(c, env, scope, defs, depth, in_enabled),
            OpRef::Param(l) => {
                if scope.shadowed.contains(&l) {
                    return DeferPurity::Constant;
                }
                match env.lookup(l) {
                    Some(Binding::Op(OpVal::Ref(r))) => self.op_ref_purity(*r, env, scope, defs, depth + 1, in_enabled),
                    Some(Binding::Op(OpVal::Lambda(lam))) => {
                        if let Some(p) = lam.cached_purity(in_enabled) {
                            return p;
                        }
                        let mut inner = EnvScope::<DeferPurity>::with_shadowed(&lam.params);
                        let mut lam_defs = DefPurityState::default();
                        let p = self.expr_purity_walk(&lam.body, &lam.env, &mut inner, &mut lam_defs, depth + 1, in_enabled);
                        // Never persist a deep-nesting depth-cutoff `Impure`
                        // as permanent: non-`Impure` results are exact at any
                        // depth, and `depth == 0` had the full budget.
                        if !p.is_impure() || depth == 0 {
                            lam.store_cached_purity(in_enabled, p);
                        }
                        p
                    }
                    _ => DeferPurity::Impure,
                }
            }
        }
    }

    fn const_purity(
        &self,
        c: ConstId,
        env: &Env,
        scope: &mut EnvScope<DeferPurity>,
        defs: &mut DefPurityState,
        depth: usize,
        in_enabled: bool,
    ) -> DeferPurity {
        match &self.consts[c.idx()] {
            None => DeferPurity::Constant,
            Some(ConstVal::Value(v)) => {
                if self.value_may_have_effects(v) {
                    DeferPurity::Impure
                } else {
                    DeferPurity::Constant
                }
            }
            Some(ConstVal::Def(d)) => self.def_purity_walk(*d, env, scope, defs, depth, in_enabled),
            Some(ConstVal::Op(r)) => self.op_ref_purity(*r, env, scope, defs, depth + 1, in_enabled),
            Some(ConstVal::Table(rows)) => {
                if self.program_has_effects && rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(Value::has_lazy_callable)) {
                    DeferPurity::Impure
                } else {
                    DeferPurity::Constant
                }
            }
        }
    }

    fn def_purity_walk(
        &self,
        d: DefId,
        env: &Env,
        scope: &mut EnvScope<DeferPurity>,
        defs: &mut DefPurityState,
        depth: usize,
        in_enabled: bool,
    ) -> DeferPurity {
        if let Some(v) = self.def_value.get(&d) {
            return if self.value_may_have_effects(v) { DeferPurity::Impure } else { DeferPurity::Constant };
        }
        let t = self.redirect_def(d);
        if let Some(v) = self.def_value.get(&t) {
            return if self.value_may_have_effects(v) { DeferPurity::Impure } else { DeferPurity::Constant };
        }
        if let Some(b) = self.prog.defs[t.idx()].builtin {
            return self.builtin_purity(b, defs, depth, in_enabled);
        }
        let def = &self.prog.defs[t.idx()];
        let mode = in_enabled as usize;
        if self.prog.def_is_let(t) {
            if let Some(cached) = scope.lookup_clean_let(mode, t) {
                return cached;
            }
            if scope.seen_lets[mode].contains(&t) {
                defs.hit_cycle = true;
                return DeferPurity::Constant;
            }
            let prev_cycle = defs.hit_cycle;
            defs.hit_cycle = false;
            scope.seen_lets[mode].push(t);
            let mark = scope.shadowed.len();
            let clean_marks = scope.clean_lets_marks();
            let grew = !def.params.is_empty() || matches!(def.kind, DefKind::Fn { .. });
            scope.shadowed.extend_from_slice(&def.params);
            let p = self.def_body_purity(def, env, scope, defs, depth, in_enabled);
            scope.shadowed.truncate(mark);
            if grew {
                scope.truncate_clean_lets(clean_marks);
            }
            scope.seen_lets[mode].pop();
            let local_cycle = defs.hit_cycle;
            let closed = scope.seen_lets[mode].is_empty() && defs.active[mode].is_empty();
            defs.hit_cycle = prev_cycle || (local_cycle && !closed);
            if !local_cycle || closed || p.is_impure() {
                scope.clean_lets[mode].push((t, p));
            }
            return p;
        }
        if self.def_const[t.idx()]
            && (self.const_cache[t.idx()].get().is_some_and(|r| r.as_ref().is_ok_and(|v| self.value_may_have_effects(v)))
                || (self.program_has_effects
                    && matches!(self.const_lazy_cache[t.idx()].get(), Some(crate::lazy::ConstLazyEntry::LazyFcn(_)))))
        {
            return DeferPurity::Impure;
        }
        if self.def_effectful[t.idx()] {
            return DeferPurity::Impure;
        }
        // Non-LET defs are closed over `&Env::EMPTY`: walk their body under
        // `defs.active[mode]` / `defs.done[mode]` so `Prime`, `Unchanged`,
        // `Compose`, temporal operators, `InstVar`, and `ENABLED` wrappers are
        // classified identically to inline expressions while keeping diamond
        // and recursive call graphs linear.
        if let Some(&(_, cached)) = defs.done[mode].iter().find(|&&(id, _)| id == t) {
            return cached;
        }
        if defs.active[mode].contains(&t) {
            defs.hit_cycle = true;
            return DeferPurity::Constant;
        }
        let prev_cycle = defs.hit_cycle;
        defs.hit_cycle = false;
        defs.active[mode].push(t);
        let mut inner = EnvScope::<DeferPurity>::with_shadowed(&def.params);
        let p = self.def_body_purity(def, &Env::EMPTY, &mut inner, defs, depth, in_enabled);
        defs.active[mode].pop();
        let local_cycle = defs.hit_cycle;
        let closed = defs.active[mode].is_empty();
        defs.hit_cycle = prev_cycle || (local_cycle && !closed);
        if !local_cycle || closed || p.is_impure() {
            defs.done[mode].push((t, p));
        }
        p
    }

    fn def_body_purity(
        &self,
        def: &Def,
        env: &Env,
        scope: &mut EnvScope<DeferPurity>,
        defs: &mut DefPurityState,
        depth: usize,
        in_enabled: bool,
    ) -> DeferPurity {
        match &def.kind {
            DefKind::Op(body) => self.expr_purity_walk(body, env, scope, defs, depth, in_enabled),
            DefKind::Fn { bounds, body } => {
                let mut acc = DeferPurity::Constant;
                for b in bounds {
                    acc = acc.max(self.expr_purity_walk(&b.set, env, scope, defs, depth, in_enabled));
                    if acc.is_impure() {
                        return DeferPurity::Impure;
                    }
                    scope.shadowed.extend_from_slice(b.vars.locals());
                }
                acc.max(self.expr_purity_walk(body, env, scope, defs, depth, in_enabled))
            }
            DefKind::Pending => DeferPurity::Impure,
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
        assert_eq!(lam.cached_purity(false), None);
        assert_eq!(lam.cached_purity(true), None);

        // Populating `in_enabled = true` leaves `in_enabled = false` unknown.
        lam.store_cached_purity(true, DeferPurity::StateLevel);
        assert_eq!(lam.cached_purity(true), Some(DeferPurity::StateLevel));
        assert_eq!(lam.cached_purity(false), None);

        // Subsequent write to the same slot does not corrupt the 3-bit slot.
        lam.store_cached_purity(true, DeferPurity::Impure);
        assert_eq!(lam.cached_purity(true), Some(DeferPurity::StateLevel));
        assert_eq!((lam.effect_cache.load(Ordering::Relaxed) >> 3) & 0b111, DeferPurity::StateLevel as u8);

        // Populating `in_enabled = false` independently preserves the enabled slot.
        lam.store_cached_purity(false, DeferPurity::FrameAction);
        assert_eq!(lam.cached_purity(false), Some(DeferPurity::FrameAction));
        assert_eq!(lam.cached_purity(true), Some(DeferPurity::StateLevel));
        assert_eq!(lam.effect_cache.load(Ordering::Relaxed), ((DeferPurity::StateLevel as u8) << 3) | (DeferPurity::FrameAction as u8));
    }

    #[test]
    fn expr_purity_separates_frame_actions_state_level_and_effects() {
        let dir = tlx_testkit::TempDir::new("defer_enabled_ops");
        let path = dir.write(
            "DeferEnabledOps.tla",
            "---- MODULE DeferEnabledOps ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLES x, y\n\
             PureConst == 1 + 2\n\
             StateOnly == x + 1\n\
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
            "PureConst",
            "StateOnly",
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

        assert_eq!(ip.expr_purity_in(op_body(&ip, get("PureConst")), &Env::default(), &Ctx::NONE), DeferPurity::Constant);
        assert_eq!(ip.expr_purity_in(op_body(&ip, get("StateOnly")), &Env::default(), &Ctx::NONE), DeferPurity::StateLevel);
        // `Act` uses `Prime` and `Unchanged`: valid inside a fixed frame
        // (`FrameAction`), never `Constant`, and still flagged by `expr_has_action_ops_in`.
        assert_eq!(ip.expr_purity_in(op_body(&ip, get("Act")), &Env::default(), &Ctx::NONE), DeferPurity::FrameAction);
        assert!(!ip.expr_has_effects_in(op_body(&ip, get("Act")), &Env::default(), &Ctx::NONE));
        assert!(ip.expr_has_action_ops_in(op_body(&ip, get("Act")), &Env::default(), &Ctx::NONE));

        for name in ["CanStep", "EnBox", "EnAngle", "EnCompose", "CleanLet"] {
            assert_eq!(ip.expr_purity_in(op_body(&ip, get(name)), &Env::default(), &Ctx::NONE), DeferPurity::StateLevel, "{name}");
            assert!(!ip.expr_has_action_ops_in(op_body(&ip, get(name)), &Env::default(), &Ctx::NONE), "{name} must be state-level");
        }
        for name in ["EnVolatile", "EnVolatileBox", "OuterAlways", "OuterCompose", "UnprimedCompose", "OuterWhilePlus"] {
            assert!(ip.expr_has_effects_in(op_body(&ip, get(name)), &Env::default(), &Ctx::NONE), "{name} must be impure");
        }
        // Calling module-level defs via `Apply { op: OpRef::Def(_) }` must not
        // bypass `Compose` or temporal checks even when `def_by_name` is false.
        let apply0 = |d: DefId| Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Span::default());
        let en_of = |e: Expr| Expr::new(ExprKind::Builtin { op: Builtin::Enabled, args: vec![e] }, Span::default());
        let unprimed_comp_call = apply0(get("UnprimedCompose"));
        assert!(ip.expr_has_effects_in(&unprimed_comp_call, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_has_action_ops_in(&en_of(unprimed_comp_call), &Env::default(), &Ctx::NONE));
        let bin_comp_call = Expr::new(
            ExprKind::Apply {
                op: OpRef::Def(get("BinCompose")),
                args: vec![Expr::new(ExprKind::Bool(true), Span::default()), Expr::new(ExprKind::Bool(true), Span::default())],
            },
            Span::default(),
        );
        assert!(ip.expr_has_effects_in(&bin_comp_call, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_has_action_ops_in(&en_of(bin_comp_call), &Env::default(), &Ctx::NONE));
        // Temporal builtins (inline and through `OpRef::Def`) stay rejected even inside ENABLED.
        for name in ["OuterAlways", "OuterWhilePlus"] {
            let call = apply0(get(name));
            assert!(ip.expr_has_effects_in(&call, &Env::default(), &Ctx::NONE), "Apply({name}) must be impure");
            assert!(ip.expr_has_effects_in(&en_of(call), &Env::default(), &Ctx::NONE), "ENABLED(Apply({name})) must be impure");
            assert!(ip.expr_has_effects_in(&en_of(op_body(&ip, get(name)).clone()), &Env::default(), &Ctx::NONE));
        }

        // InstVar, Fairness, TemporalQuant inside vs outside ENABLED.
        let pure_inst = Expr::new(ExprKind::InstVar { slot: 0, subst: Expr::new(ExprKind::Num(1), Span::default()) }, Span::default());
        assert!(ip.expr_has_effects_in(&pure_inst, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_has_action_ops_in(&en_of(pure_inst), &Env::default(), &Ctx::NONE));

        let vol_inst = Expr::new(ExprKind::InstVar { slot: 0, subst: op_body(&ip, get("EffOv")).clone() }, Span::default());
        assert!(ip.expr_has_effects_in(&en_of(vol_inst), &Env::default(), &Ctx::NONE));

        let fair = Expr::new(
            ExprKind::Fairness {
                kind: FairnessKind::Weak,
                sub: Expr::new(ExprKind::Num(1), Span::default()),
                action: Expr::new(ExprKind::Bool(true), Span::default()),
                enabled: None,
            },
            Span::default(),
        );
        assert!(ip.expr_has_effects_in(&fair, &Env::default(), &Ctx::NONE));
        assert!(ip.expr_has_effects_in(&en_of(fair), &Env::default(), &Ctx::NONE));

        let tq = Expr::new(
            ExprKind::TemporalQuant { kind: QuantKind::Exists, vars: vec![], body: Expr::new(ExprKind::Bool(true), Span::default()) },
            Span::default(),
        );
        assert!(ip.expr_has_effects_in(&tq, &Env::default(), &Ctx::NONE));
        assert!(ip.expr_has_effects_in(&en_of(tq), &Env::default(), &Ctx::NONE));
    }

    #[test]
    fn expr_purity_enabled_apply_and_overrides() {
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
        assert!(!ip.expr_has_action_ops_in(&apply_builtin_en, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_has_action_ops_in(&apply_def_en, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_has_action_ops_in(&apply_const_en, &Env::default(), &Ctx::NONE));
        assert!(!ip.expr_has_action_ops_in(&apply_param_en, &env_en_param, &Ctx::NONE));

        // `.cfg`-overridden `ENABLED` must NOT flip `in_enabled = true`.
        let en_act = Expr::new(ExprKind::Builtin { op: Builtin::Enabled, args: vec![act_expr] }, Span::default());
        let en_true = Expr::new(
            ExprKind::Builtin { op: Builtin::Enabled, args: vec![Expr::new(ExprKind::Bool(true), Span::default())] },
            Span::default(),
        );
        let (ip_pure_ov, ..) = load("CONSTANT EnAlias <- PureOv\n");
        assert!(ip_pure_ov.expr_has_action_ops_in(&en_act, &Env::default(), &Ctx::NONE), "overridden ENABLED must not flip in_enabled");
        assert!(ip_pure_ov.expr_has_action_ops_in(&apply_builtin_en, &Env::default(), &Ctx::NONE));
        assert!(ip_pure_ov.expr_has_action_ops_in(&apply_def_en, &Env::default(), &Ctx::NONE));
        assert!(ip_pure_ov.expr_has_action_ops_in(&apply_const_en, &Env::default(), &Ctx::NONE));
        assert!(ip_pure_ov.expr_has_action_ops_in(&apply_param_en, &env_en_param, &Ctx::NONE));
        assert!(!ip_pure_ov.expr_has_action_ops_in(&en_true, &Env::default(), &Ctx::NONE));

        let (ip_eff_ov, ..) = load("CONSTANT EnAlias <- EffOv\n");
        assert!(ip_eff_ov.expr_has_effects_in(&en_true, &Env::default(), &Ctx::NONE), "effectful ENABLED override must be impure");
    }

    #[test]
    fn expr_purity_enabled_mode_isolation() {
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

        // Sibling Def and sibling LET must stay FrameAction outside ENABLED.
        assert_eq!(ip.expr_purity_in(op_body(&ip, sib_def), &Env::default(), &Ctx::NONE), DeferPurity::FrameAction);
        assert_eq!(ip.expr_purity_in(op_body(&ip, sib_let), &Env::default(), &Ctx::NONE), DeferPurity::FrameAction);

        // EnvScope::clean_locals isolation: `ENABLED a /\ a` with `a` bound to `Act`.
        let param_l = ip.prog.defs[use_param_d.idx()].params[0];
        let act_expr = op_body(&ip, act_d).clone();
        let env_param = Env::default().bind(param_l, ip.bind_by_name(&act_expr, &Env::default()));
        assert_eq!(ip.expr_purity_in(op_body(&ip, use_param_d), &env_param, &Ctx::NONE), DeferPurity::FrameAction);

        // Shared `OpVal::Lambda`: scanning inside `ENABLED` caches mode 1 = StateLevel
        // without poisoning mode 0 = FrameAction on the sibling call outside `ENABLED`.
        let f_param = ip.prog.defs[use_op_d.idx()].params[0];
        let f_param_en = ip.prog.defs[use_op_en_d.idx()].params[0];
        let lam_op = OpVal::lambda(Arc::from([param_l]), act_expr, Env::default());
        let OpVal::Lambda(lam_arc) = &lam_op else { unreachable!() };
        assert_eq!(
            ip.expr_purity_in(op_body(&ip, use_op_en_d), &Env::default().bind(f_param_en, Binding::Op(lam_op.clone())), &Ctx::NONE),
            DeferPurity::StateLevel
        );
        assert_eq!(lam_arc.cached_purity(true), Some(DeferPurity::StateLevel));
        assert_eq!(lam_arc.cached_purity(false), None);
        assert_eq!(
            ip.expr_purity_in(op_body(&ip, use_op_d), &Env::default().bind(f_param, Binding::Op(lam_op.clone())), &Ctx::NONE),
            DeferPurity::FrameAction
        );
        assert_eq!(lam_arc.cached_purity(false), Some(DeferPurity::FrameAction));
        assert_eq!(lam_arc.cached_purity(true), Some(DeferPurity::StateLevel));

        // CleanLets truncation inside ENABLED when shadowed locals grow.
        let ExprKind::Let { defs: sh_defs, .. } = &*op_body(&ip, shadow_d).kind else { panic!("Let") };
        let outer_def = &ip.prog.defs[sh_defs[0].idx()];
        let v_l = outer_def.params[0];
        let DefKind::Op(outer_body) = &outer_def.kind else { panic!("Op") };
        let eff_env = Env::default().bind(v_l, ip.bind_by_name(op_body(&ip, eff_d), &Env::default()));
        assert!(ip.expr_has_effects_in(outer_body, &eff_env, &Ctx::NONE));
    }
}

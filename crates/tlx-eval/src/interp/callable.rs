//! Conservative scans for runtime values containing lazy callables
//! (`Value::LazyFcn` or `LazySet::Custom`) reachable from an expression,
//! environment, or state snapshot.
//!
//! Pure HIR effect analyses (`Interp::is_effect_free_in`,
//! `Interp::is_strictly_effect_free_in`) inspect static operator calls; a
//! runtime value held in a state variable, local binding, or thunk can still
//! wrap an unevaluated effectful body inside a lazy function or custom lazy
//! set. Memoization, guard caching, and subset narrowing use these helpers to
//! stay sound without duplicating value/env walkers across subsystems.

use std::collections::HashSet;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{DefId, DefKind, Expr, ExprKind as H, OpRef};
use tlx_value::Value;

use crate::env::{Binding, Env};
use crate::eval::Ctx;

use super::Interp;

/// Maximum recursion depth when scanning captured environments and thunks.
const MAX_SCAN_DEPTH: usize = 8;

impl Interp {
    /// Conservative check that `e` does not read a runtime value containing a
    /// `LazyFcn` or `LazySet::Custom` (which could wrap an effectful expression).
    pub(crate) fn expr_reads_lazy_callable(&self, e: &Expr, env: &Env, cx: &Ctx) -> bool {
        self.expr_reads_lazy_callable_in(e, env, cx, &mut HashSet::new(), 0)
    }

    /// Conservative check that `e`, any binding captured in `env`, or any state
    /// variable in `cx` contains a `LazyFcn` or `LazySet::Custom` (which could
    /// hide side effects even when reached indirectly through a user-defined or
    /// `LET` operator).
    pub(crate) fn expr_or_state_has_lazy_callable(&self, e: &Expr, env: &Env, cx: &Ctx) -> bool {
        self.state_or_env_has_lazy_callable(env, cx) || self.expr_reads_lazy_callable(e, env, cx)
    }

    /// The state and environment half of [`Self::expr_or_state_has_lazy_callable`],
    /// for callers that test several expressions in one context.
    pub(crate) fn state_or_env_has_lazy_callable(&self, env: &Env, cx: &Ctx) -> bool {
        cx.s0.is_some_and(|s| s.any(Value::has_lazy_callable))
            || cx.s1.is_some_and(|s| s.iter().flatten().any(Value::has_lazy_callable))
            || self.env_has_lazy_callable(env, cx, 0)
    }

    fn expr_reads_lazy_callable_in(&self, e: &Expr, env: &Env, cx: &Ctx, seen_defs: &mut HashSet<DefId>, depth: usize) -> bool {
        if depth > MAX_SCAN_DEPTH * 2 {
            return true;
        }
        match &*e.kind {
            H::Builtin { op: B::Prime, args } | H::Apply { op: OpRef::Builtin(B::Prime), args } if args.len() == 1 => {
                return self.expr_reads_lazy_callable_in(&args[0], env, &cx.primed(), seen_defs, depth + 1);
            }
            H::Let { defs, body } => {
                return defs.iter().any(|&d| self.def_reads_lazy_callable(d, env, cx, seen_defs, depth + 1))
                    || self.expr_reads_lazy_callable_in(body, env, cx, seen_defs, depth + 1);
            }
            H::Apply { op: OpRef::Def(d), args } if self.prog.def_is_let(*d) => {
                return self.def_reads_lazy_callable(*d, env, cx, seen_defs, depth + 1)
                    || args.iter().any(|a| self.expr_reads_lazy_callable_in(a, env, cx, seen_defs, depth + 1));
            }
            H::OpArg(OpRef::Def(d)) if self.prog.def_is_let(*d) => {
                return self.def_reads_lazy_callable(*d, env, cx, seen_defs, depth + 1);
            }
            _ => {}
        }
        let here = match &*e.kind {
            H::Local(l) => match env.lookup(*l) {
                Some(Binding::Val(v)) => v.has_lazy_callable(),
                Some(b) => {
                    b.by_name(&self.prog).is_some_and(|(a, aenv)| self.expr_reads_lazy_callable_in(a, aenv, cx, seen_defs, depth + 1))
                }
                None => false,
            },
            H::Var(v) => {
                let cur = if cx.primed || cx.init {
                    cx.s1.and_then(|s| s.get(v.idx())).and_then(|x| x.as_ref())
                } else {
                    cx.s0.and_then(|s| s.get(v.idx()))
                };
                cur.is_some_and(Value::has_lazy_callable)
            }
            H::InstVar { slot, .. } => {
                let v = self.inst_var(*slot);
                let cur = if cx.primed || cx.init {
                    cx.s1.and_then(|s| s.get(v.idx())).and_then(|x| x.as_ref())
                } else {
                    cx.s0.and_then(|s| s.get(v.idx()))
                };
                cur.is_some_and(Value::has_lazy_callable)
            }
            _ => false,
        };
        if here {
            return true;
        }
        let mut found = false;
        tlx_sema::visit::children(e, &mut |c| {
            if !found {
                found = self.expr_reads_lazy_callable_in(c, env, cx, seen_defs, depth);
            }
        });
        found
    }

    fn def_reads_lazy_callable(&self, d: DefId, env: &Env, cx: &Ctx, seen_defs: &mut HashSet<DefId>, depth: usize) -> bool {
        if !seen_defs.insert(d) {
            return false;
        }
        match &self.prog.defs[d.idx()].kind {
            DefKind::Op(body) => self.expr_reads_lazy_callable_in(body, env, cx, seen_defs, depth),
            DefKind::Fn { bounds, body } => {
                bounds.iter().any(|b| self.expr_reads_lazy_callable_in(&b.set, env, cx, seen_defs, depth))
                    || self.expr_reads_lazy_callable_in(body, env, cx, seen_defs, depth)
            }
            DefKind::Pending => true,
        }
    }

    fn env_has_lazy_callable(&self, env: &Env, cx: &Ctx, depth: usize) -> bool {
        if depth > MAX_SCAN_DEPTH {
            return true;
        }
        env.any_binding(&mut |b| match b {
            Binding::Val(v) => v.has_lazy_callable(),
            Binding::Op(_) => true,
            Binding::LetCache(cell) => cell.get().and_then(|c| c.get().cloned()).is_some_and(|v| v.has_lazy_callable()),
            Binding::Thunk(t) => {
                t.memo.as_ref().and_then(|m| m.get()).is_some_and(|r| r.as_ref().is_ok_and(Value::has_lazy_callable))
                    || self.env_has_lazy_callable(&t.env, cx, depth + 1)
                    || self.expr_reads_lazy_callable(&t.expr, &t.env, cx)
            }
            Binding::Name(id, aenv) => {
                self.env_has_lazy_callable(aenv, cx, depth + 1) || self.expr_reads_lazy_callable(self.prog.arena_expr(*id), aenv, cx)
            }
        })
    }
}

//! Static classification of definitions over the call graph and `Env`-relative
//! expression queries: constant-level, action-level (observes the next state),
//! effectful, state-cacheable, and recursive function definitions, plus closed
//! constant domains of bound variables.
//!
//! Submodules separate the shared HIR callee/builtin resolver (`mod.rs`),
//! whole-program call-graph fixpoints (`call_graph.rs`), and `Env`-relative
//! expression queries (`expr_query.rs`).

mod call_graph;
mod expr_query;

pub(crate) use expr_query::EnvScope;

use std::sync::atomic::Ordering;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_value::Value;

use super::{ConstVal, Interp};

/// Policy for `Prime` (`e'`) inside [`Interp::is_effect_free_in`].
#[derive(Clone, Copy)]
pub(crate) enum PrimedVarPolicy<'a> {
    /// Reject all `Prime` expressions (state-level / unprimed context).
    Forbid,
    /// Permit `Prime` over already-assigned next-state variables other than
    /// `exclude`, while rejecting `InstVar` (whose primed slot mapping is
    /// opaque to the static check).
    AllowAssignedExcept { exclude: VarId, s1: &'a [Option<Value>] },
}

/// Direct callee or constant reference at a single HIR expression node,
/// resolved through `Interp::consts` (without chasing `def_redirect`,
/// `def_value`, or `builtin_override`, so callers that need raw `DefId`
/// dependency edges and callers that need final resolved targets share one
/// dispatch).
pub(super) enum ExprRef<'a> {
    /// Builtin operator from `ExprKind::Builtin`, `Apply(OpRef::Builtin)`,
    /// `OpArg(OpRef::Builtin)`, or `Const` bound to `ConstVal::Op(Builtin)`.
    Builtin(B),
    /// Definition reference from `Apply(OpRef::Def)`, `OpArg(OpRef::Def)`,
    /// or `Const` bound to `ConstVal::Def` / `ConstVal::Op(Def)`.
    Def(DefId),
    /// Higher-order operator parameter (`Apply(OpRef::Param)` or
    /// `OpArg(OpRef::Param)`).
    Param,
    /// Constant bound to a concrete `Value` (`ConstVal::Value`).
    ConstValue(&'a Value),
    /// Unbound constant, operator-table constant, or constant bound to
    /// another constant/param.
    OpaqueConst(Option<&'a ConstVal>),
}

/// Final target of a definition or builtin reference after `.cfg` value
/// overrides (`def_value`), redirections (`def_redirect`), and standard-module
/// builtin overrides (`builtin_override`).
pub(super) enum ResolvedTarget<'a> {
    /// Overridden by a concrete `.cfg` value (`Def = v`).
    Value(&'a Value),
    /// Native builtin `b` (not overridden by a different `.cfg` definition).
    Builtin(B),
    /// User-defined or `Pending` definition `d` (non-builtin, no `def_value`).
    Def(DefId),
}

/// Whether `b` directly observes the next state in `def_by_name` action-level
/// analysis (`'`, `UNCHANGED`, `ENABLED`).
#[inline]
pub(super) fn is_action_builtin(b: B) -> bool {
    matches!(b, B::Prime | B::Unchanged | B::Enabled)
}

/// Visit every top-level root expression owned by a [`DefKind`] without
/// short-circuiting.
pub(super) fn for_each_def_expr(kind: &DefKind, mut f: impl FnMut(&Expr)) {
    match kind {
        DefKind::Op(e) => f(e),
        DefKind::Fn { bounds, body } => {
            f(body);
            for b in bounds {
                f(&b.set);
            }
        }
        DefKind::Pending => {}
    }
}

/// Visit `e` and all structural child expressions (via
/// `tlx_sema::visit::children`) in pre-order without short-circuiting.
/// Callers needing `ExprKind::Let { defs, .. }` targets handle `Let` in `f`.
pub(super) fn walk_expr(e: &Expr, f: &mut impl FnMut(&Expr)) {
    f(e);
    tlx_sema::visit::children(e, &mut |c| walk_expr(c, f));
}

/// Return `true` if `f` holds on `e` or any structural descendant expression
/// (short-circuiting on the first match).
pub(super) fn any_expr(e: &Expr, f: &mut impl FnMut(&Expr) -> bool) -> bool {
    if f(e) {
        return true;
    }
    let mut found = false;
    tlx_sema::visit::children(e, &mut |c| {
        if !found {
            found = any_expr(c, f);
        }
    });
    found
}

impl Interp {
    /// Whether an application of `b` is nondeterministic or has side effects
    /// (`Builtin::is_volatile`). A read-only external input is not effectful
    /// when the program never changes one (`inputs_immutable`): re-evaluating
    /// it then returns the same value.
    pub fn is_effectful_builtin(&self, b: B) -> bool {
        b.is_volatile() && !(self.inputs_immutable && b.is_read_only_input())
    }

    /// Whether an application of `b` is constant-level (TLC level 0) when its
    /// arguments are: no prime, UNCHANGED, ENABLED, action composition or
    /// temporal operator, and deterministic without effects (the builtin
    /// metadata's effect, refined by `is_effectful_builtin` for immutable
    /// external inputs).
    pub fn constant_level_builtin(&self, b: B) -> bool {
        self.builtin_is_const(b, false)
    }

    pub(super) fn builtin_is_const(&self, b: B, startup: bool) -> bool {
        !(matches!(b, B::Prime | B::Unchanged | B::Enabled | B::Compose | B::Always | B::Eventually | B::LeadsTo | B::WhilePlus)
            || (self.is_effectful_builtin(b) && !(startup && b.cached_at_startup())))
    }

    /// Visit every top-level expression across all program definitions (and
    /// executable `ASSUME`/`ASSUMPTION` formulas when `include_assumes` is `true`).
    pub(super) fn for_each_prog_expr(&self, include_assumes: bool, mut f: impl FnMut(&Expr)) {
        for def in &self.prog.defs {
            for_each_def_expr(&def.kind, &mut f);
        }
        if include_assumes {
            for e in self.prog.executable_assumes() {
                f(e);
            }
        }
    }

    /// Return `true` if `f` holds on any top-level expression in the program's
    /// definitions (and executable `ASSUME`/`ASSUMPTION` formulas when
    /// `include_assumes` is `true`).
    pub(super) fn any_prog_expr(&self, include_assumes: bool, mut f: impl FnMut(&Expr) -> bool) -> bool {
        if include_assumes && self.prog.executable_assumes().any(&mut f) {
            return true;
        }
        self.prog.defs.iter().any(|def| {
            let mut found = false;
            for_each_def_expr(&def.kind, |e| {
                if !found {
                    found = f(e);
                }
            });
            found
        })
    }

    /// Classify any direct callee or constant reference at `e`.
    pub(super) fn expr_ref(&self, e: &Expr) -> Option<ExprRef<'_>> {
        match &*e.kind {
            ExprKind::Builtin { op, .. } => Some(ExprRef::Builtin(*op)),
            ExprKind::Apply { op, .. } | ExprKind::OpArg(op) => Some(self.resolve_op_ref(*op)),
            ExprKind::Const(c) => Some(self.resolve_const_ref(*c)),
            _ => None,
        }
    }

    /// Resolve an [`OpRef`] through `Interp::consts`.
    pub(super) fn resolve_op_ref(&self, op: OpRef) -> ExprRef<'_> {
        match op {
            OpRef::Builtin(b) => ExprRef::Builtin(b),
            OpRef::Def(d) => ExprRef::Def(d),
            OpRef::Param(_) => ExprRef::Param,
            OpRef::Const(c) => self.resolve_const_ref(c),
        }
    }

    /// Resolve a [`ConstId`] through `Interp::consts`.
    pub(super) fn resolve_const_ref(&self, c: ConstId) -> ExprRef<'_> {
        match &self.consts[c.idx()] {
            Some(ConstVal::Op(OpRef::Builtin(b))) => ExprRef::Builtin(*b),
            Some(ConstVal::Def(d) | ConstVal::Op(OpRef::Def(d))) => ExprRef::Def(*d),
            Some(ConstVal::Value(v)) => ExprRef::ConstValue(v),
            other => ExprRef::OpaqueConst(other.as_ref()),
        }
    }

    /// Resolve builtin `b` through `.cfg` `builtin_override`, `def_redirect`,
    /// and `def_value`.
    pub(super) fn resolve_builtin_target(&self, b: B) -> ResolvedTarget<'_> {
        match self.builtin_override(b) {
            Some(ov) => self.resolve_def_target_inner(ov, false),
            None => ResolvedTarget::Builtin(b),
        }
    }

    /// Resolve definition `d` through `.cfg` `def_value`, `def_redirect`, and
    /// `builtin_override`.
    pub(super) fn resolve_def_target(&self, d: DefId) -> ResolvedTarget<'_> {
        self.resolve_def_target_inner(d, true)
    }

    fn resolve_def_target_inner(&self, d: DefId, follow_builtin_override: bool) -> ResolvedTarget<'_> {
        if let Some(v) = self.def_value.get(&d) {
            return ResolvedTarget::Value(v);
        }
        let t = self.redirect_def(d);
        if let Some(v) = self.def_value.get(&t) {
            return ResolvedTarget::Value(v);
        }
        match self.prog.defs[t.idx()].builtin {
            Some(b) if follow_builtin_override => match self.builtin_override(b) {
                Some(ov) if ov != t => self.resolve_def_target_inner(ov, false),
                _ => ResolvedTarget::Builtin(b),
            },
            Some(b) => ResolvedTarget::Builtin(b),
            None => ResolvedTarget::Def(t),
        }
    }

    /// Whether any expression in `stack` or operator/thunk binding in `envs`
    /// transitively reaches a builtin matching `matches_builtin` (or an
    /// unresolved `DefKind::Pending` or lazy-callable value), using the
    /// shared callee resolver (`expr_ref` / `resolve_op_ref` /
    /// `resolve_builtin_target` / `resolve_def_target`).
    pub(crate) fn reaches_builtin(
        &self,
        mut stack: Vec<Expr>,
        envs: &[&crate::env::Env],
        mut matches_builtin: impl FnMut(B) -> bool,
    ) -> bool {
        use crate::env::{Binding, Env, OpVal};
        use std::collections::HashSet;

        let mut seen_defs: HashSet<DefId> = HashSet::new();
        let mut seen_envs: HashSet<usize> = HashSet::new();
        let mut env_stack: Vec<Env> = Vec::new();
        for env in envs {
            if !env.is_empty() && seen_envs.insert(env.ptr_id()) {
                env_stack.push((*env).clone());
            }
        }

        let push_target = |target: ResolvedTarget<'_>,
                           seen_defs: &mut HashSet<DefId>,
                           stack: &mut Vec<Expr>,
                           matches_builtin: &mut dyn FnMut(B) -> bool|
         -> bool {
            match target {
                ResolvedTarget::Value(v) => v.has_lazy_callable(),
                ResolvedTarget::Builtin(b) => matches_builtin(b),
                ResolvedTarget::Def(d) => {
                    if !seen_defs.insert(d) {
                        return false;
                    }
                    match &self.prog.defs[d.idx()].kind {
                        DefKind::Op(b) => stack.push(b.clone()),
                        DefKind::Fn { body, bounds } => {
                            stack.push(body.clone());
                            stack.extend(bounds.iter().map(|b| b.set.clone()));
                        }
                        DefKind::Pending => return true,
                    }
                    false
                }
            }
        };

        let check_ref = |eref: ExprRef<'_>,
                         seen_defs: &mut HashSet<DefId>,
                         stack: &mut Vec<Expr>,
                         matches_builtin: &mut dyn FnMut(B) -> bool|
         -> bool {
            match eref {
                ExprRef::Builtin(b) => push_target(self.resolve_builtin_target(b), seen_defs, stack, matches_builtin),
                ExprRef::Def(d) => push_target(self.resolve_def_target(d), seen_defs, stack, matches_builtin),
                ExprRef::ConstValue(v) => v.has_lazy_callable(),
                ExprRef::OpaqueConst(Some(ConstVal::Table(rows))) => {
                    rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(tlx_value::Value::has_lazy_callable))
                }
                ExprRef::Param | ExprRef::OpaqueConst(_) => false,
            }
        };

        while let Some(env) = env_stack.pop() {
            let mut hit = false;
            env.any_binding(&mut |binding| {
                match binding {
                    Binding::Op(OpVal::Ref(op)) => {
                        if check_ref(self.resolve_op_ref(*op), &mut seen_defs, &mut stack, &mut matches_builtin) {
                            hit = true;
                            return true;
                        }
                    }
                    Binding::Op(OpVal::Lambda(lam)) => {
                        stack.push(lam.body.clone());
                        if !lam.env.is_empty() && seen_envs.insert(lam.env.ptr_id()) {
                            env_stack.push(lam.env.clone());
                        }
                    }
                    Binding::Thunk(t) => {
                        stack.push(t.expr.clone());
                        if !t.env.is_empty() && seen_envs.insert(t.env.ptr_id()) {
                            env_stack.push(t.env.clone());
                        }
                    }
                    Binding::Name(id, e) => {
                        stack.push(self.prog.arena_expr(*id).clone());
                        if !e.is_empty() && seen_envs.insert(e.ptr_id()) {
                            env_stack.push(e.clone());
                        }
                    }
                    Binding::Val(v) if v.has_lazy_callable() => {
                        hit = true;
                        return true;
                    }
                    Binding::Val(_) | Binding::LetCache(_) => {}
                }
                false
            });
            if hit {
                return true;
            }
        }

        while let Some(e) = stack.pop() {
            if let Some(eref) = self.expr_ref(&e) {
                if check_ref(eref, &mut seen_defs, &mut stack, &mut matches_builtin) {
                    return true;
                }
            }
            tlx_sema::visit::children(&e, &mut |c| stack.push(c.clone()));
        }
        false
    }

    /// `scan_action_in(body, ..., true)` of an operator value's body, cached
    /// per arena expression (a body outside the arena is scanned every time).
    pub(crate) fn lambda_is_action(&self, body: &Expr) -> bool {
        let compute = || {
            let mut deps = Vec::new();
            self.scan_action_in(body, &mut deps, true) || deps.iter().any(|d| self.def_by_name[d.idx()])
        };
        let Some(slot) = self.prog.expr_id(body).and_then(|id| self.lambda_action.get(id.index())) else {
            return compute();
        };
        match slot.load(Ordering::Relaxed) {
            0 => {
                let r = compute();
                slot.store(1 + r as u8, Ordering::Relaxed);
                r
            }
            v => v == 2,
        }
    }
}

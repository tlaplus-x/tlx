//! `Env`-relative static expression queries built on top of the call-graph
//! tables and shared callee resolver in `interp/analysis`.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;

use super::{ExprRef, PrimedVarPolicy, ResolvedTarget};
use crate::interp::{ConstVal, Interp};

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
        closed(self, e) && self.is_constant_in(e, &crate::env::Env::default())
    }

    /// Whether `e`, in `env`, is constant-level (TLC: level 0): it mentions
    /// no variable, prime, ENABLED, action or temporal operator and nothing
    /// nondeterministic or effectful, neither directly nor through
    /// definitions or by-name arguments bound in `env`.
    pub(crate) fn is_constant_in(&self, e: &Expr, env: &crate::env::Env) -> bool {
        let target_const = |t: ResolvedTarget<'_>| match t {
            ResolvedTarget::Value(_) => true,
            ResolvedTarget::Builtin(b) => self.constant_level_builtin(b),
            ResolvedTarget::Def(d) => self.def_pure[d.idx()],
        };
        let here = match &*e.kind {
            ExprKind::Let { defs, .. } => defs.iter().all(|d| target_const(self.resolve_def_target(*d))),
            ExprKind::Local(id) => match env.lookup(*id) {
                None | Some(crate::env::Binding::Val(_)) => true,
                Some(b) => match b.by_name(&self.prog) {
                    Some((a, aenv)) => self.is_constant_in(a, aenv),
                    None => false,
                },
            },
            ExprKind::Var(_)
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::TemporalQuant { .. } => false,
            _ => match self.expr_ref(e) {
                Some(ExprRef::Def(d)) => target_const(self.resolve_def_target(d)),
                Some(ExprRef::Builtin(b)) => target_const(self.resolve_builtin_target(b)),
                Some(ExprRef::Param) => false,
                Some(ExprRef::ConstValue(_) | ExprRef::OpaqueConst(_)) | None => true,
            },
        };
        let mut ok = here;
        tlx_sema::visit::children(e, &mut |c| ok = ok && self.is_constant_in(c, env));
        ok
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
    /// volatile builtins inside `def_const` and `builtin_override`s). Permits
    /// state variables for a fixed evaluation snapshot `Ctx`, while rejecting
    /// higher-order operator parameters, action/temporal constructs, and
    /// `InstVar`. Callers that memoize or stream across values must also rule
    /// out lazy callables captured in runtime values (`Value::has_lazy_callable`).
    pub(crate) fn is_strictly_effect_free_in(&self, e: &Expr, env: &crate::env::Env) -> bool {
        fn check(ip: &Interp, e: &Expr, env: &crate::env::Env, depth: usize) -> bool {
            if depth > 16 {
                return false;
            }
            let check_target = |t: ResolvedTarget<'_>| match t {
                ResolvedTarget::Value(v) => !v.has_lazy_callable(),
                ResolvedTarget::Builtin(b) => ip.constant_level_builtin(b),
                ResolvedTarget::Def(d) => !ip.def_effectful_strict[d.idx()] && !ip.def_by_name[d.idx()],
            };
            let here = match &*e.kind {
                ExprKind::Let { defs, .. } => defs.iter().all(|d| check_target(ip.resolve_def_target(*d))),
                ExprKind::Local(id) => match env.lookup(*id) {
                    None | Some(crate::env::Binding::Val(_)) => true,
                    Some(b) => match b.by_name(&ip.prog) {
                        Some((a, aenv)) => check(ip, a, aenv, depth + 1),
                        None => false,
                    },
                },
                ExprKind::InstVar { .. }
                | ExprKind::BoxAction { .. }
                | ExprKind::AngleAction { .. }
                | ExprKind::Fairness { .. }
                | ExprKind::TemporalQuant { .. } => false,
                _ => match ip.expr_ref(e) {
                    Some(ExprRef::Def(d)) => check_target(ip.resolve_def_target(d)),
                    Some(ExprRef::Builtin(b)) => check_target(ip.resolve_builtin_target(b)),
                    Some(ExprRef::ConstValue(v)) => !v.has_lazy_callable(),
                    Some(ExprRef::Param | ExprRef::OpaqueConst(_)) => false,
                    None => true,
                },
            };
            if !here {
                return false;
            }
            let mut ok = true;
            tlx_sema::visit::children(e, &mut |c| ok = ok && check(ip, c, env, depth));
            ok
        }
        check(self, e, env, 0)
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

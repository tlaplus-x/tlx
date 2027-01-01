//! Liveness constant-level (`level == 0`) analysis matching TLC's two-step
//! `Liveness.astToLive` / `astToLiveAppl` + `SymbolNodeValueLookupProvider.getLevelBound`
//! contract while preserving deterministic effect-freedom and avoiding TLC's
//! `getLevelBound` soundness gap on unexpanded higher-order calls (`CODE-08`).
//!
//! Why this lives separately from [`Interp::is_constant_in`]:
//! - General runtime purity/memoization callers require structural constancy
//!   across every child of `Apply`, including unapplied `OpArg` / `Lambda`
//!   arguments and formal operator parameters.
//! - During temporal translation, TLC applies a two-part check to non-recursive
//!   user operator applications `Op(args)`:
//!   1. Check `getLevelBound(Op(args), env) == 0` purely syntactically first
//!      (so non-constant calls never speculatively probe an `IF` guard inside
//!      the callee body): unapplied `OpArg` / `Lambda` arguments to user
//!      operators contribute level `0`, 0-ary expression arguments are walked
//!      in `env`, and `Op`'s body (including `LET` definitions) is checked
//!      without rebinding `Op`'s formal parameters (`Env::EMPTY` with unbound
//!      formal parameters allowed for module-level definitions, or lexical
//!      `env` for `LET` definitions).
//!   2. Bind `args` into `env2` and check the body along the propositional
//!      `astToLive` spine (`LET` stripped, `/\`, `\/`, `~`, `=>`, `IF`, empty
//!      constant quantifiers, and nested non-recursive operator calls — never
//!      `<=>` or non-propositional operators).

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_value::Value;

use super::MAX_EXPANSION_DEPTH;
use crate::env::{Binding, Env, Lambda, OpVal, AT};
use crate::error::EResult;
use crate::eval::Ctx;
use crate::interp::{ConstVal, Interp};
use crate::model::spec::{
    bind_op_args, exprs_may_have_effects, probe_const_bounds, resolve_op, try_is_action_free_in, try_is_temporal_expr_in, ConstBoundsProbe,
    ResolvedOp,
};

/// Maximum cumulative steps performed by a single liveness constant-level
/// query across both the propositional spine and `level_bound_zero` before
/// failing closed as non-constant (`CODE-15`).
const MAX_CONST_LEVEL_STEPS: usize = 65_536;

/// Maximum hops when chasing `OpRef` / `ConstVal` indirections.
const MAX_OP_CHASE: usize = 64;

/// Whether `e` in `env` is constant-level (TLC level `0`), action-free,
/// non-temporal, and deterministic/effect-free under TLC's
/// `Liveness.astToLive` / `astToLiveAppl` + `getLevelBound` contract.
pub(super) fn liveness_is_constant_in(ip: &Arc<Interp>, e: &Expr, env: &Env) -> EResult<bool> {
    ConstChecker::new(ip).is_liveness_const(e, env, 0)
}

/// Evaluate a non-temporal `IF` condition in `Ctx::NONE` (TLC `OPCODE_ite`):
/// liveness-constant conditions evaluate directly (preserving startup errors);
/// non-constant conditions are probed without side effects only when
/// effect-free, so pure short-circuiting guards (`1 = 1 \/ x = 1`,
/// `\E q \in {} : x = q`) fold without executing or discarding side effects.
pub(super) fn eval_const_if_cond(ip: &Arc<Interp>, cond: &Expr, env: &Env) -> EResult<Option<bool>> {
    if try_is_temporal_expr_in(ip, cond, env)? {
        return Ok(None);
    }
    if try_is_action_free_in(ip, cond, env)? && liveness_is_constant_in(ip, cond, env)? {
        return Ok(Some(ip.eval_bool(cond, env, &Ctx::NONE)?));
    }
    if exprs_may_have_effects(ip, [cond.clone()], env) {
        return Ok(None);
    }
    Ok(ip.without_effects(|| ip.eval_bool(cond, env, &Ctx::NONE)).ok())
}

/// Fold a non-temporal action-free formula when it is liveness-constant;
/// otherwise check its demanded constant subformulas (reusing the same
/// `ConstChecker` memo/budget) and return `Ok(None)` so the caller retains it
/// as a `StateAtom`.
pub(super) fn eval_const_state_or_check_demand(ip: &Arc<Interp>, e: &Expr, env: &Env) -> EResult<Option<bool>> {
    let mut checker = ConstChecker::new(ip);
    if checker.is_liveness_const(e, env, 0)? {
        return Ok(Some(ip.eval_bool(e, env, &Ctx::NONE)?));
    }
    checker.check_non_const_state_demand(e, env, 0)?;
    Ok(None)
}

/// Check constant propositional subformulas before collapsing a non-temporal
/// state- or action-level formula into one `StateAtom` / `ActionAtom`.
///
/// Inside state-level predicates (`try_is_action_free_in == true`), follow
/// ordinary left-to-right evaluation demand for `IF`, `/\`, `\/`, `~`, `=>`,
/// and `LET`: evaluate demanded constant operands directly (preserving startup
/// errors and error order) and stop as soon as a guard or prior operand is
/// state-dependent so conditionally skipped constant operands are deferred
/// until runtime evaluation needs them (`compat.md` D-42).
///
/// Inside action-level predicates (`try_is_action_free_in == false`), preserve
/// TLC's unconditional child traversal under `/\`, `\/`, `~`, `=>`, `LET`, and
/// `IF`. In both cases, do not descend into `Local` thunks, `<=>`, `CASE`,
/// `CHOOSE`, or operator calls.
pub(super) fn check_constant_subformulas(ip: &Arc<Interp>, e: &Expr, env: &Env, depth: u32) -> EResult<()> {
    if depth >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
        return Err(crate::depth::error(e.span));
    }
    if try_is_action_free_in(ip, e, env)? {
        ConstChecker::new(ip).check_state_const_demand(e, env, depth)?;
        return Ok(());
    }
    check_action_const_subformulas(ip, e, env, depth)
}

/// Check constant subformulas of a non-temporal `IF` whose guard already
/// returned `Ok(None)` from [`eval_const_if_cond`], returning `true` iff the
/// whole `IF` is action-free (state-level).
///
/// For state-level `IF`s, `cond` is already known to be non-constant and
/// un-folded: inspect only `cond`'s demanded prefix without re-probing `cond`
/// speculatively, and only inspect the selected arm if demand fixes the guard.
/// Action-level `IF`s preserve existing unconditional startup checks across all
/// three children (including state-only subformulas nested inside the action).
pub(super) fn check_unfolded_if_subformulas(ip: &Arc<Interp>, e: &Expr, cond: &Expr, then: &Expr, els: &Expr, env: &Env) -> EResult<bool> {
    if try_is_action_free_in(ip, e, env)? {
        let mut checker = ConstChecker::new(ip);
        if let Some(b) = checker.check_non_const_state_demand(cond, env, 1)? {
            checker.check_state_const_demand(if b { then } else { els }, env, 1)?;
        }
        return Ok(true);
    }
    for x in [cond, then, els] {
        check_action_const_subformulas(ip, x, env, 1)?;
    }
    Ok(false)
}

/// Unconditionally traverse constant propositional subformulas inside an
/// action-level predicate (`ActionAtom`) matching TLC's `Liveness.astToLiveAppl`:
/// evaluate whole constant-level children directly, follow the selected arm of
/// a constant `IF` guard, and keep the action policy through all recursive
/// children (never switching a state-only child into state-atom demand).
fn check_action_const_subformulas(ip: &Arc<Interp>, e: &Expr, env: &Env, depth: u32) -> EResult<()> {
    if depth >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
        return Err(crate::depth::error(e.span));
    }
    if try_is_action_free_in(ip, e, env)? && liveness_is_constant_in(ip, e, env)? {
        ip.eval_bool(e, env, &Ctx::NONE)?;
        return Ok(());
    }
    let next = depth + 1;
    match &*e.kind {
        ExprKind::And(xs) | ExprKind::Or(xs) => {
            for x in xs {
                check_action_const_subformulas(ip, x, env, next)?;
            }
        }
        ExprKind::Builtin { op: op @ (B::Not | B::Implies), args: xs } if ip.builtin_override(*op).is_none() => {
            for x in xs {
                check_action_const_subformulas(ip, x, env, next)?;
            }
        }
        ExprKind::Let { body, .. } => check_action_const_subformulas(ip, body, env, next)?,
        ExprKind::If { cond, then, els } => {
            if let Some(b) = eval_const_if_cond(ip, cond, env)? {
                check_action_const_subformulas(ip, if b { then } else { els }, env, next)?;
            } else {
                for x in [cond, then, els] {
                    check_action_const_subformulas(ip, x, env, next)?;
                }
            }
        }
        _ => {}
    }
    Ok(())
}

struct ConstChecker<'a> {
    ip: &'a Arc<Interp>,
    steps: usize,
    memo: HashMap<(usize, usize, bool), bool>,
    /// Retains non-empty `Env`s whose `ptr_id()` appears in `memo`, preventing
    /// allocator address reuse across temporary `bind_op_args` frames (`CODE-11`).
    kept_envs: HashMap<usize, Env>,
}

impl<'a> ConstChecker<'a> {
    fn new(ip: &'a Arc<Interp>) -> Self {
        Self { ip, steps: 0, memo: HashMap::new(), kept_envs: HashMap::new() }
    }

    fn is_liveness_const(&mut self, e: &Expr, env: &Env, depth: u32) -> EResult<bool> {
        if self.ip.is_constant_in(e, env) {
            return Ok(true);
        }
        self.is_const(e, env, depth, true)
    }

    fn check_state_const_demand(&mut self, e: &Expr, env: &Env, depth: u32) -> EResult<Option<bool>> {
        if depth >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
            return Err(crate::depth::error(e.span));
        }
        if self.is_liveness_const(e, env, depth)? {
            return Ok(Some(self.ip.eval_bool(e, env, &Ctx::NONE)?));
        }
        self.check_non_const_state_demand(e, env, depth)
    }

    fn check_non_const_state_demand(&mut self, e: &Expr, env: &Env, depth: u32) -> EResult<Option<bool>> {
        if depth >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
            return Err(crate::depth::error(e.span));
        }
        let next = depth + 1;
        match &*e.kind {
            ExprKind::And(xs) => self.check_state_junction_demand(xs, env, next, false),
            ExprKind::Or(xs) => self.check_state_junction_demand(xs, env, next, true),
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 && self.ip.builtin_override(B::Not).is_none() => {
                Ok(self.check_state_const_demand(&args[0], env, next)?.map(|b| !b))
            }
            ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 && self.ip.builtin_override(B::Implies).is_none() => {
                match self.check_state_const_demand(&args[0], env, next)? {
                    Some(false) => Ok(Some(true)),
                    Some(true) => self.check_state_const_demand(&args[1], env, next),
                    None => Ok(None),
                }
            }
            ExprKind::Let { body, .. } => self.check_state_const_demand(body, env, next),
            ExprKind::If { cond, then, els } => {
                let guard = match self.check_state_const_demand(cond, env, next)? {
                    Some(b) => Some(b),
                    None if !exprs_may_have_effects(self.ip, [cond.clone()], env) => {
                        self.ip.without_effects(|| self.ip.eval_bool(cond, env, &Ctx::NONE)).ok()
                    }
                    None => None,
                };
                match guard {
                    Some(b) => self.check_state_const_demand(if b { then } else { els }, env, next),
                    None => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn check_state_junction_demand(&mut self, xs: &[Expr], env: &Env, depth: u32, short_circuit_on: bool) -> EResult<Option<bool>> {
        for x in xs {
            match self.check_state_const_demand(x, env, depth)? {
                Some(b) if b == short_circuit_on => return Ok(Some(short_circuit_on)),
                Some(_) => {}
                None => return Ok(None),
            }
        }
        Ok(Some(!short_circuit_on))
    }

    fn eval_const_if_cond_inner(&mut self, cond: &Expr, env: &Env, depth: u32) -> EResult<Option<bool>> {
        if try_is_temporal_expr_in(self.ip, cond, env)? {
            return Ok(None);
        }
        if try_is_action_free_in(self.ip, cond, env)? && self.is_const(cond, env, depth, true)? {
            return Ok(Some(self.ip.eval_bool(cond, env, &Ctx::NONE)?));
        }
        if exprs_may_have_effects(self.ip, [cond.clone()], env) {
            return Ok(None);
        }
        Ok(self.ip.without_effects(|| self.ip.eval_bool(cond, env, &Ctx::NONE)).ok())
    }

    fn is_const(&mut self, e: &Expr, env: &Env, depth: u32, demanded: bool) -> EResult<bool> {
        if depth >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
            return Err(crate::depth::error(e.span));
        }
        self.steps += 1;
        if self.steps > MAX_CONST_LEVEL_STEPS {
            return Ok(false);
        }
        let key = (Arc::as_ptr(&e.kind) as usize, env.ptr_id(), demanded);
        if let Some(&cached) = self.memo.get(&key) {
            return Ok(cached);
        }
        let res = match &*e.kind {
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(Binding::Val(v)) => !self.ip.value_may_have_effects(v),
                Some(b) => match b.by_name(&self.ip.prog) {
                    Some((target, target_env)) => self.level_bound_zero(target, target_env),
                    None => false,
                },
                None => false,
            },
            ExprKind::Let { body, .. } => self.is_const(body, env, depth, demanded)?,
            ExprKind::And(es) | ExprKind::Or(es) => self.all_const(es, env, depth, demanded)?,
            ExprKind::Builtin { op: op @ (B::Not | B::Implies), args } if self.ip.builtin_override(*op).is_none() => {
                self.all_const(args, env, depth, demanded)?
            }
            ExprKind::If { cond, then, els } => {
                let guard = if demanded { self.eval_const_if_cond_inner(cond, env, depth)? } else { None };
                if let Some(b) = guard {
                    self.is_const(if b { then } else { els }, env, depth, true)?
                } else {
                    self.is_const(cond, env, depth, false)?
                        && self.is_const(then, env, depth, false)?
                        && self.is_const(els, env, depth, false)?
                }
            }
            ExprKind::Quant { bounds, .. } => {
                if matches!(probe_const_bounds(self.ip, bounds, env, false), ConstBoundsProbe::Empty) {
                    true
                } else {
                    self.level_bound_zero(e, env)
                }
            }
            ExprKind::Const(c) => match self.ip.const_def(*c) {
                Some(d) => self.check_apply(e, OpRef::Def(d), &[], env, depth, demanded)?,
                None => self.level_bound_zero(e, env),
            },
            ExprKind::Apply { op, args } => self.check_apply(e, *op, args, env, depth, demanded)?,
            _ => self.level_bound_zero(e, env),
        };
        if self.steps <= MAX_CONST_LEVEL_STEPS {
            if !env.is_empty() {
                self.kept_envs.entry(key.1).or_insert_with(|| env.clone());
            }
            self.memo.insert(key, res);
        }
        Ok(res)
    }

    fn all_const(&mut self, es: &[Expr], env: &Env, depth: u32, demanded: bool) -> EResult<bool> {
        for (i, c) in es.iter().enumerate() {
            if !self.is_const(c, env, depth, demanded && i == 0)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn check_apply(&mut self, e: &Expr, op: OpRef, args: &[Expr], env: &Env, depth: u32, demanded: bool) -> EResult<bool> {
        match resolve_op(self.ip, op, env) {
            ResolvedOp::Builtin(b) if matches!(b, B::Not | B::Implies) && self.ip.builtin_override(b).is_none() => {
                self.all_const(args, env, depth, demanded)
            }
            ResolvedOp::Def { id, params, body, base_env } if !self.ip.is_recursive(id) => {
                let name = &self.ip.prog.defs[id.idx()].name;
                let env2 = bind_op_args(self.ip, name, params, args, base_env, env)?;
                if !LevelBoundChecker::new(self.ip, &mut self.steps, false).check_after_unfold(UnfoldedCallee::Def(id), args, env) {
                    return Ok(false);
                }
                self.is_const(body, &env2, depth + 1, demanded)
            }
            ResolvedOp::Lambda(lam) => {
                let env2 = bind_op_args(self.ip, "LAMBDA", &lam.params, args, lam.env.clone(), env)?;
                if !LevelBoundChecker::new(self.ip, &mut self.steps, false).check_after_unfold(UnfoldedCallee::Lambda(lam), args, env) {
                    return Ok(false);
                }
                self.is_const(&lam.body, &env2, depth + 1, demanded)
            }
            ResolvedOp::Builtin(_) | ResolvedOp::Def { .. } | ResolvedOp::Fn { .. } | ResolvedOp::Other => {
                Ok(self.level_bound_zero(e, env))
            }
        }
    }

    fn level_bound_zero(&mut self, e: &Expr, env: &Env) -> bool {
        LevelBoundChecker::new(self.ip, &mut self.steps, true).expr(e, env, false)
    }
}

fn is_primitive_leaf(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Num(_)
            | ExprKind::BigNum(_)
            | ExprKind::Decimal(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::CfgLiteral(_)
            | ExprKind::Var(_)
            | ExprKind::InstVar { .. }
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::TemporalQuant { .. }
    )
}

fn is_op_arg_expr(e: &Expr) -> bool {
    matches!(&*e.kind, ExprKind::OpArg(_) | ExprKind::Lambda { .. })
}

enum UnfoldedCallee<'a> {
    Def(DefId),
    Lambda(&'a Arc<Lambda>),
}

/// Resolved target of an [`OpRef`] after chasing constant, parameter, `.cfg`
/// override/redirection, and builtin-override indirections under one bounded
/// hop budget (`CODE-08`).
enum OpTarget<'a> {
    /// Shadowed or allowed-unbound formal operator parameter.
    UnboundParam,
    /// Unbound model-value `CONSTANT`.
    UnboundConst,
    /// Concrete `.cfg` value override or `ConstVal::Value`.
    Value(&'a Value),
    /// Operator-table constant (`ConstVal::Table`).
    Table(&'a [(Vec<Value>, Value)]),
    /// Resolved native builtin (after `.cfg` `builtin_override`, if any).
    Builtin(B),
    /// Resolved user-defined `Def` (after `.cfg` redirection, non-builtin, no `def_value`).
    Def(DefId),
    /// Lexical closure (`LAMBDA` or captured `LET` operator).
    Lambda(&'a Arc<Lambda>),
    /// Unresolved non-allowed parameter, non-operator binding, or hop limit exceeded.
    Reject,
}

fn resolve_def_target(ip: &Interp, d: DefId, follow_builtin_override: bool) -> OpTarget<'_> {
    if let Some(v) = ip.def_value.get(&d) {
        return OpTarget::Value(v);
    }
    let t = ip.redirect_def(d);
    if let Some(v) = ip.def_value.get(&t) {
        return OpTarget::Value(v);
    }
    match ip.prog.defs[t.idx()].builtin {
        Some(b) if follow_builtin_override => match ip.builtin_override(b) {
            Some(ov) if ov != t => resolve_def_target(ip, ov, false),
            _ => OpTarget::Builtin(b),
        },
        Some(b) => OpTarget::Builtin(b),
        None => OpTarget::Def(t),
    }
}

fn resolve_op_ref<'a, 'e>(ip: &'a Interp, active_shadowed: &[LocalId], op: OpRef, env: &'e Env, allow_unbound: bool) -> OpTarget<'e>
where
    'a: 'e,
{
    let mut cur = op;
    for _ in 0..MAX_OP_CHASE {
        match cur {
            OpRef::Builtin(b) => {
                return match ip.builtin_override(b) {
                    Some(ov) => resolve_def_target(ip, ov, false),
                    None => OpTarget::Builtin(b),
                };
            }
            OpRef::Def(d) => return resolve_def_target(ip, d, true),
            OpRef::Const(c) => match &ip.consts[c.idx()] {
                None => return OpTarget::UnboundConst,
                Some(ConstVal::Value(v)) => return OpTarget::Value(v),
                Some(ConstVal::Table(rows)) => return OpTarget::Table(rows),
                Some(ConstVal::Def(d)) => cur = OpRef::Def(*d),
                Some(ConstVal::Op(r)) => cur = *r,
            },
            OpRef::Param(l) => {
                if active_shadowed.contains(&l) {
                    return OpTarget::UnboundParam;
                }
                match env.lookup(l) {
                    None => return if allow_unbound { OpTarget::UnboundParam } else { OpTarget::Reject },
                    Some(Binding::Op(OpVal::Ref(r))) => cur = *r,
                    Some(Binding::Op(OpVal::Lambda(lam))) => return OpTarget::Lambda(lam),
                    Some(_) => return OpTarget::Reject,
                }
            }
        }
    }
    OpTarget::Reject
}

struct LevelBoundChecker<'a> {
    ip: &'a Interp,
    steps: &'a mut usize,
    /// `true` for unexpanded non-propositional / recursive calls (bind higher-order
    /// arguments into callee bodies so state-dependent HO calls never fold in
    /// `Ctx::NONE`); `false` during Step 2 (`check_after_unfold`, matching TLC's
    /// `getLevelBound` unbound-formal rule through nested calls once Step 1 has
    /// already verified the unfolded spine).
    bind_ho: bool,
    seen_defs: Vec<DefId>,
    seen_lambdas: Vec<usize>,
    shadowed: Vec<LocalId>,
    shadow_base: usize,
    /// Higher-order formal parameters freshly bound while checking a callee body
    /// under `bind_ho == true`: shadowed only during unused-`LET` declaration
    /// checks (`check_def_decl`) so TLC's `Specs.getLevel` + `getLevelBound`
    /// unused-`LET` behavior matches while reachable `LET` uses still observe
    /// the bound operator argument.
    ho_bound_params: Vec<LocalId>,
    ho_bound_base: usize,
    clean: HashSet<(usize, usize, bool)>,
    kept_envs: HashMap<usize, Env>,
    hit_cycle: bool,
}

impl<'a> LevelBoundChecker<'a> {
    fn new(ip: &'a Interp, steps: &'a mut usize, bind_ho: bool) -> Self {
        Self {
            ip,
            steps,
            bind_ho,
            seen_defs: Vec::new(),
            seen_lambdas: Vec::new(),
            shadowed: Vec::new(),
            shadow_base: 0,
            ho_bound_params: Vec::new(),
            ho_bound_base: 0,
            clean: HashSet::new(),
            kept_envs: HashMap::new(),
            hit_cycle: false,
        }
    }

    fn active_shadowed(&self) -> &[LocalId] {
        &self.shadowed[self.shadow_base..]
    }

    fn with_fresh_scope(&mut self, f: impl FnOnce(&mut Self) -> bool) -> bool {
        let prev_base = self.shadow_base;
        let prev_ho_base = self.ho_bound_base;
        self.shadow_base = self.shadowed.len();
        self.ho_bound_base = self.ho_bound_params.len();
        let ok = f(self);
        self.shadowed.truncate(self.shadow_base);
        self.ho_bound_params.truncate(self.ho_bound_base);
        self.shadow_base = prev_base;
        self.ho_bound_base = prev_ho_base;
        ok
    }

    /// Pure syntactic `getLevelBound(op(args), env) == 0` check for a
    /// non-recursive operator call before unfolding its body along the
    /// propositional spine. Unapplied `OpArg` / `Lambda` arguments return `0`,
    /// 0-ary expression arguments are walked in `env`, and the already-resolved
    /// callee's body (including `LET` definitions) is checked without rebinding
    /// its formal parameters.
    fn check_after_unfold(&mut self, callee: UnfoldedCallee<'_>, args: &[Expr], env: &Env) -> bool {
        for a in args {
            if !is_op_arg_expr(a) && !self.expr(a, env, false) {
                return false;
            }
        }
        match callee {
            UnfoldedCallee::Def(id) => {
                if self.ip.prog.def_is_let(id) {
                    self.check_def_body(id, env, false, false, &[])
                } else {
                    self.with_fresh_scope(|this| this.check_def_body(id, &Env::EMPTY, true, true, &[]))
                }
            }
            UnfoldedCallee::Lambda(lam) => self.check_lambda_body(lam, &lam.env, &lam.params, false),
        }
    }

    fn expr(&mut self, e: &Expr, env: &Env, allow_unbound: bool) -> bool {
        *self.steps += 1;
        if *self.steps > MAX_CONST_LEVEL_STEPS || tlx_base::stack::low() {
            return false;
        }
        let cacheable = self.active_shadowed().is_empty() && !is_primitive_leaf(&e.kind);
        let key = (Arc::as_ptr(&e.kind) as usize, env.ptr_id(), allow_unbound);
        if cacheable && self.clean.contains(&key) {
            return true;
        }
        let prev_cycle = self.hit_cycle;
        if cacheable {
            self.hit_cycle = false;
        }
        let ok = self.expr_inner(e, env, allow_unbound);
        if cacheable {
            if ok && !self.hit_cycle && *self.steps <= MAX_CONST_LEVEL_STEPS {
                if !env.is_empty() {
                    self.kept_envs.entry(key.1).or_insert_with(|| env.clone());
                }
                self.clean.insert(key);
            }
            self.hit_cycle |= prev_cycle;
        }
        ok
    }

    fn expr_inner(&mut self, e: &Expr, env: &Env, allow_unbound: bool) -> bool {
        match &*e.kind {
            ExprKind::Num(_)
            | ExprKind::BigNum(_)
            | ExprKind::Decimal(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::CfgLiteral(_)
            | ExprKind::OpArg(_)
            | ExprKind::Lambda { .. } => true,
            ExprKind::Var(_)
            | ExprKind::InstVar { .. }
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::TemporalQuant { .. } => false,
            ExprKind::Local(id) => self.check_local(*id, allow_unbound, env),
            ExprKind::At => self.check_local(AT, false, env),
            ExprKind::Let { defs, body } => {
                defs.iter().all(|&d| self.check_def_decl(d, env, allow_unbound)) && self.expr(body, env, allow_unbound)
            }
            ExprKind::Builtin { op, args } => self.check_apply(OpRef::Builtin(*op), args, env, allow_unbound),
            ExprKind::Const(c) => self.check_apply(OpRef::Const(*c), &[], env, allow_unbound),
            ExprKind::Apply { op, args } => self.check_apply(*op, args, env, allow_unbound),
            ExprKind::Except { base, updates } => self.check_except(base, updates, env, allow_unbound),
            _ => self.check_scoped_children(e, env, allow_unbound),
        }
    }

    fn check_local(&mut self, id: LocalId, allow_unbound: bool, env: &Env) -> bool {
        if self.active_shadowed().contains(&id) {
            return true;
        }
        match env.lookup(id) {
            None => allow_unbound,
            Some(Binding::Val(v)) => !self.ip.value_may_have_effects(v),
            Some(b) => match b.by_name(&self.ip.prog) {
                Some((target, target_env)) => self.with_fresh_scope(|this| this.expr(target, target_env, false)),
                None => matches!(b, Binding::Op(_)),
            },
        }
    }

    fn check_except(&mut self, base: &Expr, updates: &[(Vec<ExceptKey>, Expr)], env: &Env, allow_unbound: bool) -> bool {
        if !self.expr(base, env, allow_unbound) {
            return false;
        }
        for (keys, val) in updates {
            for k in keys {
                if let ExceptKey::Index(ix) = k {
                    if !ix.iter().all(|x| self.expr(x, env, allow_unbound)) {
                        return false;
                    }
                }
            }
            self.shadowed.push(AT);
            let ok = self.expr(val, env, allow_unbound);
            self.shadowed.pop();
            if !ok {
                return false;
            }
        }
        true
    }

    fn check_scoped_children(&mut self, e: &Expr, env: &Env, allow_unbound: bool) -> bool {
        let mut sh = std::mem::take(&mut self.shadowed);
        let ok = tlx_sema::visit::for_each_scoped_child(e, &mut sh, &mut |c, cur_sh| {
            self.shadowed = std::mem::take(cur_sh);
            let child_ok = self.expr(c, env, allow_unbound);
            *cur_sh = std::mem::take(&mut self.shadowed);
            child_ok
        });
        self.shadowed = sh;
        ok
    }

    fn check_used_arg(&mut self, a: &Expr, env: &Env, allow_unbound: bool) -> bool {
        match &*a.kind {
            ExprKind::Lambda { params, body } => {
                let mark = self.shadowed.len();
                self.shadowed.extend_from_slice(params);
                let ok = self.expr(body, env, allow_unbound);
                self.shadowed.truncate(mark);
                ok
            }
            ExprKind::OpArg(r) => self.check_op_ref_used(*r, env, allow_unbound),
            _ => self.expr(a, env, allow_unbound),
        }
    }

    fn check_const_table_ok(&self, rows: &[(Vec<Value>, Value)]) -> bool {
        !self.ip.program_has_effects || !rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(Value::has_lazy_callable))
    }

    fn check_apply(&mut self, op: OpRef, args: &[Expr], env: &Env, allow_unbound: bool) -> bool {
        match resolve_op_ref(self.ip, self.active_shadowed(), op, env, allow_unbound) {
            OpTarget::UnboundParam => args.iter().all(|a| is_op_arg_expr(a) || self.expr(a, env, allow_unbound)),
            OpTarget::UnboundConst => args.iter().all(|a| self.check_used_arg(a, env, allow_unbound)),
            OpTarget::Value(v) => !self.ip.value_may_have_effects(v) && args.iter().all(|a| self.check_used_arg(a, env, allow_unbound)),
            OpTarget::Table(rows) => self.check_const_table_ok(rows) && args.iter().all(|a| self.check_used_arg(a, env, allow_unbound)),
            OpTarget::Builtin(b) => self.ip.constant_level_builtin(b) && args.iter().all(|a| self.check_used_arg(a, env, allow_unbound)),
            OpTarget::Def(t) => self.check_resolved_def_call(t, args, env, allow_unbound),
            OpTarget::Lambda(lam) => self.check_lambda_call(lam, args, env, allow_unbound),
            OpTarget::Reject => false,
        }
    }

    fn check_resolved_def_call(&mut self, t: DefId, args: &[Expr], env: &Env, allow_unbound: bool) -> bool {
        let def = &self.ip.prog.defs[t.idx()];
        if matches!(def.kind, DefKind::Pending) {
            return false;
        }
        for a in args {
            if !is_op_arg_expr(a) && !self.expr(a, env, allow_unbound) {
                return false;
            }
        }
        if self.seen_defs.contains(&t) {
            self.hit_cycle = true;
            return !self.bind_ho || args.iter().all(|a| !is_op_arg_expr(a) || self.check_used_arg(a, env, allow_unbound));
        }
        let is_let = self.ip.prog.def_is_let(t);
        if !self.bind_ho {
            if is_let {
                return self.check_def_body(t, env, allow_unbound, false, &[]);
            }
            return self.with_fresh_scope(|this| this.check_def_body(t, &Env::EMPTY, true, true, &[]));
        }
        let (ho_entries, unbound_ho) = match self.collect_ho_bindings(&def.params, args, env, allow_unbound) {
            Some(pair) => pair,
            None => return false,
        };
        let bound_ho: Vec<LocalId> = ho_entries.iter().map(|(id, _)| *id).collect();
        let base_env = if is_let { env.clone() } else { Env::EMPTY };
        let body_env = if ho_entries.is_empty() { base_env } else { base_env.bind_all(ho_entries) };
        let child_allow_unbound = !is_let || allow_unbound || unbound_ho;
        if is_let {
            self.check_def_body(t, &body_env, child_allow_unbound, false, &bound_ho)
        } else {
            self.with_fresh_scope(|this| this.check_def_body(t, &body_env, child_allow_unbound, true, &bound_ho))
        }
    }

    /// Check a `LET` definition declaration in its lexical `env` (without call
    /// arguments), shadowing its own formal parameters (and any freshly-bound
    /// callee HO parameters, which `Specs.getLevel` only propagates when the
    /// `LET` def is actually referenced by the body) while preserving outer
    /// bindings in `env`.
    fn check_def_decl(&mut self, d: DefId, env: &Env, allow_unbound: bool) -> bool {
        let mark = self.shadowed.len();
        self.shadowed.extend_from_slice(&self.ho_bound_params[self.ho_bound_base..]);
        let ok = match resolve_def_target(self.ip, d, true) {
            OpTarget::Value(v) => !self.ip.value_may_have_effects(v),
            OpTarget::Builtin(b) => self.ip.constant_level_builtin(b),
            OpTarget::Def(t) => self.check_def_body(t, env, allow_unbound, false, &[]),
            _ => false,
        };
        self.shadowed.truncate(mark);
        ok
    }

    fn check_lambda_call(&mut self, lam: &Arc<Lambda>, args: &[Expr], env: &Env, allow_unbound: bool) -> bool {
        for a in args {
            if !is_op_arg_expr(a) && !self.expr(a, env, allow_unbound) {
                return false;
            }
        }
        let lam_ptr = Arc::as_ptr(lam) as usize;
        if self.seen_lambdas.contains(&lam_ptr) {
            self.hit_cycle = true;
            return !self.bind_ho || args.iter().all(|a| !is_op_arg_expr(a) || self.check_used_arg(a, env, allow_unbound));
        }
        if !self.bind_ho {
            return self.check_lambda_body(lam, &lam.env, &lam.params, allow_unbound);
        }
        let (ho_entries, _) = match self.collect_ho_bindings(&lam.params, args, env, allow_unbound) {
            Some(pair) => pair,
            None => return false,
        };
        let bound_ho: Vec<LocalId> = ho_entries.iter().map(|(id, _)| *id).collect();
        let shadow_params: Vec<LocalId> = lam.params.iter().copied().filter(|p| !bound_ho.contains(p)).collect();
        let body_env = if ho_entries.is_empty() { lam.env.clone() } else { lam.env.bind_all(ho_entries) };
        self.check_lambda_body_with_ho(lam, &body_env, &shadow_params, &bound_ho, allow_unbound)
    }

    fn collect_ho_bindings(
        &self,
        params: &[LocalId],
        args: &[Expr],
        env: &Env,
        allow_unbound: bool,
    ) -> Option<(Vec<(LocalId, Binding)>, bool)> {
        if params.len() != args.len() {
            return allow_unbound.then_some((Vec::new(), true));
        }
        let mut entries = Vec::new();
        let mut unbound_ho = false;
        for (&p, a) in params.iter().zip(args) {
            if self.ip.prog.locals[p.idx()].arity > 0 {
                if let ExprKind::OpArg(OpRef::Param(l)) = &*a.kind {
                    if self.active_shadowed().contains(l) {
                        unbound_ho = true;
                        continue;
                    }
                }
                match self.ip.op_val(a, env) {
                    Ok(ov) => entries.push((p, Binding::Op(ov))),
                    Err(_) if allow_unbound => unbound_ho = true,
                    Err(_) => return None,
                }
            }
        }
        Some((entries, unbound_ho))
    }

    fn check_def_body(&mut self, t: DefId, body_env: &Env, allow_unbound: bool, allow_unbound_params: bool, bound_ho: &[LocalId]) -> bool {
        if self.seen_defs.contains(&t) {
            self.hit_cycle = true;
            return true;
        }
        let def = &self.ip.prog.defs[t.idx()];
        if matches!(def.kind, DefKind::Pending) {
            return false;
        }
        self.seen_defs.push(t);
        let mark = self.shadowed.len();
        let ho_mark = self.ho_bound_params.len();
        self.ho_bound_params.extend_from_slice(bound_ho);
        if !allow_unbound_params {
            for &p in &def.params {
                if !bound_ho.contains(&p) {
                    self.shadowed.push(p);
                }
            }
        }
        let ok = match &def.kind {
            DefKind::Op(body) => self.expr(body, body_env, allow_unbound),
            DefKind::Fn { bounds, body } => {
                let mut bounds_ok = true;
                for b in bounds {
                    if !self.expr(&b.set, body_env, allow_unbound) {
                        bounds_ok = false;
                        break;
                    }
                    self.shadowed.extend_from_slice(b.vars.locals());
                }
                bounds_ok && self.expr(body, body_env, allow_unbound)
            }
            DefKind::Pending => false,
        };
        self.shadowed.truncate(mark);
        self.ho_bound_params.truncate(ho_mark);
        self.seen_defs.pop();
        ok
    }

    fn check_lambda_body(&mut self, lam: &Arc<Lambda>, body_env: &Env, shadow_params: &[LocalId], allow_unbound: bool) -> bool {
        self.check_lambda_body_with_ho(lam, body_env, shadow_params, &[], allow_unbound)
    }

    fn check_lambda_body_with_ho(
        &mut self,
        lam: &Arc<Lambda>,
        body_env: &Env,
        shadow_params: &[LocalId],
        bound_ho: &[LocalId],
        allow_unbound: bool,
    ) -> bool {
        let lam_ptr = Arc::as_ptr(lam) as usize;
        if self.seen_lambdas.contains(&lam_ptr) {
            self.hit_cycle = true;
            return true;
        }
        self.seen_lambdas.push(lam_ptr);
        let ok = self.with_fresh_scope(|this| {
            this.shadowed.extend_from_slice(shadow_params);
            this.ho_bound_params.extend_from_slice(bound_ho);
            this.expr(&lam.body, body_env, allow_unbound)
        });
        self.seen_lambdas.pop();
        ok
    }

    fn check_op_ref_used(&mut self, op: OpRef, env: &Env, allow_unbound: bool) -> bool {
        match resolve_op_ref(self.ip, self.active_shadowed(), op, env, allow_unbound) {
            OpTarget::UnboundParam | OpTarget::UnboundConst => true,
            OpTarget::Value(v) => !self.ip.value_may_have_effects(v),
            OpTarget::Table(rows) => self.check_const_table_ok(rows),
            OpTarget::Builtin(b) => self.ip.constant_level_builtin(b),
            OpTarget::Def(t) => {
                if self.ip.prog.def_is_let(t) {
                    self.check_def_body(t, env, allow_unbound, false, &[])
                } else {
                    self.with_fresh_scope(|this| this.check_def_body(t, &Env::EMPTY, true, true, &[]))
                }
            }
            OpTarget::Lambda(lam) => self.check_lambda_body(lam, &lam.env, &lam.params, allow_unbound),
            OpTarget::Reject => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::error::ConfigErrorKind;
    use crate::interp::Interp;

    #[test]
    fn liveness_const_level_matches_tlc_higher_order_and_negative_controls() {
        let dir = tlx_testkit::TempDir::new("live-ho-const-level");
        let body = "\
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
L(p) == x
ConstOp(p) == 1
StateOp(p) == x
OpCfg(P(_)) == x
OpFalse(P(_)) == FALSE
OpTrue(P(_)) == TRUE
OpFwd(P(_)) == OpFalse(P)
OpFwdLam(P(_)) == OpFalse(LAMBDA p : P(p))
OpLetOp(P(_)) == LET Q(z) == P(z) IN FALSE
OpLetVal(P(_)) == LET Q == P(1) IN FALSE
OpLetFn(P(_)) == LET Q[z \\in {1}] == P(z) IN FALSE
GuardLetVal == OpLetVal(L)
GuardLetVal2 == GuardLetVal
WrapId(a) == a
GuardWrap == WrapId(OpLetVal(L))
OpTwo(P(_), R(_)) == R(1) = 2
OpBin(P(_, _)) == FALSE
LBin(a, b) == x + a + b
OpTri(P(_, _, _)) == LET Q == P(1, 2, 3) IN FALSE
LTri(a, b, c) == x + a + b + c
OpUsedAnd(P(_)) == P(1) /\\ FALSE
OpUsedAndRev(P(_)) == FALSE /\\ P(1)
OpReadsX(P(_)) == x
OpZeroArg(a) == FALSE
GuardZeroArg == OpZeroArg(x)
OpLetX == LET Q == x IN FALSE
OpEqLet(P(_)) == (LET Q == P(1) IN 1) = 2
GuardEqLet == OpEqLet(L)
OpRand(P(_)) == RandomElement({FALSE})
ApplyP(P(_)) == P(1)
GuardApplyPEq == ApplyP(L) = 0
PredX(a) == a = x
PredConst(a) == a = 0
RECURSIVE RecHo(_)
RecHo(P(_)) == IF FALSE THEN RecHo(P) ELSE P(1) = 0

PropBasic == OpFalse(L) ~> []<><<x' # x>>_x
PropLam == OpFalse(LAMBDA p : x) ~> []<><<x' # x>>_x
PropLetL2 == (LET L2(p) == x IN OpFalse(L2)) ~> [][x' = x]_x
PropFwd == OpFwd(L) ~> []<><<x' # x>>_x
PropFwdLam == OpFwdLam(L) ~> []<><<x' # x>>_x
PropLetOp == OpLetOp(L) ~> []<><<x' # x>>_x
PropLetVal == OpLetVal(L) ~> []<><<x' # x>>_x
PropLetFn == OpLetFn(L) ~> []<><<x' # x>>_x
PropGuardLetVal == GuardLetVal ~> []<><<x' # x>>_x
PropGuardLetVal2 == GuardLetVal2 ~> []<><<x' # x>>_x
PropGuardWrap == GuardWrap ~> []<><<x' # x>>_x
PropTwoConst == OpTwo(StateOp, ConstOp) ~> []<><<x' # x>>_x
PropTwoState == OpTwo(ConstOp, StateOp) ~> []<><<x' # x>>_x
PropBin == OpBin(LBin) ~> []<><<x' # x>>_x
PropTri == OpTri(LTri) ~> []<><<x' # x>>_x
PropCfg == OpCfg(L) ~> []<><<x' # x>>_x
PropIf == (IF OpTrue(L) THEN FALSE ELSE x = 1) ~> []<><<x' # x>>_x
PropSelectConst == (SelectSeq(<<0, 1>>, PredConst) = <<1>>) ~> []<><<x' # x>>_x
PropNegUsedAnd == OpUsedAnd(L) ~> []<><<x' # x>>_x
PropNegUsedAndRev == OpUsedAndRev(L) ~> []<><<x' # x>>_x
PropNegReadsX == OpReadsX(L) ~> []<><<x' # x>>_x
PropNegZeroArg == OpZeroArg(x) ~> []<><<x' # x>>_x
PropNegGuardZeroArg == GuardZeroArg ~> []<><<x' # x>>_x
PropNegLetX == OpLetX ~> []<><<x' # x>>_x
PropNegEqLet == OpEqLet(L) ~> []<><<x' # x>>_x
PropNegGuardEqLet == GuardEqLet ~> []<><<x' # x>>_x
PropNegRand == OpRand(L) ~> []<><<x' # x>>_x
PropApplyPEq == (ApplyP(L) = 0) ~> (x = 0)
PropGuardApplyPEq == GuardApplyPEq ~> (x = 0)
PropSelectPred == (SelectSeq(<<0, 1>>, PredX) = <<0>>) ~> (x = 0)
PropSelectLam == (SelectSeq(<<0, 1>>, LAMBDA a : a = x) = <<0>>) ~> (x = 0)
PropRecHo == RecHo(L) ~> (x = 0)
SpecFairTrue == Init /\\ [][Next]_x /\\ (OpTrue(L) => WF_x(Next))
SpecFairFalse == Init /\\ [][Next]_x /\\ (OpFalse(L) => WF_x(Next))
PropGoal == []<>(x = 1)
";
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let load = |cfg_src: &str| {
            let cfg = tlx_front::cfg::parse_cfg(cfg_src).unwrap();
            let prog = tlx_sema::Program::load(&path, &[]).unwrap();
            let ip = Interp::new(prog, cfg).unwrap();
            crate::model::InterpModel::new(ip)
        };

        // 1. Constant-folded higher-order properties (including named/chained/wrapped guards)
        //    build cleanly and fold LHS to `Ltl::False` without state atoms.
        for prop in [
            "PropBasic",
            "PropLam",
            "PropLetL2",
            "PropFwd",
            "PropFwdLam",
            "PropLetOp",
            "PropLetVal",
            "PropLetFn",
            "PropGuardLetVal",
            "PropGuardLetVal2",
            "PropGuardWrap",
            "PropTwoConst",
            "PropBin",
            "PropTri",
            "PropCfg",
            "PropIf",
            "PropSelectConst",
        ] {
            let m = load(&format!("CONSTANT OpCfg <- OpFwd\nINIT Init\nNEXT Next\nPROPERTY {prop}\n"))
                .unwrap_or_else(|e| panic!("{prop} must build cleanly: {e}"));
            assert!(m.live.state_atoms.is_empty(), "{prop}: constant HO operand should fold without state atoms");
        }

        // 2. Negative controls must fail startup with TLC's non-PEM action error.
        for (label, cfg) in [
            ("used_and", "INIT Init\nNEXT Next\nPROPERTY PropNegUsedAnd\n"),
            ("used_and_rev", "INIT Init\nNEXT Next\nPROPERTY PropNegUsedAndRev\n"),
            ("reads_x", "INIT Init\nNEXT Next\nPROPERTY PropNegReadsX\n"),
            ("zero_arg", "INIT Init\nNEXT Next\nPROPERTY PropNegZeroArg\n"),
            ("guard_zero_arg", "INIT Init\nNEXT Next\nPROPERTY PropNegGuardZeroArg\n"),
            ("let_x", "INIT Init\nNEXT Next\nPROPERTY PropNegLetX\n"),
            ("eq_let", "INIT Init\nNEXT Next\nPROPERTY PropNegEqLet\n"),
            ("guard_eq_let", "INIT Init\nNEXT Next\nPROPERTY PropNegGuardEqLet\n"),
            ("rand", "INIT Init\nNEXT Next\nPROPERTY PropNegRand\n"),
            ("two_state", "INIT Init\nNEXT Next\nPROPERTY PropTwoState\n"),
            ("cfg_neg", "CONSTANT OpCfg <- OpUsedAnd\nINIT Init\nNEXT Next\nPROPERTY PropCfg\n"),
        ] {
            let err = match load(cfg) {
                Ok(_) => panic!("{label} must fail at startup"),
                Err(e) => e,
            };
            assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{label}: {err}");
            assert!(
                err.to_string().contains("Temporal formulas containing actions must be of forms <>[]A or []<>A."),
                "{label}: unexpected error: {err}"
            );
        }

        // 3. Unexpanded higher-order / builtin / recursive state-dependent calls (direct or named)
        //    must stay `StateAtom`s (never evaluated in `Ctx::NONE`).
        for prop in ["PropApplyPEq", "PropGuardApplyPEq", "PropSelectPred", "PropSelectLam", "PropRecHo"] {
            let m = load(&format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n"))
                .unwrap_or_else(|e| panic!("{prop} must build as state atom without startup crash: {e}"));
            assert!(m.live.state_atoms.len() >= 2, "{prop}: LHS must stay a StateAtom, not fold at startup");
        }

        // 4. Conditional SPECIFICATION fairness `Op(L) => WF_x(Next)` keeps fairness when TRUE and drops it when FALSE.
        let m_true = load("SPECIFICATION SpecFairTrue\nPROPERTY PropGoal\n").unwrap();
        assert_eq!(m_true.live.fairness.len(), 1, "OpTrue(L) => WF_x(Next) must retain fairness");
        let m_false = load("SPECIFICATION SpecFairFalse\nPROPERTY PropGoal\n").unwrap();
        assert!(m_false.live.fairness.is_empty(), "OpFalse(L) => WF_x(Next) must drop fairness");
    }

    #[test]
    fn state_predicate_demand_defers_guarded_const_operands_and_preserves_unconditional_errors() {
        let dir = tlx_testkit::TempDir::new("live-state-demand");
        let body = "\
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x \\in {}
Next == UNCHANGED x
WrapK(k) == <>(IF x > k THEN Head(<<>>) = 1 ELSE x = 3)
OpIfDiv0(a) == IF (1 \\div 0 = 0) THEN FALSE ELSE a
PropIf == <>(IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3)
PropIfRev == <>(IF 5 < x THEN Head(<<>>) = 1 ELSE x = 3)
PropAnd == <>((x > 5 /\\ Head(<<>>) = 1) \\/ x = 3)
PropOr == <>(x <= 5 \\/ Head(<<>>) = 1)
PropImp == <>(x > 5 => Head(<<>>) = 1)
PropNotAnd == <>(~(x > 5 /\\ Head(<<>>) = 1) /\\ x = 3)
PropLet == <>(LET bad == Head(<<>>) = 1 IN IF x > 5 THEN bad ELSE x = 3)
PropParam == WrapK(5)
PropFalseShortIf == <>(FALSE /\\ (IF (1 \\div 0 = 0) THEN FALSE ELSE x = 1))
PropTrueOrShortIf == <>(TRUE \\/ (IF (1 \\div 0 = 0) THEN FALSE ELSE x = 1))
PropFalseImpShortIf == <>(FALSE => (IF (1 \\div 0 = 0) THEN FALSE ELSE x = 1))
PropFalseShortHead == <>(FALSE /\\ (Head(<<>>) = 1) /\\ (x = 0))
PropNegTrueOrShort == <>(~(TRUE \\/ x = 0) /\\ Head(<<>>) = 1)
PropNestedConstIfFalse == <>(TRUE /\\ (IF FALSE THEN Head(<<>>) = 1 ELSE x = 3))
PropIfStateCondPrefix == <>(IF (x > 5 /\\ 1 \\div 0 = 0) THEN Head(<<>>) = 1 ELSE x = 3)
PropEffCond == <>(IF TLCSet(1, 0) THEN Head(<<>>) = 1 ELSE x = 3)
PropEffShortOrSafe == <>(IF (1 = 1 \\/ TLCSet(1, 0)) THEN x = 3 ELSE Head(<<>>) = 1)
PropOpStateArg == <>(OpIfDiv0(x = 0))

PropConstIfTrue == <>(IF TRUE THEN Head(<<>>) = 1 ELSE x = 3)
PropNestedConstIfTrue == <>(TRUE /\\ (IF TRUE THEN Head(<<>>) = 1 ELSE x = 3))
PropNestedPureShortGuard == <>(TRUE /\\ (IF (1 = 1 \\/ x = 1) THEN Head(<<>>) = 1 ELSE x = 3))
PropTrueAndHead == <>(TRUE /\\ Head(<<>>) = 1 /\\ x = 3)
PropFalseOrHead == <>(FALSE \\/ Head(<<>>) = 1 \\/ x = 3)
PropTrueImpHead == <>(TRUE => (Head(<<>>) = 1 /\\ x = 3))
PropNegFalseAndHead == <>(~(FALSE /\\ x = 0) /\\ Head(<<>>) = 1)
PropEffShortOrBad == <>(IF (1 = 1 \\/ TLCSet(1, 0)) THEN Head(<<>>) = 1 ELSE x = 3)
PropEarlierDiv0AndIf == <>((1 \\div 0 = 0) /\\ (IF x = 0 THEN Head(<<>>) = 1 ELSE x = 3))
PropEarlierDiv0BeforeBadGuard == <>((1 \\div 0 = 0) /\\ (IF Head(<<>>) = 1 THEN FALSE ELSE x = 3))
PropEarlierDiv0InIfCond == <>(IF ((1 \\div 0 = 0) /\\ x > 5) THEN Head(<<>>) = 1 ELSE x = 3)
PropEarlierDiv0AfterTrue == <>(IF (TRUE /\\ (1 \\div 0 = 0) /\\ x > 5) THEN Head(<<>>) = 1 ELSE x = 3)
PropActIfErr == []<>(LET d == 0 IN (IF x' = 1 THEN (1 \\div 0 = 1) ELSE TRUE))
PropActNestedImp == []<>(LET d == 0 IN (x' = x /\\ (x # 0 => Head(<<>>) = 1)))
PropActIfNestedImp == []<>(LET d == 0 IN (IF x' = x THEN (x # 0 => Head(<<>>) = 1) ELSE TRUE))
PropActNestedIf == []<>(LET d == 0 IN (x' = x /\\ (IF x > 5 THEN Head(<<>>) = 1 ELSE x = 3)))
PropActIfConstArmErr == []<>(LET d == 0 IN (x' = x /\\ (IF TRUE THEN Head(<<>>) = 1 ELSE x = 0)))
PropActIfConstArmSkip == []<>(LET d == 0 IN (x' = x /\\ (IF FALSE THEN Head(<<>>) = 1 ELSE x = 0)))
PropStandaloneImp == []<>(x # 0 => Head(<<>>) = 1)
PropLetDiv0Demanded == <>(LET bad == (1 \\div 0 = 0) IN (bad /\\ x = 3))
";
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let load = |prop: &str| {
            let cfg = tlx_front::cfg::parse_cfg(&format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n")).unwrap();
            let prog = tlx_sema::Program::load(&path, &[]).unwrap();
            let ip = Interp::new(prog, cfg).unwrap();
            crate::model::InterpModel::new(ip)
        };

        // 1. Guarded / short-circuited state predicates build as retained StateAtoms without startup error.
        for prop in [
            "PropIf",
            "PropIfRev",
            "PropAnd",
            "PropOr",
            "PropImp",
            "PropNotAnd",
            "PropLet",
            "PropParam",
            "PropFalseShortIf",
            "PropTrueOrShortIf",
            "PropFalseImpShortIf",
            "PropFalseShortHead",
            "PropNegTrueOrShort",
            "PropNestedConstIfFalse",
            "PropIfStateCondPrefix",
            "PropEffCond",
            "PropEffShortOrSafe",
            "PropOpStateArg",
            "PropStandaloneImp",
        ] {
            let m = load(prop).unwrap_or_else(|e| panic!("{prop} must build without startup error: {e}"));
            assert_eq!(m.live.state_atoms.len(), 1, "{prop}: expected 1 retained StateAtom");
        }

        // Retained atoms preserve lexical bindings and still raise the original error when demanded.
        for prop in ["PropIf", "PropIfRev", "PropAnd", "PropLet", "PropParam"] {
            let m = load(prop).unwrap();
            assert!(!m.live.eval_state_atom(&m.ip, 0, &[tlx_value::Value::Int(0)], 1).unwrap(), "{prop} at x=0");
            assert!(m.live.eval_state_atom(&m.ip, 0, &[tlx_value::Value::Int(3)], 1).unwrap(), "{prop} at x=3");
            let err = m.live.eval_state_atom(&m.ip, 0, &[tlx_value::Value::Int(6)], 1).unwrap_err();
            assert!(err.to_string().contains("Head"), "{prop} at x=6: expected Head error, got {err}");
        }
        let m_false_short = load("PropFalseShortHead").unwrap();
        assert!(!m_false_short.live.eval_state_atom(&m_false_short.ip, 0, &[tlx_value::Value::Int(0)], 1).unwrap());
        let m_op_state = load("PropOpStateArg").unwrap();
        let err_op = m_op_state.live.eval_state_atom(&m_op_state.ip, 0, &[tlx_value::Value::Int(0)], 1).unwrap_err();
        assert!(err_op.to_string().contains("\\div"), "PropOpStateArg at x=0: expected \\div error, got {err_op}");
        // Constant-guard arm selection inside an action atom still skips the untaken arm.
        let m_act_skip = load("PropActIfConstArmSkip").expect("PropActIfConstArmSkip must build");
        assert!(m_act_skip.live.state_atoms.is_empty());
        assert_eq!(m_act_skip.live.action_atoms.len(), 1);

        // 2. Unconditional startup errors, selected constant arms, earlier errors, and action atoms fail at startup.
        let startup_errors: &[(&str, &str, Option<&str>)] = &[
            ("PropConstIfTrue", "Head", None),
            ("PropNestedConstIfTrue", "Head", None),
            ("PropNestedPureShortGuard", "Head", None),
            ("PropTrueAndHead", "Head", None),
            ("PropFalseOrHead", "Head", None),
            ("PropTrueImpHead", "Head", None),
            ("PropNegFalseAndHead", "Head", None),
            ("PropEffShortOrBad", "Head", None),
            ("PropEarlierDiv0AndIf", "\\div", Some("Head")),
            ("PropEarlierDiv0BeforeBadGuard", "\\div", Some("Head")),
            ("PropEarlierDiv0InIfCond", "\\div", Some("Head")),
            ("PropEarlierDiv0AfterTrue", "\\div", Some("Head")),
            ("PropActIfErr", "\\div", None),
            ("PropActNestedImp", "Head", None),
            ("PropActIfNestedImp", "Head", None),
            ("PropActNestedIf", "Head", None),
            ("PropActIfConstArmErr", "Head", None),
            ("PropLetDiv0Demanded", "\\div", None),
        ];
        for &(prop, want, forbid) in startup_errors {
            let err = match load(prop) {
                Ok(_) => panic!("{prop} must fail at startup"),
                Err(e) => e,
            };
            assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{prop}: {err}");
            let msg = err.to_string();
            assert!(msg.contains(want), "{prop}: expected {want:?}, got {msg:?}");
            if let Some(bad) = forbid {
                assert!(!msg.contains(bad), "{prop}: unexpected {bad:?} in {msg:?}");
            }
        }
    }
}

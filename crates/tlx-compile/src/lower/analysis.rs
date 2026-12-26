//! Syntactic queries on HIR in a lowering environment: what an action
//! conjunct assigns (mirroring `tlx_eval::enumerate`), whether it may assign
//! or branch, constness, and resolving references to the expressions they
//! stand for (definitions, LET and call-by-name bindings).

mod let_hoist;
mod set_mode;
pub(in crate::lower) mod strict;

use tlx_eval::env::{Binding, Env};
use tlx_eval::Interp;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefKind, ExprKind as H, LocalId, OpRef, QuantKind};
use tlx_value::Value;

use super::{LBind, LEnv, LOp, Lowerer, St};
use crate::ir::Expr;

/// Pointer key for an immutable `LEnv` (`(binds, base)`) within a single
/// analysis walk (caller frames keep both `Arc`s alive while the key sits on
/// `active`). Empty `binds` lists normalize to `0` while preserving
/// `env.base.ptr_id()`, so fresh empty `LEnv`s from `def_env` compare equal
/// (`(0, 0)`) without colliding distinct `base: Env` closures from action
/// splitting.
fn env_key(env: &LEnv) -> (usize, usize) {
    let binds = if env.binds.is_empty() { 0 } else { std::sync::Arc::as_ptr(&env.binds) as usize };
    (binds, env.base.ptr_id())
}

/// Structural key identifying an operator argument in coinductive
/// statement-position analyses (`may_assign`, `may_branch`).
#[derive(Clone, PartialEq, Eq)]
enum OpKey {
    Ref(OpRef),
    /// `(body Arc ptr, env_key)` uniquely identifies an immutable
    /// `LOp::Lambda` closure within a single analysis walk (caller frames keep
    /// both `Arc`s alive for the entire duration the entry sits on `active`).
    Lambda(usize, (usize, usize)),
}

impl OpKey {
    fn of(op: &LOp) -> Self {
        match op {
            LOp::Ref(r) => Self::Ref(*r),
            LOp::Lambda(_, body, env) => Self::Lambda(std::sync::Arc::as_ptr(&body.kind) as usize, env_key(env)),
        }
    }
}

/// Active recursion frame in coinductive statement-position analyses
/// (`may_assign`, `may_branch`): either a user operator definition under its
/// operator-argument keys, or a lazily applied function-constructor body under
/// its captured environment (`(body Arc ptr, env_key)`).
#[derive(Clone, PartialEq, Eq)]
enum AnalysisFrame {
    Def(hir::DefId, Vec<OpKey>),
    FnBody(usize, (usize, usize)),
}

/// Coinductive statement-position query evaluated by [`Lowerer::stmt_analysis_in`].
#[derive(Clone, Copy)]
enum StmtQuery {
    /// Whether evaluating the expression in statement position may assign a variable.
    MayAssign { init: bool },
    /// Whether evaluating the expression in statement position may produce multiple branches.
    MayBranch,
}

/// Expansion depth cap for non-cyclic chains in `may_assign` and `may_branch`.
const MAX_STMT_ANALYSIS_DEPTH: usize = 16;

impl Lowerer<'_> {
    /// Body of the 0-ary user operator `d` (after redirection and value-override
    /// filtering), if it is one.
    pub(super) fn op_body(&self, d: hir::DefId) -> Option<(hir::DefId, hir::Expr)> {
        let (d, body) = self.ip.plain_op_body(d)?;
        Some((d, body.clone()))
    }

    /// The state variable `e` denotes (through by-name arguments, 0-ary
    /// definitions, and `LET` wrappers, matching TLC's `getVar`).
    pub(super) fn var_of(&self, e: &hir::Expr, env: &LEnv) -> Option<usize> {
        match &*e.kind {
            H::Var(v) => Some(v.idx()),
            H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Thunk(te, tenv)) => self.var_of(&te, &tenv),
                _ => None,
            },
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let (d, body) = self.op_body(*d)?;
                self.var_of(&body, &self.def_env(d, env))
            }
            H::Let { body, .. } => self.var_of(body, env),
            _ => None,
        }
    }

    /// The variable the left side `lhs` of `=`/`\in`/`\subseteq` assigns:
    /// `x'` in Next, `x` in Init (matching TLC's `getVar` / `getPrimedVar`).
    fn target(&self, lhs: &hir::Expr, env: &LEnv, st: &St) -> Option<usize> {
        if st.init {
            return self.var_of(lhs, env);
        }
        match &*lhs.kind {
            H::Builtin { op: B::Prime, args } => self.var_of(&args[0], env),
            H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Thunk(te, tenv)) => self.target(&te, &tenv, st),
                _ => None,
            },
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let (d, body) = self.op_body(*d)?;
                self.target(&body, &self.def_env(d, env), st)
            }
            H::Let { body, .. } => self.target(body, env, st),
            _ => None,
        }
    }

    /// `target`, if not assigned yet on this path.
    pub(super) fn unassigned_target(&self, lhs: &hir::Expr, env: &LEnv, st: &St) -> Option<usize> {
        self.target(lhs, env, st).filter(|v| !st.assigned[*v])
    }

    /// The function constructor `f` denotes, if TLC would expand its
    /// application lazily (a constructor, or a definition whose value is
    /// not precomputed as a finite function).
    pub(super) fn lambda_of(&self, f: &hir::Expr, env: &LEnv) -> Option<(Vec<hir::Bound>, hir::Expr, LEnv)> {
        self.lambda_of_at(f, env, 0)
    }

    fn lambda_of_at(&self, f: &hir::Expr, env: &LEnv, depth: usize) -> Option<(Vec<hir::Bound>, hir::Expr, LEnv)> {
        if depth >= MAX_STMT_ANALYSIS_DEPTH {
            return None;
        }
        match &*f.kind {
            H::FnConstruct { bounds, body } => Some((bounds.clone(), body.clone(), env.clone())),
            H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Thunk(te, tenv)) => self.lambda_of_at(&te, &tenv, depth + 1),
                _ => None,
            },
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let d = self.ip.redirect_def(*d);
                let def = &self.ip.prog.defs[d.idx()];
                if def.builtin.is_some() || self.ip.has_def_value(d) {
                    return None;
                }
                if self.ip.is_const_def(d) && !self.ip.is_recursive_fn(d) {
                    let lazy = matches!(
                        self.ip.eval_pure_bounded(f, &Env::default(), tlx_eval::Interp::CONST_FOLD_EVAL_FUEL),
                        Ok(Value::LazyFcn(_)) | Err(_)
                    );
                    if !lazy {
                        return None;
                    }
                }
                let base = self.def_env(d, env);
                match &def.kind {
                    DefKind::Fn { bounds, body } => Some((bounds.clone(), body.clone(), base)),
                    DefKind::Op(body) => self.lambda_of_at(body, &base, depth + 1),
                    DefKind::Pending => None,
                }
            }
            _ => None,
        }
    }

    /// Whether user definition `d` is expanded in action statement / path-count
    /// position rather than evaluated as a value test (matching
    /// `tlx_eval::enumerate::Enumerator::go_call`).
    pub(super) fn action_op_body(&self, d: hir::DefId) -> Option<(hir::DefId, &hir::Def, &hir::Expr)> {
        let ip = self.ip;
        let d = ip.redirect_def(d);
        let def = &ip.prog.defs[d.idx()];
        let expandable =
            def.builtin.is_none() && !ip.has_def_value(d) && !ip.is_const_def(d) && (ip.defers_arg_errors(d) || ip.is_action_level(d));
        match (expandable, &def.kind) {
            (true, DefKind::Op(body)) => Some((d, def, body)),
            _ => None,
        }
    }

    /// Bind operator and value parameters for coinductive statement-position
    /// analyses (`may_assign`, `may_branch`), returning the extended
    /// environment and the structural keys of the bound operator arguments.
    fn bind_analysis_params(&self, params: &[LocalId], args: &[hir::Expr], env: &LEnv, base: LEnv) -> Option<(LEnv, Vec<OpKey>)> {
        if params.len() != args.len() {
            return None;
        }
        let mut out = base;
        let mut op_keys = Vec::new();
        for (p, a) in params.iter().zip(args) {
            let b = if self.ip.prog.locals[p.idx()].arity > 0 {
                let op = self.op_arg(a, env).ok()?;
                op_keys.push(OpKey::of(&op));
                LBind::Op(op)
            } else {
                LBind::Thunk(a.clone(), env.clone())
            };
            out = out.bind(*p, b);
        }
        Some((out, op_keys))
    }

    /// Bind operator and value parameters for HIR-level lowering analyses,
    /// returning the extended environment (or `None` on arity mismatch or
    /// unresolved operator argument).
    pub(super) fn bind_analysis_env(&self, params: &[LocalId], args: &[hir::Expr], env: &LEnv, base: LEnv) -> Option<LEnv> {
        self.bind_analysis_params(params, args, env, base).map(|(env2, _)| env2)
    }

    /// Conservative: can evaluating `e` as an action assign a variable?
    /// Inspects `=`/`\in`/`\subseteq`, `UNCHANGED`, `\cdot`, action brackets,
    /// lazy function applications, and expanded definitions/operator arguments
    /// coinductively across recursive self-calls.
    pub(super) fn may_assign(&self, e: &hir::Expr, env: &LEnv, st: &St) -> bool {
        self.stmt_analysis_in(StmtQuery::MayAssign { init: st.init }, e, env, &mut Vec::new(), 0)
    }

    /// Whether enumerating `e` as an action conjunct might produce several
    /// branches (so it is not equivalent to a single guard). Only statement
    /// positions matter (TLC evaluates everything else as a value). Binds
    /// operator and value arguments across definitions and tracks active
    /// `Def`/`FnBody` frames (`AnalysisFrame`) coinductively across recursive
    /// self-calls.
    pub(super) fn may_branch(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        self.stmt_analysis_in(StmtQuery::MayBranch, e, env, &mut Vec::new(), depth)
    }

    /// Shared coinductive HIR statement-position walker for `may_assign` and
    /// `may_branch`.
    fn stmt_analysis_in(&self, query: StmtQuery, e: &hir::Expr, env: &LEnv, active: &mut Vec<AnalysisFrame>, depth: usize) -> bool {
        if depth > MAX_STMT_ANALYSIS_DEPTH {
            return true;
        }
        match &*e.kind {
            H::Builtin { op: B::Eq | B::In | B::SubsetEq, args } => match query {
                StmtQuery::MayAssign { init } => lhs_may_target(self.ip, &args[0], env, init),
                StmtQuery::MayBranch => false,
            },
            H::Builtin { op: B::Unchanged, .. } => matches!(query, StmtQuery::MayAssign { .. }),
            H::BoxAction { .. } => true,
            H::AngleAction { action, .. } => match query {
                StmtQuery::MayAssign { .. } => true,
                StmtQuery::MayBranch => self.stmt_analysis_in(query, action, env, active, depth),
            },
            H::Builtin { op: B::Compose, .. } => match query {
                StmtQuery::MayAssign { init } => !init,
                StmtQuery::MayBranch => true,
            },
            H::Builtin { op: B::Implies, args } => args.get(1).is_some_and(|c| self.stmt_analysis_in(query, c, env, active, depth)),
            H::And(es) => es.iter().any(|x| self.stmt_analysis_in(query, x, env, active, depth)),
            H::Or(es) => match query {
                StmtQuery::MayAssign { .. } => es.iter().any(|x| self.stmt_analysis_in(query, x, env, active, depth)),
                StmtQuery::MayBranch => true,
            },
            H::Quant { kind, body, .. } => match query {
                StmtQuery::MayBranch if matches!(kind, QuantKind::Exists) => true,
                _ => self.stmt_analysis_in(query, body, env, active, depth),
            },
            H::Let { body, .. } => self.stmt_analysis_in(query, body, env, active, depth),
            H::If { then, els, .. } => {
                self.stmt_analysis_in(query, then, env, active, depth) || self.stmt_analysis_in(query, els, env, active, depth)
            }
            H::Case { arms, other } => {
                arms.iter().any(|(_, v)| self.stmt_analysis_in(query, v, env, active, depth))
                    || other.as_ref().is_some_and(|o| self.stmt_analysis_in(query, o, env, active, depth))
            }
            H::Apply { op, args } => self.stmt_analysis_apply(query, *op, args, env, active, depth),
            H::FnApp { func, .. } => match self.lambda_of(func, env) {
                Some((_, body, fenv)) => self.stmt_analysis_fn_body(query, &body, &fenv, active, depth),
                None => false,
            },
            H::Local(x) => match env.lookup(*x, &self.ip.prog) {
                Some(LBind::Thunk(t, tenv)) => self.stmt_analysis_in(query, &t, &tenv, active, depth + 1),
                Some(LBind::Op(_)) => true,
                Some(LBind::Ir(_)) | None => false,
            },
            _ => false,
        }
    }

    fn stmt_analysis_fn_body(
        &self,
        query: StmtQuery,
        body: &hir::Expr,
        fenv: &LEnv,
        active: &mut Vec<AnalysisFrame>,
        depth: usize,
    ) -> bool {
        let key = AnalysisFrame::FnBody(std::sync::Arc::as_ptr(&body.kind) as usize, env_key(fenv));
        if active.contains(&key) {
            return false;
        }
        active.push(key);
        let res = self.stmt_analysis_in(query, body, fenv, active, depth + 1);
        active.pop();
        res
    }

    fn stmt_analysis_apply(
        &self,
        query: StmtQuery,
        op: OpRef,
        args: &[hir::Expr],
        env: &LEnv,
        active: &mut Vec<AnalysisFrame>,
        depth: usize,
    ) -> bool {
        match op {
            OpRef::Def(d) => {
                let Some((d, def, body)) = self.action_op_body(d) else {
                    return false;
                };
                if let StmtQuery::MayAssign { init: false } = query {
                    if args.is_empty() && !self.ip.prog.def_is_let(d) && !self.ip.is_action_level(d) {
                        return false;
                    }
                }
                let base = self.def_env(d, env);
                let Some((env2, op_keys)) = self.bind_analysis_params(&def.params, args, env, base) else {
                    return true;
                };
                let key = AnalysisFrame::Def(d, op_keys);
                if active.contains(&key) {
                    // Coinductive cycle: `d`'s body is already checked under
                    // the same operator bindings; only a recursive value
                    // argument that satisfies `query` (directly, as an
                    // assignment target, or via lazy function application) can
                    // introduce a hit later.
                    return def.params.iter().zip(args).any(|(p, a)| {
                        self.ip.prog.locals[p.idx()].arity == 0
                            && (self.stmt_analysis_in(query, a, env, active, depth + 1)
                                || matches!(query, StmtQuery::MayAssign { init } if self.expr_may_be_assign_target(a, env, init, depth + 1))
                                || self
                                    .lambda_of(a, env)
                                    .is_some_and(|(_, fb, fe)| self.stmt_analysis_fn_body(query, &fb, &fe, active, depth)))
                    });
                }
                active.push(key);
                let res = self.stmt_analysis_in(query, body, &env2, active, depth + 1);
                active.pop();
                res
            }
            OpRef::Const(c) => match self.ip.const_op_ref(c) {
                Some(r @ (OpRef::Def(_) | OpRef::Builtin(_))) => self.stmt_analysis_apply(query, r, args, env, active, depth),
                _ => false,
            },
            OpRef::Param(l) => match env.lookup(l, &self.ip.prog) {
                Some(LBind::Op(LOp::Ref(r))) => self.stmt_analysis_apply(query, r, args, env, active, depth),
                Some(LBind::Op(LOp::Lambda(params, body, lenv))) => {
                    let Some((env2, _)) = self.bind_analysis_params(&params, args, env, lenv) else {
                        return true;
                    };
                    self.stmt_analysis_in(query, &body, &env2, active, depth + 1)
                }
                _ => true,
            },
            OpRef::Builtin(b) => match b {
                B::Eq | B::In | B::SubsetEq => match query {
                    StmtQuery::MayAssign { init } => args.first().is_none_or(|lhs| lhs_may_target(self.ip, lhs, env, init)),
                    StmtQuery::MayBranch => false,
                },
                B::Unchanged => matches!(query, StmtQuery::MayAssign { init: false }),
                B::Compose => match query {
                    StmtQuery::MayAssign { init } => !init,
                    StmtQuery::MayBranch => true,
                },
                B::Implies => args.get(1).is_some_and(|c| self.stmt_analysis_in(query, c, env, active, depth)),
                _ => false,
            },
        }
    }

    /// Whether `e` can resolve to an assignment target (`x'` in `Next`, `x` in
    /// `Init`) through by-name thunks, `LET` wrappers, and 0-ary user
    /// definitions, without falsely flagging non-target 0-ary `LET` values such
    /// as `T == S \ {w}`.
    fn expr_may_be_assign_target(&self, e: &hir::Expr, env: &LEnv, init: bool, depth: usize) -> bool {
        if depth > MAX_STMT_ANALYSIS_DEPTH {
            return true;
        }
        match &*e.kind {
            H::Builtin { op: B::Prime, .. } => !init,
            H::Var(_) => init,
            H::Local(x) => match env.lookup(*x, &self.ip.prog) {
                Some(LBind::Thunk(t, tenv)) => self.expr_may_be_assign_target(&t, &tenv, init, depth + 1),
                _ => false,
            },
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => match self.op_body(*d) {
                Some((d, body)) => self.expr_may_be_assign_target(&body, &self.def_env(d, env), init, depth + 1),
                None => false,
            },
            H::Let { body, .. } => self.expr_may_be_assign_target(body, env, init, depth + 1),
            _ => false,
        }
    }

    /// The value of a constant boolean condition (`IF`/`CASE` guards with a
    /// constant value select their branch statically).
    pub(super) fn const_bool(&self, e: &hir::Expr, env: &LEnv) -> Option<bool> {
        match self.const_value(e, env)? {
            Value::Bool(b) => Some(b),
            _ => None,
        }
    }

    /// The arms of `CASE arms [] OTHER -> other` that can be selected,
    /// given the guards with a constant value: arms with a constant FALSE
    /// guard are dropped, and an arm with a constant TRUE guard ends the
    /// CASE (it becomes the OTHER arm).
    pub(super) fn live_case_arms<'e>(
        &self,
        arms: &'e [(hir::Expr, hir::Expr)],
        other: Option<&'e hir::Expr>,
        env: &LEnv,
    ) -> (Vec<&'e (hir::Expr, hir::Expr)>, Option<&'e hir::Expr>) {
        let mut live = Vec::new();
        for a in arms {
            match self.const_bool(&a.0, env) {
                Some(true) => return (live, Some(&a.1)),
                Some(false) => {}
                None => live.push(a),
            }
        }
        (live, other)
    }

    /// Maximum node visits across a single `const_value` probe (including
    /// nested `LBind::Thunk` probes) so shared `LET`/thunk DAGs stay strictly
    /// bounded before expression lowering runs.
    const CONST_PROBE_BUDGET: usize = 2_048;

    /// Value of `e` if it is a closed constant-level expression.
    pub(super) fn const_value(&self, e: &hir::Expr, env: &LEnv) -> Option<Value> {
        let mut budget = Self::CONST_PROBE_BUDGET;
        self.const_value_at(e, env, 0, &mut budget)
    }

    fn const_value_at(&self, e: &hir::Expr, env: &LEnv, depth: usize, budget: &mut usize) -> Option<Value> {
        let key = std::sync::Arc::as_ptr(&e.kind) as *const u8 as usize;
        if let Some((_, v)) = self.const_cache.borrow().get(&key) {
            return v.clone();
        }
        let mut consts = Vec::new();
        let mut shadowed_lets = Vec::new();
        let mut checked_lets = Vec::new();
        if !self.closed_const(e, env, &mut consts, &mut shadowed_lets, &mut checked_lets, depth, budget) {
            return None;
        }
        // Not if it may create strings: strings are ordered by creation, as
        // in TLC. (`Tail`, `SubSeq` and `\o` of sequences create
        // none.)
        if consts.is_empty() && !self.uses_env_locals(e, env) {
            // The value cannot depend on the environment: evaluate it once.
            let v = if self.strings.expr_in(e, &env.base) {
                None
            } else {
                self.ip.eval_pure_bounded(e, &env.base, tlx_eval::Interp::CONST_FOLD_EVAL_FUEL).ok()
            };
            // A constant set over the `-maxSetSize` bound is not folded into
            // the compiled model: TLC fails on a quantifier over such a set
            // (but streams `x' \in S`), and only the interpreter decides the
            // expression's own path.
            let v = v.filter(|v| !tlx_value::ops::over_set_bound(v));
            self.const_cache.borrow_mut().insert(key, (e.kind.clone(), v.clone()));
            return v;
        }
        let mut base = env.base.clone();
        for (l, v) in consts {
            let b =
                if tlx_eval::env::is_let_cache_key(l) { Binding::LetCache(tlx_eval::env::LetCell::with_value(v)) } else { Binding::Val(v) };
            base = base.bind(l, b);
        }
        if self.strings.expr_in(e, &base) {
            return None;
        }
        self.ip.eval_pure_bounded(e, &base, tlx_eval::Interp::CONST_FOLD_EVAL_FUEL).ok().filter(|v| !tlx_value::ops::over_set_bound(v))
    }

    /// Whether definition `d` (transitively) uses a nondeterministic or
    /// side-effecting builtin: its applications must be evaluated at run
    /// time, every time.
    pub(super) fn def_volatile(&self, d: hir::DefId) -> bool {
        let d = self.ip.redirect_def(d);
        // (A constant definition is evaluated once, even if it is volatile:
        // TLC caches its value at startup.)
        !self.ip.is_const_def(d) && self.ip.def_effectful(d)
    }

    /// Whether evaluating `e` may use a nondeterministic or side-effecting
    /// builtin (also through by-name arguments and operator parameters of `env`).
    pub(super) fn volatile_expr(&self, e: &hir::Expr, env: &LEnv) -> bool {
        if self.expr_volatile(e) {
            return true;
        }
        env.binds.iter().any(|(_, b)| match b {
            LBind::Thunk(t, _) => self.expr_volatile(t),
            LBind::Op(super::LOp::Ref(r)) => match r {
                OpRef::Def(d) => self.def_volatile(*d),
                OpRef::Const(c) => matches!(self.ip.const_op_ref(*c), Some(OpRef::Def(d)) if self.def_volatile(d)),
                OpRef::Builtin(b) => self.ip.is_effectful_builtin(*b),
                OpRef::Param(_) => true,
            },
            LBind::Op(super::LOp::Lambda(_, body, _)) => self.expr_volatile(body),
            LBind::Ir(_) => false,
        })
    }

    /// Whether evaluating `e` may create new strings (also through by-name
    /// arguments and operator lambdas captured in `env`): string creation
    /// order affects TLC's string order. Deduplicates shared captured
    /// environments so multi-parameter recursive inlining stays linear.
    pub(super) fn expr_makes_strings(&self, e: &hir::Expr, env: &LEnv) -> bool {
        use std::sync::Arc;
        if self.strings.expr_in(e, &env.base) {
            return true;
        }
        if env.binds.is_empty() {
            return false;
        }
        let mut seen_env = std::collections::HashSet::new();
        let mut seen_expr = std::collections::HashSet::new();
        let mut todo: Vec<&LEnv> = Vec::new();
        // `LEnv` is immutable and only copied as a whole `(binds, base)` pair,
        // so `Arc::as_ptr(&binds)` uniquely identifies the non-empty bindings
        // list and its accompanying `base`.
        if seen_env.insert(Arc::as_ptr(&env.binds) as usize) {
            todo.push(env);
        }
        while let Some(cur) = todo.pop() {
            for (_, b) in cur.binds.iter() {
                let (x, xenv) = match b {
                    LBind::Thunk(t, tenv) => (t, tenv),
                    LBind::Op(super::LOp::Lambda(_, body, lenv)) => (body, lenv),
                    _ => continue,
                };
                if seen_expr.insert((Arc::as_ptr(&x.kind) as usize, Arc::as_ptr(&xenv.binds) as usize))
                    && self.strings.expr_in(x, &xenv.base)
                {
                    return true;
                }
                if !xenv.binds.is_empty() && seen_env.insert(Arc::as_ptr(&xenv.binds) as usize) {
                    todo.push(xenv);
                }
            }
        }
        false
    }

    pub(super) fn expr_volatile(&self, e: &hir::Expr) -> bool {
        let here = match &*e.kind {
            H::Builtin { op, .. } => self.ip.is_effectful_builtin(*op),
            H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) => self.def_volatile(*d),
            H::Apply { op: OpRef::Const(c), .. } => matches!(self.ip.const_op_ref(*c), Some(OpRef::Def(d)) if self.def_volatile(d)),
            _ => false,
        };
        let mut found = here;
        if !found {
            tlx_sema::visit::children(e, &mut |c| found = found || self.expr_volatile(c));
        }
        found
    }

    /// `volatile_expr`, also inspecting `LET` definition bodies and their
    /// bound domains (which the generic visitor does not visit). Used where a
    /// transformation multiplies or removes an expression's evaluations.
    pub(super) fn hir_volatile(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        if depth > 8 {
            return true;
        }
        if self.volatile_expr(e, env) {
            return true;
        }
        let mut found = false;
        if let H::Let { defs, .. } = &*e.kind {
            for d in defs {
                match &self.ip.prog.defs[d.idx()].kind {
                    DefKind::Op(b) => found |= self.hir_volatile(b, env, depth + 1),
                    DefKind::Fn { bounds, body } => {
                        found |=
                            bounds.iter().any(|b| self.hir_volatile(&b.set, env, depth + 1)) || self.hir_volatile(body, env, depth + 1);
                    }
                    DefKind::Pending => return true,
                }
            }
        }
        // Ordinary expression children do not consume the expansion budget
        // (the interpreter's effect walk preserves it too); only LET
        // definition bodies and bound domains above do.
        if !found {
            tlx_sema::visit::children(e, &mut |c| found = found || self.hir_volatile(c, env, depth));
        }
        found
    }

    /// `expr_volatile`, not counting output (Print/PrintT, see
    /// `Builtin::is_output`): through definitions whose only effect is
    /// output (`seen`: the definitions already looked at).
    pub(super) fn expr_volatile_beyond_output(&self, e: &hir::Expr, seen: &mut std::collections::HashSet<hir::DefId>) -> bool {
        let def = |d: hir::DefId, seen: &mut std::collections::HashSet<hir::DefId>| {
            let d = self.ip.redirect_def(d);
            if !self.def_volatile(d) || !seen.insert(d) {
                return false;
            }
            let def = &self.ip.prog.defs[d.idx()];
            if let Some(b) = def.builtin {
                return self.ip.is_effectful_builtin(b) && !b.is_output();
            }
            match &def.kind {
                DefKind::Op(body) => self.expr_volatile_beyond_output(body, seen),
                DefKind::Fn { body, bounds } => {
                    self.expr_volatile_beyond_output(body, seen) || bounds.iter().any(|b| self.expr_volatile_beyond_output(&b.set, seen))
                }
                DefKind::Pending => true,
            }
        };
        let here = match &*e.kind {
            H::Builtin { op, .. } => self.ip.is_effectful_builtin(*op) && !op.is_output(),
            H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) => def(*d, seen),
            H::Apply { op: OpRef::Const(c), .. } => match self.ip.const_op_ref(*c) {
                Some(OpRef::Def(d)) => def(d, seen),
                _ => false,
            },
            _ => false,
        };
        let mut found = here;
        if !found {
            tlx_sema::visit::children(e, &mut |c| found = found || self.expr_volatile_beyond_output(c, seen));
        }
        found
    }

    /// Whether running the lowered statement tree `s` may evaluate a
    /// nondeterministic or side-effecting builtin other than output
    /// (Print/PrintT): a compiled run of an action that only prints can be
    /// redone by the interpreter if its output is held back until it
    /// succeeds (`Interp::hold_output`).
    pub fn stmt_volatile_beyond_output(&self, s: &crate::ir::Stmt) -> bool {
        let mut found = false;
        s.for_each_expr_deep(&mut |e| found = found || self.expression_summary(e).effects.beyond_output);
        found
    }

    /// Whether running the lowered statement tree `s` may evaluate a
    /// nondeterministic or side-effecting builtin (Print, TLCSet,
    /// RandomElement, ...), in an interpreter fallback or a boxed operation.
    /// Such a run must not be redone by the interpreter after a failure:
    /// its effects would be observed twice.
    pub fn stmt_volatile(&self, s: &crate::ir::Stmt) -> bool {
        let mut found = false;
        s.for_each_expr_deep(&mut |e| found = found || self.ir_volatile(e));
        found
    }

    /// `stmt_volatile` for an expression.
    pub fn ir_volatile(&self, e: &Expr) -> bool {
        self.expression_summary(e).effects.volatile
    }

    /// Effects local to a node; calls and children are summarized centrally.
    pub(super) fn local_volatile(&self, e: &Expr, output_ok: bool) -> bool {
        use crate::ir::{Deferred, ExprKind as K};
        let hir_volatile = |x: &hir::Expr| match output_ok {
            false => self.expr_volatile(x),
            true => self.expr_volatile_beyond_output(x, &mut std::collections::HashSet::new()),
        };
        match &*e.kind {
            K::Interp { expr, deferred, .. } => {
                hir_volatile(expr)
                    || deferred.iter().any(|d| match d {
                        Deferred::Thunk(_, x) | Deferred::Once(_, x) | Deferred::Lambda(_, _, x) => hir_volatile(x),
                        Deferred::OpRef(_, OpRef::Def(d)) => match output_ok {
                            false => self.def_volatile(*d),
                            true => self.expr_volatile_beyond_output(
                                &hir::Expr::new(H::OpArg(OpRef::Def(*d)), expr.span),
                                &mut std::collections::HashSet::new(),
                            ),
                        },
                        Deferred::OpRef(..) => false,
                    })
            }
            K::ValOp { op, .. } => self.ip.is_effectful_builtin(*op) && !(output_ok && op.is_output()),
            _ => false,
        }
    }

    /// Whether `e` reads a local bound in the environment (rather than
    /// inside `e`).
    fn uses_env_locals(&self, e: &hir::Expr, env: &LEnv) -> bool {
        self.uses_env_locals_at(e, env, 0, &mut Vec::new())
    }

    /// `uses_env_locals`, also through the LET definitions `e` applies
    /// (their bodies see the environment of the LET).
    fn uses_env_locals_at(&self, e: &hir::Expr, env: &LEnv, depth: usize, clean_lets: &mut Vec<hir::DefId>) -> bool {
        let here = match &*e.kind {
            H::Local(l) | H::Apply { op: OpRef::Param(l), .. } | H::OpArg(OpRef::Param(l)) => {
                env.base.lookup(*l).is_some() || env.binds.iter().any(|(x, _)| x == l)
            }
            H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) if self.ip.prog.def_is_let(self.ip.redirect_def(*d)) => {
                let d = self.ip.redirect_def(*d);
                if clean_lets.contains(&d) {
                    false
                } else {
                    let uses = depth >= 4
                        || match &self.ip.prog.defs[d.idx()].kind {
                            DefKind::Op(b) => self.uses_env_locals_at(b, env, depth + 1, clean_lets),
                            _ => true,
                        };
                    if !uses {
                        clean_lets.push(d);
                    }
                    uses
                }
            }
            _ => false,
        };
        let mut found = here;
        if !found {
            tlx_sema::visit::children(e, &mut |c| {
                if !found {
                    found = self.uses_env_locals_at(c, env, depth, clean_lets);
                }
            });
        }
        found
    }

    /// Closed (no IR-bound locals, except constant ones, collected in
    /// `consts`) and constant-level (no state access): can be evaluated
    /// once, now, by the interpreter.
    #[allow(clippy::too_many_arguments)]
    fn closed_const(
        &self,
        e: &hir::Expr,
        env: &LEnv,
        consts: &mut Vec<(LocalId, Value)>,
        shadowed_lets: &mut Vec<hir::DefId>,
        checked_lets: &mut Vec<hir::DefId>,
        depth: usize,
        budget: &mut usize,
    ) -> bool {
        const CLOSED_CONST_DEPTH: usize = 16;
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let here = match &*e.kind {
            H::Var(_) | H::At => false,
            // LET definitions introduced inside `e` shadow any outer cached
            // `let_cache_key` for the same `DefId` (e.g. across recursive
            // unrolling of a `LET RECURSIVE` operator).
            H::Let { defs, body } => {
                let prev = shadowed_lets.len();
                shadowed_lets.extend_from_slice(defs);
                let mut inner_checked = Vec::new();
                let ok = self.closed_const(body, env, consts, shadowed_lets, &mut inner_checked, depth, budget);
                shadowed_lets.truncate(prev);
                return ok;
            }
            H::Builtin { op: B::Prime | B::Unchanged | B::Enabled, .. } => false,
            H::Builtin { op, .. } if self.ip.is_effectful_builtin(*op) => false,
            // Locals bound inside `e` are not in `env`; locals of the action
            // instance are constants; IR-bound, by-name and operator locals are not.
            H::Local(l) => match env.binds.iter().rev().find(|(x, _)| x == l) {
                // IR-bound locals with a constant value / constant by-name
                // arguments.
                Some((_, b)) => {
                    if consts.iter().any(|(x, _)| x == l) {
                        return true;
                    }
                    let v = match b {
                        LBind::Ir(x) => super::typed::const_of(x),
                        LBind::Thunk(te, tenv) if depth < CLOSED_CONST_DEPTH => self.const_value_at(te, tenv, depth + 1, budget),
                        _ => None,
                    };
                    match v {
                        Some(v) => {
                            consts.push((*l, v));
                            true
                        }
                        None => false,
                    }
                }
                None => !matches!(env.base.lookup(*l), Some(Binding::Thunk(_) | Binding::Name(..) | Binding::Op(_))),
            },
            H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) => {
                let d = self.ip.redirect_def(*d);
                if self.ip.prog.def_is_let(d) {
                    if !self.primed
                        && !shadowed_lets.contains(&d)
                        && matches!(&*e.kind, H::Apply { args, .. } if args.is_empty())
                        && self.ip.is_let_cacheable(d)
                    {
                        let k = tlx_eval::env::let_cache_key(d);
                        if let Some(LBind::Ir(x)) = env.lookup(k, &self.ip.prog) {
                            if consts.iter().any(|(id, _)| *id == k) {
                                return true;
                            }
                            return match super::typed::const_of(&x) {
                                Some(v) => {
                                    consts.push((k, v));
                                    true
                                }
                                None => false,
                            };
                        }
                    }
                    // A LET definition: constant if its body is. Reuse the
                    // verdict within the same `(env, shadowed_lets)` scope so
                    // shared LET DAGs stay linear instead of expanding `k^D`.
                    if checked_lets.contains(&d) {
                        true
                    } else {
                        let ok = depth < CLOSED_CONST_DEPTH
                            && (self.ip.is_pure_def(d) || self.ip.is_let_cacheable(d))
                            && match &self.ip.prog.defs[d.idx()].kind {
                                DefKind::Op(b) => self.closed_const(b, env, consts, shadowed_lets, checked_lets, depth + 1, budget),
                                _ => false,
                            };
                        if ok {
                            checked_lets.push(d);
                        }
                        ok
                    }
                } else {
                    // (A constant definition is evaluated once.)
                    self.ip.is_const_def(d) || self.ip.is_pure_def(d) && !self.def_volatile(d)
                }
            }
            H::Apply { op: OpRef::Param(_), .. } | H::OpArg(OpRef::Param(_)) => false,
            H::Apply { op: OpRef::Const(c), .. } => self.ip.const_op_ref(*c).is_none_or(|r| match r {
                OpRef::Def(d) => self.ip.is_pure_def(d) && !self.def_volatile(d),
                _ => true,
            }),
            H::BoxAction { .. } | H::AngleAction { .. } | H::Fairness { .. } => false,
            _ => true,
        };
        if !here {
            return false;
        }
        let mut ok = true;
        tlx_sema::visit::children(e, &mut |c| {
            if ok {
                ok = self.closed_const(c, env, consts, shadowed_lets, checked_lets, depth, budget);
            }
        });
        ok
    }

    /// Parameters, body and base environment of an inlinable definition
    /// (and the definition itself, after redirection).
    pub(super) fn def_target(&self, d: hir::DefId, env: &LEnv) -> Option<(Vec<LocalId>, hir::Expr, LEnv, Option<hir::DefId>)> {
        let d = self.ip.redirect_def(d);
        let def = &self.ip.prog.defs[d.idx()];
        if def.builtin.is_some() || self.ip.has_def_value(d) {
            return None;
        }
        let DefKind::Op(body) = &def.kind else { return None };
        Some((def.params.clone(), body.clone(), self.def_env(d, env), Some(d)))
    }

    /// Resolve an operator reference (`Def`, `.cfg`-substituted `Const`, or
    /// operator `Param` bound to a `Def`/`Const` ref) to its target `DefId`.
    pub(super) fn resolve_peel_def(&self, op: OpRef, env: &LEnv) -> Option<hir::DefId> {
        match op {
            OpRef::Def(d) => Some(d),
            OpRef::Const(c) => match self.ip.const_op_ref(c)? {
                OpRef::Def(d) => Some(d),
                _ => None,
            },
            OpRef::Param(p) => match env.lookup(p, &self.ip.prog)? {
                LBind::Op(LOp::Ref(OpRef::Def(d))) => Some(d),
                LBind::Op(LOp::Ref(OpRef::Const(c))) => match self.ip.const_op_ref(c)? {
                    OpRef::Def(d) => Some(d),
                    _ => None,
                },
                _ => None,
            },
            OpRef::Builtin(_) => None,
        }
    }

    /// Resolve references to zero-arity operators and LET/call-by-name
    /// bindings to the expression they stand for.
    /// Whether `e` is (behind definitions / by-name arguments) a value
    /// constructor that `expr_into` can build in a given encoding.
    pub(super) fn constructs(&self, e: &hir::Expr, env: &LEnv) -> bool {
        use super::construct::is_constructor;
        if is_constructor(e) || self.peel(e, env).is_some_and(|(p, _)| is_constructor(&p)) {
            return true;
        }
        // An operator call whose body is a constructor (e.g. a record).
        match &*e.kind {
            H::Apply { op, args } if !args.is_empty() => {
                self.resolve_peel_def(*op, env).and_then(|d| self.def_target(d, env)).is_some_and(|(_, body, base, _)| {
                    is_constructor(&body) || self.peel(&body, &base).is_some_and(|(p, _)| is_constructor(&p))
                })
            }
            _ => false,
        }
    }

    /// `constructs`, also through up to `depth` operator calls and LETs
    /// (`WriteToFile(f, o, d) == LET ... IN MkArray(n, g)`).
    pub(super) fn builds(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        if self.constructs(e, env) {
            return true;
        }
        if depth == 0 {
            return false;
        }
        match &*e.kind {
            H::Let { body, .. } => self.builds(body, env, depth - 1),
            H::Apply { op, args } if !args.is_empty() => {
                // (The arguments are not bound: only the body's form matters.)
                self.resolve_peel_def(*op, env)
                    .and_then(|d| self.def_target(d, env))
                    .is_some_and(|(_, body, base, _)| self.builds(&body, &base, depth - 1))
            }
            _ => false,
        }
    }

    /// `peel`, also through applications of operators whose body is a
    /// value constructor (parameters bound by name).
    pub(super) fn peel_call(&self, e: &hir::Expr, env: &LEnv) -> Option<(hir::Expr, LEnv)> {
        let (mut e, mut env) = self.peel(e, env)?;
        for _ in 0..8 {
            let H::Apply { op, args } = &*e.kind else { break };
            if args.is_empty() {
                break;
            }
            let Some(d) = self.resolve_peel_def(*op, &env) else { break };
            let (params, body, base, def) = self.def_target(d, &env)?;
            if params.len() != args.len()
                || params.iter().any(|p| self.ip.prog.locals[p.idx()].arity > 0)
                || def.is_some_and(|d| self.inline_stack.contains(&d))
            {
                return None;
            }
            // Arguments evaluated eagerly: no component may be
            // selected without evaluating the others.
            if !self.defers_arg_errors(def) {
                return None;
            }
            let mut env2 = base;
            for (p, a) in params.iter().zip(args) {
                env2 = env2.bind(*p, LBind::Thunk(a.clone(), env.clone()));
            }
            (e, env) = self.peel(&body, &env2)?;
        }
        Some((e, env))
    }

    pub(super) fn peel(&self, e: &hir::Expr, env: &LEnv) -> Option<(hir::Expr, LEnv)> {
        self.peel_in(e, env, self.primed)
    }

    /// `peel` under an explicit `primed` context (never reading an unprimed
    /// `let_temps` cache when `primed` is true).
    pub(super) fn peel_in(&self, e: &hir::Expr, env: &LEnv, primed: bool) -> Option<(hir::Expr, LEnv)> {
        let (mut e, mut env) = (e.clone(), env.clone());
        for _ in 0..16 {
            match &*e.kind {
                H::Apply { op, args } if args.is_empty() => {
                    let Some(d) = self.resolve_peel_def(*op, &env) else {
                        return Some((e, env));
                    };
                    // A LET definition computed once at its LET (see
                    // `let_temps`): not re-evaluated where it is used.
                    if !primed && matches!(env.lookup(tlx_eval::env::let_cache_key(d), &self.ip.prog), Some(LBind::Ir(_))) {
                        return Some((e, env));
                    }
                    let (params, body, base, def) = self.def_target(d, &env)?;
                    if !params.is_empty() || def.is_some_and(|d| self.inline_stack.contains(&d)) {
                        return None;
                    }
                    (e, env) = (body, base);
                }
                H::Const(c) => {
                    let Some(d) = self.ip.const_def(*c) else {
                        return Some((e, env));
                    };
                    let rd = self.ip.redirect_def(d);
                    if !self.ip.is_const_def(rd) || self.ip.def_effectful(rd) {
                        return Some((e, env));
                    }
                    let Some((params, body, base, def)) = self.def_target(d, &env) else {
                        return Some((e, env));
                    };
                    if !params.is_empty() || def.is_some_and(|d| self.inline_stack.contains(&d)) {
                        return None;
                    }
                    (e, env) = (body, base);
                }
                H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                    Some(LBind::Thunk(x, xenv)) => (e, env) = (x, xenv),
                    _ => return Some((e, env)),
                },
                _ => return Some((e, env)),
            }
        }
        None
    }

    /// Whether `e` syntactically produces a compound (non-`Int`, non-`Bool`)
    /// value, so recursive function unrolling can skip a speculative `Ty::Int`
    /// probe.
    pub(super) fn expr_clearly_non_scalar(&self, e: &hir::Expr) -> bool {
        match &*e.kind {
            H::SetEnum(_)
            | H::SetFilter { .. }
            | H::SetMap { .. }
            | H::Tuple(_)
            | H::Record(_)
            | H::FnConstruct { .. }
            | H::Except { .. } => true,
            H::Builtin { op, .. } if !self.ip.is_builtin_overridden(*op) => matches!(
                op,
                B::Cup
                    | B::Cap
                    | B::SetMinus
                    | B::Union
                    | B::Subset
                    | B::Times
                    | B::DotDot
                    | B::Domain
                    | B::Append
                    | B::Concat
                    | B::SubSeq
                    | B::Tail
                    | B::SelectSeq
                    | B::ColonGt
                    | B::AtAt
            ),
            H::Let { body, .. } => self.expr_clearly_non_scalar(body),
            H::If { then, els, .. } => self.expr_clearly_non_scalar(then) || self.expr_clearly_non_scalar(els),
            H::Case { arms, other } => {
                arms.iter().any(|(_, v)| self.expr_clearly_non_scalar(v)) || other.as_ref().is_some_and(|o| self.expr_clearly_non_scalar(o))
            }
            _ => false,
        }
    }
}

/// Whether the left side of `=`/`\in`/`\subseteq` may denote a variable to
/// assign (primed in Next, unprimed in Init).
fn lhs_may_target(ip: &Interp, l: &hir::Expr, env: &LEnv, init: bool) -> bool {
    lhs_may_target_with_params(ip, l, env, init, &[])
}

fn lhs_may_target_with_params(ip: &Interp, l: &hir::Expr, env: &LEnv, init: bool, action_params: &[LocalId]) -> bool {
    match &*l.kind {
        H::Builtin { op: B::Prime, .. } => !init,
        H::Var(_) => init,
        // A by-name parameter targets what its argument does; quantified
        // variables (unbound during this analysis) are values.
        H::Local(x) => {
            if action_params.contains(x) {
                return true;
            }
            match env.lookup(*x, &ip.prog) {
                Some(LBind::Thunk(t, tenv)) => lhs_may_target_with_params(ip, &t, &tenv, init, action_params),
                _ => false,
            }
        }
        H::Apply { args, .. } => args.is_empty(),
        H::Let { body, .. } => lhs_may_target_with_params(ip, body, env, init, action_params),
        _ => false,
    }
}

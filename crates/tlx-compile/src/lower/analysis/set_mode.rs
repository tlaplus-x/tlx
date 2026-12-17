//! Syntactic set-mode demand analysis (`Exact < ActionIter < SetExt`) for
//! `LET` bindings (`let_temps` / `let_temps_stmt`) and operator parameters
//! (`operator_param_ext` / `call_param_set_modes`) across expression and
//! action-statement contexts.

use tlx_eval::env::Env;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefKind, ExprKind as H, LocalId, OpRef, QuantKind};

use super::super::expr::SetMode;
use super::super::{temp_ref, LBind, LEnv, Lowerer, St};
use super::lhs_may_target_with_params;
use crate::ir::{Expr, ExprKind, Temp};

/// Target of a syntactic set-mode demand check.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExtTarget {
    Local(LocalId),
    LetDef(hir::DefId),
}

/// Evaluation context for syntactic set-mode demand analysis.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DemandCtx {
    /// Expression position evaluated under `SetMode`.
    Expr(SetMode),
    /// Action statement position (`Lowerer::go`), where `\E` bounds and
    /// unassigned `v' \in S` observe `ActionIter`, assignments observe
    /// `Exact`, and guards/tests observe expressions.
    Stmt,
}

/// Demand placed on an operator parameter or `LET` binding across a body.
/// Ordered `Stmt < Expr(Exact) < Expr(ActionIter) < Expr(SetExt)`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ParamDemand {
    /// Used in statement position (or as a potential assignment LHS or lazy
    /// function applied as a statement), so caller arguments must be analyzed
    /// in statement position.
    Stmt,
    /// Used only in expression positions with strictest required `SetMode`.
    Expr(SetMode),
}

impl ParamDemand {
    const TOP: Self = Self::Expr(SetMode::SetExt);

    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Stmt, _) | (_, Self::Stmt) => Self::Stmt,
            (Self::Expr(a), Self::Expr(b)) => Self::Expr(meet_set_mode(a, b)),
        }
    }

    fn as_set_mode(self) -> SetMode {
        match self {
            Self::Stmt => SetMode::Exact,
            Self::Expr(m) => m,
        }
    }
}

fn mode_rank(m: SetMode) -> u8 {
    match m {
        SetMode::Exact => 0,
        SetMode::ActionIter => 1,
        SetMode::SetExt => 2,
    }
}

fn meet_set_mode(a: SetMode, b: SetMode) -> SetMode {
    if mode_rank(a) <= mode_rank(b) {
        a
    } else {
        b
    }
}

fn demand_ctx_covers(have: DemandCtx, want: DemandCtx) -> bool {
    match (have, want) {
        (DemandCtx::Stmt, DemandCtx::Stmt) => true,
        (DemandCtx::Expr(a), DemandCtx::Expr(b)) => mode_rank(a) <= mode_rank(b),
        _ => false,
    }
}

fn sibling_demand_ctx(in_stmt_ctx: bool, mode: SetMode) -> DemandCtx {
    if in_stmt_ctx && mode == SetMode::Exact {
        DemandCtx::Stmt
    } else {
        DemandCtx::Expr(mode)
    }
}

/// Coinductive context for the operator currently being analyzed by
/// [`Lowerer::operator_param_modes_at`].
#[derive(Clone, Copy)]
struct DemandSelf<'a> {
    def: hir::DefId,
    ctx: DemandCtx,
    param_demands: &'a [ParamDemand],
}

/// Shared read-only context carried through one demand walk.
#[derive(Clone, Copy)]
struct DemandQuery<'a> {
    target: ExtTarget,
    env: &'a LEnv,
    self_ctx: Option<DemandSelf<'a>>,
    action_params: &'a [LocalId],
    st: &'a St,
    in_stmt_ctx: bool,
    depth: usize,
}

impl<'a> DemandQuery<'a> {
    fn in_stmt(self, action_params: &'a [LocalId], st: &'a St) -> Self {
        Self { action_params, st, in_stmt_ctx: true, ..self }
    }
}

/// Extend `outer` captured action parameters with `inner` parameters without
/// allocating when either slice is empty.
fn with_extended_params<R>(outer: &[LocalId], inner: &[LocalId], f: impl FnOnce(&[LocalId]) -> R) -> R {
    if inner.is_empty() {
        f(outer)
    } else if outer.is_empty() {
        f(inner)
    } else {
        let mut merged = Vec::with_capacity(outer.len() + inner.len());
        merged.extend_from_slice(outer);
        merged.extend_from_slice(inner);
        f(&merged)
    }
}

/// Traversal budget for nested `LET` / cross-operator set-mode demand analysis.
const SET_MODE_DEPTH: usize = 8;

impl Lowerer<'_> {
    /// LET definitions that are used more than once and whose value cannot
    /// depend on the next state, computed once at the LET: the extended
    /// environment and the temp bindings (in order). When `expr_mode` is
    /// `Some(mode)` (pure expression position, never an action statement),
    /// each cached 0-arity LET is lowered under the loosest `SetMode` allowed
    /// by all of its syntactic uses (`Exact < ActionIter < SetExt`).
    pub(in crate::lower) fn let_temps(
        &mut self,
        defs: &[hir::DefId],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        expr_mode: Option<SetMode>,
    ) -> (LEnv, Vec<(Temp, Expr)>) {
        self.let_temps_in(defs, body, env, st, expr_mode.map(DemandCtx::Expr))
    }

    /// Statement-position counterpart to [`Self::let_temps`] (`go`, `H::Let`),
    /// propagating `SetMode::ActionIter` / `SetMode::SetExt` across action
    /// quantifiers, unassigned `\in` bounds, guards, and helper calls while
    /// keeping value-escaping / assignment uses in `SetMode::Exact`.
    pub(in crate::lower) fn let_temps_stmt(
        &mut self,
        defs: &[hir::DefId],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> (LEnv, Vec<(Temp, Expr)>) {
        self.let_temps_in(defs, body, env, st, Some(DemandCtx::Stmt))
    }

    fn let_temps_in(
        &mut self,
        defs: &[hir::DefId],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        ctx: Option<DemandCtx>,
    ) -> (LEnv, Vec<(Temp, Expr)>) {
        let mut env2 = env.clone();
        let mut lets = Vec::new();
        if self.primed {
            return (env2, lets);
        }
        let let_modes = ctx.map(|c| {
            let q = DemandQuery {
                target: ExtTarget::Local(LocalId(0)),
                env,
                self_ctx: None,
                action_params: &[],
                st,
                in_stmt_ctx: c == DemandCtx::Stmt,
                depth: SET_MODE_DEPTH,
            };
            self.let_set_modes(defs, body, c, q)
        });
        for (idx, d) in defs.iter().enumerate() {
            if !self.ip.is_let_cacheable(*d) {
                continue;
            }
            let mut uses = tlx_sema::visit::zero_ary_def_uses(&self.ip.prog, body, *d);
            for o in defs {
                uses += tlx_sema::visit::zero_ary_def_uses_in_def(&self.ip.prog, *o, *d);
            }
            if uses < 2 {
                continue;
            }
            let hir::DefKind::Op(b) = &self.ip.prog.defs[d.idx()].kind else { continue };
            let b = b.clone();
            if self.is_const_table_spine(&b, &env2, st) && !self.hir_volatile(&b, &env2, 0) && self.let_def_all_projected(*d, defs, body) {
                continue;
            }
            let mode = let_modes.as_ref().map_or(SetMode::Exact, |ms| ms[idx]);
            let v = self.expr_with_mode(&b, &env2, st, mode);
            if self.expr_unwind {
                return (env2, lets);
            }
            if matches!(&*v.kind, ExprKind::Const(_) | ExprKind::ConstWords(_)) {
                env2 = env2.bind(tlx_eval::env::let_cache_key(*d), LBind::Ir(v));
                continue;
            }
            let t = self.temp(v.ty);
            self.note_temp(t, &v);
            env2 = env2.bind(tlx_eval::env::let_cache_key(*d), LBind::Ir(temp_ref(v.ty, t)));
            lets.push((t, v));
        }
        (env2, lets)
    }

    /// For a state-level operator `d(params) == body` whose return value is
    /// observed under `ret_mode`, report for each parameter whether every
    /// syntactic reference to it sits in a pure `SetMode::SetExt` position
    /// (coinductively across recursive self-calls).
    pub(in crate::lower) fn operator_param_ext(
        &self,
        d: hir::DefId,
        params: &[LocalId],
        body: &hir::Expr,
        ret_mode: SetMode,
        st: &St,
    ) -> Vec<bool> {
        let env = LEnv::new(Env::default());
        let q = DemandQuery {
            target: ExtTarget::Local(LocalId(0)),
            env: &env,
            self_ctx: None,
            action_params: &[],
            st,
            in_stmt_ctx: false,
            depth: SET_MODE_DEPTH,
        };
        self.operator_param_modes_at(d, params, body, DemandCtx::Expr(ret_mode), q)
            .into_iter()
            .map(|m| m == ParamDemand::Expr(SetMode::SetExt))
            .collect()
    }

    /// Per-parameter `SetMode` demands for an operator body being bound at a
    /// call site (`bind_inline_params` with `in_stmt = false`, or
    /// `bind_params_for_body` with `in_stmt = true`).
    pub(in crate::lower) fn call_param_set_modes(
        &self,
        params: &[LocalId],
        body: &hir::Expr,
        in_stmt: bool,
        env: &LEnv,
        st: &St,
    ) -> Vec<SetMode> {
        let action_params = if in_stmt { params } else { &[] };
        params
            .iter()
            .map(|p| {
                if self.ip.prog.locals[p.idx()].arity != 0 || super::super::expr::local_uses(&self.ip.prog, body, *p) == 0 {
                    return SetMode::Exact;
                }
                let q = DemandQuery {
                    target: ExtTarget::Local(*p),
                    env,
                    self_ctx: None,
                    action_params,
                    st,
                    in_stmt_ctx: in_stmt,
                    depth: SET_MODE_DEPTH,
                };
                let d = if in_stmt { self.demand_stmt(body, q) } else { self.demand_expr(body, SetMode::Exact, q) };
                d.as_set_mode()
            })
            .collect()
    }

    fn operator_param_modes_at(
        &self,
        d: hir::DefId,
        params: &[LocalId],
        body: &hir::Expr,
        ctx: DemandCtx,
        base_q: DemandQuery<'_>,
    ) -> Vec<ParamDemand> {
        let mut demands: Vec<ParamDemand> = params
            .iter()
            .map(|p| {
                if self.ip.prog.locals[p.idx()].arity == 0 && super::super::expr::local_uses(&self.ip.prog, body, *p) > 0 {
                    ParamDemand::TOP
                } else {
                    ParamDemand::Expr(SetMode::Exact)
                }
            })
            .collect();
        if !demands.iter().any(|&m| m != ParamDemand::Expr(SetMode::Exact)) {
            return demands;
        }
        let inner_params = if ctx == DemandCtx::Stmt { params } else { &[] };
        with_extended_params(base_q.action_params, inner_params, |action_params| {
            loop {
                let mut changed = false;
                let snapshot = demands.clone();
                let self_ctx = Some(DemandSelf { def: d, ctx, param_demands: &snapshot });
                for (i, p) in params.iter().enumerate() {
                    let q = DemandQuery {
                        target: ExtTarget::Local(*p),
                        self_ctx,
                        action_params,
                        in_stmt_ctx: ctx == DemandCtx::Stmt,
                        ..base_q
                    };
                    let next = match ctx {
                        DemandCtx::Stmt => self.demand_stmt(body, q),
                        DemandCtx::Expr(m) => self.demand_expr(body, m, q),
                    };
                    let updated = demands[i].meet(next);
                    if updated != demands[i] {
                        demands[i] = updated;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            demands
        })
    }

    /// For `LET defs IN body` evaluated under `body_ctx`, compute the loosest
    /// safe `SetMode` (`Exact < ActionIter < SetExt`) for each 0-arity `Op` in
    /// `defs` across `body` and sibling `defs`.
    fn let_set_modes(&self, defs: &[hir::DefId], body: &hir::Expr, body_ctx: DemandCtx, base_q: DemandQuery<'_>) -> Vec<SetMode> {
        let in_stmt_ctx = base_q.in_stmt_ctx || body_ctx == DemandCtx::Stmt;
        let mut modes: Vec<SetMode> = defs
            .iter()
            .map(|d| {
                let def = &self.ip.prog.defs[d.idx()];
                if def.builtin.is_none() && def.params.is_empty() && matches!(def.kind, DefKind::Op(_)) {
                    SetMode::SetExt
                } else {
                    SetMode::Exact
                }
            })
            .collect();
        if !modes.iter().any(|&m| m != SetMode::Exact) {
            return modes;
        }
        loop {
            let mut changed = false;
            for (i, d) in defs.iter().enumerate() {
                if modes[i] == SetMode::Exact {
                    continue;
                }
                let q = DemandQuery { target: ExtTarget::LetDef(self.ip.redirect_def(*d)), in_stmt_ctx, ..base_q };
                let mut m = match body_ctx {
                    DemandCtx::Stmt => self.demand_stmt(body, q),
                    DemandCtx::Expr(em) => self.demand_expr(body, em, q),
                }
                .as_set_mode();
                for (j, o) in defs.iter().enumerate() {
                    if m == SetMode::Exact {
                        break;
                    }
                    let sibling_ctx = sibling_demand_ctx(in_stmt_ctx, modes[j]);
                    m = meet_set_mode(m, self.def_demand(*o, sibling_ctx, q).as_set_mode());
                }
                let updated = meet_set_mode(modes[i], m);
                if updated != modes[i] {
                    modes[i] = updated;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        modes
    }

    fn def_demand(&self, def_id: hir::DefId, ctx: DemandCtx, q: DemandQuery<'_>) -> ParamDemand {
        let def = &self.ip.prog.defs[def_id.idx()];
        match &def.kind {
            DefKind::Op(b) => match ctx {
                DemandCtx::Stmt => with_extended_params(q.action_params, &def.params, |ap| self.demand_stmt(b, q.in_stmt(ap, q.st))),
                DemandCtx::Expr(m) => self.demand_expr(b, m, q),
            },
            DefKind::Fn { bounds, body } => {
                let bmode = bounds.iter().fold(ParamDemand::TOP, |acc, b| acc.meet(self.demand_expr(&b.set, SetMode::Exact, q)));
                let body_mode = if q.in_stmt_ctx {
                    self.demand_stmt(body, q.in_stmt(q.action_params, q.st))
                } else {
                    self.demand_expr(body, SetMode::Exact, q)
                };
                bmode.meet(body_mode)
            }
            DefKind::Pending => ParamDemand::Expr(SetMode::Exact),
        }
    }

    /// Propagate demand through a nested `LET defs IN body` in `body_ctx`,
    /// preserving captured action parameters and selecting statement context
    /// for `Exact` sibling definitions whenever enclosed in an action.
    fn demand_let(&self, defs: &[hir::DefId], body: &hir::Expr, body_ctx: DemandCtx, q: DemandQuery<'_>) -> ParamDemand {
        let dmodes = if q.depth > 0 {
            let sub_q = DemandQuery { depth: q.depth - 1, ..q };
            self.let_set_modes(defs, body, body_ctx, sub_q)
        } else {
            vec![SetMode::Exact; defs.len()]
        };
        let in_stmt_ctx = q.in_stmt_ctx || body_ctx == DemandCtx::Stmt;
        let mut acc = match body_ctx {
            DemandCtx::Stmt => self.demand_stmt(body, q),
            DemandCtx::Expr(em) => self.demand_expr(body, em, q),
        };
        for (d, &dm) in defs.iter().zip(&dmodes) {
            acc = acc.meet(self.def_demand(*d, sibling_demand_ctx(in_stmt_ctx, dm), q));
        }
        acc
    }

    /// Resolve per-argument demands for a call `callee(args)` in `callee_ctx`.
    fn callee_param_demands(&self, callee: hir::DefId, argc: usize, callee_ctx: DemandCtx, q: DemandQuery<'_>) -> Option<Vec<ParamDemand>> {
        if let Some(sc) = q.self_ctx {
            if sc.def == callee && sc.param_demands.len() == argc && demand_ctx_covers(sc.ctx, callee_ctx) {
                return Some(sc.param_demands.to_vec());
            }
        }
        if let DemandCtx::Expr(call_mode) = callee_ctx {
            let prog_mode = if call_mode == SetMode::SetExt { SetMode::SetExt } else { SetMode::Exact };
            let assigned = if q.st.init || self.primed { q.st.assigned.as_slice() } else { &[] };
            if let Some(ext) = self.calls.progress_param_ext(callee, self.primed, q.st.init, assigned, prog_mode) {
                if ext.len() == argc {
                    return Some(
                        ext.iter().map(|&is_ext| ParamDemand::Expr(if is_ext { SetMode::SetExt } else { SetMode::Exact })).collect(),
                    );
                }
            }
        }
        if q.depth == 0 || argc == 0 {
            return None;
        }
        if matches!(callee_ctx, DemandCtx::Expr(_)) && self.ip.is_action_level(callee) {
            return None;
        }
        let def = &self.ip.prog.defs[callee.idx()];
        if def.builtin.is_some()
            || self.ip.has_def_value(callee)
            || def.params.len() != argc
            || def.params.iter().any(|p| self.ip.prog.locals[p.idx()].arity != 0)
        {
            return None;
        }
        let DefKind::Op(cbody) = &def.kind else { return None };
        let base = self.def_env(callee, q.env);
        let base_action_params = if self.ip.prog.def_is_let(callee) { q.action_params } else { &[] };
        let sub_q = DemandQuery { env: &base, self_ctx: None, action_params: base_action_params, depth: q.depth - 1, ..q };
        Some(self.operator_param_modes_at(callee, &def.params, cbody, callee_ctx, sub_q))
    }

    /// Conservative syntactic demand placed on `q.target` by expression `e`
    /// evaluated under `cur_mode`.
    fn demand_expr(&self, e: &hir::Expr, cur_mode: SetMode, q: DemandQuery<'_>) -> ParamDemand {
        match &*e.kind {
            H::Local(l) => {
                if q.target == ExtTarget::Local(*l) {
                    ParamDemand::Expr(cur_mode)
                } else {
                    ParamDemand::TOP
                }
            }
            H::OpArg(OpRef::Param(l)) => {
                if q.target == ExtTarget::Local(*l) {
                    ParamDemand::Expr(SetMode::Exact)
                } else {
                    ParamDemand::TOP
                }
            }
            H::OpArg(OpRef::Def(d)) => {
                if q.target == ExtTarget::LetDef(self.ip.redirect_def(*d)) {
                    ParamDemand::Expr(SetMode::Exact)
                } else {
                    ParamDemand::TOP
                }
            }
            H::Apply { op, args } => self.demand_expr_apply(*op, args, cur_mode, q),
            H::Builtin { op, args } => self.demand_expr_builtin(*op, args, e, cur_mode, q),
            H::Quant { bounds, body, .. } => bounds
                .iter()
                .fold(ParamDemand::TOP, |acc, b| acc.meet(self.demand_expr(&b.set, SetMode::SetExt, q)))
                .meet(self.demand_expr(body, SetMode::Exact, q)),
            H::SetMap { expr, bounds } => bounds
                .iter()
                .fold(ParamDemand::TOP, |acc, b| acc.meet(self.demand_expr(&b.set, SetMode::ActionIter, q)))
                .meet(self.demand_expr(expr, SetMode::Exact, q)),
            H::Choose { set, body, .. } => set
                .as_ref()
                .map_or(ParamDemand::TOP, |s| self.demand_expr(s, SetMode::SetExt, q))
                .meet(self.demand_expr(body, SetMode::Exact, q)),
            H::FnConstruct { bounds, body } => {
                let bm = bounds.iter().fold(ParamDemand::TOP, |acc, b| acc.meet(self.demand_expr(&b.set, SetMode::Exact, q)));
                let body_m = if q.in_stmt_ctx {
                    self.demand_stmt(body, q.in_stmt(q.action_params, q.st))
                } else {
                    self.demand_expr(body, SetMode::Exact, q)
                };
                bm.meet(body_m)
            }
            H::Lambda { params, body } if q.in_stmt_ctx => {
                with_extended_params(q.action_params, params, |ap| self.demand_stmt(body, q.in_stmt(ap, q.st)))
            }
            H::If { cond, then, els } => {
                self.demand_expr(cond, SetMode::Exact, q).meet(self.demand_expr(then, cur_mode, q)).meet(self.demand_expr(els, cur_mode, q))
            }
            H::Case { arms, other } => {
                let acc = arms.iter().fold(ParamDemand::TOP, |acc, (g, v)| {
                    acc.meet(self.demand_expr(g, SetMode::Exact, q)).meet(self.demand_expr(v, cur_mode, q))
                });
                other.as_ref().map_or(acc, |o| acc.meet(self.demand_expr(o, cur_mode, q)))
            }
            H::Let { defs, body } => self.demand_let(defs, body, DemandCtx::Expr(cur_mode), q),
            _ => self.demand_expr_children(e, q),
        }
    }

    fn demand_expr_apply(&self, op: OpRef, args: &[hir::Expr], cur_mode: SetMode, q: DemandQuery<'_>) -> ParamDemand {
        let resolved_op = match op {
            OpRef::Const(c) => self.ip.const_op_ref(c).unwrap_or(op),
            _ => op,
        };
        match resolved_op {
            OpRef::Param(l) if q.target == ExtTarget::Local(l) => return ParamDemand::Expr(SetMode::Exact),
            OpRef::Def(d) if q.target == ExtTarget::LetDef(self.ip.redirect_def(d)) => {
                return ParamDemand::Expr(if args.is_empty() { cur_mode } else { SetMode::Exact });
            }
            _ => {}
        }
        let arg_demands = match resolved_op {
            OpRef::Def(d) => {
                let callee = self.ip.redirect_def(d);
                self.callee_param_demands(callee, args.len(), DemandCtx::Expr(cur_mode), q)
            }
            _ => None,
        };
        args.iter().enumerate().fold(ParamDemand::TOP, |acc, (i, a)| {
            let am = arg_demands.as_ref().map_or(SetMode::Exact, |ds| ds[i].as_set_mode());
            acc.meet(self.demand_expr(a, am, q))
        })
    }

    fn demand_expr_builtin(&self, op: B, args: &[hir::Expr], e: &hir::Expr, cur_mode: SetMode, q: DemandQuery<'_>) -> ParamDemand {
        if self.ip.is_builtin_overridden(op) {
            return self.demand_expr_children(e, q);
        }
        match op {
            B::Eq | B::Neq | B::SubsetEq if args.len() == 2 => {
                self.demand_expr(&args[0], SetMode::SetExt, q).meet(self.demand_expr(&args[1], SetMode::SetExt, q))
            }
            B::In | B::NotIn if args.len() == 2 => {
                self.demand_expr(&args[0], SetMode::Exact, q).meet(self.demand_expr(&args[1], SetMode::SetExt, q))
            }
            B::Cardinality if args.len() == 1 => self.demand_expr(&args[0], SetMode::SetExt, q),
            B::Cup | B::Cap if args.len() == 2 => {
                let cm = if cur_mode == SetMode::SetExt { SetMode::SetExt } else { SetMode::Exact };
                self.demand_expr(&args[0], cm, q).meet(self.demand_expr(&args[1], cm, q))
            }
            B::SetMinus if args.len() == 2 => {
                let (lm, rm) = match cur_mode {
                    SetMode::SetExt => (SetMode::SetExt, SetMode::SetExt),
                    SetMode::ActionIter => (SetMode::ActionIter, SetMode::SetExt),
                    SetMode::Exact => (SetMode::Exact, SetMode::Exact),
                };
                self.demand_expr(&args[0], lm, q).meet(self.demand_expr(&args[1], rm, q))
            }
            B::Times => args.iter().fold(ParamDemand::TOP, |acc, a| acc.meet(self.demand_expr(a, cur_mode, q))),
            B::Union if args.len() == 1 => {
                if cur_mode == SetMode::SetExt {
                    match &*args[0].kind {
                        H::SetEnum(es) => es.iter().fold(ParamDemand::TOP, |acc, x| acc.meet(self.demand_expr(x, SetMode::SetExt, q))),
                        _ => self.demand_expr(&args[0], SetMode::SetExt, q),
                    }
                } else {
                    self.demand_expr(&args[0], SetMode::Exact, q)
                }
            }
            B::Enabled if args.len() == 1 => {
                let inner = St::new(self.nvars(), false, false);
                self.demand_stmt(&args[0], q.in_stmt(q.action_params, &inner))
            }
            _ => self.demand_expr_children(e, q),
        }
    }

    fn demand_expr_children(&self, e: &hir::Expr, q: DemandQuery<'_>) -> ParamDemand {
        let mut acc = ParamDemand::TOP;
        tlx_sema::visit::children(e, &mut |c| {
            acc = acc.meet(self.demand_expr(c, SetMode::Exact, q));
        });
        acc
    }

    /// Conservative syntactic demand placed on `q.target` by statement `e`
    /// enumerated in `Lowerer::go`.
    fn demand_stmt(&self, e: &hir::Expr, q: DemandQuery<'_>) -> ParamDemand {
        match &*e.kind {
            H::And(es) | H::Or(es) => es.iter().fold(ParamDemand::TOP, |acc, c| acc.meet(self.demand_stmt(c, q))),
            H::Quant { kind: QuantKind::Exists | QuantKind::Forall, bounds, body } => bounds
                .iter()
                .fold(ParamDemand::TOP, |acc, b| acc.meet(self.demand_expr(&b.set, SetMode::ActionIter, q)))
                .meet(self.demand_stmt(body, q)),
            H::If { cond, then, els } => {
                self.demand_expr(cond, SetMode::Exact, q).meet(self.demand_stmt(then, q)).meet(self.demand_stmt(els, q))
            }
            H::Case { arms, other } => {
                let acc = arms
                    .iter()
                    .fold(ParamDemand::TOP, |acc, (g, v)| acc.meet(self.demand_expr(g, SetMode::Exact, q)).meet(self.demand_stmt(v, q)));
                other.as_ref().map_or(acc, |o| acc.meet(self.demand_stmt(o, q)))
            }
            H::Let { defs, body } => self.demand_let(defs, body, DemandCtx::Stmt, q),
            H::Builtin { op, args } => self.demand_stmt_builtin(*op, args, e, q),
            H::BoxAction { action, sub } | H::AngleAction { action, sub } if !q.st.init => {
                self.demand_stmt(action, q).meet(self.demand_expr(sub, SetMode::Exact, q))
            }
            H::Local(l) => {
                if q.target == ExtTarget::Local(*l) {
                    ParamDemand::Stmt
                } else {
                    ParamDemand::TOP
                }
            }
            H::Apply { op, args } => self.demand_stmt_apply(*op, args, e, q),
            H::Lambda { params, body } => with_extended_params(q.action_params, params, |ap| self.demand_stmt(body, q.in_stmt(ap, q.st))),
            H::FnApp { func, args } => {
                let f = self.demand_expr(func, SetMode::Exact, q);
                let f = if matches!(q.target, ExtTarget::Local(_)) && f != ParamDemand::TOP { ParamDemand::Stmt } else { f };
                args.iter().fold(f, |acc, a| acc.meet(self.demand_expr(a, SetMode::Exact, q)))
            }
            _ => self.demand_expr(e, SetMode::Exact, q),
        }
    }

    fn demand_stmt_builtin(&self, op: B, args: &[hir::Expr], e: &hir::Expr, q: DemandQuery<'_>) -> ParamDemand {
        match op {
            B::Eq | B::In | B::SubsetEq if args.len() == 2 => {
                if self.stmt_lhs_may_assign(&args[0], q.env, q.action_params, q.st) {
                    let lhs = self.demand_expr(&args[0], SetMode::Exact, q);
                    let lhs = if matches!(q.target, ExtTarget::Local(_)) && lhs != ParamDemand::TOP { ParamDemand::Stmt } else { lhs };
                    let rhs_mode = if op == B::In { SetMode::ActionIter } else { SetMode::Exact };
                    lhs.meet(self.demand_expr(&args[1], rhs_mode, q))
                } else {
                    self.demand_expr(e, SetMode::Exact, q)
                }
            }
            B::Implies if args.len() == 2 => self.demand_expr(&args[0], SetMode::Exact, q).meet(self.demand_stmt(&args[1], q)),
            B::Unchanged if !q.st.init && args.len() == 1 => self.demand_expr(&args[0], SetMode::Exact, q),
            B::Compose if !q.st.init && args.len() == 2 => {
                let inner = St::new(self.nvars(), false, false);
                let inner_q = q.in_stmt(q.action_params, &inner);
                self.demand_stmt(&args[0], inner_q).meet(self.demand_stmt(&args[1], inner_q))
            }
            _ => self.demand_expr(e, SetMode::Exact, q),
        }
    }

    fn demand_stmt_apply(&self, op: OpRef, args: &[hir::Expr], e: &hir::Expr, q: DemandQuery<'_>) -> ParamDemand {
        match op {
            OpRef::Param(l) if q.target == ExtTarget::Local(l) => return ParamDemand::Stmt,
            OpRef::Def(d) if q.target == ExtTarget::LetDef(self.ip.redirect_def(d)) => return ParamDemand::Expr(SetMode::Exact),
            OpRef::Builtin(b) => return self.demand_stmt_builtin(b, args, e, q),
            OpRef::Const(c) => {
                if let Some(r @ (OpRef::Def(_) | OpRef::Builtin(_))) = self.ip.const_op_ref(c) {
                    return self.demand_stmt_apply(r, args, e, q);
                }
                return self.demand_expr(e, SetMode::Exact, q);
            }
            _ => {}
        }
        let OpRef::Def(d) = op else {
            return args.iter().fold(ParamDemand::TOP, |acc, a| acc.meet(self.demand_stmt(a, q)));
        };
        if args.is_empty() {
            return ParamDemand::TOP;
        }
        let callee = self.ip.redirect_def(d);
        let callee_ctx = if self.action_op_body(d).is_some() { DemandCtx::Stmt } else { DemandCtx::Expr(SetMode::Exact) };
        let arg_demands = self.callee_param_demands(callee, args.len(), callee_ctx, q);
        let fallback = if callee_ctx == DemandCtx::Stmt { ParamDemand::Stmt } else { ParamDemand::Expr(SetMode::Exact) };
        args.iter().enumerate().fold(ParamDemand::TOP, |acc, (i, a)| {
            let m = match arg_demands.as_ref().map_or(fallback, |ds| ds[i]) {
                ParamDemand::Stmt => self.demand_stmt(a, q),
                ParamDemand::Expr(em) => self.demand_expr(a, em, q),
            };
            acc.meet(m)
        })
    }

    /// Whether `lhs` of `=`/`\in`/`\subseteq` in statement position may denote
    /// an unassigned state variable (accounting for unbound by-name
    /// `action_params` of an action operator being analyzed).
    fn stmt_lhs_may_assign(&self, lhs: &hir::Expr, env: &LEnv, action_params: &[LocalId], st: &St) -> bool {
        if let Some(v) = self.target(lhs, env, st) {
            return !st.assigned[v];
        }
        lhs_may_target_with_params(self.ip, lhs, env, st.init, action_params)
    }
}

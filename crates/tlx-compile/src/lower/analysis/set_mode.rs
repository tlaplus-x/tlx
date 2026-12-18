//! Syntactic set-mode demand analysis (`Exact < ActionIter < SetExt`) for
//! `LET` bindings (`let_temps` / `let_temps_stmt`) and operator parameters
//! (`operator_param_ext` / `call_param_set_modes`) across expression and
//! action-statement contexts.

use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};

use tlx_eval::env::Env;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefKind, ExprKind as H, LocalId, OpRef, QuantKind};

use super::super::calls::{DemandCtx, ParamDemand, ParamDemandKey};
use super::super::expr::SetMode;
use super::super::{temp_ref, LBind, LEnv, Lowerer, St};
use super::{env_key, lhs_may_target_with_params};
use crate::ir::{Expr, ExprKind, Temp};

/// Target of a syntactic set-mode demand check.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExtTarget {
    Local(LocalId),
    LetDef(hir::DefId),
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

/// Active coinductive call-stack frame for nested `LET` operators so direct
/// and mutual `LET` recursion terminates in `O(1)` cycle depth.
struct ActiveDemand<'a> {
    def: hir::DefId,
    ctx: DemandCtx,
    param_demands: &'a [ParamDemand],
    parent: Option<&'a ActiveDemand<'a>>,
}

struct SolveEntry {
    key: ParamDemandKey,
    demands: Vec<ParamDemand>,
    /// Entry IDs (callers, or self on direct recursion) that consulted this
    /// entry's provisional value and must be re-evaluated if it tightens.
    dependents: Vec<usize>,
    queued: bool,
}

#[derive(Default)]
struct ModuleSolveState {
    index: HashMap<ParamDemandKey, usize>,
    entries: Vec<SolveEntry>,
    worklist: VecDeque<usize>,
    current: Option<usize>,
}

/// Joint greatest-fixpoint worklist state for a connected subgraph of uncached
/// module-level operators (`!def_is_let`).
///
/// Discovered keys start at `init_param_demands` (`TOP` for used arity-0
/// parameters) and monotonically decrease under `ParamDemand::meet`. Reverse
/// caller edges (`dependents`) re-enqueue only callers whose consulted callee
/// changed, keeping cold walks `O(|V| + |E|)` on forwarding chains and dense
/// SCCs alike. Entries are committed to `Calls::param_demands` only after the
/// worklist drains completely, so no provisional cycle-dependent estimate ever
/// enters the persistent cache.
#[derive(Default)]
struct ModuleSolve {
    state: RefCell<ModuleSolveState>,
}

impl ModuleSolve {
    fn link_dependent(entry: &mut SolveEntry, caller: Option<usize>) {
        if let Some(c) = caller {
            if !entry.dependents.contains(&c) {
                entry.dependents.push(c);
            }
        }
    }

    fn get_and_link(&self, key: &ParamDemandKey) -> Option<Vec<ParamDemand>> {
        let mut st = self.state.borrow_mut();
        let id = *st.index.get(key)?;
        let caller = st.current;
        let entry = &mut st.entries[id];
        Self::link_dependent(entry, caller);
        Some(entry.demands.clone())
    }

    fn insert_and_link(&self, key: ParamDemandKey, init: Vec<ParamDemand>) -> Vec<ParamDemand> {
        let mut st = self.state.borrow_mut();
        let caller = st.current;
        if let Some(&id) = st.index.get(&key) {
            let entry = &mut st.entries[id];
            Self::link_dependent(entry, caller);
            return entry.demands.clone();
        }
        let id = st.entries.len();
        let mut dependents = Vec::new();
        if let Some(c) = caller {
            dependents.push(c);
        }
        st.index.insert(key.clone(), id);
        st.entries.push(SolveEntry { key, demands: init.clone(), dependents, queued: true });
        st.worklist.push_back(id);
        init
    }

    fn pop_work(&self) -> Option<(usize, ParamDemandKey, Vec<ParamDemand>)> {
        let mut st = self.state.borrow_mut();
        let id = st.worklist.pop_front()?;
        st.entries[id].queued = false;
        st.current = Some(id);
        let entry = &st.entries[id];
        Some((id, entry.key.clone(), entry.demands.clone()))
    }

    fn finish_eval(&self, id: usize, demands: Vec<ParamDemand>, changed: bool) {
        let mut st = self.state.borrow_mut();
        st.current = None;
        if !changed {
            return;
        }
        st.entries[id].demands = demands;
        let deps = st.entries[id].dependents.clone();
        for dep in deps {
            if !st.entries[dep].queued {
                st.entries[dep].queued = true;
                st.worklist.push_back(dep);
            }
        }
    }

    fn into_entries(self, root_key: &ParamDemandKey) -> (Vec<ParamDemand>, Vec<(ParamDemandKey, Box<[ParamDemand]>)>) {
        let st = self.state.into_inner();
        let root_id = st.index[root_key];
        let result = st.entries[root_id].demands.clone();
        let all = st.entries.into_iter().map(|e| (e.key, e.demands.into_boxed_slice())).collect();
        (result, all)
    }
}

/// Bitmask of argument positions syntactically mentioning `q.target` (indices
/// `>= 64` are conservatively treated as mentioning the target when `overflow`
/// is set).
#[derive(Clone, Copy)]
struct ArgMask {
    bits: u64,
    overflow: bool,
}

impl ArgMask {
    fn contains(self, idx: usize) -> bool {
        if idx < 64 {
            (self.bits & (1u64 << idx)) != 0
        } else {
            self.overflow
        }
    }
}

/// Shared read-only context carried through one demand walk.
#[derive(Clone, Copy)]
struct DemandQuery<'a> {
    target: ExtTarget,
    env: &'a LEnv,
    active_stack: Option<&'a ActiveDemand<'a>>,
    solve: Option<&'a ModuleSolve>,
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

/// Traversal budget for nested `LET` / `LET`-operator set-mode demand analysis.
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
        if self.primed || self.keep_lazy {
            return (env2, lets);
        }
        let mut cacheable = Vec::new();
        for (idx, d) in defs.iter().enumerate() {
            if !self.ip.is_let_cacheable(*d) {
                continue;
            }
            let mut uses = tlx_sema::visit::zero_ary_def_uses(&self.ip.prog, body, *d);
            for o in defs {
                uses += tlx_sema::visit::zero_ary_def_uses_in_def(&self.ip.prog, *o, *d);
            }
            if uses >= 2 {
                cacheable.push((idx, *d));
            }
        }
        if cacheable.is_empty() {
            return (env2, lets);
        }
        let let_modes = ctx.map(|c| {
            let q = DemandQuery {
                target: ExtTarget::Local(LocalId(0)),
                env,
                active_stack: None,
                solve: None,
                action_params: &[],
                st,
                in_stmt_ctx: c == DemandCtx::Stmt,
                depth: SET_MODE_DEPTH,
            };
            self.let_set_modes(defs, body, c, q)
        });
        for (idx, d) in cacheable {
            let hir::DefKind::Op(b) = &self.ip.prog.defs[d.idx()].kind else { continue };
            let b = b.clone();
            if (self.is_const_table_spine(&b, &env2, st) || matches!(&*b.kind, H::FnConstruct { .. }))
                && !self.hir_volatile(&b, &env2, 0)
                && self.let_def_all_projected(d, defs, body)
            {
                continue;
            }
            let mode = let_modes.as_ref().map_or(SetMode::Exact, |ms| ms[idx]);
            let v = self.expr_with_mode(&b, &env2, st, mode);
            if self.expr_unwind {
                return (env2, lets);
            }
            if matches!(&*v.kind, ExprKind::Const(_) | ExprKind::ConstWords(_)) {
                env2 = env2.bind(tlx_eval::env::let_cache_key(d), LBind::Ir(v));
                continue;
            }
            let t = self.temp(v.ty);
            self.note_temp(t, &v);
            env2 = env2.bind(tlx_eval::env::let_cache_key(d), LBind::Ir(temp_ref(v.ty, t)));
            lets.push((t, v));
        }
        (env2, lets)
    }

    /// For a state-level operator `d(params) == body` whose return value is
    /// observed under `ret_mode`, report for each parameter whether every
    /// syntactic reference to it sits in a pure `SetMode::SetExt` position
    /// (coinductively across direct and mutually recursive calls).
    pub(in crate::lower) fn operator_param_ext(
        &self,
        d: hir::DefId,
        params: &[LocalId],
        body: &hir::Expr,
        ret_mode: SetMode,
        st: &St,
    ) -> Vec<bool> {
        let callee = self.ip.redirect_def(d);
        if callee == d && !self.ip.prog.def_is_let(callee) {
            if let Some(demands) = self.module_param_demands(callee, params.len(), DemandCtx::Expr(ret_mode), st, None) {
                return demands.into_iter().map(|m| m == ParamDemand::Expr(SetMode::SetExt)).collect();
            }
        }
        let env = LEnv::new(Env::default());
        let q = DemandQuery {
            target: ExtTarget::Local(LocalId(0)),
            env: &env,
            active_stack: None,
            solve: None,
            action_params: &[],
            st,
            in_stmt_ctx: false,
            depth: SET_MODE_DEPTH,
        };
        self.let_operator_param_modes(d, params, body, DemandCtx::Expr(ret_mode), q)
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
        if params.is_empty() {
            return Vec::new();
        }
        if env_key(env) == (0, 0) {
            if let Some(d) = self.calls.module_def_for_body(&self.ip.prog, body, params) {
                if self.ip.redirect_def(d) == d {
                    let ctx = if in_stmt { DemandCtx::Stmt } else { DemandCtx::Expr(SetMode::Exact) };
                    if let Some(demands) = self.module_param_demands(d, params.len(), ctx, st, None) {
                        return demands.into_iter().map(ParamDemand::as_set_mode).collect();
                    }
                }
            }
        }
        let action_params = if in_stmt { params } else { &[] };
        params
            .iter()
            .map(|p| {
                if self.ip.prog.locals[p.idx()].arity != 0 || !self.expr_mentions_target(body, ExtTarget::Local(*p)) {
                    return SetMode::Exact;
                }
                let q = DemandQuery {
                    target: ExtTarget::Local(*p),
                    env,
                    active_stack: None,
                    solve: None,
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

    fn op_demand_body(&self, callee: hir::DefId, argc: usize, callee_ctx: DemandCtx) -> Option<(&[LocalId], &hir::Expr)> {
        if argc == 0 {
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
        Some((&def.params, cbody))
    }

    fn init_param_demands(&self, params: &[LocalId], body: &hir::Expr) -> Vec<ParamDemand> {
        params
            .iter()
            .map(|p| {
                if self.ip.prog.locals[p.idx()].arity == 0 && self.expr_mentions_target(body, ExtTarget::Local(*p)) {
                    ParamDemand::TOP
                } else {
                    ParamDemand::Expr(SetMode::Exact)
                }
            })
            .collect()
    }

    /// Resolve or solve memoized parameter demands for a non-`LET` module
    /// operator. When invoked inside an active [`ModuleSolve`], registers
    /// uncached callees in `solve` without recursing so mutually recursive
    /// SCCs converge in a flat greatest-fixpoint loop.
    fn module_param_demands(
        &self,
        callee: hir::DefId,
        argc: usize,
        callee_ctx: DemandCtx,
        st: &St,
        solve: Option<&ModuleSolve>,
    ) -> Option<Vec<ParamDemand>> {
        if self.ip.prog.def_is_let(callee) {
            return None;
        }
        let (params, cbody) = self.op_demand_body(callee, argc, callee_ctx)?;
        let key = ParamDemandKey::new(callee, callee_ctx, st.init, &st.assigned);
        if let Some(cached) = self.calls.param_demands(&key) {
            return Some(cached);
        }
        if let Some(active) = solve {
            if let Some(cur) = active.get_and_link(&key) {
                return Some(cur);
            }
            let init = self.init_param_demands(params, cbody);
            return Some(active.insert_and_link(key, init));
        }
        Some(self.solve_module_demands(key, params, cbody))
    }

    /// Compute the simultaneous greatest fixpoint for `root_key` and all
    /// uncached module-level callees reachable from it via a reverse-dependency
    /// worklist, then commit every converged entry to `self.calls.param_demands`.
    fn solve_module_demands(&self, root_key: ParamDemandKey, root_params: &[LocalId], root_body: &hir::Expr) -> Vec<ParamDemand> {
        let solve = ModuleSolve::default();
        let root_init = self.init_param_demands(root_params, root_body);
        solve.insert_and_link(root_key.clone(), root_init);
        let empty_env = LEnv::new(Env::default());
        while let Some((id, key, mut cur)) = solve.pop_work() {
            let def = &self.ip.prog.defs[key.def.idx()];
            let DefKind::Op(cbody) = &def.kind else {
                solve.finish_eval(id, cur, false);
                continue;
            };
            let st = if key.ctx == DemandCtx::Stmt {
                St { init: key.init, assigned: key.assigned.to_vec(), depth: 0, partial: false }
            } else {
                St::new(self.nvars(), false, false)
            };
            let action_params: &[LocalId] = if key.ctx == DemandCtx::Stmt { &def.params } else { &[] };
            let mut updated = false;
            for (i, p) in def.params.iter().enumerate() {
                if cur[i] == ParamDemand::Stmt || !self.expr_mentions_target(cbody, ExtTarget::Local(*p)) {
                    continue;
                }
                #[cfg(test)]
                self.calls.demand_evals.set(self.calls.demand_evals.get() + 1);
                let q = DemandQuery {
                    target: ExtTarget::Local(*p),
                    env: &empty_env,
                    active_stack: None,
                    solve: Some(&solve),
                    action_params,
                    st: &st,
                    in_stmt_ctx: key.ctx == DemandCtx::Stmt,
                    depth: SET_MODE_DEPTH,
                };
                let next = match key.ctx {
                    DemandCtx::Stmt => self.demand_stmt(cbody, q),
                    DemandCtx::Expr(m) => self.demand_expr(cbody, m, q),
                };
                let meet = cur[i].meet(next);
                if meet != cur[i] {
                    cur[i] = meet;
                    updated = true;
                }
            }
            solve.finish_eval(id, cur, updated);
        }
        let (result, entries) = solve.into_entries(&root_key);
        self.calls.insert_param_demands(entries);
        result
    }

    fn let_operator_param_modes(
        &self,
        d: hir::DefId,
        params: &[LocalId],
        body: &hir::Expr,
        ctx: DemandCtx,
        base_q: DemandQuery<'_>,
    ) -> Vec<ParamDemand> {
        let mut demands = self.init_param_demands(params, body);
        if !demands.iter().any(|&m| m != ParamDemand::Expr(SetMode::Exact)) {
            return demands;
        }
        let inner_params = if ctx == DemandCtx::Stmt { params } else { &[] };
        with_extended_params(base_q.action_params, inner_params, |action_params| {
            loop {
                let mut changed = false;
                let snapshot = demands.clone();
                let frame = ActiveDemand { def: d, ctx, param_demands: &snapshot, parent: base_q.active_stack };
                for (i, p) in params.iter().enumerate() {
                    if demands[i] == ParamDemand::Stmt || !self.expr_mentions_target(body, ExtTarget::Local(*p)) {
                        continue;
                    }
                    let q = DemandQuery {
                        target: ExtTarget::Local(*p),
                        active_stack: Some(&frame),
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
                let mut m = if self.expr_mentions_target(body, q.target) {
                    match body_ctx {
                        DemandCtx::Stmt => self.demand_stmt(body, q),
                        DemandCtx::Expr(em) => self.demand_expr(body, em, q),
                    }
                    .as_set_mode()
                } else {
                    SetMode::SetExt
                };
                for (j, o) in defs.iter().enumerate() {
                    if m == SetMode::Exact {
                        break;
                    }
                    if self.def_mentions_target(*o, q.target) {
                        let sibling_ctx = sibling_demand_ctx(in_stmt_ctx, modes[j]);
                        m = meet_set_mode(m, self.def_demand(*o, sibling_ctx, q).as_set_mode());
                    }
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
        let body_has = self.expr_mentions_target(body, q.target);
        let defs_have = defs.iter().any(|&d| self.def_mentions_target(d, q.target));
        if !body_has && !defs_have {
            return ParamDemand::TOP;
        }
        let in_stmt_ctx = q.in_stmt_ctx || body_ctx == DemandCtx::Stmt;
        let mut acc = if body_has {
            match body_ctx {
                DemandCtx::Stmt => self.demand_stmt(body, q),
                DemandCtx::Expr(em) => self.demand_expr(body, em, q),
            }
        } else {
            ParamDemand::TOP
        };
        if !defs_have || acc == ParamDemand::Stmt {
            return acc;
        }
        let dmodes = if q.depth > 0 {
            let sub_q = DemandQuery { depth: q.depth - 1, ..q };
            self.let_set_modes(defs, body, body_ctx, sub_q)
        } else {
            vec![SetMode::Exact; defs.len()]
        };
        for (d, &dm) in defs.iter().zip(&dmodes) {
            if self.def_mentions_target(*d, q.target) {
                acc = acc.meet(self.def_demand(*d, sibling_demand_ctx(in_stmt_ctx, dm), q));
                if acc == ParamDemand::Stmt {
                    break;
                }
            }
        }
        acc
    }

    /// Resolve per-argument demands for a call `callee(args)` in `callee_ctx`.
    fn callee_param_demands(&self, callee: hir::DefId, argc: usize, callee_ctx: DemandCtx, q: DemandQuery<'_>) -> Option<Vec<ParamDemand>> {
        if !self.ip.prog.def_is_let(callee) {
            return self.module_param_demands(callee, argc, callee_ctx, q.st, q.solve);
        }
        let mut frame = q.active_stack;
        while let Some(sc) = frame {
            if sc.def == callee {
                return (sc.param_demands.len() == argc && demand_ctx_covers(sc.ctx, callee_ctx)).then(|| sc.param_demands.to_vec());
            }
            frame = sc.parent;
        }
        if q.depth == 0 {
            return None;
        }
        let (params, cbody) = self.op_demand_body(callee, argc, callee_ctx)?;
        let base = self.def_env(callee, q.env);
        let sub_q = DemandQuery { env: &base, action_params: q.action_params, depth: q.depth - 1, ..q };
        Some(self.let_operator_param_modes(callee, params, cbody, callee_ctx, sub_q))
    }

    /// Whether `e` syntactically mentions `target` anywhere, including inside
    /// nested `LET` definitions (delegating traversal, `DefKind::Pending`
    /// conservatism, short-circuiting, and cycle guarding to `tlx_sema::visit`).
    fn expr_mentions_target(&self, e: &hir::Expr, target: ExtTarget) -> bool {
        tlx_sema::visit::any_in_expr(&self.ip.prog, e, &mut |x| self.node_mentions_target(x, target))
    }

    fn def_mentions_target(&self, def_id: hir::DefId, target: ExtTarget) -> bool {
        tlx_sema::visit::any_in_def(&self.ip.prog, def_id, &mut |x| self.node_mentions_target(x, target))
    }

    fn node_mentions_target(&self, e: &hir::Expr, target: ExtTarget) -> bool {
        match &*e.kind {
            H::Local(l) => target == ExtTarget::Local(*l),
            H::OpArg(op) | H::Apply { op, .. } => self.op_ref_mentions_target(*op, target),
            _ => false,
        }
    }

    fn op_ref_mentions_target(&self, op: OpRef, target: ExtTarget) -> bool {
        let resolved = match op {
            OpRef::Const(c) => self.ip.const_op_ref(c).unwrap_or(op),
            _ => op,
        };
        match resolved {
            OpRef::Param(l) => target == ExtTarget::Local(l),
            OpRef::Def(d) => target == ExtTarget::LetDef(self.ip.redirect_def(d)),
            _ => false,
        }
    }

    fn args_mention_target(&self, args: &[hir::Expr], target: ExtTarget) -> Option<ArgMask> {
        let mut bits = 0u64;
        let mut overflow = false;
        let mut any = false;
        for (i, a) in args.iter().enumerate() {
            if self.expr_mentions_target(a, target) {
                any = true;
                if i < 64 {
                    bits |= 1u64 << i;
                } else {
                    overflow = true;
                }
            }
        }
        any.then_some(ArgMask { bits, overflow })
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
        let Some(arg_mask) = self.args_mention_target(args, q.target) else {
            return ParamDemand::TOP;
        };
        let arg_demands = match resolved_op {
            OpRef::Def(d) => {
                let callee = self.ip.redirect_def(d);
                self.callee_param_demands(callee, args.len(), DemandCtx::Expr(cur_mode), q)
            }
            _ => None,
        };
        args.iter().enumerate().fold(ParamDemand::TOP, |acc, (i, a)| {
            if !arg_mask.contains(i) {
                return acc;
            }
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
        let Some(arg_mask) = self.args_mention_target(args, q.target) else {
            return ParamDemand::TOP;
        };
        let OpRef::Def(d) = op else {
            return args.iter().enumerate().fold(ParamDemand::TOP, |acc, (i, a)| {
                if arg_mask.contains(i) {
                    acc.meet(self.demand_stmt(a, q))
                } else {
                    acc
                }
            });
        };
        let callee = self.ip.redirect_def(d);
        let callee_ctx = if self.action_op_body(d).is_some() { DemandCtx::Stmt } else { DemandCtx::Expr(SetMode::Exact) };
        let arg_demands = self.callee_param_demands(callee, args.len(), callee_ctx, q);
        let fallback = if callee_ctx == DemandCtx::Stmt { ParamDemand::Stmt } else { ParamDemand::Expr(SetMode::Exact) };
        args.iter().enumerate().fold(ParamDemand::TOP, |acc, (i, a)| {
            if !arg_mask.contains(i) {
                return acc;
            }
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

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_eval::env::Env;
    use tlx_layout::{Layout, Shape};
    use tlx_sema::hir::{self, DefKind, LocalId};
    use tlx_testkit::{module, spec};

    use super::super::super::expr::SetMode;
    use super::super::super::{LEnv, Lowerer, St, Typing};

    fn load_lowerer(src: &str, cfg: &str) -> (tlx_eval::InterpModel, Arc<Layout>) {
        let model = spec::load(src, cfg);
        let nvars = model.ip.prog.vars.len();
        let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 8 }; nvars]));
        (model, layout)
    }

    fn find_op<'a>(prog: &'a tlx_sema::Program, name: &str) -> (hir::DefId, &'a [LocalId], &'a hir::Expr) {
        let (idx, def) = prog.defs.iter().enumerate().find(|(_, d)| &*d.name == name).unwrap_or_else(|| panic!("missing def {name}"));
        let DefKind::Op(body) = &def.kind else { panic!("def {name} is not an Op") };
        (hir::DefId(idx as u32), &def.params, body)
    }

    #[test]
    fn mutual_recursion_four_op_clique_demand_walks_stay_linear_and_memoized() {
        let src = module(
            "MutualCliqueLinear",
            r#"EXTENDS Naturals, FiniteSets
VARIABLE x
RECURSIVE BalanceAt(_, _), ValueOfSendBlock(_, _, _), ValueOfReceiveBlock(_, _), PreviousBalance(_, _)
BalanceAt(hash, ledger) ==
    IF hash = 0 THEN 0
    ELSE LET b == ledger[hash]
         IN IF b = 1 THEN ValueOfSendBlock(b, hash, ledger)
            ELSE IF b = 2 THEN ValueOfReceiveBlock(b, ledger)
            ELSE PreviousBalance(b, ledger) + BalanceAt(hash - 1, ledger)
ValueOfSendBlock(block, hash, ledger) ==
    IF hash = 0 THEN 0
    ELSE LET prev == PreviousBalance(block, ledger)
             bal == BalanceAt(hash - 1, ledger)
         IN prev + bal + ValueOfReceiveBlock(block, ledger)
ValueOfReceiveBlock(block, ledger) ==
    IF block = 0 THEN 0
    ELSE LET h == block - 1
         IN BalanceAt(h, ledger) + ValueOfSendBlock(h, h, ledger) + PreviousBalance(h, ledger)
PreviousBalance(block, ledger) ==
    IF block = 0 THEN 0
    ELSE LET h == block - 1
         IN BalanceAt(h, ledger) + ValueOfSendBlock(h, h, ledger) + ValueOfReceiveBlock(h, ledger)
Init == x = 0
Next == x' = BalanceAt(x, [i \in 0..2 |-> i])
"#,
        );
        let (model, layout) = load_lowerer(&src, "INIT Init\nNEXT Next\n");
        let lw = Lowerer::with_typing(&model.ip, Typing::new(layout));
        let st = St::new(lw.nvars(), false, false);
        let empty = LEnv::new(Env::default());

        let (bal_id, bal_params, bal_body) = find_op(&model.ip.prog, "BalanceAt");
        let (_, send_params, send_body) = find_op(&model.ip.prog, "ValueOfSendBlock");
        let (_, recv_params, recv_body) = find_op(&model.ip.prog, "ValueOfReceiveBlock");
        let (_, prev_params, prev_body) = find_op(&model.ip.prog, "PreviousBalance");

        let modes = lw.call_param_set_modes(bal_params, bal_body, false, &empty, &st);
        assert_eq!(modes, vec![SetMode::Exact, SetMode::Exact]);
        let evals_after_first = lw.calls.demand_evals.get();
        assert!(
            evals_after_first > 0 && evals_after_first <= 48,
            "expected linear O(|defs| * |params|) demand walks on 4-op mutual clique, got {evals_after_first}"
        );

        // Repeated calls across all four operators in the SCC must hit the
        // memoized cache with zero additional demand walks.
        for _ in 0..50 {
            assert_eq!(lw.call_param_set_modes(bal_params, bal_body, false, &empty, &st), vec![SetMode::Exact, SetMode::Exact]);
            assert_eq!(
                lw.call_param_set_modes(send_params, send_body, false, &empty, &st),
                vec![SetMode::Exact, SetMode::Exact, SetMode::Exact]
            );
            assert_eq!(lw.call_param_set_modes(recv_params, recv_body, false, &empty, &st), vec![SetMode::Exact, SetMode::Exact]);
            assert_eq!(lw.call_param_set_modes(prev_params, prev_body, false, &empty, &st), vec![SetMode::Exact, SetMode::Exact]);
            assert_eq!(lw.operator_param_ext(bal_id, bal_params, bal_body, SetMode::Exact, &st), vec![false, false]);
        }
        assert_eq!(lw.calls.demand_evals.get(), evals_after_first, "expected 0 additional demand walks on cached SCC lookups");
    }

    #[test]
    fn mutual_recursion_negative_coinductive_exact_does_not_pollute_cache() {
        let src = module(
            "MutualCoinductiveSound",
            r#"EXTENDS Naturals
VARIABLE x
RECURSIVE ActA(_), ActB(_), FcnA(_, _), FcnB(_, _)
ActA(S) == ActB(S) /\ (x' = S)
ActB(T) == ActA(T)
FcnA(S, k) == IF k = 0 THEN [p \in S |-> p] ELSE FcnB(S, k - 1)
FcnB(T, k) == FcnA(T, k)
Init == x = {}
Next == ActA({1}) \/ ActB({1})
"#,
        );
        let (model, layout) = load_lowerer(&src, "INIT Init\nNEXT Next\n");
        let lw = Lowerer::with_typing(&model.ip, Typing::new(layout));
        let st = St::new(lw.nvars(), false, false);
        let empty = LEnv::new(Env::default());

        let (_, act_a_params, act_a_body) = find_op(&model.ip.prog, "ActA");
        let (_, act_b_params, act_b_body) = find_op(&model.ip.prog, "ActB");
        assert_eq!(lw.call_param_set_modes(act_a_params, act_a_body, true, &empty, &st), vec![SetMode::Exact]);
        let after_act = lw.calls.demand_evals.get();
        // `ActB` must ALSO resolve to `Exact` (no stale provisional `SetExt`)
        // and hit the converged SCC entry directly.
        assert_eq!(lw.call_param_set_modes(act_b_params, act_b_body, true, &empty, &st), vec![SetMode::Exact]);
        assert_eq!(lw.calls.demand_evals.get(), after_act);

        let (fcn_a_id, fcn_a_params, fcn_a_body) = find_op(&model.ip.prog, "FcnA");
        let (fcn_b_id, fcn_b_params, fcn_b_body) = find_op(&model.ip.prog, "FcnB");
        assert_eq!(lw.operator_param_ext(fcn_a_id, fcn_a_params, fcn_a_body, SetMode::SetExt, &st), vec![false, false]);
        let after_fcn = lw.calls.demand_evals.get();
        assert_eq!(lw.operator_param_ext(fcn_b_id, fcn_b_params, fcn_b_body, SetMode::SetExt, &st), vec![false, false]);
        assert_eq!(lw.calls.demand_evals.get(), after_fcn);
    }

    #[test]
    fn mutual_recursion_mixed_ctx_positive_ext_and_recursive_let_terminate_soundly() {
        let src = module(
            "MutualMixedCtxAndLet",
            r#"EXTENDS Naturals, FiniteSets
VARIABLE x
RECURSIVE MixA(_, _), MixB(_, _), EvenIn(_, _, _), OddIn(_, _, _)
MixA(S, d) == IF d = 0 THEN S ELSE MixB(S, d - 1)
MixB(T, d) == IF d = 0 THEN 1 \in T ELSE (1 \in MixA(T, d - 1) /\ [k \in MixA(T, d - 1) |-> k][1] = 1)
EvenIn(e, S, k) == IF k = 0 THEN e \in S ELSE OddIn(e, S, k - 1)
OddIn(e, T, k) == IF k = 0 THEN Cardinality(T) > 0 ELSE EvenIn(e, T, k - 1)
LetMutual(S) ==
    LET RECURSIVE L1(_), L2(_)
        L1(a) == L2(a)
        L2(b) == IF b = {} THEN TRUE ELSE (L1(b) /\ x' = b)
    IN L1(S)
Init == x = {}
Next == LetMutual({1})
"#,
        );
        let (model, layout) = load_lowerer(&src, "INIT Init\nNEXT Next\n");
        let lw = Lowerer::with_typing(&model.ip, Typing::new(layout));
        let st = St::new(lw.nvars(), false, false);
        let empty = LEnv::new(Env::default());

        // Mixed DemandCtx: `MixA` under `SetExt` calls `MixB` under `SetExt`,
        // which calls `MixA` under `Exact` (`[k \in MixA(...) |-> k]`), so both
        // `MixA` and `MixB` must resolve `S`/`T` to `Exact`.
        let (mix_a_id, mix_a_params, mix_a_body) = find_op(&model.ip.prog, "MixA");
        let (mix_b_id, mix_b_params, mix_b_body) = find_op(&model.ip.prog, "MixB");
        assert_eq!(lw.operator_param_ext(mix_a_id, mix_a_params, mix_a_body, SetMode::SetExt, &st), vec![false, false]);
        assert_eq!(lw.operator_param_ext(mix_b_id, mix_b_params, mix_b_body, SetMode::SetExt, &st), vec![false, false]);

        // Positive mutual recursion: pure extensional uses stay `SetExt`.
        let (even_id, even_params, even_body) = find_op(&model.ip.prog, "EvenIn");
        let (odd_id, odd_params, odd_body) = find_op(&model.ip.prog, "OddIn");
        assert_eq!(lw.operator_param_ext(even_id, even_params, even_body, SetMode::Exact, &st), vec![false, true, false]);
        let after_even = lw.calls.demand_evals.get();
        assert_eq!(lw.operator_param_ext(odd_id, odd_params, odd_body, SetMode::Exact, &st), vec![false, true, false]);
        assert_eq!(lw.calls.demand_evals.get(), after_even);

        // Mutually recursive LET operators terminate via `active_stack` and
        // preserve `Exact` when one branch escapes into an assignment.
        let (_, let_params, let_body) = find_op(&model.ip.prog, "LetMutual");
        assert_eq!(lw.call_param_set_modes(let_params, let_body, true, &empty, &st), vec![SetMode::Exact]);
    }

    #[test]
    fn forwarding_chain_cold_lookup_scales_linearly_and_commits_jointly() {
        for n in [8usize, 16, 32] {
            let mut defs = String::from("EXTENDS Naturals\nVARIABLE x\n");
            defs.push_str(&format!("F{n}(S) == [k \\in S |-> k]\n"));
            defs.push_str(&format!("G{n}(S) == 1 \\in S\n"));
            for i in (1..n).rev() {
                defs.push_str(&format!("F{i}(S) == F{}(S)\n", i + 1));
                defs.push_str(&format!("G{i}(S) == G{}(S)\n", i + 1));
            }
            defs.push_str("RECURSIVE Swap(_, _, _)\n");
            defs.push_str("Swap(S, T, d) == IF d = 0 THEN [k \\in S |-> k][1] = 1 ELSE Swap(T, S, d - 1)\n");
            defs.push_str("Init == x = 1\nNext == G1({1}) /\\ x' = F1({1})[1]\n");

            let src = module(&format!("ForwardingChain{n}"), &defs);
            let (model, layout) = load_lowerer(&src, "INIT Init\nNEXT Next\n");
            let lw = Lowerer::with_typing(&model.ip, Typing::new(layout));
            let st = St::new(lw.nvars(), false, false);
            let empty = LEnv::new(Env::default());

            // Cold lookup on an Exact-leaf forwarding chain of length `n`:
            // discovery (n) + reverse propagation (n - 1) = 2n - 1 walks.
            let (_, f1_params, f1_body) = find_op(&model.ip.prog, "F1");
            assert_eq!(lw.call_param_set_modes(f1_params, f1_body, false, &empty, &st), vec![SetMode::Exact]);
            let after_f = lw.calls.demand_evals.get();
            assert_eq!(after_f, 2 * n - 1, "n={n}: expected strictly linear 2n-1 cold walks on Exact forwarding chain, got {after_f}");
            // Every operator in the chain must now be cached jointly (0 extra walks).
            for i in 1..=n {
                let (_, fi_params, fi_body) = find_op(&model.ip.prog, &format!("F{i}"));
                assert_eq!(lw.call_param_set_modes(fi_params, fi_body, false, &empty, &st), vec![SetMode::Exact]);
            }
            assert_eq!(lw.calls.demand_evals.get(), after_f, "n={n}: expected 0 extra walks after joint commit");

            // Cold lookup on a SetExt-leaf forwarding chain of length `n`:
            // stays TOP throughout, requiring only `n` walks total.
            let (_, g1_params, g1_body) = find_op(&model.ip.prog, "G1");
            assert_eq!(lw.call_param_set_modes(g1_params, g1_body, false, &empty, &st), vec![SetMode::SetExt]);
            let g_evals = lw.calls.demand_evals.get() - after_f;
            assert_eq!(g_evals, n, "n={n}: expected n cold walks on SetExt forwarding chain, got {g_evals}");

            // Direct self-recursion swapping parameters re-enqueues itself so
            // both `S` and `T` converge to `Exact`.
            let (swap_id, swap_params, swap_body) = find_op(&model.ip.prog, "Swap");
            assert_eq!(lw.operator_param_ext(swap_id, swap_params, swap_body, SetMode::Exact, &st), vec![false, false, false]);
        }
    }
}

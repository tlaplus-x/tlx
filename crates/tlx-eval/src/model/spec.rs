//! Syntactic analysis of temporal formulas: splitting a SPECIFICATION into
//! Init and Next, and classifying the parts of a PROPERTY that TLC checks
//! during breadth-first search.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;

use crate::env::{Binding, Env, OpVal, Thunk};
use crate::error::{ConfigErrorKind, EResult, EvalError};
use crate::eval::Ctx;
use crate::interp::Interp;

/// A part of a PROPERTY that TLC checks during breadth-first search, with
/// the name TLC reports its violation by (see `classify_property`).
pub(super) enum PropPart {
    /// `[]P` with P a state predicate: checked like an invariant.
    Invariant(String, Expr),
    /// `[][A]_v`: checked on every transition.
    Action(String, Expr),
    /// A state predicate without `[]`: must hold in the initial states.
    Init(String, Expr),
    /// Anything else: a temporal (liveness) formula (reported by the name
    /// of its PROPERTY), preserving TLC's `SpecProcessor` environment so
    /// 0-ary call-by-name `LazyValue` boundaries survive into `liveness`.
    Liveness(LiveProp),
}

/// A liveness obligation emitted by `classify_property`.
pub(super) struct LiveProp {
    pub expr: Expr,
    pub env: Env,
    /// Present only when `env` captures bindings inside one or more enclosing
    /// constant `\A` quantifier layers; replayed by `liveness::Builder`.
    pub scoped: Option<Box<ScopedLiveProp>>,
}

/// TLC's error for a property that is trivially true
/// (EC.TLC_LIVE_FORMULA_TAUTOLOGY).
pub const TAUTOLOGY: &str = "Temporal formula is a tautology (its negation is unsatisfiable).";

mod classify;
mod split;

pub(super) use classify::ScopedLiveProp;
pub(crate) use classify::{classify_property, tlc_has_value};

pub(super) use split::{split_spec, vars_not_in_subscript};
/// Maximum steps performed by a single environment-aware level query
/// (`is_action_free_in` / `is_temporal_expr_in`) before stopping (`CODE-15`).
const MAX_LEVEL_QUERY_STEPS: usize = 65_536;

/// Resolved operator callee in `(ip, env)` (`CODE-08`: shared across level
/// queries and `liveness::Builder`).
pub(super) enum ResolvedOp<'a> {
    /// Ordinary user-defined operator (after cfg redirection, no cfg value override).
    Def { id: DefId, params: &'a [LocalId], body: &'a Expr, base_env: Env },
    /// Recursive function definition (`f[x \in S] == body`).
    Fn { id: DefId, bounds: &'a [Bound], body: &'a Expr, base_env: Env },
    /// Lexical closure (`LAMBDA` or captured `LET` operator).
    Lambda(&'a Arc<crate::env::Lambda>),
    /// Built-in operator (direct, via higher-order param, cfg constant, or def).
    Builtin(B),
    /// Value-overridden definition, constant table, `Pending`, or unresolved.
    Other,
}

/// Resolve `op` through cfg redirections, `.cfg` constant operator bindings,
/// and higher-order `Binding::Op` parameters in `env`.
pub(super) fn resolve_op<'a>(ip: &'a Interp, op: OpRef, env: &'a Env) -> ResolvedOp<'a> {
    let mut cur = op;
    for _ in 0..64 {
        match cur {
            OpRef::Def(d) => {
                if let Some((rd, body)) = ip.plain_op_body(d) {
                    let params = &ip.prog.defs[rd.idx()].params;
                    return ResolvedOp::Def { id: rd, params, body, base_env: ip.def_env(rd, env) };
                }
                let rd = ip.redirect_def(d);
                if ip.has_def_value(d) || ip.has_def_value(rd) {
                    return ResolvedOp::Other;
                }
                let def = &ip.prog.defs[rd.idx()];
                if let Some(b) = def.builtin {
                    return ResolvedOp::Builtin(b);
                }
                if let DefKind::Fn { bounds, body } = &def.kind {
                    return ResolvedOp::Fn { id: rd, bounds, body, base_env: ip.def_env(rd, env) };
                }
                return ResolvedOp::Other;
            }
            OpRef::Const(c) => match ip.const_op_ref(c) {
                Some(r) => cur = r,
                None => match ip.const_def(c) {
                    Some(d) => cur = OpRef::Def(d),
                    None => return ResolvedOp::Other,
                },
            },
            OpRef::Param(l) => match env.lookup(l) {
                Some(Binding::Op(OpVal::Ref(r))) => cur = *r,
                Some(Binding::Op(OpVal::Lambda(lam))) => return ResolvedOp::Lambda(lam),
                _ => return ResolvedOp::Other,
            },
            OpRef::Builtin(b) => return ResolvedOp::Builtin(b),
        }
    }
    ResolvedOp::Other
}

/// Bind formal operator `params` to actual `args` on top of `base_env`,
/// capturing `caller_env` for by-name arguments and operator values.
pub(super) fn bind_op_args(ip: &Interp, name: &str, params: &[LocalId], args: &[Expr], base_env: Env, caller_env: &Env) -> EResult<Env> {
    if params.len() != args.len() {
        return Err(EvalError::new(format!("wrong number of arguments for {name}")));
    }
    if params.is_empty() {
        return Ok(base_env);
    }
    let mut entries = Vec::with_capacity(params.len());
    for (p, a) in params.iter().zip(args) {
        let binding = if ip.prog.locals[p.idx()].arity > 0 {
            Binding::Op(ip.op_val(a, caller_env)?)
        } else if let Some(id) = ip.prog.expr_id(a) {
            Binding::Name(id, caller_env.clone())
        } else {
            Binding::Thunk(Arc::new(Thunk { expr: a.clone(), env: caller_env.clone(), memo: None }))
        };
        entries.push((*p, binding));
    }
    Ok(base_env.bind_all(entries))
}

/// What level construct [`LevelWalker`] searches for (`CODE-08`: shared
/// iterative traversal for `is_action_free_in`, `is_temporal_expr_in`, and
/// `has_unbound_local_in`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum LevelQuery {
    /// Any action-level or temporal construct (`Prime`, `Unchanged`, `Compose`,
    /// `BoxAction`, `AngleAction`, `Always`, `Eventually`, `LeadsTo`,
    /// `WhilePlus`, `Fairness`, `TemporalQuant`).
    ActionOrTemporal,
    /// Only temporal constructs (`Always`, `Eventually`, `LeadsTo`,
    /// `WhilePlus`, `Fairness`, `TemporalQuant`).
    Temporal,
    /// Any free `Local` or `OpRef::Param` not shadowed by an enclosing binder
    /// and not bound in `env`.
    UnboundLocal,
}

impl LevelQuery {
    fn matches_builtin(self, b: B) -> bool {
        match self {
            Self::ActionOrTemporal => {
                matches!(b, B::Prime | B::Unchanged | B::Compose | B::Always | B::Eventually | B::LeadsTo | B::WhilePlus)
            }
            Self::Temporal => matches!(b, B::Always | B::Eventually | B::LeadsTo | B::WhilePlus),
            Self::UnboundLocal => false,
        }
    }

    fn walks_all(self) -> bool {
        self != Self::Temporal
    }
}

/// Explicit heap-stack step for iterative environment-aware level queries,
/// keeping Rust stack usage `O(1)` across deep thunk chains (`CODE-15`).
enum LevelStep {
    Expr(Expr, Env),
    FinishClean { key: (usize, usize), env: Env, prev_cycle: bool },
    PopDef(DefId),
    PopLambda(usize),
    PopShadow(usize),
    RestoreShadowBase(usize),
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
            | ExprKind::At
    )
}

struct LevelWalker<'a> {
    ip: &'a Interp,
    mode: LevelQuery,
    init_defs: usize,
    seen_defs: &'a mut Vec<DefId>,
    seen_lambdas: Vec<usize>,
    shadowed: Vec<LocalId>,
    shadow_base: usize,
    /// `(Arc::as_ptr(&expr.kind), env.ptr_id())` pairs that completed cleanly
    /// without hitting any cycle, so repeated shared references (e.g. DAG
    /// definitions `B16 == B15 /\ B15` or shared thunks) skip in O(1).
    clean_pairs: HashSet<(usize, usize)>,
    /// Retains every non-empty `Env` whose `ptr_id()` is recorded in
    /// `clean_pairs` for the duration of `run()`, preventing allocator address
    /// reuse across temporary `bind_op_args` frames (`CODE-11`).
    kept_envs: HashMap<usize, Env>,
    hit_cycle: bool,
    stack: Vec<LevelStep>,
}

impl<'a> LevelWalker<'a> {
    fn new(ip: &'a Interp, e: &Expr, env: &Env, mode: LevelQuery, seen_defs: &'a mut Vec<DefId>) -> Self {
        let init_defs = seen_defs.len();
        Self {
            ip,
            mode,
            init_defs,
            seen_defs,
            seen_lambdas: Vec::new(),
            shadowed: Vec::new(),
            shadow_base: 0,
            clean_pairs: HashSet::new(),
            kept_envs: HashMap::new(),
            hit_cycle: false,
            stack: vec![LevelStep::Expr(e.clone(), env.clone())],
        }
    }

    fn push_scoped(&mut self, expr: Expr, env: Env, pop: Option<LevelStep>) {
        if let Some(p) = pop {
            self.stack.push(p);
        }
        self.stack.push(LevelStep::RestoreShadowBase(self.shadow_base));
        self.shadow_base = self.shadowed.len();
        self.stack.push(LevelStep::Expr(expr, env));
    }

    fn active_shadowed(&self) -> &[LocalId] {
        if self.mode == LevelQuery::UnboundLocal {
            &self.shadowed[..]
        } else {
            &self.shadowed[self.shadow_base..]
        }
    }

    fn push_bound<'b>(
        &mut self,
        sets: impl IntoIterator<Item = &'b Expr>,
        locals: impl IntoIterator<Item = LocalId>,
        body: &Expr,
        env: &Env,
    ) {
        // LIFO order: domain sets run after `PopShadow` restores the outer scope,
        // while `body` runs immediately with the new binders shadowed.
        for set in sets {
            self.stack.push(LevelStep::Expr(set.clone(), env.clone()));
        }
        self.stack.push(LevelStep::PopShadow(self.shadowed.len()));
        self.shadowed.extend(locals);
        self.stack.push(LevelStep::Expr(body.clone(), env.clone()));
    }

    fn push_fn_def(&mut self, id: DefId, bounds: &[Bound], body: &Expr, base_env: &Env) {
        self.seen_defs.push(id);
        self.stack.push(LevelStep::PopDef(id));
        self.stack.push(LevelStep::RestoreShadowBase(self.shadow_base));
        self.shadow_base = self.shadowed.len();
        self.push_bound(bounds.iter().map(|b| &b.set), bounds.iter().flat_map(|b| b.vars.locals().iter().copied()), body, base_env);
    }

    fn run(mut self) -> EResult<bool> {
        let mut steps: usize = 0;
        let mut out: EResult<bool> = Ok(false);
        while let Some(step) = self.stack.pop() {
            match step {
                LevelStep::FinishClean { key, env, prev_cycle } => {
                    if !self.hit_cycle {
                        if !env.is_empty() {
                            self.kept_envs.entry(key.1).or_insert(env);
                        }
                        self.clean_pairs.insert(key);
                    }
                    self.hit_cycle |= prev_cycle;
                }
                LevelStep::PopDef(d) => {
                    debug_assert_eq!(self.seen_defs.last(), Some(&d));
                    self.seen_defs.pop();
                }
                LevelStep::PopLambda(p) => {
                    debug_assert_eq!(self.seen_lambdas.last(), Some(&p));
                    self.seen_lambdas.pop();
                }
                LevelStep::PopShadow(len) => self.shadowed.truncate(len),
                LevelStep::RestoreShadowBase(base) => self.shadow_base = base,
                LevelStep::Expr(cur_e, cur_env) => {
                    steps += 1;
                    if steps > MAX_LEVEL_QUERY_STEPS || tlx_base::stack::low() {
                        out = Err(EvalError::at(
                            "TLC cannot handle the temporal formula because level analysis exceeds the maximum supported size.",
                            cur_e.span,
                        ));
                        break;
                    }
                    let cacheable = self.active_shadowed().is_empty() && !is_primitive_leaf(&cur_e.kind);
                    if cacheable {
                        let key = (Arc::as_ptr(&cur_e.kind) as usize, cur_env.ptr_id());
                        if self.clean_pairs.contains(&key) {
                            continue;
                        }
                        self.stack.push(LevelStep::FinishClean { key, env: cur_env.clone(), prev_cycle: self.hit_cycle });
                        self.hit_cycle = false;
                    }
                    if self.visit_expr(cur_e, cur_env) {
                        out = Ok(true);
                        break;
                    }
                }
            }
        }
        self.seen_defs.truncate(self.init_defs);
        out
    }

    fn visit_expr(&mut self, cur_e: Expr, cur_env: Env) -> bool {
        match &*cur_e.kind {
            ExprKind::Builtin { op: B::Enabled, args } => {
                if self.mode == LevelQuery::UnboundLocal {
                    for c in args {
                        self.stack.push(LevelStep::Expr(c.clone(), cur_env.clone()));
                    }
                }
                false
            }
            ExprKind::Builtin { op, .. } if self.mode.matches_builtin(*op) => true,
            ExprKind::Fairness { .. } | ExprKind::TemporalQuant { .. } if self.mode != LevelQuery::UnboundLocal => true,
            ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. } if self.mode != LevelQuery::UnboundLocal => {
                self.mode == LevelQuery::ActionOrTemporal
            }
            ExprKind::Local(l) => {
                if !self.active_shadowed().contains(l) {
                    match cur_env.lookup(*l) {
                        None if self.mode == LevelQuery::UnboundLocal => return true,
                        Some(b) => {
                            if let Some((target, target_env)) = b.by_name(&self.ip.prog) {
                                self.push_scoped(target.clone(), target_env.clone(), None);
                            }
                        }
                        None => {}
                    }
                }
                false
            }
            ExprKind::Const(c) => {
                self.visit_const(*c);
                false
            }
            ExprKind::Apply { op, args } => self.visit_apply(*op, args, &cur_env),
            ExprKind::OpArg(op) => self.visit_op_arg(*op, &cur_env),
            ExprKind::Let { body, .. } => {
                self.stack.push(LevelStep::Expr(body.clone(), cur_env));
                false
            }
            ExprKind::And(es) | ExprKind::Or(es) => {
                for c in es {
                    self.stack.push(LevelStep::Expr(c.clone(), cur_env.clone()));
                }
                false
            }
            ExprKind::Builtin { op, args } => {
                if self.mode.walks_all() || matches!(op, B::Not | B::Implies | B::Equiv) {
                    for c in args {
                        self.stack.push(LevelStep::Expr(c.clone(), cur_env.clone()));
                    }
                }
                false
            }
            ExprKind::If { cond, then, els } => {
                self.stack.push(LevelStep::Expr(els.clone(), cur_env.clone()));
                self.stack.push(LevelStep::Expr(then.clone(), cur_env.clone()));
                self.stack.push(LevelStep::Expr(cond.clone(), cur_env));
                false
            }
            ExprKind::Case { arms, other } => {
                if let Some(o) = other {
                    self.stack.push(LevelStep::Expr(o.clone(), cur_env.clone()));
                }
                for (g, b) in arms {
                    self.stack.push(LevelStep::Expr(b.clone(), cur_env.clone()));
                    self.stack.push(LevelStep::Expr(g.clone(), cur_env.clone()));
                }
                false
            }
            ExprKind::Quant { bounds, body, .. } => {
                let sets: &[Bound] = if self.mode.walks_all() { bounds.as_slice() } else { &[] };
                self.push_bound(sets.iter().map(|b| &b.set), bounds.iter().flat_map(|b| b.vars.locals().iter().copied()), body, &cur_env);
                false
            }
            ExprKind::Lambda { params, body } => {
                self.push_bound(std::iter::empty(), params.iter().copied(), body, &cur_env);
                false
            }
            _ if self.mode == LevelQuery::Temporal => false,
            ExprKind::FnConstruct { bounds, body } => {
                self.push_bound(bounds.iter().map(|b| &b.set), bounds.iter().flat_map(|b| b.vars.locals().iter().copied()), body, &cur_env);
                false
            }
            ExprKind::SetMap { expr, bounds } => {
                self.push_bound(bounds.iter().map(|b| &b.set), bounds.iter().flat_map(|b| b.vars.locals().iter().copied()), expr, &cur_env);
                false
            }
            ExprKind::SetFilter { bound, pred } => {
                self.push_bound(std::iter::once(&bound.set), bound.vars.locals().iter().copied(), pred, &cur_env);
                false
            }
            ExprKind::Choose { vars, set, body } => {
                self.push_bound(set.iter(), vars.locals().iter().copied(), body, &cur_env);
                false
            }
            ExprKind::QuantUnbounded { vars, body, .. } => {
                self.push_bound(std::iter::empty(), vars.iter().copied(), body, &cur_env);
                false
            }
            _ => {
                tlx_sema::visit::children(&cur_e, &mut |c| {
                    self.stack.push(LevelStep::Expr(c.clone(), cur_env.clone()));
                });
                false
            }
        }
    }

    fn visit_const(&mut self, c: ConstId) {
        let Some(d) = self.ip.const_def(c) else { return };
        match resolve_op(self.ip, OpRef::Def(d), &Env::EMPTY) {
            ResolvedOp::Def { id, params: [], body, base_env } => {
                if self.seen_defs.contains(&id) {
                    self.hit_cycle = true;
                } else {
                    self.seen_defs.push(id);
                    self.push_scoped(body.clone(), base_env, Some(LevelStep::PopDef(id)));
                }
            }
            ResolvedOp::Fn { id, bounds, body, base_env } if self.mode.walks_all() => {
                if self.seen_defs.contains(&id) {
                    self.hit_cycle = true;
                } else {
                    self.push_fn_def(id, bounds, body, &base_env);
                }
            }
            _ => {}
        }
    }

    fn visit_apply(&mut self, op: OpRef, args: &[Expr], cur_env: &Env) -> bool {
        if self.mode == LevelQuery::UnboundLocal {
            if let OpRef::Param(l) = op {
                if !self.active_shadowed().contains(&l) && cur_env.lookup(l).is_none() {
                    return true;
                }
            }
        }
        match resolve_op(self.ip, op, cur_env) {
            ResolvedOp::Builtin(B::Enabled) => {
                if self.mode == LevelQuery::UnboundLocal {
                    for a in args {
                        self.stack.push(LevelStep::Expr(a.clone(), cur_env.clone()));
                    }
                }
                false
            }
            ResolvedOp::Builtin(b) if self.mode.matches_builtin(b) => true,
            ResolvedOp::Builtin(b) => {
                if self.mode.walks_all() || matches!(b, B::Not | B::Implies | B::Equiv) {
                    for a in args {
                        self.stack.push(LevelStep::Expr(a.clone(), cur_env.clone()));
                    }
                }
                false
            }
            ResolvedOp::Def { id, params, body, base_env } => {
                if self.seen_defs.contains(&id) {
                    self.hit_cycle = true;
                } else {
                    let name = &self.ip.prog.defs[id.idx()].name;
                    if let Ok(env2) = bind_op_args(self.ip, name, params, args, base_env, cur_env) {
                        self.seen_defs.push(id);
                        self.push_scoped(body.clone(), env2, Some(LevelStep::PopDef(id)));
                        return false;
                    }
                }
                for a in args {
                    self.stack.push(LevelStep::Expr(a.clone(), cur_env.clone()));
                }
                false
            }
            ResolvedOp::Fn { id, bounds, body, base_env } => {
                for a in args {
                    self.stack.push(LevelStep::Expr(a.clone(), cur_env.clone()));
                }
                if self.mode.walks_all() {
                    if self.seen_defs.contains(&id) {
                        self.hit_cycle = true;
                    } else {
                        self.push_fn_def(id, bounds, body, &base_env);
                    }
                }
                false
            }
            ResolvedOp::Lambda(lam) => {
                let lam_ptr = Arc::as_ptr(lam) as usize;
                if self.seen_lambdas.contains(&lam_ptr) {
                    self.hit_cycle = true;
                } else if let Ok(env2) = bind_op_args(self.ip, "LAMBDA", &lam.params, args, lam.env.clone(), cur_env) {
                    self.seen_lambdas.push(lam_ptr);
                    self.push_scoped(lam.body.clone(), env2, Some(LevelStep::PopLambda(lam_ptr)));
                    return false;
                }
                for a in args {
                    self.stack.push(LevelStep::Expr(a.clone(), cur_env.clone()));
                }
                false
            }
            ResolvedOp::Other => {
                for a in args {
                    self.stack.push(LevelStep::Expr(a.clone(), cur_env.clone()));
                }
                false
            }
        }
    }

    fn visit_op_arg(&mut self, op: OpRef, cur_env: &Env) -> bool {
        if self.mode == LevelQuery::UnboundLocal {
            if let OpRef::Param(l) = op {
                if !self.active_shadowed().contains(&l) && cur_env.lookup(l).is_none() {
                    return true;
                }
            }
        }
        match resolve_op(self.ip, op, cur_env) {
            ResolvedOp::Builtin(b) if self.mode.matches_builtin(b) => true,
            ResolvedOp::Def { id, params, body, base_env } => {
                if self.seen_defs.contains(&id) {
                    self.hit_cycle = true;
                } else {
                    self.seen_defs.push(id);
                    self.stack.push(LevelStep::PopDef(id));
                    self.stack.push(LevelStep::RestoreShadowBase(self.shadow_base));
                    self.shadow_base = self.shadowed.len();
                    self.push_bound(std::iter::empty(), params.iter().copied(), body, &base_env);
                }
                false
            }
            ResolvedOp::Fn { id, bounds, body, base_env } if self.mode.walks_all() => {
                if self.seen_defs.contains(&id) {
                    self.hit_cycle = true;
                } else {
                    self.push_fn_def(id, bounds, body, &base_env);
                }
                false
            }
            ResolvedOp::Lambda(lam) => {
                let lam_ptr = Arc::as_ptr(lam) as usize;
                if self.seen_lambdas.contains(&lam_ptr) {
                    self.hit_cycle = true;
                } else {
                    self.seen_lambdas.push(lam_ptr);
                    self.stack.push(LevelStep::PopLambda(lam_ptr));
                    self.stack.push(LevelStep::RestoreShadowBase(self.shadow_base));
                    self.shadow_base = self.shadowed.len();
                    self.push_bound(std::iter::empty(), lam.params.iter().copied(), &lam.body, &lam.env);
                }
                false
            }
            _ => false,
        }
    }
}

/// Whether `e` contains no primes, actions or temporal operators (`seen`:
/// definitions already being looked through).
fn is_state_level(ip: &Interp, e: &Expr, seen: &mut Vec<DefId>) -> bool {
    matches!(LevelWalker::new(ip, e, &Env::EMPTY, LevelQuery::ActionOrTemporal, seen).run(), Ok(false))
}

/// A state predicate in `env`: no primes, actions or temporal operators.
/// Returns `Err` if level analysis hits `MAX_LEVEL_QUERY_STEPS` undecided.
pub(crate) fn try_is_action_free_in(ip: &Interp, e: &Expr, env: &Env) -> EResult<bool> {
    LevelWalker::new(ip, e, env, LevelQuery::ActionOrTemporal, &mut Vec::new()).run().map(|found| !found)
}

/// A state predicate in `env`: no primes, actions or temporal operators.
pub(super) fn is_action_free_in(ip: &Interp, e: &Expr, env: &Env) -> bool {
    try_is_action_free_in(ip, e, env).unwrap_or(false)
}

/// A state predicate: no primes, actions or temporal operators.
pub(super) fn is_action_free(ip: &Interp, e: &Expr) -> bool {
    is_action_free_in(ip, e, &Env::EMPTY)
}

/// Whether `e` in `env` contains temporal operators (chasing `Local`,
/// `OpRef::Param`, `OpRef::Const`, and `ExprKind::Case`).
/// Returns `Err` if level analysis hits `MAX_LEVEL_QUERY_STEPS` undecided.
pub(super) fn try_is_temporal_expr_in(ip: &Interp, e: &Expr, env: &Env) -> EResult<bool> {
    LevelWalker::new(ip, e, env, LevelQuery::Temporal, &mut Vec::new()).run()
}

/// Whether `e` in `env` contains temporal operators (chasing `Local`,
/// `OpRef::Param`, `OpRef::Const`, and `ExprKind::Case`).
pub(super) fn is_temporal_expr_in(ip: &Interp, e: &Expr, env: &Env) -> bool {
    try_is_temporal_expr_in(ip, e, env).unwrap_or(false)
}

/// Whether `e` contains temporal operators (through definitions).
pub(super) fn is_temporal_expr(ip: &Interp, e: &Expr) -> bool {
    is_temporal_expr_in(ip, e, &Env::EMPTY)
}

/// Whether `e` in `env` references any free `Local` or operator parameter not
/// bound in `env` or shadowed by an inner binder. Fails closed (`true`) when
/// analysis exceeds `MAX_LEVEL_QUERY_STEPS`.
fn has_unbound_local_in(ip: &Interp, e: &Expr, env: &Env) -> bool {
    !matches!(LevelWalker::new(ip, e, env, LevelQuery::UnboundLocal, &mut Vec::new()).run(), Ok(false))
}

/// Whether a quantifier bound domain `set` is syntactically constant and closed
/// in `env` (no state/action/temporal references, no effects, and no unbound
/// outer-quantifier locals).
fn is_closed_const_bound_set(ip: &Interp, set: &Expr, env: &Env) -> bool {
    is_action_free_in(ip, set, env)
        && !is_temporal_expr_in(ip, set, env)
        && ip.is_constant_in(set, env)
        && !has_unbound_local_in(ip, set, env)
}

/// Result of probing a quantifier's bound domains in `Ctx::NONE` (empty state).
pub(super) enum ConstBoundsProbe {
    /// At least one bound domain evaluated to empty after evaluating every
    /// bound domain left-to-right.
    Empty,
    /// All bound domains are non-empty enumerable sets (`total`: product
    /// cardinality when `compute_details` is set and bounded by `usize::MAX`).
    NonEmpty { total: Option<usize> },
    /// Probing stopped on the active deterministic evaluation-step fuel budget.
    Incomplete,
    /// A non-empty closed constant `BoundVars::Tuple` domain failed element
    /// destructuring in `Ctx::NONE` (TLC `SpecProcessor.processConfigProps`
    /// `ContextEnumerator.nextElement()` startup evaluation error).
    ConstError(EvalError),
    /// A bound domain could not be evaluated or validated in `Ctx::NONE`
    /// because it depends on state/action/effects or an unbound outer local, or
    /// its evaluation/enumeration failed and must be deferred to runtime leaf
    /// checking (TLC ignores `contexts(...)` failures and falls back to a leaf).
    Failed,
}

fn classify_tuple_bind_err(ip: &Interp, set: &Expr, env: &Env, err: EvalError) -> ConstBoundsProbe {
    if err.is_fuel_exhausted() {
        ConstBoundsProbe::Incomplete
    } else if !err.is_speculative_abort() && is_closed_const_bound_set(ip, set, env) {
        ConstBoundsProbe::ConstError(err.with_config(ConfigErrorKind::Eval))
    } else {
        ConstBoundsProbe::Failed
    }
}

/// Evaluate every bound domain of `bounds` in `Ctx::NONE` (without effects),
/// left-to-right, before checking emptiness, matching TLC's `ContextEnumerator`.
///
/// Refuses speculative probing when any bound domain expression (or captured
/// `env` binding) may transitively evaluate an effectful builtin (`IOExec`,
/// `TLCSet`, `PrintT`, ...), while still permitting pure state/action
/// constructs (`ENABLED`, primes, subscripted actions) even when unrelated
/// definitions in the module use effects.
///
/// Domain evaluation/enumeration failures other than fuel exhaustion return
/// `Failed`, matching TLC's `SpecProcessor.processConfigProps` fallback to the
/// quantified leaf. When `compute_details` is `true`, also computes the bounded
/// product cardinality and validates `BoundVars::Tuple` element shapes when all
/// domains are non-empty (used by `classify::probe_forall`). When `false`, skips
/// streamed cardinality computation and post-emptiness tuple validation so
/// non-empty bounds return in `O(1)` (used by `liveness::Builder::formula`).
pub(super) fn probe_const_bounds(ip: &Arc<Interp>, bounds: &[Bound], env: &Env, compute_details: bool) -> ConstBoundsProbe {
    if bounds.is_empty() || exprs_may_have_effects(ip, bounds.iter().map(|b| b.set.clone()), env) {
        return ConstBoundsProbe::Failed;
    }
    ip.without_effects(|| -> ConstBoundsProbe {
        let mut any_empty = false;
        let mut total: Option<usize> = compute_details.then_some(1);
        let mut domains: Vec<(&BoundVars, &Expr, crate::eval::BoundElems)> =
            if compute_details { Vec::with_capacity(bounds.len()) } else { Vec::new() };
        let mul_slots =
            |total: Option<usize>, len: usize, slots: usize| -> Option<usize> { (0..slots).try_fold(total?, |t, _| t.checked_mul(len)) };
        for b in bounds {
            let elems = match ip.bound_elems(&b.set, env, &Ctx::NONE) {
                Ok(e) => e,
                Err(err) if err.is_fuel_exhausted() => return ConstBoundsProbe::Incomplete,
                Err(_) => return ConstBoundsProbe::Failed,
            };
            let slots = match &b.vars {
                BoundVars::Many(ls) => ls.len(),
                BoundVars::Tuple(_) => 1,
            };
            match &elems {
                crate::eval::BoundElems::Elems(e) => {
                    if e.is_empty() {
                        any_empty = true;
                    } else if !any_empty {
                        total = mul_slots(total, e.len(), slots);
                    }
                }
                crate::eval::BoundElems::Stream(v) => {
                    let empty = match tlx_value::ops::for_each_enumerated(v, &mut |_| Ok(false)) {
                        Ok(empty) => empty,
                        Err(_) if tlx_value::fuel::is_exhausted() => return ConstBoundsProbe::Incomplete,
                        Err(_) => return ConstBoundsProbe::Failed,
                    };
                    if empty {
                        any_empty = true;
                    } else if !any_empty && total.is_some() {
                        let card = match tlx_value::ops::cardinality(v) {
                            Ok(c) => usize::try_from(c).ok(),
                            Err(_) if tlx_value::fuel::is_exhausted() => return ConstBoundsProbe::Incomplete,
                            Err(_) => None,
                        };
                        total = card.and_then(|c| mul_slots(total, c, slots));
                    }
                }
            }
            if compute_details {
                domains.push((&b.vars, &b.set, elems));
            }
        }
        if any_empty {
            return ConstBoundsProbe::Empty;
        }
        if compute_details {
            let budgeted = crate::interp::eval_fuel_active();
            for (vars, set, elems) in &domains {
                if !matches!(vars, BoundVars::Tuple(_)) {
                    continue;
                }
                match elems {
                    crate::eval::BoundElems::Elems(e) => {
                        for i in 0..e.len() {
                            if budgeted {
                                if let Err(err) = crate::interp::tick_eval_fuel() {
                                    return classify_tuple_bind_err(ip, set, env, err);
                                }
                            }
                            if let Err(err) = ip.bind_bound_vars(vars, e.get(i), env) {
                                return classify_tuple_bind_err(ip, set, env, err);
                            }
                        }
                    }
                    crate::eval::BoundElems::Stream(v) => {
                        let mut bind_err: Option<EvalError> = None;
                        let r = tlx_value::ops::for_each_enumerated(v, &mut |elem| match ip.bind_bound_vars(vars, elem, env) {
                            Ok(_) => Ok(true),
                            Err(err) => {
                                bind_err = Some(err);
                                Ok(false)
                            }
                        });
                        if let Some(err) = bind_err {
                            return classify_tuple_bind_err(ip, set, env, err);
                        }
                        if let Err(err) = r {
                            if tlx_value::fuel::is_exhausted() {
                                return ConstBoundsProbe::Incomplete;
                            }
                            return classify_tuple_bind_err(ip, set, env, err.into());
                        }
                    }
                }
            }
        }
        ConstBoundsProbe::NonEmpty { total }
    })
}

/// Whether `e` (looking through definitions) contains temporal operators.
fn is_temporal(ip: &Interp, e: &Expr) -> bool {
    is_temporal_expr_in(ip, e, &Env::EMPTY)
}

/// Whether any expression in `exprs` (in `env`) may transitively evaluate an
/// effectful builtin (`IOExec`, `TLCSet`, `TLCGet`, `Print`, `RandomElement`,
/// ...), while permitting pure state/action constructs such as `ENABLED`,
/// primes, and subscripted actions even when unrelated module definitions use
/// effects.
pub(super) fn exprs_may_have_effects(ip: &Interp, exprs: impl IntoIterator<Item = Expr>, env: &Env) -> bool {
    ip.program_has_effects && ip.reaches_builtin(exprs.into_iter().collect(), &[env], |op| ip.is_effectful_builtin(op))
}

/// Whether any expression in `stack` or operator/thunk binding in `envs`
/// transitively reaches a builtin matching `matches_builtin` (or an unresolved
/// `DefKind::Pending` or lazy-callable value).
pub(super) fn reaches_builtin(ip: &Interp, stack: Vec<Expr>, envs: &[&Env], matches_builtin: impl FnMut(B) -> bool) -> bool {
    ip.reaches_builtin(stack, envs, matches_builtin)
}

impl super::InterpModel {
    /// Whether checking the invariants may evaluate volatile builtins (then
    /// every check counts, see `Model::invariant_key`).
    pub fn invariants_volatile(&self) -> bool {
        reaches_builtin(&self.ip, self.invariants.clone(), &[], |op| self.ip.is_effectful_builtin(op))
    }

    /// Expressions evaluated during state expansion (actions, constraints,
    /// invariants, action properties, and `VIEW`).
    fn step_roots(&self, extra_cap: usize) -> Vec<Expr> {
        let mut roots = Vec::with_capacity(
            extra_cap
                + self.actions.len()
                + self.constraints.len()
                + self.action_constraints.len()
                + self.invariants.len()
                + self.action_props.len()
                + usize::from(self.view.is_some()),
        );
        roots.extend(self.actions.iter().map(|a| a.expr.clone()));
        for es in [&self.constraints, &self.action_constraints, &self.invariants, &self.action_props] {
            roots.extend(es.iter().cloned());
        }
        roots.extend(self.view.iter().cloned());
        roots
    }

    /// Whether the search (`Init`, actions, constraints, invariants, action
    /// properties, or `VIEW`) may evaluate volatile builtins (random choices,
    /// `TLCGet`/`TLCSet` registers, printing, files, `IOExec`).
    pub fn search_is_volatile(&self) -> bool {
        let mut roots = self.step_roots(1);
        roots.push(self.init.clone());
        let envs: Vec<&Env> = self.actions.iter().map(|a| &a.env).collect();
        reaches_builtin(&self.ip, roots, &envs, |op| self.ip.is_effectful_builtin(op))
    }

    /// Whether state-expansion steps (actions, constraints, action constraints,
    /// invariants, action properties, or `VIEW`) may evaluate any effectful
    /// builtin or action composition (`\cdot`, which mutates `extra_generated`).
    pub(super) fn step_has_effects_or_compose(&self) -> bool {
        let roots = self.step_roots(0);
        let envs: Vec<&Env> = self.actions.iter().map(|a| &a.env).collect();
        reaches_builtin(&self.ip, roots, &envs, |op| self.ip.is_effectful_builtin(op) || op == B::Compose)
    }
}

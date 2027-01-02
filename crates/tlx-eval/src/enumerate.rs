//! Init / Next state enumeration, following TLC's algorithm
//! (tlc-semantics.md §5.2–5.3): conjuncts are processed left to right over a
//! partially assigned target state; `x' = e` / `x' \in S` / `x' \subseteq S`
//! with x' unassigned are assignments, everything else is a test.
//!
//! `go_inner` is the exhaustive state machine over expression kinds; the
//! larger binder and assignment helpers live in `binders` (`\E`, `\A`,
//! `IF/THEN/ELSE`, `CASE`, `LET`, and lazily represented function calls) and
//! `assign` (the assignment-shaped built-ins), while connectives, operator
//! expansion, `UNCHANGED`/`[A]_e`/`<<A>>_e`, and `A \cdot B` live here.

mod assign;
mod binders;
#[cfg(test)]
mod split_tests;

pub(crate) use binders::would_leading_test_filter;

use std::rc::Rc;
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_value::{order, Value};

use crate::env::{Binding, Env, OpVal};
use crate::error::{EResult, EvalError};
use crate::eval::{next_state_frame_id, BoundElems, Ctx, DefCache, StateMemo, StateOrigin};
use crate::interp::Interp;

/// The evaluation context over a partial target state `s1`: Init when there
/// is no current state, otherwise an action context memoizing over `origin.s0`.
fn ctx_over<'b>(origin: Option<StateOrigin<'b>>, s1: &'b [Option<Value>], cache: &'b DefCache<'b>, frame_id: u64) -> Ctx<'b> {
    match origin {
        None => Ctx::init_in_frame(s1, frame_id),
        Some(origin) => Ctx::action_in_frame(origin, s1, cache, frame_id),
    }
}

/// A pending conjunct.
#[derive(Clone, Copy)]
enum Item<'c> {
    Expr(&'c Expr, &'c Env),
    /// From `<<A>>_e`: e must change.
    MustChange(&'c Expr, &'c Env),
    /// `UNCHANGED e` (an element of `UNCHANGED <<...>>`).
    Unchanged(&'c Expr, &'c Env),
}

/// Consecutive pending conjuncts of one kind.
#[derive(Clone, Copy)]
enum Seg<'c> {
    /// Conjuncts in one environment.
    Conj(&'c [Expr], &'c Env),
    /// One body in several environments (an expanded `\A`).
    Forall(&'c Expr, &'c [Env]),
    /// `UNCHANGED e` for each expression (`UNCHANGED <<...>>`).
    Unchanged(&'c [Expr], &'c Env),
    /// The same, last expression first.
    UnchangedRev(&'c [Expr], &'c Env),
    MustChange(&'c Expr, &'c Env),
}

impl<'c> Seg<'c> {
    /// The first conjunct and the rest of the segment (None when empty).
    fn split_first(self) -> Option<(Item<'c>, Option<Seg<'c>>)> {
        Some(match self {
            Seg::Conj(es, env) => {
                let (e, r) = es.split_first()?;
                (Item::Expr(e, env), Some(Seg::Conj(r, env)))
            }
            Seg::Forall(body, envs) => {
                let (env, r) = envs.split_first()?;
                (Item::Expr(body, env), Some(Seg::Forall(body, r)))
            }
            Seg::Unchanged(es, env) => {
                let (e, r) = es.split_first()?;
                (Item::Unchanged(e, env), Some(Seg::Unchanged(r, env)))
            }
            Seg::UnchangedRev(es, env) => {
                let (e, r) = es.split_last()?;
                (Item::Unchanged(e, env), Some(Seg::UnchangedRev(r, env)))
            }
            Seg::MustChange(e, env) => (Item::MustChange(e, env), None),
        })
    }
}

/// The continuation: the conjuncts still to process, next one first. It
/// lives on the stack, borrowing the expressions being enumerated.
#[derive(Clone, Copy, Default)]
struct Cont<'c> {
    seg: Option<Seg<'c>>,
    rest: Option<&'c Cont<'c>>,
}

impl<'c> Cont<'c> {
    /// `seg`, then `rest`.
    fn push(seg: Seg<'c>, rest: &'c Cont<'c>) -> Cont<'c> {
        Cont { seg: Some(seg), rest: Some(rest) }
    }

    /// The next conjunct and the continuation after it.
    fn next(&self) -> Option<(Item<'c>, Cont<'c>)> {
        let mut cur = *self;
        loop {
            if let Some((item, tail)) = cur.seg.and_then(Seg::split_first) {
                return Some((item, Cont { seg: tail, rest: cur.rest }));
            }
            cur = *cur.rest?;
        }
    }
}

/// Emits a complete target state; returns false to stop enumeration.
pub type Emit<'a> = dyn FnMut(&[Option<Value>]) -> EResult<bool> + 'a;

/// Enumeration from one current state (or of Init). The enumeration methods
/// return `Ok(false)` once `emit` asked to stop.
pub(crate) struct Enumerator<'a> {
    ip: &'a Arc<Interp>,
    /// The state the action is enumerated from (None when enumerating Init),
    /// with its level and whether it was shifted from the enclosing context.
    origin: Option<StateOrigin<'a>>,
    /// Target state being built. Every mutation or backtrack goes through
    /// `replace_var` / `replace_s1` / `clear_s1` / `resize_s1_for_enabled` so
    /// `frame_id` always advances monotonically.
    s1: Vec<Option<Value>>,
    /// Monotonic `Ctx::state_frame_id` of the current `(origin, s1)`
    /// valuation, bumped on every `s1` mutation or backtrack.
    frame_id: u64,
    /// The variables of `s1` without a value.
    unassigned: usize,
    emit: &'a mut Emit<'a>,
    /// Memo of state-level definitions over `origin.s0` (unprimed reads only:
    /// the next state is partial).
    cache: Rc<DefCache<'static>>,
    /// Generation mode (TLC's `-generate`): alternatives are tried in a
    /// random order until the action has a successor (TLC's
    /// `Tool.probabilistic`; see `tlx_runtime::live::generating`).
    random: bool,
    /// Evaluating `ENABLED` (only whether there is a successor matters).
    enabled: bool,
    /// Enumerating the successors of a state for the search: the
    /// intermediate states of an action composition count as generated
    /// (TLC counts them only there: `nss.incrementStatesGenerated` is a
    /// no-op for the state vectors of nested compositions and of ENABLED).
    count_composed: bool,
    /// Complete assignments rejected by the conjuncts after them (see
    /// `cont_all_assigned`).
    rejected: u64,
}

thread_local! {
    /// Target-state buffers of finished enumerations, for the next ones
    /// (an enumeration per action and state).
    static TARGETS: std::cell::RefCell<Vec<Vec<Option<Value>>>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// A target state of `n` unassigned variables.
fn target_buffer(n: usize) -> Vec<Option<Value>> {
    let mut v = TARGETS.with(|t| t.borrow_mut().pop()).unwrap_or_default();
    v.clear();
    v.resize(n, None);
    v
}

impl Drop for Enumerator<'_> {
    fn drop(&mut self) {
        let mut v = std::mem::take(&mut self.s1);
        v.clear();
        TARGETS.with(|t| {
            let mut t = t.borrow_mut();
            if t.len() < 8 {
                t.push(v);
            }
        });
    }
}

impl<'a> Enumerator<'a> {
    pub(crate) fn new(ip: &'a Arc<Interp>, origin: Option<StateOrigin<'a>>, emit: &'a mut Emit<'a>) -> Enumerator<'a> {
        Enumerator::with_cache(ip, origin, emit, DefCache::unprimed())
    }

    /// An enumerator whose definition memo of `origin.s0` is `cache` (only its
    /// unprimed part is used: the next state is partial).
    pub(crate) fn with_cache(
        ip: &'a Arc<Interp>,
        origin: Option<StateOrigin<'a>>,
        emit: &'a mut Emit<'a>,
        cache: DefCache<'static>,
    ) -> Enumerator<'a> {
        let n = ip.prog.vars.len();
        Enumerator {
            ip,
            origin,
            s1: target_buffer(n),
            frame_id: next_state_frame_id(),
            unassigned: n,
            emit,
            cache: Rc::new(cache),
            random: false,
            enabled: false,
            count_composed: false,
            rejected: 0,
        }
    }

    /// Replace `self.s1[v]` and advance `self.frame_id` monotonically.
    #[inline]
    fn replace_var(&mut self, v: VarId, val: Option<Value>) -> Option<Value> {
        self.frame_id = next_state_frame_id();
        std::mem::replace(&mut self.s1[v.idx()], val)
    }

    /// Swap the entire `self.s1` buffer and `self.unassigned` count, advancing
    /// `self.frame_id` monotonically (`compose` merge and backtrack).
    #[inline]
    pub(super) fn replace_s1(&mut self, next: Vec<Option<Value>>, unassigned: usize) -> (Vec<Option<Value>>, usize) {
        self.frame_id = next_state_frame_id();
        (std::mem::replace(&mut self.s1, next), std::mem::replace(&mut self.unassigned, unassigned))
    }

    /// Clear `self.s1` back to all-unassigned for a fresh action run and
    /// advance `self.frame_id` monotonically.
    #[inline]
    fn clear_s1(&mut self) {
        self.s1.iter_mut().for_each(|v| *v = None);
        self.unassigned = self.s1.len();
        self.frame_id = next_state_frame_id();
    }

    /// Resize `self.s1` to include `InstVar` slots for `ENABLED` and advance
    /// `self.frame_id` monotonically.
    #[inline]
    fn resize_s1_for_enabled(&mut self, len: usize) {
        self.s1.resize(len, None);
        self.unassigned = self.s1.iter().filter(|v| v.is_none()).count();
        self.frame_id = next_state_frame_id();
    }

    /// Try the alternatives `alts` in a random order (generation mode) until
    /// one leaves the action with a successor.
    fn try_randomly<T>(&mut self, mut alts: Vec<T>, mut f: impl FnMut(&mut Self, T) -> EResult<bool>) -> EResult<bool> {
        while !alts.is_empty() {
            let x = alts.swap_remove(tlx_runtime::live::gen_below(alts.len()));
            if !f(self, x)? {
                return Ok(false);
            }
            if tlx_runtime::live::has_states() {
                break;
            }
        }
        Ok(true)
    }

    pub(crate) fn run(&mut self, e: &Expr, env: &Env) -> EResult<bool> {
        self.go(e, env, &Cont::default())
    }

    fn init(&self) -> bool {
        self.origin.is_none()
    }

    /// Evaluation context over the current partial target state.
    fn cx(&self) -> Ctx<'_> {
        ctx_over(self.origin, &self.s1, &self.cache, self.frame_id)
    }

    fn eval(&self, e: &Expr, env: &Env) -> EResult<Value> {
        self.ip.eval(e, env, &self.cx())
    }

    fn eval_bool(&self, e: &Expr, env: &Env) -> EResult<bool> {
        self.ip.eval_bool(e, env, &self.cx())
    }

    /// `e' = e` over the current partial target state (Next only).
    fn is_unchanged(&self, e: &Expr, env: &Env) -> EResult<bool> {
        debug_assert!(self.origin.is_some());
        self.ip.unchanged(e, env, &self.cx())
    }

    /// Continue with the pending conjuncts `k`; emit when none is left.
    fn cont(&mut self, k: &Cont) -> EResult<bool> {
        let Some((item, rest)) = k.next() else {
            return (self.emit)(&self.s1);
        };
        // TLC (getNextStatesAllAssigned, and getInitStates for the initial
        // states): once every (primed) variable is assigned, the remaining
        // conjuncts are only evaluated as predicates, so later
        // disjunctions/existentials do not produce duplicates.
        if self.unassigned == 0 {
            return self.cont_all_assigned(item, rest);
        }
        match item {
            Item::Expr(e, env) => self.go(e, env, &rest),
            Item::Unchanged(e, env) => self.unchanged(e, env, &rest).map_err(|err| err.with_span(e.span)),
            Item::MustChange(e, env) => {
                if self.is_unchanged(e, env)? {
                    Ok(true)
                } else {
                    self.cont(&rest)
                }
            }
        }
    }

    /// The pending conjuncts (`item`, then `rest`) as predicates over the
    /// complete target state.
    fn cont_all_assigned(&mut self, item: Item, rest: Cont) -> EResult<bool> {
        let mut next = Some((item, rest));
        while let Some((item, rest)) = next {
            let ok = match item {
                Item::Expr(e, env) => self.eval_bool(e, env).map_err(|err| err.with_span(e.span))?,
                Item::MustChange(e, env) => !self.is_unchanged(e, env)?,
                Item::Unchanged(e, env) => self.is_unchanged(e, env).map_err(|err| err.with_span(e.span))?,
            };
            if !ok {
                // (TLC counts these for the coverage of Init.)
                self.rejected += 1;
                return Ok(true);
            }
            next = rest.next();
        }
        (self.emit)(&self.s1)
    }

    fn assign(&mut self, v: VarId, val: Value, k: &Cont) -> EResult<bool> {
        let old = self.replace_var(v, Some(val));
        let fresh = old.is_none();
        self.unassigned -= fresh as usize;
        let r = self.cont(k);
        self.replace_var(v, old);
        self.unassigned += fresh as usize;
        r
    }

    /// Assign each of `vals` to `v` in turn (in generation mode: in a random
    /// order, until the action has a successor).
    fn assign_each(&mut self, v: VarId, vals: Vec<Value>, k: &Cont) -> EResult<bool> {
        if self.random {
            return self.try_randomly(vals, |en, x| en.assign(v, x, k));
        }
        for x in vals {
            if !self.assign(v, x, k)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The variable `e` denotes syntactically (through call-by-name params and
    /// 0-ary definitions).
    fn var_of(&self, e: &Expr, env: &Env) -> Option<VarId> {
        match &*e.kind {
            ExprKind::Var(v) => Some(*v),
            // (Only in an ENABLED whose partial state has its slot.)
            ExprKind::InstVar { slot, .. } => Some(self.ip.inst_var(*slot)).filter(|v| v.idx() < self.s1.len()),
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(b) if b.by_name(&self.ip.prog).is_some() => {
                    let (e, env) = b.by_name(&self.ip.prog).unwrap();
                    self.var_of(e, env)
                }
                _ => None,
            },
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let (_, body) = self.ip.plain_op_body(*d)?;
                self.var_of(body, env)
            }
            // TLC's getVar and getPrimedVar look through LET.
            ExprKind::Let { body, .. } => self.var_of(body, env),
            _ => None,
        }
    }

    /// The (bounds, body, environment) of a lazily represented function denoted
    /// syntactically by `f` (through 0-ary definitions and call-by-name params).
    fn lambda_of(&self, f: &Expr, env: &Env) -> Option<(Vec<Bound>, Expr, Env)> {
        self.lambda_of_at(f, env, 0)
    }

    fn lambda_of_at(&self, f: &Expr, env: &Env, depth: usize) -> Option<(Vec<Bound>, Expr, Env)> {
        if depth >= 16 {
            return None;
        }
        match &*f.kind {
            ExprKind::FnConstruct { bounds, body } => Some((bounds.clone(), body.clone(), env.clone())),
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(b) if b.by_name(&self.ip.prog).is_some() => {
                    let (e, env) = b.by_name(&self.ip.prog).unwrap();
                    self.lambda_of_at(e, env, depth + 1)
                }
                _ => None,
            },
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let ip = self.ip;
                if ip.def_value(*d).is_some() {
                    return None;
                }
                let d = ip.redirect_def(*d);
                let def = &ip.prog.defs[d.idx()];
                if def.builtin.is_some() {
                    return None;
                }
                // TLC pre-evaluates constant definitions: a non-recursive constant
                // function over a plain set/interval is then an ordinary value.
                if ip.def_const[d.idx()] && !ip.is_recursive_fn(d) {
                    let ok_domain = match ip.call_def(d, env, &Ctx::NONE, f.span) {
                        Ok(Value::LazyFcn(_)) | Err(_) => false,
                        Ok(_) => true,
                    };
                    if ok_domain {
                        return None;
                    }
                }
                let base = ip.def_env(d, env);
                match &def.kind {
                    DefKind::Fn { bounds, body } => Some((bounds.clone(), body.clone(), base)),
                    DefKind::Op(body) => self.lambda_of_at(body, &base, depth + 1),
                    DefKind::Pending => None,
                }
            }
            _ => None,
        }
    }

    /// The variable being assigned by an `=` / `\in` / `\subseteq` left-hand side.
    fn target(&self, lhs: &Expr, env: &Env) -> Option<VarId> {
        if self.init() {
            return self.var_of(lhs, env);
        }
        match &*lhs.kind {
            ExprKind::Builtin { op: B::Prime, args } => self.var_of(&args[0], env),
            ExprKind::Local(l) => match env.lookup(*l) {
                Some(b) if b.by_name(&self.ip.prog).is_some() => {
                    let (e, env) = b.by_name(&self.ip.prog).unwrap();
                    self.target(e, env)
                }
                _ => None,
            },
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let (_, body) = self.ip.plain_op_body(*d)?;
                self.target(body, env)
            }
            ExprKind::Let { body, .. } => self.target(body, env),
            _ => None,
        }
    }

    /// The target variable of an assignment-shaped left-hand side, if it is
    /// not assigned yet (otherwise the conjunct is a test).
    fn unassigned_target(&self, lhs: &Expr, env: &Env) -> Option<VarId> {
        self.target(lhs, env).filter(|v| self.s1[v.idx()].is_none())
    }

    fn go(&mut self, e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        self.go_inner(e, env, k).map_err(|err| err.with_span(e.span))
    }

    fn go_inner(&mut self, e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        // TLC (getInitStates): once every variable is assigned, the remaining
        // conjuncts of Init are only evaluated as predicates, so disjunctions
        // and existentials there do not produce duplicate initial states.
        if self.init() && self.unassigned == 0 {
            return self.test(e, env, k);
        }
        match &*e.kind {
            ExprKind::Builtin { op: B::Compose, args } if !self.init() => self.compose(&args[0], &args[1], env, k),
            ExprKind::And(es) => self.conjunction(es, env, k),
            ExprKind::Or(es) if self.random => self.disjunction_random(es, env, k),
            ExprKind::Or(es) => self.disjunction(es, env, k),
            ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => self.exists(bounds, body, env, k),
            ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => self.forall(e, bounds, body, env, k),
            ExprKind::If { cond, then, els } => self.conditional(cond, then, els, env, k),
            ExprKind::Case { .. } if self.random => Err(EvalError::of_kind(
                tlx_runtime::ErrorKind::Unsupported,
                "Probabilistic evaluation of next-state relation not implemented for CASE yet.",
            )),
            ExprKind::Case { arms, other } => self.case_expr(arms, other, env, k),
            ExprKind::Let { defs, body } => self.let_expr(defs, body, env, k),
            ExprKind::FnApp { func, args } => self.fn_app(func, args, e, env, k),
            ExprKind::Apply { op: OpRef::Const(c), args } => self.apply_const(c, args, e, env, k),
            ExprKind::Apply { op: OpRef::Param(l), args } => self.apply_param(l, args, e, env, k),
            ExprKind::Apply { op: OpRef::Def(d), args } => self.go_call(*d, args, e, env, k),
            ExprKind::Apply { op: OpRef::Builtin(b), args } => self.go_builtin(*b, args, e, env, k),
            ExprKind::Local(l) => self.local_expr(l, e, env, k),
            ExprKind::Builtin { op: B::Eq, args } => self.assign_eq(args, e, env, k),
            ExprKind::Builtin { op: B::In, args } => self.assign_in(args, e, env, k),
            ExprKind::Builtin { op: B::SubsetEq, args } => self.assign_subseteq(args, e, env, k),
            ExprKind::Builtin { op: B::Unchanged, args } if !self.init() => self.unchanged(&args[0], env, k),
            ExprKind::Builtin { op: B::Implies, args } => self.implies(args, env, k),
            ExprKind::BoxAction { action, sub } if !self.init() => self.box_action(action, sub, env, k),
            ExprKind::AngleAction { action, sub } if !self.init() => self.angle_action(action, sub, env, k),
            _ => self.test(e, env, k),
        }
    }

    /// Evaluate `e` as a condition; continue if true.
    fn test(&mut self, e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        if self.eval_bool(e, env)? {
            self.cont(k)
        } else {
            Ok(true)
        }
    }
}

// ----------------------------------------------------------------------
// action splitting (TLC getActions, tlc-semantics.md §5.1)

/// Maximum number of branches accepted when splitting a leading
/// disjunction/existential inside a conjunction (`(B_1 \/ ... \/ B_k) /\ Tail`)
/// in default mode (`CODE-15`).
const MAX_GUARDED_SPLIT_BRANCHES: usize = 64;

/// Maximum recursive splitting depth in `Interp::split` (`CODE-15`). Protects
/// against cyclic cfg-redirected or recursive operator chains inside guarded
/// conjunction probes.
const MAX_SPLIT_DEPTH: usize = 256;

/// Maximum AST/LET recursion depth when collecting free locals of guarded
/// conjunction tails (`CODE-15`).
const MAX_SPLIT_WALK_DEPTH: usize = 512;

/// Maximum total AST/LET node visits across one `collect_free_locals_slice`
/// call (`CODE-15`). Exhausting the budget fails closed and declines the
/// guarded split.
const MAX_SPLIT_WALK_VISITS: usize = 4_096;

/// Pointer-identity key for `SplitSink::and_cache`; owns an `Arc` clone so
/// synthetic `And` nodes stay alive until `and_cache` drops (no address reuse).
struct ExprPtrKey(Arc<ExprKind>);

impl PartialEq for ExprPtrKey {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for ExprPtrKey {}
impl std::hash::Hash for ExprPtrKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.0).hash(state);
    }
}

/// Accumulator threaded through [`Interp::split`]; enforces an optional branch
/// limit and shares wrapped `And` expressions by `(and_ptr, branch_ptr)`.
struct SplitSink<'a> {
    out: &'a mut Vec<Action>,
    limit: Option<usize>,
    /// Current recursion depth inside `Interp::split` (bounded by `MAX_SPLIT_DEPTH`).
    depth: usize,
    /// Zero-argument definitions currently being expanded on the active split
    /// stack, preventing infinite expansion on cyclic cfg redirections.
    active_zero_ary: &'a mut Vec<DefId>,
    /// Whether splitting entered a default-mode `ExprKind::And` arm that `-tlc`
    /// keeps unsplit: effectful existential domains and operator arguments must
    /// stay at runtime so splitting never moves register writes/reads before
    /// `Init` or out of per-state evaluation.
    in_guarded_split: bool,
    /// Whether any enclosing conjunction tail pending after the expression
    /// being split can observe or mutate ambient evaluation state (`has_effects`).
    /// Mirrors `cont_has_effects` in `Enumerator::exists`: unused binders must
    /// not be elided when each iteration would run an effectful tail.
    tail_has_effects: bool,
    /// When `true` (used by `split_actions_for_por`), also split a multi-branch
    /// conjunct appearing after pure action-free leading guards (`g_0 /\ ... /\ B /\ tail`)
    /// and pure action-free `IF cond THEN A ELSE B` branches, within `limit`.
    split_after_guards: bool,
    and_cache: &'a mut std::collections::HashMap<(ExprPtrKey, ExprPtrKey), Expr>,
}

impl SplitSink<'_> {
    fn push(&mut self, action: Action) -> bool {
        if self.limit.is_some_and(|l| self.out.len() >= l) {
            return false;
        }
        self.out.push(action);
        true
    }
}

/// An action of the next-state relation, as TLC splits it
/// (Tool.getActions): the maximal prefix of disjunctions, existentials over
/// constant sets and definitions applied to constant arguments.
#[derive(Clone)]
pub struct Action {
    /// TLC's name: the definition the action was expanded from or that it
    /// applies (`Action` for an expression not from a definition).
    pub name: Arc<str>,
    pub expr: Expr,
    pub env: Env,
    /// The operator the action was expanded from (its parameters are bound
    /// in `env`, for TLC's trace labels like `A(1)`), or that it applies to
    /// arguments that are not constant.
    pub def: Option<DefId>,
    /// TLC's location of the action when it is not that of `expr`: the
    /// INSTANCE statement, for an action under its substitutions (TLC's
    /// `SubstInNode`, which TLC does not split).
    pub at: Option<Span>,
}

impl Action {
    /// The location TLC reports for the action (its predicate).
    pub fn span(&self) -> Span {
        self.at.unwrap_or(self.expr.span)
    }
}

impl Interp {
    fn run_split(self: &Arc<Self>, next: &Expr, limit: Option<usize>, split_after_guards: bool) -> (Vec<Action>, bool) {
        let mut out = Vec::new();
        let ok = self.with_eval_fuel(Interp::SPLIT_PASS_FUEL, || {
            let mut and_cache = std::collections::HashMap::new();
            let mut active_zero_ary = Vec::new();
            let mut sink = SplitSink {
                out: &mut out,
                limit,
                depth: 0,
                active_zero_ary: &mut active_zero_ary,
                in_guarded_split: false,
                tail_has_effects: false,
                split_after_guards,
                and_cache: &mut and_cache,
            };
            self.split(next, &Env::default(), "Action".into(), None, &mut sink)
        });
        (out, ok)
    }

    /// Split the next-state relation into actions as TLC does
    /// (Tool.getActions; does not change the set of successors, only their
    /// grouping and order). In default mode (`!self.compatibility()`), also
    /// distributes a leading multi-branch conjunct `(B_1 \/ ... \/ B_k) /\ Tail`
    /// when evaluation order and lexical scoping are preserved. `within`: the
    /// next-state relation is under the substitutions of the INSTANCE statement
    /// at this location (a SPECIFICATION from an instance), so it is one action.
    pub fn split_actions(self: &Arc<Self>, next: &Expr, within: Option<Span>) -> Vec<Action> {
        match within {
            Some(at) => vec![Action { name: "Action".into(), expr: next.clone(), env: Env::default(), def: None, at: Some(at) }],
            None => {
                let (out, ok) = self.run_split(next, None, false);
                debug_assert!(ok, "top-level action split must never abort without fallback");
                out
            }
        }
    }

    /// Fine-grained action splitting for certified POR (`<= max_actions` ground
    /// actions). Extends [`Self::split_actions`] to split after pure guards and
    /// pure `IF` conditionals; returns `None` if `within` is set, `-tlc` mode
    /// is active, or the split exceeds `max_actions`.
    pub fn split_actions_for_por(self: &Arc<Self>, next: &Expr, within: Option<Span>, max_actions: usize) -> Option<Vec<Action>> {
        if within.is_some() || self.compatibility() || max_actions == 0 {
            return None;
        }
        let (out, ok) = self.run_split(next, Some(max_actions), true);
        (ok && !out.is_empty()).then_some(out)
    }

    /// The bounds to expand for action splitting: a constant non-empty
    /// single-variable binder the body (and every later bound set) never
    /// reads is dropped in the default mode. TLC expands it into a duplicate
    /// of the same action per element (`c1cs`'s unused `sndr \in Proc`);
    /// dropping it keeps every successor and error but not the duplicate
    /// generated transitions, which only `-tlc` requires. `None` keeps the
    /// whole existential unsplit (an empty or unevaluable dropped domain:
    /// the enumerator then evaluates it exactly as TLC does).
    fn split_bounds(self: &Arc<Self>, bounds: &[Bound], body: &Expr, env: &Env) -> Option<Vec<Bound>> {
        // Dropping a binder runs the body (and the action's effects) once per
        // remaining binding instead of once per element: only duplicate
        // effect-free evaluations may be removed. Bound domains are evaluated
        // during the probe, so they must be effect-free too (the all-domain
        // check `Enumerator::exists` applies).
        if has_effects(self, body, env, 0) || bounds.iter().any(|b| domain_has_effects(self, b, env)) {
            return Some(bounds.to_vec());
        }
        let mut kept = Vec::with_capacity(bounds.len());
        for (i, b) in bounds.iter().enumerate() {
            let unused = match &b.vars {
                BoundVars::Many(ls) if ls.len() == 1 => {
                    let l = ls[0];
                    !expr_uses(&self.prog, body, l) && !bounds[i + 1..].iter().any(|later| expr_uses(&self.prog, &later.set, l))
                }
                _ => false,
            };
            if unused {
                // Retain a domain not statically known to be a materialized
                // finite set: it could stream (`SUBSET`) or raise on a later
                // element while materializing.
                if !self.bound_is_static_finite(&b.set) {
                    return None;
                }
                // Use the quantifier's own domain-enumeration rules (including
                // `-maxSetSize` materialization errors) rather than a bare
                // cardinality: dropping the binder must not hide a domain error.
                match self.with_eval_fuel(Interp::SPLIT_EVAL_FUEL, || self.bound_elems(&b.set, env, &Ctx::NONE)).ok()? {
                    BoundElems::Elems(mut elems) => {
                        elems.next()?;
                    }
                    // Not reachable for a statically finite domain, but a
                    // streamed value can never be validated by a bounded
                    // probe: retain the binder.
                    BoundElems::Stream(_) => return None,
                }
            } else {
                kept.push(b.clone());
            }
        }
        Some(kept)
    }

    fn split(self: &Arc<Self>, e: &Expr, env: &Env, name: Arc<str>, def: Option<DefId>, sink: &mut SplitSink<'_>) -> bool {
        let push_leaf = |sink: &mut SplitSink<'_>, name, def| sink.push(Action { name, expr: e.clone(), env: env.clone(), def, at: None });
        if sink.depth >= MAX_SPLIT_DEPTH || tlx_base::stack::low() {
            return if sink.in_guarded_split { false } else { push_leaf(sink, name, def) };
        }
        sink.depth += 1;
        let ok = self.split_inner(e, env, name, def, sink);
        sink.depth -= 1;
        ok
    }

    fn split_inner(self: &Arc<Self>, e: &Expr, env: &Env, name: Arc<str>, def: Option<DefId>, sink: &mut SplitSink<'_>) -> bool {
        let push_leaf = |sink: &mut SplitSink<'_>, name, def| sink.push(Action { name, expr: e.clone(), env: env.clone(), def, at: None });
        match &*e.kind {
            ExprKind::Or(es) => {
                for c in es {
                    if !self.split(c, env, name.clone(), def, sink) {
                        return false;
                    }
                }
                true
            }
            ExprKind::And(es) if !self.compatibility() => {
                if es.len() == 1 {
                    let saved_len = sink.out.len();
                    let prev_guarded = sink.in_guarded_split;
                    sink.in_guarded_split = true;
                    let ok = self.split(&es[0], env, name.clone(), def, sink);
                    sink.in_guarded_split = prev_guarded;
                    if ok {
                        return true;
                    }
                    sink.out.truncate(saved_len);
                    return push_leaf(sink, name, def);
                }
                let split_idx = if es.len() >= 2 && matches!(crate::model::try_is_action_free_in(self, &es[0], env), Ok(false)) {
                    Some(0)
                } else if sink.split_after_guards && es.len() >= 2 {
                    let mut found = None;
                    for (k, c) in es.iter().enumerate() {
                        match crate::model::try_is_action_free_in(self, c, env) {
                            Ok(false) => {
                                found = Some(k);
                                break;
                            }
                            Ok(true) if !has_effects(self, c, env, 0) => continue,
                            _ => break,
                        }
                    }
                    found
                } else {
                    None
                };
                if let Some(k) = split_idx {
                    let probe_cap =
                        sink.limit.map_or(MAX_GUARDED_SPLIT_BRANCHES, |l| l.saturating_sub(sink.out.len()).min(MAX_GUARDED_SPLIT_BRANCHES));
                    if probe_cap >= 2 {
                        let sub_tail_effects = sink.tail_has_effects || es[k + 1..].iter().any(|t| has_effects(self, t, env, 0));
                        let wrapped = self.try_split_eval(Interp::SPLIT_PASS_FUEL, || {
                            let mut sub = Vec::new();
                            let ok = {
                                let mut sub_sink = SplitSink {
                                    out: &mut sub,
                                    limit: Some(probe_cap),
                                    depth: sink.depth,
                                    active_zero_ary: sink.active_zero_ary,
                                    in_guarded_split: true,
                                    tail_has_effects: sub_tail_effects,
                                    split_after_guards: sink.split_after_guards,
                                    and_cache: sink.and_cache,
                                };
                                self.split(&es[k], env, name.clone(), def, &mut sub_sink)
                            };
                            if !ok || sub.len() < 2 {
                                return None;
                            }
                            self.wrap_guarded_split(e, es, k, env, sub, sink.and_cache)
                        });
                        if let Some(actions) = wrapped {
                            sink.out.extend(actions);
                            return true;
                        }
                    }
                }
                push_leaf(sink, name, def)
            }
            ExprKind::If { cond, then, els }
                if sink.split_after_guards
                    && !self.compatibility()
                    && matches!(crate::model::try_is_action_free_in(self, cond, env), Ok(true))
                    && !has_effects(self, cond, env, 0) =>
            {
                let saved_len = sink.out.len();
                let prev_guarded = sink.in_guarded_split;
                sink.in_guarded_split = true;
                let mut ok = true;
                if !matches!(&*then.kind, ExprKind::Bool(false)) {
                    let then_expr = Expr::new(ExprKind::And(vec![cond.clone(), then.clone()]), e.span);
                    ok = self.split(&then_expr, env, name.clone(), def, sink);
                }
                if ok && !matches!(&*els.kind, ExprKind::Bool(false)) {
                    let neg_cond = Expr::new(ExprKind::Builtin { op: B::Not, args: vec![cond.clone()] }, cond.span);
                    let els_expr = Expr::new(ExprKind::And(vec![neg_cond, els.clone()]), e.span);
                    ok = self.split(&els_expr, env, name.clone(), def, sink);
                }
                sink.in_guarded_split = prev_guarded;
                if ok && sink.out.len() > saved_len {
                    return true;
                }
                sink.out.truncate(saved_len);
                push_leaf(sink, name, def)
            }
            ExprKind::Let { body, .. } => self.split(body, env, name, def, sink),
            ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => {
                if sink.in_guarded_split && bounds.iter().any(|b| domain_has_effects(self, b, env)) {
                    return push_leaf(sink, name, def);
                }
                let kept = if self.compatibility() || sink.tail_has_effects {
                    bounds.clone()
                } else {
                    match self.split_bounds(bounds, body, env) {
                        Some(kept) => kept,
                        None => return push_leaf(sink, name, def),
                    }
                };
                match self.collect_split_bindings(&kept, env) {
                    // (TLC keeps an existential over an empty or non-materializable
                    // set as a single unsplit action.)
                    Some(envs) if !envs.is_empty() => {
                        for env2 in envs {
                            if !self.split(body, &env2, name.clone(), def, sink) {
                                return false;
                            }
                        }
                        true
                    }
                    _ => push_leaf(sink, name, def),
                }
            }
            ExprKind::Apply { op: OpRef::Def(d), args } => {
                if sink.in_guarded_split && args.iter().any(|a| has_effects(self, a, env, 0)) {
                    return push_leaf(sink, self.prog.def_qualified_name(*d), Some(*d));
                }
                match self.expand_for_split(*d, args, env) {
                    Some((def_name, body, env2)) => {
                        let d2 = self.redirect_def(*d);
                        match self.prog.def_instance(d2) {
                            // The body of an instance's definition seen from
                            // outside the instance is under its substitutions
                            // (TLC's SubstInNode, located at the INSTANCE
                            // statement), which TLC does not split.
                            Some((_, at)) => sink.push(Action {
                                name: self.prog.def_qualified_name(d2),
                                expr: body.clone(),
                                env: env2,
                                def: Some(d2),
                                at: Some(at),
                            }),
                            None => {
                                if args.is_empty() {
                                    if sink.active_zero_ary.contains(&d2) {
                                        return if sink.in_guarded_split {
                                            false
                                        } else {
                                            push_leaf(sink, self.prog.def_qualified_name(*d), Some(*d))
                                        };
                                    }
                                    sink.active_zero_ary.push(d2);
                                    let ok = self.split(body, &env2, def_name, Some(d2), sink);
                                    sink.active_zero_ary.pop();
                                    ok
                                } else {
                                    self.split(body, &env2, def_name, Some(d2), sink)
                                }
                            }
                        }
                    }
                    // An operator applied to arguments that are not constant (or
                    // a definition TLC evaluates to a value): TLC names the
                    // action after the operator (Tool.getActionsAppl).
                    None => push_leaf(sink, self.prog.def_qualified_name(*d), Some(*d)),
                }
            }
            _ => push_leaf(sink, name, def),
        }
    }

    /// Wrap each split branch `a` of `es[split_idx]` inside `And(es)` with its
    /// surrounding pure prefix `&es[..split_idx]` and tail `&es[split_idx + 1..]`
    /// when no branch crosses an `INSTANCE` boundary and lexical bindings for
    /// both `a.expr` and surrounding conjuncts can be merged without capture.
    fn wrap_guarded_split(
        &self,
        e: &Expr,
        es: &[Expr],
        split_idx: usize,
        env: &Env,
        sub: Vec<Action>,
        and_cache: &mut std::collections::HashMap<(ExprPtrKey, ExprPtrKey), Expr>,
    ) -> Option<Vec<Action>> {
        if sub.iter().any(|a| a.at.is_some()) {
            return None;
        }
        let prefix = &es[..split_idx];
        let tail = &es[split_idx + 1..];
        let mut outer_set = collect_free_locals_slice(self, prefix)?;
        outer_set.extend(collect_free_locals_slice(self, tail)?);
        let mut tail_locals: Vec<LocalId> = outer_set.into_iter().collect();
        tail_locals.sort_unstable();
        let mut wrapped = Vec::with_capacity(sub.len());
        for a in sub {
            let merged_env = if tail_locals.is_empty() || a.env.ptr_id() == env.ptr_id() {
                a.env
            } else {
                let mut missing = Vec::new();
                let mut branch_locals = None;
                for &l in &tail_locals {
                    match (a.env.lookup(l), env.lookup(l)) {
                        (Some(inner_b), Some(outer_b)) => {
                            let same = std::ptr::eq(inner_b, outer_b)
                                || Env::default()
                                    .bind(l, inner_b.clone())
                                    .same_bindings(&Env::default().bind(l, outer_b.clone()), &self.prog);
                            if !same {
                                return None;
                            }
                        }
                        (Some(_), None) => return None,
                        (None, Some(outer_b)) => {
                            let locals = match &branch_locals {
                                Some(set) => set,
                                None => branch_locals.insert(collect_free_locals_slice(self, std::slice::from_ref(&a.expr))?),
                            };
                            if locals.contains(&l) {
                                return None;
                            }
                            missing.push((l, outer_b.clone()));
                        }
                        (None, None) => {}
                    }
                }
                if missing.is_empty() {
                    a.env
                } else {
                    a.env.bind_all(missing)
                }
            };
            let expr = and_cache
                .entry((ExprPtrKey(e.kind.clone()), ExprPtrKey(a.expr.kind.clone())))
                .or_insert_with(|| {
                    let mut conjuncts = Vec::with_capacity(es.len());
                    conjuncts.extend_from_slice(prefix);
                    conjuncts.push(a.expr.clone());
                    conjuncts.extend_from_slice(tail);
                    Expr::new(ExprKind::And(conjuncts), e.span)
                })
                .clone();
            wrapped.push(Action { name: a.name, expr, env: merged_env, def: a.def, at: None });
        }
        Some(wrapped)
    }

    /// The name, body and environment of a call of user operator `d` that
    /// action splitting looks through: only if all arguments are constant-level.
    pub(crate) fn expand_for_split(self: &Arc<Self>, d: DefId, args: &[Expr], env: &Env) -> Option<(Arc<str>, &Expr, Env)> {
        if self.def_value(d).is_some() {
            return None;
        }
        let d = self.redirect_def(d);
        let def = &self.prog.defs[d.idx()];
        if def.builtin.is_some() || self.def_const[d.idx()] {
            return None;
        }
        let DefKind::Op(body) = &def.kind else {
            return None;
        };
        let env2 = self.try_split_eval(Interp::SPLIT_EVAL_FUEL, || {
            self.bind_params(&def.params, args, env, &Ctx::NONE, self.def_env(d, env), false, false, false).ok()
        })?;
        Some((def.name.clone(), body, env2))
    }

    /// Enumerate the states satisfying `init`.
    pub fn init_states(self: &Arc<Self>, init: &Expr, emit: &mut Emit<'_>) -> EResult<()> {
        Interp::begin_random_scope();
        let mut en = Enumerator::new(self, None, emit);
        let r = en.run(init, &Env::default());
        self.init_rejected.store(en.rejected, std::sync::atomic::Ordering::Relaxed);
        r?;
        Ok(())
    }

    /// Enumerate the successors of `s` (at BFS `level`) under `action`.
    pub fn successors(self: &Arc<Self>, s: &[Value], level: u32, action: &Action, emit: &mut Emit<'_>) -> EResult<bool> {
        self.successors_memo(s, level, action, Default::default(), emit)
    }

    /// `successors`, memoizing state-level definitions of `s` in `memo`.
    pub(crate) fn successors_memo(
        self: &Arc<Self>,
        s: &[Value],
        level: u32,
        action: &Action,
        memo: Rc<StateMemo>,
        emit: &mut Emit<'_>,
    ) -> EResult<bool> {
        Interp::begin_random_scope();
        let mut en = Enumerator::with_cache(self, Some(StateOrigin::full(s, level)), emit, DefCache::over(memo, None));
        en.random = tlx_runtime::live::generating();
        en.count_composed = true;
        en.run(&action.expr, &action.env)
    }

    /// An enumerator of the successors of `s` (at BFS `level`) under one
    /// action after another (`ActionRunner::run`; the same as
    /// `successors_memo` per action, set up once per state).
    pub(crate) fn action_runner<'a>(
        self: &'a Arc<Self>,
        s: &'a [Value],
        level: u32,
        memo: Rc<StateMemo>,
        emit: &'a mut Emit<'a>,
    ) -> ActionRunner<'a> {
        let mut en = Enumerator::with_cache(self, Some(StateOrigin::full(s, level)), emit, DefCache::over(memo, None));
        en.count_composed = true;
        ActionRunner { en }
    }

    /// `ENABLED A` in state `s0` (or the target / partial initial state when
    /// evaluated under a prime or in `Init`).
    pub(crate) fn enabled(self: &Arc<Self>, a: &Expr, env: &Env, cx: &Ctx) -> EResult<bool> {
        let nvars = self.prog.vars.len();
        let Some((origin, memo)) = cx.enabled_origin(nvars) else {
            return Err(EvalError::new("ENABLED evaluated without a current state"));
        };
        let mut found = false;
        let mut emit = |_: &[Option<Value>]| {
            found = true;
            Ok(false)
        };
        // The memo of the current state carries over (unless this is a
        // primed or Init context, where it is not the memo of `s0`).
        let cache = match memo {
            Some(m) => DefCache::over(m, None),
            None => DefCache::unprimed(),
        };
        let mut en = Enumerator::with_cache(self, Some(origin), &mut emit, cache);
        en.enabled = true;
        // The variables of instantiated modules ENABLED quantifies over
        // (`ExprKind::InstVar`) follow the state variables.
        en.resize_s1_for_enabled(nvars + self.prog.inst_vars.len());
        let r = en.run(a, env);
        drop(en);
        r?;
        Ok(found)
    }
}

/// See `Interp::action_runner`.
pub(crate) struct ActionRunner<'a> {
    en: Enumerator<'a>,
}

impl ActionRunner<'_> {
    /// `successors_memo` of `action`.
    pub(crate) fn run(&mut self, action: &Action) -> EResult<bool> {
        Interp::begin_random_scope();
        let en = &mut self.en;
        en.clear_s1();
        en.random = tlx_runtime::live::generating();
        en.run(&action.expr, &action.env)
    }
}

/// The intermediate states of an action composition `A \cdot B` from
/// `origin.s0`: the successors of A (`e`), each variable A leaves undetermined
/// keeping its value in `origin.s0` (or `None` when partial).
pub(crate) fn composition_mids(ip: &Arc<Interp>, origin: StateOrigin<'_>, e: &Expr, env: &Env) -> EResult<Vec<Vec<Option<Value>>>> {
    composition_mids_for(ip, origin, e, env, false)
}

pub(super) fn composition_mids_for(
    ip: &Arc<Interp>,
    origin: StateOrigin<'_>,
    e: &Expr,
    env: &Env,
    enabled: bool,
) -> EResult<Vec<Vec<Option<Value>>>> {
    let succ = partial_successors_for(ip, origin, e, env, usize::MAX, enabled)?.unwrap_or_default();
    Ok(succ.into_iter().map(|t| (0..origin.s0.len()).map(|i| t[i].clone().or_else(|| origin.s0.get(i).cloned())).collect()).collect())
}

/// The successor states of `s0` under action expression `e`, with None
/// for the variables `e` leaves undetermined (it does not mention them
/// primed), or None as soon as there are more than `max` of them.
pub(crate) fn partial_successors_at_most(
    ip: &Arc<Interp>,
    s0: &[Value],
    level: u32,
    e: &Expr,
    env: &Env,
    max: usize,
) -> EResult<Option<Vec<Vec<Option<Value>>>>> {
    let origin = StateOrigin::full(s0, level);
    partial_successors_for(ip, origin, e, env, max, false)
}

pub(super) fn partial_successors_for(
    ip: &Arc<Interp>,
    origin: StateOrigin<'_>,
    e: &Expr,
    env: &Env,
    max: usize,
    enabled: bool,
) -> EResult<Option<Vec<Vec<Option<Value>>>>> {
    let mut out = Vec::new();
    let mut over = false;
    {
        let mut emit = |s1: &[Option<Value>]| -> EResult<bool> {
            if out.len() == max {
                over = true;
                return Ok(false);
            }
            out.push(s1.to_vec());
            Ok(true)
        };
        let mut en = Enumerator::new(ip, Some(origin), &mut emit);
        if enabled {
            en.enabled = true;
            en.resize_s1_for_enabled(ip.prog.vars.len() + ip.prog.inst_vars.len());
        }
        en.run(e, env)?;
    }
    Ok((!over).then_some(out))
}

/// Whether `l` occurs syntactically in `e` (LET definition bodies and bound
/// domains included; a pending definition counts as a use).
fn expr_uses(prog: &tlx_sema::Program, e: &Expr, l: LocalId) -> bool {
    tlx_sema::visit::local_uses(prog, e, l) > 0
}

/// Collect all free locals and operator parameters referenced across `exprs`
/// via the shared scoped `LET` walker (`crate::check_let_scoped_slice`), with
/// stack checking, full expression depth bound `MAX_SPLIT_WALK_DEPTH`, and
/// shared `MAX_SPLIT_WALK_VISITS` budget across the slice (`CODE-08`, `CODE-15`).
fn collect_free_locals_slice(ip: &Interp, exprs: &[Expr]) -> Option<std::collections::HashSet<LocalId>> {
    let mut out = std::collections::HashSet::new();
    let limits = crate::LetWalkLimits {
        max_let_depth: None,
        max_expr_depth: Some(MAX_SPLIT_WALK_DEPTH),
        max_visits: Some(MAX_SPLIT_WALK_VISITS),
        check_stack: true,
    };
    crate::check_let_scoped_slice(ip, exprs, limits, &mut |_| true, &mut |_| true, &mut |l| {
        out.insert(l);
        true
    })
    .then_some(out)
}

/// Whether evaluating `e` can observe or change ambient evaluation state
/// (TLC's registers, external inputs, randomness, printing). Such an
/// expression must be evaluated once per binder, so a binder may not be
/// elided.
fn has_effects(ip: &Interp, e: &Expr, env: &Env, depth: usize) -> bool {
    if depth > 8 {
        return true;
    }
    match &*e.kind {
        ExprKind::Builtin { op, .. } => {
            if builtin_effectful(ip, *op) {
                return true;
            }
        }
        ExprKind::Apply { op, .. } => {
            if op_effectful(ip, *op) {
                return true;
            }
        }
        ExprKind::OpArg(OpRef::Builtin(op)) => {
            if builtin_effectful(ip, *op) {
                return true;
            }
        }
        ExprKind::OpArg(op) => return op_effectful(ip, *op),
        ExprKind::Local(l) => {
            if let Some(b) = env.lookup(*l) {
                if let Some((a, aenv)) = b.by_name(&ip.prog) {
                    return has_effects(ip, a, aenv, depth + 1);
                }
            }
        }
        ExprKind::Let { defs, body } => {
            for d in defs {
                match &ip.prog.defs[d.idx()].kind {
                    DefKind::Op(b) => {
                        if has_effects(ip, b, env, depth + 1) {
                            return true;
                        }
                    }
                    DefKind::Fn { bounds, body } => {
                        if bounds.iter().any(|b| has_effects(ip, &b.set, env, depth + 1)) || has_effects(ip, body, env, depth + 1) {
                            return true;
                        }
                    }
                    DefKind::Pending => return true,
                }
            }
            // The `IN` body is an ordinary structural edge: it does not
            // expand a definition, so it must not consume the budget (the
            // compiled tier visits it at the current depth too). Only the
            // definition bodies and bound domains above expand.
            return has_effects(ip, body, env, depth);
        }
        _ => {}
    }
    let mut found = false;
    tlx_sema::visit::children(e, &mut |c| {
        if !found {
            found = has_effects(ip, c, env, depth);
        }
    });
    found
}

/// `has_effects` for an application target: a definition, a builtin possibly
/// replaced by a cfg definition, or a constant bound to either. An unknown
/// target may have effects.
fn op_effectful(ip: &Interp, op: OpRef) -> bool {
    match op {
        OpRef::Def(d) => ip.def_effectful(ip.redirect_def(d)),
        OpRef::Builtin(b) => builtin_effectful(ip, b),
        OpRef::Const(c) => match ip.const_op_ref(c) {
            Some(op) => op_effectful(ip, op),
            None => true,
        },
        OpRef::Param(_) => true,
    }
}

/// A builtin's effectfulness, resolving a cfg definition that replaces it.
fn builtin_effectful(ip: &Interp, b: B) -> bool {
    match ip.builtin_override(b) {
        Some(d) => ip.def_effectful(d),
        None => ip.is_effectful_builtin(b),
    }
}

/// Whether the pending conjuncts of `k` can observe or change ambient state.
fn cont_has_effects(ip: &Interp, k: &Cont<'_>) -> bool {
    let mut cur = *k;
    while let Some((item, rest)) = cur.next() {
        let expr = match item {
            Item::Expr(e, env) | Item::MustChange(e, env) | Item::Unchanged(e, env) => has_effects(ip, e, env, 0),
        };
        if expr {
            return true;
        }
        cur = rest;
    }
    false
}

/// Whether a binder domain is evaluated without ambient effects (so an
/// elision check may evaluate it once more without changing a run).
fn domain_has_effects(ip: &Interp, b: &Bound, env: &Env) -> bool {
    has_effects(ip, &b.set, env, 0)
}

impl<'a> Enumerator<'a> {
    /// `A /\ B /\ ...`: enumerate the head with the rest pending.
    fn conjunction(&mut self, es: &[Expr], env: &Env, k: &Cont) -> EResult<bool> {
        let k2 = Cont::push(Seg::Conj(&es[1..], env), k);
        self.go(&es[0], env, &k2)
    }

    /// `A \/ B \/ ...` in generation mode (TLC's `-generate`).
    fn disjunction_random(&mut self, es: &[Expr], env: &Env, k: &Cont) -> EResult<bool> {
        let n = es.len();
        let mut i = tlx_runtime::live::gen_below(n);
        let stride = tlx_runtime::live::gen_stride();
        for _ in 0..n {
            if !self.go(&es[i], env, k)? {
                return Ok(false);
            }
            if tlx_runtime::live::has_states() {
                break;
            }
            i = (i + stride) % n;
        }
        Ok(true)
    }

    /// `A \/ B \/ ...`: enumerate every disjunct.
    fn disjunction(&mut self, es: &[Expr], env: &Env, k: &Cont) -> EResult<bool> {
        for c in es {
            if !self.go(c, env, k)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// `A => B`: test the antecedent, then enumerate the consequent or drop the conjunct.
    fn implies(&mut self, args: &[Expr], env: &Env, k: &Cont) -> EResult<bool> {
        if self.eval_bool(&args[0], env)? {
            self.go(&args[1], env, k)
        } else {
            self.cont(k)
        }
    }

    /// `F(args)` for an operator constant `F` the cfg replaced by a definition.
    fn apply_const(&mut self, c: &ConstId, args: &[Expr], e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let ip: &'a Arc<Interp> = self.ip;
        match ip.const_op_ref(*c) {
            Some(OpRef::Def(d)) => self.go_call(d, args, e, env, k),
            Some(OpRef::Builtin(b)) => self.go_builtin(b, args, e, env, k),
            _ => self.test(e, env, k),
        }
    }

    /// `F(args)` for an operator parameter `F`: expand the operator it is bound to.
    fn apply_param(&mut self, l: &LocalId, args: &[Expr], e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let ip: &'a Arc<Interp> = self.ip;
        match env.lookup(*l) {
            Some(Binding::Op(OpVal::Ref(OpRef::Def(d)))) => self.go_call(*d, args, e, env, k),
            Some(Binding::Op(OpVal::Ref(OpRef::Builtin(b)))) => self.go_builtin(*b, args, e, env, k),
            Some(Binding::Op(OpVal::Ref(OpRef::Const(c)))) => self.apply_const(c, args, e, env, k),
            Some(Binding::Op(OpVal::Lambda(lam))) => {
                let env2 = ip.bind_params(&lam.params, args, env, &self.cx(), lam.env.clone(), true, false, false)?;
                self.go(&lam.body, &env2, k)
            }
            _ => self.test(e, env, k),
        }
    }

    /// Enumerate builtin operator `op` applied to `args` (when reached through
    /// an operator parameter or constant override).
    fn go_builtin(&mut self, op: B, args: &[Expr], e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let call = Expr::new(ExprKind::Builtin { op, args: args.to_vec() }, e.span);
        self.go(&call, env, k)
    }

    /// A `Local` bound to a call-by-name expression: enumerate that expression.
    fn local_expr(&mut self, l: &LocalId, e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        match env.lookup(*l) {
            Some(b) if b.by_name(&self.ip.prog).is_some() => {
                let (e, env) = b.by_name(&self.ip.prog).unwrap();
                self.go(e, env, k)
            }
            _ => self.test(e, env, k),
        }
    }

    /// `e`, an application of definition `d` to `args`: user-defined operators
    /// are expanded (arguments by name) so assignments inside them are recognized.
    fn go_call(&mut self, d: DefId, args: &[Expr], e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let ip: &'a Arc<Interp> = self.ip;
        if ip.def_value(d).is_some() {
            return self.test(e, env, k);
        }
        let d = ip.redirect_def(d);
        let def = &ip.prog.defs[d.idx()];
        let expand = ip.def_defer_errors[d.idx()] || ip.def_by_name[d.idx()];
        match &def.kind {
            DefKind::Op(body) if expand && def.builtin.is_none() && !ip.def_const[d.idx()] => {
                let _depth = if ip.is_recursive(d) { Some(crate::depth::Guard::enter(e.span)?) } else { None };
                let env2 = ip.bind_params(&def.params, args, env, &self.cx(), ip.def_env(d, env), true, false, false)?;
                self.go(body, &env2, k)
            }
            _ => self.test(e, env, k),
        }
    }

    /// `[A]_e`: enumerate `A`, then have `e` unchanged.
    fn box_action(&mut self, action: &Expr, sub: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        if !self.go(action, env, k)? {
            return Ok(false);
        }
        self.unchanged(sub, env, k)
    }

    /// `<<A>>_e`: enumerate `A` with the elements of `e` required to change.
    fn angle_action(&mut self, action: &Expr, sub: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let k2 = Cont::push(Seg::MustChange(sub, env), k);
        self.go(action, env, &k2)
    }

    /// `UNCHANGED e` as an action: assigns unassigned variables.
    fn unchanged(&mut self, e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        if let Some(v) = self.var_of(e, env) {
            let cur = match self.origin.unwrap().s0.get(v.idx()) {
                Some(x) => x.clone(),
                None => self.eval(e, env)?,
            };
            return match &self.s1[v.idx()] {
                None => self.assign(v, cur, k),
                Some(x) => {
                    if order::eq_tlc(x, &cur)? {
                        self.cont(k)
                    } else {
                        Ok(true)
                    }
                }
            };
        }
        let ip: &'a Arc<Interp> = self.ip;
        match &*e.kind {
            ExprKind::Tuple(es) if self.enabled && es.len() > 2 => {
                let k1 = Cont::push(Seg::UnchangedRev(&es[1..], env), k);
                let k2 = Cont::push(Seg::Unchanged(&es[..1], env), &k1);
                self.cont(&k2)
            }
            ExprKind::Tuple(es) => {
                let k2 = Cont::push(Seg::Unchanged(es, env), k);
                self.cont(&k2)
            }
            ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => match ip.plain_op_body(*d) {
                Some((d, body)) => self.unchanged(body, &ip.def_env(d, env), k),
                None => self.unchanged_eval(e, env, k),
            },
            ExprKind::Local(l) => match env.lookup(*l).and_then(|b| b.by_name(&ip.prog)) {
                Some((inner, inner_env)) => self.unchanged(inner, inner_env, k),
                None => self.unchanged_eval(e, env, k),
            },
            ExprKind::Let { defs, body } => {
                let (env2, _frame) = {
                    let cx = self.cx();
                    ip.let_env(defs, env, &cx)
                };
                self.unchanged(body, &env2, k)
            }
            _ => self.unchanged_eval(e, env, k),
        }
    }

    /// `UNCHANGED e` evaluated as a test.
    fn unchanged_eval(&mut self, e: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        if self.is_unchanged(e, env)? {
            self.cont(k)
        } else {
            Ok(true)
        }
    }

    /// `A \cdot B` (`\E t : A(s0, t) /\ B(t, s1)`): the successors of B from
    /// each successor of A, continuing with `k` (compat.md D-19).
    fn compose(&mut self, a: &Expr, b: &Expr, env: &Env, k: &Cont) -> EResult<bool> {
        let origin = self.origin.expect("composition in Next");
        let mids = composition_mids_for(self.ip, origin, a, env, self.enabled)?;
        if self.count_composed {
            self.ip.count_composed_states(mids.len() as u64);
        }
        for mid in mids {
            let mid_origin = origin.shifted_partial(&mid);
            for fin in partial_successors_for(self.ip, mid_origin, b, env, usize::MAX, self.enabled)?.unwrap_or_default() {
                let mut conflict = false;
                for (x, y) in self.s1.iter().zip(&fin) {
                    if let (Some(x), Some(y)) = (x, y) {
                        if !order::eq_tlc(x, y)? {
                            conflict = true;
                            break;
                        }
                    }
                }
                if conflict {
                    continue;
                }
                debug_assert_eq!(self.s1.len(), fin.len());
                let merged: Vec<Option<Value>> = self.s1.iter().zip(fin).map(|(x, y)| y.or_else(|| x.clone())).collect();
                let unassigned = merged.iter().filter(|v| v.is_none()).count();
                let (saved, saved_unassigned) = self.replace_s1(merged, unassigned);
                let go_on = self.cont(k);
                self.replace_s1(saved, saved_unassigned);
                if !go_on? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

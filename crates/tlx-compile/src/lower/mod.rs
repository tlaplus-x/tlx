//! Lowering HIR to the typed IR (`crate::ir`).
//!
//! Statement lowering mirrors `tlx_eval::enumerate` (TLC's Init/Next
//! enumeration) with the set of assigned next-state variables tracked
//! statically along each continuation path. Anything that cannot be lowered
//! with exactly the interpreter's semantics makes the whole action
//! `Unsupported` (it is then run by the interpreter); expressions the lowerer
//! does not specialize fall back to `ExprKind::Interp`.
//!
//! Values of state variables keep their layout encoding (`Lowerer::with_typing`)
//! and the typed fast paths apply.
//!
//! Submodules:
//! - `stmt`: actions and Init as CPS statement trees (enumeration);
//! - `analysis`: syntactic queries on HIR in a lowering environment
//!   (assignment targets, may-assign/may-branch, constness, peeling);
//! - `expr`: expression lowering with value semantics and operator inlining;
//! - `interp`: interpreter fallback (`ExprKind::Interp`) and environment
//!   capture;
//! - `typed`: typed fast paths (dispatch, arithmetic, equality, conditionals,
//!   action operators in expressions);
//! - `compare`: static TLC comparability and representation-disjointness proofs
//!   over `Shape` and `Value`;
//! - `select`: function application, record fields, EXCEPT, sequences;
//! - `const_proj`: compile-time column projection of constant indexed tables;
//! - `quant_opt`: boolean quantifier pruning, guard hoisting, and subset narrowing;
//! - `sets`: set operators, bitsets and sorted-array sets, iteration;
//! - `totality`: conservative IR totality analysis for materializing lazy
//!   filters (`SUBSET`, constant products, lazy domains);
//! - `member`: set membership;
//! - `construct`: destination-driven construction into an encoding;
//! - `maps`: maps (functions over a varying subset of a key universe);
//! - `sort_seq`: native `SortSeq` and `SetToSeq` lowering;
//! - `consts`: encodings and shapes of constant values;
//! - `materialize`: definitions materialized once per predicate evaluation;
//! - `frame`: the state of the frame being lowered (its temps and lowering
//!   context), reset at every entry point and swapped around the body of a
//!   compiled function;
//! - `regions`: boxed regions (mixed mode): folding, widening and hoisting,
//!   and the region table.
//!
//! Shape ids are interned on demand, and constant shapes prefer shapes that
//! are already interned (`consts`), so the order of interning is observable:
//! keep it stable when moving code around.

mod analysis;
mod bags;
mod binder_narrow;
mod binders;
mod calls;
mod choose;
mod compare;
mod const_proj;
mod construct;
mod consts;
mod count;
mod cse;
mod expr;
mod fold;
mod frame;
mod interp;
mod maps;
mod materialize;
mod member;
mod member_space;
mod quant_opt;
mod refs;
mod regions;
mod select;
mod seq_rec;
mod set_rec;
mod sets;
mod sort_seq;
mod stmt;
pub(crate) mod summary;
pub use summary::AnalyzedTyping;
mod summary_hir;
pub(crate) mod templates;
mod totality;
mod typed;

use std::sync::Arc;

use tlx_eval::enumerate::Action;
use tlx_eval::env::{Binding, Env, OpVal};
use tlx_eval::Interp;
use tlx_layout::Shape;
use tlx_sema::hir::{self, LocalId, OpRef};
use tlx_value::Value;

use crate::ir::*;
use crate::types::Typing;

use frame::Frame;
use materialize::Materialized;

pub(crate) use regions::{free_temps, stmt_bound_temps};
pub(crate) use sets::{flat_radices, interval_ranked_set, interval_unrank_table, rankable, union_radices, word_ranked_set};

/// Why an action could not be lowered (it is then interpreted).
#[derive(Clone, Debug)]
pub struct Unsupported(pub String);

type LResult<T> = Result<T, Unsupported>;

fn unsupported<T>(msg: impl Into<String>) -> LResult<T> {
    Err(Unsupported(msg.into()))
}

/// Maximum number of statement nodes per action (CPS duplication budget).
const STMT_BUDGET: usize = 20_000;
/// Cumulative lowering work budget per action pass (monotone: never rewound
/// when speculative probes discard `stmts`).
const WORK_BUDGET: usize = STMT_BUDGET * 8;
/// Cumulative expression-lowering step budget per entry point (deterministic,
/// monotone: never rewound by speculative probes).
const EXPR_WORK_BUDGET: usize = WORK_BUDGET;
/// Per-call expression-lowering step budget at an outermost operator/function
/// inlining site so one pathological recursive expansion falls back cleanly to
/// `ExprKind::Interp` without forcing unrelated sibling expressions out of
/// native compilation.
const EXPR_CALL_BUDGET: usize = 12_000;
const BUDGET_EXCEEDED: &str = "statement budget exceeded";
/// Maximum operator inlining depth.
const INLINE_DEPTH: usize = 64;
/// Levels a RECURSIVE operator is unrolled in compiled code.
const RECURSION_UNROLL: usize = 6;
/// Levels a recursion whose arguments are compile-time constants (or passed
/// through unchanged) is unrolled: its conditions fold, so each level is
/// one instance of the body.
const CONST_RECURSION_UNROLL: usize = 64;

/// Lowering-time binding of a local.
#[derive(Clone)]
enum LBind {
    /// A runtime IR value.
    Ir(Expr),
    /// A call-by-name argument: lowered where it is used.
    Thunk(hir::Expr, LEnv),
    /// An operator argument.
    Op(LOp),
}

/// An operator-valued argument.
#[derive(Clone)]
enum LOp {
    Ref(OpRef),
    Lambda(Arc<[LocalId]>, hir::Expr, LEnv),
}

/// Lowering environment: IR bindings layered over the interpreter
/// environment of the action instance (constant parameter bindings).
#[derive(Clone)]
struct LEnv {
    binds: Arc<Vec<(LocalId, LBind)>>,
    base: Env,
}

impl LEnv {
    fn new(base: Env) -> LEnv {
        LEnv { binds: Arc::new(Vec::new()), base }
    }

    fn bind(&self, l: LocalId, b: LBind) -> LEnv {
        let mut v = (*self.binds).clone();
        v.push((l, b));
        LEnv { binds: Arc::new(v), base: self.base.clone() }
    }

    fn lookup(&self, l: LocalId, prog: &tlx_sema::Program) -> Option<LBind> {
        if let Some((_, b)) = self.binds.iter().rev().find(|(x, _)| *x == l) {
            return Some(b.clone());
        }
        match self.base.lookup(l)? {
            Binding::Val(v) => Some(LBind::Ir(val_lit(v.clone()))),
            Binding::Op(OpVal::Ref(r)) => Some(LBind::Op(LOp::Ref(*r))),
            Binding::Op(OpVal::Lambda(lam)) => {
                Some(LBind::Op(LOp::Lambda(lam.params.clone(), lam.body.clone(), LEnv::new(lam.env.clone()))))
            }
            Binding::Thunk(t) => Some(LBind::Thunk(t.expr.clone(), LEnv::new(t.env.clone()))),
            Binding::Name(id, env) => Some(LBind::Thunk(prog.arena_expr(*id).clone(), LEnv::new(env.clone()))),
            Binding::LetCache(_) => None,
        }
    }
}

/// A pending conjunct of a continuation.
#[derive(Clone)]
enum Item {
    Expr(hir::Expr, LEnv),
    /// `<<A>>_sub`: `sub` must change.
    MustChange(hir::Expr, LEnv),
    /// End of the body of `Repeat` `id`: count the path.
    Count(u32),
}

/// Continuation: pending conjuncts (innermost first).
#[derive(Clone, Default)]
struct Cont(Option<Arc<(Item, Cont)>>);

impl Cont {
    fn push(&self, item: Item) -> Cont {
        Cont(Some(Arc::new((item, self.clone()))))
    }
}

/// Static enumeration state.
#[derive(Clone)]
struct St {
    /// Lowering Init (variables are assigned unprimed).
    init: bool,
    /// Next-state variables assigned on this path.
    assigned: Vec<bool>,
    /// Operator expansion depth.
    depth: usize,
    /// Enumerating for `ENABLED`: the end of a path emits even if some
    /// variables are not assigned.
    partial: bool,
    /// Counting paths (`count`): a conjunct still pending after the counted
    /// one is volatile, so that no binder may be dropped (`may_elide_binders`).
    pending_volatile: bool,
}

impl St {
    fn new(nvars: usize, init: bool, assigned: bool) -> St {
        St { init, assigned: vec![assigned; nvars], depth: 0, partial: false, pending_volatile: false }
    }

    fn all_assigned(&self) -> bool {
        self.assigned.iter().all(|a| *a)
    }

    /// One operator expansion deeper.
    fn deeper(&self) -> St {
        St { depth: self.depth + 1, ..self.clone() }
    }
}

/// Active recursive call frame tracked by statement lowering (`stmt_stack`)
/// and path counting (`count_stack`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum RecFrame {
    /// A `RECURSIVE` operator expanded by `stmt::go_apply` or `count::count_apply`.
    Def(hir::DefId),
    /// A lazily applied function body expanded by `stmt::go_fn_app` or `count::count_fn_app`.
    FnBody(usize),
}

pub struct Lowerer<'a> {
    ip: &'a Arc<Interp>,
    /// Layout of encoded states.
    pub typing: AnalyzedTyping,
    /// State of the frame being lowered: the temps of the current entry
    /// point or compiled function and its lowering context. Every entry
    /// point starts from an empty frame, and a compiled function body swaps
    /// the caller's frame out and back (see `frame::Frame`). The fields
    /// below outlive a frame.
    frame: Frame,
    /// Statement nodes lowered since the current entry point was entered,
    /// against `STMT_BUDGET` (see `count`). Rewound when a speculative probe
    /// is discarded. Not frame-scoped: the body of a compiled function
    /// lowered within the entry point counts against the same budget
    /// (`calls::lower_fn_body`).
    stmts: usize,
    /// Monotone cumulative lowering work since the current entry point was
    /// entered, against `WORK_BUDGET`. Never rewound by speculative probes.
    total_work: usize,
    /// Monotone expression-lowering step count since the current entry point
    /// was entered, against `expr_limit` (capped by `EXPR_WORK_BUDGET`). Never
    /// rewound by speculative probes.
    expr_work: usize,
    /// Active upper bound on `expr_work` for the current expression scope
    /// (`EXPR_WORK_BUDGET` at entry, tightened to `expr_work + EXPR_CALL_BUDGET`
    /// around outermost inlined calls).
    expr_limit: usize,
    /// Next `Repeat` id. Not frame-scoped: the C backend names the loop
    /// state of a `Stmt::Repeat` after the id (`cgen/stmt.rs`), so the
    /// numbering continues across frames instead of restarting with them.
    repeats: u32,
    /// Which expressions may create strings (not folded at compile time).
    strings: tlx_eval::strings::StringMakers<'a>,
    /// TLC ordering plans, including finite rank tables, shared by shape.
    /// Cached TLC-order plans keyed by `(shape, with_rank_keys)`: `false` for
    /// tree-only plans (`SortedMapKeys`), `true` for `OrderedSet` plans that
    /// append bitset rank keys when `bitset_universe(&shape).is_some()`.
    order_plans: std::collections::HashMap<(Shape, bool), Option<Arc<[u64]>>>,
    /// Values of closed constant expressions that do not depend on the
    /// environment, by expression identity (see `const_value`; the
    /// expression is kept alive so that its address is not reused).
    const_cache: std::cell::RefCell<std::collections::HashMap<usize, (Arc<hir::ExprKind>, Option<Value>)>>,
    /// Compiled functions (RECURSIVE operators).
    calls: calls::Calls,
    /// Count the paths of non-assigning branching conjuncts instead of
    /// enumerating them (see `count`).
    count_branches: bool,
    /// Active recursive user-defined operators and lazily applied function
    /// bodies being expanded by `stmt::{go_apply, go_fn_app}` (recursion depth
    /// bound; balanced on every `Ok` and `Err` via `with_stmt_frame`).
    stmt_stack: Vec<RecFrame>,
    /// Active recursive operators and lazily applied function bodies being
    /// counted by `count::{count_apply, count_fn_app}` (balanced on every `Ok`
    /// and `Err` via `with_count_frame`).
    count_stack: Vec<RecFrame>,
    /// Shape boxed regions (R3 folding, R9 widening and hoisting; see
    /// `regions`); tests turn it off.
    pub regions: bool,
    /// `-tlc`: TLC compatibility mode. Unused existential binders are only
    /// elided in the default mode (they change generated transition counts).
    compatibility: bool,
    /// `TLX_PARANOID=1`: keep unused leading binders in lockstep with
    /// `Enumerator::exists`, which bypasses elision under `bypass_fast_paths()`.
    paranoid: bool,
    /// Guard preventing nested speculative totality probes in deferred-argument
    /// lowering (prevents exponential `2^D` compile-time blowup).
    probing_totality: bool,
    /// Next fresh synthetic `LocalId` (above all HIR locals and strictly below
    /// `tlx_eval::env`'s reserved key ranges, `<= u32::MAX / 8`).
    next_synthetic_local: u32,
}

// The frame-scoped fields are read and written as `self.<field>`, so that
// the rest of the lowering needs no `self.frame.` prefix and the swap around
// a compiled function body (see `frame::Frame::swap`) cannot be forgotten in
// one place. The frame has no inherent methods that collide with a
// `Lowerer` method, so method calls still resolve to the lowerer.
impl std::ops::Deref for Lowerer<'_> {
    type Target = Frame;

    fn deref(&self) -> &Frame {
        &self.frame
    }
}

impl std::ops::DerefMut for Lowerer<'_> {
    fn deref_mut(&mut self) -> &mut Frame {
        &mut self.frame
    }
}

impl<'a> Lowerer<'a> {
    /// Lowering for encoded states in `layout`.
    pub fn with_typing(ip: &'a Arc<Interp>, typing: Typing) -> Lowerer<'a> {
        Lowerer {
            ip,
            typing: AnalyzedTyping::new(typing),
            frame: Frame::default(),
            stmts: 0,
            total_work: 0,
            expr_work: 0,
            expr_limit: EXPR_WORK_BUDGET,
            repeats: 0,
            strings: tlx_eval::strings::StringMakers::typed(ip),
            order_plans: Default::default(),
            const_cache: Default::default(),
            calls: Default::default(),
            count_branches: false,
            stmt_stack: Vec::new(),
            count_stack: Vec::new(),
            regions: true,
            compatibility: false,
            paranoid: ip.is_paranoid(),
            probing_totality: false,
            next_synthetic_local: u32::try_from(ip.prog.locals.len()).unwrap_or(u32::MAX / 8),
        }
    }

    /// Run `f` with `probing_totality` set, restoring the previous value on exit.
    pub(super) fn with_totality_probe<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = std::mem::replace(&mut self.probing_totality, true);
        let out = f(self);
        self.probing_totality = prev;
        out
    }

    /// Allocate a fresh synthetic `LocalId` outside the program's HIR locals
    /// and strictly inside the ordinary-local range (`0 ..= u32::MAX / 8`).
    fn fresh_local(&mut self) -> Option<LocalId> {
        const MAX_ORDINARY_LOCAL: u32 = u32::MAX / 8;
        if self.next_synthetic_local >= MAX_ORDINARY_LOCAL {
            return None;
        }
        let id = LocalId(self.next_synthetic_local);
        self.next_synthetic_local += 1;
        Some(id)
    }

    /// Set TLC compatibility mode (`-tlc`).
    pub(crate) fn set_compatibility(&mut self, compatibility: bool) {
        self.compatibility = compatibility;
    }

    /// Set paranoid cross-check mode (`TLX_PARANOID=1`).
    pub(crate) fn set_paranoid(&mut self, paranoid: bool) {
        self.paranoid = paranoid;
    }

    /// The typing, with the shapes and functions registered while lowering.
    pub fn into_typing(self) -> Typing {
        self.typing.into_inner()
    }

    /// Next unused `Repeat` id (for preserving id uniqueness across cached IR).
    pub(crate) fn repeats(&self) -> u32 {
        self.repeats
    }

    /// Advance the `Repeat` id counter past any ids used in reused IR.
    pub(crate) fn set_repeats(&mut self, n: u32) {
        self.repeats = self.repeats.max(n);
    }

    // ------------------------------------------------------------------
    // entry points

    pub fn lower_action(&mut self, a: &Action) -> LResult<ActionFn> {
        self.lower_action_template(a.name.clone(), &a.expr, &a.env, &[])
    }

    /// Lower an action (or parameterized action template) with `params` bound
    /// as entry-initialized `ActionFn::params` temporaries in `base_env`.
    pub fn lower_action_template(&mut self, name: Arc<str>, e: &hir::Expr, base_env: &Env, params: &[(LocalId, Ty)]) -> LResult<ActionFn> {
        match self.lower_stmt_fn_with_params(name.clone(), e, LEnv::new(base_env.clone()), params, false) {
            // Enumerating every branch is too large: count the paths of
            // non-assigning conjuncts instead.
            Err(Unsupported(m)) if m == BUDGET_EXCEEDED => {
                self.count_branches = true;
                let r = self.lower_stmt_fn_with_params(name, e, LEnv::new(base_env.clone()), params, false);
                self.count_branches = false;
                r
            }
            r => r,
        }
    }

    pub fn lower_init(&mut self, init: &hir::Expr) -> LResult<ActionFn> {
        self.lower_stmt_fn_with_params("Init".into(), init, LEnv::new(Env::default()), &[], true)
    }

    /// Lower all actions of a model into `K <= N` compiled templates plus their
    /// shared [`ActionDispatch`] table (standalone entry point without an
    /// incremental reuse cache).
    pub fn lower_actions(&mut self, actions: &[Action], notes: &mut Vec<String>) -> templates::LoweredActions {
        self.lower_actions_templated(actions, None, notes)
    }

    /// A state predicate (invariant).
    pub fn lower_pred(&mut self, name: &str, e: &hir::Expr) -> PredFn {
        self.lower_pred_fn(name, e, false)
    }

    /// A predicate over a transition (an action property such as
    /// `[A]_v`): every variable has a next-state value.
    pub fn lower_trans_pred(&mut self, name: &str, e: &hir::Expr) -> PredFn {
        self.lower_pred_fn(name, e, true)
    }

    /// Run `f` in a fresh frame and put the caller's frame back afterwards.
    ///
    /// Every entry point and every compiled function body lowers from an
    /// empty frame (CODE-12). The frame the caller was in must be restored on
    /// every supported exit, so the `?` inside `f` cannot leave the failed
    /// frame in place: the swap back happens once, after `f` returned.
    fn in_frame<T>(&mut self, f: impl FnOnce(&mut Self) -> LResult<T>) -> LResult<T> {
        let outer = self.frame.swap();
        let r = f(self);
        self.frame = outer;
        r
    }

    fn lower_stmt_fn_with_params(
        &mut self,
        name: Arc<str>,
        e: &hir::Expr,
        base_env: LEnv,
        params: &[(LocalId, Ty)],
        init: bool,
    ) -> LResult<ActionFn> {
        tlx_value::fuel::with_fuel(tlx_eval::Interp::PROBE_PASS_FUEL, || {
            self.stmts = 0;
            self.total_work = 0;
            self.expr_work = 0;
            self.expr_limit = EXPR_WORK_BUDGET;
            debug_assert!(self.stmt_stack.is_empty() && self.count_stack.is_empty());
            self.in_frame(|this| {
                let mut param_temps = Vec::with_capacity(params.len());
                let mut env = base_env;
                for &(local, ty) in params {
                    let t = this.temp(ty);
                    param_temps.push(t);
                    env = env.bind(local, LBind::Ir(temp_ref(ty, t)));
                }
                let st = St::new(this.nvars(), init, false);
                let mut body = this.go(e, &env, &Cont::default(), &st)?;
                if this.expr_unwind {
                    return unsupported("shadowed expression fallback");
                }
                this.hoist_stmt(&mut body);
                crate::ir::lut::fold_stmt(&mut body, &this.typing);
                // The action's temps are the frame's; `ActionFn` keeps them and
                // the caller's frame comes back.
                let temps = std::mem::take(&mut this.frame.temps);
                Ok(ActionFn { name, params: param_temps, temps, body })
            })
        })
    }

    /// A state predicate (`transition` false) or transition predicate in
    /// the interpreter environment `env` (e.g. a quantified liveness atom).
    pub fn lower_pred_in(&mut self, name: &str, e: &hir::Expr, env: &Env, transition: bool) -> PredFn {
        self.lower_pred_env(name, e, LEnv::new(env.clone()), transition, false).0
    }

    /// A liveness action-atom transition predicate in the interpreter
    /// environment `env`. Matches TLC's `LNAction.eval`: a top-level `<<A>>_v`
    /// atom checks `v' # v` first and short-circuits `A` on stuttering steps,
    /// while non-subscripted atoms (including `[A]_v`) keep `Tool.evalApplImpl`
    /// evaluation order.
    ///
    /// Also returns whether a top-level `<<A>>_v` subscript check (`v' = v`)
    /// is statically proven pure and total over the current state layout, so
    /// `action_masks`-skipped edges can omit decoding and checking `v' = v`.
    pub fn lower_live_action_in(&mut self, name: &str, e: &hir::Expr, env: &Env) -> (PredFn, bool) {
        self.lower_pred_env(name, e, LEnv::new(env.clone()), true, true)
    }

    /// An action that computes the state expression `e` (e.g. the VIEW) in
    /// the encoding of variable `var` of the typing's layout, assigns it to
    /// that next-state variable and emits; the other variables of the
    /// emitted state are meaningless. `var` may be an extra variable that
    /// the spec does not declare.
    pub fn lower_value_action(&mut self, name: &str, e: &hir::Expr, var: usize) -> Option<ActionFn> {
        tlx_value::fuel::with_fuel(tlx_eval::Interp::PROBE_PASS_FUEL, || {
            let sid = *self.typing.var_sid.get(var)?;
            // No fallible step follows, so the plain swap is the whole scope.
            let outer = self.frame.swap();
            self.stmts = 0;
            self.total_work = 0;
            self.expr_work = 0;
            self.expr_limit = EXPR_WORK_BUDGET;
            let st = St::new(self.nvars(), false, false);
            self.mat = Some(Materialized::default());
            let v = self.expr_into(e, &LEnv::new(Env::default()), &st, sid);
            debug_assert!(!self.expr_unwind);
            let v = self.coerce_enc(v, sid);
            let mut value = self.wrap_materialized(v);
            self.hoist_pred(&mut value);
            crate::ir::lut::fold_expr(&mut value, &self.typing);
            let temps = std::mem::take(&mut self.frame.temps);
            self.frame = outer;
            Some(ActionFn {
                name: name.into(),
                params: Vec::new(),
                temps,
                body: Stmt::Assign { var: var as u32, value, body: Box::new(Stmt::Emit) },
            })
        })
    }

    fn lower_pred_fn(&mut self, name: &str, e: &hir::Expr, transition: bool) -> PredFn {
        self.lower_pred_env(name, e, LEnv::new(Env::default()), transition, false).0
    }

    fn lower_pred_env(&mut self, name: &str, e: &hir::Expr, env: LEnv, transition: bool, live_action: bool) -> (PredFn, bool) {
        tlx_value::fuel::with_fuel(tlx_eval::Interp::PROBE_PASS_FUEL, || {
            // Infallible operator lowering: the plain swap is the whole scope.
            let outer = self.frame.swap();
            self.stmts = 0;
            self.total_work = 0;
            self.expr_work = 0;
            self.expr_limit = EXPR_WORK_BUDGET;
            let st = St::new(self.nvars(), false, transition);
            self.mat = Some(Materialized::default());
            let mut sub_total = false;
            let body = match &*e.kind {
                hir::ExprKind::AngleAction { action, sub } if live_action => {
                    debug_assert!(!st.init && !self.primed);
                    let u = self.unchanged_typed(sub, &env, &st);
                    let mat_ok = self.mat.as_ref().is_none_or(materialize::Materialized::is_empty);
                    sub_total = mat_ok && self.total_filter_predicate(&u) && !self.hir_volatile(sub, &env, 0);
                    let a = self.with_guarded_branch(true, |this| this.bool_expr(action, &env, &st));
                    and(vec![not(u), a])
                }
                _ => self.bool_expr(e, &env, &st),
            };
            debug_assert!(!self.expr_unwind);
            let mut body = self.wrap_materialized(body);
            self.hoist_pred(&mut body);
            crate::ir::lut::fold_expr(&mut body, &self.typing);
            let temps = std::mem::take(&mut self.frame.temps);
            self.frame = outer;
            (PredFn { name: name.into(), temps, body }, sub_total)
        })
    }

    // ------------------------------------------------------------------
    // small helpers

    fn nvars(&self) -> usize {
        self.ip.prog.vars.len()
    }

    /// Type of state variable `v` (its encoding).
    fn var_ty(&self, v: usize) -> Ty {
        self.typing.var_ty(v)
    }

    /// Shape of state variable `v`.
    fn var_sid(&self, v: usize) -> ShapeId {
        self.typing.var_sid[v]
    }

    fn var_expr(&self, v: usize) -> Expr {
        Expr::new(self.var_ty(v), ExprKind::Var(v as u32))
    }

    fn next_var_expr(&self, v: usize) -> Expr {
        Expr::new(self.var_ty(v), ExprKind::NextVar(v as u32))
    }

    fn temp(&mut self, ty: Ty) -> Temp {
        self.temps.push(ty);
        (self.temps.len() - 1) as Temp
    }

    /// `r`, a result decided by the shape of `x` alone (e.g. `Len` of a
    /// fixed-length tuple), with `x` still evaluated first unless that
    /// cannot fail: TLC evaluates the operand and reports its errors, and
    /// an encoded value may carry a runtime layout miss (a `Fail` bailing
    /// out to the interpreter, e.g. an EXCEPT value that does not fit the
    /// slot's shape) that the shape does not show.
    fn after_eval(&mut self, x: Expr, r: Expr) -> Expr {
        if self.cannot_fail(&x) {
            return r;
        }
        let (_, bind) = self.share(x);
        let_in(bind, r)
    }

    /// Whether evaluating `x` cannot fail: a constant, (a part of) a
    /// variable or temp, or an application of one whose argument is always
    /// in the domain (an atom table without absent entries, an integer
    /// whose range is covered).
    fn cannot_fail(&mut self, x: &Expr) -> bool {
        match &*x.kind {
            ExprKind::Const(_) | ExprKind::ConstWords(_) | ExprKind::Var(_) | ExprKind::NextVar(_) | ExprKind::Temp(_) => true,
            ExprKind::Slice { base, .. } => self.cannot_fail(base),
            ExprKind::Index { base, arg, map, .. } => {
                let covered = match map {
                    IndexMap::Table(t) => match &*arg.kind {
                        // A binder over a constant list: only its elements.
                        ExprKind::Temp(a) if self.temp_words.contains_key(a) => {
                            self.temp_words[a].iter().all(|&w| t.get(w as usize).is_some_and(|&s| s >= 0))
                        }
                        _ => t.iter().all(|&s| s >= 0),
                    },
                    IndexMap::IntRange { lo, n } => self.int_range(arg).is_some_and(|(a, b)| a >= *lo && b < *lo + *n as i64),
                };
                covered && self.cannot_fail(base) && self.cannot_fail(arg)
            }
            _ => false,
        }
    }

    /// Whether `Convert(from -> to)` is guaranteed not to fail at runtime.
    fn infallible_convert(&self, from: Ty, to: Ty) -> bool {
        from == to
            || to == Ty::Val
            || matches!((self.shape_of(from), to), (Some(Shape::Int { .. }), Ty::Int) | (Some(Shape::Bool), Ty::Bool))
            || matches!((from, self.shape_of(to)), (Ty::Bool, Some(Shape::Bool)))
    }

    /// `x` itself if it is trivial to duplicate, else a fresh temp together
    /// with the binding to wrap around its uses (see `let_in`).
    fn share(&mut self, x: Expr) -> (Expr, Option<(Temp, Expr)>) {
        if is_trivial_with(&x, &|from, to| self.infallible_convert(from, to)) {
            return (x, None);
        }
        let t = self.temp(x.ty);
        self.note_temp(t, &x);
        (temp_ref(x.ty, t), Some((t, x)))
    }

    /// A fresh temp of type `ety` bound to the elements of iteration source
    /// `src`; the possible encodings of a constant list of one-word
    /// elements are recorded (an application of a function to it is then
    /// known to be in the domain, see `cannot_fail`).
    fn iter_temp(&mut self, ety: Ty, src: &Expr) -> Temp {
        let t = self.temp(ety);
        if let ExprKind::ConstElems { words, count, .. } = &*src.kind {
            if words.len() == *count as usize {
                self.temp_words.insert(t, words.clone());
            }
        } else if ety == Ty::Int {
            if let ExprKind::IntRange(lo, hi) = &*src.kind {
                if let Some((a, b)) = self.interval_range(lo, hi) {
                    if a <= b {
                        self.temp_ranges.insert(t, (a, b));
                    }
                }
            }
        }
        t
    }

    /// Static `(lo_min, hi_max)` bounds for `lo..hi`, when both endpoints have
    /// known integer ranges.
    pub(super) fn interval_range(&mut self, lo: &Expr, hi: &Expr) -> Option<(i64, i64)> {
        let (a, _) = self.int_range(lo)?;
        let (_, b) = self.int_range(hi)?;
        Some((a, b))
    }

    /// Upper bound on the element count of `lo..hi`, when both endpoints have
    /// known static ranges.
    pub(super) fn interval_span(&mut self, lo: &Expr, hi: &Expr) -> Option<usize> {
        let (a, b) = self.interval_range(lo, hi)?;
        interval_span_of(a, b)
    }

    /// Record what is statically known about the value `x` bound to temp
    /// `t`: the range of an integer, a cardinality bound of a set.
    fn note_temp(&mut self, t: Temp, x: &Expr) {
        if x.ty == Ty::Int {
            if let Some(r) = self.int_range(x) {
                self.temp_ranges.insert(t, r);
            }
        } else if let Some(n) = self.card_bound(x) {
            self.temp_cards.insert(t, n);
        }
    }

    /// Count a statement or path-count node against the emitted-tree budget
    /// (`STMT_BUDGET`, rewound when a speculative probe is discarded) and the
    /// monotone cumulative lowering-work budget (`WORK_BUDGET`, never rewound).
    fn count(&mut self) -> LResult<()> {
        if self.expr_unwind {
            return unsupported("shadowed expression fallback");
        }
        self.stmts += 1;
        self.total_work += 1;
        if self.stmts > STMT_BUDGET {
            return unsupported(BUDGET_EXCEEDED);
        }
        if self.total_work > WORK_BUDGET {
            return unsupported(if self.count_branches { "action lowering work budget exceeded" } else { BUDGET_EXCEEDED });
        }
        Ok(())
    }

    /// Account one expression-lowering step against `expr_limit`. Returns
    /// `true` once unwinding (setting `expr_unwind`) so callers short-circuit.
    fn step_expr_work(&mut self) -> bool {
        if self.expr_unwind {
            return true;
        }
        self.expr_work += 1;
        if self.expr_work > self.expr_limit {
            self.expr_unwind = true;
            return true;
        }
        false
    }

    /// Guard a top-level expression lowering (`expr_depth == 0 && !keep_lazy`):
    /// if the expression budget or a shadowed `capture()` triggers unwinding,
    /// restores the frame and falls back cleanly to `try_interp(e, env)`.
    fn with_root_expr_guard(&mut self, e: &hir::Expr, env: &LEnv, into: Option<ShapeId>, f: impl FnOnce(&mut Self) -> Expr) -> Expr {
        let is_root = self.expr_depth == 0 && !self.keep_lazy;
        if is_root && self.expr_work >= self.expr_limit {
            if let Some(x) = self.try_interp(e, env) {
                return match into {
                    Some(sid) => self.coerce_enc(x, sid),
                    None => x,
                };
            }
            self.expr_unwind = true;
            return Expr::new(into.map_or(Ty::Val, Ty::Enc), ExprKind::Fail("expression lowering unwind".into()));
        }
        let mark = is_root.then(|| self.frame.snapshot());
        self.expr_depth += 1;
        let out = f(self);
        self.expr_depth -= 1;
        if let Some(mark) = mark {
            if self.expr_unwind {
                self.frame.restore_keeping_unwind(mark);
                if let Some(x) = self.try_interp(e, env) {
                    self.expr_unwind = false;
                    return match into {
                        Some(sid) => self.coerce_enc(x, sid),
                        None => x,
                    };
                }
            }
        }
        out
    }

    /// Guard an outermost operator/function inlining (`inline_stack.is_empty()`
    /// and `!keep_lazy`) with a per-call `EXPR_CALL_BUDGET` window; on unwind,
    /// restores the frame and falls back to `try_interp(fallback, env)`.
    fn with_expr_call_guard(
        &mut self,
        fallback: &hir::Expr,
        env: &LEnv,
        into: Option<ShapeId>,
        f: impl FnOnce(&mut Self) -> Option<Expr>,
    ) -> Option<Expr> {
        if !self.inline_stack.is_empty() || self.keep_lazy {
            return f(self);
        }
        let mark = self.frame.snapshot();
        let prev_limit = self.expr_limit;
        self.expr_limit = prev_limit.min(self.expr_work.saturating_add(EXPR_CALL_BUDGET));
        let out = f(self);
        self.expr_limit = prev_limit;
        if self.expr_unwind {
            self.frame.restore_keeping_unwind(mark);
            if let Some(x) = self.try_interp(fallback, env) {
                self.expr_unwind = false;
                return Some(match into {
                    Some(sid) => self.coerce_enc(x, sid),
                    None => x,
                });
            }
            return None;
        }
        out
    }

    /// Run `f` with `self.keep_lazy` set to `lazy`, restoring the previous
    /// value on every return path (including `?` / early `None`; `CODE-12`).
    pub(super) fn with_keep_lazy<T>(&mut self, lazy: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = std::mem::replace(&mut self.keep_lazy, lazy);
        let out = f(self);
        self.keep_lazy = prev;
        out
    }

    /// Run `f` with `in_guarded_branch` set to `self.in_guarded_branch || guarded`,
    /// restoring the previous value on every return path (`CODE-12`).
    pub(super) fn with_guarded_branch<T>(&mut self, guarded: bool, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = self.in_guarded_branch;
        self.in_guarded_branch = prev || guarded;
        let out = f(self);
        self.in_guarded_branch = prev;
        out
    }

    /// Run a speculative lowering probe `f` transactionally: if `f` returns
    /// `None` or newly trips `self.expr_unwind`, restores `self.frame` to its
    /// pre-probe snapshot and resets `self.expr_unwind` (keeping monotone
    /// `self.expr_work` intact so repeated failing probes cannot spin).
    pub(super) fn try_speculative<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        if self.expr_unwind {
            return None;
        }
        let mark = self.frame.snapshot();
        let seen_helpers = self.calls.seen_helpers_mark();
        let res = f(self);
        if res.is_none() || self.expr_unwind {
            self.frame.restore(mark);
            self.calls.restore_seen_helpers(seen_helpers);
            self.expr_unwind = false;
            return None;
        }
        res
    }

    /// Run `f` with `frame` pushed onto `stmt_stack`, popping on both `Ok` and `Err`.
    fn with_stmt_frame<T>(&mut self, frame: RecFrame, f: impl FnOnce(&mut Self) -> LResult<T>) -> LResult<T> {
        self.stmt_stack.push(frame);
        let r = f(self);
        self.stmt_stack.pop();
        r
    }

    /// Run `f` with `frame` pushed onto `count_stack`, popping on both `Ok` and `Err`.
    fn with_count_frame<T>(&mut self, frame: RecFrame, f: impl FnOnce(&mut Self) -> LResult<T>) -> LResult<T> {
        self.count_stack.push(frame);
        let r = f(self);
        self.count_stack.pop();
        r
    }

    /// Base environment for the body of definition `d`: a LET definition
    /// sees the environment of its use, a module-level one starts empty.
    fn def_env(&self, d: hir::DefId, env: &LEnv) -> LEnv {
        if self.ip.prog.def_is_let(d) {
            env.clone()
        } else {
            LEnv::new(Env::default())
        }
    }

    // ------------------------------------------------------------------
    // shapes (typed lowering)

    fn shape_of(&self, t: Ty) -> Option<&Shape> {
        match t {
            Ty::Enc(sid) => Some(self.typing.shape(sid)),
            _ => None,
        }
    }

    /// Intern `s`.
    fn sid(&mut self, s: &Shape) -> ShapeId {
        self.typing.id(s)
    }

    /// Words of the encoding of `s` (interning it).
    fn words_of(&mut self, s: &Shape) -> u32 {
        let id = self.sid(s);
        self.words(id)
    }

    /// Words of the encoding of interned shape `sid`.
    fn words(&self, sid: ShapeId) -> u32 {
        self.typing.words(sid)
    }

    /// The word at `offset` of `base`, holding an integer in `0..=hi`.
    fn int_word(&mut self, base: Expr, offset: usize, hi: i64) -> Expr {
        let sid = self.sid(&Shape::Int { lo: 0, hi });
        Expr::new(Ty::Int, ExprKind::Convert(Expr::new(Ty::Enc(sid), ExprKind::Slice { base, loc: FieldLoc::Words(offset) })))
    }

    /// Build a composite of shape `sid` (`Record`, `Tuple`, `Fcn`) from its
    /// component expressions `parts`: emits `Pack` when any field is sub-word
    /// packed, else `Concat`.
    fn pack_shape(&self, sid: ShapeId, parts: Vec<Expr>) -> Expr {
        let fl = FieldLayout::of_shape(self.typing.shape(sid)).expect("product/fcn shape");
        let mut locs = fl.locs.into_vec();
        for i in 0..parts.len().saturating_sub(locs.len()) {
            locs.push(FieldLoc::Words(fl.words + i));
        }
        debug_assert_eq!(locs.len(), parts.len());
        self.pack_locs(sid, locs, parts)
    }

    /// Build a composite of shape `sid` placing `parts[i]` at `locs[i]`: emits
    /// `Concat` when all locations are contiguous word offsets covering
    /// `words(sid)`, else `Pack`.
    fn pack_locs(&self, sid: ShapeId, locs: Vec<FieldLoc>, parts: Vec<Expr>) -> Expr {
        let has_bits = locs.iter().any(|l| matches!(l, FieldLoc::Bits(_)));
        if !has_bits {
            let mut off = 0usize;
            let mut contiguous = true;
            for (loc, p) in locs.iter().zip(&parts) {
                let FieldLoc::Words(w) = *loc else { unreachable!() };
                let Ty::Enc(psid) = p.ty else {
                    contiguous = false;
                    break;
                };
                if w != off {
                    contiguous = false;
                    break;
                }
                off += self.words(psid) as usize;
            }
            if contiguous && off == self.words(sid) as usize {
                return Expr::new(Ty::Enc(sid), ExprKind::Concat(parts));
            }
        }
        Expr::new(Ty::Enc(sid), ExprKind::Pack { locs: locs.into(), parts })
    }
}

// ---------------------------------------------------------------------------
// IR construction helpers

/// A boxed constant.
fn val_lit(v: Value) -> Expr {
    Expr::new(Ty::Val, ExprKind::Const(v))
}

fn bool_lit(b: bool) -> Expr {
    Expr::new(Ty::Bool, ExprKind::Const(if b { Value::TRUE } else { Value::FALSE }))
}

fn int_lit(i: i64) -> Expr {
    Expr::new(Ty::Int, ExprKind::Const(Value::Int(i)))
}

/// A constant, unboxed when scalar.
fn const_expr(v: Value) -> Expr {
    match v {
        Value::Bool(_) => Expr::new(Ty::Bool, ExprKind::Const(v)),
        Value::Int(_) => Expr::new(Ty::Int, ExprKind::Const(v)),
        v => val_lit(v),
    }
}

fn temp_ref(ty: Ty, t: Temp) -> Expr {
    Expr::new(ty, ExprKind::Temp(t))
}

fn not(x: Expr) -> Expr {
    Expr::new(Ty::Bool, ExprKind::Not(x))
}

fn and(parts: Vec<Expr>) -> Expr {
    Expr::new(Ty::Bool, ExprKind::And(parts))
}

fn or(parts: Vec<Expr>) -> Expr {
    let mut parts = int_ranges(parts);
    if parts.len() == 1 {
        return parts.pop().unwrap();
    }
    Expr::new(Ty::Bool, ExprKind::Or(parts))
}

/// Adjacent disjuncts `x = c1`, `x = c2`, ... (the same integer `x`,
/// consecutive constants in any order) as one range test
/// `c_min <= x /\ x <= c_max` (e.g. `x \in {-1, 0, 1}`).
fn int_ranges(parts: Vec<Expr>) -> Vec<Expr> {
    fn eq_const(e: &Expr) -> Option<(&Expr, i64)> {
        let ExprKind::Eq(a, b) = &*e.kind else { return None };
        match (&*a.kind, &*b.kind) {
            (_, ExprKind::Const(Value::Int(c))) if a.ty == Ty::Int => Some((a, *c)),
            (ExprKind::Const(Value::Int(c)), _) if b.ty == Ty::Int => Some((b, *c)),
            _ => None,
        }
    }
    let mut out: Vec<Expr> = Vec::with_capacity(parts.len());
    let mut i = 0;
    while i < parts.len() {
        let Some((x, c)) = eq_const(&parts[i]).filter(|(x, _)| simple_int(x)) else {
            out.push(parts[i].clone());
            i += 1;
            continue;
        };
        let mut cs = vec![c];
        let mut j = i + 1;
        while let Some((y, d)) = parts.get(j).and_then(eq_const) {
            if !same_simple(x, y) {
                break;
            }
            cs.push(d);
            j += 1;
        }
        cs.sort_unstable();
        cs.dedup();
        let (lo, hi) = (cs[0], cs[cs.len() - 1]);
        if cs.len() >= 2 && hi.checked_sub(lo).is_some_and(|d| d as u64 == cs.len() as u64 - 1) {
            let ge = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Ge, x.clone(), int_lit(lo)));
            let le = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, x.clone(), int_lit(hi)));
            out.push(and(vec![ge, le]));
        } else {
            out.extend(parts[i..j].iter().cloned());
        }
        i = j;
    }
    out
}

/// An integer read from a variable or temp (no runtime error, cheap to
/// evaluate twice).
fn simple_int(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Temp(_) | ExprKind::Var(_) | ExprKind::NextVar(_) => true,
        ExprKind::Convert(x) | ExprKind::Slice { base: x, .. } => simple_int(x),
        _ => false,
    }
}

/// Structural equality of two `simple_int` expressions.
fn same_simple(a: &Expr, b: &Expr) -> bool {
    a.ty == b.ty
        && match (&*a.kind, &*b.kind) {
            (ExprKind::Temp(x), ExprKind::Temp(y)) => x == y,
            (ExprKind::Var(x), ExprKind::Var(y)) | (ExprKind::NextVar(x), ExprKind::NextVar(y)) => x == y,
            (ExprKind::Convert(x), ExprKind::Convert(y)) => same_simple(x, y),
            (ExprKind::Slice { base: x, loc: i }, ExprKind::Slice { base: y, loc: j }) => i == j && same_simple(x, y),
            _ => false,
        }
}

/// Upper bound on the element count of an integer interval spanning
/// `[lo_min, hi_max]`.
pub(super) fn interval_span_of(lo_min: i64, hi_max: i64) -> Option<usize> {
    if hi_max < lo_min {
        return Some(0);
    }
    usize::try_from(hi_max as i128 - lo_min as i128 + 1).ok()
}

/// Validate that every operand cardinality enumerated by a set operation fits
/// TLC's 32-bit `interval_len` limit (`<= i32::MAX`) and that the materialized
/// result (using `tighter_result` when tighter than `result_card`) fits
/// `-maxSetSize` (`growth_limit()`).
pub(super) fn checked_set_op_card(
    enumerated_operands: &[Option<usize>],
    result_card: Option<usize>,
    tighter_result: Option<usize>,
) -> Option<usize> {
    for &op_card in enumerated_operands {
        if op_card? > i32::MAX as usize {
            return None;
        }
    }
    let card = match (result_card, tighter_result) {
        (Some(a), Some(b)) => a.min(b),
        (Some(a), None) | (None, Some(a)) => a,
        (None, None) => return None,
    };
    let limit = usize::try_from(tlx_value::limits::growth_limit()).ok()?;
    if card > limit {
        return None;
    }
    Some(card)
}

/// Conjunction, `TRUE` if empty.
fn and_all(parts: Vec<Expr>) -> Expr {
    if parts.is_empty() {
        bool_lit(true)
    } else {
        and(parts)
    }
}

/// Disjunction, `FALSE` if empty.
fn or_any(parts: Vec<Expr>) -> Expr {
    if parts.is_empty() {
        bool_lit(false)
    } else {
        or(parts)
    }
}

fn eq(a: Expr, b: Expr) -> Expr {
    Expr::new(Ty::Bool, ExprKind::Eq(a, b))
}

fn is_false(e: &Expr) -> bool {
    matches!(&*e.kind, ExprKind::Const(Value::Bool(false)))
}

/// Pure, infallible, and cheap: may be duplicated instead of bound to a temp,
/// using `infallible_convert` to decide whether `Convert(from -> to)` cannot
/// fail at runtime.
fn is_trivial_with(x: &Expr, infallible_convert: &impl Fn(Ty, Ty) -> bool) -> bool {
    match &*x.kind {
        ExprKind::Const(_) | ExprKind::ConstWords(_) | ExprKind::Var(_) | ExprKind::NextVar(_) | ExprKind::Temp(_) => true,
        // Cheap to recompute, and keeping the structure (e.g. an integer
        // range) lets consumers specialize.
        ExprKind::Convert(y) => infallible_convert(y.ty, x.ty) && is_trivial_with(y, infallible_convert),
        ExprKind::SeqLen(y) => is_trivial_with(y, infallible_convert),
        ExprKind::ValOp { op: tlx_sema::builtins::Builtin::DotDot, args } => args.iter().all(|a| is_trivial_with(a, infallible_convert)),
        _ => false,
    }
}

/// Pure, infallible, and cheap: may be duplicated instead of bound to a temp.
/// Without shape information, only conversions known infallible from `Ty` alone
/// (`from == to` or `_ -> Ty::Val`) are accepted.
fn is_trivial(x: &Expr) -> bool {
    is_trivial_with(x, &|from, to| from == to || to == Ty::Val)
}

/// `body` under `Let`s. Bindings are given innermost first: the last one is
/// evaluated first, so a binding may use the temps of later ones.
fn let_in(bindings: impl IntoIterator<Item = (Temp, Expr)>, body: Expr) -> Expr {
    bindings.into_iter().fold(body, |b, (temp, value)| Expr::new(b.ty, ExprKind::Let { temp, value, body: b }))
}

fn to_val(x: Expr) -> Expr {
    if x.ty == Ty::Val {
        x
    } else {
        Expr::new(Ty::Val, ExprKind::Convert(x))
    }
}

fn to_bool(x: Expr) -> Expr {
    if x.ty == Ty::Bool {
        x
    } else {
        Expr::new(Ty::Bool, ExprKind::Convert(x))
    }
}

/// The expression of an `as_int`/`as_bool` result, converted or not.
fn either(r: Result<Expr, Expr>) -> Expr {
    match r {
        Ok(x) | Err(x) => x,
    }
}

fn guard(cond: Expr, then: Stmt) -> Stmt {
    Stmt::Guard { cond, then: Box::new(then) }
}

/// `IF c THEN t ELSE f` as a single conditional statement.
fn if_stmt(c: Expr, t: Stmt, f: Stmt) -> Stmt {
    Stmt::If { cond: c, then: Box::new(t), els: Box::new(f) }
}

#[cfg(test)]
mod frame_tests {
    use super::*;
    use tlx_layout::{Layout, Shape};
    use tlx_runtime::Model;
    use tlx_testkit::spec;

    /// A recursive operator is compiled to a function, so lowering `Next`
    /// exercises the nested frame of `calls::lower_fn_body` as well as the
    /// frame of the entry point; `G` is a second, independent function
    /// applied after `F`, whose lowering would see `F` on the inline stack
    /// if the nested frame leaked back into the entry point.
    const SPEC: &str = r#"---- MODULE Frame ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
RECURSIVE F(_), G(_)
F(n) == IF n <= 0 THEN 0 ELSE F(n - 1) + 1
G(n) == IF n <= 0 THEN 0 ELSE G(n - 1) + 1
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = F(x) /\ y' = G(x)
Inv == x <= y + 3 /\ Cardinality({v \in 1..4 : v <= x}) >= 0
====
"#;

    /// `\A` over a state-dependent domain with an assigning body: the
    /// lowering cannot enumerate it and fails, which exercises the error
    /// exit of an entry point.
    const ERR_SPEC: &str = r#"---- MODULE FrameErr ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Next == \A i \in {j \in 1..3 : j <= x} : x' = i
====
"#;

    fn model(src: &str, invariants: bool) -> tlx_eval::InterpModel {
        let cfg = if invariants { "INIT Init\nNEXT Next\nINVARIANT Inv\n" } else { "INIT Init\nNEXT Next\n" };
        spec::load(src, cfg)
    }

    fn lowerer(model: &tlx_eval::InterpModel) -> Lowerer<'_> {
        let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 8 }, Shape::Int { lo: 0, hi: 8 }]));
        Lowerer::with_typing(&model.ip, Typing::new(layout))
    }

    fn action<'a>(model: &'a tlx_eval::InterpModel, name: &str) -> &'a Action {
        model.actions().iter().find(|a| &*a.name == name).unwrap_or_else(|| panic!("no action {name}"))
    }

    /// Put a value a fresh frame does not have in every frame-scoped field:
    /// a frame that the caller's data reached is then visible in the lowered
    /// result and in what the entry point leaves behind.
    fn junk(lw: &mut Lowerer<'_>) {
        lw.frame.temps.push(Ty::Int);
        lw.frame.temp_ranges.insert(0, (1, 2));
        lw.frame.temp_cards.insert(0, 3);
        lw.frame.temp_words.insert(0, vec![1u64, 2].into());
        lw.frame.mat = Some(Materialized::default());
        lw.frame.at = Some(int_lit(7));
        lw.frame.inline_stack = vec![hir::DefId(0)];
        lw.frame.fn_result = vec![(hir::DefId(0), Ty::Int, false)];
        lw.frame.primed = true;
        lw.frame.keep_lazy = true;
        lw.frame.expr_depth = 1;
        lw.frame.expr_unwind = true;
        lw.frame.in_guarded_branch = true;
        lw.frame.fold_unroll_depth = 2;
    }

    /// Every field of `junk` is still there.
    fn assert_junk(lw: &Lowerer<'_>) {
        assert_eq!(lw.frame.temps.len(), 1, "temps");
        assert_eq!(lw.frame.temp_ranges.get(&0), Some(&(1, 2)), "temp_ranges");
        assert_eq!(lw.frame.temp_cards.get(&0), Some(&3), "temp_cards");
        assert!(lw.frame.temp_words.contains_key(&0), "temp_words");
        assert!(lw.frame.mat.is_some(), "mat");
        assert!(lw.frame.at.is_some(), "at");
        assert_eq!(lw.frame.inline_stack, vec![hir::DefId(0)], "inline_stack");
        assert_eq!(lw.frame.fn_result, vec![(hir::DefId(0), Ty::Int, false)], "fn_result");
        assert!(lw.frame.primed, "primed");
        assert!(lw.frame.keep_lazy, "keep_lazy");
        assert_eq!(lw.frame.expr_depth, 1, "expr_depth");
        assert!(lw.frame.expr_unwind, "expr_unwind");
        assert!(lw.frame.in_guarded_branch, "in_guarded_branch");
        assert_eq!(lw.frame.fold_unroll_depth, 2, "fold_unroll_depth");
    }

    /// No frame-scoped field is left behind.
    fn assert_empty(lw: &Lowerer<'_>) {
        assert!(lw.frame.temps.is_empty(), "temps");
        assert!(lw.frame.temp_ranges.is_empty(), "temp_ranges");
        assert!(lw.frame.temp_cards.is_empty(), "temp_cards");
        assert!(lw.frame.temp_words.is_empty(), "temp_words");
        assert!(lw.frame.mat.is_none(), "mat");
        assert!(lw.frame.at.is_none(), "at");
        assert!(lw.frame.inline_stack.is_empty(), "inline_stack");
        assert!(lw.frame.fn_result.is_empty(), "fn_result");
        assert!(!lw.frame.primed, "primed");
        assert!(!lw.frame.keep_lazy, "keep_lazy");
        assert_eq!(lw.frame.expr_depth, 0, "expr_depth");
        assert!(!lw.frame.expr_unwind, "expr_unwind");
        assert!(!lw.frame.in_guarded_branch, "in_guarded_branch");
        assert_eq!(lw.frame.fold_unroll_depth, 0, "fold_unroll_depth");
    }

    fn dump(s: &Stmt) -> String {
        let mut out = String::new();
        crate::ir_fmt::stmt(s, 0, &mut out);
        out
    }

    #[test]
    fn entry_point_ignores_the_caller_frame() {
        let m = model(SPEC, true);
        let reference = {
            let mut lw = lowerer(&m);
            dump(&lw.lower_action(action(&m, "Next")).expect("Next lowers").body)
        };
        let mut lw = lowerer(&m);
        junk(&mut lw);
        let lowered = lw.lower_action(action(&m, "Next")).expect("Next lowers");
        assert_eq!(dump(&lowered.body), reference, "the caller's frame reached the entry point");
        assert_junk(&lw);
    }

    #[test]
    fn entry_point_leaves_no_residue() {
        let m = model(SPEC, true);
        let mut lw = lowerer(&m);
        lw.lower_init(m.init_expr()).expect("Init lowers");
        assert_empty(&lw);
        let i = m.invariant_names().iter().position(|n| n == "Inv").expect("Inv");
        lw.lower_pred("Inv", &m.invariant_exprs()[i]);
        assert_empty(&lw);
        // A forward reference for the prediction: lowering an action that
        // applies two functions leaves neither frame behind either.
        lw.lower_action(action(&m, "Next")).expect("Next lowers");
        assert_empty(&lw);
    }

    #[test]
    fn entry_point_restores_the_caller_frame_on_an_error() {
        let m = model(ERR_SPEC, false);
        let mut lw = lowerer(&m);
        junk(&mut lw);
        match lw.lower_action(action(&m, "Next")) {
            Err(e) => assert!(e.0.contains("state-dependent"), "unexpected error: {}", e.0),
            Ok(_) => panic!("a state-dependent \\A domain over an assigning body must not lower"),
        }
        assert_junk(&lw);
    }

    #[test]
    fn in_frame_runs_empty_and_restores_on_both_exits() {
        let m = model(SPEC, false);
        let mut lw = lowerer(&m);
        junk(&mut lw);
        let inside = lw.in_frame(|this| Ok((this.frame.temps.len(), this.frame.primed))).expect("no error");
        assert_eq!(inside, (0, false), "the body must run in a fresh frame");
        assert_junk(&lw);
        let r: LResult<()> = lw.in_frame(|_| unsupported("boom"));
        assert!(r.is_err(), "the error must propagate");
        assert_junk(&lw);
    }

    #[test]
    fn triviality_binds_fallible_conversions() {
        let m = model(SPEC, false);
        let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 8 }, Shape::Bool, Shape::Dyn]));
        let mut lw = Lowerer::with_typing(&m.ip, Typing::new(layout));
        let int_var = Expr::new(Ty::Enc(lw.typing.var_sid[0]), ExprKind::Var(0));
        let bool_var = Expr::new(Ty::Enc(lw.typing.var_sid[1]), ExprKind::Var(1));
        let dyn_var = Expr::new(Ty::Enc(lw.typing.var_sid[2]), ExprKind::Var(2));

        let int_conv = Expr::new(Ty::Int, ExprKind::Convert(int_var.clone()));
        let bool_conv = Expr::new(Ty::Bool, ExprKind::Convert(bool_var.clone()));
        let dyn_to_int = Expr::new(Ty::Int, ExprKind::Convert(dyn_var.clone()));
        let dyn_to_bool = Expr::new(Ty::Bool, ExprKind::Convert(dyn_var.clone()));
        let dyn_to_val = Expr::new(Ty::Val, ExprKind::Convert(dyn_var));
        let nested_fallible = Expr::new(Ty::Val, ExprKind::Convert(dyn_to_int.clone()));

        // Free `is_trivial` only accepts conversions proven infallible from `Ty` alone.
        assert!(is_trivial(&dyn_to_val));
        assert!(!is_trivial(&int_conv));
        assert!(!is_trivial(&bool_conv));
        assert!(!is_trivial(&dyn_to_int));
        assert!(!is_trivial(&dyn_to_bool));
        assert!(!is_trivial(&nested_fallible));

        // `Lowerer::share` shares the same walker with shape-aware `infallible_convert`.
        assert!(lw.share(int_conv).1.is_none());
        assert!(lw.share(bool_conv).1.is_none());
        assert!(lw.share(dyn_to_val).1.is_none());
        assert!(lw.share(dyn_to_int).1.is_some());
        assert!(lw.share(dyn_to_bool).1.is_some());
        assert!(lw.share(nested_fallible).1.is_some());
    }

    #[test]
    fn forall_instances_refuses_product_over_remaining_budget() {
        // Reduced remaining budget: individual domains (4 <= 5) fit, but their
        // partial product (4 * 4 = 16 > 5) must be refused before allocation.
        let small_spec = "\
---- MODULE SmallForall ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == \\A i, j \\in 1..4 : x' = i + j
====
";
        let m_small = model(small_spec, false);
        let mut lw_small = lowerer(&m_small);
        let act_small = action(&m_small, "Next");
        let hir::ExprKind::Quant { kind: hir::QuantKind::Forall, bounds, .. } = &*act_small.expr.kind else {
            panic!("expected \\A action");
        };
        lw_small.stmts = STMT_BUDGET - 5;
        let err = lw_small.forall_instances(bounds, &LEnv::new(Env::default())).err().expect("product > remaining budget must fail");
        assert!(err.0.contains("budget exceeded"), "unexpected error: {}", err.0);

        // Full production budget: unreachable 1000^3 assigning \A branch must
        // fail cleanly without allocating a billion environments.
        let huge_spec = "\
---- MODULE HugeForall ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN UNCHANGED x
        ELSE \\A i, j, k \\in 1..1000 : x' = i + j + k
====
";
        let m_huge = model(huge_spec, false);
        let mut lw_huge = lowerer(&m_huge);
        let err = lw_huge.lower_action(action(&m_huge, "Next")).expect_err("1000^3 \\A expansion must exceed budget");
        assert!(err.0.contains("budget exceeded"), "unexpected error: {}", err.0);
    }
}

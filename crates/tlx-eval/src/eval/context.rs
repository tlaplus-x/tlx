//! The evaluation context and the state-level definition caches: which
//! states the variables of an expression are read from (`Ctx`, `StateRef`),
//! where an action enumeration reads its current state from (`StateOrigin`),
//! the owned snapshot of a context captured by a lazy value (`Snap`), the
//! memo of 0-ary state-level definitions over one state (`StateMemo`), the
//! per-context view of those memos (`DefCache`) and where a `DefCache` takes
//! a state's memo from when it first needs it (`MemoSource`). `Ctx` and
//! `Snap` share this module so they cannot drift apart. The dispatcher
//! (`eval.rs`) re-exports these; `count_def_eval` accounts the evaluations
//! that reach the memo path (`-stats`).

use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use tlx_front::ast::Span;
use tlx_sema::hir::{DefId, DefKind, VarId};
use tlx_value::{LazyFcn, Value};

use crate::env::{Binding, Env, LetCell, LetFrame, LetFrameBlock, LetScope};
use crate::error::{EResult, EvalError};
use crate::interp::local::{self, Slot};
use crate::interp::Interp;
use crate::lazy::{ConstLazyEntry, RecursiveFcn};

/// Block of globally unique non-zero frame IDs claimed per thread from
/// `NEXT_STATE_FRAME_BLOCK` so `next_state_frame_id()` stays pure thread-local
/// on the hot path while remaining collision-free when `Snap`s cross worker
/// threads.
const STATE_FRAME_ID_BLOCK: u64 = 1 << 16;

/// Global monotonic allocator for per-thread `state_frame_id` blocks.
/// Starts at `1`; `0` is reserved exclusively for `Ctx::NONE` and
/// state-independent constant-level `ThunkMemo`s.
static NEXT_STATE_FRAME_BLOCK: AtomicU64 = AtomicU64::new(1);

thread_local! {
    /// `(next, end)` half-open range of globally unique frame IDs owned by the
    /// current thread.
    static STATE_FRAME_IDS: Cell<(u64, u64)> = const { Cell::new((0, 0)) };
}

/// Allocate a fresh non-zero, globally unique state-valuation frame ID.
#[inline]
pub(crate) fn next_state_frame_id() -> u64 {
    STATE_FRAME_IDS.with(|cell| {
        let (cur, end) = cell.get();
        if cur < end {
            cell.set((cur + 1, end));
            cur
        } else {
            let base = NEXT_STATE_FRAME_BLOCK.fetch_add(STATE_FRAME_ID_BLOCK, Ordering::Relaxed);
            let next_end = base.checked_add(STATE_FRAME_ID_BLOCK).expect("state_frame_id counter overflow");
            cell.set((base + 1, next_end));
            base
        }
    })
}

/// Reference to the current state `s0`: either complete (`&[Value]`, the fast
/// common case) or partial (`&[Option<Value>]`, e.g. `ENABLED` evaluated over
/// a partial `Init` or primed `Next` state).
#[derive(Clone, Copy)]
pub(crate) enum StateRef<'a> {
    Full(&'a [Value]),
    Partial(&'a [Option<Value>]),
}

impl<'a> StateRef<'a> {
    #[inline]
    pub(crate) fn get(&self, idx: usize) -> Option<&'a Value> {
        match *self {
            StateRef::Full(s) => s.get(idx),
            StateRef::Partial(s) => s.get(idx).and_then(Option::as_ref),
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        match *self {
            StateRef::Full(s) => s.len(),
            StateRef::Partial(s) => s.len(),
        }
    }

    /// The values of the state if every one is assigned.
    pub(crate) fn complete_values(&self) -> Option<Vec<Value>> {
        match *self {
            StateRef::Full(s) => Some(s.to_vec()),
            StateRef::Partial(s) => s.iter().cloned().collect(),
        }
    }

    #[inline]
    pub(crate) fn any(&self, f: impl FnMut(&Value) -> bool) -> bool {
        match *self {
            StateRef::Full(s) => s.iter().any(f),
            StateRef::Partial(s) => s.iter().flatten().any(f),
        }
    }
}

/// The current state of an action enumeration and the level it reads (an
/// `Enumerator`'s `s0`, `ENABLED`'s target state or the intermediate state of
/// an action composition).
#[derive(Clone, Copy)]
pub(crate) struct StateOrigin<'a> {
    /// Current state of the action, complete or partial.
    pub(crate) s0: StateRef<'a>,
    /// BFS level of `s0` (see `Ctx::level`).
    pub(crate) level: u32,
    /// `s0` was switched away from the enclosing context's state (see
    /// `Ctx::shifted`).
    pub(crate) shifted: bool,
}

impl<'a> StateOrigin<'a> {
    /// The origin of the complete current state `s0` at BFS `level`.
    #[inline]
    pub(crate) fn full(s0: &'a [Value], level: u32) -> Self {
        Self { s0: StateRef::Full(s0), level, shifted: false }
    }

    /// The intermediate state `s0` of an action composition: partial and
    /// shifted from the enclosing context.
    #[inline]
    pub(crate) fn shifted_partial<'b>(&self, s0: &'b [Option<Value>]) -> StateOrigin<'b> {
        StateOrigin { s0: StateRef::Partial(s0), level: self.level, shifted: true }
    }
}

/// Which states variables are read from. The representation (partial or
/// complete `s0`, the `s1` interpretation, the memo and `KeepLazy` mode) is
/// private to this module; consumers ask the `#[inline]` accessors below, so
/// `Ctx` and its owned `Snap` cannot drift apart.
#[derive(Clone, Copy)]
pub struct Ctx<'a> {
    /// Current state (unprimed variables in Next, or the snapshot `ENABLED`
    /// runs over — possibly partial in `Init` or under a prime).
    s0: Option<StateRef<'a>>,
    /// Next state (primed variables in Next) or the partial initial state (Init).
    s1: Option<&'a [Option<Value>]>,
    /// Inside `e'`: unprimed variables are read from `s1`.
    primed: bool,
    /// Evaluating Init: variables are read from the mutable partial state `s1`,
    /// so `can_memo_unprimed_env` is `false` and `LET` frames entered here use
    /// `LetScope::ExactFrame(state_frame_id)` (sharing expression-local `LET`s
    /// within one valuation while rejecting reads and publication across `Init`
    /// assignments/backtracks); precomputed `LetCell::Owned` values remain
    /// valid under `can_read_fixed_let`.
    init: bool,
    /// `s0` was switched away from the enclosing context's state (e.g. a
    /// primed `ENABLED` or the right-hand side of `A \cdot B`), so outer
    /// `LetCache` (`UnprimedEnv`/`Owned`) and memoized `Thunk` entries in
    /// `env` do not apply.
    shifted: bool,
    /// BFS level of the current state (`TLCGet("level")`); 0 in constant and Init contexts.
    level: u32,
    /// Values of 0-ary state-level definitions for this (complete) context.
    cache: Option<&'a DefCache<'a>>,
    /// Evaluating (a part of) the function of an application `f[e]`: like
    /// TLC's `EvalControl.KeepLazy`, function constructors stay lazy
    /// (FcnLambdaValue), so only the applied points are evaluated.
    keep_lazy: bool,
    /// Monotonic identity of the effective `(s0, s1, primed, init, shifted)`
    /// state valuation. `0` is reserved exclusively for `Ctx::NONE`; every
    /// other state/action context, prime transition, shift, or `Enumerator`
    /// `s1` mutation/backtrack gets a fresh globally unique non-zero ID so
    /// frame-scoped `ThunkMemo` and `LetScope::ExactFrame` entries never alias
    /// across differing states.
    state_frame_id: u64,
}

/// Owned copy of `StateRef` captured inside a `Snap`.
#[derive(Clone)]
enum OwnedState {
    Full(Arc<[Value]>),
    Partial(Arc<[Option<Value>]>),
}

impl OwnedState {
    fn of(s: StateRef<'_>) -> Self {
        match s {
            StateRef::Full(v) => Self::Full(Arc::from(v)),
            StateRef::Partial(v) => Self::Partial(Arc::from(v)),
        }
    }

    fn as_ref(&self) -> StateRef<'_> {
        match self {
            Self::Full(v) => StateRef::Full(v),
            Self::Partial(v) => StateRef::Partial(v),
        }
    }
}

/// Owned snapshot of an evaluation context, captured by a value that outlives
/// the context it was built in (`LambdaFcn`, `RecursiveFcn`, filters).
#[derive(Clone)]
pub(crate) struct Snap {
    s0: Option<OwnedState>,
    s1: Option<Arc<[Option<Value>]>>,
    primed: bool,
    init: bool,
    shifted: bool,
    level: u32,
    keep_lazy: bool,
    state_frame_id: u64,
}

impl Snap {
    pub(crate) fn of(cx: &Ctx) -> Snap {
        // Cloning `s0` / `s1` into immutable `OwnedState` / `Arc` freezes the
        // exact valuation identified by `cx.state_frame_id()`. Any subsequent
        // mutation in an `Enumerator` bumps the enumerator's `frame_id`, so
        // preserving `cx.state_frame_id()` keeps captured same-frame `ThunkMemo`
        // entries valid inside `LambdaFcn` / `FilterSet` while staying
        // isolated from later frames and other worker threads.
        Snap {
            s0: cx.s0.map(OwnedState::of),
            s1: cx.s1.map(Arc::from),
            primed: cx.primed,
            init: cx.init,
            shifted: cx.shifted,
            level: cx.level,
            keep_lazy: cx.keep_lazy,
            state_frame_id: cx.state_frame_id,
        }
    }

    pub(crate) fn ctx(&self) -> Ctx<'_> {
        Ctx {
            s0: self.s0.as_ref().map(OwnedState::as_ref),
            s1: self.s1.as_deref(),
            primed: self.primed,
            init: self.init,
            shifted: self.shifted,
            level: self.level,
            cache: None,
            keep_lazy: self.keep_lazy,
            state_frame_id: self.state_frame_id,
        }
    }

    pub(crate) fn has_lazy_callable(&self) -> bool {
        self.ctx().any_state_value(Value::has_lazy_callable)
    }

    /// Return a copy of `self` with every stored `Value` transformed by `f`
    /// (fast-pathing unchanged snapshots without lazy callables in O(1)).
    pub(crate) fn map_values(&self, f: &impl Fn(&Value) -> Value) -> Snap {
        if !self.has_lazy_callable() {
            return self.clone();
        }
        let s0 = self.s0.as_ref().map(|st| match st {
            OwnedState::Full(vs) => OwnedState::Full(vs.iter().map(f).collect()),
            OwnedState::Partial(vs) => OwnedState::Partial(vs.iter().map(|v| v.as_ref().map(f)).collect()),
        });
        let s1 = self.s1.as_ref().map(|vs| vs.iter().map(|v| v.as_ref().map(f)).collect());
        Snap {
            s0,
            s1,
            primed: self.primed,
            init: self.init,
            shifted: self.shifted,
            level: self.level,
            keep_lazy: self.keep_lazy,
            state_frame_id: self.state_frame_id,
        }
    }
}

/// Values of 0-ary, deterministic, state-level definitions in one
/// (complete) state. Such a definition reads only the variables of that
/// state, so its value can be shared by every context over the state:
/// unprimed in a state or action context, or primed in an action context
/// whose next state it is.
#[derive(Default)]
pub struct StateMemo {
    defs: std::cell::RefCell<Vec<(DefId, Value)>>,
    /// Memo of 0-ary state-level definitions evaluated under `KeepLazy`.
    /// Kept separate from `defs` so a `KeepLazy` value never leaks into a
    /// strict reader while repeated `KeepLazy` reads share one result or
    /// `LambdaFcn` memo table in O(1).
    lazy_defs: std::cell::RefCell<Vec<(DefId, Value)>>,
    /// Fingerprints of the variable values of the state.
    pub(crate) var_fps: std::cell::OnceCell<Vec<u64>>,
}

impl StateMemo {
    /// The already-memoized strict value of `d`, without evaluating on a miss.
    pub(super) fn get(&self, d: DefId) -> Option<Value> {
        self.defs.borrow().iter().find(|(x, _)| *x == d).map(|(_, v)| v.clone())
    }

    /// The memoized value of `d` usable under `KeepLazy` (checking `defs`
    /// first, then `lazy_defs`), or `eval()` recorded in `lazy_defs` on
    /// success.
    pub(super) fn get_or_eval_lazy(&self, d: DefId, eval: impl FnOnce() -> EResult<Value>) -> EResult<Value> {
        if let Some(v) = self.get(d) {
            return Ok(v);
        }
        if let Some((_, v)) = self.lazy_defs.borrow().iter().find(|(x, _)| *x == d) {
            return Ok(v.clone());
        }
        let v = eval()?;
        self.lazy_defs.borrow_mut().push((d, v.clone()));
        Ok(v)
    }

    /// The memoized value of `d`, or `eval()` recorded on success.
    pub(super) fn get_or_eval(&self, d: DefId, eval: impl FnOnce() -> EResult<Value>) -> EResult<Value> {
        if let Some((_, v)) = self.defs.borrow().iter().find(|(x, _)| *x == d) {
            return Ok(v.clone());
        }
        let v = eval()?;
        self.defs.borrow_mut().push((d, v.clone()));
        Ok(v)
    }
}

/// Count an evaluation of a state-level definition's body in `cx` (`-stats`).
#[inline(always)]
pub(crate) fn count_def_eval(cx: &Ctx) {
    tlx_runtime::stats::count(if cx.primed { tlx_runtime::stats::C::DefEvalsPrimed } else { tlx_runtime::stats::C::DefEvals }, 1);
}

/// Where a `DefCache` gets the memos of its states on first use (e.g. a
/// per-thread table shared by all the contexts over the same states).
pub trait MemoSource {
    /// The memo of the current (`next`: the complete next) state.
    fn memo(&self, next: bool) -> std::rc::Rc<StateMemo>;
}

/// Per-context memo of 0-ary, deterministic, state-level definitions: their
/// values in the current state and (when it is complete) in the next state.
/// Only valid while the states of the context are fixed.
pub struct DefCache<'a> {
    unprimed: std::cell::OnceCell<std::rc::Rc<StateMemo>>,
    /// None: primed evaluations are not memoized (partial next state).
    primed: Option<std::cell::OnceCell<std::rc::Rc<StateMemo>>>,
    /// Source of the memos not given (None: fresh ones).
    source: Option<Box<dyn MemoSource + 'a>>,
}

impl Default for DefCache<'_> {
    fn default() -> Self {
        DefCache { unprimed: Default::default(), primed: Some(Default::default()), source: None }
    }
}

impl<'a> DefCache<'a> {
    /// A cache for contexts whose next state is partial: only unprimed
    /// evaluations are memoized.
    pub fn unprimed() -> Self {
        DefCache { unprimed: Default::default(), primed: None, source: None }
    }

    /// A cache sharing the memos of the current and (complete) next state.
    pub fn over(unprimed: std::rc::Rc<StateMemo>, primed: Option<std::rc::Rc<StateMemo>>) -> Self {
        DefCache { unprimed: std::cell::OnceCell::from(unprimed), primed: primed.map(std::cell::OnceCell::from), source: None }
    }

    /// A cache taking the memos of the current and (if `primed`: the
    /// complete) next state from `source` when first needed: contexts
    /// that evaluate no state-level definition do not look them up.
    pub fn from_source(source: Box<dyn MemoSource + 'a>, primed: bool) -> Self {
        DefCache { unprimed: Default::default(), primed: primed.then(Default::default), source: Some(source) }
    }

    fn get(&self, next: bool) -> Option<&StateMemo> {
        let cell = if next { self.primed.as_ref()? } else { &self.unprimed };
        Some(cell.get_or_init(|| self.source.as_ref().map_or_else(Default::default, |s| s.memo(next))))
    }

    /// The memo of the current state.
    pub(crate) fn current(&self) -> std::rc::Rc<StateMemo> {
        self.get(false);
        self.unprimed.get().expect("made above").clone()
    }

    /// Whether the value of definition `d` in the current (`primed`: next)
    /// state is known.
    pub fn knows(&self, d: DefId, primed: bool) -> bool {
        self.get(primed).is_some_and(|m| m.defs.borrow().iter().any(|(x, _)| *x == d))
    }

    /// Record `v` as the value of definition `d` in the current (`primed`:
    /// next) state, computed elsewhere (e.g. by compiled code), unless
    /// already known. `d` must be a redirected, state-cacheable definition;
    /// a primed value turns on the memo of primed evaluations, so the next
    /// state must be complete and fixed while the cache is in use.
    pub fn seed(&mut self, d: DefId, primed: bool, v: Value) {
        if primed && self.primed.is_none() {
            // (Not the source's: it need not know the next state.)
            self.primed = Some(std::cell::OnceCell::from(std::rc::Rc::default()));
        }
        let memo = self.get(primed).expect("primed memo turned on above");
        let mut defs = memo.defs.borrow_mut();
        if !defs.iter().any(|(x, _)| *x == d) {
            defs.push((d, v));
        }
    }

    /// The memo for evaluations in `cx`, if they may be memoized: never in
    /// Init (the state is partial), primed ones only when the next state is
    /// complete.
    pub(super) fn memo(&self, cx: &Ctx) -> Option<&StateMemo> {
        if cx.init {
            return None;
        }
        self.get(cx.primed)
    }
}

impl<'a> Ctx<'a> {
    /// Constant-level context (no state).
    pub const NONE: Ctx<'static> =
        Ctx { s0: None, s1: None, primed: false, init: false, shifted: false, level: 0, cache: None, keep_lazy: false, state_frame_id: 0 };

    pub fn state(s0: &'a [Value], level: u32) -> Ctx<'a> {
        Ctx {
            s0: Some(StateRef::Full(s0)),
            s1: None,
            primed: false,
            init: false,
            shifted: false,
            level,
            cache: None,
            keep_lazy: false,
            state_frame_id: next_state_frame_id(),
        }
    }

    pub fn action(s0: &'a [Value], s1: &'a [Option<Value>], level: u32) -> Ctx<'a> {
        Ctx::action_at(StateOrigin::full(s0, level), s1, None, next_state_frame_id())
    }

    /// Context for enumerating Init over the partial state `s1`.
    pub fn init(s1: &'a [Option<Value>]) -> Ctx<'a> {
        Ctx::init_in_frame(s1, next_state_frame_id())
    }

    /// An action context over `origin` and the partial next state `s1`.
    #[inline]
    fn action_at(origin: StateOrigin<'a>, s1: &'a [Option<Value>], cache: Option<&'a DefCache<'a>>, state_frame_id: u64) -> Ctx<'a> {
        Ctx {
            s0: Some(origin.s0),
            s1: Some(s1),
            primed: false,
            init: false,
            shifted: origin.shifted,
            level: origin.level,
            cache,
            keep_lazy: false,
            state_frame_id,
        }
    }

    /// Action context over `origin` and the partial next state `s1` outside an
    /// enumeration frame (no definition memo).
    #[inline]
    pub(crate) fn action_origin(origin: StateOrigin<'a>, s1: &'a [Option<Value>]) -> Ctx<'a> {
        Ctx::action_at(origin, s1, None, next_state_frame_id())
    }

    /// Context for enumerating Init over the partial state `s1` using a
    /// caller-owned monotonic `state_frame_id` (`Enumerator`).
    #[inline]
    pub(crate) fn init_in_frame(s1: &'a [Option<Value>], state_frame_id: u64) -> Ctx<'a> {
        debug_assert_ne!(state_frame_id, 0, "Init context must use a non-zero monotonic state_frame_id");
        Ctx { s0: None, s1: Some(s1), primed: false, init: true, shifted: false, level: 0, cache: None, keep_lazy: false, state_frame_id }
    }

    /// Action context over `origin` and the partial next state `s1`, using a
    /// caller-owned monotonic `state_frame_id` and definition memo
    /// (`Enumerator`).
    #[inline]
    pub(crate) fn action_in_frame(
        origin: StateOrigin<'a>,
        s1: &'a [Option<Value>],
        cache: &'a DefCache<'a>,
        state_frame_id: u64,
    ) -> Ctx<'a> {
        debug_assert_ne!(state_frame_id, 0, "action context must use a non-zero monotonic state_frame_id");
        Ctx::action_at(origin, s1, Some(cache), state_frame_id)
    }

    /// The same context inside `e'`: unprimed variables are read from `s1`.
    pub(crate) fn primed(&self) -> Ctx<'a> {
        if self.primed {
            *self
        } else {
            Ctx { primed: true, state_frame_id: next_state_frame_id(), ..*self }
        }
    }

    /// Memoize 0-ary state-level definitions in `c` (the context's states
    /// must be complete and fixed while `c` is in use).
    pub fn with_cache(self, c: &'a DefCache<'a>) -> Ctx<'a> {
        Ctx { cache: Some(c), ..self }
    }

    /// The same context with TLC's KeepLazy flag set or cleared, preserving
    /// `state_frame_id` for the unchanged state valuation.
    pub fn lazy(&self, keep_lazy: bool) -> Ctx<'a> {
        Ctx { keep_lazy, ..*self }
    }

    /// The value of variable `v` in this context (`None` in a constant
    /// context or when the state slot holds no value).
    #[inline]
    pub(crate) fn var_value(&self, v: VarId) -> Option<&'a Value> {
        if self.primed || self.init {
            self.s1.and_then(|s1| s1.get(v.idx())).and_then(Option::as_ref)
        } else {
            self.s0.and_then(|s0| s0.get(v.idx()))
        }
    }

    /// The value of `v` when it is read from a complete current state (the
    /// `exec_cow` hot path that borrows directly from it).
    #[inline]
    pub(crate) fn full_unprimed_var(&self, v: VarId) -> Option<&'a Value> {
        if !self.primed && !self.init {
            if let Some(StateRef::Full(s0)) = self.s0 {
                return Some(&s0[v.idx()]);
            }
        }
        None
    }

    /// No state at all: a constant-level context.
    #[inline]
    pub(crate) fn is_const(&self) -> bool {
        self.s0.is_none() && self.s1.is_none()
    }

    #[inline]
    pub(crate) fn is_init(&self) -> bool {
        self.init
    }

    #[inline]
    pub(crate) fn is_primed(&self) -> bool {
        self.primed
    }

    #[inline]
    pub(crate) fn keep_lazy(&self) -> bool {
        self.keep_lazy
    }

    #[inline]
    pub(crate) fn s0(&self) -> Option<StateRef<'a>> {
        self.s0
    }

    /// A next state exists and this is not `Init`, so `e'` is legal.
    #[inline]
    pub(crate) fn can_prime(&self) -> bool {
        !self.init && self.s1.is_some()
    }

    /// Unprimed state variables read a fixed outer state: neither primed,
    /// shifted away by `ENABLED`/`\cdot`, nor a mutable partial `Init` state
    /// whose assignments change and backtrack within a single `LetFrame`.
    /// Controls unkeyed `LetCell::Frame` memoization (reads and publication)
    /// and active-frame state-argument `ThunkMemo` reuse.
    #[inline]
    pub(crate) fn can_memo_unprimed_env(&self) -> bool {
        !self.primed && !self.shifted && !self.init
    }

    /// Fixed environment-owned `LetCell::Owned` bindings (precomputed for this
    /// unshifted evaluation point, e.g. compiler-hoisted `InterpNode` values)
    /// remain valid: the context was neither primed nor shifted away.
    #[inline]
    pub(crate) fn can_read_fixed_let(&self) -> bool {
        !self.primed && !self.shifted
    }

    /// A state argument may be bound call-by-need: an unprimed, unshifted,
    /// non-`KeepLazy` evaluation frame over a current state `s0` with a
    /// non-zero `state_frame_id`.
    #[inline]
    pub(crate) fn can_memo_state_arg(&self) -> bool {
        self.s0.is_some() && !self.primed && !self.shifted && !self.keep_lazy && self.state_frame_id != 0
    }

    /// Whether this context has a next state `s1` (action/ENABLED), so
    /// call-by-need state arguments use active-frame memoization keyed by the
    /// active `state_frame_id` at read time rather than at operator entry.
    #[inline]
    pub(crate) fn has_next_state(&self) -> bool {
        self.s1.is_some()
    }

    /// The partial next state read by primed variables (`None` in `Init`).
    #[inline]
    pub(crate) fn primed_next_state(&self) -> Option<&'a [Option<Value>]> {
        if self.primed && !self.init {
            self.s1
        } else {
            None
        }
    }

    /// The complete current and next states, when unprimed variables read the
    /// former and primed variables the latter.
    #[inline]
    pub(crate) fn full_action_states(&self) -> Option<(&'a [Value], &'a [Option<Value>])> {
        if !self.primed && !self.init {
            if let (Some(StateRef::Full(s0)), Some(s1)) = (self.s0, self.s1) {
                return Some((s0, s1));
            }
        }
        None
    }

    /// The origin of an action composition and the partial next state it
    /// starts from.
    #[inline]
    pub(crate) fn composition_target(&self) -> Option<(StateOrigin<'a>, &'a [Option<Value>])> {
        if self.init {
            return None;
        }
        match (self.s0, self.s1) {
            (Some(s0), Some(s1)) => Some((StateOrigin { s0, level: self.level, shifted: self.shifted }, s1)),
            _ => None,
        }
    }

    /// The current state `ENABLED` enumerates over, and the memo of that state
    /// when it is the context's own complete current state.
    pub(crate) fn enabled_origin(&self, nvars: usize) -> Option<(StateOrigin<'a>, Option<std::rc::Rc<StateMemo>>)> {
        if self.primed || self.init {
            // Under a prime (`(ENABLED A)'`), the current state of `A` is the
            // next state `s1` (possibly partial during Next / outer ENABLED);
            // in Init, it is the partial initial state being built.
            let s1 = self.s1?;
            Some((StateOrigin { s0: StateRef::Partial(&s1[..nvars]), level: self.level + 1, shifted: true }, None))
        } else {
            let s0 = self.s0?;
            Some((StateOrigin { s0, level: self.level, shifted: self.shifted }, self.cache.map(DefCache::current)))
        }
    }

    /// The memo of 0-ary state-level definitions usable in this context.
    #[inline]
    pub(crate) fn state_memo(&self) -> Option<&'a StateMemo> {
        self.cache.and_then(|c| c.memo(self))
    }

    /// `TLCGet("level")` of this context.
    #[inline]
    pub(crate) fn tlc_level(&self) -> i64 {
        if self.init {
            0
        } else if self.primed {
            self.level as i64 + 1
        } else {
            self.level as i64
        }
    }

    /// The state `TLCExt!Trace` reports as the current one.
    pub(crate) fn trace_state(&self) -> Option<StateRef<'a>> {
        if self.init {
            self.s1.map(StateRef::Partial)
        } else {
            self.s0
        }
    }

    /// Whether any value of the current or next state satisfies `f`.
    pub(crate) fn any_state_value(&self, mut f: impl FnMut(&Value) -> bool) -> bool {
        self.s0.is_some_and(|s| s.any(&mut f)) || self.s1.is_some_and(|s| s.iter().flatten().any(f))
    }

    /// Monotonic identity of the state valuation: `0` for constant-level
    /// contexts, otherwise unique per `(s0, s1, primed, init, shifted)`
    /// valuation and advance (see the field).
    #[inline]
    pub fn state_frame_id(&self) -> u64 {
        self.state_frame_id
    }
}

thread_local! {
    /// Active `(interp.uid, DefId, keep_lazy)` keys currently initializing
    /// `const_cache` or `const_lazy_cache` on this thread, preventing
    /// `OnceLock::get_or_init` re-entrant self-deadlock on cyclic 0-ary
    /// `RECURSIVE` or indirectly re-entrant constant definitions.
    static ACTIVE_CONST_DEFS: std::cell::RefCell<Vec<(u64, DefId, bool)>> = const { std::cell::RefCell::new(Vec::new()) };
}

struct ActiveConstGuard(u64, DefId, bool);

impl ActiveConstGuard {
    fn try_enter(uid: u64, d: DefId, keep_lazy: bool) -> Option<Self> {
        ACTIVE_CONST_DEFS.with(|active| {
            let mut active = active.borrow_mut();
            let key = (uid, d, keep_lazy);
            if active.contains(&key) {
                return None;
            }
            active.push(key);
            Some(Self(uid, d, keep_lazy))
        })
    }
}

impl Drop for ActiveConstGuard {
    fn drop(&mut self) {
        ACTIVE_CONST_DEFS.with(|active| {
            let mut active = active.borrow_mut();
            let popped = active.pop();
            debug_assert_eq!(popped, Some((self.0, self.1, self.2)));
        });
    }
}

impl Interp {
    /// Value of a 0-ary use of a definition (cached when constant-level, or
    /// memoized in the context's `DefCache` when state-cacheable).
    pub(crate) fn call_def(self: &Arc<Self>, d: DefId, env: &Env, cx: &Ctx, span: Span) -> EResult<Value> {
        let _depth = self.depth_guard(d, span)?;
        if let Some(v) = self.def_value.get(&d) {
            return local::get(self.uid, &self.live_token, Slot::Def(d.idx()), || Ok(v.clone()));
        }
        let d = self.redirect_def(d);
        if let Some(v) = self.def_value.get(&d) {
            return local::get(self.uid, &self.live_token, Slot::Def(d.idx()), || Ok(v.clone()));
        }
        if let Some(b) = self.prog.defs[d.idx()].builtin {
            return if self.prog.is_original_clone(d) {
                self.builtin_raw(b, &[], env, cx, span)
            } else {
                self.builtin(b, &[], env, cx, span)
            };
        }
        if cx.keep_lazy() {
            return self.call_def_keep_lazy(d, env, cx, span);
        }
        self.call_def_cached(d, env, cx, span)
    }

    /// `call_def` under KeepLazy: reuses already-populated strict caches in
    /// O(1), caches KeepLazy misses in dedicated lazy slots (`const_lazy_cache`,
    /// `StateMemo::lazy_defs`, `LetSlot::lazy`) without speculatively forcing
    /// strict mode on non-constant defs, and propagates `cx` (`keep_lazy = true`)
    /// into recursive function domains while keeping their `LetSlot` / `const_cache`
    /// memo tables shared across recursive calls.
    fn call_def_keep_lazy(self: &Arc<Self>, d: DefId, env: &Env, cx: &Ctx, span: Span) -> EResult<Value> {
        if self.def_const[d.idx()] {
            match self.const_cache[d.idx()].get() {
                Some(Ok(v)) => return Ok(v.clone()),
                Some(Err(_)) => return self.eval_const_lazy(d, span),
                None => {}
            }
            if !self.is_recursive(d) || self.is_recursive_fn(d) {
                if let Ok(v) = self.call_def_cached(d, env, &cx.lazy(false), span) {
                    return Ok(v);
                }
            }
            return self.eval_const_lazy(d, span);
        }
        if self.def_state_cacheable[d.idx()] {
            if let Some(m) = cx.state_memo() {
                return m.get_or_eval_lazy(d, || {
                    count_def_eval(cx);
                    self.def_body(d, &Env::default(), cx, span)
                });
            }
            if let (Some(vars), Some(s1)) = (self.def_read_vars[d.idx()].as_deref(), cx.primed_next_state()) {
                if !crate::memo::is_disabled(self.uid, d) {
                    return self.call_primed_def_memo(d, vars, s1, cx, span);
                }
            }
            count_def_eval(cx);
            return self.def_body(d, &Env::default(), cx, span);
        }
        if let Some(cell) = self.let_cache_cell(d, env, cx) {
            if let Some(v) = cell.get_lazy() {
                return Ok(v.clone());
            }
            let v = self.def_body(d, &self.def_env(d, env), cx, span)?;
            cell.set_lazy(v.clone());
            return Ok(v);
        }
        self.def_body(d, &self.def_env(d, env), cx, span)
    }

    /// Evaluate and cache a 0-ary constant-level definition strictly in
    /// `const_cache` without risking a same-thread `OnceLock` self-deadlock.
    /// Never caches non-cacheable aborts (recursion-depth / fuel exhaustion) or
    /// dry-evaluated impure definitions.
    fn eval_const_def(self: &Arc<Self>, d: DefId, span: Span) -> EResult<Value> {
        let slot = &self.const_cache[d.idx()];
        if let Some(res) = slot.get() {
            return res.clone();
        }
        let dry_impure = crate::interp::is_dry_eval() && !self.def_pure[d.idx()];
        if self.is_recursive(d) && !self.is_recursive_fn(d) {
            let _depth = crate::depth::Guard::enter(span)?;
            let res = self.def_body(d, &Env::default(), &Ctx::NONE, span);
            if !dry_impure && !matches!(&res, Err(e) if e.is_non_cacheable_abort()) {
                let _ = slot.set(res.clone());
            }
            return res;
        }
        let Some(_active) = ActiveConstGuard::try_enter(self.uid, d, false) else {
            let _depth = crate::depth::Guard::enter(span)?;
            return self.def_body(d, &Env::default(), &Ctx::NONE, span);
        };
        let res = self.def_body(d, &Env::default(), &Ctx::NONE, span);
        if !dry_impure && !matches!(&res, Err(e) if e.is_non_cacheable_abort()) {
            let _ = slot.set(res.clone());
            if let Some(shared) = slot.get() {
                return shared.clone();
            }
        }
        res
    }

    /// Evaluate and cache a 0-ary constant-level definition under `KeepLazy`
    /// using a cycle-free [`ConstLazyEntry`] so `Interp` never retains strong
    /// `Arc<Interp>` references through cached `LambdaFcn`s.
    fn eval_const_lazy(self: &Arc<Self>, d: DefId, span: Span) -> EResult<Value> {
        let slot = &self.const_lazy_cache[d.idx()];
        let cx = Ctx::NONE.lazy(true);
        if let Some(entry) = slot.get() {
            return match entry.to_result(self) {
                Some(res) => res,
                None => self.def_body(d, &Env::default(), &cx, span),
            };
        }
        let dry_impure = crate::interp::is_dry_eval() && !self.def_pure[d.idx()];
        let _guard = if self.is_recursive(d) && !self.is_recursive_fn(d) {
            let _depth = crate::depth::Guard::enter(span)?;
            let res = self.def_body(d, &Env::default(), &cx, span);
            if !dry_impure && !matches!(&res, Err(e) if e.is_non_cacheable_abort()) {
                let _ = slot.set(ConstLazyEntry::from_result(&res));
            }
            return res;
        } else {
            match ActiveConstGuard::try_enter(self.uid, d, true) {
                Some(g) => g,
                None => {
                    let _depth = crate::depth::Guard::enter(span)?;
                    return self.def_body(d, &Env::default(), &cx, span);
                }
            }
        };
        let res = self.def_body(d, &Env::default(), &cx, span);
        if !dry_impure && !matches!(&res, Err(e) if e.is_non_cacheable_abort()) {
            let _ = slot.set(ConstLazyEntry::from_result(&res));
            if let Some(shared) = slot.get().and_then(|e| e.to_result(self)) {
                return shared;
            }
        }
        res
    }

    /// `call_def` of a non-builtin definition without overrides.
    pub(crate) fn call_def_cached(self: &Arc<Self>, d: DefId, env: &Env, cx: &Ctx, span: Span) -> EResult<Value> {
        if self.def_const[d.idx()] {
            if crate::interp::is_dry_eval() && !self.def_pure[d.idx()] && self.const_cache[d.idx()].get().is_none() {
                return self.eval_const_def(d, span);
            }
            return local::get(self.uid, &self.live_token, Slot::Def(d.idx()), || self.eval_const_def(d, span));
        }
        let state_level = self.def_state_cacheable[d.idx()];
        if state_level {
            let eval_primed_or_body = || {
                if let (Some(vars), Some(s1)) = (self.def_read_vars[d.idx()].as_deref(), cx.primed_next_state()) {
                    if !crate::memo::is_disabled(self.uid, d) {
                        return self.call_primed_def_memo(d, vars, s1, cx, span);
                    }
                }
                count_def_eval(cx);
                self.def_body(d, &Env::default(), cx, span)
            };
            if let Some(m) = cx.state_memo() {
                return m.get_or_eval(d, eval_primed_or_body);
            }
            if let (Some(vars), Some(s1)) = (self.def_read_vars[d.idx()].as_deref(), cx.primed_next_state()) {
                if !crate::memo::is_disabled(self.uid, d) {
                    return self.call_primed_def_memo(d, vars, s1, cx, span);
                }
            }
        }
        if let Some(cell) = self.let_cache_cell(d, env, cx) {
            if let Some(v) = cell.get() {
                return Ok(v.clone());
            }
            if state_level {
                count_def_eval(cx);
            }
            let v = self.def_body(d, &self.def_env(d, env), cx, span)?;
            let _ = cell.set(v.clone());
            return Ok(v);
        }
        if state_level {
            count_def_eval(cx);
        }
        self.def_body(d, &self.def_env(d, env), cx, span)
    }

    /// Look up the `LetCache` slot for 0-ary LET definition `d` usable in `cx`
    /// (`LetCell::get_in`). Enforces `LetScope::UnprimedEnv` vs.
    /// `LetScope::ExactFrame` for `LetCell::Frame` (sharing expression-local
    /// `LET`s and `RecursiveFcn` self-bindings within one `state_frame_id`
    /// while rejecting reads and publication across `Init` assignments and
    /// primed/shifted boundaries) and preserves `LetCell::Owned` when
    /// `!primed && !shifted`.
    #[inline]
    fn let_cache_cell(&self, d: DefId, env: &Env, cx: &Ctx) -> Option<crate::env::LetRef> {
        if !self.let_cacheable[d.idx()] {
            return None;
        }
        match env.lookup(crate::env::let_cache_key(d))? {
            Binding::LetCache(c) => c.get_in(cx),
            _ => None,
        }
    }

    /// `env` with fresh value caches for the cacheable definitions of a LET,
    /// which live as long as the returned frame (keep it while the body is
    /// evaluated; see `LetCell::Frame`).
    ///
    /// When `cx.can_memo_unprimed_env()` holds (constant, complete state, or
    /// unprimed/unshifted `Next`), the frame uses `LetScope::UnprimedEnv` so
    /// unprimed LETs stay shared across `s1` assignments while bypassing primes
    /// and shifts. In `Init`, primed, or shifted contexts the frame is scoped
    /// to `LetScope::ExactFrame(cx.state_frame_id())` so expression-local LETs
    /// share within one valuation while `Enumerator` assignments/backtracks
    /// that advance `state_frame_id` never read or populate the outer frame.
    pub(crate) fn let_env(&self, defs: &[DefId], env: &Env, cx: &Ctx) -> (Env, LetFrame) {
        let k = defs.iter().filter(|d| self.let_cacheable[d.idx()]).count();
        if k == 0 {
            return (env.clone(), LetFrame::new(None));
        }
        let scope = if cx.can_memo_unprimed_env() { LetScope::UnprimedEnv } else { LetScope::ExactFrame(cx.state_frame_id()) };
        let block = Arc::new(LetFrameBlock::new(scope, k));
        let out = env.bind_all(
            defs.iter()
                .filter(|d| self.let_cacheable[d.idx()])
                .enumerate()
                .map(|(i, d)| (crate::env::let_cache_key(*d), Binding::LetCache(LetCell::Frame(Arc::downgrade(&block), i as u32)))),
        );
        (out, LetFrame::new(Some(block)))
    }

    pub(crate) fn def_body(self: &Arc<Self>, d: DefId, env: &Env, cx: &Ctx, span: Span) -> EResult<Value> {
        match &self.prog.defs[d.idx()].kind {
            DefKind::Op(body) => self.eval(body, env, cx),
            DefKind::Fn { bounds, body } if self.is_recursive_fn(d) => {
                let f = RecursiveFcn::new(self.clone(), d, bounds.clone(), body.clone(), env.clone(), cx)?;
                Ok(Value::LazyFcn(f as Arc<dyn LazyFcn>))
            }
            DefKind::Fn { bounds, body } => self.fn_construct(bounds, body, env, cx),
            DefKind::Pending => Err(EvalError::at(format!("definition {} could not be resolved", self.prog.defs[d.idx()].name), span)),
        }
    }
}

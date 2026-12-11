//! The evaluation context and the state-level definition caches: which
//! states the variables of an expression are read from (`Ctx`), the memo of
//! 0-ary state-level definitions over one state (`StateMemo`), the
//! per-context view of those memos (`DefCache`) and where a `DefCache` takes
//! a state's memo from when it first needs it (`MemoSource`). The dispatcher
//! (`eval.rs`) re-exports these; `count_def_eval` accounts the evaluations
//! that reach the memo path (`-stats`).

use std::cell::Cell;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use tlx_front::ast::Span;
use tlx_sema::hir::{DefId, DefKind};
use tlx_value::{LazyFcn, Value};

use crate::env::{Binding, Env, LetCell, LetFrame, LetSlot};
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
pub enum StateRef<'a> {
    Full(&'a [Value]),
    Partial(&'a [Option<Value>]),
}

impl<'a> StateRef<'a> {
    #[inline]
    pub fn get(&self, idx: usize) -> Option<&'a Value> {
        match *self {
            StateRef::Full(s) => s.get(idx),
            StateRef::Partial(s) => s.get(idx).and_then(Option::as_ref),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match *self {
            StateRef::Full(s) => s.len(),
            StateRef::Partial(s) => s.len(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn to_vec_if_complete(&self) -> Option<Vec<Value>> {
        match *self {
            StateRef::Full(s) => Some(s.to_vec()),
            StateRef::Partial(s) => s.iter().cloned().collect(),
        }
    }

    #[inline]
    pub fn any(&self, f: impl FnMut(&Value) -> bool) -> bool {
        match *self {
            StateRef::Full(s) => s.iter().any(f),
            StateRef::Partial(s) => s.iter().flatten().any(f),
        }
    }
}

/// Which states variables are read from.
#[derive(Clone, Copy)]
pub struct Ctx<'a> {
    /// Current state (unprimed variables in Next, or the snapshot `ENABLED`
    /// runs over — possibly partial in `Init` or under a prime).
    pub s0: Option<StateRef<'a>>,
    /// Next state (primed variables in Next) or the partial initial state (Init).
    pub s1: Option<&'a [Option<Value>]>,
    /// Inside `e'`: unprimed variables are read from `s1`.
    pub primed: bool,
    /// Evaluating Init: variables are read from `s1`.
    pub init: bool,
    /// `s0` was switched away from the enclosing context's state (e.g. a
    /// primed `ENABLED` or the right-hand side of `A \cdot B`), so outer
    /// `LetCache` and memoized `Thunk` entries in `env` do not apply.
    pub shifted: bool,
    /// BFS level of the current state (`TLCGet("level")`); 0 in constant and Init contexts.
    pub level: u32,
    /// Values of 0-ary state-level definitions for this (complete) context.
    pub cache: Option<&'a DefCache<'a>>,
    /// Evaluating (a part of) the function of an application `f[e]`: like
    /// TLC's `EvalControl.KeepLazy`, function constructors stay lazy
    /// (FcnLambdaValue), so only the applied points are evaluated.
    pub keep_lazy: bool,
    /// Monotonic identity of the effective `(s0, s1, primed, init, shifted)`
    /// state valuation. `0` is reserved exclusively for `Ctx::NONE`; every
    /// other state/action context, prime transition, shift, or `Enumerator`
    /// `s1` mutation/backtrack gets a fresh globally unique non-zero ID so
    /// frame-scoped `ThunkMemo` entries never alias across differing states.
    pub state_frame_id: u64,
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
        Ctx {
            s0: Some(StateRef::Full(s0)),
            s1: Some(s1),
            primed: false,
            init: false,
            shifted: false,
            level,
            cache: None,
            keep_lazy: false,
            state_frame_id: next_state_frame_id(),
        }
    }

    /// Action context over a complete or partial current state `s0`.
    pub(crate) fn action_ref(s0: StateRef<'a>, s1: &'a [Option<Value>], level: u32) -> Ctx<'a> {
        Ctx {
            s0: Some(s0),
            s1: Some(s1),
            primed: false,
            init: false,
            shifted: false,
            level,
            cache: None,
            keep_lazy: false,
            state_frame_id: next_state_frame_id(),
        }
    }

    /// Context for enumerating Init over the partial state `s1`.
    pub fn init(s1: &'a [Option<Value>]) -> Ctx<'a> {
        Ctx {
            s0: None,
            s1: Some(s1),
            primed: false,
            init: true,
            shifted: false,
            level: 0,
            cache: None,
            keep_lazy: false,
            state_frame_id: next_state_frame_id(),
        }
    }

    /// Context for enumerating Init over the partial state `s1` using a
    /// caller-owned monotonic `state_frame_id` (`Enumerator`).
    #[inline]
    pub(crate) fn init_in_frame(s1: &'a [Option<Value>], state_frame_id: u64) -> Ctx<'a> {
        Ctx { s0: None, s1: Some(s1), primed: false, init: true, shifted: false, level: 0, cache: None, keep_lazy: false, state_frame_id }
    }

    /// Action context over a complete or partial current state `s0` using a
    /// caller-owned monotonic `state_frame_id` (`Enumerator`).
    #[inline]
    pub(crate) fn action_in_frame(
        s0: StateRef<'a>,
        s1: &'a [Option<Value>],
        level: u32,
        cache: &'a DefCache<'a>,
        shifted: bool,
        state_frame_id: u64,
    ) -> Ctx<'a> {
        Ctx { s0: Some(s0), s1: Some(s1), primed: false, init: false, shifted, level, cache: Some(cache), keep_lazy: false, state_frame_id }
    }

    /// The same context inside `e'`: unprimed variables are read from `s1`.
    pub(crate) fn primed(&self) -> Ctx<'a> {
        if self.primed {
            *self
        } else {
            Ctx { primed: true, state_frame_id: next_state_frame_id(), ..*self }
        }
    }

    /// The same context with `shifted` set (outer `LetCache` entries do not
    /// apply to this `s0`). Allocates a fresh `state_frame_id` whenever
    /// `shifted` changes.
    pub(crate) fn with_shifted(self, shifted: bool) -> Ctx<'a> {
        if self.shifted == shifted {
            self
        } else {
            Ctx { shifted, state_frame_id: next_state_frame_id(), ..self }
        }
    }

    /// Memoize 0-ary state-level definitions in `c` (the context's states
    /// must be complete and fixed while `c` is in use).
    pub fn with_cache(self, c: &'a DefCache<'a>) -> Ctx<'a> {
        Ctx { cache: Some(c), ..self }
    }

    /// The same context with TLC's KeepLazy flag set or cleared, preserving
    /// `state_frame_id` for the unchanged state valuation.
    pub(crate) fn lazy(&self, keep_lazy: bool) -> Ctx<'a> {
        Ctx { keep_lazy, ..*self }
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
            return local::get(self.uid, Slot::Def(d.idx()), || Ok(v.clone()));
        }
        let d = self.redirect_def(d);
        if let Some(v) = self.def_value.get(&d) {
            return local::get(self.uid, Slot::Def(d.idx()), || Ok(v.clone()));
        }
        if let Some(b) = self.prog.defs[d.idx()].builtin {
            return self.builtin(b, &[], env, cx, span);
        }
        if cx.keep_lazy {
            return self.call_def_keep_lazy(d, env, cx, span);
        }
        self.call_def_cached(d, env, cx, span)
    }

    /// `call_def` under KeepLazy: reuses already-populated strict caches in
    /// O(1), caches KeepLazy misses in dedicated lazy slots (`const_lazy_cache`,
    /// `StateMemo::lazy_defs`, `LetSlot::lazy`) without speculatively forcing
    /// strict mode on non-constant defs, and keeps `is_recursive_fn` on the
    /// normal cache so recursive calls share one `RecursiveFcn` memo table.
    fn call_def_keep_lazy(self: &Arc<Self>, d: DefId, env: &Env, cx: &Ctx, span: Span) -> EResult<Value> {
        if self.def_const[d.idx()] {
            match self.const_cache[d.idx()].get() {
                Some(Ok(v)) => return Ok(v.clone()),
                Some(Err(_)) => return self.eval_const_lazy(d, span),
                None => {}
            }
            if self.is_recursive_fn(d) {
                return self.call_def_cached(d, env, &cx.lazy(false), span);
            }
            if !self.is_recursive(d) {
                if let Ok(v) = self.call_def_cached(d, env, &cx.lazy(false), span) {
                    return Ok(v);
                }
            }
            return self.eval_const_lazy(d, span);
        }
        if self.is_recursive_fn(d) {
            return self.call_def_cached(d, env, &cx.lazy(false), span);
        }
        if self.def_state_cacheable[d.idx()] {
            if let Some(m) = cx.cache.and_then(|c| c.memo(cx)) {
                return m.get_or_eval_lazy(d, || {
                    count_def_eval(cx);
                    self.def_body(d, &Env::default(), cx, span)
                });
            }
            if cx.primed && !cx.init {
                if let (Some(vars), Some(s1)) = (self.def_read_vars[d.idx()].as_deref(), cx.s1) {
                    if !crate::memo::is_disabled(self.uid, d) {
                        return self.call_primed_def_memo(d, vars, s1, cx, span);
                    }
                }
            }
            count_def_eval(cx);
            return self.def_body(d, &Env::default(), cx, span);
        }
        if self.let_cacheable[d.idx()] && !cx.primed && !cx.shifted {
            if let Some(cell) = env.lookup(crate::env::let_cache_key(d)).and_then(|b| match b {
                Binding::LetCache(c) => c.get(),
                _ => None,
            }) {
                if let Some(v) = cell.get_lazy() {
                    return Ok(v.clone());
                }
                let v = self.def_body(d, &self.def_env(d, env), cx, span)?;
                cell.set_lazy(v.clone());
                return Ok(v);
            }
        }
        self.def_body(d, &self.def_env(d, env), cx, span)
    }

    /// Evaluate and cache a 0-ary constant-level definition strictly in
    /// `const_cache` without risking a same-thread `OnceLock` self-deadlock.
    fn eval_const_def(self: &Arc<Self>, d: DefId, span: Span) -> EResult<Value> {
        let slot = &self.const_cache[d.idx()];
        if let Some(res) = slot.get() {
            return res.clone();
        }
        if self.is_recursive(d) && !self.is_recursive_fn(d) {
            let _depth = crate::depth::Guard::enter(span)?;
            let res = self.def_body(d, &Env::default(), &Ctx::NONE, span);
            if !matches!(&res, Err(e) if crate::depth::is_depth_error(e)) {
                let _ = slot.set(res.clone());
            }
            return res;
        }
        let Some(_active) = ActiveConstGuard::try_enter(self.uid, d, false) else {
            let _depth = crate::depth::Guard::enter(span)?;
            return self.def_body(d, &Env::default(), &Ctx::NONE, span);
        };
        slot.get_or_init(|| self.def_body(d, &Env::default(), &Ctx::NONE, span)).clone()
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
        let _guard = if self.is_recursive(d) && !self.is_recursive_fn(d) {
            let _depth = crate::depth::Guard::enter(span)?;
            let res = self.def_body(d, &Env::default(), &cx, span);
            if !matches!(&res, Err(e) if crate::depth::is_depth_error(e)) {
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
        if !matches!(&res, Err(e) if crate::depth::is_depth_error(e)) {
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
            return local::get(self.uid, Slot::Def(d.idx()), || self.eval_const_def(d, span));
        }
        let state_level = self.def_state_cacheable[d.idx()];
        if state_level {
            let eval_primed_or_body = || {
                if cx.primed && !cx.init {
                    if let (Some(vars), Some(s1)) = (self.def_read_vars[d.idx()].as_deref(), cx.s1) {
                        if !crate::memo::is_disabled(self.uid, d) {
                            return self.call_primed_def_memo(d, vars, s1, cx, span);
                        }
                    }
                }
                count_def_eval(cx);
                self.def_body(d, &Env::default(), cx, span)
            };
            if let Some(m) = cx.cache.and_then(|c| c.memo(cx)) {
                return m.get_or_eval(d, eval_primed_or_body);
            }
            if cx.primed && !cx.init {
                if let (Some(vars), Some(s1)) = (self.def_read_vars[d.idx()].as_deref(), cx.s1) {
                    if !crate::memo::is_disabled(self.uid, d) {
                        return self.call_primed_def_memo(d, vars, s1, cx, span);
                    }
                }
            }
        }
        if self.let_cacheable[d.idx()] && !cx.primed && !cx.shifted {
            if let Some(cell) = env.lookup(crate::env::let_cache_key(d)).and_then(|b| match b {
                Binding::LetCache(c) => c.get(),
                _ => None,
            }) {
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
        }
        if state_level {
            count_def_eval(cx);
        }
        self.def_body(d, &self.def_env(d, env), cx, span)
    }

    /// `env` with fresh value caches for the cacheable definitions of a LET,
    /// which live as long as the returned frame (keep it while the body is
    /// evaluated; see `LetCell::Frame`).
    pub(crate) fn let_env(&self, defs: &[DefId], env: &Env) -> (Env, LetFrame) {
        let k = defs.iter().filter(|d| self.let_cacheable[d.idx()]).count();
        if k == 0 {
            return (env.clone(), LetFrame::new(None));
        }
        let cells: Arc<[LetSlot]> = (0..k).map(|_| LetSlot::default()).collect();
        let out = env.bind_all(
            defs.iter()
                .filter(|d| self.let_cacheable[d.idx()])
                .enumerate()
                .map(|(i, d)| (crate::env::let_cache_key(*d), Binding::LetCache(LetCell::Frame(Arc::downgrade(&cells), i as u32)))),
        );
        (out, LetFrame::new(Some(cells)))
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

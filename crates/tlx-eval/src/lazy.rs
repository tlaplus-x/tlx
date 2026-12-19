//! Lazily evaluated values that need the interpreter: functions over
//! infinite domains, recursive function definitions, and filters over
//! infinite sets.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock, Weak};

use tlx_base::hash::FxMap;
use tlx_sema::hir::*;
use tlx_value::{ops, CustomSet, LazyFcn, LazySet, Value, ValueError};

use crate::env::{let_cache_key, Binding, Env, LetCell, LetSlot};
use crate::error::{EResult, EvalError};
use crate::eval::{fn_domain, Ctx, Snap};
use crate::interp::Interp;
use crate::seqfilter::SeqPred;
use crate::subsetfilter::SubsetPred;

/// Cycle-free template stored in `Interp::const_lazy_cache` for a constant
/// `kept` [`LambdaFcn`]. Holds zero `Arc<Interp>` handles while sharing
/// `memo: Arc<LazyMemo>` across every materialized `LambdaFcn` so dropping
/// the last external `Arc<Interp>` tears down the interpreter immediately.
pub(crate) struct ConstLazyFcn {
    bounds: Vec<Bound>,
    body: Expr,
    domain: Value,
    env: Env,
    snap: Snap,
    memo: Arc<LazyMemo>,
}

thread_local! {
    /// Most recently constructed cycle-free `kept` [`LambdaFcn`] wrapper on
    /// this thread (held weakly so it never extends any lifetime). Holding a
    /// `Weak<LambdaFcn>` to the wrapper itself guarantees `upgrade()` succeeds
    /// only while that exact wrapper allocation is still live, preventing
    /// allocator-reuse ABA aliasing (`CODE-11`).
    static LAST_CYCLE_FREE_KEPT_FCN: RefCell<Option<Weak<LambdaFcn>>> = const { RefCell::new(None) };
}

/// Cycle-free cache entry stored in `Interp::const_lazy_cache`.
///
/// Every variant is structurally guaranteed to retain zero strong
/// `Arc<Interp>` handles so dropping the last external `Arc<Interp>` always
/// tears down the interpreter and its caches immediately.
pub(crate) enum ConstLazyEntry {
    /// A value with `!v.has_lazy_callable()`.
    Plain(Value),
    /// A cycle-free constant `kept` `LambdaFcn` template whose `domain`,
    /// `env`, `snap`, and `LazyMemo` entries hold zero lazy callables.
    LazyFcn(Arc<ConstLazyFcn>),
    /// A constant-level non-depth evaluation error.
    Err(EvalError),
    /// Result may contain a strong `Arc<Interp>` (e.g. an infinite-domain
    /// `LambdaFcn`, `FilterSet`, or a closure capturing one); omit caching on
    /// `Interp` to prevent ownership cycles.
    Uncacheable,
}

impl ConstLazyEntry {
    pub(crate) fn from_result(res: &EResult<Value>) -> Self {
        match res {
            Ok(v) if !v.has_lazy_callable() => Self::Plain(v.clone()),
            Ok(Value::LazyFcn(f)) => match matching_cycle_free_kept_fcn(f) {
                Some(tmpl) => {
                    tmpl.memo.forbid_lazy_callables();
                    Self::LazyFcn(tmpl)
                }
                None => Self::Uncacheable,
            },
            Ok(_) => Self::Uncacheable,
            Err(e) => Self::Err(e.clone()),
        }
    }

    pub(crate) fn to_result(&self, ip: &Arc<Interp>) -> Option<EResult<Value>> {
        match self {
            Self::Plain(v) => Some(Ok(v.clone())),
            Self::LazyFcn(tmpl) => {
                let fcn = LambdaFcn::from_const_template(ip.clone(), tmpl);
                Some(Ok(Value::LazyFcn(fcn)))
            }
            Self::Err(e) => Some(Err(e.clone())),
            Self::Uncacheable => None,
        }
    }
}

fn matching_cycle_free_kept_fcn(f: &Arc<dyn LazyFcn>) -> Option<Arc<ConstLazyFcn>> {
    LAST_CYCLE_FREE_KEPT_FCN.with(|slot| {
        let cand: Arc<LambdaFcn> = slot.borrow().as_ref()?.upgrade()?;
        // Both `cand` and `f` are live strong `Arc`s here; their data pointers
        // match iff they refer to the exact same `LambdaFcn` allocation.
        let same = std::ptr::eq(Arc::as_ptr(&cand) as *const (), Arc::as_ptr(f) as *const ());
        same.then(|| cand.const_template.clone()).flatten()
    })
}

fn verr(e: EvalError) -> ValueError {
    e.into()
}

/// Maximum combined entries (`strict.len() + lazy.len()`) per recomputable
/// [`LazyMemo`] under normal operation, halved per Stage 1 memory-pressure
/// shrink step (`tlx_runtime::cache_mem::shrink_shift`) down to
/// [`MIN_LAZY_MEMO_ENTRIES`].
const MAX_LAZY_MEMO_ENTRIES: usize = 1 << 16;
const MIN_LAZY_MEMO_ENTRIES: usize = 1 << 10;

#[inline]
fn max_lazy_memo_entries() -> usize {
    let shift = tlx_runtime::cache_mem::shrink_shift().min(usize::BITS - 1);
    (MAX_LAZY_MEMO_ENTRIES >> shift).max(MIN_LAZY_MEMO_ENTRIES)
}

/// Maximum `Value::Interval` span accepted directly as an infallible `MemoKey`
/// (bounds `Value::hash`'s integer loop so lookup, insertion, rehashing, and
/// FIFO eviction can never overflow `i32` or stall bounded probes).
const MAX_MEMO_KEY_INTERVAL: u64 = 65_536;

/// Prepare a memo key for lookup or insertion using `tlx_value`'s shared
/// hash-key readiness/preparation rules while retaining memo-specific
/// interval and cheap-key limits under speculative fuel.
fn prepare_memo_key<'a>(arg: &'a Value, skip_under_fuel: bool) -> tlx_value::Result<Option<std::borrow::Cow<'a, Value>>> {
    if arg.is_hash_key_ready(Some(MAX_MEMO_KEY_INTERVAL)) {
        if crate::interp::eval_fuel_active() && skip_under_fuel && !crate::memo::is_cheap_value(arg) {
            return Ok(None);
        }
        return Ok(Some(std::borrow::Cow::Borrowed(arg)));
    }
    if crate::interp::eval_fuel_active() && skip_under_fuel {
        return Ok(None);
    }
    match arg.prepare_hash_key() {
        Ok(prepared) if prepared.is_hash_key_ready(Some(MAX_MEMO_KEY_INTERVAL)) => Ok(Some(std::borrow::Cow::Owned(prepared))),
        Err(e) if tlx_value::fuel::is_exhausted() || crate::interp::split_probe_aborted() => Err(e),
        _ => Ok(None),
    }
}

/// Canonicalized memo key guaranteed infallible in `Hash` and `Eq` across
/// `FxMap` lookup, insertion, rehashing, FIFO eviction, and rollback removal.
#[derive(Clone, PartialEq, Eq, Hash)]
struct MemoKey(Value);

impl std::borrow::Borrow<Value> for MemoKey {
    fn borrow(&self) -> &Value {
        &self.0
    }
}

#[derive(Default)]
struct LazyMemoTables {
    strict: FxMap<MemoKey, tlx_value::Result<Value>>,
    lazy: FxMap<MemoKey, tlx_value::Result<Value>>,
    /// FIFO insertion order `(keep_lazy, arg)` for bounded eviction across
    /// both modes combined (`strict.len() + lazy.len() <= cap`).
    order: VecDeque<(bool, MemoKey)>,
}

impl LazyMemoTables {
    fn get(&self, arg: &Value, keep_lazy: bool) -> Option<tlx_value::Result<Value>> {
        debug_assert!(arg.is_hash_key_ready(Some(MAX_MEMO_KEY_INTERVAL)), "LazyMemoTables::get requires an infallible key");
        if !keep_lazy {
            return self.strict.get(arg).cloned();
        }
        if let Some(res) = self.lazy.get(arg) {
            return Some(res.clone());
        }
        // A strictly materialized `Ok(v)` is also valid under `keep_lazy = true`,
        // while a strict `Err` must not suppress a `keep_lazy = true` evaluation.
        match self.strict.get(arg) {
            Some(res @ Ok(_)) => Some(res.clone()),
            _ => None,
        }
    }

    /// Insert `(arg, value)` into `keep_lazy`'s map, enforcing one combined
    /// budget `cap` across `strict` and `lazy` when `cap` is `Some` via FIFO
    /// eviction so new entries replace the oldest rather than rejecting new
    /// recursive frontiers. Returns `true` if the entry was inserted/updated.
    fn insert(&mut self, arg: MemoKey, keep_lazy: bool, value: tlx_value::Result<Value>, cap: Option<usize>) -> bool {
        if let Some(cap) = cap {
            let exists = if keep_lazy { self.lazy.contains_key(&arg) } else { self.strict.contains_key(&arg) };
            if !exists {
                if cap == 0 {
                    return false;
                }
                while self.strict.len() + self.lazy.len() >= cap {
                    let Some((old_lazy, old_arg)) = self.order.pop_front() else {
                        break;
                    };
                    if old_lazy {
                        self.lazy.remove(&old_arg);
                    } else {
                        self.strict.remove(&old_arg);
                    }
                }
                self.order.push_back((keep_lazy, arg.clone()));
            }
        }
        let target = if keep_lazy { &mut self.lazy } else { &mut self.strict };
        target.insert(arg, value);
        true
    }

    fn remove(&mut self, arg: &MemoKey, keep_lazy: bool) {
        let removed = if keep_lazy { self.lazy.remove(arg).is_some() } else { self.strict.remove(arg).is_some() };
        if removed && !self.order.is_empty() {
            if self.order.back().is_some_and(|(l, k)| *l == keep_lazy && k == arg) {
                self.order.pop_back();
            } else if let Some(pos) = self.order.iter().position(|(l, k)| *l == keep_lazy && k == arg) {
                self.order.remove(pos);
            }
        }
    }

    /// Drop every entry and backing allocation in both mode tables and FIFO
    /// eviction queue.
    fn clear(&mut self) -> bool {
        let had = !self.strict.is_empty() || !self.lazy.is_empty();
        if had || self.strict.capacity() > 0 {
            self.strict = FxMap::default();
        }
        if had || self.lazy.capacity() > 0 {
            self.lazy = FxMap::default();
        }
        if had || self.order.capacity() > 0 {
            self.order = VecDeque::new();
        }
        had
    }

    #[cfg(test)]
    fn mode_len(&self, keep_lazy: bool) -> usize {
        if keep_lazy {
            self.lazy.len()
        } else {
            self.strict.len()
        }
    }

    #[cfg(test)]
    fn total_capacity(&self) -> usize {
        self.strict.capacity() + self.lazy.capacity() + self.order.capacity()
    }
}

/// Shared registry of recomputable [`LazyMemo`] tables owned by [`Interp`],
/// registered once with [`tlx_runtime::cache_mem::register_shrinker`] so Stage
/// 1 memory pressure synchronously drops both pure strict and `keep_lazy`
/// tables (and their backing bucket allocations) without leaking global
/// shrinker handles or retaining strong references (`CODE-15`).
#[derive(Default)]
pub(crate) struct LazyMemoRegistry(Mutex<Vec<Weak<Mutex<LazyMemoTables>>>>);

impl LazyMemoRegistry {
    fn register(&self, tables: &Arc<Mutex<LazyMemoTables>>) {
        let mut list = self.0.lock().unwrap_or_else(|e| e.into_inner());
        if list.len() == list.capacity() {
            list.retain(|w| w.strong_count() > 0);
        }
        list.push(Arc::downgrade(tables));
    }
}

impl tlx_runtime::cache_mem::Shrinker for LazyMemoRegistry {
    fn shrink(&self) -> bool {
        let live: Vec<Arc<Mutex<LazyMemoTables>>> = {
            let mut list = self.0.lock().unwrap_or_else(|e| e.into_inner());
            let mut live = Vec::with_capacity(list.len());
            list.retain(|w| {
                if let Some(t) = w.upgrade() {
                    live.push(t);
                    true
                } else {
                    false
                }
            });
            if list.is_empty() && list.capacity() > 0 {
                *list = Vec::new();
            }
            live
        };
        let mut shrank = false;
        for tables in live {
            shrank |= tables.lock().unwrap_or_else(|e| e.into_inner()).clear();
        }
        shrank
    }
}

/// Memo results of pure lazy functions survive restarts and participate in
/// Stage 1 `cache_mem` reclamation under one combined entry budget across
/// strict (`keep_lazy = false`) and lazy (`keep_lazy = true`) modes. Effectful
/// ones stay exempt from `cache_mem` shrinking and are invalidated with the
/// journal that rolls their evaluations back.
///
/// Separate strict (`keep_lazy = false`) and lazy (`keep_lazy = true`) tables
/// prevent a `keep_lazy = true` result (which may hold an unforced `LazyFcn`
/// or have skipped strict materialization of an inner function) from ever
/// leaking into a strict (`keep_lazy = false`) caller (`CODE-09`).
struct LazyMemo {
    /// Recomputable (effect-free) strict and `keep_lazy` tables sharing one
    /// combined admission budget and registered once with `Interp::lazy_memos`.
    pure: OnceLock<Arc<Mutex<LazyMemoTables>>>,
    /// Effect-sensitive tables kept out of `cache_mem` reclamation so side
    /// effects and nondeterministic choices are never silently re-executed.
    effectful: OnceLock<Arc<Mutex<LazyMemoTables>>>,
    /// Whether the body is not constant-level (computed when first needed:
    /// only when undo records are kept or caching a constant-level error).
    rollback_sensitive: OnceLock<bool>,
    /// Whether the body is effect-free / deterministic for its immutable
    /// snapshot so entries can be bounded and reclaimed under memory pressure.
    recomputable: OnceLock<bool>,
    /// When set (because this memo is shared with `Interp::const_lazy_cache`),
    /// refuse caching any key or value with `has_lazy_callable()` so `Interp`
    /// never acquires an indirect `Arc<Interp>` cycle through cached entries.
    no_lazy_callables: AtomicBool,
}

impl LazyMemo {
    fn new() -> Self {
        Self {
            pure: OnceLock::new(),
            effectful: OnceLock::new(),
            rollback_sensitive: OnceLock::new(),
            recomputable: OnceLock::new(),
            no_lazy_callables: AtomicBool::new(false),
        }
    }

    fn forbid_lazy_callables(&self) {
        self.no_lazy_callables.store(true, Ordering::Release);
    }

    fn allows_entry(&self, arg: &Value, res: &tlx_value::Result<Value>) -> bool {
        if !self.no_lazy_callables.load(Ordering::Acquire) {
            return true;
        }
        !arg.has_lazy_callable() && res.as_ref().map_or(true, |v| !v.has_lazy_callable())
    }

    fn sensitive(&self, ip: &Interp, body: &Expr, env: &Env) -> bool {
        *self.rollback_sensitive.get_or_init(|| !ip.is_constant_in(body, env))
    }

    fn is_recomputable(&self, ip: &Interp, body: &Expr, env: &Env, snap: &Snap) -> bool {
        *self.recomputable.get_or_init(|| {
            !ip.program_has_effects || (ip.is_strictly_effect_free_in(body, env) && !env.has_lazy_callable() && !snap.has_lazy_callable())
        })
    }

    fn pure_tables(&self, ip: &Interp) -> &Arc<Mutex<LazyMemoTables>> {
        self.pure.get_or_init(|| {
            let tables = Arc::new(Mutex::new(LazyMemoTables::default()));
            ip.lazy_memos.register(&tables);
            tables
        })
    }

    fn get_in_tables(&self, key: &Value, keep_lazy: bool) -> Option<tlx_value::Result<Value>> {
        if let Some(tables) = self.pure.get() {
            if let Some(res) = tables.lock().unwrap_or_else(|e| e.into_inner()).get(key, keep_lazy) {
                return Some(res);
            }
        }
        if let Some(tables) = self.effectful.get() {
            if let Some(res) = tables.lock().unwrap_or_else(|e| e.into_inner()).get(key, keep_lazy) {
                return Some(res);
            }
        }
        None
    }

    fn get(&self, arg: &Value, keep_lazy: bool) -> tlx_value::Result<Option<tlx_value::Result<Value>>> {
        if self.pure.get().is_none() && self.effectful.get().is_none() {
            return Ok(None);
        }
        let Some(key) = prepare_memo_key(arg, self.effectful.get().is_none())? else {
            return Ok(None);
        };
        Ok(self.get_in_tables(key.as_ref(), keep_lazy))
    }

    #[allow(clippy::too_many_arguments)]
    fn insert(
        &self,
        ip: &Interp,
        body: &Expr,
        env: &Env,
        snap: &Snap,
        arg: Value,
        keep_lazy: bool,
        value: tlx_value::Result<Value>,
    ) -> tlx_value::Result<()> {
        if !self.allows_entry(&arg, &value) {
            return Ok(());
        }
        let recomputable = self.is_recomputable(ip, body, env, snap) && (!ip.program_has_effects || !arg.has_lazy_callable());
        let key = match prepare_memo_key(&arg, recomputable)? {
            Some(std::borrow::Cow::Borrowed(_)) => MemoKey(arg),
            Some(std::borrow::Cow::Owned(prepared)) => MemoKey(prepared),
            None => return Ok(()),
        };
        let (tables, cap) = if recomputable {
            (self.pure_tables(ip), Some(max_lazy_memo_entries()))
        } else {
            (self.effectful.get_or_init(Default::default), None)
        };
        let inserted = tables.lock().unwrap_or_else(|e| e.into_inner()).insert(key.clone(), keep_lazy, value, cap);
        if inserted && ip.effects_memo_undo_wanted() && self.sensitive(ip, body, env) {
            let weak = Arc::downgrade(tables);
            ip.effects_memo_undo(Arc::new(move || {
                if let Some(tables) = weak.upgrade() {
                    tables.lock().unwrap_or_else(|e| e.into_inner()).remove(&key, keep_lazy);
                }
            }));
        }
        Ok(())
    }

    #[cfg(test)]
    fn mode_len(&self, keep_lazy: bool) -> usize {
        let p = self.pure.get().map_or(0, |t| t.lock().unwrap_or_else(|e| e.into_inner()).mode_len(keep_lazy));
        let e = self.effectful.get().map_or(0, |t| t.lock().unwrap_or_else(|e| e.into_inner()).mode_len(keep_lazy));
        p + e
    }

    #[cfg(test)]
    fn pure_capacity(&self) -> usize {
        self.pure.get().map_or(0, |t| t.lock().unwrap_or_else(|e| e.into_inner()).total_capacity())
    }

    #[cfg(test)]
    fn pure_order_len(&self) -> usize {
        self.pure.get().map_or(0, |t| t.lock().unwrap_or_else(|e| e.into_inner()).order.len())
    }
}

/// `[x \in S |-> body]` with an infinite domain (or kept lazy under `KeepLazy`).
pub(crate) struct LambdaFcn {
    ip: Arc<Interp>,
    bounds: Vec<Bound>,
    body: Expr,
    domain: Value,
    env: Env,
    snap: Snap,
    /// Lazy only because of KeepLazy (the domain is enumerable).
    kept: bool,
    /// Values of the points applied so far (kept-lazy functions only: one
    /// may be applied repeatedly, e.g. a row computed by a memoized
    /// recursive function; TLC re-evaluates the point each time).
    memo: Arc<LazyMemo>,
    /// Cycle-free [`ConstLazyFcn`] template when this wrapper holds no lazy
    /// callables in its domain, environment, or snapshot.
    const_template: Option<Arc<ConstLazyFcn>>,
}

impl LambdaFcn {
    /// `[x \in domain |-> body]`; `kept`: the domain is enumerable and the
    /// function is lazy only because it is constructed under KeepLazy.
    pub(crate) fn new(ip: Arc<Interp>, bounds: Vec<Bound>, body: Expr, domain: Value, env: Env, cx: &Ctx, kept: bool) -> Arc<LambdaFcn> {
        let snap = Snap::of(cx);
        let memo = Arc::new(LazyMemo::new());
        let tmpl = if kept && !domain.has_lazy_callable() && !env.has_lazy_callable() && !snap.has_lazy_callable() {
            Some(Arc::new(ConstLazyFcn {
                bounds: bounds.clone(),
                body: body.clone(),
                domain: domain.clone(),
                env: env.clone(),
                snap: snap.clone(),
                memo: memo.clone(),
            }))
        } else {
            None
        };
        let is_cycle_free = tmpl.is_some();
        let fcn = Arc::new(LambdaFcn { ip, bounds, body, domain, env, snap, kept, memo, const_template: tmpl });
        LAST_CYCLE_FREE_KEPT_FCN.with(|slot| {
            *slot.borrow_mut() = is_cycle_free.then(|| Arc::downgrade(&fcn));
        });
        fcn
    }

    fn from_const_template(ip: Arc<Interp>, tmpl: &Arc<ConstLazyFcn>) -> Arc<LambdaFcn> {
        let fcn = Arc::new(LambdaFcn {
            ip,
            bounds: tmpl.bounds.clone(),
            body: tmpl.body.clone(),
            domain: tmpl.domain.clone(),
            env: tmpl.env.clone(),
            snap: tmpl.snap.clone(),
            kept: true,
            memo: tmpl.memo.clone(),
            const_template: Some(tmpl.clone()),
        });
        LAST_CYCLE_FREE_KEPT_FCN.with(|slot| *slot.borrow_mut() = Some(Arc::downgrade(&fcn)));
        fcn
    }
}

impl fmt::Debug for LambdaFcn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[x \\in {} |-> ...]", self.domain)
    }
}

impl LazyFcn for LambdaFcn {
    fn apply(&self, arg: &Value) -> tlx_value::Result<Value> {
        self.apply_with_lazy(arg, false)
    }

    fn apply_with_lazy(&self, arg: &Value, keep_lazy: bool) -> tlx_value::Result<Value> {
        let _depth = crate::depth::Guard::enter(self.body.span).map_err(verr)?;
        if !ops::member(arg, &self.domain)? {
            return Err(ValueError::new(format!("Attempted to apply function to argument {arg}, which is not in its domain.")));
        }
        if self.kept {
            if let Some(res) = self.memo.get(arg, keep_lazy)? {
                return res;
            }
        }
        let env = self.ip.bind_fn_args(&self.bounds, arg, &self.env).map_err(verr)?;
        let cx = self.snap.ctx().lazy(keep_lazy);
        let res = self.ip.eval(&self.body, &env, &cx);
        if self.kept {
            match &res {
                Ok(v) => self.memo.insert(&self.ip, &self.body, &self.env, &self.snap, arg.clone(), keep_lazy, Ok(v.clone()))?,
                Err(e) if !e.is_non_cacheable_abort() && !self.memo.sensitive(&self.ip, &self.body, &self.env) => {
                    self.memo.insert(&self.ip, &self.body, &self.env, &self.snap, arg.clone(), keep_lazy, Err(verr(e.clone())))?;
                }
                Err(_) => {}
            }
        }
        res.map_err(verr)
    }

    fn domain(&self) -> tlx_value::Result<Value> {
        Ok(self.domain.clone())
    }

    fn kept_lazy(&self) -> bool {
        self.kept
    }

    fn materialize_in_fingerprint(&self) -> bool {
        self.kept || ops::is_plain_fcn_domain(&self.domain)
    }
}

/// A recursive function definition `f[x \in S] == body` (memoized).
pub(crate) struct RecursiveFcn {
    ip: Arc<Interp>,
    def: DefId,
    bounds: Vec<Bound>,
    body: Expr,
    domain: Value,
    /// Whether materializing the domain into a concrete function for
    /// fingerprinting wraps body errors in `FingerprintException` (plain
    /// reducible domains and their Cartesian products).
    plain: bool,
    /// The environment of the definition, without the value cache of `f`
    /// if `f` is a LET definition (`rebind`): that cache holds this
    /// function, which would then hold itself and never be freed (with its
    /// memo and the state it was made in, once per evaluation of the LET).
    env: Env,
    /// Whether the body sees `f` through a LET cache, bound to this
    /// function (`me`) for each evaluation of the body instead.
    rebind: bool,
    me: Weak<RecursiveFcn>,
    snap: Snap,
    memo: LazyMemo,
}

impl RecursiveFcn {
    pub(crate) fn new(ip: Arc<Interp>, def: DefId, bounds: Vec<Bound>, body: Expr, env: Env, cx: &Ctx) -> EResult<Arc<RecursiveFcn>> {
        let sets = ip.bound_sets(&bounds, &env, cx)?;
        let plain = sets.iter().all(ops::is_plain_fcn_domain);
        let domain = fn_domain(sets)?;
        let snap = Snap::of(&cx.lazy(false));
        let (env, rebind) = match env.without(let_cache_key(def)) {
            Some(env) => (env, true),
            None => (env, false),
        };
        let memo = LazyMemo::new();
        Ok(Arc::new_cyclic(|me| RecursiveFcn { ip, def, bounds, body, domain, plain, env, rebind, me: me.clone(), snap, memo }))
    }
}

impl fmt::Debug for RecursiveFcn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}[x \\in {}]", self.ip.prog.defs[self.def.idx()].name, self.domain)
    }
}

impl LazyFcn for RecursiveFcn {
    fn apply(&self, arg: &Value) -> tlx_value::Result<Value> {
        self.apply_with_lazy(arg, false)
    }

    fn apply_with_lazy(&self, arg: &Value, keep_lazy: bool) -> tlx_value::Result<Value> {
        let _depth = crate::depth::Guard::enter(self.body.span).map_err(verr)?;
        if let Some(res) = self.memo.get(arg, keep_lazy)? {
            return res;
        }
        if !ops::member(arg, &self.domain)? {
            return Err(ValueError::new(format!("Attempted to apply function to argument {arg}, which is not in its domain.")));
        }
        // (The cache made here holds this function only while the body is
        // evaluated: a value that captures the environment refers to it
        // weakly, see `LetCell::Frame`.)
        let me = if self.rebind { self.me.upgrade() } else { None };
        let frame: Option<Arc<[LetSlot]>> = me.map(|me| Arc::new([LetSlot::with_strict(Value::LazyFcn(me))]) as _);
        let env = match &frame {
            Some(cell) => self.env.bind(let_cache_key(self.def), Binding::LetCache(LetCell::Frame(Arc::downgrade(cell), 0))),
            None => self.env.clone(),
        };
        let env = self.ip.bind_fn_args(&self.bounds, arg, &env).map_err(verr)?;
        let cx = self.snap.ctx().lazy(keep_lazy);
        let v = self.ip.eval(&self.body, &env, &cx).map_err(verr)?;
        self.memo.insert(&self.ip, &self.body, &self.env, &self.snap, arg.clone(), keep_lazy, Ok(v.clone()))?;
        Ok(v)
    }

    fn domain(&self) -> tlx_value::Result<Value> {
        Ok(self.domain.clone())
    }

    fn materialize_in_fingerprint(&self) -> bool {
        self.plain
    }
}

/// `{x \in S : P}` over a set S that is not enumerated (e.g. infinite, or a
/// set of records).
struct FilterSet {
    ip: Arc<Interp>,
    vars: BoundVars,
    base: Value,
    pred: Expr,
    env: Env,
    snap: Snap,
    /// The elements, once an enumeration completed (in its order), if the
    /// predicate is deterministic/effect-free for its immutable snapshot and
    /// there are at most `MAX_MEMO_ELEMS`: a constant definition such as
    /// `SortedSeqs == {s \in Seq(V) : ...}` or a memoized primed state-level
    /// powerset filter such as `totalOpOrder'` is enumerated repeatedly, and
    /// each enumeration would otherwise evaluate the predicate on the whole
    /// base set again.
    memo: OnceLock<Arc<[Value]>>,
    /// The predicate compiled for sets of sequences, if it can be decided
    /// on prefixes (`seqfilter`).
    seq_pred: OnceLock<Option<SeqPred>>,
    /// The predicate compiled for powersets, if leading conjuncts can prune
    /// the subset domain (`subsetfilter`).
    subset_pred: OnceLock<Option<SubsetPred>>,
}

/// The elements of a `FilterSet`'s base set, with its sets of sequences
/// filtered on prefixes (`SeqPred::filter`); `visit(x, known)` visits an
/// element whose membership is `known` (else evaluates the predicate).
struct SeqVisitor<'a> {
    ip: &'a Interp,
    pred: &'a SeqPred,
    visit: &'a mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
}

impl ops::SeqsVisitor for SeqVisitor<'_> {
    fn elem(&mut self, v: Value) -> tlx_value::Result<bool> {
        (self.visit)(v, None)
    }

    fn seqs(&mut self, n: usize, range: &[Value]) -> tlx_value::Result<Option<bool>> {
        self.pred.filter(self.ip, n, range, self.visit)
    }
}

/// The elements of a `FilterSet`'s base set, with its powersets pruned by
/// leading subset constraints (`SubsetPred::filter`).
struct FilterSubsetVisitor<'a> {
    ip: &'a Arc<Interp>,
    env: &'a Env,
    cx: &'a Ctx<'a>,
    pred: &'a SubsetPred,
    visit: &'a mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
}

impl ops::SubsetVisitor for FilterSubsetVisitor<'_> {
    fn elem(&mut self, v: Value) -> tlx_value::Result<bool> {
        (self.visit)(v, None)
    }

    fn subsets(&mut self, base: &ops::SubsetBase<'_>) -> tlx_value::Result<Option<bool>> {
        self.pred.filter(self.ip, self.env, self.cx, base, self.visit)
    }
}

/// The most elements a `FilterSet` keeps after enumerating them.
const MAX_MEMO_ELEMS: usize = 1 << 17;

impl fmt::Debug for FilterSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{x \\in {} : ...}}", self.base)
    }
}

impl FilterSet {
    fn can_memoize(&self, cx: &Ctx) -> bool {
        (self.ip.is_constant_in(&self.pred, &self.env) || self.ip.is_strictly_effect_free_in(&self.pred, &self.env))
            && !self.base.has_lazy_callable()
            && !self.ip.expr_or_state_has_lazy_callable(&self.pred, &self.env, cx)
    }
}

impl CustomSet for FilterSet {
    fn contains(&self, v: &Value) -> tlx_value::Result<bool> {
        if !ops::member(v, &self.base)? {
            return Ok(false);
        }
        let env = self.ip.bind_bound_vars(&self.vars, v.clone(), &self.env).map_err(verr)?;
        self.ip.eval_bool(&self.pred, &env, &self.snap.ctx()).map_err(verr)
    }

    /// TLC's SetPredValue.isFinite: finite if the base set is, else an
    /// error (the filtered set may be finite or not).
    fn is_finite(&self) -> tlx_value::Result<bool> {
        if self.memo.get().is_some() || ops::is_finite_set(&self.base)? {
            return Ok(true);
        }
        Err(tlx_value::ValueError::new(format!(
            "Attempted to check if expression of form {{x \\in S : p(x)}} is a finite set, but cannot check if S:\n{}\nis finite.",
            self.base
        )))
    }

    /// TLC's SetPredValue enumerates its base set if that is `Enumerable`
    /// (with the base's error), and otherwise refuses.
    fn not_enumerable(&self, _: &Value) -> tlx_value::ValueError {
        if ops::is_enumerable(&self.base) {
            if let Err(e) = ops::check_enumerable(&self.base) {
                return e;
            }
        }
        tlx_value::ValueError::new(format!("Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable", self.base))
    }

    fn prepare_enumerable(&self, _shown: &Value) -> tlx_value::Result<Option<ops::PreparedEnum>> {
        if self.memo.get().is_some() {
            return Ok(None);
        }
        if !ops::is_enumerable(&self.base) {
            return Err(tlx_value::ValueError::new(format!(
                "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                self.base
            )));
        }
        Ok(Some(ops::prepare_enumerated(&self.base)?))
    }

    fn enumerate(&self) -> tlx_value::Result<Option<Vec<Value>>> {
        if let Some(m) = self.memo.get() {
            return Ok(Some(m.to_vec()));
        }
        if !ops::is_enumerable(&self.base) {
            return Ok(None);
        }
        let mut out = Vec::new();
        self.for_each(&mut |x| {
            out.push(x);
            Ok(true)
        })?;
        Ok(Some(out))
    }

    fn for_each(&self, f: &mut dyn FnMut(Value) -> tlx_value::Result<bool>) -> tlx_value::Result<Option<bool>> {
        if let Some(m) = self.memo.get() {
            for x in m.iter() {
                if !f(x.clone())? {
                    return Ok(Some(false));
                }
            }
            return Ok(Some(true));
        }
        if !ops::is_enumerable(&self.base) {
            return Ok(None);
        }
        let base = ops::prepare_enumerated(&self.base)?;
        self.for_each_prepared(&base, f)
    }

    fn pop_first_prepared(&self, base: &mut ops::PreparedEnum) -> tlx_value::Result<Option<Option<Value>>> {
        let cx = self.snap.ctx();
        let can_narrow =
            !self.ip.paranoid && matches!(&self.base, Value::LazySet(l) if matches!(**l, LazySet::Subset(_) | LazySet::Union(_)));
        let subset_pred = if can_narrow {
            self.subset_pred.get_or_init(|| SubsetPred::compile(&self.ip, &self.vars, &self.pred, &self.env)).as_ref()
        } else {
            None
        };
        let mut active_narrow = None;
        loop {
            base.advance_empty_union_head()?;
            if !base.in_constrained_subset() {
                active_narrow = None;
            }
            if let Some(pred) = subset_pred {
                let narrowed = base.next_subset_base().and_then(|sub_base| pred.narrow(&self.ip, &self.env, &cx, &sub_base));
                if let Some(narrowed) = narrowed {
                    let empty = narrowed.state.is_empty();
                    base.constrain_next_subset(
                        narrowed.state.required.clone(),
                        narrowed.state.optional.clone(),
                        narrowed.state.min_card,
                        narrowed.state.max_card,
                    );
                    if empty {
                        continue;
                    }
                    active_narrow = Some((pred, narrowed));
                }
            }
            let Some(x) = base.pop_first()? else {
                return Ok(Some(None));
            };
            let keep = match &active_narrow {
                Some((pred, narrowed)) => pred.eval_remaining(narrowed, &x, &self.env, &self.ip, &cx).map_err(verr)?,
                None => {
                    let env = self.ip.bind_bound_vars(&self.vars, x.clone(), &self.env).map_err(verr)?;
                    self.ip.eval_bool(&self.pred, &env, &cx).map_err(verr)?
                }
            };
            if keep {
                return Ok(Some(Some(x)));
            }
        }
    }

    fn for_each_prepared(
        &self,
        base: &ops::PreparedEnum,
        f: &mut dyn FnMut(Value) -> tlx_value::Result<bool>,
    ) -> tlx_value::Result<Option<bool>> {
        let advanced = base.is_advanced();
        if !advanced {
            if let Some(m) = self.memo.get() {
                for x in m.iter() {
                    if !f(x.clone())? {
                        return Ok(Some(false));
                    }
                }
                return Ok(Some(true));
            }
        }
        let cx = self.snap.ctx();
        let mut kept = (!advanced && self.can_memoize(&cx)).then(Vec::new);
        let mut visit = |x: Value, known: Option<bool>| {
            let member = match known {
                Some(b) => b,
                None => {
                    let env = self.ip.bind_bound_vars(&self.vars, x.clone(), &self.env).map_err(verr)?;
                    self.ip.eval_bool(&self.pred, &env, &self.snap.ctx()).map_err(verr)?
                }
            };
            if member {
                if let Some(k) = &mut kept {
                    if k.len() < MAX_MEMO_ELEMS {
                        k.push(x.clone());
                    } else {
                        kept = None;
                    }
                }
                f(x)
            } else {
                Ok(true)
            }
        };
        let done = if self.ip.paranoid {
            // Under TLX_PARANOID=1, keep FilterSet on plain unpruned enumeration
            // so compiled execution is cross-checked against unpruned reference
            // semantics rather than seqfilter/subsetfilter fast paths.
            base.for_each(&mut |x| visit(x, None))?
        } else {
            match &self.base {
                Value::LazySet(l) if matches!(**l, LazySet::Subset(_)) => {
                    match self.subset_pred.get_or_init(|| SubsetPred::compile(&self.ip, &self.vars, &self.pred, &self.env)) {
                        Some(pred) => base.for_each_subsets(&mut FilterSubsetVisitor {
                            ip: &self.ip,
                            env: &self.env,
                            cx: &cx,
                            pred,
                            visit: &mut visit,
                        })?,
                        None => base.for_each(&mut |x| visit(x, None))?,
                    }
                }
                Value::LazySet(l) if matches!(**l, LazySet::FcnSet(..)) => {
                    match self.seq_pred.get_or_init(|| SeqPred::compile(&self.ip, &self.vars, &self.pred, &self.env)) {
                        Some(pred) => base.for_each_seqs(&mut SeqVisitor { ip: &self.ip, pred, visit: &mut visit })?,
                        None => base.for_each(&mut |x| visit(x, None))?,
                    }
                }
                Value::LazySet(l) if matches!(**l, LazySet::Union(_)) => {
                    if let Some(pred) = self.seq_pred.get_or_init(|| SeqPred::compile(&self.ip, &self.vars, &self.pred, &self.env)) {
                        base.for_each_seqs(&mut SeqVisitor { ip: &self.ip, pred, visit: &mut visit })?
                    } else if let Some(pred) =
                        self.subset_pred.get_or_init(|| SubsetPred::compile(&self.ip, &self.vars, &self.pred, &self.env))
                    {
                        base.for_each_subsets(&mut FilterSubsetVisitor { ip: &self.ip, env: &self.env, cx: &cx, pred, visit: &mut visit })?
                    } else {
                        base.for_each(&mut |x| visit(x, None))?
                    }
                }
                _ => base.for_each(&mut |x| visit(x, None))?,
            }
        };
        if done {
            if let Some(k) = kept {
                let _ = self.memo.set(k.into());
            }
        }
        Ok(Some(done))
    }

    fn diagnostic_routes(&self) -> &'static [&'static str] {
        let seq = self.seq_pred.get().is_some_and(Option::is_some);
        let subset = self.subset_pred.get().is_some_and(Option::is_some);
        match (seq, subset) {
            (true, false) => &["seqfilter"],
            (false, true) => &["subsetfilter"],
            (true, true) => &["seqfilter", "subsetfilter"],
            (false, false) => &[],
        }
    }
}

/// `{x \in S : P}` where S is not an enumerated set stays lazy, like TLC's
/// SetPredValue: membership tests S and P without enumerating S.
pub(crate) fn lazy_filter(ip: &Arc<Interp>, vars: &BoundVars, base: Value, pred: &Expr, env: &Env, cx: &Ctx) -> Value {
    let s = FilterSet {
        ip: ip.clone(),
        vars: vars.clone(),
        base,
        pred: pred.clone(),
        env: env.clone(),
        snap: Snap::of(cx),
        memo: OnceLock::new(),
        seq_pred: OnceLock::new(),
        subset_pred: OnceLock::new(),
    };
    Value::LazySet(Arc::new(LazySet::Custom(Box::new(s))))
}

#[cfg(test)]
mod memo_effect_tests {
    use super::*;

    #[test]
    fn rollback_preserves_pure_memo_and_dry_checks_do_not_cache_effects() {
        let dir = tlx_testkit::TempDir::new("lazy-memo");
        let path = dir.join("MemoEffects.tla");
        std::fs::write(
            &path,
            r#"---- MODULE MemoEffects ----
EXTENDS Naturals, TLC
Pure[i \in 1..2] == IF i = 1 THEN 1 ELSE Pure[i-1] + 1
Effect[i \in 1..2] == IF i = 1 THEN IF PrintT("memo effect") THEN 1 ELSE 0 ELSE Effect[i-1] + 1
====
"#,
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let make = |name| {
            let def = ip.root_def(name).unwrap();
            let DefKind::Fn { bounds, body } = &ip.prog.defs[def.idx()].kind else { panic!("function") };
            RecursiveFcn::new(ip.clone(), def, bounds.clone(), body.clone(), Env::default(), &Ctx::NONE).unwrap()
        };
        let pure = make("Pure");
        let effect = make("Effect");
        assert!(!pure.memo.sensitive(&ip, &pure.body, &pure.env));
        assert!(effect.memo.sensitive(&ip, &effect.body, &effect.env));
        ip.effects_active(true);
        assert_eq!(pure.apply(&Value::Int(2)).unwrap(), Value::Int(2));
        assert_eq!(effect.apply(&Value::Int(2)).unwrap(), Value::Int(2));
        let entries = pure.memo.mode_len(false);
        assert!(entries > 0);
        ip.effects_rollback_run().unwrap();
        assert_eq!(pure.memo.mode_len(false), entries);
        assert_eq!(effect.memo.mode_len(false), 0);
        assert_eq!(ip.without_effects(|| effect.apply(&Value::Int(2))).unwrap(), Value::Int(2));
        assert_eq!(effect.memo.mode_len(false), 0);
    }

    #[test]
    fn lazy_memo_pressure_shrinks_both_pure_tables_preserves_effects_and_mode_isolation() {
        struct ResetPressure;
        impl Drop for ResetPressure {
            fn drop(&mut self) {
                tlx_runtime::cache_mem::reset_pressure();
            }
        }

        let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _reset = ResetPressure;
        tlx_runtime::cache_mem::reset_pressure();
        let _ = tlx_runtime::cache_mem::shrink();
        tlx_runtime::cache_mem::reset_pressure();

        let dir = tlx_testkit::TempDir::new("lazy-memo-pressure");
        let path = dir.join("MemoPressure.tla");
        std::fs::write(
            &path,
            r#"---- MODULE MemoPressure ----
EXTENDS Naturals, Sequences, TLC
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V == VariantGetOrElse("A", Variant("B", CASE FALSE -> <<1>>), <<1, 2, 3>>)
PureKept == [i \in 1..4 |-> IF i <= 2 THEN i + 10 ELSE Len(V)]
Effect[i \in 1..2] == IF i = 1 THEN IF PrintT("memo pressure effect") THEN 1 ELSE 0 ELSE Effect[i-1] + 1
====
"#,
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();

        // Materialize PureKept through `const_lazy_cache` so its `LazyMemo` is
        // shared across wrappers via `ConstLazyFcn`.
        let pure_def = ip.root_def("PureKept").unwrap();
        let pure_val = ip.call_def(pure_def, &Env::default(), &Ctx::NONE.lazy(true), tlx_sema::hir::Span::default()).unwrap();
        let Value::LazyFcn(pure_fcn) = pure_val else { panic!("expected LazyFcn") };
        let tmpl = match ip.const_lazy_cache[pure_def.idx()].get() {
            Some(ConstLazyEntry::LazyFcn(tmpl)) => tmpl.clone(),
            _ => panic!("expected cached ConstLazyFcn template"),
        };

        // Populate both strict (`i = 1`) and `keep_lazy` (`i = 3`, which fails
        // strictly) entries in the pure memo, plus an effectful memo entry.
        assert_eq!(pure_fcn.apply_with_lazy(&Value::Int(1), false).unwrap(), Value::Int(11));
        assert_eq!(pure_fcn.apply_with_lazy(&Value::Int(3), true).unwrap(), Value::Int(3));
        assert!(pure_fcn.apply_with_lazy(&Value::Int(3), false).is_err(), "strict read must not reuse keep_lazy entry before shrink");
        assert_eq!(tmpl.memo.mode_len(false), 2, "strict table holds i=1 Ok and i=3 Err");
        assert_eq!(tmpl.memo.mode_len(true), 1, "lazy table holds i=3 Ok");
        assert!(tmpl.memo.pure_capacity() > 0);

        let eff_def = ip.root_def("Effect").unwrap();
        let DefKind::Fn { bounds, body } = &ip.prog.defs[eff_def.idx()].kind else { panic!("function") };
        let eff_fcn = RecursiveFcn::new(ip.clone(), eff_def, bounds.clone(), body.clone(), Env::default(), &Ctx::NONE).unwrap();
        ip.effects_active(true);
        assert_eq!(eff_fcn.apply(&Value::Int(1)).unwrap(), Value::Int(1));
        assert_eq!(eff_fcn.apply(&Value::Int(2)).unwrap(), Value::Int(2));
        assert_eq!(eff_fcn.memo.mode_len(false), 2);

        // Stage 1 pressure releases BOTH pure tables (strict + lazy) and their
        // backing bucket allocations while leaving effectful entries intact.
        assert!(tlx_runtime::cache_mem::shrink(), "pressure shrink must reclaim populated pure LazyMemo tables");
        assert_eq!(tmpl.memo.mode_len(false), 0, "strict pure table must be cleared");
        assert_eq!(tmpl.memo.mode_len(true), 0, "lazy pure table must be cleared");
        assert_eq!(tmpl.memo.pure_capacity(), 0, "backing buckets must be released");
        assert_eq!(eff_fcn.memo.mode_len(false), 2, "effect-sensitive memo must survive pressure shrink");
        assert!(!tlx_runtime::cache_mem::Shrinker::shrink(&*ip.lazy_memos), "second shrink with empty pure tables must return false");

        // Rollback still clears the effect-sensitive memo cleanly.
        ip.effects_rollback_run().unwrap();
        assert_eq!(eff_fcn.memo.mode_len(false), 0);

        // Subsequent reads after shrink recompute cleanly and still isolate
        // `keep_lazy = true` results from strict (`keep_lazy = false`) reads.
        assert_eq!(pure_fcn.apply_with_lazy(&Value::Int(3), true).unwrap(), Value::Int(3));
        assert!(pure_fcn.apply_with_lazy(&Value::Int(3), false).is_err(), "strict read must remain isolated after shrink");
        assert_eq!(pure_fcn.apply_with_lazy(&Value::Int(1), false).unwrap(), Value::Int(11));

        // Combined budget with FIFO eviction applies across strict + lazy tables together.
        let mut tables = LazyMemoTables::default();
        assert!(tables.insert(MemoKey(Value::Int(1)), false, Ok(Value::Int(1)), Some(2)));
        assert!(tables.insert(MemoKey(Value::Int(2)), true, Ok(Value::Int(2)), Some(2)));
        // Crossing capacity evicts the oldest entry (strict key 1) and admits new key 3.
        assert!(tables.insert(MemoKey(Value::Int(3)), false, Ok(Value::Int(3)), Some(2)));
        assert_eq!(tables.mode_len(false) + tables.mode_len(true), 2);
        assert!(tables.get(&Value::Int(1), false).is_none(), "oldest strict key must be evicted");
        assert_eq!(tables.get(&Value::Int(2), true).and_then(Result::ok), Some(Value::Int(2)));
        assert_eq!(tables.get(&Value::Int(3), false).and_then(Result::ok), Some(Value::Int(3)));
        // Next new lazy key evicts the next oldest entry (lazy key 2).
        assert!(tables.insert(MemoKey(Value::Int(4)), true, Ok(Value::Int(4)), Some(2)));
        assert_eq!(tables.mode_len(false) + tables.mode_len(true), 2);
        assert!(tables.get(&Value::Int(2), true).is_none(), "oldest lazy key must be evicted");
        assert_eq!(tables.get(&Value::Int(4), true).and_then(Result::ok), Some(Value::Int(4)));
        // Updating an existing key stays within cap without evicting siblings.
        assert!(tables.insert(MemoKey(Value::Int(3)), false, Ok(Value::Int(30)), Some(2)));
        assert_eq!(tables.mode_len(false) + tables.mode_len(true), 2);
        assert_eq!(tables.get(&Value::Int(3), false).and_then(Result::ok), Some(Value::Int(30)));
        assert_eq!(tables.get(&Value::Int(4), true).and_then(Result::ok), Some(Value::Int(4)));
    }

    #[test]
    fn lazy_memo_undo_keeps_fifo_queue_bounded_and_preserves_order_after_reinsertion() {
        // Repeated insert + LIFO undo keeps `order` synchronized and empty.
        let mut tables = LazyMemoTables::default();
        for i in 0..512i64 {
            let k = MemoKey(Value::Int(i));
            assert!(tables.insert(k.clone(), false, Ok(Value::Int(i)), Some(16)));
            tables.remove(&k, false);
            assert_eq!(tables.order.len(), 0);
            assert_eq!(tables.mode_len(false), 0);
        }

        // Removing a non-tail entry and reinserting moves it to the back of the
        // FIFO queue without leaving duplicate/stale entries.
        assert!(tables.insert(MemoKey(Value::Int(1)), false, Ok(Value::Int(1)), Some(3)));
        assert!(tables.insert(MemoKey(Value::Int(2)), true, Ok(Value::Int(2)), Some(3)));
        assert!(tables.insert(MemoKey(Value::Int(3)), false, Ok(Value::Int(3)), Some(3)));
        tables.remove(&MemoKey(Value::Int(2)), true);
        assert_eq!(tables.order.len(), 2);
        // Reinsert key 2 (now newest behind 1 and 3), then insert key 4: key 1
        // (oldest) must be evicted while keys 3, 2, 4 remain.
        assert!(tables.insert(MemoKey(Value::Int(2)), true, Ok(Value::Int(20)), Some(3)));
        assert_eq!(tables.order.len(), 3);
        assert!(tables.insert(MemoKey(Value::Int(4)), false, Ok(Value::Int(4)), Some(3)));
        assert_eq!(tables.order.len(), 3);
        assert!(tables.get(&Value::Int(1), false).is_none(), "oldest key 1 must be evicted first");
        assert_eq!(tables.get(&Value::Int(3), false).and_then(Result::ok), Some(Value::Int(3)));
        assert_eq!(tables.get(&Value::Int(2), true).and_then(Result::ok), Some(Value::Int(20)));
        assert_eq!(tables.get(&Value::Int(4), false).and_then(Result::ok), Some(Value::Int(4)));
        // Next insert (key 5) evicts key 3 (older than reinserted key 2).
        assert!(tables.insert(MemoKey(Value::Int(5)), false, Ok(Value::Int(5)), Some(3)));
        assert_eq!(tables.order.len(), 3);
        assert!(tables.get(&Value::Int(3), false).is_none(), "key 3 must be evicted before reinserted key 2");
        assert_eq!(tables.get(&Value::Int(2), true).and_then(Result::ok), Some(Value::Int(20)));

        // End-to-end: state-dependent pure `RecursiveFcn` under `without_effects`
        // triggers immediate undo on every call and must leave `order` empty.
        let dir = tlx_testkit::TempDir::new("lazy-memo-undo-fifo");
        let path = dir.join("StateRec.tla");
        std::fs::write(
            &path,
            r#"---- MODULE StateRec ----
EXTENDS Naturals
VARIABLE y
F[i \in 0..200] == IF i = 0 THEN y ELSE F[i - 1] + 1
====
"#,
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let def = ip.root_def("F").unwrap();
        let DefKind::Fn { bounds, body } = &ip.prog.defs[def.idx()].kind else { panic!("function") };
        let state = [Value::Int(10)];
        let fcn = RecursiveFcn::new(ip.clone(), def, bounds.clone(), body.clone(), Env::default(), &Ctx::state(&state, 0)).unwrap();
        assert!(fcn.memo.sensitive(&ip, &fcn.body, &fcn.env), "state-dependent body is rollback-sensitive");
        assert!(fcn.memo.is_recomputable(&ip, &fcn.body, &fcn.env, &fcn.snap), "effect-free body is recomputable");
        for i in 0..64i64 {
            assert_eq!(ip.without_effects(|| fcn.apply(&Value::Int(i))).unwrap(), Value::Int(10 + i));
        }
        assert_eq!(fcn.memo.mode_len(false), 0, "without_effects undo must clear map entries");
        assert_eq!(fcn.memo.pure_order_len(), 0, "without_effects undo must not retain FIFO queue entries");
    }

    #[test]
    fn recursive_fcn_fifo_eviction_crosses_memo_cap_without_blowup() {
        tlx_base::stack::run_on_big_stack(tlx_base::stack::EVAL_STACK_SIZE, || {
            let dir = tlx_testkit::TempDir::new("lazy-memo-fifo-grid");
            let path = dir.join("Grid.tla");
            std::fs::write(
                &path,
                r#"---- MODULE Grid ----
EXTENDS Naturals
Paths[i, j \in 0..300] == IF i = 0 \/ j = 0 THEN 1
                          ELSE (Paths[i - 1, j] + Paths[i, j - 1]) % 1009
Result == Paths[300, 300]
====
"#,
            )
            .unwrap();
            let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
            let res_def = ip.root_def("Result").unwrap();
            let val = ip.call_def(res_def, &Env::default(), &Ctx::NONE, tlx_sema::hir::Span::default()).unwrap();
            assert_eq!(val, Value::Int(257), "Paths[300, 300] = C(600, 300) mod 1009 = 257");
        });
    }

    #[test]
    fn lazy_memo_isolates_keep_lazy_from_strict_reads() {
        let dir = tlx_testkit::TempDir::new("lazy-memo-mode");
        let path = dir.join("MemoModes.tla");
        std::fs::write(
            &path,
            r#"---- MODULE MemoModes ----
EXTENDS Naturals, Sequences
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V == VariantGetOrElse("A", Variant("B", CASE FALSE -> <<1>>), <<1, 2, 3>>)
RecV[i \in {1}] == IF FALSE THEN RecV[i] ELSE Len(V)
RecF[i \in {1}] == IF FALSE THEN RecF[i] ELSE [u \in {"A", "B"} |-> CASE u = "A" -> 10]
====
"#,
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let make = |name| {
            let def = ip.root_def(name).unwrap();
            let DefKind::Fn { bounds, body } = &ip.prog.defs[def.idx()].kind else { panic!("function") };
            RecursiveFcn::new(ip.clone(), def, bounds.clone(), body.clone(), Env::default(), &Ctx::NONE).unwrap()
        };
        // Concrete value produced under keep_lazy = true must NOT be reused for keep_lazy = false.
        let rec_v = make("RecV");
        assert_eq!(rec_v.apply_with_lazy(&Value::Int(1), true).unwrap(), Value::Int(3));
        assert!(rec_v.apply_with_lazy(&Value::Int(1), false).is_err(), "strict apply must not reuse keep_lazy memo");
        assert!(rec_v.apply(&Value::Int(1)).is_err(), "default apply is strict");

        // LazyFcn produced under keep_lazy = true must NOT be reused for keep_lazy = false.
        let rec_f = make("RecF");
        let lazy_res = rec_f.apply_with_lazy(&Value::Int(1), true).unwrap();
        assert!(matches!(lazy_res, Value::LazyFcn(_)));
        assert!(rec_f.apply_with_lazy(&Value::Int(1), false).is_err(), "strict apply must materialize inner body and fail");
    }

    #[test]
    fn lazy_memo_tables_eviction_and_lookup_under_tight_fuel_never_panic() {
        let grid_lazy = ops::product(vec![ops::interval(1, 30), ops::interval(1, 30)]).unwrap();
        let grid_norm = grid_lazy.normalize().unwrap();
        assert!(!grid_lazy.is_hash_key_ready(Some(MAX_MEMO_KEY_INTERVAL)));
        assert!(grid_norm.is_hash_key_ready(Some(MAX_MEMO_KEY_INTERVAL)));

        let mut tables = LazyMemoTables::default();
        assert!(tables.insert(MemoKey(grid_norm.clone()), false, Ok(Value::Int(1)), Some(2)));
        assert!(tables.insert(MemoKey(grid_norm.clone()), true, Ok(Value::Int(2)), Some(2)));
        // Under a 1-step budget, lookup and FIFO eviction of the normalized
        // `grid_norm` entries across BOTH strict and keep_lazy modes never touch
        // fuel or panic.
        tlx_value::fuel::with_fuel(1, || {
            assert_eq!(tables.get(&grid_norm, false).unwrap().unwrap(), Value::Int(1));
            assert_eq!(tables.get(&grid_norm, true).unwrap().unwrap(), Value::Int(2));
            assert!(tables.insert(MemoKey(Value::Int(10)), false, Ok(Value::Int(10)), Some(2)));
            assert!(tables.insert(MemoKey(Value::Int(20)), true, Ok(Value::Int(20)), Some(2)));
            assert!(tables.get(&grid_norm, false).is_none());
            assert!(tables.get(&grid_norm, true).is_none());
        });
    }
}

#[cfg(test)]
mod let_cycle_tests {
    use super::*;

    /// A lazy value cached by a LET captures the LET's environment; the
    /// cache must not keep the value alive through it (an `Arc` cycle
    /// leaked about 40 KB per state on GameOfLife). (The definitions take a
    /// parameter, so that the LETs are not closed constant expressions,
    /// whose values are kept per thread.)
    #[test]
    fn lazy_values_cached_by_a_let_are_freed() {
        let dir = tlx_testkit::TempDir::new("let-cycle");
        let path = dir.join("LetCycle.tla");
        std::fs::write(
            &path,
            "---- MODULE LetCycle ----\nEXTENDS Naturals\n\
             Filter(k) == LET n == {q \\in Nat : q > k} IN n\n\
             Lambda(k) == LET f == [q \\in Nat |-> q + k] IN f\n\
             Used(k) == LET n == {q \\in Nat : q > k} IN IF 3 \\in n THEN n ELSE {}\n====\n",
        )
        .unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let eval = |name: &str| {
            let def = ip.root_def(name).unwrap();
            let DefKind::Op(body) = &ip.prog.defs[def.idx()].kind else { panic!("operator") };
            let env = Env::default().bind_val(ip.prog.defs[def.idx()].params[0], Value::Int(1));
            ip.eval(body, &env, &Ctx::NONE).unwrap()
        };
        for name in ["Filter", "Lambda", "Used"] {
            let v = eval(name);
            let count = match &v {
                Value::LazySet(s) => Arc::strong_count(s),
                Value::LazyFcn(f) => Arc::strong_count(f),
                v => panic!("{name}: not lazy: {v}"),
            };
            assert_eq!(count, 1, "{name}: the LET cache still holds the value");
        }
        // Still usable after the LET's evaluation ended (re-evaluated).
        let v = eval("Used");
        assert!(ops::member(&Value::Int(5), &v).unwrap());
        assert!(!ops::member(&Value::Int(1), &v).unwrap());
    }
}

#[cfg(test)]
mod paranoid_filter_tests {
    use super::*;

    fn build_filter_set(ip: &Arc<Interp>, name: &str) -> FilterSet {
        let def = ip.root_def(name).expect("root def");
        let DefKind::Op(expr) = &ip.prog.defs[def.idx()].kind else { panic!("expected Op") };
        let ExprKind::SetFilter { bound, pred } = &*expr.kind else { panic!("expected SetFilter") };
        let base = ip.eval(&bound.set, &Env::default(), &Ctx::NONE).expect("eval base");
        FilterSet {
            ip: ip.clone(),
            vars: bound.vars.clone(),
            base,
            pred: pred.clone(),
            env: Env::default(),
            snap: Snap::of(&Ctx::NONE),
            memo: OnceLock::new(),
            seq_pred: OnceLock::new(),
            subset_pred: OnceLock::new(),
        }
    }

    #[test]
    fn paranoid_mode_bypasses_seqfilter_and_subsetfilter_fast_paths() {
        let dir = tlx_testkit::TempDir::new("lazy-paranoid");
        let path = dir.write(
            "ParanoidFilter.tla",
            &tlx_testkit::module(
                "ParanoidFilter",
                "\
EXTENDS Integers, FiniteSets, Sequences
SeqF == {s \\in [1..3 -> 1..4] : s[1] + s[2] = 4 /\\ s[2] =< s[3]}
SubF == {E \\in SUBSET (1..5) : (\\A x \\in E : x > 1) /\\ Cardinality(E) = 2}
UnionSeqF == {s \\in UNION {[1..k -> 1..3] : k \\in 1..2} : \\A i \\in 1..Len(s) : s[i] >= 2}
UnionSubF == {E \\in UNION {SUBSET (1..4)} : 2 \\in E /\\ Cardinality(E) =< 2}
",
            ),
        );
        let load = |paranoid: bool| -> Arc<Interp> {
            let prog = tlx_sema::Program::load(&path, &[]).expect("load");
            let mut ip = Interp::new(prog, Default::default()).expect("interp");
            Arc::get_mut(&mut ip).expect("unique Interp").paranoid = paranoid;
            ip
        };
        let ip_fast = load(false);
        let ip_paranoid = load(true);

        for (name, expect_seq, expect_sub) in
            [("SeqF", true, false), ("SubF", false, true), ("UnionSeqF", true, false), ("UnionSubF", false, true)]
        {
            let fast = build_filter_set(&ip_fast, name);
            let para = build_filter_set(&ip_paranoid, name);

            let fast_elems = fast.enumerate().expect("fast enum").expect("finite");
            let para_elems = para.enumerate().expect("paranoid enum").expect("finite");

            assert_eq!(fast_elems, para_elems, "{name}: fast and paranoid results must match element-for-element");
            if expect_seq {
                assert!(fast.seq_pred.get().and_then(|o| o.as_ref()).is_some(), "{name}: non-paranoid FilterSet must install SeqPred");
            }
            if expect_sub {
                assert!(
                    fast.subset_pred.get().and_then(|o| o.as_ref()).is_some(),
                    "{name}: non-paranoid FilterSet must install SubsetPred"
                );
            }
            assert!(para.seq_pred.get().is_none(), "{name}: paranoid FilterSet must bypass SeqPred");
            assert!(para.subset_pred.get().is_none(), "{name}: paranoid FilterSet must bypass SubsetPred");
        }
    }

    #[test]
    fn filtered_union_preserves_subset_pruning_candidate_count() {
        let dir = tlx_testkit::TempDir::new("lazy-union-subset-prune");
        let path = dir.write(
            "UnionSubsetPrune.tla",
            &tlx_testkit::module(
                "UnionSubsetPrune",
                "\
EXTENDS Naturals, FiniteSets
Exact20 == {s \\in SUBSET (1..20) : Cardinality(s) = 20}
AtLeast19 == {s \\in SUBSET (1..20) : Cardinality(s) >= 19}
UnionSub20 == {s \\in UNION {SUBSET (1..5), SUBSET (1..20)} : Cardinality(s) = 20}
",
            ),
        );
        let prog = tlx_sema::Program::load(&path, &[]).expect("load");
        let ip = Interp::new(prog, Default::default()).expect("interp");

        // Exact20: 1 surviving subset out of 2^20; after pop_first_prepared,
        // the constrained base has 0 remaining candidates.
        let exact = build_filter_set(&ip, "Exact20");
        let mut base = exact.prepare_enumerable(&Value::empty_set()).unwrap().expect("prepared base");
        let first = exact.pop_first_prepared(&mut base).unwrap().expect("incremental").expect("first element");
        assert_eq!(ops::cardinality(&first).unwrap(), 20);
        assert_eq!(exact.diagnostic_routes(), &["subsetfilter"]);
        let mut raw_remaining = 0usize;
        base.for_each(&mut |_| {
            raw_remaining += 1;
            Ok(true)
        })
        .unwrap();
        assert_eq!(raw_remaining, 0, "Exact20 continuation must visit 0 raw candidates");

        // AtLeast19: 21 surviving subsets out of 2^20; after popping 1, the
        // constrained base must emit exactly 20 raw remaining candidates.
        let ge19 = build_filter_set(&ip, "AtLeast19");
        let mut base = ge19.prepare_enumerable(&Value::empty_set()).unwrap().expect("prepared base");
        let first = ge19.pop_first_prepared(&mut base).unwrap().expect("incremental").expect("first element");
        assert_eq!(ops::cardinality(&first).unwrap(), 19);
        assert!(base.in_constrained_subset());
        let mut raw_remaining = 0usize;
        base.for_each(&mut |_| {
            raw_remaining += 1;
            Ok(true)
        })
        .unwrap();
        assert_eq!(raw_remaining, 20, "AtLeast19 continuation must visit exactly 20 raw candidates");
        let mut kept_remaining = 0usize;
        ge19.for_each_prepared(&base, &mut |_| {
            kept_remaining += 1;
            Ok(true)
        })
        .unwrap();
        assert_eq!(kept_remaining, 20);

        // UnionSub20: skips SUBSET (1..5) as empty without raw iteration and
        // narrows SUBSET (1..20) to its single 20-element subset.
        let union_sub = build_filter_set(&ip, "UnionSub20");
        let mut base = union_sub.prepare_enumerable(&Value::empty_set()).unwrap().expect("prepared base");
        let first = union_sub.pop_first_prepared(&mut base).unwrap().expect("incremental").expect("first element");
        assert_eq!(ops::cardinality(&first).unwrap(), 20);
        let mut raw_remaining = 0usize;
        base.for_each(&mut |_| {
            raw_remaining += 1;
            Ok(true)
        })
        .unwrap();
        assert_eq!(raw_remaining, 0, "UnionSub20 continuation must visit 0 raw candidates");

        // Composite pure alphabet (`UNION {0..1, 1..2}`) over length-16
        // sequences must still install and execute `SeqPred`.
        let seq_path = dir.write(
            "UnionAlphabetSeq.tla",
            &tlx_testkit::module(
                "UnionAlphabetSeq",
                "\
EXTENDS Naturals, Sequences
AlphabetSet == UNION {0..1, 1..2}
EmptySeqs == {t \\in [1..16 -> AlphabetSet] : t[1] = 9}
",
            ),
        );
        let seq_ip = Interp::new(tlx_sema::Program::load(&seq_path, &[]).expect("load"), Default::default()).expect("interp");
        let seq_filter = build_filter_set(&seq_ip, "EmptySeqs");
        assert!(seq_filter.enumerate().unwrap().expect("finite").is_empty());
        assert_eq!(seq_filter.diagnostic_routes(), &["seqfilter"]);
    }
}

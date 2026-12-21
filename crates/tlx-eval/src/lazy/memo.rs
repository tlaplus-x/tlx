//! Memoization tables and `cache_mem` Stage 1 shrink registry for lazy
//! functions ([`super::LambdaFcn`], [`super::RecursiveFcn`]) and filtered lazy
//! sets ([`super::filter_set::FilterSet`]).

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock, Weak};

use tlx_base::hash::FxMap;
use tlx_sema::hir::Expr;
use tlx_value::Value;

use crate::env::Env;
use crate::eval::Snap;
use crate::interp::Interp;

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
pub(super) const MAX_MEMO_KEY_INTERVAL: u64 = 65_536;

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
pub(super) struct MemoKey(pub(super) Value);

impl std::borrow::Borrow<Value> for MemoKey {
    fn borrow(&self) -> &Value {
        &self.0
    }
}

#[derive(Default)]
pub(super) struct LazyMemoTables {
    strict: FxMap<MemoKey, tlx_value::Result<Value>>,
    lazy: FxMap<MemoKey, tlx_value::Result<Value>>,
    /// FIFO insertion order `(keep_lazy, arg)` for bounded eviction across
    /// both modes combined (`strict.len() + lazy.len() <= cap`).
    pub(super) order: VecDeque<(bool, MemoKey)>,
}

impl LazyMemoTables {
    pub(super) fn get(&self, arg: &Value, keep_lazy: bool) -> Option<tlx_value::Result<Value>> {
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
    pub(super) fn insert(&mut self, arg: MemoKey, keep_lazy: bool, value: tlx_value::Result<Value>, cap: Option<usize>) -> bool {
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

    pub(super) fn remove(&mut self, arg: &MemoKey, keep_lazy: bool) {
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
    pub(super) fn mode_len(&self, keep_lazy: bool) -> usize {
        if keep_lazy {
            self.lazy.len()
        } else {
            self.strict.len()
        }
    }

    #[cfg(test)]
    pub(super) fn total_capacity(&self) -> usize {
        self.strict.capacity() + self.lazy.capacity() + self.order.capacity()
    }
}

/// Epoch-tagged, `cache_mem`-shrinkable memo slot for a
/// [`super::filter_set::FilterSet`]'s materialized elements (`CODE-15`).
#[derive(Default)]
pub(super) struct FilterMemoSlot(Mutex<Option<(u64, Arc<[Value]>)>>);

impl FilterMemoSlot {
    pub(super) fn get(&self, cur_epoch: u64) -> Option<Arc<[Value]>> {
        let mut guard = self.0.lock().unwrap_or_else(|e| e.into_inner());
        match guard.as_ref() {
            Some((epoch, vals)) if *epoch == cur_epoch => Some(Arc::clone(vals)),
            Some(_) => {
                *guard = None;
                None
            }
            None => None,
        }
    }

    pub(super) fn set(&self, epoch: u64, vals: Arc<[Value]>) {
        *self.0.lock().unwrap_or_else(|e| e.into_inner()) = Some((epoch, vals));
    }

    pub(super) fn clear(&self) -> bool {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).take().is_some()
    }

    #[cfg(test)]
    pub(super) fn is_populated(&self) -> bool {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).is_some()
    }
}

#[derive(Default)]
struct RegistryEntries {
    tables: Vec<Weak<Mutex<LazyMemoTables>>>,
    filters: Vec<Weak<FilterMemoSlot>>,
}

/// Shared registry of recomputable [`LazyMemo`] tables and [`FilterMemoSlot`]s
/// owned by [`Interp`], registered once with
/// [`tlx_runtime::cache_mem::register_shrinker`] so Stage 1 memory pressure
/// synchronously drops pure memo tables, `keep_lazy` tables, and `FilterSet`
/// element caches (and their backing allocations) without leaking global
/// shrinker handles or retaining strong references (`CODE-15`).
#[derive(Default)]
pub(crate) struct LazyMemoRegistry(Mutex<RegistryEntries>);

impl LazyMemoRegistry {
    fn register(&self, tables: &Arc<Mutex<LazyMemoTables>>) {
        let mut reg = self.0.lock().unwrap_or_else(|e| e.into_inner());
        if reg.tables.len() == reg.tables.capacity() {
            reg.tables.retain(|w| w.strong_count() > 0);
        }
        reg.tables.push(Arc::downgrade(tables));
    }

    pub(super) fn register_filter(&self, slot: &Arc<FilterMemoSlot>) {
        let mut reg = self.0.lock().unwrap_or_else(|e| e.into_inner());
        if reg.filters.len() == reg.filters.capacity() {
            reg.filters.retain(|w| w.strong_count() > 0);
        }
        reg.filters.push(Arc::downgrade(slot));
    }
}

impl tlx_runtime::cache_mem::Shrinker for LazyMemoRegistry {
    fn shrink(&self) -> bool {
        let (live_tables, live_filters) = {
            let mut reg = self.0.lock().unwrap_or_else(|e| e.into_inner());
            let mut live_tables = Vec::with_capacity(reg.tables.len());
            reg.tables.retain(|w| match w.upgrade() {
                Some(t) => {
                    live_tables.push(t);
                    true
                }
                None => false,
            });
            if reg.tables.is_empty() && reg.tables.capacity() > 0 {
                reg.tables = Vec::new();
            }
            let mut live_filters = Vec::with_capacity(reg.filters.len());
            reg.filters.retain(|w| match w.upgrade() {
                Some(f) => {
                    live_filters.push(f);
                    true
                }
                None => false,
            });
            if reg.filters.is_empty() && reg.filters.capacity() > 0 {
                reg.filters = Vec::new();
            }
            (live_tables, live_filters)
        };
        let mut shrank = false;
        for tables in live_tables {
            shrank |= tables.lock().unwrap_or_else(|e| e.into_inner()).clear();
        }
        for filter in live_filters {
            shrank |= filter.clear();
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
pub(super) struct LazyMemo {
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
    pub(super) fn new() -> Self {
        Self {
            pure: OnceLock::new(),
            effectful: OnceLock::new(),
            rollback_sensitive: OnceLock::new(),
            recomputable: OnceLock::new(),
            no_lazy_callables: AtomicBool::new(false),
        }
    }

    pub(super) fn forbid_lazy_callables(&self) {
        self.no_lazy_callables.store(true, Ordering::Release);
    }

    fn allows_entry(&self, arg: &Value, res: &tlx_value::Result<Value>) -> bool {
        if !self.no_lazy_callables.load(Ordering::Acquire) {
            return true;
        }
        !arg.has_lazy_callable() && res.as_ref().map_or(true, |v| !v.has_lazy_callable())
    }

    pub(super) fn sensitive(&self, ip: &Interp, body: &Expr, env: &Env) -> bool {
        *self.rollback_sensitive.get_or_init(|| !ip.is_constant_in(body, env))
    }

    pub(super) fn is_recomputable(&self, ip: &Interp, body: &Expr, env: &Env, snap: &Snap) -> bool {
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

    pub(super) fn get(&self, arg: &Value, keep_lazy: bool) -> tlx_value::Result<Option<tlx_value::Result<Value>>> {
        if self.pure.get().is_none() && self.effectful.get().is_none() {
            return Ok(None);
        }
        let Some(key) = prepare_memo_key(arg, self.effectful.get().is_none())? else {
            return Ok(None);
        };
        Ok(self.get_in_tables(key.as_ref(), keep_lazy))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn insert(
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
    pub(super) fn mode_len(&self, keep_lazy: bool) -> usize {
        let p = self.pure.get().map_or(0, |t| t.lock().unwrap_or_else(|e| e.into_inner()).mode_len(keep_lazy));
        let e = self.effectful.get().map_or(0, |t| t.lock().unwrap_or_else(|e| e.into_inner()).mode_len(keep_lazy));
        p + e
    }

    #[cfg(test)]
    pub(super) fn pure_capacity(&self) -> usize {
        self.pure.get().map_or(0, |t| t.lock().unwrap_or_else(|e| e.into_inner()).total_capacity())
    }

    #[cfg(test)]
    pub(super) fn pure_order_len(&self) -> usize {
        self.pure.get().map_or(0, |t| t.lock().unwrap_or_else(|e| e.into_inner()).order.len())
    }
}

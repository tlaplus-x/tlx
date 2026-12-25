//! The state of a run of an `Interp` (as opposed to the program and its
//! analysis): what `TLCGet` reports about the run, the `TLCSet` registers,
//! the exit request, the side effects across restarts, and the statistics
//! of the last search, together with the `Interp` methods that read and
//! maintain them. (The generators of Randomization and the counts of
//! composed and rejected states, which the enumeration updates, are still
//! fields of `Interp`; the thread-local register and output captures those
//! methods use are declared in the parent module.)

use std::cell::Cell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, Weak};
use std::thread::ThreadId;

use tlx_base::hash::FxMap;
use tlx_sema::hir::{Expr, ExprKind, Span};
use tlx_value::Value;

use crate::env::Env;
use crate::error::{EResult, EvalError};
use crate::eval::Ctx;

use super::effects::Registers;
use super::{
    effects, read_registers, write_registers, HoldMark, Interp, RunStats, SavedRegisters, SimConfig, SpecInfo, DRY, HELD, HOLDING,
    REGISTERS, SPLIT_PROBE, SPLIT_PROBE_ABORTED, SPLIT_PROBE_ACTIVE, SPLIT_PROBE_INACTIVE,
};

/// Snapshots the current thread's registers (and any worker copies it may
/// update), restoring them on drop unless [`Self::commit`] is called.
/// Does not touch `run.exit` so concurrent `without_effects` workers cannot
/// erase another worker's `TLCSet("exit", TRUE)` (`request_exit` suppresses
/// dry writes directly).
struct RegSnapshot<'a> {
    interp: &'a Interp,
    registers: Registers,
    worker_copies: Vec<(usize, Registers)>,
    committed: bool,
}

impl<'a> RegSnapshot<'a> {
    fn new(interp: &'a Interp) -> Self {
        let me = std::thread::current().id();
        let registers = interp.with_registers(|regs, _| regs.clone());
        let worker_copies = interp.copies_of_registers(me == interp.run.main_thread, me);
        Self { interp, registers, worker_copies, committed: false }
    }

    fn commit(&mut self) {
        self.committed = true;
    }
}

impl Drop for RegSnapshot<'_> {
    fn drop(&mut self) {
        if self.committed {
            return;
        }
        self.interp.with_registers(|regs, _| *regs = std::mem::take(&mut self.registers));
        let mut all = self.interp.run.worker_regs.lock().unwrap();
        for (w, regs) in self.worker_copies.drain(..) {
            if let Some(Some((_, r))) = all.get_mut(w) {
                *r = regs;
            }
        }
    }
}

/// Serial-only rollback guard for `run.exit` during startup `try_split_eval`
/// (before any search workers exist). Restores the prior flag unless committed.
struct ExitRollbackGuard<'a> {
    interp: &'a Interp,
    was_exit: bool,
    committed: bool,
}

impl<'a> ExitRollbackGuard<'a> {
    fn new(interp: &'a Interp) -> Self {
        Self { interp, was_exit: interp.run.exit.load(Ordering::Relaxed), committed: false }
    }

    fn commit(&mut self) {
        self.committed = true;
    }
}

impl Drop for ExitRollbackGuard<'_> {
    fn drop(&mut self) {
        if !self.committed {
            self.interp.run.exit.store(self.was_exit, Ordering::Relaxed);
        }
    }
}

/// RAII scope marking speculative action splitting (`try_split_eval`) so
/// irreversible external effects (`with_file_write`, `run_command`) refuse
/// execution cleanly and restore on exit or panic unwinding.
struct SplitProbeGuard(u8);

impl SplitProbeGuard {
    #[inline]
    fn enter() -> Self {
        let prev = SPLIT_PROBE.get();
        if prev == SPLIT_PROBE_INACTIVE {
            SPLIT_PROBE.set(SPLIT_PROBE_ACTIVE);
        }
        Self(prev)
    }
}

impl Drop for SplitProbeGuard {
    #[inline]
    fn drop(&mut self) {
        SPLIT_PROBE.set(self.0);
    }
}

/// RAII guard restoring `RunState::suppress_print` to its prior value on exit
/// or panic unwinding (`CODE-12`).
struct PrintSuppressGuard<'a> {
    interp: &'a Interp,
    prev: bool,
}

impl<'a> PrintSuppressGuard<'a> {
    #[inline]
    fn enter(interp: &'a Interp, suppressed: bool) -> Self {
        let prev = interp.run.suppress_print.swap(suppressed, Ordering::Relaxed);
        Self { interp, prev }
    }
}

impl Drop for PrintSuppressGuard<'_> {
    #[inline]
    fn drop(&mut self) {
        self.interp.run.suppress_print.store(self.prev, Ordering::Relaxed);
    }
}

/// Maximum cached `(closure_key, value)` entries per `TLCCache` site under
/// normal operation, halved per Stage 1 memory-pressure shrink step down to
/// [`MIN_TLC_CACHE_ENTRIES`].
const MAX_TLC_CACHE_ENTRIES: usize = 1 << 16;
const MIN_TLC_CACHE_ENTRIES: usize = 1 << 10;
/// Maximum fallback entries for non-hash-key-ready closure values per site.
const MAX_TLC_CACHE_FALLBACK: usize = 64;
/// Maximum `Value::Interval` span accepted directly as an infallible hash key.
const MAX_TLC_CACHE_KEY_INTERVAL: u64 = 65_536;

#[inline]
fn max_tlc_cache_entries() -> usize {
    let shift = tlx_runtime::cache_mem::shrink_shift().min(usize::BITS - 1);
    (MAX_TLC_CACHE_ENTRIES >> shift).max(MIN_TLC_CACHE_ENTRIES)
}

#[derive(Default)]
struct TlcSiteBucket {
    map: FxMap<Value, Value>,
    order: VecDeque<Value>,
    fallback: VecDeque<(Value, Value)>,
}

impl TlcSiteBucket {
    fn is_empty(&self) -> bool {
        self.map.is_empty() && self.fallback.is_empty()
    }

    fn insert(&mut self, key: Value, hash_ready: bool, value: Value, cap: Option<usize>) {
        if hash_ready {
            if let Some(cap) = cap {
                if !self.map.contains_key(&key) {
                    if cap == 0 {
                        return;
                    }
                    while self.map.len() >= cap {
                        let Some(old) = self.order.pop_front() else {
                            break;
                        };
                        self.map.remove(&old);
                    }
                    self.order.push_back(key.clone());
                }
            }
            self.map.insert(key, value);
        } else {
            if let Some(cap) = cap {
                let fb_cap = cap.min(MAX_TLC_CACHE_FALLBACK);
                if fb_cap == 0 {
                    return;
                }
                while self.fallback.len() >= fb_cap {
                    self.fallback.pop_front();
                }
            }
            self.fallback.push_back((key, value));
        }
    }

    fn clear(&mut self) -> bool {
        let had = !self.map.is_empty() || !self.fallback.is_empty();
        if had || self.map.capacity() > 0 {
            self.map = FxMap::default();
        }
        if had || self.order.capacity() > 0 {
            self.order = VecDeque::new();
        }
        if had || self.fallback.capacity() > 0 {
            self.fallback = VecDeque::new();
        }
        had
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.map.len() + self.fallback.len()
    }

    #[cfg(test)]
    fn capacity(&self) -> usize {
        self.map.capacity() + self.order.capacity() + self.fallback.capacity()
    }
}

struct TlcCacheSite {
    kind: Weak<ExprKind>,
    constant: bool,
    /// Recomputable entries (effect-free and proven determined by `closure`):
    /// FIFO-bounded and cleared synchronously on `cache_mem::shrink()` or
    /// `cache_mem::epoch()` advances.
    pure: TlcSiteBucket,
    /// Non-recomputable entries (effectful or not proven determined by
    /// `closure`, e.g. `Pure(k) == TLCCache(k, 0)`): never evicted or shrunk
    /// so equal closures always reuse the first result (`TLCExt.tla`).
    pinned: TlcSiteBucket,
}

impl TlcCacheSite {
    fn new(kind: &Arc<ExprKind>, constant: bool) -> Self {
        Self { kind: Arc::downgrade(kind), constant, pure: TlcSiteBucket::default(), pinned: TlcSiteBucket::default() }
    }

    fn matches(&self, kind: &Arc<ExprKind>) -> bool {
        self.kind.upgrade().is_some_and(|live| Arc::ptr_eq(&live, kind))
    }
}

struct TlcCacheState {
    sites: FxMap<(usize, Span), TlcCacheSite>,
    epoch: u64,
}

impl Default for TlcCacheState {
    fn default() -> Self {
        Self { sites: FxMap::default(), epoch: tlx_runtime::cache_mem::epoch() }
    }
}

/// Shared `TLCCache(expr, closure)` cache owned by [`Interp`].
///
/// Keyed by `(Arc::as_ptr(&expr.kind) as usize, expr.span)`: `Interp::prog`
/// owns every program `ExprKind` for `Interp`'s entire lifetime, so distinct
/// parameterized `INSTANCE` expansions of the same source `Span` receive
/// distinct addresses and never collide. Each site also stores a
/// `Weak<ExprKind>` to reject address reuse for transient expressions outside
/// `Interp::prog` (`CODE-11`).
///
/// Hash-key-ready closure values use O(1) `FxMap` lookup without ever forcing
/// lazy closure bodies; non-hash-key-ready closures compare via `eq_tlc`
/// outside the cache lock on a cloned snapshot (doing zero comparisons on an
/// empty site). Registered with `tlx_runtime::cache_mem` so Stage 1 memory
/// pressure clears recomputable entries synchronously and on
/// `cache_mem::epoch()` advances while preserving non-recomputable entries
/// without eviction (`CODE-09`, `CODE-15`).
#[derive(Default)]
pub(crate) struct TlcCache(Mutex<TlcCacheState>);

impl TlcCache {
    #[inline]
    fn is_hash_key_ready(key: &Value) -> bool {
        key.is_hash_key_ready(Some(MAX_TLC_CACHE_KEY_INTERVAL))
    }

    fn clear_recomputable(state: &mut TlcCacheState) -> bool {
        let mut shrank = false;
        state.sites.retain(|_, site| {
            shrank |= site.pure.clear();
            site.kind.strong_count() > 0
        });
        if state.sites.is_empty() && state.sites.capacity() > 0 {
            state.sites = FxMap::default();
        }
        shrank
    }

    fn poll_epoch(state: &mut TlcCacheState) {
        let cur = tlx_runtime::cache_mem::epoch();
        if state.epoch != cur {
            Self::clear_recomputable(state);
            state.epoch = cur;
        }
    }

    pub(crate) fn is_constant(&self, expr: &Expr, compute_constant: impl FnOnce() -> bool) -> bool {
        let site_key = (Arc::as_ptr(&expr.kind) as usize, expr.span);
        let mut state = self.0.lock().unwrap_or_else(|e| e.into_inner());
        Self::poll_epoch(&mut state);
        if let Some(site) = state.sites.get(&site_key) {
            if site.matches(&expr.kind) {
                return site.constant;
            }
        }
        let constant = compute_constant();
        state.sites.insert(site_key, TlcCacheSite::new(&expr.kind, constant));
        constant
    }

    pub(crate) fn lookup(&self, expr: &Expr, key: &Value) -> EResult<Option<Value>> {
        let site_key = (Arc::as_ptr(&expr.kind) as usize, expr.span);
        let hash_ready = Self::is_hash_key_ready(key);
        let candidates: Vec<(Value, Value)> = {
            let mut state = self.0.lock().unwrap_or_else(|e| e.into_inner());
            Self::poll_epoch(&mut state);
            let Some(site) = state.sites.get(&site_key).filter(|s| s.matches(&expr.kind)) else {
                return Ok(None);
            };
            if hash_ready {
                if let Some(v) = site.pure.map.get(key) {
                    return Ok(Some(v.clone()));
                }
                if let Some(v) = site.pinned.map.get(key) {
                    return Ok(Some(v.clone()));
                }
                if site.pure.fallback.is_empty() && site.pinned.fallback.is_empty() {
                    return Ok(None);
                }
                site.pure.fallback.iter().chain(site.pinned.fallback.iter()).cloned().collect()
            } else {
                if site.pure.is_empty() && site.pinned.is_empty() {
                    return Ok(None);
                }
                site.pure
                    .fallback
                    .iter()
                    .chain(site.pinned.fallback.iter())
                    .cloned()
                    .chain(site.pure.map.iter().map(|(k, v)| (k.clone(), v.clone())))
                    .chain(site.pinned.map.iter().map(|(k, v)| (k.clone(), v.clone())))
                    .collect()
            }
        };
        // Compare outside the lock so lazy closures that re-enter `TLCCache`
        // cannot deadlock and empty sites never force lazy closure values.
        for (k, v) in candidates {
            if tlx_value::order::eq_tlc(&k, key)? {
                return Ok(Some(v));
            }
        }
        Ok(None)
    }

    pub(crate) fn insert(&self, expr: &Expr, key: Value, value: Value, recomputable: bool) {
        let site_key = (Arc::as_ptr(&expr.kind) as usize, expr.span);
        let hash_ready = Self::is_hash_key_ready(&key);
        let mut state = self.0.lock().unwrap_or_else(|e| e.into_inner());
        Self::poll_epoch(&mut state);
        let site = state.sites.entry(site_key).or_insert_with(|| TlcCacheSite::new(&expr.kind, true));
        if !site.matches(&expr.kind) {
            *site = TlcCacheSite::new(&expr.kind, true);
        }
        if recomputable {
            site.pure.insert(key, hash_ready, value, Some(max_tlc_cache_entries()));
        } else {
            site.pinned.insert(key, hash_ready, value, None);
        }
    }

    #[cfg(test)]
    pub(super) fn pure_entry_count(&self) -> usize {
        let state = self.0.lock().unwrap_or_else(|e| e.into_inner());
        state.sites.values().map(|s| s.pure.len()).sum()
    }

    #[cfg(test)]
    pub(super) fn pure_capacity(&self) -> usize {
        let state = self.0.lock().unwrap_or_else(|e| e.into_inner());
        state.sites.values().map(|s| s.pure.capacity()).sum()
    }

    #[cfg(test)]
    pub(super) fn pinned_entry_count(&self) -> usize {
        let state = self.0.lock().unwrap_or_else(|e| e.into_inner());
        state.sites.values().map(|s| s.pinned.len()).sum()
    }
}

impl tlx_runtime::cache_mem::Shrinker for TlcCache {
    fn shrink(&self) -> bool {
        let mut state = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let shrank = Self::clear_recomputable(&mut state);
        state.epoch = tlx_runtime::cache_mem::epoch();
        shrank
    }
}

/// Temporary observational evaluation, including the shared register copies
/// this thread may update. No register lock is held while evaluating.
pub(super) struct DryEval<'a> {
    _regs: RegSnapshot<'a>,
    was_dry: bool,
}

/// Marks evaluations on this thread as the observational reference of the
/// paranoid cross-check: the executable existential-guard optimizations are
/// disabled so the comparison is against plain element/subset enumeration
/// (both preserve multiplicity, so duplicate policy is unchanged).
struct ReferenceEval(bool);

impl ReferenceEval {
    fn new() -> Self {
        ReferenceEval(super::REFERENCE.replace(true))
    }
}

impl Drop for ReferenceEval {
    fn drop(&mut self) {
        super::REFERENCE.set(self.0);
    }
}

impl<'a> DryEval<'a> {
    pub(super) fn new(interp: &'a Interp) -> Self {
        Self { _regs: RegSnapshot::new(interp), was_dry: DRY.replace(true) }
    }
}

impl Drop for DryEval<'_> {
    fn drop(&mut self) {
        DRY.set(self.was_dry);
    }
}

/// Charge `cost` deterministic steps against the active evaluation-step budget
/// on this thread, or return `Ok(())` immediately when unbudgeted.
#[inline]
pub(crate) fn charge_eval_fuel(cost: u64) -> EResult<()> {
    tlx_value::fuel::charge(cost).map_err(|_| EvalError::fuel_exhausted())
}

/// Decrement the active deterministic evaluation-step fuel budget on this
/// thread, or return `Ok(())` immediately when unbudgeted.
#[inline]
pub(crate) fn tick_eval_fuel() -> EResult<()> {
    tlx_value::fuel::tick().map_err(|_| EvalError::fuel_exhausted())
}

/// Whether a deterministic evaluation-step budget is active on this thread.
#[inline]
pub(crate) fn eval_fuel_active() -> bool {
    tlx_value::fuel::is_active()
}

/// Whether the active deterministic evaluation-step budget on this thread has
/// been exhausted.
#[inline]
pub(crate) fn eval_fuel_exhausted() -> bool {
    tlx_value::fuel::is_exhausted()
}

/// Remaining steps in the active evaluation-step budget (`None` if unlimited).
#[inline]
pub(crate) fn eval_fuel_remaining() -> Option<u64> {
    tlx_value::fuel::remaining()
}

/// Whether this thread is currently inside `Interp::without_effects`.
#[inline]
pub(crate) fn is_dry_eval() -> bool {
    DRY.get()
}

/// Whether the active speculative action-splitting probe on this thread
/// aborted after encountering an irreversible external side effect.
#[inline]
pub(crate) fn split_probe_aborted() -> bool {
    SPLIT_PROBE.get() == SPLIT_PROBE_ABORTED
}

pub(super) struct RunState {
    /// `TLCSet("exit", TRUE)` was evaluated.
    pub(super) exit: AtomicBool,
    /// Print/PrintT evaluate to their TLC values but do not print (the
    /// compiled tier's pre-run; the search prints the same lines).
    pub(super) suppress_print: AtomicBool,
    /// Run configuration reported by `TLCGet("config")`.
    pub(super) workers: AtomicUsize,
    pub(super) check_deadlock: AtomicBool,
    /// The simulation (`-simulate` / `-generate`), if the run is one rather
    /// than a breadth-first search.
    pub(super) simulation: OnceLock<SimConfig>,
    /// Start of the simulation (`TLCGet("duration")` during it).
    pub(super) sim_start: OnceLock<std::time::Instant>,
    /// TLCGet/TLCSet registers as set from the main thread (ASSUME, Init);
    /// each worker thread starts from a copy (TLC: `setAllValues`).
    pub(super) main_registers: Mutex<Registers>,
    pub(super) main_thread: ThreadId,
    /// Per worker of the last search or simulation that used the registers
    /// (by `tlx_runtime::live::current_worker`), its thread and a copy of
    /// its registers: what the main thread reads once workers have run
    /// (TLC: `getValue(0, i)`, e.g. in POSTCONDITION), and what
    /// `TLCGet("all")` reports for every worker. Cleared when the workers
    /// of a run are replaced (`new_workers`).
    pub(super) worker_regs: Mutex<Vec<Option<(ThreadId, Registers)>>>,
    /// Side effects across the restarts of a compiled-tier run.
    pub(super) effects: effects::Effects,
    /// `TLCGet("stats")`: after model checking (for POSTCONDITION), or
    /// during a simulation.
    pub(super) final_stats: Mutex<Option<Value>>,
    /// `TLCGet("stats")` in a simulation (TLC's record differs).
    pub(super) final_sim_stats: Mutex<Option<Value>>,
    /// Lightweight inputs for lazy `SpecInfo` construction (no strong
    /// `Arc<Interp>` references, `CODE-11`).
    pub(super) spec_info_inputs: OnceLock<crate::model::spec_info::SpecInfoInputs>,
    /// `TLCGet("spec")` and the records of `TLCGet("action")`, built on demand.
    pub(super) spec_info: OnceLock<SpecInfo>,
}

impl RunState {
    pub(super) fn new() -> RunState {
        RunState {
            exit: AtomicBool::new(false),
            suppress_print: AtomicBool::new(false),
            workers: AtomicUsize::new(1),
            check_deadlock: AtomicBool::new(true),
            simulation: OnceLock::new(),
            sim_start: OnceLock::new(),
            main_registers: Mutex::new(Registers::default()),
            main_thread: std::thread::current().id(),
            worker_regs: Mutex::new(Vec::new()),
            effects: Default::default(),
            final_stats: Mutex::new(None),
            final_sim_stats: Mutex::new(None),
            spec_info_inputs: OnceLock::new(),
            spec_info: OnceLock::new(),
        }
    }
}

thread_local! {
    /// Re-entrancy guard for `Interp::spec_info` so an action-parameter thunk
    /// that calls `TLCGet("spec")` / `TLCGet("action")` returns `None` instead
    /// of deadlocking `OnceLock::get_or_init`.
    static BUILDING_SPEC_INFO: Cell<bool> = const { Cell::new(false) };
}

struct SpecInfoBuildGuard;

impl SpecInfoBuildGuard {
    fn enter() -> Self {
        BUILDING_SPEC_INFO.set(true);
        Self
    }
}

impl Drop for SpecInfoBuildGuard {
    fn drop(&mut self) {
        BUILDING_SPEC_INFO.set(false);
    }
}

impl Interp {
    // --- run configuration and TLCGet/TLCSet state ---

    /// The interpreter's unique id (key of per-thread caches).
    pub fn uid(&self) -> u64 {
        self.uid
    }

    /// Record the run configuration (for `TLCGet("config")`).
    pub fn set_run_config(&self, workers: usize, check_deadlock: bool) {
        self.run.workers.store(workers, Ordering::Relaxed);
        self.run.check_deadlock.store(check_deadlock, Ordering::Relaxed);
    }

    /// Record the statistics of the finished run (`TLCGet("stats")`).
    pub fn set_final_stats(&self, s: RunStats) {
        *self.run.final_stats.lock().unwrap() = Some(Self::stats_record(&s));
        *self.run.final_sim_stats.lock().unwrap() = s.traces.is_some().then(|| Self::sim_stats_record(&s));
    }

    pub(crate) fn final_sim_stats(&self) -> Option<Value> {
        self.run.final_sim_stats.lock().unwrap().clone()
    }

    /// The `TLCGet("stats")` record of `s`.
    pub(crate) fn stats_record(s: &RunStats) -> Value {
        let mut fs = vec![
            ("distinct", s.distinct),
            ("generated", s.generated),
            ("queue", s.queue),
            ("diameter", s.diameter),
            ("duration", s.duration_secs),
            ("worker", 0),
            ("initial", s.initial),
        ];
        if let Some(t) = s.traces {
            fs.push(("traces", t));
        }
        Value::record(fs.iter().map(|(n, v)| (tlx_value::Sym::new(n), Value::Int(*v as i64))).collect())
    }

    /// `TLCGet("stats")` in a simulation, as TLC's `Simulator.getStatistics`
    /// (with `-Dtlc2.tool.Simulator.extendedStatistics` off: no distinct
    /// states, values or retries). TLC's `behavior` record counts the
    /// actions of the current behavior; here, as after the simulation and
    /// in the initial states, it is empty.
    pub(crate) fn sim_stats_record(s: &RunStats) -> Value {
        let int = |v: i64| Value::Int(v);
        let traces = s.traces.unwrap_or(0) as i64;
        let empty = Value::record(Vec::new());
        let sym = tlx_value::Sym::new;
        Value::record(vec![
            (sym("traces"), int(traces)),
            (sym("duration"), int(s.duration_secs as i64)),
            (sym("generated"), int(s.generated as i64)),
            (sym("behavior"), Value::record(vec![(sym("id"), int(traces)), (sym("actions"), empty.clone())])),
            (sym("worker"), int(0)),
            (sym("distinct"), int(-1)),
            (sym("distinctvalues"), int(-1)),
            (sym("retries"), int(-1)),
            (sym("actions"), empty),
            (sym("levelmean"), int(s.level_mean as i64)),
            (sym("levelvariance"), int(s.level_variance)),
        ])
    }

    pub(crate) fn final_stats(&self) -> Option<Value> {
        self.run.final_stats.lock().unwrap().clone()
    }

    /// Record the lightweight inputs needed to materialize `TLCGet("spec")`
    /// and `TLCGet("action")` on demand.
    pub(crate) fn set_spec_info_inputs(&self, inputs: crate::model::spec_info::SpecInfoInputs) {
        let _ = self.run.spec_info_inputs.set(inputs);
    }

    /// Whether the spec applies `TLCExt!Trace` (the search then keeps the
    /// paths to the states, `tlx_runtime::Model::uses_trace`).
    pub fn uses_trace(&self) -> bool {
        self.uses_trace
    }

    pub(crate) fn spec_info(self: &Arc<Self>) -> Option<&SpecInfo> {
        if let Some(info) = self.run.spec_info.get() {
            return Some(info);
        }
        let inputs = self.run.spec_info_inputs.get()?;
        if BUILDING_SPEC_INFO.get() {
            return None;
        }
        Some(self.run.spec_info.get_or_init(|| {
            let _guard = SpecInfoBuildGuard::enter();
            crate::model::spec_info::build(self, inputs)
        }))
    }

    #[cfg(test)]
    pub(crate) fn spec_info_initialized(&self) -> bool {
        self.run.spec_info.get().is_some()
    }

    /// Record that the run is a simulation (`TLCGet("config")`).
    pub fn set_simulation(&self, config: SimConfig) {
        let _ = self.run.simulation.set(config);
        self.run.sim_start.get_or_init(std::time::Instant::now);
        self.set_final_stats(RunStats { traces: Some(0), ..Default::default() });
    }

    /// Seconds since the simulation started.
    pub(crate) fn sim_duration(&self) -> Option<u64> {
        self.run.sim_start.get().map(|t| t.elapsed().as_secs())
    }

    pub(crate) fn is_simulation(&self) -> bool {
        self.run.simulation.get().is_some()
    }

    pub(crate) fn sim_config(&self) -> Option<&SimConfig> {
        self.run.simulation.get()
    }

    pub(crate) fn run_config(&self) -> (usize, bool) {
        (self.run.workers.load(Ordering::Relaxed), self.run.check_deadlock.load(Ordering::Relaxed))
    }

    pub fn exit_requested(&self) -> bool {
        self.run.exit.load(Ordering::Relaxed)
    }

    /// Whether Print/PrintT output is suppressed (see `with_suppressed_print`).
    pub(crate) fn print_suppressed(&self) -> bool {
        self.run.suppress_print.load(Ordering::Relaxed)
    }

    /// Set whether Print/PrintT evaluate without printing their output
    /// (used by `tlx_runtime::Effects::replaying` under a scoped resume guard).
    pub fn set_suppress_print(&self, on: bool) {
        self.run.suppress_print.store(on, Ordering::Relaxed);
    }

    /// Run `f` with `Print`/`PrintT` output suppressed, restoring the previous
    /// suppression state on normal return or panic unwinding (`CODE-12`).
    pub fn with_suppressed_print<R>(&self, f: impl FnOnce() -> R) -> R {
        let _guard = PrintSuppressGuard::enter(self, true);
        f()
    }

    pub(crate) fn request_exit(&self) {
        if DRY.get() {
            return;
        }
        self.run.exit.store(true, Ordering::Relaxed);
    }

    /// Undo an exit requested by `TLCSet("exit", TRUE)`: a search that
    /// starts again requests it again where TLC does.
    pub fn undo_exit(&self) {
        self.run.exit.store(false, Ordering::Relaxed);
    }

    /// Run `f` on the registers of the current thread: the shared main-thread
    /// registers, or this worker's copy of them (made on first use); also
    /// the index of this thread among the workers of the search, if it is
    /// one.
    pub(super) fn with_registers<R>(&self, f: impl FnOnce(&mut Registers, Option<usize>) -> R) -> R {
        if std::thread::current().id() == self.run.main_thread {
            return f(&mut self.run.main_registers.lock().unwrap(), None);
        }
        let key = self.uid;
        REGISTERS.with(|r| {
            let mut r = r.borrow_mut();
            if let Some((_, regs, worker)) = r.get_mut(&key) {
                return f(regs, *worker);
            }
            // Evict any entries whose owning `Interp` has already been dropped
            // (including those dropped on another thread) before inserting so
            // long-lived worker threads never leak stale `TLCSet` values.
            r.retain(|_, (live, _, _)| live.strong_count() > 0);
            let worker = tlx_runtime::live::current_worker();
            // (A worker of a resumed search continues with its
            // registers of the interrupted one.)
            let resumed = worker.and_then(|w| self.run.effects.take_resume_registers(w));
            let regs = resumed.unwrap_or_else(|| self.run.main_registers.lock().unwrap().clone());
            // A worker of a new search (or simulation) replaces the one
            // of an earlier search, e.g. a compiled tier's pre-run.
            if let Some(w) = worker {
                let mut all = self.run.worker_regs.lock().unwrap();
                if all.len() <= w {
                    all.resize_with(w + 1, || None);
                }
                all[w] = Some((std::thread::current().id(), regs.clone()));
            }
            let entry = r.entry(key).or_insert((Arc::downgrade(&self.live_token), regs, worker));
            f(&mut entry.1, entry.2)
        })
    }

    /// The workers of the run are replaced (e.g. a restarted or resumed
    /// search): the next workers to use the registers start from the main
    /// thread's registers.
    pub fn new_workers(&self) {
        self.run.worker_regs.lock().unwrap().clear();
    }

    /// The registers of every worker of the last search (TLC's
    /// `getAllValues`/`getAllNamedRegisterValues`), for `TLCGet("all")`
    /// (`named` false: the integer registers) and `TLCGet("all:named")`:
    /// per key of worker 0's registers (as TLC), the value of each worker
    /// (a worker that did not use the registers has the main thread's).
    pub(crate) fn all_registers(self: &Arc<Self>, named: bool) -> Vec<(i64, Vec<Option<Value>>)> {
        let workers = self.run.workers.load(Ordering::Relaxed).max(1);
        let all = self.run.worker_regs.lock().unwrap();
        let main = self.run.main_registers.lock().unwrap();
        let regs = |w: usize| all.get(w).and_then(Option::as_ref).map_or(&*main, |(_, r)| r);
        let mut keys: Vec<i64> = regs(0).keys().copied().filter(|&k| (k < 0) == named).collect();
        keys.sort_unstable();
        keys.into_iter()
            .map(|k| (k, (0..workers).map(|w| regs(w).get(&k).cloned().map(|v| self.lazy_handles.reattach_value(self, v))).collect()))
            .collect()
    }

    /// Print `line` (Print/PrintT output), unless it is owed by a restarted
    /// run (see `effects`) or evaluated without effects.
    pub(crate) fn print_line(&self, line: &str) {
        // (Held back also without effects: TLX_PARANOID compares the lines
        // of a compiled run with the interpreter's.)
        if HOLDING.get() {
            HELD.with(|h| h.borrow_mut().push(line.to_string()));
            return;
        }
        if DRY.get() {
            return;
        }
        self.run.effects.print(line, tlx_runtime::live::current_worker());
    }

    /// Run `f` with the Print/PrintT output of this thread held back
    /// instead of printed; returns `f`'s result and the lines. A compiled
    /// run that may fail (and then be redone by the interpreter) prints
    /// only once it succeeds (`release_output`), so a line is not printed
    /// twice. Unwinding discards this scope's lines and restores the enclosing capture.
    pub fn hold_output<R>(f: impl FnOnce() -> R) -> (R, Vec<String>) {
        let mark = Interp::hold_begin();
        let r = f();
        (r, Interp::hold_end(mark))
    }

    /// `hold_output` in two steps: hold this thread's output back from now
    /// on (until `hold_end` with the mark returned). Dropping the mark instead
    /// discards this scope's lines and restores the enclosing capture.
    #[inline]
    pub fn hold_begin() -> HoldMark {
        HoldMark { was: HOLDING.replace(true), start: HELD.with(|h| h.borrow().len()) }
    }

    /// The lines held back since `hold_begin` returned `mark`.
    #[inline]
    pub fn hold_end(mark: HoldMark) -> Vec<String> {
        HELD.with(|h| {
            let mut h = h.borrow_mut();
            if h.len() == mark.start {
                Vec::new()
            } else {
                h.split_off(mark.start)
            }
        })
    }

    /// Print the lines `hold_output` held back (as Print/PrintT would have).
    pub fn release_output(&self, lines: Vec<String>) {
        for l in lines {
            self.print_line(&l);
        }
    }

    /// Write already-serialized bytes under the effect journal. Preparing
    /// a native value can evaluate nested effects and must precede this call.
    pub(crate) fn with_file_write(&self, path: &str, kind: effects::FileWrite, bytes: &[u8], op: &str) -> crate::error::EResult<()> {
        if DRY.get() {
            return Ok(());
        }
        if SPLIT_PROBE.get() != SPLIT_PROBE_INACTIVE {
            SPLIT_PROBE.set(SPLIT_PROBE_ABORTED);
            return Err(EvalError::split_side_effect_aborted());
        }
        self.run.effects.file_write(path, tlx_runtime::live::current_worker(), kind, || {
            let file = std::path::Path::new(path);
            let result = match kind {
                effects::FileWrite::Append => tlx_runtime::io::append_to(file, bytes),
                effects::FileWrite::Overwrite => tlx_runtime::io::write_creating_parents(file, bytes),
            };
            result.map_err(|e| EvalError::new(format!("{op}: cannot write {path}: {e}")))
        })
    }

    /// Intermediate states of outer action compositions count as generated.
    /// Paranoid re-evaluation is observational and must not count them twice.
    pub fn count_composed_states(&self, count: u64) {
        if count != 0 && !DRY.get() {
            self.composed_states.fetch_add(count, std::sync::atomic::Ordering::Relaxed);
        }
    }

    /// Run `f` (evaluations on this thread) without lasting side effects:
    /// Print/PrintT print nothing, managed file writers write nothing, and the
    /// registers of this thread are restored afterwards (TLX_PARANOID's
    /// interpreter evaluations, which repeat the compiled ones). IOExec
    /// still runs (neither recorded nor owed). Restoration also runs during unwinding.
    pub fn without_effects<R>(&self, f: impl FnOnce() -> R) -> R {
        let _reference = ReferenceEval::new();
        let _scope = DryEval::new(self);
        f()
    }

    /// Deterministic step budget for a single speculative action-splitting
    /// probe (`collect_split_bindings`, `split_bounds`, `expand_for_split`).
    pub const SPLIT_EVAL_FUEL: u64 = 200_000;
    /// Aggregate step budget across an action-splitting or liveness-leaf pass.
    pub const SPLIT_PASS_FUEL: u64 = 1_000_000;
    /// Deterministic step budget for a single speculative constant-folding or
    /// static-analysis probe (`const_value_at`, `static_hints`, `autosym`,
    /// `const_oracle`, `closure::expr`).
    pub const CONST_FOLD_EVAL_FUEL: u64 = 200_000;
    /// Aggregate step budget across a speculative static-analysis pass.
    pub const PROBE_PASS_FUEL: u64 = 1_000_000;

    /// Run `f` under a deterministic evaluation-step budget on this thread.
    /// Nested scopes cap to the remaining outer budget and charge spent steps
    /// back to the outer scope on exit or panic unwinding.
    pub fn with_eval_fuel<R>(&self, fuel: u64, f: impl FnOnce() -> R) -> R {
        tlx_value::fuel::with_fuel(fuel, f)
    }

    /// Speculatively evaluate `e` in a constant context (`Ctx::NONE`) without
    /// lasting side effects (`without_effects`), refusing irreversible external
    /// commands/file writes, and under a deterministic evaluation-step budget
    /// (`fuel`), returning `(result, fuel_used)`.
    pub(crate) fn eval_pure_with_fuel_used(self: &Arc<Self>, e: &tlx_sema::hir::Expr, env: &Env, fuel: u64) -> (EResult<Value>, u64) {
        let _probe = SplitProbeGuard::enter();
        self.without_effects(|| {
            self.with_eval_fuel(fuel, || {
                let before = tlx_value::fuel::remaining().unwrap_or(fuel);
                let res = self.eval(e, env, &Ctx::NONE);
                let used =
                    if tlx_value::fuel::is_exhausted() { before } else { before.saturating_sub(tlx_value::fuel::remaining().unwrap_or(0)) };
                (res, used)
            })
        })
    }

    /// Speculatively evaluate `e` in a constant context (`Ctx::NONE`) without
    /// lasting side effects (`without_effects`), refusing irreversible external
    /// commands/file writes, and under a deterministic evaluation-step budget
    /// (`fuel`).
    pub fn eval_pure_bounded(self: &Arc<Self>, e: &tlx_sema::hir::Expr, env: &Env, fuel: u64) -> EResult<Value> {
        self.eval_pure_with_fuel_used(e, env, fuel).0
    }

    /// Run an action-splitting probe under deterministic step fuel (`fuel`),
    /// refusing irreversible external I/O (file writes, external commands —
    /// even when already inside `without_effects`, e.g. `liveness::leaves`) and
    /// rolling back `Print`/`PrintT` output, `TLCSet` register mutations, and
    /// `TLCSet("exit", TRUE)` if the probe returns `None` or unwinds.
    pub(crate) fn try_split_eval<R>(&self, fuel: u64, f: impl FnOnce() -> Option<R>) -> Option<R> {
        if !self.program_has_effects {
            return self.with_eval_fuel(fuel, f);
        }
        let _probe = SplitProbeGuard::enter();
        if DRY.get() {
            return self.with_eval_fuel(fuel, f);
        }
        let mut regs = RegSnapshot::new(self);
        let mut exit_guard = ExitRollbackGuard::new(self);
        let (res, lines) = Interp::hold_output(|| self.with_eval_fuel(fuel, f));
        if res.is_some() {
            regs.commit();
            exit_guard.commit();
            self.release_output(lines);
        }
        res
    }

    // --- side effects across the restarts of a compiled-tier run ---

    /// Whether `effects_memo_undo` would do anything (otherwise its undo
    /// record need not be made).
    pub(crate) fn effects_memo_undo_wanted(&self) -> bool {
        DRY.get() || self.run.effects.recording()
    }

    pub(crate) fn effects_memo_undo(&self, undo: Arc<dyn Fn() + Send + Sync>) {
        if DRY.get() {
            undo();
            return;
        }
        self.run.effects.memo_undo(tlx_runtime::live::current_worker(), undo);
    }

    /// Record side effects (a restart of the run is possible) or not.
    pub fn effects_active(&self, on: bool) {
        self.run.effects.set_active(on);
    }

    /// The current thread, a worker of a search, starts expanding a level
    /// (a resumed search starts again from there).
    pub fn effects_mark(&self) {
        if let Some(w) = tlx_runtime::live::current_worker() {
            self.run.effects.mark(w, self.with_registers(|regs, _| regs.clone()));
        }
    }

    /// The current thread, a worker of a search, ends.
    pub fn effects_worker_end(&self) {
        if let Some(w) = tlx_runtime::live::current_worker() {
            self.run.effects.worker_end(w, self.with_registers(|regs, _| regs.clone()));
        }
    }

    /// The search resumes at the start of the level it was expanding:
    /// undo the effects of the workers that took part in that level
    /// (`rolled_back[w]`); the workers continue with their registers. An
    /// exit requested in that level is undone too (the level requests it
    /// again).
    pub fn effects_rollback_level(&self, rolled_back: &[bool]) -> Result<(), String> {
        self.run.effects.rollback_level(rolled_back).map_err(|e| e.to_string())?;
        self.run.exit.store(false, Ordering::Relaxed);
        Ok(())
    }

    /// The run starts over: undo its effects (its output is not repeated,
    /// its files are restored, an exit it requested is undone; the caller
    /// restores the registers).
    pub fn effects_rollback_run(&self) -> Result<(), String> {
        self.run.effects.rollback_run().map_err(|e| e.to_string())?;
        self.run.exit.store(false, Ordering::Relaxed);
        Ok(())
    }

    /// The run is over (no restart follows).
    pub fn effects_finish(&self) {
        self.run.effects.finish();
    }

    /// The compiled tier's pre-run is over: its effects are undone (as
    /// `effects_rollback_run`), the results of the programs it ran (IOExec)
    /// are kept for the search, which gets them instead of running the
    /// programs again. An exit it requested (`TLCSet("exit", TRUE)`) is
    /// undone: the search requests it where TLC does.
    pub fn effects_finish_prerun(&self) -> Result<(), String> {
        self.run.effects.finish_prerun().map_err(|e| e.to_string())?;
        self.run.exit.store(false, Ordering::Relaxed);
        Ok(())
    }

    /// Run the already prepared invocation once per uninterrupted evaluation,
    /// replaying its results across compiled-tier restarts (see `effects`).
    pub(crate) fn run_command(&self, command: crate::natives::PreparedCommand) -> crate::error::EResult<Value> {
        if SPLIT_PROBE.get() != SPLIT_PROBE_INACTIVE {
            SPLIT_PROBE.set(SPLIT_PROBE_ABORTED);
            return Err(EvalError::split_side_effect_aborted());
        }
        if DRY.get() {
            return command.run();
        }
        self.run.effects.run_command(&command, tlx_runtime::live::current_worker(), || command.run())
    }

    /// The main thread's registers (e.g. before a compiled tier's pre-run,
    /// whose evaluations may set registers).
    pub fn save_registers(&self) -> SavedRegisters {
        SavedRegisters(self.run.main_registers.lock().unwrap().clone())
    }

    /// Restore the main thread's registers saved by `save_registers`.
    pub fn restore_registers(&self, saved: &SavedRegisters) {
        *self.run.main_registers.lock().unwrap() = saved.0.clone();
    }

    /// Checkpoints: the registers of the current thread (a worker of the
    /// search), serialized (`write_registers`).
    pub fn registers_snapshot(&self) -> Result<Vec<u8>, String> {
        write_registers(&self.with_registers(|regs, _| regs.clone()))
    }

    /// Checkpoints: the main thread's registers (those a worker starts
    /// from), serialized.
    pub fn main_registers_snapshot(&self) -> Result<Vec<u8>, String> {
        write_registers(&self.run.main_registers.lock().unwrap())
    }

    /// Recovering from a checkpoint: the main thread's registers are
    /// `main` (`main_registers_snapshot`; empty: unchanged), worker `i` of
    /// the search starts from the registers `snaps[i]`
    /// (`registers_snapshot` of worker `i` of the checkpointed search;
    /// the others start from the main thread's).
    pub fn resume_registers(&self, main: &[u8], snaps: &[Vec<u8>]) -> Result<(), String> {
        let main_regs = (!main.is_empty()).then(|| read_registers(main)).transpose()?;
        let resume = snaps.iter().map(|s| (!s.is_empty()).then(|| read_registers(s)).transpose()).collect::<Result<Vec<_>, String>>()?;
        if let Some(regs) = main_regs {
            *self.run.main_registers.lock().unwrap() = regs;
        }
        self.run.effects.set_resume(resume);
        Ok(())
    }

    /// The shared copies of the registers of the workers that thread `me`
    /// may change: all if it is the main thread, else its own.
    pub(super) fn copies_of_registers(&self, main: bool, me: std::thread::ThreadId) -> Vec<(usize, Registers)> {
        let all = self.run.worker_regs.lock().unwrap();
        all.iter().enumerate().filter_map(|(w, e)| e.as_ref().filter(|(t, _)| main || *t == me).map(|(_, r)| (w, r.clone()))).collect()
    }

    pub(crate) fn get_register(self: &Arc<Self>, i: i64) -> Option<Value> {
        let v = if std::thread::current().id() == self.run.main_thread {
            if let Some(Some((_, regs))) = self.run.worker_regs.lock().unwrap().first() {
                regs.get(&i).cloned()
            } else {
                self.with_registers(|regs, _| regs.get(&i).cloned())
            }
        } else {
            self.with_registers(|regs, _| regs.get(&i).cloned())
        };
        v.map(|val| self.lazy_handles.reattach_value(self, val))
    }

    pub(crate) fn set_register(&self, i: i64, v: Value) {
        // Selectively detach only the copy stored in registers to `Weak<Interp>`
        // so `REGISTERS`, `main_registers`, and `worker_regs` never retain
        // `Interp` while unrelated external lazy values keep strong ownership
        // (`CODE-12`, `CODE-15`).
        let v = self.lazy_handles.detach_value(v);
        let main = std::thread::current().id() == self.run.main_thread;
        if main {
            // (The main thread sets the registers of all workers.)
            for (_, regs) in self.run.worker_regs.lock().unwrap().iter_mut().flatten() {
                regs.insert(i, v.clone());
            }
        }
        self.with_registers(|regs, worker| {
            if let Some(w) = worker {
                let mut all = self.run.worker_regs.lock().unwrap();
                if let Some(Some((t, copy))) = all.get_mut(w) {
                    if *t == std::thread::current().id() {
                        copy.insert(i, v.clone());
                    }
                }
            }
            regs.insert(i, v);
        })
    }
}

/// Whether this thread is running the observational reference pass (see
/// `Interp::without_effects`): executable guard optimizations are skipped.
pub(crate) fn reference_eval() -> bool {
    super::REFERENCE.get()
}

#[cfg(test)]
#[path = "run_tests.rs"]
mod run_state_tests;

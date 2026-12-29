//! Zero-regress sweep-line frontier stratification and stratum-evictable
//! fingerprint sets (Kristensen & Christensen, TACAS 2001).
//!
//! When a model supplies a certified monotonic progress measure
//! `Ψ : State -> u32` (`∀ (s, t) ∈ Next, Ψ(s) <= Ψ(t)`) and the search is an
//! exhaustive safety/deadlock run without incompatible features (liveness,
//! checkpoints, `-continue`, `-coverage`, representative ordering, observers,
//! or `TLCExt!Trace`), the explorer partitions expansion by non-decreasing
//! `Ψ`-strata:
//!
//! - Initial states are staged per stratum without inserting multiple strata
//!   into `FpSet` at once; `finalize_init_strata` deduplicates each initial
//!   stratum independently while streaming sealed segments through the store
//!   pool and running periodic `init_relieve`, keeping both live `FpSet`
//!   occupancy and resident staging bytes bounded.
//! - Intra-stratum transitions (`Ψ(t) == p_cur`) deduplicate against the
//!   active stratum's `FpSet` and expand level-synchronously through the
//!   existing `Frontier` (with compact mixed-depth `Block::Objects`).
//! - Forward cross-stratum transitions (`Ψ(t) > p_cur`) are checked for
//!   invariants and action properties immediately (logging failures on the
//!   spot for replay), filtered through a bounded worker-local exact-key
//!   `(stratum, fp)` cache (zero false positives), and staged into
//!   `StratumStaging` carrying `parent_log = task.log` without writing child
//!   `TraceLog` entries until the target stratum opens and admits the state.
//! - Deferred parent outdegree accounting is strictly bounded in RAM and
//!   spills losslessly into a single 64-partition `BlockStore` when capped or
//!   under memory pressure.
//! - Regressing transitions (`Ψ(t) < p_cur`) fail closed immediately with a
//!   `ModelError` and concrete counterexample trace.
//! - Once all levels of `p_cur` finish, the stratum barrier clears `FpSet`,
//!   rotates staging stores (with kernel FDs bounded independently of
//!   generation count by `crate::io::Spill`'s LRU FD cache), loads the minimum
//!   non-empty future stratum `p_next > p_cur` through the fresh `FpSet`, and
//!   triggers `StoreGc` (if present).

mod staging;
#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use parking_lot::Mutex;
use tlx_base::padded::Padded;

use self::staging::{PendingOutdegree, StratumStaging};
use super::frontier::{Local, Task};
use super::history::Shard;
use super::relief::init_relieve;
use super::tracelog::{log_ref, LogRef, TraceLog, NO_PARENT};
use super::worker::{SafetyHit, WorkerState};
use super::{check_init_state_exclusive, fp_set_full, Failure, Outcome, OutdegreeHist, Shared, Stats, INIT_TICK};
use crate::fpset::{encode_fp, FpSet};
use crate::io::Spill;
use crate::mem::Stage;
use crate::model::{Model, ModelError, ProgressMeasure, StateFormat};
use crate::queue::Config;
use crate::stats;

/// Fixed direct-mapped pre-filter slots (`4096 * 16 B = 64 KiB`, lazily
/// allocated on first use). Stores exact `(stratum, norm_fp)` keys with
/// `norm_fp != 0`, guaranteeing zero false positives while eliding immediate
/// cross-stratum (or initial-state) duplicates before staging.
const STAGED_FILTER_SLOTS: usize = 1 << 12;

/// Worker-local batch threshold per target stratum before submitting to
/// `StratumStaging` (keeps lock acquisition amortized and worker buffers tiny).
const WORKER_BATCH: usize = 64;

/// Maximum distinct future strata buffered simultaneously in a worker's local
/// batch map before flushing the furthest bucket into `StratumStaging`.
const MAX_WORKER_BUCKETS: usize = 8;

/// Worker-local deferred outdegree registration batch threshold (`256 * 16 B =
/// 4 KiB` per worker), ensuring worker buffers stay bounded even within a
/// single wide level.
const WORKER_OUTDEGREE_BATCH: usize = 256;

/// Exact-key direct-mapped `(stratum, norm_fp)` cache with zero false positives.
#[derive(Default)]
pub(super) struct ExactFilter {
    slots: Vec<(u32, u64)>,
}

impl ExactFilter {
    #[inline]
    fn slot_index(stratum: u32, norm_fp: u64) -> usize {
        ((norm_fp ^ (stratum as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)) as usize) & (STAGED_FILTER_SLOTS - 1)
    }

    #[inline]
    pub(super) fn contains(&self, stratum: u32, norm_fp: u64) -> bool {
        !self.slots.is_empty() && self.slots[Self::slot_index(stratum, norm_fp)] == (stratum, norm_fp)
    }

    #[inline]
    pub(super) fn insert(&mut self, stratum: u32, norm_fp: u64) {
        if self.slots.is_empty() {
            self.slots = vec![(0, 0); STAGED_FILTER_SLOTS];
        }
        self.slots[Self::slot_index(stratum, norm_fp)] = (stratum, norm_fp);
    }
}

/// Shared sweep-line exploration coordinator stored on `Shared`.
pub(super) struct SweepLine<'m, S> {
    pub(super) measure: &'m dyn ProgressMeasure<S>,
    cur_stratum: AtomicU32,
    /// Cumulative distinct states from all completed & evicted strata `< p_cur`.
    evicted_distinct: AtomicU64,
    /// Distinct initial states still sitting in unopened future strata `> p_cur`.
    unopened_init_distinct: AtomicU64,
    /// Distinct future-stratum states (`> p_cur`) that halted exploration on a
    /// safety check before their stratum opened (cold failure path only).
    halted_future_distinct: AtomicU64,
    halted_future_fps: Mutex<Vec<(u32, u64)>>,
    /// Per-worker tasks currently buffered in `WorkerSweepLine::pending`.
    held_future: Box<[Padded<AtomicU64>]>,
    /// Maximum depth reached by any state admitted from future-stratum staging.
    max_depth: AtomicU64,
    /// Peak `FpSet::len()` observed across all strata (including initial dedup).
    peak_stratum_distinct: AtomicU64,
    /// Total strata completed (evicted or final).
    strata_completed: AtomicU64,
    /// Bounded, spillable deferred outdegree accounting for parents with
    /// cross-stratum candidates.
    outdegree: Mutex<PendingOutdegree>,
    pub(super) staging: StratumStaging<'m, S>,
}

impl<'m, S> SweepLine<'m, S> {
    pub(super) fn new(
        measure: &'m dyn ProgressMeasure<S>,
        nworkers: usize,
        format: Option<StateFormat<'m, S>>,
        cfg: Config,
        spill: &Spill,
        has_store_gc: bool,
    ) -> Self {
        Self {
            measure,
            cur_stratum: AtomicU32::new(0),
            evicted_distinct: AtomicU64::new(0),
            unopened_init_distinct: AtomicU64::new(0),
            halted_future_distinct: AtomicU64::new(0),
            halted_future_fps: Mutex::new(Vec::new()),
            held_future: (0..nworkers.max(1)).map(|_| Padded(AtomicU64::new(0))).collect(),
            max_depth: AtomicU64::new(0),
            peak_stratum_distinct: AtomicU64::new(0),
            strata_completed: AtomicU64::new(0),
            outdegree: Mutex::new(PendingOutdegree::new(spill)),
            staging: StratumStaging::new(format, cfg, spill, has_store_gc),
        }
    }

    #[inline]
    pub(super) fn cur_stratum(&self) -> u32 {
        self.cur_stratum.load(Ordering::Acquire)
    }

    /// Stage one admitted initial state during `init_phase`.
    pub(super) fn stage_init(&self, stratum: u32, task: Task<S>, fp: u64) {
        self.staging.stage_init(self.cur_stratum(), stratum, task, fp);
    }

    /// Admit one constraint-satisfying initial state during `init_phase`
    /// without inserting multiple strata into `shared.seen` at once.
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn admit_init<M: Model<State = S>>(
        &self,
        shared: &Shared<'_, M>,
        seed: &mut Local<'_, '_, S>,
        log: &mut TraceLog,
        init_filter: &mut ExactFilter,
        init_staged: &mut u64,
        s: M::State,
        fp: u64,
    ) -> Option<Failure> {
        let model = shared.model;
        let p = match self.measure.progress(&s) {
            Ok(p) => p,
            Err(e) => {
                if e.is_store_full() {
                    if let Some(gc) = shared.store_gc {
                        gc.mark_full();
                    }
                }
                return Some((Outcome::Error(e.on_initial_state(model, &s)), NO_PARENT));
            }
        };
        let norm_fp = encode_fp(fp);
        if init_filter.contains(p, norm_fp) {
            drop(s);
            if shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                if let Err(io) = shared.gc_store_exclusive(seed, &[], false) {
                    return Some((Outcome::Io(io), NO_PARENT));
                }
            }
            return None;
        }
        if let Some((outcome, _)) = check_init_state_exclusive(shared, seed, &s, NO_PARENT, None) {
            if matches!(outcome, Outcome::Io(_)) {
                return Some((outcome, NO_PARENT));
            }
            self.stage_init(p, Task { state: s, log: NO_PARENT, depth: 1 }, fp);
            init_filter.insert(p, norm_fp);
            let at = log_ref(0, log.push(NO_PARENT, fp));
            return Some((outcome, at));
        }
        self.stage_init(p, Task { state: s, log: NO_PARENT, depth: 1 }, fp);
        *init_staged += 1;
        init_filter.insert(p, norm_fp);
        if shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
            if let Err(io) = shared.gc_store_exclusive(seed, &[], false) {
                return Some((Outcome::Io(io), NO_PARENT));
            }
        }
        if (*init_staged).is_multiple_of(INIT_TICK) && shared.budget.limited() {
            return init_relieve(shared, seed, log);
        }
        None
    }

    /// Record a newly discovered future-stratum state (`p_succ > p_cur`) that
    /// halted exploration on a safety check before its stratum opened, keeping
    /// `total_distinct` aligned with BFS's insert-before-check accounting while
    /// deduplicating concurrent worker hits on the same `(stratum, norm_fp)`.
    fn record_halted_future(&self, stratum: u32, norm_fp: u64) {
        let mut seen = self.halted_future_fps.lock();
        if !seen.contains(&(stratum, norm_fp)) {
            seen.push((stratum, norm_fp));
            self.halted_future_distinct.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Cumulative distinct states across evicted strata, active stratum `seen`,
    /// unopened future-stratum initial states, and halted future-stratum states.
    pub(super) fn total_distinct(&self, seen: &FpSet) -> u64 {
        self.evicted_distinct.load(Ordering::Relaxed)
            + seen.len() as u64
            + self.unopened_init_distinct.load(Ordering::Relaxed)
            + self.halted_future_distinct.load(Ordering::Relaxed)
    }

    /// Total tasks currently staged for future strata (committed + worker-held).
    pub(super) fn queued_future(&self) -> u64 {
        let held: u64 = self.held_future.iter().map(|h| h.0.load(Ordering::Relaxed)).sum();
        self.staging.staged_count.load(Ordering::Relaxed) + held
    }

    /// Deepest depth observed among states admitted from future strata.
    pub(super) fn max_depth(&self) -> u64 {
        self.max_depth.load(Ordering::Relaxed)
    }

    /// Peak `FpSet::len()` across all strata (including the current stratum).
    pub(super) fn peak_stratum_distinct(&self, seen: &FpSet) -> u64 {
        self.peak_stratum_distinct.load(Ordering::Relaxed).max(seen.len() as u64)
    }

    /// Spill resident deferred outdegree entries under memory pressure.
    pub(super) fn spill_outdegree(&self) -> bool {
        self.outdegree.lock().spill_parents()
    }

    /// Flush and return the deferred cross-stratum outdegree histogram.
    pub(super) fn finish_outdegree(&self) -> OutdegreeHist {
        self.outdegree.lock().finish()
    }

    /// Publish sweep-line metrics to `crate::stats` for `-stats` diagnostics.
    pub(super) fn report_stats(&self, seen: &FpSet) {
        let peak = self.peak_stratum_distinct(seen);
        let strata = self.strata_completed.load(Ordering::Relaxed) + u64::from(!seen.is_empty());
        stats::set("sweep-line strata", stats::Metric::Count(strata));
        stats::set("sweep-line peak stratum distinct", stats::Metric::Count(peak));
    }

    /// Deduplicate one higher initial stratum `p > p_min` independently in
    /// `shared.seen`, streaming sealed output blocks through `StorePool` and
    /// running periodic `init_relieve` so resident bytes stay bounded.
    fn dedup_higher_init_stratum<M: Model<State = S>>(
        &self,
        shared: &Shared<'_, M>,
        seed: &mut Local<'_, '_, S>,
        log: &mut TraceLog,
        stats: &mut Stats,
        p_min: u32,
        p: u32,
    ) -> Result<(), Failure> {
        let raw_blocks = self.staging.take_init_blocks(p);
        if !shared.seen.is_empty() {
            shared.clear_seen_at_stratum_boundary(false);
        }
        let mut dedup_w = self.staging.queue.writer();
        let mut prev = self.staging.queue.scratch();
        let mut spare = None;
        let uses_words = self.staging.queue.uses_words();
        let mut processed = 0u64;
        for block in raw_blocks {
            let mut reader = self.staging.queue.reader(block, &mut prev);
            reader.load().map_err(|e| (Outcome::Io(e.0), NO_PARENT))?;
            while let Some(task) = self.staging.queue.read(&mut reader, &mut prev, &mut spare).map_err(|e| (Outcome::Io(e.0), NO_PARENT))? {
                processed += 1;
                let fp = shared.model.fingerprint(&task.state);
                match shared.insert_exclusive(fp) {
                    Ok(true) => {
                        stats.init_distinct += 1;
                        self.staging.queue.push(&mut dedup_w, task, fp);
                        if dedup_w.sealed_blocks() > 0 {
                            let sealed = dedup_w.take_sealed();
                            let n: u64 = sealed.iter().map(|b| b.len() as u64).sum();
                            self.staging.append_dedup_init_blocks(p_min, p, sealed, n);
                        }
                    }
                    Ok(false) => {
                        if uses_words {
                            spare = Some(task.state);
                        }
                    }
                    Err(_) => return Err(fp_set_full(&shared.seen)),
                }
                if processed.is_multiple_of(INIT_TICK) && shared.budget.limited() {
                    if let Some(f) = init_relieve(shared, seed, log) {
                        return Err(f);
                    }
                    if self.staging.is_spilling() && dedup_w.len() > 0 {
                        let flushed = self.staging.queue.take(&mut dedup_w);
                        let n: u64 = flushed.iter().map(|b| b.len() as u64).sum();
                        self.staging.append_dedup_init_blocks(p_min, p, flushed, n);
                    }
                }
            }
        }
        self.peak_stratum_distinct.fetch_max(shared.seen.len() as u64, Ordering::Relaxed);
        let tail = self.staging.queue.take(&mut dedup_w);
        let tail_n: u64 = tail.iter().map(|b| b.len() as u64).sum();
        self.staging.append_dedup_init_blocks(p_min, p, tail, tail_n);
        self.staging.rotate_stores();
        Ok(())
    }

    /// Deduplicate every initial stratum independently so live `FpSet`
    /// occupancy stays bounded by one stratum even when `Init` spans multiple
    /// strata, streaming higher strata through the store pool and loading
    /// `p_min` into `seed` and `shared.seen` with periodic `init_relieve`.
    #[inline(never)]
    pub(super) fn finalize_init_strata<M: Model<State = S>>(
        &self,
        shared: &Shared<'_, M>,
        seed: &mut Local<'_, '_, S>,
        log: &mut TraceLog,
        stats: &mut Stats,
    ) -> Result<(), Failure> {
        let strata = self.staging.freeze_all_init_strata();
        let Some(&p_min) = strata.first() else {
            return Ok(());
        };
        let multi_stratum = strata.len() > 1;
        for &p in strata[1..].iter().rev() {
            self.dedup_higher_init_stratum(shared, seed, log, stats, p_min, p)?;
        }
        // Finally load `p_min` into a clean `shared.seen` and `seed`.
        if !shared.seen.is_empty() {
            shared.clear_seen_at_stratum_boundary(false);
        }
        let Some((popped_p, bucket)) = self.staging.pop_next() else {
            return Ok(());
        };
        debug_assert_eq!(popped_p, p_min);
        self.cur_stratum.store(p_min, Ordering::Release);
        let mut prev = self.staging.queue.scratch();
        let mut spare = None;
        let uses_words = self.staging.queue.uses_words();
        let mut processed = 0u64;
        for block in bucket.init_blocks {
            let mut reader = self.staging.queue.reader(block, &mut prev);
            reader.load().map_err(|e| (Outcome::Io(e.0), NO_PARENT))?;
            while let Some(task) = self.staging.queue.read(&mut reader, &mut prev, &mut spare).map_err(|e| (Outcome::Io(e.0), NO_PARENT))? {
                processed += 1;
                let fp = shared.model.fingerprint(&task.state);
                match shared.insert_exclusive(fp) {
                    Ok(true) => {
                        stats.init_distinct += 1;
                        let lr = log_ref(0, log.push(NO_PARENT, fp));
                        seed.push_new(Task { state: task.state, log: lr, depth: 1 }, fp);
                    }
                    Ok(false) => {
                        if uses_words {
                            spare = Some(task.state);
                        }
                    }
                    Err(_) => return Err(fp_set_full(&shared.seen)),
                }
                if processed.is_multiple_of(INIT_TICK) {
                    if shared.budget.limited() {
                        if let Some(f) = init_relieve(shared, seed, log) {
                            return Err(f);
                        }
                    } else {
                        seed.spill();
                        if shared.spill_logs.load(Ordering::Relaxed) {
                            log.spill(&shared.opts.spill, false).map_err(|e| (Outcome::Io(e.0), NO_PARENT))?;
                        }
                    }
                }
            }
        }
        self.peak_stratum_distinct.fetch_max(shared.seen.len() as u64, Ordering::Relaxed);
        self.unopened_init_distinct.store(self.staging.remaining_init_count(), Ordering::Relaxed);
        shared.init_distinct.store(stats.init_distinct, Ordering::Relaxed);
        if multi_stratum && shared.store_gc.is_some() {
            if let Err(io) = shared.gc_store_exclusive(seed, &[], false) {
                return Err((Outcome::Io(io), NO_PARENT));
            }
        }
        Ok(())
    }

    /// Count distinct admitted initial states per stratum when `init_phase`
    /// stopped early on a violation or error, keeping live `FpSet` occupancy
    /// bounded to one stratum at a time.
    #[inline(never)]
    pub(super) fn count_init_strata_on_error<M: Model<State = S>>(&self, shared: &Shared<'_, M>, stats: &mut Stats) {
        let strata = self.staging.freeze_all_init_strata();
        let mut total = 0u64;
        for &p in &strata {
            let raw_blocks = self.staging.take_init_blocks(p);
            if !shared.seen.is_empty() {
                shared.clear_seen_at_stratum_boundary(false);
            }
            let mut prev = self.staging.queue.scratch();
            let mut spare = None;
            for block in raw_blocks {
                let mut reader = self.staging.queue.reader(block, &mut prev);
                if reader.load().is_err() {
                    break;
                }
                while let Ok(Some(task)) = self.staging.queue.read(&mut reader, &mut prev, &mut spare) {
                    let fp = shared.model.fingerprint(&task.state);
                    if let Ok(true) = shared.insert_exclusive(fp) {
                        total += 1;
                    }
                }
            }
            self.peak_stratum_distinct.fetch_max(shared.seen.len() as u64, Ordering::Relaxed);
        }
        if !shared.seen.is_empty() {
            shared.clear_seen_at_stratum_boundary(false);
        }
        stats.init_distinct = total;
        shared.init_distinct.store(total, Ordering::Relaxed);
        self.unopened_init_distinct.store(total, Ordering::Relaxed);
        self.staging.staged_count.store(total, Ordering::Relaxed);
    }

    /// Drain `blocks` from a popped future stratum through `shared.seen`,
    /// committing child `TraceLog` entries and parent outdegree credits ONLY on
    /// successful admission. Never holds `self.outdegree` across
    /// `shared.insert_exclusive` (which may invoke `grow_seen` -> `spill_frontier`
    /// -> `spill_outdegree`).
    #[inline(never)]
    fn drain_blocks<M: Model<State = S>>(
        &self,
        shared: &Shared<'_, M>,
        blocks: Vec<crate::queue::Block<S>>,
        is_init: bool,
        shard: &mut Shard<'_, S>,
        mut on_admitted: impl FnMut(Task<S>, u64),
    ) -> Result<u64, Failure> {
        let mut prev = self.staging.queue.scratch();
        let mut spare = None;
        let uses_words = self.staging.queue.uses_words();
        let mut admitted = 0u64;
        let mut resolved: Vec<(LogRef, bool)> = Vec::new();
        for block in blocks {
            let mut reader = self.staging.queue.reader(block, &mut prev);
            reader.load().map_err(|e| (Outcome::Io(e.0), NO_PARENT))?;
            while let Some(task) = self.staging.queue.read(&mut reader, &mut prev, &mut spare).map_err(|e| (Outcome::Io(e.0), NO_PARENT))? {
                let fp = shared.model.fingerprint(&task.state);
                let parent_log = task.log;
                match shared.insert_exclusive(fp) {
                    Ok(true) => {
                        if is_init {
                            self.unopened_init_distinct.fetch_sub(1, Ordering::Relaxed);
                        } else {
                            resolved.push((parent_log, true));
                        }
                        let child_log = log_ref(shard.id, shard.log.push(parent_log, fp));
                        if admitted.is_multiple_of(1024) && shared.spill_logs.load(Ordering::Relaxed) {
                            shard.log.spill(&shared.opts.spill, false).map_err(|e| (Outcome::Io(e.0), NO_PARENT))?;
                        }
                        self.max_depth.fetch_max(task.depth as u64, Ordering::Relaxed);
                        on_admitted(Task { state: task.state, log: child_log, depth: task.depth }, fp);
                        admitted += 1;
                    }
                    Ok(false) => {
                        if is_init {
                            self.unopened_init_distinct.fetch_sub(1, Ordering::Relaxed);
                        } else {
                            resolved.push((parent_log, false));
                        }
                        if uses_words {
                            spare = Some(task.state);
                        }
                    }
                    Err(_) => {
                        if !resolved.is_empty() {
                            self.outdegree.lock().resolve_batch(&mut resolved);
                        }
                        return Err(fp_set_full(&shared.seen));
                    }
                }
                if resolved.len() >= WORKER_OUTDEGREE_BATCH {
                    self.outdegree.lock().resolve_batch(&mut resolved);
                }
            }
        }
        if !is_init {
            let mut od = self.outdegree.lock();
            if !resolved.is_empty() {
                od.resolve_batch(&mut resolved);
            }
            od.maybe_shrink();
        }
        Ok(admitted)
    }

    /// Evict the completed stratum from `shared.seen`, rotate staging stores,
    /// and load the next non-empty stratum bucket via `push_task`. Returns
    /// `Ok(None)` when no future strata remain, or `Ok(Some(admitted))`.
    fn transition_stratum<M: Model<State = S>>(
        &self,
        shared: &Shared<'_, M>,
        shard: &mut Shard<'_, S>,
        mut push_task: impl FnMut(Task<S>, u64),
    ) -> Result<Option<u64>, Failure> {
        let cur_len = shared.seen.len() as u64;
        self.peak_stratum_distinct.fetch_max(cur_len, Ordering::Relaxed);
        let Some((p_next, bucket)) = self.staging.pop_next() else {
            self.staging.rotate_stores();
            return Ok(None);
        };
        self.strata_completed.fetch_add(1, Ordering::Relaxed);
        self.evicted_distinct.fetch_add(cur_len, Ordering::Relaxed);
        let shrink = shared.seen.spilling() || shared.budget.stage() >= Stage::Frontier;
        shared.clear_seen_at_stratum_boundary(shrink);
        self.cur_stratum.store(p_next, Ordering::Release);
        let mut admitted = 0u64;
        admitted += self.drain_blocks(shared, bucket.init_blocks, true, shard, &mut push_task)?;
        admitted += self.drain_blocks(shared, bucket.succ_blocks, false, shard, &mut push_task)?;
        Ok(Some(admitted))
    }

    /// Single-worker stratum advance once all BFS levels of `p_cur` drain.
    /// Returns `true` if a new stratum was loaded and exploration should continue.
    #[inline(never)]
    pub(super) fn advance_stratum_single<M: Model<State = S>>(&self, w: &mut WorkerState<'_, '_, M>) -> bool {
        w.flush_sweepline();
        let shared = w.shared;
        let res = self.transition_stratum(shared, &mut w.shard, |task, fp| w.local.push_new(task, fp));
        match res {
            Ok(Some(admitted)) => {
                debug_assert!(admitted > 0, "non-empty future stratum yielded zero admitted states");
                w.local.advance();
                if shared.store_gc.is_some() {
                    w.deposit_roots(&[]);
                    shared.gc_store();
                    w.take_roots();
                }
                !shared.control().stopped()
            }
            Ok(None) => false,
            Err((outcome, at)) => {
                shared.fail(outcome, at);
                false
            }
        }
    }

    /// Multi-worker stratum advance executed exclusively by the level-barrier
    /// leader once all workers have drained `p_cur`, flushed their sweep-line
    /// buffers, and deposited their GC roots.
    #[inline(never)]
    pub(super) fn advance_stratum_barrier<M: Model<State = S>>(&self, shared: &Shared<'_, M>, shard: &mut Shard<'_, S>) -> u64 {
        let mut writer = shared.frontier.stratum_writer();
        match self.transition_stratum(shared, shard, |task, fp| shared.frontier.push_stratum(&mut writer, task, fp)) {
            Ok(Some(admitted)) => {
                debug_assert!(admitted > 0, "non-empty future stratum yielded zero admitted states");
                shared.frontier.install_stratum(&mut writer);
                drop(writer);
                if shared.store_gc.is_some() {
                    shared.gc_store();
                }
                if shared.control().stopped() {
                    0
                } else {
                    admitted
                }
            }
            Ok(None) => 0,
            Err((outcome, at)) => {
                shared.fail(outcome, at);
                0
            }
        }
    }
}

/// Worker-local cross-stratum staging state: a bounded exact-key pre-filter,
/// small per-stratum task batches, and bounded deferred parent outdegree
/// registrations.
pub(super) struct WorkerSweepLine<S> {
    me: usize,
    filter: ExactFilter,
    /// Small per-stratum batches flushed into `StratumStaging` when full or at
    /// level/safepoint boundaries (avoids per-level segment fragmentation).
    pending: BTreeMap<u32, Vec<(Task<S>, u64)>>,
    /// Total tasks currently buffered in `pending`.
    held: u64,
    /// Cross-stratum candidates staged during the currently expanding task.
    pub(super) task_staged: u32,
    /// Worker-local deferred `(parent_log, intra_admitted, pending_staged)`
    /// flushed into `SweepLine::outdegree` in bounded batches.
    staged_parents: Vec<(LogRef, u32, u32)>,
}

impl<S> WorkerSweepLine<S> {
    pub(super) fn new(me: usize) -> Self {
        Self { me, filter: ExactFilter::default(), pending: BTreeMap::new(), held: 0, task_staged: 0, staged_parents: Vec::new() }
    }

    fn publish_held(&self, sl: &SweepLine<'_, S>) {
        sl.held_future[self.me].0.store(self.held, Ordering::Relaxed);
    }

    #[inline(never)]
    fn push(&mut self, sl: &SweepLine<'_, S>, cur_p: u32, stratum: u32, task: Task<S>, fp: u64) {
        if !self.pending.contains_key(&stratum) && self.pending.len() >= MAX_WORKER_BUCKETS {
            if let Some(&evict_p) = self.pending.keys().next_back() {
                self.flush_one(sl, cur_p, evict_p);
            }
        }
        let batch = self.pending.entry(stratum).or_default();
        batch.push((task, fp));
        self.held += 1;
        let full = batch.len() >= WORKER_BATCH;
        self.publish_held(sl);
        if full {
            self.flush_one(sl, cur_p, stratum);
        }
    }

    fn flush_one(&mut self, sl: &SweepLine<'_, S>, cur_p: u32, stratum: u32) {
        if let Some(batch) = self.pending.remove(&stratum) {
            let count = batch.len() as u64;
            sl.staging.push_succ_batch(cur_p, stratum, batch);
            self.held -= count;
            self.publish_held(sl);
        }
    }

    fn flush_parents(&mut self, sl: &SweepLine<'_, S>) {
        if !self.staged_parents.is_empty() {
            sl.outdegree.lock().register_batch(std::mem::take(&mut self.staged_parents));
        }
    }

    /// Flush all worker-local staged batches and deferred parent outdegree
    /// records into `sl` (called before safepoint GC root scanning, before
    /// level barriers, on spill ticks, and at worker exit).
    #[inline(never)]
    pub(super) fn flush_all(&mut self, sl: &SweepLine<'_, S>) {
        if !self.pending.is_empty() {
            let cur_p = sl.cur_stratum();
            let drained = std::mem::take(&mut self.pending);
            for (stratum, batch) in drained {
                let count = batch.len() as u64;
                sl.staging.push_succ_batch(cur_p, stratum, batch);
                self.held -= count;
            }
            debug_assert_eq!(self.held, 0);
            self.publish_held(sl);
        }
        self.flush_parents(sl);
    }
}

impl<M: Model> WorkerState<'_, '_, M> {
    /// Flush this worker's sweep-line staging buffers into `Shared::sweepline`
    /// (no-op when sweep-line is inactive).
    pub(super) fn flush_sweepline(&mut self) {
        if let (Some(sl), Some(ws)) = (&self.shared.sweepline, &mut self.sweep) {
            ws.flush_all(sl);
        }
    }

    /// Record the expanded task's outdegree directly when it staged no forward
    /// cross-stratum candidates, or defer it until its staged candidates drain.
    #[inline]
    pub(super) fn record_task_outdegree(&mut self, task_log: LogRef) {
        if let (Some(sl), Some(ws)) = (&self.shared.sweepline, &mut self.sweep) {
            let staged = std::mem::take(&mut ws.task_staged);
            if staged > 0 {
                ws.staged_parents.push((task_log, self.new_states.min(u32::MAX as u64) as u32, staged));
                if ws.staged_parents.len() >= WORKER_OUTDEGREE_BATCH {
                    ws.flush_parents(sl);
                }
                return;
            }
        }
        self.outdegree.add(self.new_states);
    }

    /// Classify an admitted successor `t` under sweep-line exploration:
    /// - `p_succ < p_cur`: fail closed immediately with a regress `ModelError`.
    /// - `p_succ == p_cur`: return `Ok(Some(t))` so the caller executes the
    ///   standard intra-stratum `FpSet` + safety + frontier path.
    /// - `p_succ > p_cur`: run invariant & action-property checks (logging
    ///   failures immediately for CEX replay), pre-filter immediate duplicates,
    ///   stage `t` carrying `parent_log = task.log` (committing the child log
    ///   and outdegree credit only on admission), and return `Ok(None)`.
    #[inline(never)]
    pub(super) fn route_sweepline_successor<const STATS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        fp: u64,
    ) -> Result<Option<M::State>, Failure> {
        let Some(sl) = self.shared.sweepline.as_ref() else {
            return Ok(Some(t));
        };
        let p_cur = sl.cur_stratum();
        let p_succ = match sl.measure.progress(&t) {
            Ok(p) => p,
            Err(e) => {
                if e.is_store_full() {
                    if let Some(gc) = self.shared.store_gc {
                        gc.mark_full();
                    }
                }
                return Err((Outcome::Error(e), self.append_log(task.log, fp)));
            }
        };
        if p_succ < p_cur {
            let err = ModelError::new(format!("Internal error: sweep-line progress measure regressed from {p_cur} to {p_succ}"));
            return Err((Outcome::Error(err), self.append_log(task.log, fp)));
        }
        if p_succ == p_cur {
            return Ok(Some(t));
        }

        let depth = task.depth + 1;
        let norm_fp = encode_fp(fp);
        let already_staged = self.sweep.as_ref().is_some_and(|ws| ws.filter.contains(p_succ, norm_fp));
        self.check_successor_safety::<STATS>(task, &t, !already_staged, |w, hit| {
            let update_depth = matches!(&hit, SafetyHit::Invariant(_) | SafetyHit::Transition(Outcome::ActionPropertyViolated(_)));
            if update_depth && depth > w.max_depth {
                w.max_depth = depth;
                w.slot.max_depth.store(depth as u64, Ordering::Relaxed);
            }
            if !already_staged && update_depth {
                if let Some(sl) = w.shared.sweepline.as_ref() {
                    sl.record_halted_future(p_succ, norm_fp);
                }
            }
            let outcome = match hit {
                SafetyHit::Invariant(o) | SafetyHit::Transition(o) => o,
            };
            Err((outcome, w.append_log(task.log, fp)))
        })?;
        if already_staged {
            drop(t);
            if self.shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                self.park_for_store_gc(&[&task.state], false);
            }
            return Ok(None);
        }
        let ws = self.sweep.as_mut().expect("worker sweepline state");
        ws.filter.insert(p_succ, norm_fp);
        ws.task_staged = ws.task_staged.saturating_add(1);
        // Carry `parent_log = task.log`; the child's `TraceLog` entry and
        // parent's outdegree credit are committed only upon admission in `p_succ`.
        ws.push(sl, p_cur, p_succ, Task { state: t, log: task.log, depth }, fp);
        Ok(None)
    }
}

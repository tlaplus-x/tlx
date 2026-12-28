//! An exploration worker: expands states (tasks) and processes their
//! successors (constraints, seen set, invariants, action properties).

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use super::coverage::{self, bump, generated_at};
use super::frontier::{Local, Task};
use super::history::Shard;
use super::levels::run_levels;
use super::live_probe::{LiveProbe, PendingEdge};
use super::order::{is_deferrable_failure, OfferOutcome, OrderLocal};
use super::pipe::{PipeRing, PIPE_CAP};
use super::safepoint::STOP;
use super::sweepline::WorkerSweepLine;
use super::tracelog::{log_ref, LogRef, NO_PARENT};
use super::{fp_set_full, invariant_failure, Failure, Outcome, OutdegreeHist, Shared, SP_GROW};
use crate::fpset::Full;
use crate::io::{IoError, SpillMode};
use crate::live;
use crate::mem::WorkerPurge;
use crate::model::{Model, ModelError};
use crate::queue::Block;
use crate::stats::{self, T};

/// Counters a worker publishes for the live statistics: written by their
/// worker only (plain relaxed stores), summed on read.
#[repr(align(128))]
#[derive(Default)]
pub(super) struct Slot {
    pub(super) generated: AtomicU64,
    pub(super) max_depth: AtomicU64,
    /// Counting coverage (`Options::coverage`): per action, the successors
    /// it generated and the new states it found (`coverage::generated_at`);
    /// empty otherwise.
    pub(super) cov: Box<[AtomicU64]>,
}

/// A worker updates its memory counters and checks the archive every this
/// many states it expands.
const TICK: u64 = 1024;

/// The state of one exploration worker.
pub(super) struct WorkerState<'s, 'm, M: Model> {
    pub(super) shared: &'s Shared<'m, M>,
    pub(super) me: usize,
    pub(super) local: Local<'s, 'm, M::State>,
    /// The history shard currently leased by this worker.
    pub(super) shard: Shard<'m, M::State>,
    /// Probe-only online liveness evaluator when `shard.edges` is `None` and
    /// `shared.probe_live_atoms` is `Some`.
    pub(super) live_probe: Option<LiveProbe<'m, M::State>>,
    /// This worker's published counters, and its own copies of them.
    pub(super) slot: &'s Slot,
    pub(super) generated: u64,
    pub(super) max_depth: u32,
    /// New states found by the current expansion.
    pub(super) new_states: u64,
    pub(super) outdegree: OutdegreeHist,
    /// The depth of the tasks being expanded, and `generated` and
    /// `outdegree` before the first of them (while archiving).
    pub(super) level: u32,
    pub(super) level_start: (u64, OutdegreeHist),
    /// The coverage counts before the first task of `level` (while
    /// archiving and counting).
    level_cov: Vec<u64>,
    /// The worker takes part in safepoints (see `safepoint`).
    active: bool,
    /// `Options::safepoint_every` (testing).
    safepoint_every: u64,
    /// The tasks expanded so far.
    expanded: u64,
    /// Choosing the representatives in BFS order (see `order`), if the
    /// search does.
    pub(super) order: Option<OrderLocal<'m, M::State>>,
    /// The invariant keys (`Model::invariant_key`) of states outside the
    /// constraints already checked without a violation: a direct-mapped
    /// cache (0 = empty; allocated on first use).
    checked_outside: Vec<u64>,
    /// The path to the state being expanded (`TLCExt!Trace`), if known.
    pub(super) path: Option<std::sync::Arc<live::PathNode>>,
    /// Whether this worker's frontier/order containers are currently deposited
    /// in `shared.gc_roots[self.me]`.
    roots_deposited: bool,
    /// Pending buffered observer states in `observed_successors` when
    /// `!SearchObserver::filters_rejected` (kept on `WorkerState` so mid-action
    /// GC can mark them).
    obs_pending: Vec<(M::State, u32)>,
    /// Admitted buffered observer states when `SearchObserver::filters_rejected`
    /// is enabled.
    obs_admitted: Vec<(M::State, u32, u64)>,
    /// Rejected buffered observer states retained when
    /// `SearchObserver::wants_rejected_staged` is true and `stage_rejected`
    /// returns `None` (kept on `WorkerState` for GC rooting).
    obs_rejected: Vec<M::State>,
    /// The allocator purge epochs this worker observed (see `crate::mem`).
    purge: WorkerPurge,
    /// Cached `Model::can_pipeline_successors` for this run.
    can_pipeline: bool,
    /// Whether primary-search liveness edge recording (`edges.successor` and
    /// `edges.found`) must be deferred until the entire source expansion passes
    /// generation and per-successor safety checks. Pure liveness atoms keep
    /// streaming even when expansion steps themselves have effects.
    pub(super) defer_edges: bool,
    /// Deferred entries for `edges.successor` / `edges.found` when
    /// `defer_edges` is true (state-bearing entries rooted in `deposit_roots`
    /// across `StoreGc`; rejected candidates under `StoreGc` are staged
    /// store-free or dropped immediately).
    pub(super) edge_pending: Vec<PendingEdge<M::State>>,
    /// Failing states already counted in `Model::extra_generated()` whose
    /// `ModelError` was preempted by an earlier buffered failure in `PipeRing`.
    discarded_extra: u64,
    /// Worker-local sweep-line staging state (`None` when sweep-line is inactive).
    pub(super) sweep: Option<WorkerSweepLine<M::State>>,
}

/// Deferred queue push for multi-worker buffering observed searches so other
/// workers cannot steal admitted states before `on_expanded` / `on_expanded_gc`
/// runs.
enum DeferredEnqueue {
    None,
    Push { log: LogRef, depth: u32, action: u32, fp: u64 },
}

/// Per-expansion state for buffering observed searches passed into
/// `add_successor` so both admitted and rejected candidates share one
/// generation-ordered stats/check path before `on_expanded` / `on_expanded_gc`.
struct BufferedObs<'a, S> {
    o: &'a dyn super::SearchObserver<S>,
    filters_rejected: bool,
    wants_staged: bool,
    rejected_staged: Vec<Box<dyn std::any::Any + Send + Sync>>,
    deferred: Vec<DeferredEnqueue>,
    deferred_queued: u64,
    defer_enqueue: bool,
}

/// Slots of a worker's cache of checked states outside the constraints.
const CHECKED_OUTSIDE_SLOTS: usize = 1 << 18;

/// What a worker leaves when the search ends.
pub(super) struct WorkerOut<'m, S> {
    pub(super) shard: Shard<'m, S>,
    /// Its part of the archive, if still archiving.
    pub(super) archive: Option<Vec<Block<S>>>,
    pub(super) outdegree: OutdegreeHist,
    /// Tasks left in its queues.
    pub(super) left: usize,
    pub(super) generated: u64,
    pub(super) level: u32,
    pub(super) level_start: (u64, OutdegreeHist),
    /// The worker's coverage counts, and those before the first task of
    /// `level` (if counting).
    pub(super) cov: Vec<u64>,
    pub(super) level_cov: Vec<u64>,
    /// Preempted `Model::extra_generated()` counts from discarded later
    /// generation errors in `expand_pipelined`.
    pub(super) discarded_extra: u64,
    /// First liveness atom error captured by `WorkerState::live_probe` in
    /// probe-only mode (when `shard.edges` is `None`).
    pub(super) live_probe_error: Option<ModelError>,
}

/// Outcome produced by one step of `WorkerState::check_successor_safety`.
pub(super) enum SafetyHit {
    Invariant(Outcome),
    Transition(Outcome),
}

/// Result of shared seen-set insertion, logging, depth accounting, and safety
/// checking for one successor (`WorkerState::check_admitted_successor`).
pub(super) struct CheckedSuccessor {
    /// Whether the successor passed `CONSTRAINT` and `ACTION_CONSTRAINT`.
    pub(super) in_model: bool,
    /// Whether the state was newly inserted into `FpSet` (for admitted,
    /// non-ordered states) or newly checked outside the model (`!cached`).
    pub(super) new: bool,
    /// Trace log entry appended when `new` was true (`None` otherwise).
    pub(super) lr: Option<LogRef>,
}

impl<'s, 'm, M: Model> WorkerState<'s, 'm, M> {
    /// A worker of `shared`, expanding its tasks through `local`, with the
    /// history shard `shard` it writes its trace log to.
    pub(super) fn new(
        shared: &'s Shared<'m, M>,
        me: usize,
        local: Local<'s, 'm, M::State>,
        shard: Shard<'m, M::State>,
    ) -> WorkerState<'s, 'm, M> {
        let can_pipeline = shared.model.can_pipeline_successors();
        let live_probe = if shard.edges.is_none() { shared.probe_live_atoms.map(LiveProbe::new) } else { None };
        let defer_edges = (shard.edges.is_some() || live_probe.is_some()) && shared.probe_live_atoms.is_some_and(|a| a.has_effects());
        WorkerState {
            shared,
            me,
            local,
            shard,
            live_probe,
            slot: &shared.slots[me],
            generated: 0,
            max_depth: 0,
            new_states: 0,
            outdegree: OutdegreeHist::new(),
            level: 0,
            level_start: (0, OutdegreeHist::new()),
            level_cov: Vec::new(),
            active: true,
            safepoint_every: shared.safepoint_every,
            expanded: 0,
            order: shared.order.as_ref().map(|_| OrderLocal::new(shared.model.caps().codec(), shared.opts.queue.seg_bytes)),
            checked_outside: Vec::new(),
            path: None,
            roots_deposited: false,
            obs_pending: Vec::new(),
            obs_admitted: Vec::new(),
            obs_rejected: Vec::new(),
            purge: WorkerPurge::new(&shared.budget),
            can_pipeline,
            defer_edges,
            edge_pending: Vec::new(),
            discarded_extra: 0,
            sweep: shared.sweepline.is_some().then(|| WorkerSweepLine::new(me)),
        }
    }
}

impl<'m, M: Model> WorkerState<'_, 'm, M> {
    /// Deposit this worker's frontier, candidate store, in-flight states, and
    /// thread-local emit roots into `shared.gc_roots[self.me]` before parking
    /// or leaving safepoints (no-op when the model has no value store GC).
    pub(super) fn deposit_roots(&mut self, in_flight: &[&M::State]) {
        let Some(gc) = self.shared.store_gc else { return };
        if self.roots_deposited {
            return;
        }
        self.flush_sweepline();
        let mut roots = self.shared.gc_roots[self.me].lock();
        let (reader, batch, writer, archive) = self.local.take_gc_parts();
        roots.reader = reader;
        roots.batch = batch;
        roots.writer = Some(writer);
        roots.archive = archive;
        if let Some(o) = &mut self.order {
            roots.cands = Some(o.take_store());
        }
        roots.in_flight.clear();
        for &s in in_flight {
            roots.in_flight.push(s.clone());
        }
        for (s, _) in &self.obs_pending {
            roots.in_flight.push(s.clone());
        }
        for (s, ..) in &self.obs_admitted {
            roots.in_flight.push(s.clone());
        }
        for s in &self.obs_rejected {
            roots.in_flight.push(s.clone());
        }
        for p in &self.edge_pending {
            if let PendingEdge::State { state, .. } = p {
                roots.in_flight.push(state.clone());
            }
        }
        roots.extra_handles.clear();
        gc.take_thread_roots(&mut roots.extra_handles);
        self.roots_deposited = true;
    }

    /// Take back this worker's deposited containers after waking from a
    /// safepoint or level barrier (idempotent; no-op without value store GC).
    pub(super) fn take_roots(&mut self) {
        if self.shared.store_gc.is_none() || !self.roots_deposited {
            return;
        }
        let mut roots = self.shared.gc_roots[self.me].lock();
        let writer = roots.writer.take().expect("deposited gc writer");
        let reader = roots.reader.take();
        let batch = std::mem::take(&mut roots.batch);
        let archive = roots.archive.take();
        self.local.restore_gc_parts(reader, batch, writer, archive);
        if let (Some(o), Some(cs)) = (&mut self.order, roots.cands.take()) {
            o.restore_store(cs);
        }
        roots.in_flight.clear();
        roots.extra_handles.clear();
        self.roots_deposited = false;
    }

    /// Request a value-store GC safepoint and wait until at least one
    /// collection has completed (or the search stops), keeping `in_flight`
    /// states and any pending thread-local emit buffers rooted. When
    /// `force_drop_archive` is set, forces the collector to release the
    /// layout-miss archive before retrying a hard allocation failure.
    #[cold]
    #[inline(never)]
    pub(super) fn park_for_store_gc(&mut self, in_flight: &[&M::State], force_drop_archive: bool) {
        let shared = self.shared;
        if force_drop_archive {
            shared.store_gc_drop_archive.store(true, Ordering::Release);
        }
        let epoch_before = shared.store_gc_epoch.load(Ordering::Acquire);
        self.deposit_roots(in_flight);
        while !shared.control().stopped() && shared.store_gc_epoch.load(Ordering::Acquire) == epoch_before {
            shared.control().request(super::SP_STORE_GC);
            shared.safepoint.park(|req, crew| shared.serve_safepoint(req, crew));
        }
        self.take_roots();
    }

    /// Called between tasks: whether to go on (false once the search
    /// stops). Parks at a safepoint if one is requested.
    #[inline]
    pub(super) fn proceed(&mut self) -> bool {
        self.shared.control().get() == 0 || self.proceed_slow()
    }

    #[cold]
    #[inline(never)]
    fn proceed_slow(&mut self) -> bool {
        let shared = self.shared;
        self.maybe_purge_local_heap();
        loop {
            let c = shared.control().get();
            if c == 0 {
                return true;
            }
            if c & STOP != 0 {
                return false;
            }
            self.deposit_roots(&[]);
            shared.safepoint.park(|req, crew| shared.serve_safepoint(req, crew));
            self.take_roots();
            // (Serving the safepoint may have requested a purge epoch, e.g.
            // growing the seen set under pressure: observe it before this
            // worker expands again, not at its next tick.)
            self.maybe_purge_local_heap();
        }
    }

    /// Stop taking part in safepoints (before waiting at a level barrier,
    /// or at the end).
    pub(super) fn leave_safepoints(&mut self) {
        if self.active {
            self.deposit_roots(&[]);
            self.active = false;
            let shared = self.shared;
            shared.safepoint.leave(|req, crew| shared.serve_safepoint(req, crew));
        }
        self.maybe_purge_local_heap();
    }

    /// At a low-frequency boundary (a tick, a safepoint wakeup, a level
    /// barrier): purge this thread's allocator heap when memory pressure
    /// relief requested it (see `crate::mem::WorkerPurge`), so that this
    /// worker's freed pages go back to the OS instead of staying in its
    /// thread-local arenas.
    #[cold]
    #[inline(never)]
    pub(super) fn maybe_purge_local_heap(&mut self) {
        if self.purge.observe(&self.shared.budget) {
            #[cfg(test)]
            test_purges::record(self.me);
        }
    }

    /// Take part in safepoints again: the barrier leader has joined on our
    /// behalf (`Safepoint::join_all`).
    pub(super) fn joined_safepoints(&mut self) {
        debug_assert!(!self.active, "joined while active");
        self.take_roots();
        self.active = true;
    }

    pub(super) fn append_log(&mut self, parent: LogRef, fp: u64) -> LogRef {
        log_ref(self.shard.id, self.shard.log.push(parent, fp))
    }

    /// Expand `task`, recording a failure.
    pub(super) fn run(&mut self, task: &Task<M::State>) {
        if self.prepare_order_task(task) {
            return;
        }
        self.new_states = 0;
        if self.local.archiving() && task.depth != self.level {
            self.level = task.depth;
            self.level_start = (self.generated, self.outdegree.clone());
            if !self.slot.cov.is_empty() {
                self.level_cov = coverage::load(&self.slot.cov);
            }
            self.shared.model.caps().mark();
        }
        match self.shared.path_of(task.log) {
            None => self.expand_any(task),
            Some(p) => {
                self.path = match &p {
                    live::CurrentPath::Known(n) => Some(n.clone()),
                    live::CurrentPath::Unavailable => None,
                };
                live::with_path(Some(p), || self.expand_any(task));
                self.path = None;
            }
        }
        self.record_task_outdegree(task.log);
        self.expanded += 1;
        if self.expanded.is_multiple_of(TICK) {
            self.tick();
        }
        if self.safepoint_every != 0 && self.expanded.is_multiple_of(self.safepoint_every) {
            self.shared.control().request(super::SP_TEST);
        }
    }

    /// Every `TICK` states: spill the full blocks of the trace log and the
    /// liveness edges if asked to (stages 2 and 3 of memory pressure) and
    /// check the archive.
    #[cold]
    #[inline(never)]
    fn tick(&mut self) {
        self.maybe_purge_local_heap();
        self.local.spill();
        if self.shared.sweepline.as_ref().is_some_and(|sl| sl.staging.is_spilling()) {
            self.flush_sweepline();
        }
        self.spill_logs(false);
        self.spill_candidates();
        self.check_archive();
    }

    /// Write the full blocks of the logs to disk if asked to (with `end`:
    /// at the end of the worker, waiting for the writes; in `-spill
    /// always` mode, every block). An IO error stops the search.
    fn spill_logs(&mut self, end: bool) {
        let shared = self.shared;
        let spill = &shared.opts.spill;
        let all = end && spill.mode() == SpillMode::Always;
        let mut r: Result<(), IoError> = Ok(());
        if shared.spill_logs.load(Ordering::Relaxed) {
            r = self.shard.log.spill(spill, all);
            if end {
                r = r.and(self.shard.log.settle());
            }
        }
        if let (Some(e), true, true) = (&mut self.shard.edges, r.is_ok(), shared.spill_edges.load(Ordering::Relaxed)) {
            r = e.spill(spill, all);
            if end {
                r = r.and(e.settle());
            }
        }
        if let Err(e) = r {
            shared.fail(Outcome::Io(e.0), NO_PARENT);
        } else if spill.failed() {
            // (Another worker's write.)
            shared.fail(Outcome::Io(spill.error().map_or_else(String::new, |e| e.0)), NO_PARENT);
        }
    }

    /// `run`'s expansion with the observer's hooks (out of the way of the
    /// unobserved search): without statistics in a quiet search; then the
    /// observer may stop the search (`SearchObserver::stop`).
    #[cold]
    #[inline(never)]
    fn expand_observed(&mut self, task: &Task<M::State>) {
        let quiet = self.shared.quiet;
        let unit = if quiet { stats::Span::Off } else { stats::begin_unit(task.depth) };
        if let Err((o, at)) = self.expand_as::<true>(task, stats::on() && !quiet) {
            self.shared.fail(o, at);
        }
        stats::end_unit(unit);
        if !self.shared.control().stopped() {
            self.shared.observer_stops();
        }
    }

    /// Expand `task` (with the observer's hooks if the search is observed),
    /// recording a failure.
    fn expand_any(&mut self, task: &Task<M::State>) {
        // (Instantiated without the observer's hooks unless the search is
        // observed.)
        if self.shared.observer.is_some() {
            self.expand_observed(task);
        } else {
            let unit = stats::begin_unit(task.depth);
            if let Err((o, at)) = self.expand_as::<false>(task, stats::on()) {
                self.shared.fail(o, at);
            }
            stats::end_unit(unit);
        }
    }

    /// `expand`, with the observer's hooks if `OBS`, with the statistics
    /// hooks if `stats_on`.
    #[inline(always)]
    fn expand_as<const OBS: bool>(&mut self, task: &Task<M::State>, stats_on: bool) -> Result<(), Failure> {
        // (Instantiated without the statistics hooks unless they are on,
        // without choosing representatives unless the search does, and
        // without counting the coverage unless it is on.)
        match (stats_on, self.order.is_some(), !self.slot.cov.is_empty()) {
            (false, false, false) => self.expand::<false, false, false, OBS>(task),
            (false, true, false) => self.expand::<false, true, false, OBS>(task),
            (true, false, false) => self.expand::<true, false, false, OBS>(task),
            (true, true, false) => self.expand::<true, true, false, OBS>(task),
            (false, false, true) => self.expand::<false, false, true, OBS>(task),
            (false, true, true) => self.expand::<false, true, true, OBS>(task),
            (true, false, true) => self.expand::<true, false, true, OBS>(task),
            (true, true, true) => self.expand::<true, true, true, OBS>(task),
        }
    }

    /// Generate and process the successors of `task`.
    /// `STATS`: with the statistics hooks; `ORDERED`: choosing the
    /// representatives in BFS order (see `order`); `COV`: counting the
    /// coverage (see `coverage`); `OBS`: calling the observer's hooks
    /// (see `observer`).
    fn expand<const STATS: bool, const ORDERED: bool, const COV: bool, const OBS: bool>(
        &mut self,
        task: &Task<M::State>,
    ) -> Result<(), Failure> {
        let model = self.shared.model;
        let mut count = 0u64;
        let mut failure = None;
        if let Some(mut live) = self.live_eval() {
            live.begin();
        }
        if self.defer_edges {
            self.edge_pending.clear();
        }
        let res = if OBS {
            self.observed_successors::<STATS, ORDERED, COV>(task, &mut count, &mut failure)
        } else if self.shared.por.is_some() {
            return self.expand_with_por::<STATS>(task);
        } else if self.shared.store_gc.is_some() {
            self.expand_with_store_gc::<STATS, ORDERED, COV>(task, &mut count, &mut failure)
        } else if !ORDERED && self.can_pipeline && !self.has_live_eval() {
            self.expand_pipelined::<STATS, COV>(task, &mut count, &mut failure)
        } else {
            model.successors(&task.state, &mut |t, a| self.successor::<STATS, ORDERED, COV, false>(task, t, a, &mut count, &mut failure, 0))
        };
        if let Some(f) = failure {
            self.edge_pending.clear();
            return self.finish_expand_failure::<ORDERED>(f, count);
        }
        if let Err(e) = res {
            self.edge_pending.clear();
            return self.finish_expand_failure::<ORDERED>((Outcome::Error(e.in_next_state()), task.log), count + 1);
        }
        // (The observer stopped the search in the middle of the successors:
        // the state's liveness edges are not complete.)
        if OBS && self.shared.halted.load(Ordering::Relaxed) {
            self.edge_pending.clear();
            return Ok(());
        }
        // Deadlock: no successor at all was generated (TLC counts stuttering,
        // already-seen and constraint-violating successors).
        if count == 0 && self.shared.opts.check_deadlock {
            self.edge_pending.clear();
            return self.finish_expand_failure::<ORDERED>((Outcome::Deadlock, task.log), 0);
        }
        if self.defer_edges {
            debug_assert!(!ORDERED, "run::prepare falls back to 1 worker when Order meets effectful liveness atoms");
            self.drain_deferred_edges(task)?;
        }
        if self.has_live_eval() {
            let fp = model.fingerprint(&task.state);
            let init_log = (task.depth == 1).then_some(task.log);
            self.apply_edge_op(&[&task.state], task.log, |live| live.end(&task.state, fp, init_log))?;
        }
        if self.live_eval_has_error() {
            self.shared.note_live_atom_error(None);
            if self.shared.slots.len() == 1 {
                self.shared.halt_on_live_error();
            }
        }
        Ok(())
    }

    #[inline(always)]
    fn record_filtered<const STATS: bool>(&mut self, n: u64, action: u32, count: &mut u64) {
        *count += n;
        if STATS {
            stats::successors_n(action, n);
        }
        self.generated += n;
        self.slot.generated.store(self.generated, Ordering::Relaxed);
    }

    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn push_pipe<const STATS: bool, const COV: bool>(
        &mut self,
        ring: &mut PipeRing<(M::State, u32, u64, u64), PIPE_CAP>,
        task: &Task<M::State>,
        t: M::State,
        a: u32,
        filtered_before: u64,
        count: &mut u64,
        failure: &mut Option<Failure>,
    ) -> bool {
        let fp = self.shared.model.fingerprint(&t);
        self.shared.seen.prefetch(fp);
        if ring.is_full() {
            if let Some((old_t, old_a, old_fp, old_filt)) = ring.pop_front() {
                if old_filt > 0 {
                    self.record_filtered::<STATS>(old_filt, old_a, count);
                }
                if !self.successor_with_fp::<STATS, false, COV, false>(task, old_t, old_a, old_fp, count, failure, 0) {
                    ring.clear();
                    return false;
                }
            }
        }
        ring.push((t, a, fp, filtered_before));
        true
    }

    fn drain_pipe<const STATS: bool, const COV: bool>(
        &mut self,
        ring: &mut PipeRing<(M::State, u32, u64, u64), PIPE_CAP>,
        task: &Task<M::State>,
        pending_filtered: &mut (u64, u32),
        count: &mut u64,
        failure: &mut Option<Failure>,
    ) -> bool {
        while let Some((old_t, old_a, old_fp, old_filt)) = ring.pop_front() {
            if old_filt > 0 {
                self.record_filtered::<STATS>(old_filt, old_a, count);
            }
            if !self.successor_with_fp::<STATS, false, COV, false>(task, old_t, old_a, old_fp, count, failure, 0) {
                ring.clear();
                pending_filtered.0 = 0;
                return false;
            }
        }
        if pending_filtered.0 > 0 {
            let (n, act) = (std::mem::take(&mut pending_filtered.0), pending_filtered.1);
            self.record_filtered::<STATS>(n, act, count);
        }
        true
    }

    /// Expand `task` with a 16-slot software-pipelined `FpSet::prefetch` ring
    /// and optional in-kernel read-only `FpSet` duplicate pre-filtering.
    ///
    /// Both single-worker and multi-worker runs stream through
    /// `model.successors_pipelined_dedup` so fused native `tlx_next_all`
    /// dispatch runs on default single-worker checks too. `PipeRing` delivers
    /// successors (and interleaved `Filtered` duplicate counts) in strict FIFO
    /// order, drains on `SuccessorEvent::Flush` before a fused batch replays
    /// remaining actions, and rolls back any preempted `counted_generated`
    /// error via `discarded_extra`, preserving exact `-workers 1` `-tlc`
    /// counts.
    #[inline(never)]
    fn expand_pipelined<const STATS: bool, const COV: bool>(
        &mut self,
        task: &Task<M::State>,
        count: &mut u64,
        failure: &mut Option<Failure>,
    ) -> Result<(), ModelError> {
        let model = self.shared.model;
        let mut ring: PipeRing<(M::State, u32, u64, u64), PIPE_CAP> = PipeRing::new();
        let mut pending_filtered = (0u64, 0u32);
        let drain_actions = self.shared.slots.len() == 1 || STATS;
        let probe = (!COV && self.sweep.is_none() && model.action_property_names().is_empty()).then(|| self.shared.seen.probe());
        let res = model.successors_pipelined_dedup(&task.state, drain_actions, probe, &mut |ev| match ev {
            crate::model::SuccessorEvent::Emit(t, a) => {
                if STATS
                    && pending_filtered.0 > 0
                    && pending_filtered.1 != a
                    && !self.drain_pipe::<STATS, COV>(&mut ring, task, &mut pending_filtered, count, failure)
                {
                    return false;
                }
                let filt = std::mem::take(&mut pending_filtered.0);
                self.push_pipe::<STATS, COV>(&mut ring, task, t, a, filt, count, failure)
            }
            crate::model::SuccessorEvent::Filtered { count: n, action } => {
                if n > 0 {
                    if STATS
                        && pending_filtered.0 > 0
                        && pending_filtered.1 != action
                        && !self.drain_pipe::<STATS, COV>(&mut ring, task, &mut pending_filtered, count, failure)
                    {
                        return false;
                    }
                    pending_filtered.0 += n;
                    pending_filtered.1 = action;
                }
                true
            }
            crate::model::SuccessorEvent::Flush => self.drain_pipe::<STATS, COV>(&mut ring, task, &mut pending_filtered, count, failure),
        });
        if failure.is_none() {
            self.drain_pipe::<STATS, COV>(&mut ring, task, &mut pending_filtered, count, failure);
        }
        if failure.is_some() {
            if let Err(ref e) = res {
                if e.counted_generated {
                    self.discarded_extra += 1;
                }
            }
            return Ok(());
        }
        res
    }

    /// Run `model.successors_gc` for `state`, parking at store-GC safepoints
    /// and latching a hard full when generation reports `StoreFull`.
    fn for_each_successor_gc<F>(&mut self, state: &M::State, mut emit: F) -> Result<(), ModelError>
    where
        F: FnMut(&mut Self, M::State, u32) -> bool,
    {
        let model = self.shared.model;
        let gc = self.shared.store_gc.expect("store_gc");
        model
            .successors_gc(state, &mut |ev| match ev {
                crate::model::GcEvent::Emit(t, act) => emit(self, t, act),
                crate::model::GcEvent::Collect { force_drop_archive } => {
                    self.park_for_store_gc(&[state], force_drop_archive);
                    !self.shared.control().stopped()
                }
            })
            .inspect_err(|e| {
                if e.is_store_full() {
                    gc.mark_full();
                }
            })
    }

    #[inline(never)]
    fn expand_with_store_gc<const STATS: bool, const ORDERED: bool, const COV: bool>(
        &mut self,
        task: &Task<M::State>,
        count: &mut u64,
        failure: &mut Option<Failure>,
    ) -> Result<(), ModelError> {
        self.for_each_successor_gc(&task.state, |this, t, act| {
            this.successor::<STATS, ORDERED, COV, false>(task, t, act, count, failure, 0)
        })
    }

    /// Run one store-GC-aware check of `(task.state, t)`: the collect
    /// callback parks at a safepoint and reports whether the search stopped,
    /// and a `StoreFull` result latches the hard-full watermark unless stopped.
    fn with_store_gc_check<R>(
        &mut self,
        task: &Task<M::State>,
        t: &M::State,
        run: impl FnOnce(&mut dyn FnMut(bool) -> bool) -> R,
        is_store_full: impl FnOnce(&R) -> bool,
    ) -> R {
        let gc = self.shared.store_gc.expect("store_gc");
        let mut stopped = false;
        let r = run(&mut |force_drop| {
            self.park_for_store_gc(&[&task.state, t], force_drop);
            stopped = self.shared.control().stopped();
            !stopped
        });
        if is_store_full(&r) && !stopped {
            gc.mark_full();
        }
        r
    }

    #[inline(never)]
    fn admits_with_store_gc(&mut self, task: &Task<M::State>, t: &M::State) -> Result<bool, ModelError> {
        let model = self.shared.model;
        self.with_store_gc_check(
            task,
            t,
            |collect| crate::model::admits_gc(model, &task.state, t, collect),
            |r| matches!(r, Err(e) if e.is_store_full()),
        )
    }

    #[inline(never)]
    fn invariant_with_store_gc(&mut self, task: &Task<M::State>, t: &M::State, r: LogRef) -> Option<Failure> {
        let model = self.shared.model;
        self.with_store_gc_check(
            task,
            t,
            |collect| super::invariant_failure_gc(model, t, r, collect),
            |f| matches!(f, Some((Outcome::Error(e), _)) if e.is_store_full()),
        )
    }

    #[inline(never)]
    fn transition_with_store_gc(&mut self, task: &Task<M::State>, t: &M::State) -> Result<Option<usize>, ModelError> {
        let model = self.shared.model;
        self.with_store_gc_check(
            task,
            t,
            |collect| model.check_transition_gc(&task.state, t, collect),
            |r| matches!(r, Err(e) if e.is_store_full()),
        )
    }

    /// Run timed invariant checks for successor `t` (GC-aware when `store_gc`
    /// is present), returning the mapped `Outcome` on violation or error.
    #[inline]
    fn check_successor_invariant<const STATS: bool>(&mut self, task: &Task<M::State>, t: &M::State) -> Option<Outcome> {
        let span = if STATS { stats::span() } else { stats::Span::Off };
        let f = if self.shared.store_gc.is_some() {
            self.invariant_with_store_gc(task, t, NO_PARENT)
        } else {
            invariant_failure(self.shared.model, t, NO_PARENT)
        };
        span.end(T::Invariants);
        f.map(|(outcome, _)| outcome)
    }

    /// Run timed action-property checks for transition `(task.state, t)`
    /// (GC-aware when `store_gc` is present), mapping violations and errors to
    /// their named `Outcome`.
    #[inline]
    fn check_successor_transition<const STATS: bool>(&mut self, task: &Task<M::State>, t: &M::State) -> Option<Outcome> {
        let span = if STATS { stats::span() } else { stats::Span::Off };
        let transition = if self.shared.store_gc.is_some() {
            self.transition_with_store_gc(task, t)
        } else {
            self.shared.model.check_transition(&task.state, t)
        };
        span.end(T::Transition);
        match transition {
            Ok(None) => None,
            Ok(Some(i)) => Some(Outcome::ActionPropertyViolated(self.shared.model.action_property_names()[i].clone())),
            Err(e) => Some(Outcome::Error(e)),
        }
    }

    /// Execute the explorer's canonical per-successor safety-check sequence:
    /// conditional timed invariant check, then unconditional timed
    /// action-property check (TLC: implied actions). Call sites retain
    /// eligibility, depth updates, eager vs. deferred trace logging, and
    /// `-continue` policy via `on_hit`.
    #[inline]
    pub(super) fn check_successor_safety<const STATS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: &M::State,
        check_inv: bool,
        mut on_hit: impl FnMut(&mut Self, SafetyHit) -> Result<(), Failure>,
    ) -> Result<(), Failure> {
        if check_inv {
            if let Some(outcome) = self.check_successor_invariant::<STATS>(task, t) {
                on_hit(self, SafetyHit::Invariant(outcome))?;
            }
        }
        if let Some(outcome) = self.check_successor_transition::<STATS>(task, t) {
            on_hit(self, SafetyHit::Transition(outcome))?;
        }
        Ok(())
    }

    /// Process successor `t` of `task` by action `a` as it is generated
    /// (counting it in `count`): false to stop the generation, at a
    /// `failure`. (`from`: the fingerprint of `task`'s state if `OBS`.)
    #[inline(always)]
    fn successor<const STATS: bool, const ORDERED: bool, const COV: bool, const OBS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        a: u32,
        count: &mut u64,
        failure: &mut Option<Failure>,
        from: u64,
    ) -> bool {
        let fp = self.shared.model.fingerprint(&t);
        self.successor_checked::<STATS, ORDERED, COV, OBS>(task, t, a, fp, count, failure, from, None)
    }

    /// Like `successor`, reusing precomputed `fp = model.fingerprint(&t)` from
    /// the prefetch pipeline.
    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn successor_with_fp<const STATS: bool, const ORDERED: bool, const COV: bool, const OBS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        a: u32,
        fp: u64,
        count: &mut u64,
        failure: &mut Option<Failure>,
        from: u64,
    ) -> bool {
        self.successor_checked::<STATS, ORDERED, COV, OBS>(task, t, a, fp, count, failure, from, None)
    }

    /// Record generation counters (`count`, `-stats`, `-coverage`, and live
    /// `generated`) for one generated successor before admission and checks.
    #[inline(always)]
    pub(super) fn record_generated_successor<const STATS: bool, const COV: bool>(&mut self, action: u32, count: &mut u64) {
        *count += 1;
        if STATS {
            stats::successor(action);
        }
        if COV {
            bump(&self.slot.cov, generated_at(action));
        }
        // Published at once: `TLCGet("generated")` counts the
        // successor being checked.
        self.generated += 1;
        self.slot.generated.store(self.generated, Ordering::Relaxed);
    }

    #[inline(always)]
    #[allow(clippy::too_many_arguments)]
    fn successor_checked<const STATS: bool, const ORDERED: bool, const COV: bool, const OBS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        a: u32,
        fp: u64,
        count: &mut u64,
        failure: &mut Option<Failure>,
        from: u64,
        filter: Option<&mut BufferedObs<'m, M::State>>,
    ) -> bool {
        if OBS {
            if let Some(o) = self.shared.observer {
                o.on_edge(from, fp, a);
            }
        }
        self.record_generated_successor::<STATS, COV>(a, count);
        let span = if STATS { stats::span() } else { stats::Span::Off };
        let r = self.add_successor::<STATS, ORDERED, COV, OBS>(task, t, a, fp, *count, from, filter);
        span.end(T::Successor);
        match r {
            // (The observer may stop the search after each successor.)
            Ok(()) if OBS => !self.shared.observer_stops(),
            Ok(()) => true,
            Err(f) => {
                *failure = Some(f);
                false
            }
        }
    }

    /// Generate and process the successors of `task` in an observed search.
    ///
    /// Both streaming and buffering observers run per-successor checks
    /// (constraints, invariants, action properties) in exact generation order
    /// first. For buffering observers, `on_expanded` / `on_expanded_gc` runs
    /// only when successor generation and per-successor checks complete without
    /// error, violation, deadlock, or search halt (matching TLC `Worker.run` +
    /// `AbstractChecker.setErrState`), and before publishing multi-worker
    /// deferred queue entries so peers cannot steal admitted states early.
    #[inline(never)]
    fn observed_successors<const STATS: bool, const ORDERED: bool, const COV: bool>(
        &mut self,
        task: &Task<M::State>,
        count: &mut u64,
        failure: &mut Option<Failure>,
    ) -> Result<(), ModelError> {
        let model = self.shared.model;
        let o = self.shared.observer.expect("an observed search");
        let from = model.fingerprint(&task.state);
        if !o.buffers() {
            if self.shared.store_gc.is_some() {
                return self.for_each_successor_gc(&task.state, |this, t, act| {
                    this.successor::<STATS, ORDERED, COV, true>(task, t, act, count, failure, from)
                });
            }
            return model
                .successors(&task.state, &mut |t, a| self.successor::<STATS, ORDERED, COV, true>(task, t, a, count, failure, from));
        }
        self.obs_pending.clear();
        self.obs_admitted.clear();
        self.obs_rejected.clear();
        let filters_rejected = o.filters_rejected();
        let mut buf = BufferedObs {
            o,
            filters_rejected,
            wants_staged: filters_rejected && o.wants_rejected_staged(),
            rejected_staged: Vec::new(),
            deferred: Vec::new(),
            deferred_queued: 0,
            defer_enqueue: self.shared.slots.len() > 1,
        };
        let res = if self.shared.store_gc.is_some() {
            self.for_each_successor_gc(&task.state, |this, t, act| {
                let fp = model.fingerprint(&t);
                this.successor_checked::<STATS, ORDERED, COV, true>(task, t, act, fp, count, failure, from, Some(&mut buf))
            })
        } else {
            model.successors(&task.state, &mut |t, act| {
                let fp = model.fingerprint(&t);
                self.successor_checked::<STATS, ORDERED, COV, true>(task, t, act, fp, count, failure, from, Some(&mut buf))
            })
        };
        if res.is_err() || failure.is_some() || self.shared.control().stopped() || (*count == 0 && self.shared.opts.check_deadlock) {
            self.obs_pending.clear();
            self.obs_admitted.clear();
            self.obs_rejected.clear();
            return res;
        }
        let observed = if filters_rejected {
            let admitted = std::mem::take(&mut self.obs_admitted);
            let rejected = std::mem::take(&mut self.obs_rejected);
            let res_obs = {
                let batch = super::ExpandedBatch {
                    admitted: &admitted,
                    deferred_queued: buf.deferred_queued,
                    rejected_staged: &buf.rejected_staged,
                    rejected_states: &rejected,
                };
                let mut park = |extra: &[&M::State], force_drop: bool| {
                    let mut in_flight = Vec::with_capacity(1 + admitted.len() + rejected.len() + extra.len());
                    in_flight.push(&task.state);
                    for (s, ..) in &admitted {
                        in_flight.push(s);
                    }
                    for s in &rejected {
                        in_flight.push(s);
                    }
                    in_flight.extend_from_slice(extra);
                    self.park_for_store_gc(&in_flight, force_drop);
                    !self.shared.control().stopped()
                };
                o.on_expanded_gc(&task.state, &batch, &mut park)
            };
            drop(buf.rejected_staged);
            self.obs_admitted = admitted;
            res_obs
        } else {
            o.on_expanded(&task.state, &self.obs_pending)
        };
        if observed.is_ok() && buf.defer_enqueue {
            self.flush_deferred_enqueues(filters_rejected, buf.deferred);
        } else {
            self.obs_admitted.clear();
            self.obs_pending.clear();
        }
        observed
    }

    /// Publish deferred multi-worker enqueues in original generation order
    /// while keeping remaining states rooted on `WorkerState`.
    fn flush_deferred_enqueues(&mut self, filters_rejected: bool, mut deferred: Vec<DeferredEnqueue>) {
        deferred.reverse();
        let publish = |this: &mut Self, t: M::State, enq: DeferredEnqueue| match enq {
            DeferredEnqueue::None => {}
            DeferredEnqueue::Push { log, depth, action, fp } => {
                this.shared.note_path(log, depth, &t, Some(action), this.path.clone());
                this.local.push_new(Task { state: t, log, depth }, fp);
            }
        };
        if filters_rejected {
            self.obs_admitted.reverse();
            while let Some((t, ..)) = self.obs_admitted.pop() {
                publish(self, t, deferred.pop().expect("deferred enqueue"));
            }
        } else {
            self.obs_pending.reverse();
            while let Some((t, _)) = self.obs_pending.pop() {
                publish(self, t, deferred.pop().expect("deferred enqueue"));
            }
        }
    }

    /// Insert `fp` into the seen set, found at its hard limit: grow it (or
    /// rotate it to disk) at a safepoint (parking here, in the middle of a
    /// task: the worker holds no reference into the set) and insert again,
    /// until the set can do neither (the capacity error, or an IO error).
    #[cold]
    #[inline(never)]
    fn insert_when_full(&self, fp: u64) -> Result<bool, Failure> {
        let shared = self.shared;
        let seen = &shared.seen;
        loop {
            if !seen.can_make_room() {
                return Err(fp_set_full(seen));
            }
            shared.control().request(SP_GROW);
            shared.mid_task_parked.fetch_add(1, Ordering::AcqRel);
            shared.safepoint.park(|req, crew| shared.serve_safepoint(req, crew));
            shared.mid_task_parked.fetch_sub(1, Ordering::AcqRel);
            match seen.insert(fp, &mut 0, || shared.control().request(SP_GROW)) {
                Ok(b) => return Ok(b),
                // (A broken safepoint serves nothing: the search stops.)
                Err(Full) if shared.control().stopped() => return Err(fp_set_full(seen)),
                Err(Full) => {}
            }
        }
    }

    /// Evaluate `CONSTRAINT` and `ACTION_CONSTRAINT` for successor `t` of `task`
    /// (timed and GC-aware), logging the successor on constraint errors.
    #[inline]
    pub(super) fn admit_successor<const STATS: bool>(&mut self, task: &Task<M::State>, t: &M::State, fp: u64) -> Result<bool, Failure> {
        let span = if STATS { stats::span() } else { stats::Span::Off };
        // (TLC's trace of an error in a constraint or an action property
        // ends with the successor.)
        let in_model = if self.shared.store_gc.is_some() {
            self.admits_with_store_gc(task, t)
        } else {
            crate::model::admits(self.shared.model, &task.state, t)
        };
        span.end(T::Constraint);
        in_model.map_err(|e| (Outcome::Error(e), self.append_log(task.log, fp)))
    }

    /// Shared post-routing successor check phase: seen-set insertion, outside-
    /// model invariant-cache lookup/update, trace-log append, depth/coverage
    /// bookkeeping, and per-successor invariant + action-property checks.
    #[inline]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_admitted_successor<const STATS: bool, const ORDERED: bool, const COV: bool, const OBS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: &M::State,
        action: u32,
        fp: u64,
        from: u64,
        in_model: bool,
    ) -> Result<CheckedSuccessor, Failure> {
        let model = self.shared.model;
        // States outside the model are not added to the seen set, but are
        // checked against the invariants every time they are generated.
        // (At the high watermark, the set asks to grow at a safepoint.)
        // (Choosing the representatives in BFS order, a state of a new
        // class is only a candidate until the level is resolved.)
        let seen = &self.shared.seen;
        let high = || self.shared.control().request(SP_GROW);
        let ordered = ORDERED && in_model;
        let new = !in_model
            || !ordered
                && match if STATS { stats::fp_insert(seen, self.me, fp, high) } else { seen.insert_by(self.me, fp, &mut 0, high) } {
                    Ok(b) => b,
                    Err(Full) => self.insert_when_full(fp)?,
                };
        let mut lr = None;
        let depth = task.depth + 1;
        // A state outside the model whose invariants were checked already.
        let key = if !in_model && (!OBS || self.shared.observer.is_none()) { model.invariant_key(t, fp).filter(|&k| k != 0) } else { None };
        let checked = key.is_some_and(|k| self.checked_outside.get(k as usize & (CHECKED_OUTSIDE_SLOTS - 1)) == Some(&k));
        let new = new && !checked;
        if new {
            let r = self.append_log(task.log, fp);
            lr = Some(r);
            if let (true, Some(o)) = (OBS, self.shared.observer) {
                o.on_new_state(t, fp, depth, Some(from));
            }
            if in_model {
                self.new_states += 1;
                if COV {
                    bump(&self.slot.cov, generated_at(action) + 1);
                }
                // Counted before the checks: TLC reports the depth of a
                // violating state.
                if depth > self.max_depth {
                    self.max_depth = depth;
                    self.slot.max_depth.store(depth as u64, Ordering::Relaxed);
                }
            }
        }
        let mut inv_violated = false;
        self.check_successor_safety::<STATS>(task, t, new, |w, hit| match hit {
            SafetyHit::Invariant(outcome) => {
                let r = lr.unwrap();
                if w.shared.opts.continue_on_violation && matches!(outcome, Outcome::InvariantViolated(_)) {
                    inv_violated = true;
                    w.shared.record_continued(outcome, r, task.depth, false, depth, (!in_model).then_some(t));
                    Ok(())
                } else {
                    Err((outcome, r))
                }
            }
            SafetyHit::Transition(outcome) => {
                let r = lr.unwrap_or_else(|| w.append_log(task.log, fp));
                if w.shared.opts.continue_on_violation && matches!(outcome, Outcome::ActionPropertyViolated(_)) {
                    w.shared.record_continued(outcome, r, task.depth, false, depth, (!in_model || lr.is_none()).then_some(t));
                    Ok(())
                } else {
                    Err((outcome, r))
                }
            }
        })?;
        if new && !inv_violated {
            if let Some(k) = key {
                if self.checked_outside.is_empty() {
                    self.checked_outside = vec![0; CHECKED_OUTSIDE_SLOTS];
                }
                self.checked_outside[k as usize & (CHECKED_OUTSIDE_SLOTS - 1)] = k;
            }
        }
        Ok(CheckedSuccessor { in_model, new, lr })
    }

    /// Process successor `t` of `task` (the `idx`th, by action `action`) as
    /// soon as it is generated (TLC Worker.addElement): constraints, seen
    /// set, invariants, then action properties. (`from`: the fingerprint of
    /// `task`'s state if `OBS`.)
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn add_successor<const STATS: bool, const ORDERED: bool, const COV: bool, const OBS: bool>(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        action: u32,
        fp: u64,
        idx: u64,
        from: u64,
        filter: Option<&mut BufferedObs<'m, M::State>>,
    ) -> Result<(), Failure> {
        let in_model = self.admit_successor::<STATS>(task, &t, fp)?;
        let t = if in_model && self.sweep.is_some() {
            match self.route_sweepline_successor::<STATS>(task, t, fp)? {
                Some(t) => t,
                None => return Ok(()),
            }
        } else {
            t
        };
        let ordered = ORDERED && in_model;
        let depth = task.depth + 1;
        let (offer, CheckedSuccessor { in_model, new, lr }) = if ordered {
            let offer = self.offer_key::<STATS>(task, fp, idx)?;
            if let Err(f) = self.check_ordered_successor::<STATS, COV, OBS>(task, &t, action, fp, from, offer) {
                if offer == OfferOutcome::Tentative && is_deferrable_failure(&f.0, self.shared.model) {
                    self.buffer_candidate(task, t, fp, action, idx, false)?;
                }
                return Err(f);
            }
            (offer, CheckedSuccessor { in_model: true, new: false, lr: None })
        } else {
            (OfferOutcome::Rejected, self.check_admitted_successor::<STATS, ORDERED, COV, OBS>(task, &t, action, fp, from, in_model)?)
        };
        // Record or probe liveness atoms only after per-successor safety checks
        // (constraints, invariants, action properties) succeed; when liveness
        // atoms may have observable effects (`defer_edges`), defer both
        // `successor` and `found` until the entire source expansion finishes
        // while releasing constraint-rejected store handles promptly via
        // `stage_state` (or dropping them when no action atoms exist).
        if self.has_live_eval() {
            let probe_tableau = self.should_probe_tableau_in_expand(in_model, new);
            if self.defer_edges {
                if in_model {
                    self.edge_pending.push(PendingEdge::State {
                        state: t.clone(),
                        fp,
                        action,
                        in_model: true,
                        is_new_in_model: probe_tableau,
                    });
                } else if let Some(atoms) = self.shared.probe_live_atoms.filter(|a| a.has_rejected_action_atoms()) {
                    if let Some(tok) = atoms.stage_state(&t) {
                        self.edge_pending.push(PendingEdge::RejectedStaged { tok, fp, action });
                    } else {
                        self.edge_pending.push(PendingEdge::State {
                            state: t.clone(),
                            fp,
                            action,
                            in_model: false,
                            is_new_in_model: false,
                        });
                    }
                }
            } else {
                self.record_edge_for_successor(task, &t, fp, action, in_model, probe_tableau)?;
            }
        }
        if let Some(f) = filter {
            if ordered && offer != OfferOutcome::Rejected {
                self.buffer_candidate(task, t.clone(), fp, action, idx, offer == OfferOutcome::GuaranteedWinner)?;
            }
            self.buffer_observed_successor(task, t, action, fp, depth, in_model, lr, f);
            return Ok(());
        }
        if ordered {
            if offer != OfferOutcome::Rejected {
                self.buffer_candidate(task, t, fp, action, idx, offer == OfferOutcome::GuaranteedWinner)?;
            }
        } else if let (true, Some(log)) = (in_model, lr) {
            self.shared.note_path(log, depth, &t, Some(action), self.path.clone());
            self.local.push_new(Task { state: t, log, depth }, fp);
        } else if !in_model {
            drop(t);
            if self.shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                self.park_for_store_gc(&[&task.state], false);
            }
        }
        Ok(())
    }

    /// Buffer a checked successor `t` for a buffering observer, deferring
    /// multi-worker queue publication until after `on_expanded` /
    /// `on_expanded_gc` while dropping constraint-rejected handles early when
    /// `filters_rejected` is enabled.
    #[allow(clippy::too_many_arguments)]
    fn buffer_observed_successor(
        &mut self,
        task: &Task<M::State>,
        t: M::State,
        action: u32,
        fp: u64,
        depth: u32,
        in_model: bool,
        lr: Option<LogRef>,
        f: &mut BufferedObs<'m, M::State>,
    ) {
        if f.filters_rejected && !in_model {
            if f.wants_staged {
                if let Some(tok) = f.o.stage_rejected(&t) {
                    f.rejected_staged.push(tok);
                    drop(t);
                } else {
                    self.obs_rejected.push(t);
                }
            } else {
                drop(t);
            }
            if self.shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                self.park_for_store_gc(&[&task.state], false);
            }
            return;
        }
        if f.defer_enqueue {
            if f.filters_rejected {
                self.obs_admitted.push((t, action, fp));
            } else {
                self.obs_pending.push((t, action));
            }
            if let (true, Some(log)) = (in_model, lr) {
                f.deferred.push(DeferredEnqueue::Push { log, depth, action, fp });
                f.deferred_queued += 1;
            } else {
                f.deferred.push(DeferredEnqueue::None);
            }
        } else if let (true, Some(log)) = (in_model, lr) {
            if f.filters_rejected {
                self.obs_admitted.push((t.clone(), action, fp));
            } else {
                self.obs_pending.push((t.clone(), action));
            }
            self.shared.note_path(log, depth, &t, Some(action), self.path.clone());
            self.local.push_new(Task { state: t, log, depth }, fp);
        } else if f.filters_rejected {
            self.obs_admitted.push((t, action, fp));
        } else {
            self.obs_pending.push((t, action));
        }
    }
}

/// Run worker `me`, with its leased history shard.
pub(super) fn run_worker<'s, 'm, M: Model>(
    shared: &'s Shared<'m, M>,
    me: usize,
    local: Local<'s, 'm, M::State>,
    shard: Shard<'m, M::State>,
) -> WorkerOut<'m, M::State> {
    live::with_worker(Some(me), || live::with_source(shared, || run_worker_in(shared, me, local, shard)))
}

/// `run_worker`, with the live statistics installed.
fn run_worker_in<'s, 'm, M: Model>(
    shared: &'s Shared<'m, M>,
    me: usize,
    local: Local<'s, 'm, M::State>,
    shard: Shard<'m, M::State>,
) -> WorkerOut<'m, M::State> {
    let born = Instant::now();
    let mut shard = shard;
    if let Err(e) = shard.log.unseal() {
        shared.fail(Outcome::Io(e.0), NO_PARENT);
    }
    let mut w = WorkerState::new(shared, me, local, shard);
    if shared.slots.len() > 1 {
        run_levels(&mut w);
        w.finish_order_failure();
    } else {
        // Exact BFS: level after level, each in FIFO order.
        loop {
            w.expand_level(false);
            if shared.control().stopped() {
                break;
            }
            if w.local.next_len() == 0 {
                if shared.model.stop_requested() {
                    shared.control().stop();
                    break;
                }
                if let Some(sl) = &shared.sweepline {
                    if !sl.advance_stratum_single(&mut w) {
                        break;
                    }
                    continue;
                }
                break;
            }
            if let Some(p) = shared.periodic.as_ref().filter(|p| p.due()) {
                w.deposit_roots(&[]);
                w.publish_history();
                p.check(shared);
                w.lease_history();
                w.take_roots();
                if shared.control().stopped() {
                    break;
                }
            }
            w.local.advance();
            if shared.checkpoint_due() {
                if shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                    w.park_for_store_gc(&[], false);
                }
                w.publish_history();
                w.checkpoint_part();
                shared.commit_checkpoint();
                w.lease_history();
            }
        }
    }
    w.flush_sweepline();
    w.leave_safepoints();
    w.take_roots();
    w.spill_logs(true);
    let left = w.retain_left();
    let archive = w.local.take_archive();
    if shared.retention.on {
        shared.model.caps().worker_end();
    }
    if shared.quiet {
        // (Only what the evaluation counted, as on the thread that called
        // the search.)
        stats::flush();
    } else {
        stats::worker_done(born.elapsed());
    }
    let cov = coverage::load(&w.slot.cov);
    WorkerOut {
        shard: w.shard,
        archive,
        outdegree: w.outdegree,
        left,
        generated: w.generated,
        level: w.level,
        level_start: w.level_start,
        cov,
        level_cov: w.level_cov,
        discarded_extra: w.discarded_extra,
        live_probe_error: w.live_probe.as_mut().and_then(LiveProbe::take_error),
    }
}

/// Test instrumentation: the workers that purged their own allocator heap
/// (`WorkerState::maybe_purge_local_heap`).
#[cfg(test)]
pub(in crate::explore) mod test_purges {
    use parking_lot::{Mutex, MutexGuard};

    static PURGED: Mutex<Vec<usize>> = Mutex::new(Vec::new());

    /// The records are process-wide (the workers of every test record here),
    /// while unit tests run in parallel: a test that reads them holds this
    /// lock, which clears them, so no other test's workers can record into it.
    static TEST_LOCK: Mutex<()> = Mutex::new(());

    pub(in crate::explore) fn lock() -> MutexGuard<'static, ()> {
        let guard = TEST_LOCK.lock();
        PURGED.lock().clear();
        guard
    }

    pub(in crate::explore) fn record(worker: usize) {
        PURGED.lock().push(worker);
    }

    /// The workers that purged since the last call, in order.
    pub(in crate::explore) fn take() -> Vec<usize> {
        std::mem::take(&mut *PURGED.lock())
    }
}

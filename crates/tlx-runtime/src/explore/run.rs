//! The phases of a search before and while its workers expand states:
//! preparation, the initial states and the worker scope (`super::search`
//! sequences them with the finalization in `super::finish`).
//!
//! `prepare` reads the options into the search's shared state (`Shared`);
//! `init` computes the initial states, or resumes from a resume point, or
//! adopts and recovers from a checkpoint; `workers` runs the monitors and
//! the workers of the first level in one scope, so that a panicking worker
//! releases the barrier and the safepoints (`Shared::abort`) and the
//! monitors stop before the panic propagates.

use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize};
use std::time::Instant;

use parking_lot::Mutex;

use super::checkpoint::{recover_phase, CkptRun};
use super::frontier::{Frontier, Local};
use super::history::History;
use super::levels::Levels;
use super::order::Order;
use super::por::PorCoordinator;
use super::relief::budget_monitor;
use super::resume::{resume_phase, BaseCounters, Retention};
use super::safepoint::Safepoint;
use super::sweepline::SweepLine;
use super::tracelog::TraceLog;
use super::worker::{run_worker, Slot, WorkerOut};
use super::{
    abort_on_panic, coverage, fp_set, init_phase, join_all, progress_monitor, InitResult, Options, Outcome, ParkedRoots, PathTable,
    SearchObserver, Shared, Start, Stats, NO_PARENT,
};
use crate::cache_mem;
use crate::io::SpillMode;
use crate::live;
use crate::mem::MemBudget;
use crate::model::Model;
use crate::stats;

/// A prepared search: the shared state its workers use, its statistics and
/// the run-scoped values its later phases need (`prepare`; `init` and
/// `workers` add to them and `finish::finalize` consumes them).
pub(super) struct Run<'m, M: Model> {
    pub(super) shared: Shared<'m, M>,
    /// The statistics of the run (empty until the phases fill them).
    pub(super) stats: Stats,
    /// The units per depth before the search started (`stats::levels_snapshot`).
    pub(super) levels0: Vec<u64>,
    /// The archive retains the states the search is done with
    /// (`Retention`): the workers take their parts with it.
    pub(super) archiving: bool,
    /// The search resumes from a resume point (`Start::Resume`): the states
    /// of the levels before it are not evaluated again.
    pub(super) resumed: bool,
    /// `Model::extra_generated` before the search: the states the model
    /// generated outside `successors` during it are the difference.
    pub(super) extra_at_start: u64,
    /// RAII guard marking the model's value store as GC-managed for this run.
    pub(super) _store_gc_guard: Option<Box<dyn std::any::Any + Send + Sync>>,
}

/// The first phase: read `opts` into the search's shared state and the
/// values its later phases need, without touching the model.
pub(super) fn prepare<'m, M: Model>(
    model: &'m M,
    opts: &'m Options,
    from: &Start<'_, M::State>,
    retain: bool,
    observer: Option<&'m dyn SearchObserver<M::State>>,
    start: Instant,
) -> Run<'m, M> {
    // (A quiet search leaves the run's statistics and caches alone.)
    let quiet = observer.is_some_and(|o| o.quiet());
    if !quiet {
        stats::set_names(model.action_names(), model.invariant_names(), model.action_property_names());
    }
    let levels0 = stats::levels_snapshot();
    if !quiet {
        stats::search_start(match from {
            Start::Resume(c) => Some(c.level()),
            Start::Init | Start::Recover(_) => None,
        });
    }
    let extra_at_start = model.extra_generated();
    let requested_workers = opts.workers.max(1);
    let base = match from {
        Start::Init => BaseCounters::none(),
        Start::Resume(c) => c.base.clone(),
        Start::Recover(r) => r.base().clone(),
    };
    let (base_generated, base_depth, base_outdegree) = (base.generated_after_init, base.depth, base.outdegree);
    let counting = opts.coverage;
    // (A resumed search records the edges of the levels before its resume
    // point after the search, expanding their states again.) Counting the
    // coverage with several workers, the representatives are chosen in BFS
    // order (`order`), and the behavior graph is recorded only when
    // `Caps::record_live_graph` holds (not under uncertified VIEW/SYMMETRY,
    // `-tlc` + SYMMETRY, or multi-worker `-coverage` + `representative_order`).
    // Online atom probing (`probe_live_atoms`) stays active whenever the model
    // has liveness atoms and the observer permits it, so BFS still halts
    // immediately on liveness atom evaluation errors without allocating edge
    // logs.
    //
    // Ordered multi-worker search (`Order`) defers next-level invariant checks
    // to `resolve_kept` at level end. When liveness atoms have observable side
    // effects (`TLCSet`, `PrintT`, ...), evaluating action/state atoms during
    // expansion would mutate state before `resolve_kept` checks invariants,
    // while buffering every concrete successor across a whole level is
    // unbounded in memory. Fall back to a single worker, which preserves exact
    // BFS representative order, `-coverage` attribution, and checkpoint/resume
    // compatibility while running all effectful probes strictly after per-state
    // safety checks with O(single-state) buffering.
    let caps = model.caps();
    let observer_allows_live = observer.is_none_or(|o| o.records_live_graph());
    let probe_live_atoms = caps.live_atoms.filter(|_| observer_allows_live);
    let would_record_graph =
        caps.record_live_graph && !(counting && requested_workers > 1 && model.representative_order()) && probe_live_atoms.is_some();
    let would_order = requested_workers > 1 && (counting || (model.representative_order() && !would_record_graph));
    // Check `caps.live_atoms` before observer filtering so `LiveErrors` replay
    // (which sets `records_live_graph() == false` and evaluates liveness atoms
    // itself in `on_expanded_gc`) also uses 1 worker rather than running
    // effectful atoms before `Order::resolve_kept` checks invariants.
    let nworkers = if would_order && caps.live_atoms.is_some_and(|a| a.has_effects()) { 1 } else { requested_workers };
    let live_atoms =
        if !caps.record_live_graph || (counting && nworkers > 1 && model.representative_order()) { None } else { probe_live_atoms };
    let resumed = matches!(from, Start::Resume(_));
    // (Under uncertified VIEW/SYMMETRY or compatibility mode, not when
    // recording the behavior graph, which liveness does not use then.
    // Lean-certified equivariant reductions return `representative_order() == false`
    // and bypass per-level candidate buffering unless `-coverage` is active.)
    let order = (nworkers > 1 && (counting || model.representative_order() && live_atoms.is_none())).then(|| Order::new(nworkers));
    if let (Some(o), SpillMode::Always) = (&order, opts.spill.mode()) {
        o.spill(true);
    }
    // The coverage counters: per worker, generated and distinct per action.
    let cov_len = if counting { 2 * model.action_names().len() } else { 0 };
    let mut cov_base = vec![0; cov_len];
    if counting {
        coverage::add(&mut cov_base, &base.coverage);
    }
    // (Checkpoints need a way to write the states.)
    let ckpt = opts.checkpoint.clone().filter(|_| model.caps().format.is_some()).map(|c| CkptRun::new(c, nworkers, extra_at_start));
    let store_gc = model.caps().gc;
    let n_actions = model.action_names().len();
    let base_reduction_compatible = matches!(from, Start::Init)
        && observer.is_none()
        && caps.live_atoms.is_none()
        && opts.checkpoint.is_none()
        && !opts.continue_on_violation
        && !opts.coverage
        && !model.representative_order()
        && !model.uses_trace();
    let por = model
        .transition_por()
        .filter(|_| base_reduction_compatible && (1..=crate::model::MAX_POR_ACTIONS).contains(&n_actions))
        .map(|tp| PorCoordinator::new(tp, n_actions, model.coarse_fingerprint(), opts));
    // When both `progress_measure()` and `transition_por()` are present,
    // disable sweep-line so `PorTable` state entries are never evicted mid-run.
    let sweepline = model
        .progress_measure()
        .filter(|_| por.is_none() && base_reduction_compatible)
        .map(|pm| SweepLine::new(pm, nworkers, caps.format, opts.queue, &opts.spill, store_gc.is_some()));
    let store_gc_guard = store_gc.map(|gc| gc.enter_scope());
    let mut frontier = Frontier::new(nworkers, model.caps().format, opts.queue, &opts.spill);
    if sweepline.is_some() {
        frontier = frontier.with_mixed_depth_objects();
    }
    let shared = Shared {
        model,
        opts,
        observer,
        quiet,
        halted: AtomicBool::new(false),
        seen: fp_set(opts),
        frontier,
        safepoint: Safepoint::new(nworkers),
        slots: (0..nworkers).map(|_| Slot { cov: (0..cov_len).map(|_| AtomicU64::new(0)).collect(), ..Slot::default() }).collect(),
        init_generated: AtomicU64::new(0),
        init_distinct: AtomicU64::new(0),
        start,
        failure: Mutex::new(None),
        continued: Mutex::new(Vec::new()),
        levels: Levels::new(nworkers),
        order,
        retention: Retention::new(retain && sweepline.is_none() && por.is_none()),
        budget: MemBudget::new(opts.maxmem),
        base_generated,
        base_depth,
        base_outdegree,
        safepoint_every: opts.safepoint_every,
        live_atoms,
        probe_live_atoms,
        live_atom_failed: AtomicBool::new(false),
        init_live_error: Mutex::new(None),
        periodic: live_atoms.filter(|a| observer.is_none() && a.live_input().is_some()).map(|_| super::periodic::Periodic::new()),
        live_pre: Mutex::new(Vec::new()),
        live_pre_edges: Mutex::new(super::PreEdges::Pending),
        spill_logs: AtomicBool::new(opts.spill.mode() == SpillMode::Always),
        spill_edges: AtomicBool::new(opts.spill.mode() == SpillMode::Always),
        ckpt,
        history: Mutex::new(History::new()),
        cov_base,
        paths: model.uses_trace().then(|| Mutex::new(PathTable::default())),
        store_gc,
        gc_roots: (0..nworkers).map(|_| Mutex::new(ParkedRoots::default())).collect(),
        mid_task_parked: AtomicUsize::new(0),
        store_gc_epoch: AtomicU64::new(0),
        store_gc_drop_archive: AtomicBool::new(false),
        store_gc_in_flight: AtomicBool::new(false),
        store_gc_archive_live: AtomicUsize::new(0),
        sweepline,
        por,
    };

    // Clear prior pressure shrink steps.
    if !quiet {
        cache_mem::reset_pressure();
    }
    if opts.spill.mode() == SpillMode::Always {
        // (Testing: the segments of the queue and the archive go to disk
        // from the start.)
        shared.frontier.squeeze(true);
        shared.frontier.spill_queue(true);
        if let Some(sl) = &shared.sweepline {
            sl.staging.squeeze(true);
            sl.staging.spill_on(true);
        }
        if shared.retention.on {
            shared.frontier.spill_archive();
        }
    }
    // (A budget too small from the start applies its stages at once: one
    // per call, as the monitor does every period.)
    for _ in 0..5 {
        shared.relieve();
    }
    let archiving = shared.retention.on && !shared.retention.off();
    Run { shared, stats: Stats::default(), levels0, archiving, resumed, extra_at_start, _store_gc_guard: store_gc_guard }
}

/// The second phase: the initial states (checked and queued in `seed`), or
/// the states of the resume point, or those of the checkpoint the search
/// recovers from. Err: an error while computing the initial states, which
/// reports the statistics so far and no behavior.
pub(super) fn init<'m, M: Model>(
    shared: &Shared<'m, M>,
    seed: &mut Local<'_, 'm, M::State>,
    stats: &mut Stats,
    from: Start<'_, M::State>,
) -> InitResult {
    match from {
        Start::Resume(c) => resume_phase(shared, seed, stats, c),
        Start::Recover(r) => {
            // (The recovered checkpoint goes when this run ends, as its own;
            // the metadir is locked first: another run may use it.)
            match shared.ckpt.as_ref().map_or(Ok(()), |c| c.ck.adopt(&shared.opts.spill)) {
                Ok(()) => {
                    let r = recover_phase(shared, seed, stats, r);
                    stats::add_secs("recovery from a checkpoint", shared.start.elapsed());
                    r
                }
                Err(e) => Ok((Vec::new(), Some((Outcome::Io(e), NO_PARENT)))),
            }
        }
        Start::Init => {
            let r = live::with_source(shared, || init_phase(shared, seed, stats));
            if !shared.quiet {
                stats::add_secs("initial states", shared.start.elapsed());
            }
            r
        }
    }
}

/// The third phase: the monitors and the workers of the first level in one
/// scope. `seed` is worker 0's queue, filled by `init` with the first
/// level; the other workers take theirs from the frontier.
pub(super) fn workers<'m, M: Model>(
    run: &Run<'m, M>,
    mut seed: Local<'_, 'm, M::State>,
    init_logs: Vec<TraceLog>,
) -> Vec<WorkerOut<'m, M::State>> {
    let shared = &run.shared;
    let archiving = run.archiving;
    let opts = shared.opts;
    let nworkers = shared.slots.len();
    if shared.budget.limited() {
        // Evaluating the initial states may have built large values (e.g. the
        // set an `x \in S` enumerates), freed by now: return their memory
        // before the workers allocate theirs.
        crate::mem::purge();
    }
    // The first level, expanded by all workers (unless init/resume/recover
    // or a pre-search observer already stopped the search).
    seed.advance();
    let already_stopped = shared.control().stopped();
    if already_stopped {
        shared.levels.mark_done();
    }
    let monitor_done = tlx_base::par::Done::new();
    // Existing shard IDs remain stable when the worker count changes.
    shared.history.lock().prepare(init_logs, nworkers, shared.live_atoms, opts.queue.seg_bytes);
    let mut seed = Some(seed);
    std::thread::scope(|sc| {
        let monitor_done = &monitor_done;
        if !already_stopped {
            if let Some(p) = &opts.progress {
                tlx_base::stack::spawn_default(sc, move || progress_monitor(shared, p, monitor_done));
            }
            if let (Some(c), true) = (&opts.coverage_report, opts.coverage) {
                tlx_base::stack::spawn_default(sc, move || coverage::coverage_monitor(shared, c, monitor_done));
            }
            if shared.budget.limited() {
                tlx_base::stack::spawn_default(sc, move || budget_monitor(shared, monitor_done));
            }
        }
        let handles: Vec<_> = (0..nworkers)
            .map(|id| {
                let local = if id == 0 { seed.take().unwrap() } else { shared.frontier.local(id, archiving) };
                let shard = shared.history.lock().take(id);
                tlx_base::stack::spawn_eval(sc, move || abort_on_panic(|| shared.abort(), || run_worker(shared, id, local, shard)))
            })
            .collect();
        // A panicking worker (e.g. a TLX_PARANOID mismatch) stops the
        // others; the monitor stops before the panic propagates.
        let outs = join_all(handles, || monitor_done.set());
        monitor_done.set();
        outs
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ModelError;

    struct StubModel {
        coarse: bool,
        rep_order: bool,
        has_live: bool,
        record_live_graph: bool,
        live_effects: bool,
    }

    impl StubModel {
        fn plain(coarse: bool, rep_order: bool) -> Self {
            Self { coarse, rep_order, has_live: false, record_live_graph: true, live_effects: false }
        }
    }

    impl crate::explore::AtomBits<u64> for StubModel {
        fn state(&self, _s: &u64, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            Ok(vec![0])
        }
        fn action(&self, _s: &u64, _t: &u64) -> Result<Vec<u64>, ModelError> {
            Ok(vec![0])
        }
        fn has_effects(&self) -> bool {
            self.live_effects
        }
    }

    impl Model for StubModel {
        type State = u64;
        crate::model_without_checks!(but coarse_fingerprint);
        fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
            out(0);
            Ok(())
        }
        fn successors(&self, _s: &u64, _out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
            Ok(())
        }
        fn fingerprint(&self, s: &u64) -> u64 {
            *s
        }
        fn coarse_fingerprint(&self) -> bool {
            self.coarse
        }
        fn representative_order(&self) -> bool {
            self.rep_order
        }
        fn check_invariants(&self, _s: &u64) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &u64) -> String {
            s.to_string()
        }
        fn caps(&self) -> crate::Caps<'_, u64> {
            crate::Caps {
                live_atoms: self.has_live.then_some(self as _),
                record_live_graph: self.record_live_graph,
                ..crate::Caps::default()
            }
        }
    }

    #[test]
    fn prepare_gates_order_on_representative_order_and_coverage() {
        let now = Instant::now();
        let equivariant = StubModel::plain(true, false);
        let base_opts = Options { workers: 4, fp: crate::FpConfig::fixed(64), ..Default::default() };
        let run = prepare(&equivariant, &base_opts, &Start::Init, false, None, now);
        assert!(run.shared.order.is_none(), "certified equivariant model must bypass Order");

        let cov_opts = Options { coverage: true, ..base_opts.clone() };
        let run_cov = prepare(&equivariant, &cov_opts, &Start::Init, false, None, now);
        assert!(run_cov.shared.order.is_some(), "-coverage must retain Order even when representative_order is false");

        let uncertified = StubModel::plain(true, true);
        let run_uncert = prepare(&uncertified, &base_opts, &Start::Init, false, None, now);
        assert!(run_uncert.shared.order.is_some(), "representative_order == true must construct Order");
    }

    #[test]
    fn prepare_clamps_effectful_ordered_live_probes_to_single_worker() {
        let now = Instant::now();
        let base_opts = Options { workers: 4, fp: crate::FpConfig::fixed(64), ..Default::default() };
        let cov_opts = Options { coverage: true, ..base_opts.clone() };

        // Pure coarse probe stays parallel with Order.
        let pure_coarse = StubModel { coarse: true, rep_order: true, has_live: true, record_live_graph: false, live_effects: false };
        let r = prepare(&pure_coarse, &base_opts, &Start::Init, false, None, now);
        assert_eq!(r.shared.slots.len(), 4);
        assert!(r.shared.order.is_some());
        assert!(r.shared.probe_live_atoms.is_some());

        // Effectful coarse probe clamps to 1 worker (bypassing Order) while retaining online probing.
        let eff_coarse = StubModel { live_effects: true, ..pure_coarse };
        let r = prepare(&eff_coarse, &base_opts, &Start::Init, false, None, now);
        assert_eq!(r.shared.slots.len(), 1);
        assert!(r.shared.order.is_none());
        assert!(r.shared.probe_live_atoms.is_some());

        // Effectful non-coarse with -coverage clamps to 1 worker while keeping graph recording.
        let eff_plain = StubModel { coarse: false, rep_order: false, has_live: true, record_live_graph: true, live_effects: true };
        let r_cov = prepare(&eff_plain, &cov_opts, &Start::Init, false, None, now);
        assert_eq!(r_cov.shared.slots.len(), 1);
        assert!(r_cov.shared.order.is_none());
        assert!(r_cov.shared.live_atoms.is_some());

        // Effectful non-coarse without -coverage does not use Order and stays parallel.
        let r_par = prepare(&eff_plain, &base_opts, &Start::Init, false, None, now);
        assert_eq!(r_par.shared.slots.len(), 4);
        assert!(r_par.shared.order.is_none());
        assert!(r_par.shared.live_atoms.is_some());

        // Replay observer (`records_live_graph() == false`, like `LiveErrors`) still
        // clamps to 1 worker on effectful coarse models without enabling duplicate probes.
        struct ReplayObs;
        impl SearchObserver<u64> for ReplayObs {
            fn records_live_graph(&self) -> bool {
                false
            }
        }
        let r_obs = prepare(&eff_coarse, &base_opts, &Start::Init, false, Some(&ReplayObs), now);
        assert_eq!(r_obs.shared.slots.len(), 1);
        assert!(r_obs.shared.order.is_none());
        assert!(r_obs.shared.probe_live_atoms.is_none());
        assert!(r_obs.shared.live_atoms.is_none());
    }

    #[test]
    fn prepare_gates_sweepline_on_compatible_modes() {
        struct PmModel {
            inner: StubModel,
            uses_trace: bool,
        }
        impl crate::ProgressMeasure<u64> for PmModel {
            fn progress(&self, s: &u64) -> Result<u32, ModelError> {
                Ok(*s as u32)
            }
        }
        impl Model for PmModel {
            type State = u64;
            crate::model_without_checks!(but coarse_fingerprint);
            fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
                self.inner.init_states(out)
            }
            fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
                self.inner.successors(s, out)
            }
            fn fingerprint(&self, s: &u64) -> u64 {
                self.inner.fingerprint(s)
            }
            fn coarse_fingerprint(&self) -> bool {
                self.inner.coarse_fingerprint()
            }
            fn representative_order(&self) -> bool {
                self.inner.representative_order()
            }
            fn uses_trace(&self) -> bool {
                self.uses_trace
            }
            fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
                self.inner.check_invariants(s)
            }
            fn invariant_names(&self) -> &[String] {
                self.inner.invariant_names()
            }
            fn action_names(&self) -> &[String] {
                self.inner.action_names()
            }
            fn render(&self, s: &u64) -> String {
                self.inner.render(s)
            }
            fn caps(&self) -> crate::Caps<'_, u64> {
                self.inner.caps()
            }
            fn progress_measure(&self) -> Option<&dyn crate::ProgressMeasure<u64>> {
                Some(self)
            }
        }

        let now = Instant::now();
        let base_opts = Options { workers: 4, fp: crate::FpConfig::fixed(64), ..Default::default() };

        // Plain safety model without progress_measure stays standard BFS.
        let plain = StubModel::plain(false, false);
        assert!(prepare(&plain, &base_opts, &Start::Init, false, None, now).shared.sweepline.is_none());

        // Eligible model activates sweep-line and disables retention even when `retain = true`.
        let eligible = PmModel { inner: StubModel::plain(true, false), uses_trace: false };
        let run = prepare(&eligible, &base_opts, &Start::Init, true, None, now);
        assert!(run.shared.sweepline.is_some());
        assert!(!run.archiving, "sweep-line must disable layout-miss archive retention");

        // Incompatible options / capabilities bypass sweep-line.
        let cont_opts = Options { continue_on_violation: true, ..base_opts.clone() };
        assert!(prepare(&eligible, &cont_opts, &Start::Init, false, None, now).shared.sweepline.is_none());

        let cov_opts = Options { coverage: true, ..base_opts.clone() };
        assert!(prepare(&eligible, &cov_opts, &Start::Init, false, None, now).shared.sweepline.is_none());

        let ckpt_opts = Options { checkpoint: Some(crate::Checkpointer::new(crate::CheckpointConfig::default())), ..base_opts.clone() };
        assert!(prepare(&eligible, &ckpt_opts, &Start::Init, false, None, now).shared.sweepline.is_none());

        let rep = PmModel { inner: StubModel::plain(true, true), uses_trace: false };
        assert!(prepare(&rep, &base_opts, &Start::Init, false, None, now).shared.sweepline.is_none());

        let live = PmModel {
            inner: StubModel { coarse: false, rep_order: false, has_live: true, record_live_graph: true, live_effects: false },
            uses_trace: false,
        };
        assert!(prepare(&live, &base_opts, &Start::Init, false, None, now).shared.sweepline.is_none());

        let trace_m = PmModel { inner: StubModel::plain(false, false), uses_trace: true };
        assert!(prepare(&trace_m, &base_opts, &Start::Init, false, None, now).shared.sweepline.is_none());

        struct DummyObs;
        impl SearchObserver<u64> for DummyObs {}
        assert!(prepare(&eligible, &base_opts, &Start::Init, false, Some(&DummyObs), now).shared.sweepline.is_none());
    }

    #[test]
    fn prepare_gates_por_on_compatible_modes() {
        struct PorModel {
            inner: StubModel,
            actions: Vec<String>,
            uses_trace: bool,
            with_progress: bool,
            coarse_sleep_safe: bool,
        }
        impl crate::TransitionPor<u64> for PorModel {
            fn select_actions(&self, _s: &u64) -> Result<crate::PorSelection, ModelError> {
                Ok(crate::PorSelection { stubborn_mask: u64::MAX, requires_cycle_proviso: false })
            }
            fn independent_with(&self, _action: u32) -> u64 {
                0
            }
            fn sleep_set_coarse_safe(&self) -> bool {
                self.coarse_sleep_safe
            }
        }
        impl crate::ProgressMeasure<u64> for PorModel {
            fn progress(&self, s: &u64) -> Result<u32, ModelError> {
                Ok(*s as u32)
            }
        }
        impl Model for PorModel {
            type State = u64;
            crate::model_without_checks!(but coarse_fingerprint);
            fn init_states(&self, out: &mut dyn FnMut(u64)) -> Result<(), ModelError> {
                self.inner.init_states(out)
            }
            fn successors(&self, s: &u64, out: &mut dyn FnMut(u64, u32) -> bool) -> Result<(), ModelError> {
                self.inner.successors(s, out)
            }
            fn fingerprint(&self, s: &u64) -> u64 {
                self.inner.fingerprint(s)
            }
            fn coarse_fingerprint(&self) -> bool {
                self.inner.coarse_fingerprint()
            }
            fn representative_order(&self) -> bool {
                self.inner.representative_order()
            }
            fn uses_trace(&self) -> bool {
                self.uses_trace
            }
            fn check_invariants(&self, s: &u64) -> Result<Option<usize>, ModelError> {
                self.inner.check_invariants(s)
            }
            fn invariant_names(&self) -> &[String] {
                self.inner.invariant_names()
            }
            fn action_names(&self) -> &[String] {
                &self.actions
            }
            fn render(&self, s: &u64) -> String {
                self.inner.render(s)
            }
            fn caps(&self) -> crate::Caps<'_, u64> {
                self.inner.caps()
            }
            fn progress_measure(&self) -> Option<&dyn crate::ProgressMeasure<u64>> {
                self.with_progress.then_some(self as _)
            }
            fn transition_por(&self) -> Option<&dyn crate::TransitionPor<u64>> {
                Some(self)
            }
        }

        let mk_actions = |n: usize| (0..n).map(|i| format!("A{i}")).collect::<Vec<_>>();
        let now = Instant::now();
        let base_opts = Options { workers: 4, fp: crate::FpConfig::fixed(64), ..Default::default() };

        // Plain model without transition_por allocates no PorCoordinator.
        let plain = StubModel::plain(false, false);
        assert!(prepare(&plain, &base_opts, &Start::Init, false, None, now).shared.por.is_none());

        // Eligible model (including certified equivariant symmetry: coarse=true, rep_order=false)
        // activates POR, disables retention, disables sweep-line when both are present, and
        // disables coarse sleep-set propagation by default unless `sleep_set_coarse_safe()` is true.
        let eligible = PorModel {
            inner: StubModel::plain(true, false),
            actions: mk_actions(4),
            uses_trace: false,
            with_progress: true,
            coarse_sleep_safe: false,
        };
        let run = prepare(&eligible, &base_opts, &Start::Init, true, None, now);
        assert!(run.shared.por.is_some());
        assert!(run.shared.por.as_ref().unwrap().allocated_bytes() > 0);
        assert!(!run.shared.por.as_ref().unwrap().sleep_enabled(), "coarse fingerprint must disable sleep sets by default");
        assert!(run.shared.sweepline.is_none(), "POR must disable sweep-line so PorTable is never evicted mid-run");
        assert!(!run.archiving, "POR must disable layout-miss archive retention");

        let coarse_opt_in = PorModel { coarse_sleep_safe: true, ..eligible };
        let run_opt_in = prepare(&coarse_opt_in, &base_opts, &Start::Init, false, None, now);
        assert!(run_opt_in.shared.por.as_ref().unwrap().sleep_enabled(), "explicit sleep_set_coarse_safe opts into coarse sleep sets");

        // Boundary action counts: 0 and 65 bypass POR; 64 activates POR with u64::MAX mask.
        let zero_act = PorModel {
            inner: StubModel::plain(false, false),
            actions: mk_actions(0),
            uses_trace: false,
            with_progress: false,
            coarse_sleep_safe: false,
        };
        assert!(prepare(&zero_act, &base_opts, &Start::Init, false, None, now).shared.por.is_none());

        let max_act = PorModel {
            inner: StubModel::plain(false, false),
            actions: mk_actions(64),
            uses_trace: false,
            with_progress: false,
            coarse_sleep_safe: false,
        };
        let run64 = prepare(&max_act, &base_opts, &Start::Init, false, None, now);
        assert_eq!(run64.shared.por.as_ref().map(|p| p.full_mask()), Some(u64::MAX));
        assert!(run64.shared.por.as_ref().unwrap().sleep_enabled(), "exact fingerprint enables sleep sets");

        let over_act = PorModel {
            inner: StubModel::plain(false, false),
            actions: mk_actions(65),
            uses_trace: false,
            with_progress: false,
            coarse_sleep_safe: false,
        };
        assert!(prepare(&over_act, &base_opts, &Start::Init, false, None, now).shared.por.is_none());

        // Incompatible options / capabilities bypass POR cleanly.
        let eligible = PorModel {
            inner: StubModel::plain(true, false),
            actions: mk_actions(4),
            uses_trace: false,
            with_progress: true,
            coarse_sleep_safe: false,
        };
        let cont_opts = Options { continue_on_violation: true, ..base_opts.clone() };
        assert!(prepare(&eligible, &cont_opts, &Start::Init, false, None, now).shared.por.is_none());

        let cov_opts = Options { coverage: true, ..base_opts.clone() };
        assert!(prepare(&eligible, &cov_opts, &Start::Init, false, None, now).shared.por.is_none());

        let ckpt_opts = Options { checkpoint: Some(crate::Checkpointer::new(crate::CheckpointConfig::default())), ..base_opts.clone() };
        assert!(prepare(&eligible, &ckpt_opts, &Start::Init, false, None, now).shared.por.is_none());

        let rep = PorModel {
            inner: StubModel::plain(true, true),
            actions: mk_actions(4),
            uses_trace: false,
            with_progress: false,
            coarse_sleep_safe: false,
        };
        assert!(prepare(&rep, &base_opts, &Start::Init, false, None, now).shared.por.is_none());

        let live = PorModel {
            inner: StubModel { coarse: false, rep_order: false, has_live: true, record_live_graph: true, live_effects: false },
            actions: mk_actions(4),
            uses_trace: false,
            with_progress: false,
            coarse_sleep_safe: false,
        };
        assert!(prepare(&live, &base_opts, &Start::Init, false, None, now).shared.por.is_none());

        let trace_m = PorModel {
            inner: StubModel::plain(false, false),
            actions: mk_actions(4),
            uses_trace: true,
            with_progress: false,
            coarse_sleep_safe: false,
        };
        assert!(prepare(&trace_m, &base_opts, &Start::Init, false, None, now).shared.por.is_none());

        struct DummyObs;
        impl SearchObserver<u64> for DummyObs {}
        assert!(prepare(&eligible, &base_opts, &Start::Init, false, Some(&DummyObs), now).shared.por.is_none());
    }
}

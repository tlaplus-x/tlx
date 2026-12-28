//! The finalization of a search (`super::search` runs it after
//! `super::run::workers`): reduce the workers' results into the statistics,
//! take the first failure, rebuild its trace, retain a resume point and
//! build the behavior graph of a complete search (`live_graph_of`).
//!
//! The failure precedence is the one the search relied on: the first
//! failure a worker recorded, else a write that failed after the workers'
//! last check, else a failure of the graph's own building (an atom on a
//! state of the levels before a resume point, or reading its spilled edge
//! logs back).

use std::sync::atomic::Ordering;
use std::time::Instant;

use super::edges::{self, liveness_memory_error, AtomBits, LiveGraph};
use super::history::History;
use super::resume::{record_archived, resume_point, Pre};
use super::run::Run;
use super::tracelog::{rebuild_trace, TraceBuild, TraceLog, NO_PARENT};
use super::worker::WorkerOut;
use super::{
    ContinuedRecord, ContinuedViolation, Failure, Options, Outcome, OutdegreeHist, PreEdges, Report, ResumePoint, Shared, Stats, TraceStep,
};
use crate::io::IoError;
use crate::live;
use crate::mem::Stage;
use crate::model::{Model, ModelError};
use crate::stats;

/// The last phase: the results of a search whose workers have stopped
/// (`outs`). `in_init`: it failed while computing (or checking) the initial
/// states.
pub(super) fn finalize<'m, M: Model>(
    run: Run<'m, M>,
    mut outs: Vec<WorkerOut<'m, M::State>>,
    in_init: bool,
) -> (Report<M::State>, Option<ResumePoint<M::State>>) {
    let Run { shared, mut stats, levels0, resumed, extra_at_start, _store_gc_guard, .. } = run;
    let start = shared.start;
    let model = shared.model;
    let opts = shared.opts;
    let observer = shared.observer;
    let quiet = shared.quiet;
    let counting = opts.coverage;
    let live_atoms = shared.live_atoms;
    let probe_live_atoms = shared.probe_live_atoms;
    let nworkers = shared.slots.len();
    let base_outdegree = shared.base_outdegree.clone();
    let mut outdegree = base_outdegree.clone();
    for o in &outs {
        stats.left += o.left as u64;
        outdegree.merge(&o.outdegree);
    }
    if let Some(sl) = &shared.sweepline {
        outdegree.merge(&sl.finish_outdegree());
    }
    stats.left += shared.sweepline_queued();
    stats.outdegree = outdegree.summary();

    let discarded_extra: u64 = outs.iter().map(|o| o.discarded_extra).sum();
    let extra = (model.extra_generated() - extra_at_start).saturating_sub(discarded_extra);
    stats.generated = stats.init_generated + shared.worker_generated() + extra;
    let coverage = counting.then(|| shared.coverage());
    stats.distinct = shared.total_distinct();
    stats.depth = if in_init { u32::from(stats.generated > 0) } else { shared.depth() as u32 };

    let mut failure = shared.failure.lock().take();
    if let (None, Some(e)) = (&failure, opts.spill.error()) {
        // (A write that failed after the workers' last check.)
        failure = Some((Outcome::Io(e.0), NO_PARENT));
    }
    if matches!(failure, Some((Outcome::FpSetFull { .. }, _))) && shared.budget.limited() && !opts.fp.fixed {
        // (Full at the limit the budget sets.)
        shared.budget.reach(Stage::FpSet);
    }
    // The liveness edges: of a complete search, or of one stopped by
    // `TLCSet("exit", TRUE)` (TLC checks the graph of the states it
    // expanded then); the graph is built below, once the search's
    // structures are freed.
    let exited = model.stop_requested();
    for out in &mut outs {
        shared.history.lock().put(std::mem::take(&mut out.shard));
    }
    let history = std::mem::replace(&mut *shared.history.lock(), History::new());
    let (logs, mut edges, all_edges) = history.into_parts();
    // (A quiet search's results only if its observer wants them.)
    let results = !quiet || observer.is_some_and(|o| o.complete_results());
    let live_witness = shared.periodic.as_ref().and_then(|p| p.witness.lock().take());
    let live_atom_failed = shared.live_atom_failed();
    let init_live_error = shared.take_init_live_error();
    let pre = std::mem::take(&mut *shared.live_pre.lock());
    let pre_edges = std::mem::replace(&mut *shared.live_pre_edges.lock(), PreEdges::Pending);
    let probe_errors: Vec<ModelError> = outs.iter_mut().filter_map(|o| o.live_probe_error.take()).collect();
    let pre_edges_failed = matches!(pre_edges, PreEdges::Failed(_));
    let any_live_error =
        live_atom_failed || init_live_error.is_some() || pre_edges_failed || !probe_errors.is_empty() || edges.iter().any(|e| e.failed());
    let graph_wanted = live_atoms.is_some()
        && live_witness.is_none()
        && failure.is_none()
        && !in_init
        && (stats.left == 0 || exited)
        && results
        && !shared.halted.load(Ordering::Relaxed)
        && !live_atom_failed;
    let build_graph = graph_wanted && all_edges && !any_live_error;
    // (The first worker's error: with several workers, TLC's would be
    // whichever fails first, too. Also propagate a non-interrupting liveness
    // atom error that halted primary BFS early with `stats.left > 0`, whether
    // behavior-graph recording or probe-only mode was active.)
    let live_error_wanted = probe_live_atoms.is_some()
        && live_witness.is_none()
        && failure.is_none()
        && !in_init
        && results
        && (live_atom_failed || ((stats.left == 0 || exited) && !shared.halted.load(Ordering::Relaxed)));
    let mut live_error = if live_error_wanted { take_live_error(&mut edges, probe_errors, init_live_error, &pre_edges) } else { None };
    // (Not after a resume, or a recovery that still owes pre-resume edges:
    // the levels before the resume point were expanded by an earlier search
    // without recording their liveness atoms.)
    let live_atoms_ok = live_atoms.is_some() && !resumed && pre.is_empty() && !in_init && all_edges && !any_live_error;
    let resumable = matches!(failure, Some((Outcome::Error(ref e), _)) if model.caps().resumes(e))
        && !in_init
        && shared.retention.on
        && !shared.retention.off()
        && extra == 0
        && outs.iter().all(|o| o.archive.is_some());
    let logs_spilled: usize = logs.iter().map(|l| l.spilled_blocks()).sum();
    let mem = search_memory(&shared, levels0, &logs, &outs);
    let mut continued_records = std::mem::take(&mut *shared.continued.lock());
    let (mut continued, cont_io, cont_store_full) = if !resumable && results && !continued_records.is_empty() {
        rebuild_continued(model, &shared, &logs, std::mem::take(&mut continued_records))
    } else {
        (Vec::new(), None, false)
    };
    let (mut outcome, trace, mut trace_note, primary_store_full) =
        failure_report(model, &shared, &logs, failure, results, resumable, &continued);
    if matches!(outcome, Outcome::Ok) {
        if let Some(io) = cont_io {
            outcome = Outcome::Io(io);
        }
    }
    let trace_store_full = primary_store_full || cont_store_full;
    let resume = resumable.then(|| keep_resume(&shared, &stats, &base_outdegree, opts, logs, outs, continued_records));
    report_memory(&shared, mem, resume.is_some(), logs_spilled);
    // The search ended (it was not killed): its checkpoint goes, unless the
    // model stopped on a recoverable resource limit (e.g. value-store budget),
    // trace reconstruction exhausted the store, the search is restarting after
    // a layout miss, or the caller deferred cleanup until post-search liveness
    // checking and replay complete.
    let interrupted = matches!(&outcome, Outcome::Error(e) if model.caps().interrupts(e));
    if let Some(c) = &opts.checkpoint {
        let keep = model.caps().keep_checkpoint() || trace_store_full;
        if keep {
            let kept = c.keep_last();
            if trace_store_full && kept {
                if let Some(note) = &mut trace_note {
                    note.push_str(", recovering the last checkpoint, which is kept");
                }
                for cv in &mut continued {
                    if let Some(note) = &mut cv.trace_note {
                        if note.starts_with("trace cannot be reconstructed:") {
                            note.push_str(", recovering the last checkpoint, which is kept");
                        }
                    }
                }
            }
        }
        if !c.finish_deferred() && (keep || !interrupted) {
            c.finish();
        }
    }
    // The search's structures (fingerprint set, queues, archive, trace
    // logs) are not needed by liveness: freed before it builds its graph.
    drop(shared);
    let mut live_graph = None;
    if let (Some(atoms), true) = (live_atoms, build_graph) {
        match live_graph_of(model, atoms, edges, pre, pre_edges, nworkers, opts, exited, &continued) {
            Ok(g) => live_graph = g,
            Err(LiveStop::Atom(e)) => live_error = Some(e),
            // (Reading spilled edge logs back failed: the run fails, as
            // when the search's own IO fails.)
            Err(LiveStop::Io(e)) => outcome = Outcome::Io(e.0),
        }
    } else {
        drop((edges, pre, pre_edges));
    }
    drop(_store_gc_guard);
    // Pending requests can hold the last spill directory lease even when
    // exploration stops on a violation. Release them before returning.
    opts.spill.wait_for_writes();
    opts.spill.wait_for_reads();
    if matches!(outcome, Outcome::Ok) && live_error.is_none() {
        if let Some(e) = opts.spill.error() {
            outcome = Outcome::Io(e.0);
        }
    }
    (
        Report {
            stats,
            outcome,
            trace,
            trace_note,
            trace_store_full,
            continued,
            elapsed: start.elapsed(),
            in_init,
            live_graph,
            live_witness,
            live_error,
            live_atoms_ok,
            coverage,
        },
        resume,
    )
}

/// Extract the first liveness atom error across worker `EdgeRec`s, probe-only
/// worker outputs, `init_phase`, and `PreEdges::Failed`, preferring a genuine
/// evaluation error over a non-restartable compiled layout miss so an
/// early-halted BFS never downgrades to layout-miss fallback on a truncated
/// state space.
fn take_live_error<S>(
    edges: &mut [edges::EdgeRec<'_, S>],
    probe_errors: Vec<ModelError>,
    init_err: Option<ModelError>,
    pre_edges: &PreEdges<'_, S>,
) -> Option<ModelError> {
    let pre_err = match pre_edges {
        PreEdges::Failed(e) => Some(e.clone()),
        PreEdges::Pending | PreEdges::Ready(_) => None,
    };
    let mut miss = None;
    for e in edges.iter_mut().filter_map(|e| e.take_error()).chain(probe_errors).chain(init_err).chain(pre_err) {
        if !e.is_layout_miss() {
            return Some(e);
        }
        miss.get_or_insert(e);
    }
    miss
}

/// Reconstruct traces for all continued violations (`-continue`) recorded
/// during the search, keeping previously rebuilt traces rooted across GC.
fn rebuild_continued<'m, M: Model>(
    model: &'m M,
    shared: &Shared<'m, M>,
    logs: &[TraceLog],
    records: Vec<ContinuedRecord<M::State>>,
) -> (Vec<ContinuedViolation<M::State>>, Option<String>, bool) {
    let replay_gc = shared.store_gc;
    let snapshot = model.coarse_fingerprint().then(|| live::Source::snapshot(shared));
    let mut out: Vec<ContinuedViolation<M::State>> = Vec::with_capacity(records.len());
    let mut io_err: Option<String> = None;
    let mut store_full = false;
    for rec in records {
        let rebuilt = if let Some(snap) = &snapshot {
            live::with_source(snap, || rebuild_trace(model, logs, rec.at, &rec.outcome, replay_gc, &out, true))
        } else {
            rebuild_trace(model, logs, rec.at, &rec.outcome, replay_gc, &out, true)
        };
        let (trace, trace_note) = match rebuilt {
            Ok(TraceBuild::Rebuilt(rebuilt)) => {
                (rebuilt.trace, (!rebuilt.complete).then(|| model.trace_replay_limit().map(str::to_owned)).flatten())
            }
            Ok(TraceBuild::Unavailable) => (Vec::new(), None),
            Ok(TraceBuild::StoreFull(e)) => {
                store_full = true;
                (Vec::new(), Some(format!("trace cannot be reconstructed: {}", e.message)))
            }
            Err(e) => {
                if io_err.is_none() {
                    io_err = Some(format!("{e} (while rebuilding the trace of: {:?})", rec.outcome));
                }
                (Vec::new(), None)
            }
        };
        out.push(ContinuedViolation { outcome: rec.outcome, trace, trace_note, in_init: rec.in_init });
    }
    (out, io_err, store_full)
}

/// The outcome of a search and the counterexample of its first failure, if
/// any: the trace rebuilt along the fingerprint chain (`rebuild_trace`), or
/// none if generation kept it from being rebuilt whole, or the results are
/// not wanted (`results`), with the note that it is incomplete.
fn failure_report<'m, M: Model>(
    model: &'m M,
    shared: &Shared<'m, M>,
    logs: &[TraceLog],
    failure: Option<Failure>,
    results: bool,
    resumable: bool,
    extra_traces: &[ContinuedViolation<M::State>],
) -> (Outcome, Vec<TraceStep<M::State>>, Option<String>, bool) {
    match failure {
        None => (Outcome::Ok, Vec::new(), None, false),
        Some((o, at)) => {
            let no_trace = matches!(&o, Outcome::Error(e) if e.is_store_full() || model.caps().interrupts(e));
            // When the search is not retaining a `ResumePoint`, the frontier and
            // archives are dead; trace reconstruction can sweep leftover search
            // nodes and reclaim transient replay allocations under `store_gc`.
            let replay_gc = (!resumable).then_some(shared.store_gc).flatten();
            let cont = shared.opts.continue_on_violation;
            let rebuilt = if no_trace || !results {
                Ok(TraceBuild::Unavailable)
            } else if model.coarse_fingerprint() {
                let snapshot = live::Source::snapshot(shared);
                live::with_source(&snapshot, || rebuild_trace(model, logs, at, &o, replay_gc, extra_traces, cont))
            } else {
                rebuild_trace(model, logs, at, &o, replay_gc, extra_traces, cont)
            };
            match rebuilt {
                Ok(TraceBuild::Rebuilt(rebuilt)) => {
                    (o, rebuilt.trace, (!rebuilt.complete).then(|| model.trace_replay_limit().map(str::to_owned)).flatten(), false)
                }
                Ok(TraceBuild::Unavailable) => (o, Vec::new(), None, false),
                Ok(TraceBuild::StoreFull(e)) => (o, Vec::new(), Some(format!("trace cannot be reconstructed: {}", e.message)), true),
                Err(e) => (Outcome::Io(format!("{e} (while rebuilding the trace of: {o:?})")), Vec::new(), None, false),
            }
        }
    }
}

/// The resume point that continues a search stopped by an evaluation error
/// (`resume_point`): the archive, the trace logs, the workers' parts and the
/// positions of the interrupted level.
fn keep_resume<'m, M: Model>(
    shared: &Shared<'m, M>,
    stats: &Stats,
    base_outdegree: &OutdegreeHist,
    opts: &Options,
    logs: Vec<TraceLog>,
    outs: Vec<WorkerOut<'m, M::State>>,
    continued: Vec<ContinuedRecord<M::State>>,
) -> ResumePoint<M::State> {
    let words = shared.frontier.words();
    let positions = shared.order.as_ref().map(|o| o.current());
    resume_point(
        stats,
        shared.base_generated,
        base_outdegree,
        &shared.cov_base,
        logs,
        outs,
        words,
        opts.queue.seg_bytes,
        positions,
        shared.frontier.archive_spilling().then(|| opts.spill.clone()),
        continued,
    )
}

/// The memory the search reports (the `-stats` memory block): global live
/// usage and the archive it retained. None if this is not the run's own
/// search, or the statistics are off. Also records when multi-worker
/// representative ordering (`Order`) was active.
fn search_memory<'m, M: Model>(
    shared: &Shared<'m, M>,
    levels0: Vec<u64>,
    logs: &[TraceLog],
    outs: &[WorkerOut<'m, M::State>],
) -> Option<stats::SearchMem> {
    let on = stats::on() && !shared.quiet;
    if let (Some(_), true) = (&shared.order, on) {
        stats::set("representative order (VIEW/SYMMETRY)", stats::Metric::Text("active".into()));
    }
    if let (Some(sl), true) = (&shared.sweepline, on) {
        sl.report_stats(&shared.seen);
    }
    if let (Some(por), true) = (&shared.por, on) {
        por.report_stats();
    }
    on.then(|| {
        shared.budget.sample();
        stats::SearchMem {
            levels0,
            used: (shared.budget.used(), shared.budget.used_peak()),
            log_entries: logs.iter().map(|l| l.len()).sum(),
            archived: (!shared.retention.off()).then(|| outs.iter().filter_map(|o| o.archive.as_ref()).flatten().map(|b| b.len()).sum()),
            retaining: shared.retention.on,
            budget: shared.budget.limited().then(|| (shared.budget.total(), shared.budget.stage())),
        }
    })
}

/// Report the memory and disk use of the search in the run's statistics
/// (`stats::search_done`): the fingerprint set and its disk tier, and the
/// spill layer. Nothing if `mem` is None (the search has no memory report).
fn report_memory<'m, M: Model>(shared: &Shared<'m, M>, mem: Option<stats::SearchMem>, kept_resume: bool, logs_spilled: usize) {
    let Some(mem) = mem else {
        return;
    };
    stats::search_done(shared.start.elapsed(), &shared.seen, kept_resume, mem);
    if let Some(d) = shared.seen.disk_stats() {
        let (_, t) = shared.seen.rotations();
        stats::fpset_disk_done(d, t);
    }
    let c = shared.opts.spill.counters();
    if c.blocks > 0 {
        let (queue_segs, archive_segs) = shared.frontier.spilled_segments();
        let sweep_segs = shared.sweepline.as_ref().map_or(0, |sl| sl.staging.spilled_segments());
        stats::spill_done(c.written, c.read, c.peak, c.blocks, logs_spilled, queue_segs + sweep_segs, archive_segs);
    }
}

/// The report of a search that failed while computing (or checking) the
/// initial states: as TLC, the statistics so far (the initial states
/// generated, also one whose VIEW failed, those found and queued) and no
/// behavior.
pub(super) fn in_init_failed<'m, M: Model>(run: &Run<'m, M>, e: ModelError) -> Report<M::State> {
    let shared = &run.shared;
    let mut stats = run.stats.clone();
    stats.generated = stats.init_generated + (shared.model.extra_generated() - run.extra_at_start);
    stats.distinct = shared.total_distinct();
    stats.left = stats.init_distinct;
    stats.depth = u32::from(stats.generated > 0);
    let coverage = shared.opts.coverage.then(|| shared.coverage());
    Report {
        stats,
        outcome: Outcome::Error(e),
        trace: Vec::new(),
        trace_note: None,
        trace_store_full: false,
        continued: Vec::new(),
        elapsed: shared.start.elapsed(),
        in_init: true,
        live_graph: None,
        live_witness: None,
        live_error: None,
        live_atoms_ok: false,
        coverage,
    }
}

/// The behavior graph of a complete search from the edges its workers
/// recorded (`edges`) and, for a resumed search, those of the states of the
/// levels before its resume point (`pre`, expanded again here); with
/// `exited`, of the states expanded before `TLCSet("exit", TRUE)` (see
/// `edges::build`). None if these cannot be recorded (liveness then
/// explores the state space again), Some(Err) if the graph does not fit in
/// the memory budget (`-maxmem`); an error reading spilled edge logs back,
/// or of an atom on a state of `pre`.
#[allow(clippy::too_many_arguments)]
fn live_graph_of<'m, M: Model>(
    model: &'m M,
    atoms: &'m (dyn AtomBits<M::State> + Sync),
    mut edges: Vec<edges::EdgeRec<'m, M::State>>,
    pre: Vec<Pre<M::State>>,
    pre_edges: PreEdges<'m, M::State>,
    threads: usize,
    opts: &Options,
    exited: bool,
    extra_traces: &[ContinuedViolation<M::State>],
) -> Result<Option<Result<LiveGraph, String>>, LiveStop> {
    let maxmem = opts.maxmem;
    match pre_edges {
        PreEdges::Ready(recs) => {
            drop(pre);
            edges.extend(recs);
        }
        // The periodic check already tried (and failed) to record these
        // states' edges: report its exact error instead of expanding the
        // archived pre-resume states a second time.
        PreEdges::Failed(e) => return Err(LiveStop::Atom(e)),
        PreEdges::Pending => {
            if !pre.is_empty() {
                let t0 = Instant::now();
                let n = pre.iter().map(|p| p.len()).sum::<usize>();
                match record_archived(model, atoms, &pre, threads, opts.queue.seg_bytes, extra_traces) {
                    Ok(recs) => edges.extend(recs),
                    // (Reading the spilled archive back failed: the run fails.)
                    Err(e) => return Err(opts.spill.error().map_or(LiveStop::Atom(e), LiveStop::Io)),
                }
                drop(pre);
                stats::add_secs("liveness: edges of the levels before the resume point", t0.elapsed());
                stats::add_count("liveness: states expanded again for their edges", n as u64);
            }
        }
    }
    let t0 = Instant::now();
    let stream_csr = if maxmem != usize::MAX {
        // (The records are freed as the graph is built, after its arrays
        // are allocated. Only what the graph adds counts against the
        // budget, with at least a quarter of it: `mem::live_limit`.)
        let (n, e, mem_bytes) = edges::build_bytes(edges.iter(), false);
        let base = crate::mem::live_base();
        let limit = crate::mem::live_limit(maxmem, base);
        let stream_csr = edges::should_stream_csr(&opts.spill, maxmem, base, limit, mem_bytes, n);
        let bytes = if stream_csr { edges::build_bytes(edges.iter(), true).2 } else { mem_bytes };
        let need = base + bytes;
        if need > limit {
            let what = format!("its behavior graph ({n} states, {e} edges: {} MiB)", bytes.div_ceil(1 << 20));
            return Ok(Some(Err(liveness_memory_error(&what, need, maxmem))));
        }
        stream_csr
    } else {
        false
    };
    let g = edges::build(edges, &opts.spill, exited, stream_csr, opts.workers).map_err(LiveStop::Io)?;
    stats::add_secs("liveness: edge graph (CSR)", t0.elapsed());
    Ok(g.map(Ok))
}

/// Why `live_graph_of` has no graph to report.
enum LiveStop {
    /// Reading spilled records back failed.
    Io(IoError),
    /// An atom failed on a state of the levels before the resume point.
    Atom(ModelError),
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::queue::Task;

    /// `live_graph_of` must not expand the archived pre-resume states when the
    /// periodic check already failed to record their edges.
    struct NoModel;

    impl Model for NoModel {
        type State = u32;
        crate::model_without_checks!();
        fn init_states(&self, _out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
            unreachable!("no state is generated")
        }
        fn successors(&self, _s: &u32, _out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
            unreachable!("no state is expanded")
        }
        fn fingerprint(&self, _s: &u32) -> u64 {
            unreachable!("no state is fingerprinted")
        }
        fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
            unreachable!("no state is checked")
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, _s: &u32) -> String {
            unreachable!("no state is rendered")
        }
    }

    struct NoAtoms;

    impl AtomBits<u32> for NoAtoms {
        fn state(&self, _s: &u32, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            panic!("archived pre states must not be re-evaluated at finish")
        }
        fn action(&self, _s: &u32, _t: &u32) -> Result<Vec<u64>, ModelError> {
            panic!("archived pre edges must not be re-evaluated at finish")
        }
    }

    #[test]
    fn failed_pre_edges_surface_without_reevaluating_archived_states() {
        let err = ModelError::new("atom failed during the periodic check");
        let pre = vec![Pre::Tasks(vec![Task { state: 0u32, log: 0, depth: 0 }])];
        let got = live_graph_of(&NoModel, &NoAtoms, Vec::new(), pre, PreEdges::Failed(err.clone()), 1, &Options::default(), false, &[]);
        match got {
            Err(LiveStop::Atom(e)) => assert_eq!(e, err, "the periodic check's error is reported once"),
            Err(LiveStop::Io(_)) => panic!("expected the retained atom error, got an IO error"),
            Ok(_) => panic!("expected the retained PreEdges error"),
        }
    }

    #[test]
    fn take_live_error_prefers_eval_error_over_layout_miss() {
        let mut rec0 = edges::EdgeRec::new(&NoAtoms, 4096);
        let _ = rec0.fail(ModelError::of_kind(crate::model::ErrorKind::LayoutMiss, "miss"));
        let mut rec1 = edges::EdgeRec::new(&NoAtoms, 4096);
        let _ = rec1.fail(ModelError::of_kind(crate::model::ErrorKind::DivisionByZero, "div0"));
        let mut recs = [rec0, rec1];
        let got = take_live_error(&mut recs, Vec::new(), None, &PreEdges::Pending);
        assert_eq!(got.as_ref().map(|e| e.message.as_str()), Some("div0"));

        let mut only_miss = [edges::EdgeRec::new(&NoAtoms, 4096)];
        let _ = only_miss[0].fail(ModelError::of_kind(crate::model::ErrorKind::LayoutMiss, "miss"));
        let got_miss = take_live_error(&mut only_miss, Vec::new(), None, &PreEdges::Pending);
        assert!(got_miss.as_ref().is_some_and(ModelError::is_layout_miss));

        // PreEdges::Failed(eval_err) must not be masked by a worker LayoutMiss.
        let mut worker_miss = [edges::EdgeRec::new(&NoAtoms, 4096)];
        let _ = worker_miss[0].fail(ModelError::of_kind(crate::model::ErrorKind::LayoutMiss, "miss"));
        let pre_err = PreEdges::<u32>::Failed(ModelError::of_kind(crate::model::ErrorKind::DivisionByZero, "pre-div0"));
        let got_pre = take_live_error(&mut worker_miss, Vec::new(), None, &pre_err);
        assert_eq!(got_pre.as_ref().map(|e| e.message.as_str()), Some("pre-div0"));

        // Probe-only eval error beats LayoutMiss too.
        let got_probe = take_live_error::<u32>(
            &mut [],
            vec![
                ModelError::of_kind(crate::model::ErrorKind::LayoutMiss, "miss"),
                ModelError::of_kind(crate::model::ErrorKind::AssertFailed, "probe-assert"),
            ],
            None,
            &PreEdges::Pending,
        );
        assert_eq!(got_probe.as_ref().map(|e| e.message.as_str()), Some("probe-assert"));
    }
}

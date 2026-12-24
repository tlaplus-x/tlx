//! Geometric checks on the completed records of a quiescent BFS level.
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use parking_lot::Mutex;

use super::resume::record_archived_live;
use super::{edges, Outcome, PreEdges, Shared, NO_PARENT};
use crate::io::SpillMode;
use crate::liveness::{recorded, RecordedWitness};
use crate::model::Model;

pub(super) struct Periodic {
    expanded: AtomicU64,
    next: AtomicU64,
    pub(super) witness: Mutex<Option<RecordedWitness>>,
}

impl Periodic {
    pub(super) fn new() -> Self {
        let name = "TLX_LIVE_CHECK_FIRST";
        let first = tlx_base::knobs::Env::process().num(name).unwrap_or_else(|_| tlx_base::knobs::default_num(name));
        Self { expanded: AtomicU64::new(0), next: AtomicU64::new(first), witness: Mutex::new(None) }
    }

    pub(super) fn add(&self, expanded: u64) {
        self.expanded.fetch_add(expanded, Ordering::Relaxed);
    }

    pub(super) fn due(&self) -> bool {
        self.expanded.load(Ordering::Relaxed) >= self.next.load(Ordering::Relaxed)
    }

    /// All workers have published their history shards and wait here. Scan only
    /// the graph; replaying a lasso can collect the value store and must wait
    /// until after the search has released its roots.
    pub(super) fn check<M: Model>(&self, shared: &Shared<'_, M>) {
        self.next.store(self.expanded.load(Ordering::Relaxed).saturating_mul(2), Ordering::Relaxed);
        let budget = shared.opts.maxmem;
        let Some(atoms) = shared.live_atoms else { return };
        let mut pre_edges = shared.live_pre_edges.lock();
        if matches!(*pre_edges, PreEdges::Failed(_)) {
            return;
        }
        if matches!(*pre_edges, PreEdges::Pending) {
            let pre = shared.live_pre.lock();
            if !pre.is_empty() {
                if budget != usize::MAX && crate::mem::live_base() >= budget {
                    return;
                }
                let t0 = Instant::now();
                let n = pre.iter().map(|p| p.len()).sum::<usize>();
                match record_archived_live(shared, atoms, &pre) {
                    Ok(mut recs) => {
                        if shared.spill_edges.load(Ordering::Relaxed) || shared.opts.spill.mode() == SpillMode::Always {
                            for r in &mut recs {
                                if let Err(e) = r.spill(&shared.opts.spill, true).and_then(|()| r.settle()) {
                                    drop(pre);
                                    shared.fail(Outcome::Io(e.0), NO_PARENT);
                                    return;
                                }
                            }
                        }
                        crate::stats::add_secs("liveness: edges of the levels before the resume point", t0.elapsed());
                        crate::stats::add_count("liveness: states expanded again for their edges", n as u64);
                        *pre_edges = PreEdges::Ready(recs);
                    }
                    Err(e) => {
                        drop(pre);
                        if let Some(io) = shared.opts.spill.error() {
                            shared.fail(Outcome::Io(io.0), NO_PARENT);
                        } else if e.is_store_full() {
                            shared.fail(Outcome::Error(e), NO_PARENT);
                        } else {
                            if !e.is_layout_miss() {
                                shared.note_live_atom_error(Some(e.clone()));
                                shared.halt_on_live_error();
                            }
                            *pre_edges = PreEdges::Failed(e);
                        }
                        return;
                    }
                }
            }
        }
        let shards = shared.history.lock().snapshot();
        let mut guards: Vec<_> = shards.iter().map(|shard| shard.lock()).collect();
        let Some(mut records) = guards.iter_mut().map(|g| g.as_mut()?.edges.as_mut()).collect::<Option<Vec<_>>>() else { return };
        if let PreEdges::Ready(ref mut pre_recs) = *pre_edges {
            if shared.spill_edges.load(Ordering::Relaxed) {
                for r in pre_recs.iter_mut() {
                    if let Err(e) = r.spill(&shared.opts.spill, true).and_then(|()| r.settle()) {
                        shared.fail(Outcome::Io(e.0), NO_PARENT);
                        return;
                    }
                }
            }
            records.extend(pre_recs.iter_mut());
        }
        let stream_csr = if budget == usize::MAX {
            false
        } else {
            let (n, _, mem_bytes) = edges::build_bytes(records.iter().map(|r| &**r), false);
            let base = crate::mem::live_base();
            let stream_csr = edges::should_stream_csr(&shared.opts.spill, budget, base, budget, mem_bytes, n);
            let bytes = if stream_csr { edges::build_bytes(records.iter().map(|r| &**r), true).2 } else { mem_bytes };
            if base.saturating_add(bytes) > budget {
                return;
            }
            stream_csr
        };
        let graph = match edges::build_graph(records, &shared.opts.spill, true, false, stream_csr, shared.opts.workers) {
            Ok(Some(g)) => g,
            Ok(None) => return,
            Err(e) => {
                shared.fail(Outcome::Io(e.0), NO_PARENT);
                return;
            }
        };
        let guard = crate::mem::RssGuard::periodic(budget);
        let Some(input) = atoms.live_input() else { return };
        crate::stats::add_count("liveness: periodic checks", 1);
        match recorded::scan(&input, graph, shared.slots.len(), guard, &shared.opts.spill) {
            Ok(Some(witness)) => {
                *self.witness.lock() = Some(witness);
                shared.control().stop();
            }
            Ok(None) => {}
            // (The disk layer failed: the search cannot go on. A product
            // that did not fit is only this check's memory: the final one
            // decides.)
            Err(_) => {
                if let Some(e) = shared.opts.spill.error() {
                    shared.fail(Outcome::Io(e.0), NO_PARENT);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::explore::edges::AtomBits;
    use crate::explore::resume::Pre;
    use crate::explore::tracelog::TraceLog;
    use crate::explore::{finish, run, Options, Start};
    use crate::model::{Caps, ErrorKind, ModelError};
    use crate::queue::Task;

    struct PreFailModel {
        kind: ErrorKind,
        msg: &'static str,
    }

    impl Model for PreFailModel {
        type State = u32;
        crate::model_without_checks!();
        fn init_states(&self, out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
            out(0);
            Ok(())
        }
        fn successors(&self, s: &u32, out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
            let _ = out(s + 1, 0);
            Ok(())
        }
        fn fingerprint(&self, s: &u32) -> u64 {
            (*s as u64).wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        }
        fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }
        fn invariant_names(&self) -> &[String] {
            &[]
        }
        fn action_names(&self) -> &[String] {
            &[]
        }
        fn render(&self, s: &u32) -> String {
            format!("x = {s}")
        }
        fn caps(&self) -> Caps<'_, u32> {
            Caps { live_atoms: Some(self), ..Caps::default() }
        }
    }

    impl AtomBits<u32> for PreFailModel {
        fn state(&self, _s: &u32, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            Err(ModelError::of_kind(self.kind, self.msg))
        }
        fn action(&self, _s: &u32, _t: &u32) -> Result<Vec<u64>, ModelError> {
            Ok(vec![0])
        }
    }

    #[test]
    fn periodic_pre_edges_eval_error_halts_bfs_and_beats_worker_layout_miss() {
        let model = PreFailModel { kind: ErrorKind::DivisionByZero, msg: "pre-div0" };
        let opts = Options { workers: 1, check_deadlock: false, fp: crate::FpConfig::fixed(64), ..Options::default() };
        let run_state = run::prepare(&model, &opts, &Start::Init, false, None, Instant::now());
        run_state.shared.history.lock().prepare(vec![TraceLog::new(4096)], 1, run_state.shared.live_atoms, 4096);
        // Simulate a worker shard that already recorded a non-restartable LayoutMiss.
        {
            let mut shard = run_state.shared.history.lock().take(0);
            let _ = shard.edges.as_mut().unwrap().fail(ModelError::of_kind(ErrorKind::LayoutMiss, "worker-miss"));
            run_state.shared.history.lock().put(shard);
        }
        *run_state.shared.live_pre.lock() = vec![Pre::Tasks(vec![Task { state: 0, log: 0, depth: 1 }])];

        let periodic = Periodic { expanded: AtomicU64::new(1), next: AtomicU64::new(1), witness: Mutex::new(None) };
        periodic.check(&run_state.shared);

        assert!(run_state.shared.live_atom_failed(), "eval error in PreEdges must set live_atom_failed");
        assert!(run_state.shared.control().stopped(), "eval error in PreEdges must halt BFS");
        assert!(matches!(&*run_state.shared.live_pre_edges.lock(), PreEdges::Failed(e) if e.message == "pre-div0"));

        let shard = run_state.shared.history.lock().take(0);
        let worker_out = super::super::worker::WorkerOut {
            shard,
            archive: None,
            outdegree: super::super::OutdegreeHist::new(),
            left: 1,
            generated: 1,
            level: 1,
            level_start: (0, super::super::OutdegreeHist::new()),
            cov: Vec::new(),
            level_cov: Vec::new(),
            discarded_extra: 0,
            live_probe_error: None,
        };
        let (report, _) = finish::finalize(run_state, vec![worker_out], false);
        assert_eq!(report.outcome, Outcome::Ok);
        assert!(report.live_graph.is_none());
        assert_eq!(report.live_error.as_ref().map(|e| e.message.as_str()), Some("pre-div0"));
    }

    #[test]
    fn periodic_pre_edges_layout_miss_does_not_halt_bfs() {
        let model = PreFailModel { kind: ErrorKind::LayoutMiss, msg: "pre-miss" };
        let opts = Options { workers: 1, check_deadlock: false, fp: crate::FpConfig::fixed(64), ..Options::default() };
        let run_state = run::prepare(&model, &opts, &Start::Init, false, None, Instant::now());
        run_state.shared.history.lock().prepare(vec![TraceLog::new(4096)], 1, run_state.shared.live_atoms, 4096);
        *run_state.shared.live_pre.lock() = vec![Pre::Tasks(vec![Task { state: 0, log: 0, depth: 1 }])];

        let periodic = Periodic { expanded: AtomicU64::new(1), next: AtomicU64::new(1), witness: Mutex::new(None) };
        periodic.check(&run_state.shared);

        assert!(!run_state.shared.live_atom_failed(), "LayoutMiss in PreEdges must not set live_atom_failed");
        assert!(!run_state.shared.control().stopped(), "LayoutMiss in PreEdges must not truncate BFS");
        assert!(matches!(&*run_state.shared.live_pre_edges.lock(), PreEdges::Failed(e) if e.is_layout_miss()));

        let shard = run_state.shared.history.lock().take(0);
        let worker_out = super::super::worker::WorkerOut {
            shard,
            archive: None,
            outdegree: super::super::OutdegreeHist::new(),
            left: 0,
            generated: 1,
            level: 1,
            level_start: (0, super::super::OutdegreeHist::new()),
            cov: Vec::new(),
            level_cov: Vec::new(),
            discarded_extra: 0,
            live_probe_error: None,
        };
        let (report, _) = finish::finalize(run_state, vec![worker_out], false);
        assert_eq!(report.outcome, Outcome::Ok);
        assert!(report.live_graph.is_none());
        assert!(report.live_error.as_ref().is_some_and(ModelError::is_layout_miss));
    }
}

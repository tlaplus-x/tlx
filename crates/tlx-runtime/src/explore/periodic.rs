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
        let (base, stream_csr) = if budget == usize::MAX {
            (0, false)
        } else {
            let (n, _, mem_bytes) = edges::build_bytes(records.iter().map(|r| &**r), false);
            let base = crate::mem::live_base();
            let stream_csr = edges::should_stream_csr(&shared.opts.spill, budget, base, budget, mem_bytes, n);
            let bytes = if stream_csr { edges::build_bytes(records.iter().map(|r| &**r), true).2 } else { mem_bytes };
            if base.saturating_add(bytes) > budget {
                return;
            }
            (base, stream_csr)
        };
        let graph = match edges::build_graph(records, &shared.opts.spill, true, false, stream_csr) {
            Ok(Some(g)) => g,
            Ok(None) => return,
            Err(e) => {
                shared.fail(Outcome::Io(e.0), NO_PARENT);
                return;
            }
        };
        let guard = crate::mem::RssGuard::periodic(budget, base, graph.anon_bytes());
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

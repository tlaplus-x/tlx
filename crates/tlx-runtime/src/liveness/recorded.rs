//! Checking the behavior graph recorded during the search.

use std::borrow::Cow;

use super::shape::{violated, violated_names, Shape};
use super::{LiveInput, LiveResult, STUTTER};
use crate::io::{IoError, Spill, SpillMode};
use crate::mem::RssGuard;
use crate::{Fps, LiveGraph, Model, ModelError};

#[derive(Debug)]
pub(super) struct ReplayStep {
    pub(super) src: u32,
    pub(super) edge: u32,
    pub(super) stutter: bool,
    pub(super) target_fp: u64,
    pub(super) state_pat: u32,
    pub(super) action_pat: u32,
}

/// Check every temporal property of `input` on the behavior graph `g`
/// recorded during the search of `m` (on up to `workers` threads). A counterexample's states are rebuilt
/// by re-executing `m` along its path; an error of `m` there (a layout miss
/// of a compiled model: the interpreter checks again) or a path that does
/// not follow the graph (a bug) is the result.
pub(super) fn check_recorded<M: Model>(
    m: &M,
    input: &LiveInput,
    g: LiveGraph,
    workers: usize,
    guard: RssGuard,
    spill: &Spill,
) -> LiveResult<M::State> {
    match scan(input, g, workers, guard, spill) {
        Ok(Some(witness)) => witness.replay(m, input),
        Ok(None) => LiveResult::Holds,
        Err(msg) => LiveResult::OutOfMemory(msg),
    }
}

/// Evidence owned independently of the graph and the workers' value store.
#[derive(Debug)]
pub struct RecordedWitness {
    first: Option<u64>,
    steps: Vec<ReplayStep>,
    prefix: usize,
    prop: usize,
    state_pats: Vec<tlx_live::Bits>,
    action_pats: Vec<tlx_live::Bits>,
}

impl RecordedWitness {
    pub fn replay<M: Model>(self, m: &M, input: &LiveInput) -> LiveResult<M::State> {
        let Self { first, steps, prefix, prop, state_pats, action_pats } = self;
        if m.coarse_fingerprint() {
            let unrolled = match super::recorded_quotient::replay_quotient(m, first, &steps, prefix, &action_pats) {
                Ok(u) => u,
                Err(e) => return LiveResult::Error(e),
            };
            let seq: Vec<(u32, &M::State, u32)> = unrolled.entries.iter().map(|(id, st, a, _, _)| (*id, st, *a)).collect();
            let sh = Shape::new(&seq, unrolled.prefix);
            let names = violated_names(
                input,
                &sh,
                &mut |k| Ok(Cow::Borrowed(&state_pats[unrolled.entries[sh.shown[k].pos].3 as usize])),
                &mut |k| Ok(Cow::Borrowed(&action_pats[unrolled.entries[sh.shown[k].leave].4 as usize])),
            );
            return violated(names, prop, &seq, &sh);
        }
        let path = match replay(m, first, &steps) {
            Ok(p) => p,
            Err(e) => return LiveResult::Error(e),
        };
        let seq: Vec<(u32, &M::State, u32)> = steps.iter().zip(&path).map(|(step, (st, a))| (step.src, st, *a)).collect();
        let sh = Shape::new(&seq, prefix);
        let names =
            violated_names(input, &sh, &mut |k| Ok(Cow::Borrowed(&state_pats[steps[sh.shown[k].pos].state_pat as usize])), &mut |k| {
                Ok(Cow::Borrowed(&action_pats[steps[sh.shown[k].leave].action_pat as usize]))
            });
        violated(names, prop, &seq, &sh)
    }
}

/// The fingerprints of a recorded graph while it is checked: dropped
/// (freeing the blocks of a spilled one and the spill directory they made)
/// before `RecordedWitness::replay` runs, which re-executes the model with
/// the memory the check gave back.
struct FpsLease<'a> {
    fps: Fps,
    spill: &'a Spill,
}

impl FpsLease<'_> {
    /// The fingerprint of node `i`.
    fn get(&self, i: usize) -> Result<u64, String> {
        self.fps.get(i).map_err(disk_error)
    }

    /// Move the fingerprints to the spill file (their bytes in memory).
    fn spill(&mut self) -> Result<usize, String> {
        self.fps.spill(self.spill).map_err(disk_error)
    }
}

impl Drop for FpsLease<'_> {
    fn drop(&mut self) {
        if self.fps.is_disk() || self.spill.failed() {
            // (The IO threads hold the spilled blocks' store: wait for them
            // to release it, so that the directory goes before the replay.)
            self.spill.wait_for_writes();
            self.spill.wait_for_reads();
        }
    }
}

/// The message of a disk-layer failure while checking liveness: the run's
/// other memory errors (`LiveResult::OutOfMemory`, a system error).
fn disk_error(e: IoError) -> String {
    format!("the disk layer failed checking liveness: {e}")
}

pub(crate) fn scan(
    input: &LiveInput,
    g: LiveGraph,
    workers: usize,
    guard: RssGuard,
    spill: &Spill,
) -> Result<Option<RecordedWitness>, String> {
    record_live_graph(&g);
    let LiveGraph { fps, csr } = g;
    let mut graph = csr;
    let mut fps = FpsLease { fps, spill };
    if spill.mode() == SpillMode::Always {
        // (The fingerprints are of no use to the product: write them out
        // before it is built.)
        let _ = fps.spill()?;
    }
    let (mut peak, mut err) = ((0, 0), None);
    for (i, (_, f)) in input.props.iter().enumerate() {
        let mut st = tlx_live::CheckStats::default();
        // An error of a reclamation on demand (a failed write): the check
        // cannot go on, but the message is the disk's, not the budget's.
        let mut spill_err = None;
        let r = {
            let mut reclaim = || match fps.spill() {
                Ok(freed) => freed,
                Err(msg) => {
                    spill_err.get_or_insert(msg);
                    0
                }
            };
            let mut within = guard.product(&mut peak, &mut err, &mut reclaim);
            tlx_live::check_lasso_csr_stats(&graph, f, &input.fairness, workers, &mut within, &mut st)
        };
        record_product(peak);
        record_check(&st);
        if let Some(msg) = spill_err {
            return Err(msg);
        }
        let Ok(r) = r else { return Err(err.unwrap_or_default()) };
        if let Err(cx) = r {
            // (Only now are the fingerprints read, for the nodes of the
            // lasso: the product search did not need them.)
            let mut steps = Vec::with_capacity(cx.prefix.len() + cx.cycle.len());
            for &(src, edge) in cx.prefix.iter().chain(&cx.cycle) {
                let idx = edge as usize;
                let (t, action_pat) = graph.edge_info(src, idx);
                steps.push(ReplayStep {
                    src,
                    edge,
                    stutter: idx + 1 == graph.degree(src),
                    target_fp: fps.get(t as usize)?,
                    state_pat: graph.state_pat.get(src as usize),
                    action_pat,
                });
            }
            let first = match steps.first() {
                Some(step) => Some(fps.get(step.src as usize)?),
                None => None,
            };
            let state_pats = std::mem::take(&mut graph.state_pats);
            let action_pats = std::mem::take(&mut graph.action_pats);
            return Ok(Some(RecordedWitness { first, steps, prefix: cx.prefix.len(), prop: i, state_pats, action_pats }));
        }
    }
    Ok(None)
}

/// The states along `steps` of the recorded graph of `m`, each with the
/// action of the edge leaving it: re-executed from the initial state, taking
/// at each node the successor in the model the edge stands for (the edges of
/// a state are its successors in the model in generation order, then the
/// stuttering step), as error traces are rebuilt. An error if `m` fails or a
/// state's fingerprint is not the node's (a bug: the graph is of this model).
/// Shares the GC-aware replay driver with safety counterexample rebuilding.
fn replay<M: Model>(m: &M, first: Option<u64>, steps: &[ReplayStep]) -> Result<Vec<(M::State, u32)>, ModelError> {
    let lost = || ModelError::new("internal error: a counterexample of the recorded liveness graph cannot be replayed");
    let first = first.ok_or_else(lost)?;
    let store_gc = m.caps().gc;
    let _gc_guard = store_gc.map(|gc| gc.enter_scope());
    if let Some(gc) = store_gc {
        // Sweep dead handles left over from the completed search before
        // reconstructing the lasso so replay starts with the full budget.
        let _ = gc.collect(&mut |_| Ok(()));
    }
    let mut path: Vec<(M::State, u32)> = Vec::with_capacity(steps.len());
    let found = {
        let mut retained = |mark: &mut dyn FnMut(u64)| {
            if let Some(gc) = store_gc {
                for (s, _) in &path {
                    gc.mark_state(s, mark);
                }
            }
        };
        let mut accept =
            |s: M::State, _action: u32, collect: &mut dyn FnMut(&[&M::State]) -> bool| -> Result<Option<M::State>, ModelError> {
                if m.fingerprint(&s) != first {
                    return Ok(None);
                }
                match store_gc {
                    Some(gc) => match m.constraint_gc(&s, &mut |_| collect(&[&s])) {
                        Ok(true) => Ok(Some(s)),
                        Ok(false) => Ok(None),
                        Err(e) if e.is_store_full() => {
                            gc.mark_full();
                            Err(e)
                        }
                        Err(_) => Ok(None),
                    },
                    None => Ok(m.constraint(&s).ok().filter(|&admitted| admitted).map(|_| s)),
                }
            };
        let init = crate::replay::find_init_state(m, store_gc, &mut retained, &mut accept)?;
        if let Some(e) = init.error {
            if e.is_store_full() {
                if let Some(gc) = store_gc {
                    gc.mark_full();
                }
            }
            return Err(e);
        }
        init.item
    };
    let mut cur = found.ok_or_else(lost)?;
    for step in steps {
        let e = step.edge as usize;
        let (t, a) = if step.stutter {
            (cur.clone(), STUTTER)
        } else {
            let mut index = 0usize;
            let mut retained = |mark: &mut dyn FnMut(u64)| {
                if let Some(gc) = store_gc {
                    for (s, _) in &path {
                        gc.mark_state(s, mark);
                    }
                    gc.mark_state(&cur, mark);
                }
            };
            let mut accept =
                |t: M::State, _action: u32, collect: &mut dyn FnMut(&[&M::State]) -> bool| -> Result<Option<M::State>, ModelError> {
                    let admitted = match store_gc {
                        Some(_) => crate::model::admits_gc(m, &cur, &t, &mut |_| collect(&[&t])),
                        None => crate::admits(m, &cur, &t),
                    };
                    match admitted {
                        Ok(true) => {
                            if index == e {
                                Ok(Some(t))
                            } else {
                                index += 1;
                                Ok(None)
                            }
                        }
                        Ok(false) => Ok(None),
                        Err(e) => match store_gc {
                            Some(gc) if e.is_store_full() => {
                                gc.mark_full();
                                Err(e)
                            }
                            // (An error counts as a step out of the model: the search
                            // evaluated these steps without one, so the path is lost.)
                            _ => Ok(None),
                        },
                    }
                };
            match crate::replay::find_next_state(m, &cur, store_gc, &mut retained, &mut accept) {
                Ok(next) => next.ok_or_else(lost)?,
                Err(e) => {
                    if e.is_store_full() {
                        if let Some(gc) = store_gc {
                            gc.mark_full();
                        }
                    }
                    return Err(e);
                }
            }
        };
        if m.fingerprint(&t) != step.target_fp {
            return Err(lost());
        }
        path.push((std::mem::replace(&mut cur, t), a));
    }
    Ok(path)
}

/// Record what checking one property did (`tlx_live::CheckStats`), for
/// `-stats`: times add up over the properties, sizes are the largest.
fn record_check(st: &tlx_live::CheckStats) {
    use crate::stats;
    if !stats::on() {
        return;
    }
    stats::add_secs("liveness: tableau and product construction (thread-seconds)", std::time::Duration::from_secs_f64(st.build_secs));
    stats::add_secs("liveness: SCC search and counterexample (thread-seconds)", std::time::Duration::from_secs_f64(st.search_secs));
    stats::max_count("liveness: product parts (largest)", st.parts as u64);
    stats::max_count("liveness: tableau states (largest)", st.tableau_states as u64);
    stats::max_count("liveness: tableau waiting states, not built (largest)", st.waiting_states as u64);
}

/// Record the largest product graph (nodes, edges) for `-stats`.
fn record_product(peak: (usize, usize)) {
    if crate::stats::on() && (peak.0 > 0 || peak.1 > 0) {
        use crate::stats::{self, Metric};
        stats::set("liveness: product nodes (largest)", Metric::Count(peak.0 as u64));
        stats::set("liveness: product edges (largest)", Metric::Count(peak.1 as u64));
    }
}

/// Record the size of the liveness behavior graph `g` recorded during the
/// search (if on).
fn record_live_graph(g: &LiveGraph) {
    use crate::stats::{self, Metric};
    if !stats::on() {
        return;
    }
    stats::set("liveness: graph states", Metric::Count(g.len() as u64));
    stats::set("liveness: graph edges", Metric::Count(g.edge_count() as u64));
    stats::set("liveness: state patterns", Metric::Count(g.state_pats.len() as u64));
    stats::set("liveness: action patterns", Metric::Count(g.action_pats.len() as u64));
    stats::set(&format!("{}liveness behavior graph (CSR)", stats::MEMORY), Metric::Bytes(g.anon_bytes() as u64));
    let mapped = g.mapped_bytes();
    if mapped > 0 {
        stats::set("liveness: behavior graph mapped (file-backed)", Metric::Bytes(mapped as u64));
    }
}

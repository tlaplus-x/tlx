//! Parallel breadth-first state exploration (design.md §7.3).
//!
//! With one worker the order is exact BFS; with several the search is
//! level-synchronous (`levels`), narrow levels being expanded by a single
//! worker.
//!
//! States are not retained after expansion. For error traces every distinct
//! state appends `(parent, fingerprint)` to its worker's trace log
//! (`tracelog`); a trace is rebuilt by re-executing the model along the
//! fingerprint chain (as TLC does).
//!
//! Modules: `worker` (expanding a state: the per-successor hot path),
//! `frontier` (the level queues of tasks, `crate::queue`), `levels`
//! (level-synchronous search, barrier, solo narrow levels), `order`
//! (representatives in BFS order under VIEW / SYMMETRY), `tracelog`,
//! `resume` (the archive and `ResumePoint`), `safepoint` (the control
//! word and pausing all workers), `edges` (the liveness behavior graph
//! recorded while searching), `coverage` (`-coverage` counts per action),
//! `observer` (watching a search: `-dump`, the liveness error search, the
//! compiled tier's faithful pre-run), `store_gc` (reclaiming the model's
//! value store at safepoints), `relief` (the memory-pressure stages and
//! fingerprint-set growth), `run` and `finish` (the phases of one search:
//! preparation, the initial states, the worker scope, the results).
//! The memory budget (`crate::mem`) is enforced in `relief` (`Shared::relieve`,
//! `Shared::grow_seen`).

pub mod checkpoint;
mod coverage;
mod edges;
mod finish;
mod frontier;
mod history;
mod levels;
mod live_probe;
mod observer;
mod order;
mod periodic;
mod pipe;
mod por;
mod relief;
mod resume;
mod run;
pub mod safepoint;
mod store_gc;
mod sweepline;
mod tracelog;
mod worker;

use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};
pub(crate) use tlx_base::par::{join_pool_with as join_all, on_panic as abort_on_panic};

use parking_lot::Mutex;

use self::checkpoint::CkptRun;
use self::frontier::{Frontier, Local, Task};
use self::history::History;
use self::levels::Levels;
use self::order::{CandStore, Order, Positions};
use self::relief::init_relieve;
use self::resume::{Pre, Retention};
use self::safepoint::{Control, Crew, Safepoint};
use self::tracelog::{log_ref, LogRef, TraceLog, NO_PARENT};
use self::worker::Slot;
use crate::fpset::{FpConfig, FpSet};
use crate::io::SpillMode;
use crate::live::{self, LiveStats};
use crate::mem::MemBudget;
use crate::model::{Model, ModelError, StoreGc};
use crate::queue::{Reader, Writer};

pub use self::checkpoint::{AfterCommit, CheckpointConfig, Checkpointer, Event as CheckpointEvent, Recovery};
pub use self::coverage::{Coverage, CoverageReport};
pub use self::edges::{
    liveness_memory_error, ActionMasks, AtomBits, Bits, Csr, Fps, Ids, LiveGraph, Offsets, SliceBuf, Stutter, LIVENESS_MEMORY,
};
pub use self::observer::{ExpandedBatch, SearchObserver};
pub use self::resume::{ResumePoint, TranscodeError};
pub(crate) use self::store_gc::retry_store_gc;

/// Per-source-state liveness memo shared across outgoing steps (`action_in`,
/// `rejected_action_in`, `action_staged_in`) and `state_in` on one expanded
/// state `s`.
///
/// Tracks cached state-atom verdicts (`state`) and action-atom indices whose
/// speculative evaluation on a constraint-rejected step raised a non-control
/// error (`direct_enabled`), so `state_in` consults the exact `ENABLED`
/// predicate in source order if demanded (regardless of whether `Next` order or
/// admitted/rejected partitioning differs from the fairness action's order).
#[derive(Default)]
pub struct SourceMemo {
    pub state: edges::AtomMemo,
    direct_enabled: Vec<u64>,
}

impl SourceMemo {
    #[inline]
    pub fn new(n_states: usize) -> Self {
        Self { state: edges::AtomMemo::new(n_states), direct_enabled: Vec::new() }
    }

    #[inline]
    pub fn clear(&mut self) {
        self.state.clear();
        self.direct_enabled.fill(0);
    }

    #[inline]
    pub fn mark_direct_enabled(&mut self, k: usize) {
        let word = k / 64;
        if self.direct_enabled.len() <= word {
            self.direct_enabled.resize(word + 1, 0);
        }
        self.direct_enabled[word] |= 1u64 << (k % 64);
    }

    #[inline]
    pub fn needs_direct_enabled(&self, k: usize) -> bool {
        Self::bit_set(&self.direct_enabled, k)
    }

    /// Borrow `state` mutably alongside the read-only `direct_enabled` bitset
    /// for disjoint field borrowing during `state_in`.
    #[inline]
    pub fn split_state(&mut self) -> (&mut edges::AtomMemo, &[u64]) {
        (&mut self.state, &self.direct_enabled)
    }

    #[inline]
    pub fn bit_set(bits: &[u64], k: usize) -> bool {
        bits.get(k / 64).is_some_and(|w| (w >> (k % 64)) & 1 != 0)
    }
}

#[derive(Clone, Debug)]
pub struct Options {
    pub workers: usize,
    pub check_deadlock: bool,
    /// The size of the fingerprint set: fixed, or growing up to a limit.
    pub fp: FpConfig,
    /// Periodic progress reports.
    pub progress: Option<Progress>,
    /// Testing: every worker requests a safepoint
    /// (which changes nothing; its executor checks that all workers are
    /// paused) every that many states it expands; 0: never.
    pub safepoint_every: u64,
    /// The parameters of the frontier's queue (testing).
    pub queue: crate::queue::Config,
    /// The memory budget (`-maxmem`, bytes; `usize::MAX`: unlimited), see
    /// `crate::mem`. A growable fingerprint set is limited to it.
    pub maxmem: usize,
    /// The disk layer (`-spill`, `-metadir`, `-maxdisk`): where the trace
    /// logs and liveness edges go under memory pressure (`crate::io`).
    pub spill: crate::io::Spill,
    /// Checkpoints (`-checkpoint`, in the spill directory), if taken.
    pub checkpoint: Option<Arc<Checkpointer>>,
    /// Count the states each action generates and finds (`-coverage`,
    /// `Report::coverage`) ...
    pub coverage: bool,
    /// ... and report them periodically during the search.
    pub coverage_report: Option<CoverageReport>,
    /// `-continue`: record invariant and action-property violations and
    /// continue exploring instead of stopping on the first violation.
    pub continue_on_violation: bool,
}

/// Periodic progress reports during the search (TLC reports after 3
/// seconds, then every minute).
#[derive(Clone)]
pub struct Progress {
    /// Time of the first report after the start of the search.
    pub first: Duration,
    /// Interval between later reports.
    pub every: Duration,
    /// Called (on a monitor thread) with the current statistics.
    pub report: Arc<dyn Fn(&LiveStats) + Send + Sync>,
    /// Called once the initial states are computed and checked without
    /// error, with the numbers of generated and distinct initial states.
    pub init_done: Arc<dyn Fn(u64, u64) + Send + Sync>,
}

impl std::fmt::Debug for Progress {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Progress").field("first", &self.first).field("every", &self.every).finish_non_exhaustive()
    }
}

impl Default for Options {
    fn default() -> Options {
        Options {
            workers: 1,
            check_deadlock: true,
            fp: FpConfig::default(),
            progress: None,
            safepoint_every: 0,
            queue: Default::default(),
            maxmem: usize::MAX,
            spill: Default::default(),
            checkpoint: None,
            coverage: false,
            coverage_report: None,
            continue_on_violation: false,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Initial states generated (including duplicates).
    pub init_generated: u64,
    /// Distinct initial states.
    pub init_distinct: u64,
    /// All states generated: initial states plus every successor produced.
    pub generated: u64,
    pub distinct: u64,
    /// Number of BFS levels (initial states are level 1).
    pub depth: u32,
    /// States still queued when exploration stopped.
    pub left: u64,
    /// Outdegree of the state graph: the number of new states found by
    /// expanding a state (TLC's "average outdegree" report).
    pub outdegree: Outdegree,
}

/// Distribution of the number of new states found by expanding a state.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Outdegree {
    pub min: u64,
    pub max: u64,
    /// The mean, rounded.
    pub mean: u64,
    /// The 95th percentile.
    pub p95: u64,
}

/// Histogram of outdegrees, as TLC's (tlc2.util.statistics.
/// FixedSizedBucketStatistics with 32 buckets: larger outdegrees count as 31).
const OUTDEGREE_BUCKETS: usize = 32;

#[derive(Clone)]
struct OutdegreeHist {
    counts: [u64; OUTDEGREE_BUCKETS],
}

impl OutdegreeHist {
    fn new() -> OutdegreeHist {
        OutdegreeHist { counts: [0; OUTDEGREE_BUCKETS] }
    }

    #[inline]
    fn add(&mut self, n: u64) {
        self.counts[(n as usize).min(OUTDEGREE_BUCKETS - 1)] += 1;
    }

    /// Count a state of outdegree `old` as of outdegree `new`.
    fn replace(&mut self, old: u64, new: u64) {
        self.counts[(old as usize).min(OUTDEGREE_BUCKETS - 1)] -= 1;
        self.add(new);
    }

    fn merge(&mut self, o: &OutdegreeHist) {
        for (a, b) in self.counts.iter_mut().zip(&o.counts) {
            *a += b;
        }
    }

    /// TLC's statistics (AbstractBucketStatistics): the mean is rounded,
    /// the percentile is the first outdegree whose cumulated count exceeds
    /// the rank `floor(n * 0.95)`.
    fn summary(&self) -> Outdegree {
        let total: u64 = self.counts.iter().sum();
        if total == 0 {
            return Outdegree::default();
        }
        let present = || self.counts.iter().enumerate().filter(|(_, &c)| c > 0).map(|(k, _)| k as u64);
        let min = present().next().unwrap_or(0);
        let max = present().next_back().unwrap_or(0);
        let sum: u64 = self.counts.iter().enumerate().map(|(k, &c)| k as u64 * c).sum();
        let rank = (total as f64 * 0.95) as u64;
        let mut acc = 0;
        let mut p95 = max;
        for (k, &c) in self.counts.iter().enumerate() {
            acc += c;
            if acc > rank {
                p95 = k as u64;
                break;
            }
        }
        let mean = (sum as f64 / total as f64).round() as u64;
        Outdegree { min, max, mean, p95 }
    }
}

/// A concrete liveness counterexample lasso carried alongside a rendered
/// counterexample for `-dumpTrace` export and `TLX_PARANOID=1` witness
/// validation: each state's decoded variable values and incoming action
/// (`None` for the initial state), plus the closing edge back to 1-based state
/// `back_to` by action `back` (`None` for TLC's `UnnamedAction`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TemporalLasso {
    pub states: Vec<(Arc<[tlx_value::Value]>, Option<u32>)>,
    pub back_to: usize,
    pub back: Option<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Ok,
    InvariantViolated(String),
    /// A state-predicate part of a PROPERTY is false in an initial state.
    InitPropertyViolated(String),
    /// A temporal property is violated by a simulated or early-detected
    /// behavior: the violated properties, the rendered counterexample, and
    /// optionally the concrete lasso witness when `-dumpTrace` or
    /// `TLX_PARANOID=1` is active.
    TemporalViolated {
        properties: Vec<String>,
        counterexample: String,
        lasso: Option<Box<TemporalLasso>>,
    },
    ActionPropertyViolated(String),
    Deadlock,
    /// The fingerprint set is full: the search found more distinct states
    /// than `-fpmem` can hold. A resource limit of the run, not a property
    /// violation or an evaluation error of the specification, so the CLI
    /// reports it as a system error and shows no behavior. `entries` is the
    /// number of states the set holds (the capacity the run was given).
    FpSetFull {
        entries: u64,
    },
    /// The disk layer failed (a write error, a full disk, `-maxdisk`
    /// exceeded, a corrupt spill file): a resource failure of the run, like
    /// `FpSetFull`. The message says what happened.
    Io(String),
    /// A simulation found no initial state that satisfies the state
    /// constraints (TLC's TLC_NO_STATES_SATISFYING_INIT_AND_CONSTRAINT).
    NoInitInConstraint,
    /// An evaluation error (or another error that stops the search).
    Error(ModelError),
}

#[derive(Clone, Debug)]
pub struct TraceStep<S> {
    pub state: S,
    /// Action that produced this state (None for the initial state).
    pub action: Option<u32>,
}

/// A violation recorded and skipped under `-continue`.
#[derive(Clone, Debug)]
pub struct ContinuedViolation<S> {
    pub outcome: Outcome,
    pub trace: Vec<TraceStep<S>>,
    pub trace_note: Option<String>,
    /// True when the violation was reported on an initial state (TLC shows the
    /// state alone rather than a behavior).
    pub in_init: bool,
}

#[derive(Debug)]
pub struct Report<S> {
    pub stats: Stats,
    pub outcome: Outcome,
    /// Trace from an initial state to the offending state (empty if Ok, or if
    /// the error happened while computing initial states).
    pub trace: Vec<TraceStep<S>>,
    /// A genuine prefix was reconstructed, but runtime-dependent generation
    /// prevented rebuilding the whole counterexample (docs/compat.md D-30),
    /// or value-store budget exhaustion stopped trace reconstruction.
    pub trace_note: Option<String>,
    /// True when safety counterexample trace reconstruction stopped due to
    /// value-store budget exhaustion (`ErrorKind::StoreFull`), so callers that
    /// own a deferred checkpoint (including after a secondary `find_error`
    /// search) preserve it for recovery with a larger `-maxmem`.
    pub trace_store_full: bool,
    /// Violations recorded and continued past under `-continue`, in discovery
    /// order.
    pub continued: Vec<ContinuedViolation<S>>,
    pub elapsed: Duration,
    /// The failure happened while computing (or checking) the initial
    /// states (TLC then reports no statistics).
    pub in_init: bool,
    /// A lasso found at a level boundary, ready for replay after search memory is freed.
    pub live_witness: Option<crate::liveness::RecordedWitness>,
    /// The behavior graph recorded for liveness checking (`Caps::live_atoms`),
    /// if the search explored the whole state space without error; Err: it
    /// does not fit in the memory budget (the message of the liveness
    /// failure, see `liveness_memory_error`).
    pub live_graph: Option<Result<LiveGraph, String>>,
    /// An atom failed during the search (either halting primary BFS early on a
    /// non-interrupting evaluation error, or recording a non-restartable
    /// compiled layout miss on a complete / `TLCSet("exit")` search): the
    /// first error. TLC evaluates the atoms during its search, so liveness
    /// reports it. Not with `live_graph`.
    pub live_error: Option<ModelError>,
    /// The search evaluated the liveness atoms (`Caps::live_atoms`) on every
    /// state it expanded (and their steps) and the atoms of the tableaux on
    /// every state it found (`AtomBits::tableau`), without error: TLC, which
    /// evaluates them during its search, found no error in them either
    /// before the point where the search stopped (if it expanded the initial
    /// states).
    pub live_atoms_ok: bool,
    /// The states each action generated and found (`Options::coverage`).
    pub coverage: Option<Coverage>,
}

/// A full fingerprint set: the message the CLI prints (with the numbers of
/// the run), not a failure of the specification.
pub const FULL: &str = "The fingerprint set is full; rerun with a larger -fpmem.";

/// A fingerprint set that could not grow within the memory budget.
pub const FULL_BUDGET: &str = "The fingerprint set is full: it cannot grow within the memory budget; rerun with a larger -maxmem.";

/// The failure of a full fingerprint set. The state that could not be
/// inserted is not reported: a resource limit is not a counterexample, and
/// its trace (the whole behavior up to it) can be enormous. A set whose
/// disk tier failed (a rotation or a lookup) fails with the IO error.
fn fp_set_full(seen: &FpSet) -> Failure {
    match seen.io_error() {
        Some(e) => (Outcome::Io(e.0), NO_PARENT),
        None => (Outcome::FpSetFull { entries: seen.max_entries() as u64 }, NO_PARENT),
    }
}

/// A failure and the log entry of the state at which it occurred.
type Failure = (Outcome, LogRef);

/// State payload kept for a continued violation (`-continue`) whose target
/// state is not in the layout-miss archive (e.g. a state outside `CONSTRAINT`
/// or an action-property violation targeting an already-seen state), so
/// `ResumePoint::transcode` + `resume_phase` can rewrite its trace-log
/// fingerprint to the widened layout.
pub(super) enum UnarchivedState<S> {
    Words { words: Box<[u64]>, depth: u32, fp: u64 },
    Obj(S),
}

/// An un-reconstructed continued violation recorded during BFS under `-continue`.
pub(super) struct ContinuedRecord<S> {
    pub(super) outcome: Outcome,
    pub(super) at: LogRef,
    /// Depth of the level being expanded when this violation was recorded
    /// (`0` for initial-state violations, `task.depth` for successors,
    /// `depth - 1` for `order::resolve_kept`).
    pub(super) expand_level: u32,
    pub(super) in_init: bool,
    pub(super) state_depth: u32,
    pub(super) unarchived: Option<UnarchivedState<S>>,
}

struct Shared<'m, M: Model> {
    model: &'m M,
    opts: &'m Options,
    /// The observer of the search (`explore_observed`), if any.
    observer: Option<&'m dyn SearchObserver<M::State>>,
    /// The observer's search is not the run's own (`SearchObserver::quiet`).
    quiet: bool,
    /// The observer stopped the search (`SearchObserver::stop`).
    halted: AtomicBool,
    seen: FpSet,
    frontier: Frontier<'m, M::State>,
    /// The control word (stop, safepoint requests) and the safepoints.
    safepoint: Safepoint,
    /// Per-worker counters.
    slots: Box<[Slot]>,
    init_generated: AtomicU64,
    init_distinct: AtomicU64,
    start: Instant,
    failure: Mutex<Option<Failure>>,
    /// Violations recorded and continued past under `-continue`.
    continued: Mutex<Vec<ContinuedRecord<M::State>>>,
    /// The level-synchronous search (several workers).
    levels: Levels,
    /// Choosing the representatives of the fingerprint classes in BFS
    /// order (several workers, `Model::representative_order` or `-coverage`).
    order: Option<Order>,
    /// Archiving the states done with (see `ResumePoint`).
    retention: Retention,
    /// The memory budget.
    budget: MemBudget,
    /// A resumed (or recovered) search: what the resume point (the
    /// checkpoint) accounts for.
    base_generated: u64,
    base_depth: u32,
    base_outdegree: OutdegreeHist,
    /// `Options::safepoint_every`.
    safepoint_every: u64,
    /// The liveness atoms evaluated to record the behavior graph, if
    /// recording.
    live_atoms: Option<&'m (dyn AtomBits<M::State> + Sync)>,
    /// The liveness atoms probed online during primary search to halt
    /// immediately on atom evaluation errors (superset of `live_atoms`: active
    /// even when behavior-graph recording is disabled under `VIEW`,
    /// uncertified `SYMMETRY`, `-tlc` + `SYMMETRY`, or multi-worker `-coverage`
    /// with `representative_order`, whenever the observer permits it).
    probe_live_atoms: Option<&'m (dyn AtomBits<M::State> + Sync)>,
    /// Set when a non-interrupting liveness atom evaluation error (not a
    /// compiled layout miss) occurred during primary search, so BFS halts
    /// instead of expanding deeper levels.
    live_atom_failed: AtomicBool,
    /// First liveness atom error (or non-restartable layout miss) recorded
    /// during `init_phase`'s `tableau` probe before worker `EdgeRec`s exist.
    init_live_error: Mutex<Option<ModelError>>,
    /// A resumed search that records the behavior graph: the states of the
    /// levels before its resume point, whose edges are recorded lazily on the
    /// first periodic check or at finalization (docs/scale.md §8.3).
    periodic: Option<periodic::Periodic>,
    live_pre: Mutex<Vec<Pre<M::State>>>,
    /// Cached pre-resume edge records reconstructed once by `Periodic::check`
    /// and consumed by `finish::live_graph_of` without re-expanding `live_pre`.
    live_pre_edges: Mutex<PreEdges<'m, M::State>>,
    /// Stages 2 and 3 of memory pressure: workers write the full blocks of
    /// their trace logs (liveness edge logs) to disk.
    spill_logs: AtomicBool,
    spill_edges: AtomicBool,
    /// Taking checkpoints (`Options::checkpoint`), if the model can be.
    ckpt: Option<CkptRun>,
    /// All trace and liveness shards, including those without a current worker.
    history: Mutex<History<'m, M::State>>,
    /// Counting coverage (`Options::coverage`): the counts before the
    /// resume point this search resumed from (flat, see `Slot::cov`).
    cov_base: Vec<u64>,
    /// `TLCExt!Trace` (`Model::uses_trace`): the paths to the states found.
    paths: Option<Mutex<PathTable>>,
    /// Safepoint reclamation of the model's value store (`Caps::gc`), if any.
    store_gc: Option<&'m dyn StoreGc<M::State>>,
    /// Per-worker deposited root containers while parked at a safepoint or
    /// waiting at a level barrier (populated only when `store_gc.is_some()`).
    gc_roots: Box<[Mutex<ParkedRoots<'m, M::State>>]>,
    /// Workers currently parked mid-task on `FpSet::Full` (unscanned stack
    /// states): `SP_STORE_GC` is deferred until this drops to 0.
    mid_task_parked: AtomicUsize,
    /// Incremented after every completed `gc_store` cycle so workers waiting
    /// in `park_for_store_gc` know a collection ran before retrying.
    store_gc_epoch: AtomicU64,
    /// Set by a worker retrying a hard allocation failure after a prior GC
    /// left the layout-miss archive intact (or by pressure relief once
    /// `Stage::Frontier` is reached or the archive is dropped): forces the
    /// next `gc_store` cycle to drop archive roots before sweeping.
    store_gc_drop_archive: AtomicBool,
    /// Set while a safepoint `SP_STORE_GC` or pre-replay store collection is
    /// in flight so 50 ms monitor ticks coalesce with the active collection
    /// instead of re-queuing a redundant back-to-back sweep after
    /// `Safepoint::execute` clears `SP_STORE_GC`.
    store_gc_in_flight: AtomicBool,
    /// Post-sweep live store bytes retained while the layout-miss archive was
    /// still kept rooted (`0` once the archive is dropped or no archive-kept
    /// sweep has left bytes behind). Allows `Shared::relieve` to trigger a
    /// one-shot archive-dropping `SP_STORE_GC` when pressure escalates to
    /// `Stage::Frontier` (or after `relieve_archive` drops the archive) even
    /// if little new store growth occurred since the earlier Stage-1 sweep.
    store_gc_archive_live: AtomicUsize,
    /// Zero-regress sweep-line frontier coordinator, active only when
    /// `Model::progress_measure()` is present and compatible with the run.
    sweepline: Option<sweepline::SweepLine<'m, M::State>>,
    /// Partial-order reduction coordinator, active only when
    /// `Model::transition_por()` is present and compatible with the run.
    por: Option<por::PorCoordinator<'m, M::State>>,
}

/// Scoped guard marking `Shared::store_gc_in_flight` active across a safepoint
/// or pre-replay collection, restoring the prior state on normal return or
/// unwind (`CODE-12`).
pub(super) struct StoreGcInFlightGuard<'a> {
    flag: &'a AtomicBool,
    prev: bool,
}

impl<'a> StoreGcInFlightGuard<'a> {
    pub(super) fn enter(flag: &'a AtomicBool) -> Self {
        let prev = flag.swap(true, Ordering::AcqRel);
        Self { flag, prev }
    }
}

impl Drop for StoreGcInFlightGuard<'_> {
    fn drop(&mut self) {
        self.flag.store(self.prev, Ordering::Release);
    }
}

/// Cached pre-resume edge reconstruction state on [`Shared`].
enum PreEdges<'m, S> {
    /// Not yet reconstructed (or `live_pre` is empty).
    Pending,
    /// Successfully reconstructed once during a quiescent `Periodic::check`.
    Ready(Vec<edges::EdgeRec<'m, S>>),
    /// Reconstruction hit a non-IO, non-StoreFull error during a periodic check;
    /// skip retries and retain its exact error for `finish::live_graph_of`,
    /// which reports it without re-expanding the archived pre-resume states.
    Failed(ModelError),
}

/// RAII guard for `StoreGc::set_transient_fallback` so the thread-local hint
/// is always cleared on scope exit or panic.
pub(crate) struct TransientFallbackGuard<'a, S>(&'a dyn StoreGc<S>);

impl<'a, S> TransientFallbackGuard<'a, S> {
    pub(crate) fn enter(gc: &'a dyn StoreGc<S>) -> Self {
        gc.set_transient_fallback(true);
        Self(gc)
    }
}

impl<S> Drop for TransientFallbackGuard<'_, S> {
    fn drop(&mut self) {
        self.0.set_transient_fallback(false);
    }
}

/// Worker-owned containers temporarily deposited into `Shared::gc_roots` while
/// parked at a safepoint or waiting at a level barrier so the safepoint
/// executor can scan every live root across all workers.
struct ParkedRoots<'m, S> {
    reader: Option<Reader<S>>,
    /// Stolen or staged batch tasks currently held by this worker (`Local::batch`).
    batch: Vec<Task<S>>,
    writer: Option<Writer<S>>,
    archive: Option<Writer<S>>,
    cands: Option<CandStore<'m, S>>,
    /// In-flight state objects held on the worker's stack (e.g. current task,
    /// successor, buffered observer states) when parking mid-task.
    in_flight: Vec<S>,
    /// Extra raw store handles from worker thread-local emit buffers.
    extra_handles: Vec<u64>,
}

impl<S> Default for ParkedRoots<'_, S> {
    fn default() -> Self {
        ParkedRoots {
            reader: None,
            batch: Vec::new(),
            writer: None,
            archive: None,
            cands: None,
            in_flight: Vec::new(),
            extra_handles: Vec::new(),
        }
    }
}

/// The path (`live::PathNode`) to each state found at the last two depths:
/// the states to expand, and the parents of the states the search finds
/// (whose representatives several workers choose after the level). The
/// paths of the states expanded before are kept by their descendants'.
#[derive(Default)]
pub(super) struct PathTable {
    nodes: tlx_base::hash::FxMap<LogRef, (u32, Arc<live::PathNode>)>,
    depth: u32,
}

impl PathTable {
    pub(super) fn insert(&mut self, at: LogRef, depth: u32, node: Arc<live::PathNode>) {
        if depth > self.depth {
            self.depth = depth;
            self.nodes.retain(|_, (d, _)| *d + 1 >= depth);
        }
        self.nodes.insert(at, (depth, node));
    }

    fn get(&self, at: LogRef) -> Option<Arc<live::PathNode>> {
        self.nodes.get(&at).map(|(_, n)| n.clone())
    }
}

/// Safepoint request: the test safepoint of `Options::safepoint_every`. (Bit 0
/// of the control word is `safepoint::STOP`; the other bits are free for
/// the requests of other components.)
const SP_TEST: u32 = 1 << 31;

/// Safepoint request: grow the fingerprint set (made at its high
/// watermark, or by a worker that found it at its hard limit).
pub(super) const SP_GROW: u32 = 1 << 1;

/// Safepoint request: drop the fingerprint set's old table (its run is on
/// disk), made by the budget once nothing else is left to give back.
const SP_DROP_OLD: u32 = 1 << 2;

/// Safepoint request: mark-and-sweep unreachable nodes in the model's value store.
pub(super) const SP_STORE_GC: u32 = 1 << 3;

/// The number of test safepoints served in this process (for tests).
static TEST_SAFEPOINTS: AtomicU64 = AtomicU64::new(0);

/// The number of safepoints requested with `Options::safepoint_every` that
/// were served so far in this process.
#[doc(hidden)]
pub fn test_safepoints_served() -> u64 {
    TEST_SAFEPOINTS.load(Ordering::SeqCst)
}

impl<M: Model> Shared<'_, M> {
    /// The control word.
    #[inline]
    fn control(&self) -> &Control {
        self.safepoint.control()
    }

    /// A worker panicked: stop the search and release the barrier and the
    /// safepoints.
    fn abort(&self) {
        self.control().stop();
        self.levels.barrier.break_all();
        self.safepoint.break_all();
    }

    /// Whether the observer stops the search here (`SearchObserver::stop`,
    /// after the initial states): it then stops.
    #[cold]
    #[inline(never)]
    fn observer_stops(&self) -> bool {
        let Some(o) = self.observer else {
            return false;
        };
        if !o.stop(false, self.seen.len() as u64) {
            return false;
        }
        self.halted.store(true, Ordering::Relaxed);
        self.control().stop();
        true
    }

    /// Record the first failure and stop all workers.
    fn fail(&self, outcome: Outcome, at: LogRef) {
        let mut f = self.failure.lock();
        if f.is_none() {
            *f = Some((outcome, at));
        }
        self.control().stop();
    }

    /// Record a non-interrupting liveness atom evaluation error so primary BFS
    /// halts instead of expanding deeper levels.
    pub(super) fn note_live_atom_error(&self, err: Option<ModelError>) {
        if let Some(e) = err {
            let mut slot = self.init_live_error.lock();
            if slot.as_ref().is_none_or(ModelError::is_layout_miss) {
                *slot = Some(e);
            }
        }
        self.live_atom_failed.store(true, Ordering::Release);
    }

    /// Record a non-restartable compiled layout miss from `init_phase`'s
    /// tableau probe without halting primary BFS (post-search liveness falls
    /// back to the interpreter once exploration completes).
    fn note_live_layout_miss(&self, err: ModelError) {
        let mut slot = self.init_live_error.lock();
        if slot.is_none() {
            *slot = Some(err);
        }
    }

    /// Whether a non-interrupting liveness atom evaluation error occurred.
    pub(super) fn live_atom_failed(&self) -> bool {
        self.live_atom_failed.load(Ordering::Acquire)
    }

    /// Take any liveness atom error recorded during `init_phase`.
    pub(super) fn take_init_live_error(&self) -> Option<ModelError> {
        self.init_live_error.lock().take()
    }

    /// Halt primary BFS because a liveness atom failed.
    pub(super) fn halt_on_live_error(&self) {
        self.halted.store(true, Ordering::Relaxed);
        self.control().stop();
    }

    /// Record a violation skipped under `-continue`, keeping an unarchived
    /// target state payload while layout-miss archiving is active so
    /// `ResumePoint::transcode` + `resume_phase` can rewrite its trace-log
    /// fingerprint across layout widenings.
    pub(super) fn record_continued(
        &self,
        outcome: Outcome,
        at: LogRef,
        expand_level: u32,
        in_init: bool,
        state_depth: u32,
        unarchived: Option<&M::State>,
    ) {
        let unarchived = if self.retention.on && !self.retention.off() {
            unarchived.map(|s| match self.model.caps().codec() {
                Some(codec) => {
                    let mut words = vec![0u64; codec.words()];
                    let fp = codec.encode(s, &mut words);
                    UnarchivedState::Words { words: words.into_boxed_slice(), depth: state_depth, fp }
                }
                None => UnarchivedState::Obj(s.clone()),
            })
        } else {
            None
        };
        self.continued.lock().push(ContinuedRecord { outcome, at, expand_level, in_init, state_depth, unarchived });
    }

    /// Release any unarchived state payloads held for layout-miss resume once
    /// archiving has been disabled.
    fn clear_continued_unarchived(&self) {
        for rec in self.continued.lock().iter_mut() {
            rec.unarchived = None;
        }
    }

    /// Serve the safepoint requests `req`: every active worker is parked
    /// (see `safepoint`).
    fn serve_safepoint(&self, req: u32, crew: &Crew<'_>) {
        // Hold `store_gc_in_flight` across the whole safepoint (including any
        // preceding `SP_DROP_OLD` / `SP_GROW`) once `Safepoint::execute` has
        // cleared `SP_STORE_GC`, so 50 ms monitor ticks cannot re-queue a
        // redundant back-to-back sweep before `gc_store()` completes.
        let _gc_in_flight = (req & SP_STORE_GC != 0).then(|| StoreGcInFlightGuard::enter(&self.store_gc_in_flight));
        if req & SP_DROP_OLD != 0 {
            // SAFETY: every active worker is parked, the others hold no
            // reference into the set.
            unsafe { self.seen.drop_old() };
        }
        if req & SP_GROW != 0 {
            self.grow_seen(Some(crew));
        }
        if req & SP_STORE_GC != 0 {
            if self.mid_task_parked.load(Ordering::Acquire) > 0 {
                // A worker is parked inside `FpSet::insert_when_full` or
                // `Order::offer` with unscanned stack states; defer GC until
                // that insert completes and every worker reaches a clean point.
                self.control().request(SP_STORE_GC);
            } else {
                self.gc_store();
            }
        }
        if req & SP_TEST != 0 {
            self.test_safepoint(crew);
        }
    }

    /// The test safepoint: nothing changes the seen set while it lasts.
    fn test_safepoint(&self, crew: &Crew<'_>) {
        let n = self.seen.len();
        crew.broadcast(|_| {
            for _ in 0..64 {
                std::hint::spin_loop();
            }
            assert_eq!(self.seen.len(), n, "a worker inserted a state during a safepoint");
        });
        TEST_SAFEPOINTS.fetch_add(1, Ordering::SeqCst);
    }

    /// Clear `self.seen` at a sweep-line stratum boundary while no worker holds
    /// any reference into the fingerprint set (before workers start, in single-
    /// worker mode between strata, or by the level-barrier leader while all
    /// peer workers are parked at `levels.barrier`).
    pub(super) fn clear_seen_at_stratum_boundary(&self, shrink_to_initial: bool) {
        // SAFETY: called only before workers start, on the sole worker between
        // strata, or by the level-barrier leader while all peer workers are
        // parked at `levels.barrier` and out of safepoints; monitor threads
        // read only atomic counters (`len`, `old_bytes`).
        unsafe { self.seen.clear_exclusive(shrink_to_initial) };
    }

    /// Total distinct states discovered so far across all strata (equals
    /// `self.seen.len()` when sweep-line is inactive).
    pub(super) fn total_distinct(&self) -> u64 {
        match &self.sweepline {
            Some(sl) => sl.total_distinct(&self.seen),
            None => self.seen.len() as u64,
        }
    }

    /// States staged in future sweep-line strata (`0` when inactive).
    pub(super) fn sweepline_queued(&self) -> u64 {
        self.sweepline.as_ref().map_or(0, |sl| sl.queued_future())
    }

    /// States generated so far by the workers (and before the resume point
    /// this search resumed from, if any).
    fn worker_generated(&self) -> u64 {
        self.base_generated + self.slots.iter().map(|s| s.generated.load(Ordering::Relaxed)).sum::<u64>()
    }

    /// The deepest level reached so far.
    fn depth(&self) -> u64 {
        let init = (self.init_generated.load(Ordering::Relaxed) > 0) as u64;
        let sl = self.sweepline.as_ref().map_or(0, |s| s.max_depth());
        self.slots.iter().map(|s| s.max_depth.load(Ordering::Relaxed)).max().unwrap_or(0).max(init).max(self.base_depth as u64).max(sl)
    }
}

impl<M: Model> Shared<'_, M> {
    /// Record the path to new state `s` (log entry `at`, at `depth`), found
    /// by `action` from the state of path `parent` (if the model uses
    /// `TLCExt!Trace`).
    pub(super) fn note_path(&self, at: LogRef, depth: u32, s: &M::State, action: Option<u32>, parent: Option<Arc<live::PathNode>>) {
        if let Some(p) = &self.paths {
            let values = self.model.state_values(s).expect("a model that uses TLCExt!Trace has state values");
            p.lock().insert(at, depth, Arc::new(live::PathNode { values, action, parent }));
        }
    }

    /// The path to the state of log entry `at`, if the model uses
    /// `TLCExt!Trace`.
    fn path_of(&self, at: LogRef) -> Option<live::CurrentPath> {
        self.paths.as_ref().map(|p| p.lock().get(at).map_or(live::CurrentPath::Unavailable, live::CurrentPath::Known))
    }

    /// `f` with the path to the state of log entry `at` as the current
    /// path (`live::with_path`), if the model uses `TLCExt!Trace`.
    fn with_path_of<R>(&self, at: LogRef, f: impl FnOnce() -> R) -> R {
        match self.path_of(at) {
            Some(p) => live::with_path(Some(p), f),
            None => f(),
        }
    }
}

impl<M: Model> live::Source for Shared<'_, M> {
    fn snapshot(&self) -> LiveStats {
        let queued = self.frontier.queued() + self.sweepline_queued();
        LiveStats {
            generated: self.init_generated.load(Ordering::Relaxed) + self.worker_generated(),
            distinct: self.total_distinct(),
            queue: queued,
            // As TLC: 1 while the initial states are computed.
            diameter: self.depth().max(1),
            initial: self.init_distinct.load(Ordering::Relaxed),
            duration_secs: self.start.elapsed().as_secs(),
        }
    }
}

/// Check initial state `s` (logged at `at`) during `init_phase`, rooting `s`
/// through `gc_store_exclusive`, giving collection I/O errors precedence, and
/// latching value-store exhaustion.
fn check_init_state_exclusive<M: Model>(
    shared: &Shared<'_, M>,
    seed: &mut Local<'_, '_, M::State>,
    s: &M::State,
    at: LogRef,
    unarchived: Option<&M::State>,
) -> Option<Failure> {
    let mut io_err = None;
    if let Some(gc) = shared.store_gc {
        let f = check_init_state_gc(shared, s, at, unarchived, &mut |force_drop| match shared.gc_store_exclusive(seed, &[s], force_drop) {
            Ok(()) => true,
            Err(io) => {
                io_err = Some(io);
                false
            }
        });
        if let Some(io) = io_err {
            Some((Outcome::Io(io), NO_PARENT))
        } else {
            if matches!(&f, Some((Outcome::Error(e), _)) if e.is_store_full()) {
                gc.mark_full();
            }
            f
        }
    } else {
        check_init_state_gc(shared, s, at, unarchived, &mut |_| false)
    }
}

/// Check initial state `s` (logged at `at`): invariants (every invariant in
/// order under `-continue`, stopping at the first otherwise), then the
/// state-predicate parts of `PROPERTY` (always non-continuable).
fn check_init_state_gc<M: Model>(
    shared: &Shared<'_, M>,
    s: &M::State,
    at: LogRef,
    unarchived: Option<&M::State>,
    collect: &mut dyn FnMut(bool) -> bool,
) -> Option<Failure> {
    let model = shared.model;
    if !shared.opts.continue_on_violation {
        return init_failure_gc(model, s, at, collect);
    }
    let mut start = 0;
    loop {
        match model.check_invariants_from_gc(s, start, collect) {
            Ok(None) => break,
            Ok(Some(i)) => {
                shared.record_continued(Outcome::InvariantViolated(model.invariant_names()[i].clone()), at, 0, true, 1, unarchived);
                start = i + 1;
            }
            Err(e) => return Some((Outcome::Error(e.on_initial_state(model, s)), at)),
        }
    }
    match model.check_init_property(s) {
        Ok(None) => None,
        Ok(Some(p)) => Some((Outcome::InitPropertyViolated(p), at)),
        Err(e) => Some((Outcome::Error(e.on_initial_state(model, s)), at)),
    }
}

/// The failure, if any, of checking initial state `s` (logged at `at`):
/// invariants, then the state-predicate parts of the properties.
fn init_failure_gc<M: Model>(model: &M, s: &M::State, at: LogRef, collect: &mut dyn FnMut(bool) -> bool) -> Option<Failure> {
    let failure = invariant_failure_gc(model, s, at, collect).or_else(|| match model.check_init_property(s) {
        Ok(None) => None,
        Ok(Some(p)) => Some((Outcome::InitPropertyViolated(p), at)),
        Err(e) => Some((Outcome::Error(e), at)),
    });
    match failure {
        Some((Outcome::Error(e), at)) => Some((Outcome::Error(e.on_initial_state(model, s)), at)),
        f => f,
    }
}

/// The failure, if any, of checking the invariants of state `s` (logged at `at`).
fn invariant_failure<M: Model>(model: &M, s: &M::State, at: LogRef) -> Option<Failure> {
    match model.check_invariants(s) {
        Ok(None) => None,
        Ok(Some(i)) => Some((Outcome::InvariantViolated(model.invariant_names()[i].clone()), at)),
        Err(e) => Some((Outcome::Error(e), at)),
    }
}

/// GC-aware `invariant_failure`: retries only the failing invariant predicate
/// across `collect(force_drop_archive)` without replaying earlier invariants.
fn invariant_failure_gc<M: Model>(model: &M, s: &M::State, at: LogRef, collect: &mut dyn FnMut(bool) -> bool) -> Option<Failure> {
    match model.check_invariants_gc(s, collect) {
        Ok(None) => None,
        Ok(Some(i)) => Some((Outcome::InvariantViolated(model.invariant_names()[i].clone()), at)),
        Err(e) => Some((Outcome::Error(e), at)),
    }
}

pub fn explore<M: Model>(model: &M, opts: &Options) -> Report<M::State> {
    explore_resumable(model, opts, None, false).0
}

/// `explore`, watched by `observer` (see `SearchObserver`).
pub fn explore_observed<M: Model>(model: &M, opts: &Options, observer: &dyn SearchObserver<M::State>) -> Report<M::State> {
    search(model, opts, Start::Init, false, Some(observer)).0
}

/// Where a search starts.
#[allow(clippy::large_enum_variant)] // one per search, passed by value once
pub enum Start<'r, S> {
    /// From the initial states.
    Init,
    /// From a resume point (see `explore_resumable`).
    Resume(ResumePoint<S>),
    /// From a checkpoint (`-recover`): as the checkpointed search would
    /// have gone on (counts, depth, traces).
    Recover(&'r Recovery),
}

/// `explore`, optionally resumed from a resume point (`from`; its states are
/// not checked again), and keeping the states it is done with in an archive
/// when `retain` is true so that a search stopped by an evaluation error can
/// be resumed: the resume point is returned then (unless the archive was
/// dropped under `-maxmem` pressure when disk was unavailable, or the model
/// generated states outside `successors`, see `Model::extra_generated`).
pub fn explore_resumable<M: Model>(
    model: &M,
    opts: &Options,
    from: Option<ResumePoint<M::State>>,
    retain: bool,
) -> (Report<M::State>, Option<ResumePoint<M::State>>) {
    explore_from(model, opts, from.map_or(Start::Init, Start::Resume), retain)
}

/// `explore_resumable`, starting from `from`.
pub fn explore_from<M: Model>(
    model: &M,
    opts: &Options,
    from: Start<'_, M::State>,
    retain: bool,
) -> (Report<M::State>, Option<ResumePoint<M::State>>) {
    search(model, opts, from, retain, None)
}

/// `explore_from`, watched by `observer` if given.
fn search<'m, M: Model>(
    model: &'m M,
    opts: &'m Options,
    from: Start<'_, M::State>,
    retain: bool,
    observer: Option<&'m dyn SearchObserver<M::State>>,
) -> (Report<M::State>, Option<ResumePoint<M::State>>) {
    let start = Instant::now();
    let mut run = run::prepare(model, opts, &from, retain, observer, start);
    // (Worker 0's queue is the first level; it is created after the
    // search's structures it borrows.)
    let mut seed = run.shared.frontier.local(0, run.archiving);
    let (init_logs, init_err) = match run::init(&run.shared, &mut seed, &mut run.stats, from) {
        Ok(r) => r,
        Err(e) => return (finish::in_init_failed(&run, e), None),
    };
    let in_init = init_err.is_some();
    if let Some((o, at)) = init_err {
        run.shared.fail(o, at);
    } else if !run.shared.live_atom_failed() {
        if let (Some(p), 0) = (&opts.progress, run.shared.base_depth) {
            (p.init_done)(run.stats.init_generated, run.stats.init_distinct);
        }
    }
    // (Before the first state is expanded: an observer may stop the search.)
    if !run.shared.control().stopped() {
        run.shared.observer_stops();
    }

    let outs = run::workers(&run, seed, init_logs);
    finish::finalize(run, outs, in_init)
}

/// The seen set of a search: with a disk tier unless the disk may not be
/// used or the table has a fixed size (`-fpmem`); with `-spill always`,
/// a small table that rotates to disk early (testing).
fn fp_set(opts: &Options) -> FpSet {
    let mut config = opts.fp.within(opts.maxmem);
    if config.fixed || !opts.spill.enabled() {
        return FpSet::with_config(config);
    }
    if opts.spill.mode() == SpillMode::Always {
        config = config.forced_disk();
    }
    FpSet::with_config(config).with_disk(opts.spill.clone())
}

/// What `init_phase` and `resume_phase` produce: the trace logs to continue
/// (per worker; worker 0's only for the initial states) and the first failure.
type InitResult = Result<(Vec<TraceLog>, Option<Failure>), ModelError>;

/// Generate the initial states on this thread: constraints, seen set and
/// invariants. Distinct ones go to `seed` (worker 0's next level: the first
/// level of the search) and get entries in the returned trace log (the
/// start of worker 0's log).
/// Also returns the first failure.
fn init_phase<M: Model>(shared: &Shared<'_, M>, seed: &mut Local<'_, '_, M::State>, stats: &mut Stats) -> InitResult {
    let model = shared.model;
    let observer = shared.observer;
    let mut log = TraceLog::new(shared.opts.queue.seg_bytes);
    let mut err = None;
    // An error of the observer (`SearchObserver::on_init`).
    let mut observed = None;
    // The distinct initial states, in order (choosing representatives in
    // BFS order).
    let mut seq = Vec::new();
    // Whether an observer stopped the search (`SearchObserver::stop`).
    let mut stopped = false;
    // Per-init sweep-line duplicate pre-filter & staged counter (used only when
    // `shared.sweepline` is `Some`).
    let mut init_filter = sweepline::ExactFilter::default();
    let mut init_staged = 0u64;
    let keep_enumerating = |err: &Option<Failure>, observed: &Option<ModelError>, stopped: bool| -> bool {
        if stopped || observed.is_some() {
            return false;
        }
        match err {
            None => true,
            // DoInitFunctor keeps enumerating after FingerprintException
            // (catch(Throwable)), unlike EvalException / TLCRuntimeException.
            Some((Outcome::Error(e), _)) if e.kind == crate::ErrorKind::FunctionDomain => true,
            Some(_) => false,
        }
    };
    let generated = {
        let res = model.init_states_gc(&mut |ev| {
            let s = match ev {
                crate::model::GcEvent::Emit(s, _) => s,
                crate::model::GcEvent::Collect { force_drop_archive } => {
                    if let Err(io) = shared.gc_store_exclusive(seed, &[], force_drop_archive) {
                        err = Some((Outcome::Io(io), NO_PARENT));
                        return false;
                    }
                    return keep_enumerating(&err, &observed, stopped);
                }
            };
            if stopped || err.is_some() || observed.is_some() {
                // DoInitFunctor keeps enumerating after FingerprintException
                // (catch(Throwable)), unlike EvalException / TLCRuntimeException.
                // Later states count but are neither fingerprinted nor checked.
                if !stopped && matches!(&err, Some((Outcome::Error(e), _)) if e.kind == crate::ErrorKind::FunctionDomain) {
                    stats.init_generated += 1;
                    shared.init_generated.store(stats.init_generated, Ordering::Relaxed);
                }
                return keep_enumerating(&err, &observed, stopped);
            }
            stats.init_generated += 1;
            shared.init_generated.store(stats.init_generated, Ordering::Relaxed);
            let mut io_err = None;
            let in_model = if let Some(gc) = shared.store_gc {
                let res = model.constraint_gc(&s, &mut |force_drop| match shared.gc_store_exclusive(seed, &[&s], force_drop) {
                    Ok(()) => true,
                    Err(io) => {
                        io_err = Some(io);
                        false
                    }
                });
                if let Err(ref e) = res {
                    if e.is_store_full() && io_err.is_none() {
                        gc.mark_full();
                    }
                }
                res
            } else {
                model.constraint(&s)
            };
            if let Some(io) = io_err {
                err = Some((Outcome::Io(io), NO_PARENT));
                return false;
            }
            let in_model = match in_model {
                Ok(b) => b,
                Err(e) => {
                    err = Some((Outcome::Error(e.on_initial_state(model, &s)), NO_PARENT));
                    return keep_enumerating(&err, &observed, stopped);
                }
            };
            let fp = model.fingerprint(&s);
            if !in_model {
                // Not added to the seen set, but invariants are still checked.
                let lr = log_ref(0, log.push(NO_PARENT, fp));
                if let Some(o) = observer {
                    o.on_new_state(&s, fp, 1, None);
                }
                err = check_init_state_exclusive(shared, seed, &s, lr, Some(&s));
                return keep_enumerating(&err, &observed, stopped);
            }
            if let Some(sl) = &shared.sweepline {
                err = sl.admit_init(shared, seed, &mut log, &mut init_filter, &mut init_staged, s, fp);
                return keep_enumerating(&err, &observed, stopped);
            }
            // (The workers have not started yet.)
            match shared.insert_exclusive(fp) {
                Ok(true) => {
                    let lr = log_ref(0, log.push(NO_PARENT, fp));
                    if shared.order.is_some() {
                        seq.push(lr);
                    }
                    stats.init_distinct += 1;
                    shared.init_distinct.store(stats.init_distinct, Ordering::Relaxed);
                    // As TLC, the state is queued before it is checked (this
                    // shows in `TLCGet("queue")`).
                    let t = s.clone();
                    shared.note_path(lr, 1, &s, None, None);
                    if let Some(por) = &shared.por {
                        por.record_init(fp);
                    }
                    seed.push_new(Task { state: s, log: lr, depth: 1 }, fp);
                    if let Some(o) = observer {
                        o.on_new_state(&t, fp, 1, None);
                    }
                    // TLC's DoInitFunctor calls LiveCheck.addInitState after
                    // enqueueing a new state, before checking its invariants.
                    if let Some(o) = observer {
                        if shared.store_gc.is_some() {
                            let mut io_err = None;
                            observed = o
                                .on_init_gc(&t, stats.init_generated - 1, &mut |extra, force_drop| {
                                    let mut in_flight = Vec::with_capacity(1 + extra.len());
                                    in_flight.push(&t);
                                    in_flight.extend_from_slice(extra);
                                    match shared.gc_store_exclusive(seed, &in_flight, force_drop) {
                                        Ok(()) => true,
                                        Err(io) => {
                                            io_err = Some(io);
                                            false
                                        }
                                    }
                                })
                                .err();
                            if let Some(io) = io_err {
                                err = Some((Outcome::Io(io), NO_PARENT));
                            }
                        } else {
                            observed = o.on_init(&t, stats.init_generated - 1).err();
                        }
                    }
                    if observed.is_none() && err.is_none() {
                        if let Some(atoms) = shared.probe_live_atoms {
                            let mut io_err = None;
                            let r = init_tableau_gc(shared, seed, atoms, &t, &mut io_err);
                            if let Some(io) = io_err {
                                err = Some((Outcome::Io(io), NO_PARENT));
                            } else if let Err(e) = r {
                                if e.is_store_full() || model.caps().interrupts(&e) {
                                    err = Some((Outcome::Error(e.on_initial_state(model, &t)), lr));
                                } else if e.is_layout_miss() {
                                    shared.note_live_layout_miss(e);
                                } else {
                                    shared.note_live_atom_error(Some(e));
                                    stopped = true;
                                    return false;
                                }
                            }
                        }
                    }
                    if observed.is_none() && !stopped && err.is_none() {
                        err = check_init_state_exclusive(shared, seed, &t, lr, None);
                    }
                    if err.is_none() && shared.store_gc.is_some_and(|gc| gc.needs_gc()) {
                        if let Err(io) = shared.gc_store_exclusive(seed, &[], false) {
                            err = Some((Outcome::Io(io), NO_PARENT));
                        }
                    }
                    if stats.init_distinct.is_multiple_of(INIT_TICK) && shared.budget.limited() && err.is_none() {
                        err = init_relieve(shared, seed, &mut log);
                    }
                    if let (Some(o), None, false) = (observer, &err, stopped) {
                        stopped = observed.is_none() && o.stop(true, stats.init_distinct);
                    }
                }
                Ok(false) => {}
                Err(_) => err = Some(fp_set_full(&shared.seen)),
            }
            keep_enumerating(&err, &observed, stopped)
        });
        if err.is_none() && observed.is_none() {
            if let Err(ref e) = res {
                if e.is_store_full() {
                    if let Some(gc) = shared.store_gc {
                        gc.mark_full();
                    }
                }
            }
        }
        res
    };
    if stopped {
        shared.halted.store(true, Ordering::Relaxed);
        shared.control().stop();
    }
    // TLC stops generating initial states at the first failure (an
    // invariant violated by an initial state): an error the model raises
    // in an initial state it would have generated later is not reached.
    if err.is_none() && !shared.live_atom_failed() {
        if let Err(e) = generated {
            if !shared.continued.lock().is_empty() {
                err = Some((Outcome::Error(e), NO_PARENT));
            } else {
                if let Some(sl) = &shared.sweepline {
                    sl.count_init_strata_on_error(shared, stats);
                }
                return Err(e);
            }
        } else if let Some(e) = observed {
            if !shared.continued.lock().is_empty() {
                err = Some((Outcome::Error(e), NO_PARENT));
            } else {
                return Err(e);
            }
        }
    }
    if let Some(o) = &shared.order {
        o.start(Arc::new(Positions::of_seq(&seq)));
    }
    if let Some(sl) = &shared.sweepline {
        if err.is_none() && !stopped {
            if let Err(f) = sl.finalize_init_strata(shared, seed, &mut log, stats) {
                err = Some(f);
            }
        } else {
            sl.count_init_strata_on_error(shared, stats);
        }
    }
    Ok((vec![log], err))
}

/// Evaluate `atoms.init_tableau(t)` on a newly admitted initial state during
/// `init_phase`, delegating `StoreFull` retries to `store_gc::retry_store_gc`
/// while keeping `t` rooted across exclusive value-store collections.
fn init_tableau_gc<M: Model>(
    shared: &Shared<'_, M>,
    seed: &mut Local<'_, '_, M::State>,
    atoms: &(dyn AtomBits<M::State> + Sync),
    t: &M::State,
    io_err: &mut Option<String>,
) -> Result<(), ModelError> {
    retry_store_gc(
        shared.store_gc,
        || atoms.init_tableau(t),
        |force_drop| match shared.gc_store_exclusive(seed, &[t], force_drop) {
            Ok(()) => true,
            Err(io) => {
                *io_err = Some(io);
                false
            }
        },
    )
}

/// Initial states between two applications of the memory budget while
/// they are generated (`init_relieve`).
pub(super) const INIT_TICK: u64 = 1 << 14;

/// Report progress at `p.first`, then every `p.every`, until `done`.
fn progress_monitor<M: Model>(shared: &Shared<'_, M>, p: &Progress, done: &tlx_base::par::Done) {
    let mut next = p.first;
    tlx_base::par::every(Duration::from_millis(50), done, || {
        if shared.start.elapsed() >= next && !done.is_set() {
            (p.report)(&live::Source::snapshot(shared));
            next += p.every.max(Duration::from_millis(100));
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keep_last_without_a_checkpoint() {
        assert!(!Checkpointer::new(CheckpointConfig::default()).keep_last());
    }
}

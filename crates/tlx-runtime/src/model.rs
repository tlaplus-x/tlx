//! The interface between a model (interpreted or compiled) and the explorer.

use std::fmt;

use crate::explore::AtomBits;
use crate::queue::StateCodec;

/// Error raised while evaluating the model (TLC "evaluation error").
#[derive(Clone, Debug)]
pub struct ModelError {
    pub message: String,
    /// The class of the error, which decides how TLC reports it (message
    /// code, exit status).
    pub kind: ErrorKind,
    /// What was being evaluated when the error occurred.
    pub context: ErrorContext,
    /// Whether the model already incremented `Model::extra_generated()` for
    /// this failing state (e.g., an incomplete successor or a `VIEW`/symmetry
    /// error). Used by pipelined expansion to avoid over-counting when an
    /// earlier buffered successor already stopped the search.
    pub counted_generated: bool,
    /// Whether the failure occurred while materializing a plain-domain
    /// function for state fingerprinting (TLC's `FcnLambdaValue.toFcnRcd()`
    /// wrapping the body error in `FingerprintException`).
    pub in_fingerprint: bool,
}

impl PartialEq for ModelError {
    fn eq(&self, other: &Self) -> bool {
        self.message == other.message && self.kind == other.kind && self.context == other.context
    }
}

impl Eq for ModelError {}

/// What was being evaluated when an error occurred, as far as it changes
/// how TLC reports the error.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ErrorContext {
    #[default]
    Other,
    /// The successors of a state (TLC reports a general error as an
    /// unexpected exception).
    NextState,
    /// Invariant `name` ("Evaluating invariant ... failed").
    Invariant(String),
    /// Action property `name` ("Evaluating action property ... failed").
    ActionProperty(String),
    /// The checks of an initial state, rendered (constraints, invariants):
    /// "While working on the initial state".
    InitialState(String),
    /// A state some variable has no value in (TLC: "not completely
    /// specified"): an initial state (`action` None) or a successor by
    /// action `action`, rendered with `null` for the missing values.
    IncompleteState { action: Option<u32>, state: String, missing: Vec<String> },
    /// The assumption at this location ("Evaluating assumption ... failed").
    Assumption(String),
    /// The predicates of the temporal properties or of fairness (TLC
    /// evaluates them as states are found: `LiveCheck.addInitState` /
    /// `addNextState`).
    Liveness,
}

/// Classes of evaluation errors that TLC reports differently (with their
/// own message codes, tlc2.output.EC, and exit statuses).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ErrorKind {
    /// Any other error (TLC: a `RuntimeException`, EC.GENERAL).
    #[default]
    General,
    /// Explicit function application outside its domain (a TLC value
    /// operation wrapped in FingerprintException); reported as General.
    FunctionDomain,
    /// An unsupported construct (TLC: an `UnsupportedOperationException`).
    Unsupported,
    /// `Assert(FALSE, ...)` (TLC_VALUE_ASSERT_FAILED).
    AssertFailed,
    /// Division by zero (TLC_MODULE_DIVISION_BY_ZERO).
    DivisionByZero,
    /// An argument outside an operator's domain (TLC_MODULE_ARGUMENT_ERROR).
    ArgumentError,
    /// An integer result outside TLC's range (TLC_MODULE_OVERFLOW).
    Overflow,
    /// `0^0` (TLC_MODULE_NULL_POWER_NULL).
    NullPowerNull,
    /// `Head` / `Tail` of the empty sequence (TLC_MODULE_APPLY_EMPTY_SEQ).
    ApplyEmptySeq,
    /// An integer literal outside TLC's range (TLC_INTEGER_TOO_BIG).
    IntegerTooBig,
    /// Not an error of the spec: a value did not fit the layout of a
    /// compiled model, which stops the search to widen the layout and
    /// resume (`Effects::interrupts`). Reported, if ever, as a general error.
    LayoutMiss,
    /// Not an error of the spec: a run-owned value store hit its byte budget.
    /// The explorer triggers safepoint reclamation and retries, or stops if
    /// the live root set genuinely exceeds `-maxmem`.
    StoreFull,
}

impl ModelError {
    pub fn new(message: impl Into<String>) -> ModelError {
        ModelError::of_kind(ErrorKind::General, message)
    }

    pub fn of_kind(kind: ErrorKind, message: impl Into<String>) -> ModelError {
        ModelError { message: message.into(), kind, context: ErrorContext::Other, counted_generated: false, in_fingerprint: false }
    }

    /// Record whether the failure came from function materialization during
    /// fingerprinting (TLC's `FingerprintException` / `toFcnRcd()`).
    pub fn with_in_fingerprint(mut self, in_fingerprint: bool) -> ModelError {
        self.in_fingerprint = in_fingerprint;
        self
    }

    /// Mark that the model already counted the failing state in
    /// `Model::extra_generated()`.
    pub fn with_counted_generated(mut self) -> ModelError {
        self.counted_generated = true;
        self
    }

    /// Whether this is a layout miss of a compiled model (`ErrorKind::LayoutMiss`).
    pub fn is_layout_miss(&self) -> bool {
        self.kind == ErrorKind::LayoutMiss
    }

    /// Whether this is a value-store budget hit (`ErrorKind::StoreFull`).
    pub fn is_store_full(&self) -> bool {
        self.kind == ErrorKind::StoreFull
    }

    /// The error, raised in `context`.
    pub fn within(mut self, context: ErrorContext) -> ModelError {
        self.context = context;
        self
    }

    /// The error, raised while checking initial state `s`.
    pub fn on_initial_state<M: Model + ?Sized>(self, m: &M, s: &M::State) -> ModelError {
        self.within(ErrorContext::InitialState(m.render(s)))
    }

    /// The error, raised while computing successors (unless it already
    /// has a context, e.g. an invariant checked as successors are found).
    pub fn in_next_state(self) -> ModelError {
        match self.context {
            ErrorContext::Other => self.within(ErrorContext::NextState),
            _ => self,
        }
    }
}

impl fmt::Display for ModelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

/// The message (so that an error can be used as its text).
impl std::ops::Deref for ModelError {
    type Target = str;

    fn deref(&self) -> &str {
        &self.message
    }
}

impl From<String> for ModelError {
    fn from(message: String) -> ModelError {
        ModelError::new(message)
    }
}

impl From<&str> for ModelError {
    fn from(message: &str) -> ModelError {
        ModelError::new(message)
    }
}

/// Writing the states of a model without a word codec as bytes and reading
/// them back (`StateFormat::Bytes`; used for checkpoints and for compressed/
/// spilled frontier queue segments under memory pressure or `-spill always`).
pub trait Persist<S>: Sync {
    /// Append state `s` to `out`.
    fn write_state(&self, s: &S, out: &mut Vec<u8>) -> Result<(), String>;
    /// The state `write_state` wrote as `b`, of depth `depth` and
    /// fingerprint `fp`.
    fn read_state(&self, b: &[u8], depth: u32, fp: u64) -> Result<S, String>;
}

/// How the states of a model are written (`Caps::format`).
pub enum StateFormat<'a, S> {
    /// As compact words (`crate::queue`): queued states are stored so under
    /// pressure or when explicitly requested, and checkpoints write them so.
    Words(&'a dyn StateCodec<S>),
    /// As serialized bytes (`crate::queue`, checkpoints): queued states stay
    /// as objects by default and switch to spillable byte segments under
    /// memory pressure or when explicitly requested, and checkpoints write
    /// them as bytes.
    Bytes(&'a dyn Persist<S>),
}

impl<S> Clone for StateFormat<'_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S> Copy for StateFormat<'_, S> {}

/// Side effects of evaluation across the searches of a run that are
/// interrupted and resumed (`Caps::effects`; docs/design.md §6.5.3).
pub trait Effects: Sync {
    /// Called on a worker's thread before it expands the first state of a
    /// level while the explorer retains states for a resumed search (a
    /// resumed search expands that level again) ...
    fn mark(&self) {}

    /// ... and when the worker ends.
    fn worker_end(&self) {}

    /// While `on`, the explorer evaluates again states a search expanded
    /// already (the levels before a resume point, expanded for their
    /// liveness edges after the search): output that evaluation would
    /// print again (Print, PrintT) is not printed.
    fn replaying(&self, _on: bool) {}

    /// Whether error `e` interrupts the search to have it resumed by
    /// another model (a compiled model's layout miss): the explorer then
    /// rebuilds no trace (which would evaluate the model again).
    fn interrupts(&self, _e: &ModelError) -> bool {
        false
    }

    /// Whether error `e` can be consumed as a `ResumePoint` by the caller
    /// (`explore_resumable`). Defaults to any non-`StoreFull` error so general
    /// callers keep the full `explore_resumable` contract; the compiled driver
    /// overrides this to `self.interrupts(e)` so terminal evaluation errors
    /// release the archive for GC-backed counterexample replay.
    fn resumes(&self, e: &ModelError) -> bool {
        !e.is_store_full()
    }
}

/// Checkpoints (docs/scale.md §9): what a model keeps besides its states
/// (`Caps::checkpoint`).
pub trait Checkpointed: Sync {
    /// The model's own files, as (name, contents) (e.g. the string table,
    /// the compiled tier's layouts), given back by
    /// `checkpoint::Recovery::file`. Called while no worker runs.
    fn files(&self) -> Result<Vec<(String, Vec<u8>)>, String> {
        Ok(Vec::new())
    }

    /// What the evaluation keeps on the current thread, a worker of the
    /// search (its TLCSet registers).
    fn worker_snapshot(&self) -> Result<Vec<u8>, String> {
        Ok(Vec::new())
    }

    /// What the evaluation keeps for the main thread (the TLCSet registers
    /// the workers start from). Called while no worker runs.
    fn main_snapshot(&self) -> Result<Vec<u8>, String> {
        Ok(Vec::new())
    }

    /// Recovering from a checkpoint: the main thread's state is `main`
    /// (`main_snapshot`), worker `i` of the recovered search starts from
    /// `snaps[i]` (`worker_snapshot` of worker `i` of the checkpointed
    /// one, which may have had another number of workers; the others start
    /// from the main thread's).
    fn restore_workers(&self, _main: &[u8], _snaps: &[Vec<u8>]) -> Result<(), String> {
        Ok(())
    }

    /// Whether the model hit a recoverable resource limit (such as value-store
    /// budget exhaustion) and wants the last committed checkpoint preserved
    /// when the search finishes so the user can retry with more resources.
    fn keep_checkpoint(&self) -> bool {
        false
    }
}

/// Outcome of one safepoint collection of a model's value store.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GcResult {
    pub live_bytes: usize,
    pub budget: usize,
    pub reclaimed_bytes: u64,
    pub full: bool,
}

/// Escalation stage for one value-store GC retry after `ErrorKind::StoreFull`.
///
/// Defined once here and shared across explorer workers, liveness checking,
/// archive replay, and compiled predicate/emission paths so every retry loop
/// escalates consistently.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreGcRetry {
    /// Drop the optional layout-miss archive during collection to free its
    /// handles before retrying.
    pub force_drop_archive: bool,
    /// Enable the thread-local interpreter fallback
    /// (`StoreGc::set_transient_fallback`) so a single evaluation's discarded
    /// transient intermediates do not re-overflow an archive-free store.
    pub transient_fallback: bool,
}

impl StoreGcRetry {
    /// Ordered retry stages after an initial `StoreFull` failure:
    /// 1. Collect while keeping the layout-miss archive.
    /// 2. Collect and drop the layout-miss archive.
    /// 3. Collect (archive-free) and fall back to the interpreter for transients.
    /// 4. Final archive-free + interpreter-fallback retry (handles concurrent worker races).
    pub const STAGES: [Self; 4] = [
        Self { force_drop_archive: false, transient_fallback: false },
        Self { force_drop_archive: true, transient_fallback: false },
        Self { force_drop_archive: true, transient_fallback: true },
        Self { force_drop_archive: true, transient_fallback: true },
    ];

    /// Retry stages for compiled-only evaluation before switching explicitly
    /// to the interpreter: soft collect, then archive-free collect.
    pub const COMPILED_STAGES: [Self; 2] = [Self::STAGES[0], Self::STAGES[1]];
}

/// Live-root mark-and-sweep reclamation for a model's run-owned value store
/// (`Caps::gc`). Only present for models with `Shape::Ref` slots.
///
/// # Root-tracking safety contract
///
/// Reclamation is non-moving mark-and-sweep over handles held in states (`S`)
/// and encoded words. Any runtime, explorer, or liveness path that can trigger
/// or reach a safepoint or `collect` callback MUST uphold all of the following:
///
/// 1. **Complete live-root reporting:** Every `S` or raw handle that can still
///    be read, hashed, decoded, or passed to the model after `collect` returns
///    MUST be visited by `visit_roots` (via `mark_state`, `mark_words`, or
///    `take_thread_roots`). Omitting a live handle allows its backing node to
///    be swept while still referenced. In particular, callers must cover:
///    - queued/frontier states (global queues, worker-local readers, writers,
///      batches, spilled segments, and any retained layout-miss archive),
///    - candidate/ordering buffers (`CandStore`) and retained observer,
///      initial, parent, or counterexample replay states (`path`, `trace`,
///      `prefix`, `cur`, `admitted`, `rejected`, `memo`, pending buffers),
///    - in-flight states held on the stack across a predicate, action, or edge
///      recorder call (`s`, `t`, `extra`), and
///    - pending thread-local un-emitted handles (`take_thread_roots`, such as
///      compiled emit buffers held across mid-emission [`GcEvent::Collect`]).
/// 2. **Exclusive safepoint:** Callers must hold [`StoreGc::enter_scope`] for
///    the run and invoke [`StoreGc::collect`] only when no other thread
///    concurrently reads or pins the store (at a worker safepoint barrier in
///    multi-worker search, or exclusively during init, recovery, archive
///    migration, and replay).
/// 3. **Exhaustion handling:** When retries through [`StoreGcRetry::STAGES`]
///    still fail with `ErrorKind::StoreFull`, callers must latch
///    [`StoreGc::mark_full`] (preserving any committed checkpoint) and
///    propagate the `StoreFull` error rather than masking it as a rejected
///    state or replay failure.
pub trait StoreGc<S>: Sync {
    /// Enter a GC-managed search scope (returns an RAII guard kept for the run).
    fn enter_scope(&self) -> Box<dyn std::any::Any + Send + Sync>;

    /// Whether the store has crossed its soft limit or hit its budget and
    /// wants a safepoint collection.
    fn needs_gc(&self) -> bool;

    /// Whether the store holds enough uncollected allocations since its last
    /// sweep that a process-wide `-maxmem` over-budget episode should trigger
    /// a safepoint `SP_STORE_GC`.
    fn should_collect_on_pressure(&self, _mem_budget: usize) -> bool {
        false
    }

    /// Permanently mark the store exhausted after a GC-backed retry still
    /// could not fit the live root set within the budget.
    fn mark_full(&self);

    /// Visit every store handle in a live state object `s`.
    fn mark_state(&self, s: &S, mark: &mut dyn FnMut(u64));

    /// Visit every store handle in an encoded state's words.
    fn mark_words(&self, words: &[u64], mark: &mut dyn FnMut(u64));

    /// Collect any pending thread-local un-emitted store handles held on the
    /// calling worker thread (e.g. compiled emit buffer words) into `out`
    /// before parking at a safepoint.
    fn take_thread_roots(&self, _out: &mut Vec<u64>) {}

    /// Run one safepoint mark-and-sweep collection over all live roots
    /// enumerated by `visit_roots`. If `visit_roots` returns `Err(msg)`,
    /// aborts before sweeping and returns `Err(msg)`.
    fn collect(&self, visit_roots: &mut dyn FnMut(&mut dyn FnMut(u64)) -> Result<(), String>) -> Result<GcResult, String>;

    /// Hint to compiled predicate/atom evaluation on the calling thread to
    /// fall back to the interpreter when a single evaluation's transient
    /// store intermediates still overflow a freshly-collected archive-free store.
    fn set_transient_fallback(&self, _on: bool) {}
}

/// Event delivered by [`Model::action_successors_gc`] and
/// [`Model::init_states_gc`], allowing a model to request a value-store
/// collection mid-emission (e.g. during VIEW/SYMMETRY fingerprinting or
/// interpreted state encoding) without re-running the action or re-emitting
/// earlier successors.
///
/// Handlers of [`GcEvent::Collect`] must uphold the root-tracking safety
/// contract on [`StoreGc`]: deposit or pass every in-flight state held across
/// the callback (plus `take_thread_roots`) before running collection.
pub enum GcEvent<S> {
    /// Deliver one generated state (with its action index, or `0` for Init).
    /// Return `false` to stop generation immediately.
    Emit(S, u32),
    /// Request a value-store GC keeping the caller's in-flight state and any
    /// buffered thread-local emit handles rooted. `force_drop_archive` forces
    /// dropping the layout-miss archive before retrying the allocation.
    /// Return `false` if the search has stopped.
    Collect { force_drop_archive: bool },
}

/// Event delivered by [`Model::successors_pipelined`].
///
/// Pipelined explorers buffer emitted successors in a FIFO prefetch ring; a
/// model that pauses a fused batch (e.g. on a live buffer budget or partial
/// bailout) emits [`SuccessorEvent::Flush`] before replaying subsequent actions
/// so buffered earlier-action violations halt immediately without running large
/// later actions.
pub enum SuccessorEvent<S> {
    /// Deliver one generated successor and its action index. Return `false` to
    /// stop generation immediately.
    Emit(S, u32),
    /// Account for `count` duplicate successors produced by `action` that were
    /// already present in `FpSet` and filtered in-kernel before state
    /// materialization.
    Filtered { count: u64, action: u32 },
    /// Drain and check all buffered successors before continuing with later
    /// actions. Return `false` if checking them halted expansion.
    Flush,
}

/// Sweep `actions` in declaration order via [`Model::action_successors`],
/// stopping on early consumer return (`false`) or after the first emitting
/// prioritized action (`i < model.prioritized_action_count()`), and emitting
/// [`SuccessorEvent::Flush`] between actions when `drain_actions` is `true`.
pub fn sweep_actions_pipelined<M: Model + ?Sized>(
    model: &M,
    s: &M::State,
    actions: std::ops::Range<usize>,
    drain_actions: bool,
    out: &mut dyn FnMut(SuccessorEvent<M::State>) -> bool,
) -> Result<(), ModelError> {
    let prio = model.prioritized_action_count();
    let end = actions.end;
    for i in actions {
        let mut emitted = false;
        let go = model.action_successors(s, i as u32, &mut |t, a| {
            emitted = true;
            out(SuccessorEvent::Emit(t, a))
        })?;
        if !go || (i < prio && emitted) {
            break;
        }
        if drain_actions && i + 1 < end && !out(SuccessorEvent::Flush) {
            break;
        }
    }
    Ok(())
}

/// Certified monotonic progress measure `Ψ(s)` for zero-regress sweep-line
/// safety exploration (`∀ (s, t) ∈ Next, progress(s) <= progress(t)`).
pub trait ProgressMeasure<S>: Sync {
    fn progress(&self, s: &S) -> Result<u32, ModelError>;
}

/// Maximum number of actions supported by [`TransitionPor`] `u64` bitmasks.
pub const MAX_POR_ACTIONS: usize = 64;

/// Stubborn action selection returned by [`TransitionPor::select_actions`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PorSelection {
    /// Bitmask of candidate actions selected for expansion at `s` (`1 << a`).
    /// `u64::MAX` (masked to `n_actions`) means full expansion (no stubborn reduction).
    pub stubborn_mask: u64,
    /// Whether `stubborn_mask` is a strict stubborn reduction requiring the
    /// GSEA Open/Closed cycle proviso check.
    pub requires_cycle_proviso: bool,
}

/// Certified partial-order reduction hooks for BFS stubborn sets, multi-arrival
/// sleep-set intersection, and the GSEA Open/Closed cycle proviso.
pub trait TransitionPor<S>: Sync {
    /// Select a certified stubborn action subset at state `s`.
    fn select_actions(&self, s: &S) -> Result<PorSelection, ModelError>;
    /// Certified symmetric independence mask for `action`: bit `b` is 1 iff
    /// `(action, b)` is certified independent (used for BFS sleep-set propagation).
    fn independent_with(&self, action: u32) -> u64;
    /// Whether action indices referenced by [`Self::independent_with`] are
    /// certified invariant across distinct concrete representatives sharing the
    /// same `Model::fingerprint` (e.g. certified state projections or
    /// `G`-invariant actions under Emerson–Jha–Peled orbit POR).
    ///
    /// Defaults to `false`: when `Model::coarse_fingerprint()` is `true` and
    /// this returns `false`, the runtime disables BFS sleep-set propagation
    /// (keeping stubborn-set reduction and the GSEA cycle proviso active) so an
    /// un-permuted action bit cannot sleep the sole outgoing transition of a
    /// differently oriented orbit representative.
    fn sleep_set_coarse_safe(&self) -> bool {
        false
    }
}

/// The optional capabilities of a model (`Model::caps`): None is "not
/// supported". The accessors give the defaults of a model without a
/// capability.
pub struct Caps<'a, S> {
    /// How states are written; None: they are queued as objects and the
    /// model cannot be checkpointed.
    pub format: Option<StateFormat<'a, S>>,
    /// The liveness atoms to evaluate on every expanded state and step
    /// while searching (recording the behavior graph when `record_live_graph`
    /// is true, or probing online for atom evaluation errors otherwise);
    /// None: no temporal properties to check.
    pub live_atoms: Option<&'a (dyn AtomBits<S> + Sync)>,
    /// Whether primary BFS may record the liveness behavior graph from
    /// `live_atoms` (`Report::live_graph`). False under uncertified
    /// `VIEW`/`SYMMETRY` or `-tlc` + `SYMMETRY`, where post-search liveness
    /// checks concrete states while primary BFS still probes `live_atoms`
    /// online to halt immediately on evaluation errors.
    pub record_live_graph: bool,
    /// Side effects across interrupted and resumed searches.
    pub effects: Option<&'a dyn Effects>,
    /// What checkpoints keep besides the states.
    pub checkpoint: Option<&'a dyn Checkpointed>,
    /// Safepoint reclamation of a run-owned value store, if any.
    pub gc: Option<&'a dyn StoreGc<S>>,
}

impl<S> Default for Caps<'_, S> {
    fn default() -> Self {
        Caps { format: None, live_atoms: None, record_live_graph: true, effects: None, checkpoint: None, gc: None }
    }
}

impl<'a, S> Caps<'a, S> {
    /// The codec of the states, if they are written as words.
    pub fn codec(&self) -> Option<&'a dyn StateCodec<S>> {
        match self.format {
            Some(StateFormat::Words(c)) => Some(c),
            _ => None,
        }
    }

    /// How the states are written as bytes, if they are.
    pub fn persist(&self) -> Option<&'a dyn Persist<S>> {
        match self.format {
            Some(StateFormat::Bytes(p)) => Some(p),
            _ => None,
        }
    }

    /// `Effects::mark`.
    pub fn mark(&self) {
        if let Some(e) = self.effects {
            e.mark();
        }
    }

    /// `Effects::worker_end`.
    pub fn worker_end(&self) {
        if let Some(e) = self.effects {
            e.worker_end();
        }
    }

    /// `Effects::replaying`.
    pub fn replaying(&self, on: bool) {
        if let Some(e) = self.effects {
            e.replaying(on);
        }
    }

    /// `Effects::interrupts`.
    pub fn interrupts(&self, e: &ModelError) -> bool {
        self.effects.is_some_and(|x| x.interrupts(e))
    }

    /// `Effects::resumes` (defaults to `!e.is_store_full()` when no `Effects`
    /// capability is installed).
    pub fn resumes(&self, e: &ModelError) -> bool {
        self.effects.map_or(!e.is_store_full(), |x| x.resumes(e))
    }

    /// `Checkpointed::files`.
    pub fn checkpoint_files(&self) -> Result<Vec<(String, Vec<u8>)>, String> {
        self.checkpoint.map_or(Ok(Vec::new()), |c| c.files())
    }

    /// `Checkpointed::worker_snapshot`.
    pub fn worker_snapshot(&self) -> Result<Vec<u8>, String> {
        self.checkpoint.map_or(Ok(Vec::new()), |c| c.worker_snapshot())
    }

    /// `Checkpointed::main_snapshot`.
    pub fn main_snapshot(&self) -> Result<Vec<u8>, String> {
        self.checkpoint.map_or(Ok(Vec::new()), |c| c.main_snapshot())
    }

    /// `Checkpointed::restore_workers`.
    pub fn restore_workers(&self, main: &[u8], snaps: &[Vec<u8>]) -> Result<(), String> {
        self.checkpoint.map_or(Ok(()), |c| c.restore_workers(main, snaps))
    }

    /// `Checkpointed::keep_checkpoint`.
    pub fn keep_checkpoint(&self) -> bool {
        self.checkpoint.is_some_and(|c| c.keep_checkpoint())
    }
}

/// A model to be explored by breadth-first search.
///
/// Implementations must be deterministic: `init_states` and `successors` must
/// produce the same states (in any order) every time they are called with the
/// same input, since error traces are reconstructed by re-execution.
///
/// The methods that decide verdicts and counts (the checks, the
/// constraints, `coarse_fingerprint`, `extra_generated`, `stop_requested`)
/// have no default, so that none is left out by accident; a model without
/// any of these checks says so with `model_without_checks!()`. The optional
/// capabilities (state format, liveness atoms, side effects across resumes,
/// checkpoints) are grouped in `caps`, whose default is "none". Behavior
/// added to a search (`-dump`, the liveness error search) is a
/// `crate::explore::SearchObserver`, not a model wrapping another.
pub trait Model: Sync {
    type State: Clone + Send + Sync;

    fn init_states(&self, out: &mut dyn FnMut(Self::State)) -> Result<(), ModelError>;

    /// `init_states` while `out` returns true: after it returned false no
    /// more initial states are passed to it (the search stops there, see
    /// `SearchObserver::stop`). A model whose generation of the initial
    /// states evaluates the spec stops generating them, so that it
    /// evaluates no more than a search that ended there; by default the
    /// rest are generated, and dropped.
    fn init_states_while(&self, out: &mut dyn FnMut(Self::State) -> bool) -> Result<(), ModelError> {
        let mut on = true;
        self.init_states(&mut |s| {
            if on {
                on = out(s);
            }
        })
    }

    /// Like `init_states_while`, with mid-emission value-store GC support.
    fn init_states_gc(&self, out: &mut dyn FnMut(GcEvent<Self::State>) -> bool) -> Result<(), ModelError> {
        self.init_states_while(&mut |s| out(GcEvent::Emit(s, 0)))
    }

    /// Generate the successors of `s` (including stuttering ones), passing each
    /// to `out` as soon as it is produced; stop early when `out` returns false.
    /// `action` identifies the disjunct of Next that produced the successor
    /// (index into `action_names`).
    fn successors(&self, s: &Self::State, out: &mut dyn FnMut(Self::State, u32) -> bool) -> Result<(), ModelError>;

    /// Like `successors`, for software-pipelined expansion.
    ///
    /// When `drain_actions` is `true` (single-worker multi-action runs), the
    /// default implementation evaluates actions one at a time and emits
    /// [`SuccessorEvent::Flush`] between actions so a buffered violation in an
    /// earlier action halts before entering later actions (e.g. an expensive
    /// interpreted `A1`). Models with a fused whole-state entry point override
    /// this to run their fused path while still emitting [`SuccessorEvent::Flush`]
    /// before replaying remaining actions after a budget pause or bailout.
    fn successors_pipelined(
        &self,
        s: &Self::State,
        drain_actions: bool,
        out: &mut dyn FnMut(SuccessorEvent<Self::State>) -> bool,
    ) -> Result<(), ModelError> {
        let n_actions = self.action_names().len();
        if !drain_actions || n_actions <= 1 {
            return self.successors(s, &mut |t, a| out(SuccessorEvent::Emit(t, a)));
        }
        sweep_actions_pipelined(self, s, 0..n_actions, true, out)
    }

    /// Like [`Model::successors_pipelined`], optionally supplying read-only
    /// [`crate::fpset::FpProbe`] access so compiled models can drop duplicate
    /// already-visited successors in-kernel before materializing state slabs.
    ///
    /// Callers MUST only supply `Some(probe)` during exhaustive safety BFS
    /// without observers, liveness edge recording, `-coverage`, representative
    /// ordering, or action properties. Implementations MUST drop any
    /// [`crate::fpset::FpProbeView`] acquired from `probe` before invoking
    /// `out` (which may park at an `SP_GROW` safepoint).
    fn successors_pipelined_dedup(
        &self,
        s: &Self::State,
        drain_actions: bool,
        probe: Option<crate::fpset::FpProbe<'_>>,
        out: &mut dyn FnMut(SuccessorEvent<Self::State>) -> bool,
    ) -> Result<(), ModelError> {
        let _ = probe;
        self.successors_pipelined(s, drain_actions, out)
    }

    /// The successors of `s` under action `action` only (TLC's simulator
    /// evaluates one action at a time). Returns false when `out` stopped the
    /// enumeration. By default, `successors` filtered by action.
    fn action_successors(&self, s: &Self::State, action: u32, out: &mut dyn FnMut(Self::State, u32) -> bool) -> Result<bool, ModelError> {
        let mut go_on = true;
        self.successors(s, &mut |t, a| {
            if a == action {
                go_on = out(t, a);
            }
            go_on
        })?;
        Ok(go_on)
    }

    /// Like `action_successors`, with mid-emission value-store GC support.
    fn action_successors_gc(
        &self,
        s: &Self::State,
        action: u32,
        out: &mut dyn FnMut(GcEvent<Self::State>) -> bool,
    ) -> Result<bool, ModelError> {
        self.action_successors(s, action, &mut |t, a| out(GcEvent::Emit(t, a)))
    }

    /// Like `successors`, with mid-emission value-store GC support and
    /// certified tau-confluence action prioritization (`prioritized_action_count`).
    ///
    /// Sweeps actions `0..action_names().len()` via `action_successors_gc`,
    /// counting only `GcEvent::Emit` (not `GcEvent::Collect`) as enabling an
    /// action, honoring callback stops and errors, and stopping after the first
    /// emitting prioritized action (`a < prioritized_action_count()`).
    fn successors_gc(&self, s: &Self::State, out: &mut dyn FnMut(GcEvent<Self::State>) -> bool) -> Result<(), ModelError> {
        let prio = self.prioritized_action_count();
        for a in 0..self.action_names().len() as u32 {
            let mut emitted = false;
            let go = self.action_successors_gc(s, a, &mut |ev| {
                if matches!(ev, GcEvent::Emit(_, _)) {
                    emitted = true;
                }
                out(ev)
            })?;
            if !go || ((a as usize) < prio && emitted) {
                break;
            }
        }
        Ok(())
    }

    /// Number of leading actions (`0..prioritized_action_count()`) certified as
    /// well-founded confluent tau actions: once any such action emits a
    /// successor on `s`, remaining actions are skipped on `s`.
    fn prioritized_action_count(&self) -> usize {
        0
    }

    /// Whether the model evaluates `TLCExt!Trace`: the search then keeps
    /// the path to each state it has yet to expand (`live::current_path`).
    fn uses_trace(&self) -> bool {
        false
    }

    /// Whether the explorer may buffer a small window of generated successors
    /// in a fixed-size ring buffer to overlap `FpSet::prefetch` latency before
    /// probing the seen set and running state/transition checks.
    ///
    /// Return `true` only when actions, invariants, constraints, action
    /// properties, and view evaluation have no observable side effects (no
    /// `TLCGet`/`TLCSet`, `Print`/`PrintT`, IO, random choices, `_POSSIBLE`
    /// witnesses, or `TLCExt!Trace`) and do not increment `extra_generated()`
    /// via action composition.
    fn can_pipeline_successors(&self) -> bool {
        false
    }

    /// Why a failed coarse-fingerprint replay may be incomplete. Computed
    /// only while reconstructing a counterexample, never on the search path.
    fn trace_replay_limit(&self) -> Option<&'static str> {
        None
    }

    /// The variable values of `s`, for `live::PathNode` when `uses_trace`.
    fn state_values(&self, _s: &Self::State) -> Option<std::sync::Arc<[tlx_value::Value]>> {
        None
    }

    fn fingerprint(&self, s: &Self::State) -> u64;

    /// Whether the fingerprint identifies a class of states rather than a
    /// state (VIEW, SYMMETRY): trace reconstruction replays along classes
    /// (`tracelog::replay_classes`) and liveness uses concrete replay instead
    /// of recording a behavior graph.
    fn coarse_fingerprint(&self) -> bool;

    /// Whether a multi-worker search must choose each fingerprint class's
    /// BFS-first representative (`explore::order::Order`, as single-worker
    /// BFS and TLC do).
    ///
    /// Defaults to `self.coarse_fingerprint()`, keeping arbitrary or
    /// uncertified `VIEW`/`SYMMETRY` models conservative (states of the same
    /// class may enable different actions or invariants). A model whose
    /// coarse fingerprint arises solely from a certified equivariant
    /// reduction may return `false` so parallel workers insert directly into
    /// the seen set without per-level candidate buffering (docs/design.md §7.3).
    fn representative_order(&self) -> bool {
        self.coarse_fingerprint()
    }

    /// Returns the index (into `invariant_names`) of the first violated invariant.
    fn check_invariants(&self, s: &Self::State) -> Result<Option<usize>, ModelError>;

    /// GC-aware `check_invariants`: retries only the failing invariant across
    /// `collect(force_drop_archive)` so earlier invariants' committed side
    /// effects (e.g. `TLCSet`) are never replayed on a `StoreFull` retry.
    fn check_invariants_gc(&self, s: &Self::State, collect: &mut dyn FnMut(bool) -> bool) -> Result<Option<usize>, ModelError> {
        let _ = collect;
        self.check_invariants(s)
    }

    /// Like `check_invariants`, starting at invariant `start` (used by
    /// `-continue` to check every invariant on an initial state).
    fn check_invariants_from(&self, s: &Self::State, start: usize) -> Result<Option<usize>, ModelError> {
        if start == 0 {
            self.check_invariants(s)
        } else {
            Ok(None)
        }
    }

    /// GC-aware `check_invariants_from`: retries only the failing invariant
    /// across `collect(force_drop_archive)`.
    fn check_invariants_from_gc(
        &self,
        s: &Self::State,
        start: usize,
        collect: &mut dyn FnMut(bool) -> bool,
    ) -> Result<Option<usize>, ModelError> {
        if start == 0 {
            self.check_invariants_gc(s, collect)
        } else {
            let _ = collect;
            self.check_invariants_from(s, start)
        }
    }

    /// A key of `s` (whose fingerprint is `fp`) for `check_invariants`, when
    /// that is a pure function of the state (no output, registers, random
    /// choices, ...): states with equal keys get the same result. The
    /// search checks states outside the constraints every time they are
    /// generated (as TLC does); with a key it skips the ones it has
    /// already checked without a violation (the result would be the same).
    /// None: always check.
    fn invariant_key(&self, _s: &Self::State, _fp: u64) -> Option<u64> {
        None
    }

    /// PROPERTY parts that are state predicates (TLC's implied inits),
    /// checked on initial states: the label of the first violated one.
    fn check_init_property(&self, s: &Self::State) -> Result<Option<String>, ModelError>;

    /// State constraint (CONSTRAINT): states violating it are not expanded.
    fn constraint(&self, s: &Self::State) -> Result<bool, ModelError>;

    /// GC-aware `constraint`: retries only the failing constraint predicate.
    fn constraint_gc(&self, s: &Self::State, collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        let _ = collect;
        self.constraint(s)
    }

    /// Action constraint (ACTION_CONSTRAINT): transitions violating it are dropped.
    fn action_constraint(&self, s: &Self::State, t: &Self::State) -> Result<bool, ModelError>;

    /// GC-aware `action_constraint`: retries only the failing action constraint.
    fn action_constraint_gc(&self, s: &Self::State, t: &Self::State, collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        let _ = collect;
        self.action_constraint(s, t)
    }

    /// Action properties (`PROPERTY [][A]_v`): checked on every generated
    /// transition. Returns the index (into `action_property_names`) of the
    /// first violated one.
    fn check_transition(&self, s: &Self::State, t: &Self::State) -> Result<Option<usize>, ModelError>;

    /// GC-aware `check_transition`: retries only the failing action property.
    fn check_transition_gc(
        &self,
        s: &Self::State,
        t: &Self::State,
        collect: &mut dyn FnMut(bool) -> bool,
    ) -> Result<Option<usize>, ModelError> {
        let _ = collect;
        self.check_transition(s, t)
    }

    fn action_property_names(&self) -> &[String];

    /// States the model generated outside of `successors`' output that TLC
    /// counts as generated (intermediate states of action composition), as
    /// a running total; the explorer reports its increase during the run.
    fn extra_generated(&self) -> u64;

    /// Polled by workers; true stops exploration (e.g. `TLCSet("exit", TRUE)`).
    fn stop_requested(&self) -> bool;

    /// The optional capabilities of the model (see `Caps`).
    fn caps(&self) -> Caps<'_, Self::State> {
        Caps::default()
    }

    /// Optional certified monotonic progress measure (`ProgressMeasure`) for
    /// zero-regress sweep-line frontier stratification and stratum-evictable
    /// fingerprint sets. Defaults to `None` (standard BFS).
    fn progress_measure(&self) -> Option<&dyn ProgressMeasure<Self::State>> {
        None
    }

    /// Optional certified partial-order reduction hooks (`TransitionPor`) for
    /// BFS stubborn sets, multi-arrival sleep-set intersection, and the GSEA
    /// Open/Closed cycle proviso. Models with `> MAX_POR_ACTIONS` actions return
    /// `None` (standard BFS).
    fn transition_por(&self) -> Option<&dyn TransitionPor<Self::State>> {
        None
    }

    fn invariant_names(&self) -> &[String];
    fn action_names(&self) -> &[String];

    /// TLC-style rendering of a state (`/\ x = 1` lines).
    fn render(&self, s: &Self::State) -> String;

    /// Whether concrete states `a` and `b` are equal (distinct from
    /// `fingerprint(a) == fingerprint(b)`, which collides across a symmetry
    /// orbit or `VIEW` equivalence class).
    ///
    /// Used by quotient liveness lasso unrolling (`liveness::recorded`) to
    /// detect exact concrete cycle closure under `coarse_fingerprint()`.
    fn state_eq(&self, a: &Self::State, b: &Self::State) -> bool {
        self.fingerprint(a) == self.fingerprint(b) && self.render(a) == self.render(b)
    }
}

/// Whether the step `s -> t` of `m` stays in the model: `t` satisfies the
/// CONSTRAINT and the step the ACTION_CONSTRAINT (evaluated only if the
/// CONSTRAINT holds; an error of either is the result). The one definition
/// of a successor "in the model" for the search, the simulation and
/// liveness: each caller decides what an error means (propagated with `?`,
/// or, where the step was checked already, `.unwrap_or(false)`).
#[inline]
pub fn admits<M: Model + ?Sized>(m: &M, s: &M::State, t: &M::State) -> Result<bool, ModelError> {
    Ok(m.constraint(t)? && m.action_constraint(s, t)?)
}

/// GC-aware `admits`: evaluates `CONSTRAINT` then `ACTION_CONSTRAINT`,
/// retrying only the failing predicate across `collect(force_drop_archive)`.
#[inline]
pub fn admits_gc<M: Model + ?Sized>(m: &M, s: &M::State, t: &M::State, collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
    Ok(m.constraint_gc(t, collect)? && m.action_constraint_gc(s, t, collect)?)
}

/// The checks of a model that has none (no implied inits, constraints or
/// action properties, no composed states, never stops by itself, exact
/// fingerprints): expands to those `Model` methods, inside an
/// `impl Model for ...` block.
#[macro_export]
macro_rules! model_without_checks {
    () => {
        fn coarse_fingerprint(&self) -> bool {
            false
        }
        $crate::model_without_checks!(but coarse_fingerprint);
    };
    // (For a model with its own `coarse_fingerprint`.)
    (but coarse_fingerprint) => {
        fn check_init_property(&self, _s: &Self::State) -> Result<Option<String>, $crate::ModelError> {
            Ok(None)
        }
        fn constraint(&self, _s: &Self::State) -> Result<bool, $crate::ModelError> {
            Ok(true)
        }
        fn action_constraint(&self, _s: &Self::State, _t: &Self::State) -> Result<bool, $crate::ModelError> {
            Ok(true)
        }
        fn check_transition(&self, _s: &Self::State, _t: &Self::State) -> Result<Option<usize>, $crate::ModelError> {
            Ok(None)
        }
        fn action_property_names(&self) -> &[String] {
            &[]
        }
        fn extra_generated(&self) -> u64 {
            0
        }
        fn stop_requested(&self) -> bool {
            false
        }
    };
}

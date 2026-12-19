//! Search observers: watching a breadth-first search (the states it finds,
//! the transitions it generates, the expansion of a state) without wrapping
//! the model, so that nothing the model provides can be lost on the way
//! (`-dump`, the search for the errors TLC reports in the liveness
//! predicates, the compiled tier's faithful pre-run, which a quiet observer
//! stops at its budget). `explore_observed` runs a search with an
//! observer; the other entry points have none, and their workers are
//! instantiated without the observer's hooks (`worker::expand`'s `OBS`).

use crate::model::ModelError;

/// Buffered successor batch passed to [`SearchObserver::on_expanded_gc`] when
/// `filters_rejected()` is enabled.
pub struct ExpandedBatch<'a, S> {
    /// Admitted (`admits == Ok(true)`) successors with `(state, action, fp)`.
    pub admitted: &'a [(S, u32, u64)],
    /// Number of newly admitted states whose queue push is deferred until after
    /// `on_expanded_gc` (non-zero only in multi-worker mode; 0 with one worker
    /// where `local.push_new` already published them).
    pub deferred_queued: u64,
    /// Optional store-free staged snapshots of rejected candidates (populated
    /// only when `wants_rejected_staged()` is true and `stage_rejected()`
    /// returns `Some`).
    pub rejected_staged: &'a [Box<dyn std::any::Any + Send + Sync>],
    /// Rejected candidates retained directly when `wants_rejected_staged()` is
    /// true and `stage_rejected()` returns `None` (e.g. non-GC models).
    pub rejected_states: &'a [S],
}

/// Watches a search (`explore_observed`). The hooks are called on the
/// threads of the search (several workers: concurrently), in the order the
/// search does the work they report; with one worker that is TLC's order.
/// Only a search from the initial states is observed (not a resumed or
/// recovered one), and the re-execution of an error trace is not.
pub trait SearchObserver<S>: Sync {
    /// Whether `on_new_state` needs the fingerprint of the state that
    /// generated a new state (the representatives of VIEW / SYMMETRY classes
    /// resolved at the end of a level): the ordered search then keeps it.
    fn needs_parent_fingerprint(&self) -> bool {
        false
    }

    /// Whether the search records the behavior graph of the model's
    /// liveness atoms (`Caps::live_atoms`) as it does unobserved: an
    /// observer that evaluates the liveness predicates itself answers
    /// false, so that no second graph is recorded (and several workers
    /// choose the representatives of VIEW / SYMMETRY classes in BFS order,
    /// which recording the graph excludes).
    fn records_live_graph(&self) -> bool {
        true
    }

    /// Whether the successors of a state are collected as they are generated
    /// and checked, to be passed to `on_expanded` / `on_expanded_gc` once
    /// generation and per-successor checks succeed (and before multi-worker
    /// peers can steal the admitted successors).
    fn buffers(&self) -> bool {
        false
    }

    /// Whether the search is not the run's own (the compiled tier's
    /// pre-run): it then records no statistics (`-stats`), leaves the
    /// evaluation caches' allowance as it is, and neither rebuilds the
    /// trace of a failure nor builds the behavior graph (`Report::trace`
    /// and `Report::live_graph` stay empty).
    fn quiet(&self) -> bool {
        false
    }

    /// Whether a quiet search, at its end, still rebuilds the trace of a
    /// failure and builds the behavior graph (`Report::trace`,
    /// `Report::live_graph`): its report is then the run's (the compiled
    /// tier's faithful pre-run when it explored the whole state space).
    fn complete_results(&self) -> bool {
        false
    }

    /// Whether the search stops here, as if the state space ended (states
    /// not expanded are left in the queue, `Stats::left`), `distinct` being
    /// the distinct states found so far. Polled after each new initial
    /// state is checked (`init`: no more are generated, see
    /// `Model::init_states_while`), once all are, and with one worker
    /// exactly where a sequential search would test a budget: after each
    /// successor processed (the state being expanded processes no more,
    /// and records no liveness edges) and after each state expanded. Not
    /// after a failure, which stops the search first.
    fn stop(&self, _init: bool, _distinct: u64) -> bool {
        false
    }

    /// The `k`-th initial state generated (from 0), `s`, is a new state in
    /// the model, queued but not yet checked against invariants. An error stops the search as an
    /// error computing the initial states (after the initial states, as
    /// an error the model raises after enumerating them).
    fn on_init(&self, _s: &S, _k: u64) -> Result<(), ModelError> {
        Ok(())
    }

    /// State `s` (fingerprint `fp`, at BFS depth `depth`: 1 for an
    /// initial state) is about to be checked against the invariants: a new
    /// state, or one outside the model (CONSTRAINT / ACTION_CONSTRAINT,
    /// checked every time it is generated). `parent` is the fingerprint of
    /// the state whose expansion generated it (for rendering, e.g.
    /// `-difftrace`); None for an initial state and for the representatives
    /// of VIEW / SYMMETRY classes chosen at the end of a level (several
    /// workers) when the observer does not ask for it.
    fn on_new_state(&self, _s: &S, _fp: u64, _depth: u32, _parent: Option<u64>) {}

    /// The search processes a successor of fingerprint `to`, generated by
    /// action `action` from the state of fingerprint `from` (before any
    /// check), as soon as it is generated.
    fn on_edge(&self, _from: u64, _to: u64, _action: u32) {}

    /// With `buffers` (and `!filters_rejected`): all successors `succ` of `s`
    /// (with their actions), invoked only after successor generation and
    /// per-successor checks complete without error, violation, deadlock, or
    /// search halt (and before multi-worker deferred queue publication).
    fn on_expanded(&self, _s: &S, _succ: &[(S, u32)]) -> Result<(), ModelError> {
        Ok(())
    }

    /// Whether this buffering observer consumes a filtered [`ExpandedBatch`]
    /// via `on_expanded_gc` instead of `on_expanded`, allowing the explorer to
    /// drop constraint-rejected candidates immediately unless
    /// `wants_rejected_staged()` requests them.
    fn filters_rejected(&self) -> bool {
        false
    }

    /// When `filters_rejected()` is true, whether the observer needs rejected
    /// candidates (as store-free `rejected_staged` snapshots when
    /// `stage_rejected()` returns `Some`, or as `rejected_states` otherwise).
    fn wants_rejected_staged(&self) -> bool {
        false
    }

    /// Produce a store-free staged snapshot of a rejected candidate `t` when
    /// `wants_rejected_staged()` is true.
    fn stage_rejected(&self, _t: &S) -> Option<Box<dyn std::any::Any + Send + Sync>> {
        None
    }

    /// Like `on_init`, with a safepoint GC hook `park(extra_roots, force_drop_archive)`.
    fn on_init_gc(&self, s: &S, k: u64, _park: &mut dyn FnMut(&[&S], bool) -> bool) -> Result<(), ModelError> {
        self.on_init(s, k)
    }

    /// Like `on_expanded`, for a `filters_rejected()` observer, receiving
    /// admitted states, any `rejected_staged` / `rejected_states` entries, and
    /// the worker's safepoint GC hook `park(extra_roots, force_drop_archive)`.
    fn on_expanded_gc(&self, _s: &S, _batch: &ExpandedBatch<'_, S>, _park: &mut dyn FnMut(&[&S], bool) -> bool) -> Result<(), ModelError> {
        Ok(())
    }
}

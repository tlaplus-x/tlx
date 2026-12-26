//! Online liveness-atom evaluation shared between behavior-graph recording
//! (`EdgeRec`) and probe-only mode (`LiveProbe`).
//!
//! When primary BFS does not record a behavior graph (uncertified `VIEW` or
//! `SYMMETRY`, `-tlc` + `SYMMETRY`, or multi-worker `-coverage` with
//! `representative_order`), `LiveProbe` evaluates the same per-step and
//! per-state atom sequence in O(1) scratch memory without allocating edge
//! logs, halting primary BFS immediately on non-interrupting atom errors.

use std::any::Any;

use super::edges::{ActionMasks, AtomBits, EdgeRec};
use super::frontier::Task;
use super::tracelog::LogRef;
use super::worker::WorkerState;
use super::{Failure, Outcome, SourceMemo, TransientFallbackGuard};
use crate::model::{Model, ModelError};

/// Shared online liveness-atom evaluator (`CODE-08`) embedded by both
/// behavior-graph recording (`EdgeRec`) and probe-only mode (`LiveProbe`).
///
/// Owns the per-source memo, action masks, skip/stop guards, atom evaluation
/// sequence, and retryable (`StoreFull`) vs. permanent failure classification.
pub(super) struct AtomEval<'m, S> {
    atoms: &'m (dyn AtomBits<S> + Sync),
    masks: Option<&'m ActionMasks>,
    memo: SourceMemo,
    /// An atom could not be evaluated: nothing more is evaluated or recorded.
    /// The first error is kept (`take_error`): a non-layout-miss evaluation
    /// error halts primary BFS (at the current state for 1 worker, or at the
    /// level barrier for multiple workers) so liveness reports it where TLC
    /// does, while a non-interrupting layout miss lets exploration finish and
    /// falls back to interpreted liveness. `failed == true` with `error == None`
    /// represents a record restored from an older checkpoint without a saved
    /// error.
    failed: bool,
    error: Option<ModelError>,
}

impl<'m, S> AtomEval<'m, S> {
    pub(super) fn new(atoms: &'m (dyn AtomBits<S> + Sync)) -> Self {
        Self { atoms, masks: atoms.action_masks().filter(|m| m.any()), memo: SourceMemo::default(), failed: false, error: None }
    }

    #[inline]
    pub(super) fn masks(&self) -> Option<&'m ActionMasks> {
        self.masks
    }

    #[inline]
    pub(super) fn begin(&mut self) {
        self.memo.clear();
    }

    #[inline]
    pub(super) fn failed(&self) -> bool {
        self.failed
    }

    #[inline]
    pub(super) fn error(&self) -> Option<&ModelError> {
        self.error.as_ref()
    }

    #[inline]
    pub(super) fn has_eval_error(&self) -> bool {
        self.failed && self.error.as_ref().is_some_and(|e| !e.is_layout_miss())
    }

    #[inline]
    pub(super) fn take_error(&mut self) -> Option<ModelError> {
        self.error.take()
    }

    /// Restore a failed checkpoint record, preserving legacy checkpoints that
    /// did not serialize an error (`error == None`).
    pub(super) fn restore_failed(&mut self, error: Option<ModelError>) {
        self.failed = true;
        self.error = error;
        self.memo.clear();
    }

    fn record_fail(&mut self, e: &ModelError) {
        self.failed = true;
        self.error = Some(e.clone());
        self.memo.clear();
    }

    /// Evaluate one liveness atom: `StoreFull` stays retryable at store-GC
    /// safepoints without latching failure; any other error latches `failed`
    /// and is returned.
    #[inline]
    fn eval_atom<T>(&mut self, result: Result<T, ModelError>) -> Result<T, ModelError> {
        match result {
            Ok(v) => Ok(v),
            Err(e) if e.is_store_full() => Err(e),
            Err(e) => {
                self.record_fail(&e);
                Err(e)
            }
        }
    }

    pub(super) fn fail(&mut self, e: ModelError) -> Result<(), ModelError> {
        self.record_fail(&e);
        Err(e)
    }

    #[inline]
    pub(super) fn successor(&mut self, s: &S, t: &S, action: u32, in_model: bool) -> Result<Option<Vec<u64>>, ModelError> {
        if self.failed || (!in_model && !self.atoms.has_rejected_action_atoms()) {
            return Ok(None);
        }
        let mask = self.masks.and_then(|m| m.eval_mask(action));
        let r = if in_model {
            self.atoms.action_in(&mut self.memo, s, t, mask)
        } else {
            self.atoms.rejected_action_in(&mut self.memo, s, t, mask)
        };
        self.eval_atom(r).map(Some)
    }

    pub(super) fn successor_rejected_staged(
        &mut self,
        s: &S,
        staged: &(dyn Any + Send + Sync),
        action: u32,
    ) -> Result<Option<Vec<u64>>, ModelError> {
        if self.failed || !self.atoms.has_rejected_action_atoms() {
            return Ok(None);
        }
        let mask = self.masks.and_then(|m| m.eval_mask(action));
        let r = self.atoms.action_staged_in(&mut self.memo, s, staged, mask);
        self.eval_atom(r).map(Some)
    }

    #[inline]
    pub(super) fn found(&mut self, t: &S) -> Result<(), ModelError> {
        if self.failed {
            return Ok(());
        }
        let r = self.atoms.tableau(t);
        self.eval_atom(r)
    }

    /// Sequence the stuttering action step and state-atom evaluation for `s`.
    /// `with_stutter` receives the stuttering action-atom bits so the caller
    /// can incorporate them into its outgoing bit slice and invoke `eval_state`.
    pub(super) fn end_with<R>(
        &mut self,
        s: &S,
        with_stutter: impl FnOnce(Vec<u64>, &mut dyn FnMut(&[&[u64]]) -> Result<Vec<u64>, ModelError>) -> Result<R, ModelError>,
    ) -> Result<Option<R>, ModelError> {
        if self.failed {
            return Ok(None);
        }
        let r = self.atoms.action_in(&mut self.memo, s, s, None);
        let stutter = self.eval_atom(r)?;
        let mut eval_state = |outs: &[&[u64]]| {
            let r = self.atoms.state_in(&mut self.memo, s, outs);
            self.eval_atom(r)
        };
        with_stutter(stutter, &mut eval_state).map(Some)
    }
}

#[inline]
fn or_action_bits(dst: &mut Vec<u64>, bits: &[u64]) {
    if dst.len() < bits.len() {
        dst.resize(bits.len(), 0);
    }
    for (d, &src) in dst.iter_mut().zip(bits) {
        *d |= src;
    }
}

/// Per-worker probe-only liveness atom evaluator used when `Caps::live_atoms`
/// is present and behavior-graph recording is inactive.
pub(super) struct LiveProbe<'m, S> {
    eval: AtomEval<'m, S>,
    /// Bitwise OR of action-atom bitvectors across all outgoing steps
    /// (admitted, rejected, and stuttering) of the state being expanded so
    /// `state_in` observes exact `StateAtom::EnabledVia` bits in O(1) memory.
    or_bits: Vec<u64>,
}

impl<'m, S> LiveProbe<'m, S> {
    pub(super) fn new(atoms: &'m (dyn AtomBits<S> + Sync)) -> Self {
        Self { eval: AtomEval::new(atoms), or_bits: Vec::new() }
    }

    #[inline]
    pub(super) fn begin(&mut self) {
        self.eval.begin();
        self.or_bits.clear();
    }

    #[inline]
    fn finish<T>(&mut self, r: Result<T, ModelError>) -> Result<T, ModelError> {
        if r.is_err() && self.eval.failed() {
            self.or_bits.clear();
        }
        r
    }

    pub(super) fn fail(&mut self, e: ModelError) -> Result<(), ModelError> {
        let r = self.eval.fail(e);
        self.finish(r)
    }

    #[inline]
    pub(super) fn successor(&mut self, s: &S, t: &S, action: u32, in_model: bool) -> Result<(), ModelError> {
        let r = self.eval.successor(s, t, action, in_model);
        if let Some(b) = self.finish(r)? {
            or_action_bits(&mut self.or_bits, &b);
        }
        Ok(())
    }

    pub(super) fn successor_rejected_staged(&mut self, s: &S, staged: &(dyn Any + Send + Sync), action: u32) -> Result<(), ModelError> {
        let r = self.eval.successor_rejected_staged(s, staged, action);
        if let Some(b) = self.finish(r)? {
            or_action_bits(&mut self.or_bits, &b);
        }
        Ok(())
    }

    #[inline]
    pub(super) fn found(&mut self, t: &S) -> Result<(), ModelError> {
        let r = self.eval.found(t);
        self.finish(r)
    }

    pub(super) fn end(&mut self, s: &S) -> Result<(), ModelError> {
        let or_bits = &mut self.or_bits;
        let r = self.eval.end_with(s, |stutter, eval_state| {
            or_action_bits(or_bits, &stutter);
            let outs: &[&[u64]] = if or_bits.is_empty() { &[] } else { &[or_bits.as_slice()] };
            eval_state(outs).map(|_| ())
        });
        self.finish(r).map(|_| ())
    }

    pub(super) fn has_eval_error(&self) -> bool {
        self.eval.has_eval_error()
    }

    pub(super) fn take_error(&mut self) -> Option<ModelError> {
        self.eval.take_error()
    }
}

/// One deferred primary-search liveness edge queued until the entire source
/// expansion completes generation and safety checks.
pub(super) enum PendingEdge<S> {
    State { state: S, fp: u64, action: u32, in_model: bool, is_new_in_model: bool },
    RejectedStaged { tok: Box<dyn Any + Send + Sync>, fp: u64, action: u32 },
}

/// Borrowed handle unifying behavior-graph recording (`EdgeRec`) and
/// probe-only online evaluation (`LiveProbe`) for worker and ordered-search
/// callers (`CODE-08`).
pub(super) enum LiveEval<'a, 'm, S> {
    Record(&'a mut EdgeRec<'m, S>),
    Probe(&'a mut LiveProbe<'m, S>),
}

impl<S> LiveEval<'_, '_, S> {
    #[inline]
    pub(super) fn begin(&mut self) {
        match self {
            Self::Record(e) => e.begin(),
            Self::Probe(p) => p.begin(),
        }
    }

    #[inline]
    pub(super) fn successor(&mut self, s: &S, t: &S, fp: u64, action: u32, in_model: bool) -> Result<(), ModelError> {
        match self {
            Self::Record(e) => e.successor(s, t, fp, action, in_model),
            Self::Probe(p) => p.successor(s, t, action, in_model),
        }
    }

    pub(super) fn successor_rejected_staged(
        &mut self,
        s: &S,
        staged: &(dyn Any + Send + Sync),
        fp: u64,
        action: u32,
    ) -> Result<(), ModelError> {
        match self {
            Self::Record(e) => e.successor_rejected_staged(s, staged, fp, action),
            Self::Probe(p) => p.successor_rejected_staged(s, staged, action),
        }
    }

    #[inline]
    pub(super) fn found(&mut self, t: &S) -> Result<(), ModelError> {
        match self {
            Self::Record(e) => e.found(t),
            Self::Probe(p) => p.found(t),
        }
    }

    pub(super) fn end(&mut self, s: &S, fp: u64, init: Option<u64>) -> Result<(), ModelError> {
        match self {
            Self::Record(e) => e.end(s, fp, init),
            Self::Probe(p) => p.end(s),
        }
    }

    pub(super) fn fail(&mut self, err: ModelError) -> Result<(), ModelError> {
        match self {
            Self::Record(e) => e.fail(err),
            Self::Probe(p) => p.fail(err),
        }
    }
}

/// After recording or probing liveness atoms: an atom error that interrupts
/// the search (a layout miss while the search can restart, see
/// `Effects::interrupts`, or `StoreFull`) stops it immediately at `at`.
/// Other evaluation errors stop recording/probing and signal primary BFS to
/// halt after the current state (1 worker) or level barrier (`> 1` workers) so
/// `Report::live_error` hands off to `live::find_error`; a non-interrupting
/// layout miss lets exploration finish and falls back to interpreted liveness.
#[inline]
pub(super) fn edge_error<M: Model>(model: &M, r: Result<(), ModelError>, at: LogRef) -> Result<(), Failure> {
    match r {
        Err(e) if e.is_store_full() || model.caps().interrupts(&e) => Err((Outcome::Error(e), at)),
        _ => Ok(()),
    }
}

impl<'m, M: Model> WorkerState<'_, 'm, M> {
    #[inline]
    pub(super) fn has_live_eval(&self) -> bool {
        self.shard.edges.is_some() || self.live_probe.is_some()
    }

    #[inline]
    pub(super) fn live_eval(&mut self) -> Option<LiveEval<'_, 'm, M::State>> {
        if let Some(e) = self.shard.edges.as_mut() {
            Some(LiveEval::Record(e))
        } else {
            self.live_probe.as_mut().map(LiveEval::Probe)
        }
    }

    #[inline]
    pub(super) fn live_eval_has_error(&self) -> bool {
        self.shard.edges.as_ref().is_some_and(|e| e.has_eval_error()) || self.live_probe.as_ref().is_some_and(LiveProbe::has_eval_error)
    }

    /// Whether `expand` probes `found(t)` for successor `t`: newly admitted
    /// states, plus every admitted concrete successor under effectful liveness
    /// atoms (`defer_edges`, where tableau predicates may depend on destination
    /// `TLCGet("level")`, registers, `Trace`, or other effects) or
    /// coarse-fingerprint probe-only mode (`run::prepare` falls back to 1 worker
    /// whenever ordered multi-worker search meets effectful liveness atoms, so
    /// `self.order` is always `None` when `self.defer_edges` is `true`).
    #[inline]
    pub(super) fn should_probe_tableau_in_expand(&self, in_model: bool, is_new: bool) -> bool {
        debug_assert!(!self.defer_edges || self.order.is_none());
        in_model && (is_new || self.defer_edges || (self.live_probe.is_some() && self.shared.model.coarse_fingerprint()))
    }

    /// Whether `order::resolve_kept` probes `found(&state)` per kept
    /// representative (false for coarse-fingerprint `LiveProbe`, which already
    /// probes every admitted concrete successor once during `expand`).
    #[inline]
    pub(super) fn should_probe_tableau_in_resolve(&self) -> bool {
        debug_assert!(!self.defer_edges || self.order.is_none());
        self.shard.edges.is_some() || (self.live_probe.is_some() && !self.shared.model.coarse_fingerprint())
    }

    /// Unified cold retry path for online liveness evaluation (`end`,
    /// `successor`, `found`, and ordered `resolve::found`) across both
    /// `EdgeRec` and `LiveProbe`. `StoreFull` retries preserve the full
    /// behavior graph; only exhausted retries fail the evaluator, latch
    /// `gc.mark_full()`, and propagate via `edge_error`.
    #[cold]
    #[inline(never)]
    pub(super) fn retry_edge<F>(&mut self, in_flight: &[&M::State], first_err: ModelError, mut op: F) -> Result<(), ModelError>
    where
        F: FnMut(&mut LiveEval<'_, 'm, M::State>) -> Result<(), ModelError>,
    {
        let Some(gc) = self.shared.store_gc else {
            if let Some(mut live) = self.live_eval() {
                let _ = live.fail(first_err.clone());
            }
            return Err(first_err);
        };
        let mut last = first_err;
        for stage in crate::model::StoreGcRetry::STAGES {
            self.park_for_store_gc(in_flight, stage.force_drop_archive);
            let _fb = stage.transient_fallback.then(|| TransientFallbackGuard::enter(gc));
            let Some(mut live) = self.live_eval() else {
                return Ok(());
            };
            match op(&mut live) {
                Err(e) if e.is_store_full() => last = e,
                other => return other,
            }
        }
        gc.mark_full();
        if let Some(mut live) = self.live_eval() {
            return live.fail(last);
        }
        Err(last)
    }

    /// Run one online liveness evaluation operation, retrying `StoreFull` at
    /// store-GC safepoints and mapping interrupting errors to `Failure`.
    pub(super) fn apply_edge_op<F>(&mut self, in_flight: &[&M::State], log: LogRef, mut op: F) -> Result<(), Failure>
    where
        F: FnMut(&mut LiveEval<'_, 'm, M::State>) -> Result<(), ModelError>,
    {
        let Some(mut live) = self.live_eval() else { return Ok(()) };
        let first = op(&mut live);
        let r = match first {
            Err(e) if e.is_store_full() => self.retry_edge(in_flight, e, op),
            other => other,
        };
        edge_error(self.shared.model, r, log)
    }

    /// Record or probe `successor` and (when `probe_tableau`) `found` for one
    /// transition `task.state -> t`.
    pub(super) fn record_edge_for_successor(
        &mut self,
        task: &Task<M::State>,
        t: &M::State,
        fp: u64,
        action: u32,
        in_model: bool,
        probe_tableau: bool,
    ) -> Result<(), Failure> {
        if self.has_live_eval() {
            self.apply_edge_op(&[&task.state, t], task.log, |live| live.successor(&task.state, t, fp, action, in_model))?;
        }
        if probe_tableau && self.has_live_eval() {
            self.apply_edge_op(&[&task.state, t], task.log, |live| live.found(t))?;
        }
        Ok(())
    }

    /// Drain deferred `edge_pending` entries in original generation order
    /// after the entire expansion of `task` passed generation and safety
    /// checks, keeping remaining state-bearing entries rooted in
    /// `self.edge_pending` across any `StoreGc` safepoint.
    pub(super) fn drain_deferred_edges(&mut self, task: &Task<M::State>) -> Result<(), Failure> {
        self.edge_pending.reverse();
        while let Some(entry) = self.edge_pending.pop() {
            let step = match entry {
                PendingEdge::State { state, fp, action, in_model, is_new_in_model } => {
                    self.record_edge_for_successor(task, &state, fp, action, in_model, is_new_in_model)
                }
                PendingEdge::RejectedStaged { tok, fp, action } => self
                    .apply_edge_op(&[&task.state], task.log, |live| live.successor_rejected_staged(&task.state, tok.as_ref(), fp, action)),
            };
            if let Err(f) = step {
                self.edge_pending.clear();
                return Err(f);
            }
        }
        Ok(())
    }
}

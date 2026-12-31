//! The `tlx_runtime::Model` adapter of the compiled model (CODE-03).
//!
//! `EncModel` is observed through the runtime `Model` interface; the adapter
//! forwards every capability (initial states, successors, invariants,
//! constraints, transition properties, fingerprints, rendering and
//! checkpointing). Extracted from `model.rs`.

use std::sync::Arc;
use std::time::Instant;

use tlx_runtime::fpset::FpProbe;
use tlx_runtime::stats::{self, Path};
use tlx_runtime::{GcEvent, Model, ModelError, StoreGcRetry, SuccessorEvent};
use tlx_value::Value;

use super::fingerprint::Fingerprint;
use super::{BatchLease, EState, EncModel};
use crate::enc::adapt::ACTION;
use crate::settings::InjectKind;

impl EncModel {
    pub(super) fn action_successors_events(
        &self,
        s: &EState,
        action: u32,
        probe: Option<FpProbe<'_>>,
        sink: &mut dyn FnMut(SuccessorEvent<EState>) -> bool,
    ) -> Result<bool, ModelError> {
        self.check_state_model(s);
        if action == 0 && self.base.symmetry_check_due() {
            self.base.check_symmetry_claim(&self.decode_current(s));
        }
        let i = action as usize;
        // Generation mode (`-generate`): the random choices within actions
        // are the interpreter's (compiled actions enumerate every successor).
        let span = stats::span();
        if tlx_runtime::live::generating() {
            let r = self.interpreted_successors(s, i, &mut |t, a| sink(SuccessorEvent::Emit(t, a)));
            span.action(i, Path::Interp);
            return r;
        }
        let c = self.choose(ACTION, i);
        if !c.timed {
            let (r, path) = self.run_action_events(s, i, c.native, probe, sink);
            span.action(i, path);
            return r;
        }
        // A timed call (adaptive tiering): without the time spent in `sink`.
        let t0 = Instant::now();
        let mut excluded = 0u64;
        let mut timed_sink = |ev: SuccessorEvent<EState>| {
            let t1 = Instant::now();
            let go = sink(ev);
            excluded += t1.elapsed().as_nanos() as u64;
            go
        };
        let (r, path) = self.run_action_events(s, i, c.native, probe, &mut timed_sink);
        self.record(ACTION, i, c, t0, excluded);
        span.action(i, path);
        r
    }
}

impl Model for EncModel {
    type State = EState;

    fn uses_trace(&self) -> bool {
        self.base.uses_trace()
    }

    fn can_pipeline_successors(&self) -> bool {
        self.base.can_pipeline_successors()
    }

    fn trace_replay_limit(&self) -> Option<&'static str> {
        self.base.trace_replay_limit()
    }

    fn state_values(&self, s: &EState) -> Option<Arc<[Value]>> {
        Some(self.values(s))
    }

    fn init_states(&self, out: &mut dyn FnMut(EState)) -> Result<(), ModelError> {
        // (Random choices restart for each evaluation, as in the interpreter.)
        tlx_eval::Interp::begin_random_scope();
        if self.base.coverage {
            return self.interpreted_init(out);
        }
        let mut buf = BatchLease::acquire(self.layout.words);
        // (With -coverage, the interpreter counts what Init rejects.)
        let (ok, full_hit) = self.with_store_full_hit(|| self.compiled_init(&mut buf));
        if !ok {
            drop(buf);
            if full_hit {
                return Err(self.store_full_error());
            }
            return self.interpreted_init(out);
        }
        if self.inject.is_some() && self.inject_now(&[InjectKind::Init]).is_some() {
            buf.pop();
        }
        if self.paranoid {
            self.cross_check_init(&buf)?;
        }
        let _ = self.emit_compiled(buf, 1, 0, &mut |t, _| {
            out(t);
            true
        })?;
        Ok(())
    }

    fn init_states_gc(&self, sink: &mut dyn FnMut(GcEvent<EState>) -> bool) -> Result<(), ModelError> {
        tlx_eval::Interp::begin_random_scope();
        if self.base.coverage {
            return self.interpreted_init_gc(sink);
        }
        let mut buf = BatchLease::acquire(self.layout.words);
        let mut tries = 0usize;
        let ok = loop {
            buf.clear();
            let (ok, full_hit) = self.with_store_full_hit(|| self.compiled_init(&mut buf));
            if ok {
                break true;
            }
            if full_hit {
                if let Some(stage) = StoreGcRetry::COMPILED_STAGES.get(tries) {
                    tries += 1;
                    if !sink(GcEvent::Collect { force_drop_archive: stage.force_drop_archive }) {
                        return Ok(());
                    }
                    continue;
                }
                drop(buf);
                if !sink(GcEvent::Collect { force_drop_archive: true }) {
                    return Ok(());
                }
                return self.interpreted_init_gc(sink);
            }
            break false;
        };
        if !ok {
            drop(buf);
            return self.interpreted_init_gc(sink);
        }
        if self.inject.is_some() && self.inject_now(&[InjectKind::Init]).is_some() {
            buf.pop();
        }
        if self.paranoid {
            self.cross_check_init_gc(&mut buf, sink)?;
        }
        let _ = self.emit_compiled_gc(buf, 1, 0, Vec::new(), sink)?;
        Ok(())
    }

    fn successors(&self, s: &EState, out: &mut dyn FnMut(EState, u32) -> bool) -> Result<(), ModelError> {
        self.successors_pipelined(s, false, &mut |ev| match ev {
            SuccessorEvent::Emit(t, a) => out(t, a),
            SuccessorEvent::Filtered { .. } | SuccessorEvent::Flush => true,
        })
    }

    fn successors_pipelined(
        &self,
        s: &EState,
        drain_actions: bool,
        out: &mut dyn FnMut(SuccessorEvent<EState>) -> bool,
    ) -> Result<(), ModelError> {
        self.successors_pipelined_dedup(s, drain_actions, None, out)
    }

    fn successors_pipelined_dedup(
        &self,
        s: &EState,
        drain_actions: bool,
        probe: Option<FpProbe<'_>>,
        out: &mut dyn FnMut(SuccessorEvent<EState>) -> bool,
    ) -> Result<(), ModelError> {
        self.check_state_model(s);
        if self.base.symmetry_check_due() {
            self.base.check_symmetry_claim(&self.decode_current(s));
        }
        let prio = self.base.tau_action_count();
        if let Some(r) = self.run_fused_successors(s, prio, probe, out) {
            return r;
        }
        self.sweep_actions_dedup(s, 0..self.action_count(), drain_actions, probe, out)
    }

    fn prioritized_action_count(&self) -> usize {
        self.base.tau_action_count()
    }

    fn action_successors(&self, s: &EState, action: u32, out: &mut dyn FnMut(EState, u32) -> bool) -> Result<bool, ModelError> {
        self.action_successors_events(s, action, None, &mut |ev| match ev {
            SuccessorEvent::Emit(t, a) => out(t, a),
            SuccessorEvent::Filtered { .. } | SuccessorEvent::Flush => true,
        })
    }

    fn action_successors_gc(&self, s: &EState, action: u32, sink: &mut dyn FnMut(GcEvent<EState>) -> bool) -> Result<bool, ModelError> {
        self.check_state_model(s);
        if action == 0 && self.base.symmetry_check_due() {
            self.base.check_symmetry_claim(&self.decode_current(s));
        }
        let i = action as usize;
        let span = stats::span();
        if tlx_runtime::live::generating() {
            let r = self.interpreted_successors_gc(s, i, sink);
            span.action(i, Path::Interp);
            return r;
        }
        let c = self.choose(ACTION, i);
        if !c.timed {
            let (r, path) = self.run_action_gc(s, i, c.native, sink);
            span.action(i, path);
            return r;
        }
        let t0 = Instant::now();
        let mut excluded = 0u64;
        let mut timed_sink = |ev: GcEvent<EState>| {
            let t1 = Instant::now();
            let go = sink(ev);
            excluded += t1.elapsed().as_nanos() as u64;
            go
        };
        let (r, path) = self.run_action_gc(s, i, c.native, &mut timed_sink);
        self.record(ACTION, i, c, t0, excluded);
        span.action(i, path);
        r
    }

    fn fingerprint(&self, s: &EState) -> u64 {
        self.check_state_model(s);
        s.fp
    }
    fn coarse_fingerprint(&self) -> bool {
        self.base.has_view_or_symmetry()
    }

    fn representative_order(&self) -> bool {
        self.base.needs_representative_order()
    }

    fn check_invariants(&self, s: &EState) -> Result<Option<usize>, ModelError> {
        self.check_invariants_from(s, 0)
    }

    fn check_invariants_gc(&self, s: &EState, collect: &mut dyn FnMut(bool) -> bool) -> Result<Option<usize>, ModelError> {
        self.check_invariants_from_gc(s, 0, collect)
    }

    fn check_invariants_from(&self, s: &EState, start: usize) -> Result<Option<usize>, ModelError> {
        self.check_state_model(s);
        // (Called on every state or step: nothing to do is cheap.)
        if start >= self.base.invariant_names().len() {
            return Ok(None);
        }
        self.invariants_violated_from(s, start)
    }

    fn check_invariants_from_gc(
        &self,
        s: &EState,
        start: usize,
        collect: &mut dyn FnMut(bool) -> bool,
    ) -> Result<Option<usize>, ModelError> {
        self.check_state_model(s);
        if start >= self.base.invariant_names().len() {
            return Ok(None);
        }
        self.invariants_violated_from_gc(s, start, collect)
    }

    fn invariant_key(&self, _s: &EState, fp: u64) -> Option<u64> {
        // (A class fingerprint does not identify the state; hashing the
        // words costs about as much as the native invariants save.)
        (self.pure_invariants && matches!(self.fp, Fingerprint::Words)).then_some(fp)
    }

    fn constraint(&self, s: &EState) -> Result<bool, ModelError> {
        self.check_state_model(s);
        // (Called on every state or step: nothing to do is cheap.)
        let holds = self.base.constraint_exprs().is_empty() || self.constraints_hold(s)?;
        // `_POSSIBLE` predicates, by the interpreter until witnessed.
        if holds && self.base.possible_pending(false) {
            self.base.witness(&self.decode(s), None)?;
        }
        Ok(holds)
    }

    fn constraint_gc(&self, s: &EState, collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        self.check_state_model(s);
        let holds = self.base.constraint_exprs().is_empty() || self.constraints_hold_gc(s, collect)?;
        if holds && self.base.possible_pending(false) {
            self.base.witness(&self.decode(s), None)?;
        }
        Ok(holds)
    }

    fn action_constraint(&self, s: &EState, t: &EState) -> Result<bool, ModelError> {
        self.check_state_model(s);
        self.check_state_model(t);
        // (Called on every state or step: nothing to do is cheap.)
        let holds = self.base.action_constraint_exprs().is_empty() || self.action_constraints_hold(s, t)?;
        if holds && self.base.possible_pending(true) {
            self.base.witness(&self.decode_current(s), Some(&self.decode(t)))?;
        }
        Ok(holds)
    }

    fn action_constraint_gc(&self, s: &EState, t: &EState, collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        self.check_state_model(s);
        self.check_state_model(t);
        let holds = self.base.action_constraint_exprs().is_empty() || self.action_constraints_hold_gc(s, t, collect)?;
        if holds && self.base.possible_pending(true) {
            self.base.witness(&self.decode_current(s), Some(&self.decode(t)))?;
        }
        Ok(holds)
    }

    fn check_transition(&self, s: &EState, t: &EState) -> Result<Option<usize>, ModelError> {
        self.check_state_model(s);
        self.check_state_model(t);
        // (Called on every state or step: nothing to do is cheap.)
        if self.base.action_property_names().is_empty() {
            return Ok(None);
        }
        self.action_property_violated(s, t)
    }

    fn check_transition_gc(&self, s: &EState, t: &EState, collect: &mut dyn FnMut(bool) -> bool) -> Result<Option<usize>, ModelError> {
        self.check_state_model(s);
        self.check_state_model(t);
        if self.base.action_property_names().is_empty() {
            return Ok(None);
        }
        self.action_property_violated_gc(s, t, collect)
    }

    fn action_property_names(&self) -> &[String] {
        self.base.action_property_names()
    }
    fn extra_generated(&self) -> u64 {
        self.base.ip.composed_states.load(std::sync::atomic::Ordering::Relaxed)
    }

    fn stop_requested(&self) -> bool {
        self.base.stop_requested()
    }
    /// States are queued and written as their words (`StateCodec`).
    fn caps(&self) -> tlx_runtime::Caps<'_, EState> {
        tlx_runtime::Caps {
            format: Some(tlx_runtime::StateFormat::Words(self)),
            live_atoms: (!self.base.live.is_empty()).then_some(self as _),
            record_live_graph: self.base.records_live_edges(),
            effects: Some(self),
            checkpoint: Some(self),
            gc: self.value_store().map(|_| self as &dyn tlx_runtime::StoreGc<EState>),
        }
    }

    fn progress_measure(&self) -> Option<&dyn tlx_runtime::ProgressMeasure<EState>> {
        self.base.has_progress_measure().then_some(self as &dyn tlx_runtime::ProgressMeasure<EState>)
    }

    fn transition_por(&self) -> Option<&dyn tlx_runtime::TransitionPor<EState>> {
        self.base.has_stubborn_por().then_some(self as &dyn tlx_runtime::TransitionPor<EState>)
    }
    fn invariant_names(&self) -> &[String] {
        self.base.invariant_names()
    }

    fn action_names(&self) -> &[String] {
        self.base.action_names()
    }
    fn check_init_property(&self, s: &EState) -> Result<Option<String>, ModelError> {
        self.check_state_model(s);
        if !self.base.has_init_properties() {
            return Ok(None);
        }
        self.base.check_init_properties(&self.decode(s))
    }

    fn render(&self, s: &EState) -> String {
        self.check_state_model(s);
        self.base.render(&self.decode(s))
    }

    fn state_eq(&self, a: &EState, b: &EState) -> bool {
        self.check_state_model(a);
        self.check_state_model(b);
        a.words == b.words || self.values(a) == self.values(b)
    }
}

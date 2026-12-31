//! The `tlx_runtime::Model` adapter of the interpreted model (CODE-03).
//!
//! `InterpModel` is observed through the runtime `Model` interface; the
//! adapter forwards every capability (states, fingerprints, invariants,
//! constraints, transition properties, checkpointing) without a reduced
//! wrapper (`ARCH-10`). Extracted from `mod.rs`.

use super::*;
use tlx_runtime::Model;

impl Model for InterpModel {
    type State = State;

    fn uses_trace(&self) -> bool {
        self.ip.uses_trace()
    }

    fn can_pipeline_successors(&self) -> bool {
        !self.ip.uses_trace() && self.possible.is_empty() && !self.step_has_effects_or_compose()
    }

    fn trace_replay_limit(&self) -> Option<&'static str> {
        autosym::trace_replay_limit(self)
    }

    fn state_values(&self, s: &State) -> Option<Arc<[Value]>> {
        Some(s.vals.clone())
    }

    fn init_states(&self, out: &mut dyn FnMut(State)) -> Result<(), ModelError> {
        self.init_states_while(&mut |s| {
            out(s);
            true
        })
    }

    fn init_states_while(&self, out: &mut dyn FnMut(State) -> bool) -> Result<(), ModelError> {
        let mut err: Option<ModelError> = None;
        let mut emit = |s1: &[Option<Value>]| {
            // After an incomplete state, TLC still generates (counts) the
            // other initial states, and ignores them.
            if err.is_some() {
                self.count_generated();
                return Ok(true);
            }
            if let Some(e) = self.incomplete(s1, None) {
                self.count_generated();
                err = Some(e);
                return Ok(true);
            }
            match self.make_state_counted(s1, 1, "The initial state") {
                Ok(st) => Ok(out(st)),
                Err(e) => {
                    let msg = e.message.clone();
                    err = Some(e);
                    Err(EvalError::new(msg))
                }
            }
        };
        let r = self.ip.init_states(&self.init, &mut emit);
        if let Some(e) = err {
            return Err(e);
        }
        r.map_err(|e| self.error(e))
    }

    fn successors(&self, s: &State, out: &mut dyn FnMut(State, u32) -> bool) -> Result<(), ModelError> {
        // (With statistics, each action is timed on its own.)
        if stats::on() || self.actions.len() <= 1 {
            if self.actions.is_empty() && self.symmetry_check_due() {
                self.check_symmetry_claim(s);
            }
            let prio = self.tau_action_count;
            for i in 0..self.actions.len() {
                let mut emitted = false;
                let go = self.action_successors(s, i as u32, &mut |t, a| {
                    emitted = true;
                    out(t, a)
                })?;
                if !go || (i < prio && emitted) {
                    break;
                }
            }
            return Ok(());
        }
        if self.symmetry_check_due() {
            self.check_symmetry_claim(s);
        }
        self.successors_all(s, out)
    }

    fn prioritized_action_count(&self) -> usize {
        self.tau_action_count
    }

    fn action_successors(&self, s: &State, action: u32, out: &mut dyn FnMut(State, u32) -> bool) -> Result<bool, ModelError> {
        if action == 0 && self.symmetry_check_due() {
            self.check_symmetry_claim(s);
        }
        let span = stats::span();
        let r = self.successors_of(s, action as usize, out);
        span.action(action as usize, stats::Path::Interp);
        r
    }

    fn fingerprint(&self, s: &State) -> u64 {
        s.fp
    }
    fn coarse_fingerprint(&self) -> bool {
        self.has_view_or_symmetry()
    }

    fn representative_order(&self) -> bool {
        self.needs_representative_order()
    }

    fn check_invariants(&self, s: &State) -> Result<Option<usize>, ModelError> {
        self.check_invariants_from(s, 0)
    }

    fn check_invariants_from(&self, s: &State, start: usize) -> Result<Option<usize>, ModelError> {
        let cache = DefCache::over(self.memo(s), None);
        let cx = Ctx::state(&s.vals, s.level).with_cache(&cache);
        for i in start..self.invariants.len() {
            let span = stats::span();
            let holds = self.invariant_holds(i, &cx);
            span.invariant(i, stats::Path::Interp);
            if !holds? {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    fn constraint(&self, s: &State) -> Result<bool, ModelError> {
        let holds = self.all_hold(&self.constraints, &Ctx::state(&s.vals, s.level))?;
        if holds && self.possible_pending(false) {
            self.witness(s, None)?;
        }
        Ok(holds)
    }

    fn action_constraint(&self, s: &State, t: &State) -> Result<bool, ModelError> {
        if !self.action_constraints.is_empty() {
            let t1: Vec<Option<Value>> = t.vals.iter().cloned().map(Some).collect();
            if !self.all_hold(&self.action_constraints, &Ctx::action(&s.vals, &t1, s.level))? {
                return Ok(false);
            }
        }
        if self.possible_pending(true) {
            self.witness(s, Some(t))?;
        }
        Ok(true)
    }

    fn check_transition(&self, s: &State, t: &State) -> Result<Option<usize>, ModelError> {
        for i in 0..self.action_props.len() {
            let span = stats::span();
            let holds = self.check_action_property(s, t, i);
            span.aprop(i, stats::Path::Interp);
            if !holds? {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    fn action_property_names(&self) -> &[String] {
        &self.action_prop_names
    }

    fn extra_generated(&self) -> u64 {
        self.ip.composed_states.load(std::sync::atomic::Ordering::Relaxed)
    }

    fn stop_requested(&self) -> bool {
        self.ip.exit_requested()
    }

    fn invariant_names(&self) -> &[String] {
        &self.invariant_names
    }

    /// States are written as values in checkpoints (`Persist`).
    fn caps(&self) -> tlx_runtime::Caps<'_, State> {
        tlx_runtime::Caps {
            format: Some(tlx_runtime::StateFormat::Bytes(self)),
            live_atoms: (!self.live.is_empty()).then_some(self as _),
            record_live_graph: self.records_live_edges(),
            effects: None,
            checkpoint: Some(self),
            gc: None,
        }
    }

    fn progress_measure(&self) -> Option<&dyn tlx_runtime::ProgressMeasure<State>> {
        self.has_progress_measure().then_some(self as &dyn tlx_runtime::ProgressMeasure<State>)
    }

    fn transition_por(&self) -> Option<&dyn tlx_runtime::TransitionPor<State>> {
        self.has_stubborn_por().then_some(self as &dyn tlx_runtime::TransitionPor<State>)
    }

    fn action_names(&self) -> &[String] {
        &self.action_names
    }

    fn check_init_property(&self, s: &State) -> Result<Option<String>, ModelError> {
        self.check_init_properties(s)
    }

    fn render(&self, s: &State) -> String {
        fmt_state(self.state_fields(&s.vals), false)
    }

    fn state_eq(&self, a: &State, b: &State) -> bool {
        a.vals == b.vals
    }
}

impl tlx_runtime::ProgressMeasure<State> for InterpModel {
    fn progress(&self, s: &State) -> Result<u32, ModelError> {
        self.eval_progress(&s.vals)
    }
}

impl tlx_runtime::TransitionPor<State> for InterpModel {
    fn select_actions(&self, s: &State) -> Result<tlx_runtime::PorSelection, ModelError> {
        self.eval_por_select(&s.vals)
    }

    fn independent_with(&self, action: u32) -> u64 {
        self.eval_por_plan().map_or(0, |p| p.independent_with(action))
    }

    fn sleep_set_coarse_safe(&self) -> bool {
        self.eval_por_plan().is_some_and(optimization::EvalPorPlan::sleep_coarse_safe)
    }
}

/// The checkpoint file of the string intern table (`strings_snapshot`):
/// restored first when recovering (`restore_strings`), since the intern
/// order decides the order of values.
pub const STRINGS_FILE: &str = "strings";

/// The string intern table, for a checkpoint.
pub fn strings_snapshot() -> Vec<u8> {
    let mut w = tlx_value::ser::Writer::new();
    tlx_value::ser::write_intern_table(&mut w);
    w.into_bytes()
}

/// Restore the string intern table of a checkpoint (`strings_snapshot`),
/// before anything else is interned (before the spec is parsed).
pub fn restore_strings(b: &[u8]) -> Result<(), String> {
    let mut r = tlx_value::ser::Reader::new(b);
    let texts = tlx_value::ser::read_intern_table(&mut r).map_err(|e| format!("corrupt string table: {e}"))?;
    r.finish().map_err(|e| format!("corrupt string table: {e}"))?;
    tlx_value::intern::restore(&texts)
}

/// States in checkpoints: the values of the variables (`tlx_value::ser`).
impl tlx_runtime::Persist<State> for InterpModel {
    fn write_state(&self, s: &State, out: &mut Vec<u8>) -> Result<(), String> {
        let mut w = tlx_value::ser::Writer::new();
        for v in s.vals.iter() {
            w.value(v).map_err(|e| format!("cannot write a state to a checkpoint: {e}"))?;
        }
        out.extend_from_slice(w.as_bytes());
        Ok(())
    }

    fn read_state(&self, b: &[u8], depth: u32, fp: u64) -> Result<State, String> {
        let mut r = tlx_value::ser::Reader::new(b);
        let e = |e: tlx_value::ser::DecodeError| format!("corrupt state in the checkpoint: {e}");
        let vals = (0..self.ip.prog.vars.len()).map(|_| r.value()).collect::<Result<Vec<_>, _>>().map_err(e)?;
        r.finish().map_err(e)?;
        Ok(State::new(vals.into(), depth, fp))
    }
}

/// Checkpoints: the string table, and the TLCSet registers (with the
/// counts of the `_POSSIBLE` predicates, which recovery restores).
impl tlx_runtime::Checkpointed for InterpModel {
    fn files(&self) -> Result<Vec<(String, Vec<u8>)>, String> {
        Ok(vec![(STRINGS_FILE.to_string(), strings_snapshot())])
    }

    fn worker_snapshot(&self) -> Result<Vec<u8>, String> {
        self.ip.registers_snapshot()
    }

    fn main_snapshot(&self) -> Result<Vec<u8>, String> {
        self.ip.main_registers_snapshot()
    }

    fn restore_workers(&self, main: &[u8], snaps: &[Vec<u8>]) -> Result<(), String> {
        self.ip.resume_registers(main, snaps)?;
        self.restore_witnessed(main, snaps)
    }
}

impl InterpModel {
    /// Properties and fairness with the same atom numbering as this model's recorder.
    pub fn liveness_input(&self) -> tlx_runtime::liveness::LiveInput<'_> {
        tlx_runtime::liveness::LiveInput {
            props: &self.live.props,
            alone: &self.live.alone,
            fairness: self
                .live
                .fairness
                .iter()
                .map(|f| tlx_live::Fairness { strong: f.strong, enabled: f.enabled, taken: f.taken })
                .collect(),
            concrete: self.has_view_or_symmetry() && (self.compatibility || !self.has_certified_temporal_symmetry()),
        }
    }

    /// Whether any liveness state or action atom may evaluate an effectful
    /// builtin (`TLCGet`/`TLCSet`, `Print`/`PrintT`, IO, random, `Trace`).
    pub fn live_atoms_have_effects(&self) -> bool {
        *self.live.has_effects.get_or_init(|| {
            let cap = self.live.state_atoms.len() + self.live.action_atoms.len();
            let mut roots = Vec::with_capacity(cap);
            let mut envs: Vec<&Env> = Vec::with_capacity(cap);
            for (expr, env) in self.live.atoms() {
                roots.push(expr.clone());
                envs.push(env);
            }
            spec::reaches_builtin(&self.ip, roots, &envs, |op| self.ip.is_effectful_builtin(op))
        })
    }
}

/// The interpreter's atoms on its own states.
impl tlx_runtime::AtomBits<State> for InterpModel {
    fn live_input(&self) -> Option<tlx_runtime::liveness::LiveInput<'_>> {
        self.records_live_edges().then(|| self.liveness_input())
    }

    fn state(&self, s: &State, out: &[&[u64]]) -> Result<Vec<u64>, tlx_runtime::ModelError> {
        self.live.state_bits(&self.ip, &s.vals, s.level, out).map_err(|e| self.error(e))
    }
    fn state_in(&self, memo: &mut tlx_runtime::SourceMemo, s: &State, out: &[&[u64]]) -> Result<Vec<u64>, tlx_runtime::ModelError> {
        self.live.state_bits_in(&self.ip, memo, &s.vals, s.level, out).map_err(|e| self.error(e))
    }
    fn action(&self, s: &State, t: &State) -> Result<Vec<u64>, tlx_runtime::ModelError> {
        self.live.action_bits(&self.ip, &s.vals, &t.vals, s.level).map_err(|e| self.error(e))
    }
    fn action_in(
        &self,
        memo: &mut tlx_runtime::SourceMemo,
        s: &State,
        t: &State,
        mask: Option<&[u64]>,
    ) -> Result<Vec<u64>, tlx_runtime::ModelError> {
        self.live.action_bits_in(&self.ip, &mut memo.state, &s.vals, &t.vals, s.level, mask).map_err(|e| self.error(e))
    }
    fn rejected_action_in(
        &self,
        memo: &mut tlx_runtime::SourceMemo,
        s: &State,
        t: &State,
        mask: Option<&[u64]>,
    ) -> Result<Vec<u64>, tlx_runtime::ModelError> {
        self.live.rejected_action_bits(&self.ip, memo, &s.vals, &t.vals, s.level, mask).map_err(|e| self.error(e))
    }
    fn action_masks(&self) -> Option<&tlx_runtime::ActionMasks> {
        self.live.action_masks.as_ref()
    }
    fn action_only(&self, s: &State, t: &State, mask: &[u64]) -> Result<Vec<u64>, tlx_runtime::ModelError> {
        self.live.action_bits_only(&self.ip, &s.vals, &t.vals, s.level, Some(mask)).map_err(|e| self.error(e))
    }
    fn init_tableau(&self, t: &State) -> Result<(), tlx_runtime::ModelError> {
        self.live.eval_initial_tableau(&self.ip, &t.vals, t.level).map_err(|e| self.error(e))
    }
    fn tableau(&self, t: &State) -> Result<(), tlx_runtime::ModelError> {
        self.live.eval_tableau(&self.ip, &t.vals, t.level).map_err(|e| self.error(e))
    }
    fn tableau_bits(&self, t: &State) -> Result<Vec<u64>, tlx_runtime::ModelError> {
        self.live.tableau_bits(&self.ip, &t.vals, t.level).map_err(|e| self.error(e))
    }
    fn has_action_atoms(&self) -> bool {
        !self.live.action_atoms.is_empty()
    }
    fn has_rejected_action_atoms(&self) -> bool {
        self.live.has_enabled_via()
    }
    fn has_effects(&self) -> bool {
        self.live_atoms_have_effects()
    }
}

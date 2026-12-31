//! Checking one simulated behavior (TLC's simulator).

use tlx_base::hash::FpMap;

use super::shape::{step_bits, violated, violated_names, Shape};
use super::{LiveInput, LiveResult, STUTTER};
use crate::{AtomBits, Model, ModelError};

/// Check the temporal properties TLC's way on one simulated behavior
/// (TLC's simulator: `LiveCheck1.checkTrace`): `trace` with the action into
/// each state, `succs[i]` all the successors of state `i` (used only for
/// `ENABLED` via `AtomBits::rejected_action_in`; may be empty when
/// `!bits.has_rejected_action_atoms()`); `same` tells equal states apart from
/// states with the same fingerprint.
pub fn check_trace<M: Model>(
    m: &M,
    input: &LiveInput,
    bits: &(dyn AtomBits<M::State> + Sync),
    trace: &[(M::State, Option<u32>)],
    succs: &[Vec<(M::State, u32)>],
    same: &dyn Fn(&M::State, &M::State) -> bool,
) -> LiveResult<M::State> {
    let states = match trace_states(m, bits, trace, succs, same) {
        Ok(t) => t,
        Err(e) => return LiveResult::Error(e),
    };
    for (i, (_, f)) in input.props.iter().enumerate() {
        let lasso = match tlx_live::check_trace(&states, f, &input.fairness) {
            Ok(Some(l)) => l,
            Ok(None) => continue,
            Err(e) => return LiveResult::Error(ModelError::new(e.to_string())),
        };
        let conc: Vec<u32> = lasso.prefix.iter().chain(&lasso.cycle).map(|s| trace_pos(s.conc)).collect();
        let seq: Vec<(u32, &M::State, u32)> =
            lasso.prefix.iter().chain(&lasso.cycle).zip(&conc).map(|(s, &c)| (s.node, &trace[c as usize].0, s.label)).collect();
        let sh = Shape::new(&seq, lasso.prefix.len());
        let names = violated_names(
            input,
            &sh,
            &mut |k| {
                Ok(states
                    .iter()
                    .find(|t| t.conc == conc[sh.shown[k].pos])
                    .map_or_else(|| std::borrow::Cow::Owned(tlx_live::Bits::new()), |t| std::borrow::Cow::Borrowed(&t.bits)))
            },
            &mut |k| step_bits(bits, seq[sh.shown[k].pos].1, seq[sh.shown[sh.next(k)].pos].1),
        );
        return violated(names, i, &seq, &sh);
    }
    LiveResult::Holds
}

/// The position in the behavior of a state of a `tlx_live::check_trace`
/// counterexample.
fn trace_pos(c: tlx_live::Conc) -> u32 {
    match c {
        tlx_live::Conc::State(i) => i,
        tlx_live::Conc::Succ { .. } => unreachable!("the product of a trace names its states"),
    }
}

/// The states of a behavior for `tlx_live::check_trace` (concrete state:
/// position in the behavior; graph node: fingerprint class). Steps that leave
/// the state unchanged are left out when `!bits.has_effects()`, matching TLC
/// while preserving level- or register-dependent evaluation on self-loops.
fn trace_states<M: Model>(
    m: &M,
    bits: &(dyn AtomBits<M::State> + Sync),
    trace: &[(M::State, Option<u32>)],
    succs: &[Vec<(M::State, u32)>],
    same: &dyn Fn(&M::State, &M::State) -> bool,
) -> Result<Vec<tlx_live::TraceState>, ModelError> {
    let mut nodes = FpMap::with_capacity(trace.len());
    let mut out = Vec::with_capacity(trace.len());
    let has_enabled_via = bits.has_rejected_action_atoms();
    let has_effects = bits.has_effects();
    for (i, (s, a)) in trace.iter().enumerate() {
        if i > 0 && !has_effects && same(&trace[i - 1].0, s) {
            continue;
        }
        let n = nodes.len() as u32;
        let node = *nodes.get_or_insert_with(m.fingerprint(s), || n);
        // Check the taken incoming trace transition (s_{i-1} -> s_i) before
        // s_i's own stuttering and state checks, matching LiveCheck1.
        let step = if i > 0 { bits.action(&trace[i - 1].0, s)? } else { Vec::new() };
        let mut memo = crate::SourceMemo::default();
        let stutter = bits.action_in(&mut memo, s, s, None)?;
        let mut outs = Vec::new();
        if has_enabled_via {
            for (t, _) in succs.get(i).map_or(&[][..], |v| v.as_slice()) {
                outs.push(bits.rejected_action_in(&mut memo, s, t, None)?);
            }
        }
        let refs: Vec<&[u64]> = std::iter::once(stutter.as_slice()).chain(outs.iter().map(Vec::as_slice)).collect();
        let sbits = bits.state_in(&mut memo, s, &refs)?;
        out.push(tlx_live::TraceState {
            node,
            conc: i as u32,
            bits: tlx_live::Bits::from_words(&sbits),
            stutter: tlx_live::Bits::from_words(&stutter),
            step: tlx_live::Bits::from_words(&step),
            label: a.unwrap_or(STUTTER),
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use std::sync::Mutex;

    use super::*;
    use crate::ErrorKind;

    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Call {
        Action(u32, u32),
        ActionIn(u32, u32),
        RejectedActionIn(u32, u32),
        StateIn(u32),
    }

    struct SpyModel {
        has_enabled_via: bool,
        has_effects: bool,
        calls: Mutex<Vec<Call>>,
        fail_action: Option<(u32, u32, ErrorKind)>,
        fail_rejected: Option<(u32, u32, ErrorKind)>,
        fail_state: Option<(u32, ErrorKind)>,
        fail_state_on_call: Option<(usize, ErrorKind)>,
    }

    impl SpyModel {
        fn new(has_enabled_via: bool) -> Self {
            Self {
                has_enabled_via,
                has_effects: false,
                calls: Mutex::new(Vec::new()),
                fail_action: None,
                fail_rejected: None,
                fail_state: None,
                fail_state_on_call: None,
            }
        }

        fn calls(&self) -> Vec<Call> {
            self.calls.lock().unwrap().clone()
        }
    }

    impl Model for SpyModel {
        type State = u32;

        fn init_states(&self, _out: &mut dyn FnMut(u32)) -> Result<(), ModelError> {
            Ok(())
        }

        fn successors(&self, _s: &u32, _out: &mut dyn FnMut(u32, u32) -> bool) -> Result<(), ModelError> {
            Ok(())
        }

        fn fingerprint(&self, s: &u32) -> u64 {
            u64::from(*s)
        }

        fn coarse_fingerprint(&self) -> bool {
            false
        }

        fn check_invariants(&self, _s: &u32) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }

        fn check_init_property(&self, _s: &u32) -> Result<Option<String>, ModelError> {
            Ok(None)
        }

        fn constraint(&self, _s: &u32) -> Result<bool, ModelError> {
            Ok(true)
        }

        fn action_constraint(&self, _s: &u32, _t: &u32) -> Result<bool, ModelError> {
            Ok(true)
        }

        fn check_transition(&self, _s: &u32, _t: &u32) -> Result<Option<usize>, ModelError> {
            Ok(None)
        }

        fn invariant_names(&self) -> &[String] {
            &[]
        }

        fn action_names(&self) -> &[String] {
            &[]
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

        fn render(&self, s: &u32) -> String {
            s.to_string()
        }
    }

    impl AtomBits<u32> for SpyModel {
        fn state(&self, s: &u32, _out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            let state_calls = {
                let mut log = self.calls.lock().unwrap();
                log.push(Call::StateIn(*s));
                log.iter().filter(|c| matches!(c, Call::StateIn(_))).count()
            };
            if let Some((nth, kind)) = self.fail_state_on_call {
                if state_calls == nth {
                    return Err(ModelError::of_kind(kind, format!("state fail call #{nth}")));
                }
            }
            if let Some((at, kind)) = self.fail_state {
                if at == *s {
                    return Err(ModelError::of_kind(kind, format!("state fail {s}")));
                }
            }
            Ok(vec![0])
        }

        fn state_in(&self, _memo: &mut crate::SourceMemo, s: &u32, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
            self.state(s, out)
        }

        fn action(&self, s: &u32, t: &u32) -> Result<Vec<u64>, ModelError> {
            self.calls.lock().unwrap().push(Call::Action(*s, *t));
            if let Some((a, b, kind)) = self.fail_action {
                if (a, b) == (*s, *t) {
                    return Err(ModelError::of_kind(kind, format!("action fail {s}->{t}")));
                }
            }
            Ok(vec![0])
        }

        fn action_in(&self, _memo: &mut crate::SourceMemo, s: &u32, t: &u32, _mask: Option<&[u64]>) -> Result<Vec<u64>, ModelError> {
            self.calls.lock().unwrap().push(Call::ActionIn(*s, *t));
            if let Some((a, b, kind)) = self.fail_action {
                if (a, b) == (*s, *t) {
                    return Err(ModelError::of_kind(kind, format!("action_in fail {s}->{t}")));
                }
            }
            Ok(vec![0])
        }

        fn rejected_action_in(
            &self,
            _memo: &mut crate::SourceMemo,
            s: &u32,
            t: &u32,
            _mask: Option<&[u64]>,
        ) -> Result<Vec<u64>, ModelError> {
            self.calls.lock().unwrap().push(Call::RejectedActionIn(*s, *t));
            if let Some((a, b, kind)) = self.fail_rejected {
                if (a, b) == (*s, *t) {
                    return Err(ModelError::of_kind(kind, format!("rejected fail {s}->{t}")));
                }
            }
            Ok(vec![1])
        }

        fn has_rejected_action_atoms(&self) -> bool {
            self.has_enabled_via
        }

        fn has_effects(&self) -> bool {
            self.has_effects
        }
    }

    #[test]
    fn trace_states_uses_rejected_action_in_for_succs_and_checks_taken_step_first() {
        let m = SpyModel::new(true);
        let trace = vec![(1, None), (2, Some(0))];
        let succs = vec![vec![(2, 0), (0, 1)], vec![(2, 0)]];
        let states = trace_states(&m, &m, &trace, &succs, &|a, b| a == b).unwrap();
        assert_eq!(states.len(), 2);
        assert_eq!(
            m.calls(),
            vec![
                Call::ActionIn(1, 1),
                Call::RejectedActionIn(1, 2),
                Call::RejectedActionIn(1, 0),
                Call::StateIn(1),
                // Step (1 -> 2) runs before state 2's stutter/rejected/state checks.
                Call::Action(1, 2),
                Call::ActionIn(2, 2),
                Call::RejectedActionIn(2, 2),
                Call::StateIn(2),
            ]
        );
    }

    #[test]
    fn trace_states_skips_succs_when_no_enabled_via() {
        let m = SpyModel::new(false);
        let trace = vec![(1, None), (2, Some(0))];
        let succs = vec![vec![(2, 0), (0, 1)], vec![(2, 0)]];
        let states = trace_states(&m, &m, &trace, &succs, &|a, b| a == b).unwrap();
        assert_eq!(states.len(), 2);
        assert_eq!(m.calls(), vec![Call::ActionIn(1, 1), Call::StateIn(1), Call::Action(1, 2), Call::ActionIn(2, 2), Call::StateIn(2)]);
    }

    #[test]
    fn trace_states_reports_taken_step_error_before_dest_state_error() {
        let mut m = SpyModel::new(false);
        m.fail_action = Some((1, 2, ErrorKind::General));
        m.fail_state = Some((2, ErrorKind::General));
        let trace = vec![(1, None), (2, Some(0))];
        let err = trace_states(&m, &m, &trace, &[], &|a, b| a == b).unwrap_err();
        assert!(err.message.contains("action fail 1->2"), "unexpected error: {}", err.message);
    }

    #[test]
    fn trace_states_propagates_control_errors_from_rejected_action_in() {
        for kind in [ErrorKind::LayoutMiss, ErrorKind::StoreFull] {
            let mut m = SpyModel::new(true);
            m.fail_rejected = Some((1, 0, kind));
            let trace = vec![(1, None)];
            let succs = vec![vec![(0, 1)]];
            let err = trace_states(&m, &m, &trace, &succs, &|a, b| a == b).unwrap_err();
            assert_eq!(err.kind, kind);
        }
    }

    #[test]
    fn trace_states_evaluates_self_loops_when_has_effects() {
        let trace = vec![(1, None), (1, Some(0)), (1, Some(0))];

        // Pure atoms still skip unchanged self-loops.
        let pure = SpyModel::new(false);
        let states = trace_states(&pure, &pure, &trace, &[], &|a, b| a == b).unwrap();
        assert_eq!(states.len(), 1);
        assert_eq!(pure.calls(), vec![Call::ActionIn(1, 1), Call::StateIn(1)]);

        // Effectful atoms evaluate every self-loop step and surface step-3 errors.
        let mut eff = SpyModel::new(false);
        eff.has_effects = true;
        eff.fail_state_on_call = Some((3, ErrorKind::General));
        let err = trace_states(&eff, &eff, &trace, &[], &|a, b| a == b).unwrap_err();
        assert!(err.message.contains("state fail call #3"), "unexpected error: {}", err.message);
    }
}

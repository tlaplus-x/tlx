//! First-principles validation of reported safety traces and liveness lassos
//! under `TLX_PARANOID=1`.
//!
//! Every check evaluates the unreduced concrete specification (`FpMode::Plain`,
//! `tau_action_count = 0`, no state projection) inside
//! [`Interp::without_effects`] (plain `eval_tree` reference evaluation with
//! side effects suppressed and registers restored on exit/unwind) and without
//! mutating search counters or `_POSSIBLE` flags.

use std::sync::Arc;

use tlx_live::Bits;
use tlx_sema::hir::Expr;
use tlx_value::Value;

use super::liveness::StateAtom;
use super::{autosym, behavior, Behavior, FpMode, InterpModel, State};
use crate::env::Env;
use crate::eval::Ctx;

/// Which safety violation a finite trace claims to witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SafetyWitnessKind<'a> {
    Invariant { name: &'a str, in_init: bool },
    InitProperty { name: &'a str },
    ActionProperty { name: &'a str },
    Deadlock { simulation: bool },
}

/// Extensional TLA+ equality between two state value slices (handles
/// representation differences across compiled/interpreted tiers such as
/// `Interval` vs `Set` or `Tuple` vs `Fcn`).
fn states_equal(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x == y || tlx_value::order::certainly_equal(x, y))
}

impl InterpModel {
    /// Verify a complete safety counterexample `states` against the unreduced
    /// concrete model inside `without_effects`.
    pub fn verify_safety_witness(&self, kind: SafetyWitnessKind<'_>, states: &[Arc<[Value]>]) -> Result<(), String> {
        self.validate_state_shapes(states)?;
        match kind {
            SafetyWitnessKind::Invariant { in_init: true, .. } | SafetyWitnessKind::InitProperty { .. } if states.len() != 1 => {
                return Err(format!("expected a 1-state initial witness, got {} states", states.len()));
            }
            SafetyWitnessKind::ActionProperty { .. } if states.len() < 2 => {
                return Err(format!("action property witness requires at least 2 states, got {}", states.len()));
            }
            _ => {}
        }

        let allow_coarse = self.needs_representative_order();
        let transition_volatile = self.transitions_volatile(allow_coarse);
        self.ip.without_effects(|| {
            let plain = self.plain_model();
            if !transition_volatile {
                let init_must_satisfy_constraints = states.len() > 1 || matches!(kind, SafetyWitnessKind::Deadlock { .. });
                self.verify_init_state(&plain, &states[0], init_must_satisfy_constraints)?;
                for k in 0..states.len() - 1 {
                    let is_last_step = k + 1 == states.len() - 1;
                    let require_admitted = !is_last_step || matches!(kind, SafetyWitnessKind::Deadlock { .. });
                    self.verify_step(&plain, &states[k], &states[k + 1], k as u32 + 1, require_admitted, allow_coarse)?;
                }
            }
            self.verify_safety_terminal(&plain, kind, states, transition_volatile)
        })
    }

    /// Verify a reported liveness counterexample lasso `(states, cycle)`
    /// against the unreduced concrete model inside `without_effects`.
    pub fn verify_liveness_witness(&self, properties: &[String], states: &[Arc<[Value]>], cycle: usize) -> Result<(), String> {
        if self.live.is_empty() {
            return Err("reported liveness violation on a model with no temporal properties".into());
        }
        self.validate_state_shapes(states)?;
        if cycle >= states.len() {
            return Err(format!("liveness lasso cycle index {cycle} out of range for {} states", states.len()));
        }

        let allow_coarse = self.has_view_or_symmetry() && (self.compatibility || !self.has_certified_temporal_symmetry());
        if !allow_coarse && properties.is_empty() {
            return Err("unnamed liveness violation without coarse VIEW or SYMMETRY".into());
        }
        for name in properties {
            if !self.live.props.iter().any(|(p, _)| p == name) {
                return Err(format!("reported unknown temporal property `{name}`"));
            }
        }

        let init_volatile = self.init_volatile();
        let next_volatile = self.liveness_next_volatile();
        let live_volatile = self.live_atoms_volatile();

        self.ip.without_effects(|| {
            let plain = self.plain_model();
            if !init_volatile {
                self.verify_init_state(&plain, &states[0], true)?;
            }

            // Under coarse VIEW or SYMMETRY, graph nodes represent equivalence
            // classes: ConcreteChecker can expand a different representative
            // of a class and simulation check_trace collapses consecutive
            // states sharing a VIEW node, so individual transitions from a
            // single class member need not be direct Next steps. Keep checking
            // state shapes, cycle bounds, property names, Init, and CONSTRAINT.
            if allow_coarse {
                if !next_volatile {
                    for (k, s) in states.iter().enumerate().skip(1) {
                        if !plain.constraints_hold(s, k as u32 + 1)? {
                            return Err(format!("state {} violates CONSTRAINT", k + 1));
                        }
                    }
                }
                return Ok(());
            }

            let need_concrete_eval = !next_volatile && !live_volatile;
            let has_enabled_via = self.live.state_atoms.iter().any(|a| matches!(a, StateAtom::EnabledVia(_, _)));
            let mut state_bits = Vec::with_capacity(if need_concrete_eval { states.len() } else { 0 });
            let mut step_bits = Vec::with_capacity(if need_concrete_eval { states.len() } else { 0 });

            for k in 0..states.len() {
                let next_k = if k + 1 < states.len() { k + 1 } else { cycle };
                let level = k as u32 + 1;
                let stuttering = states_equal(&states[k], &states[next_k]);
                let mut all_succ = Vec::new();

                if !next_volatile {
                    if need_concrete_eval && has_enabled_via {
                        plain_next_until(&plain, &states[k], level, |t| {
                            all_succ.push(t);
                            Ok(true)
                        })?;
                        if !stuttering {
                            self.verify_concrete_step_in_succs(&plain, &states[k], &states[next_k], level, &all_succ)?;
                        }
                    } else if !stuttering {
                        self.verify_step(&plain, &states[k], &states[next_k], level, true, false)?;
                    }
                }

                if need_concrete_eval {
                    state_bits.push(self.eval_concrete_state_bits(&states[k], level, &all_succ)?);
                    step_bits.push(self.eval_concrete_step_bits(&states[k], &states[next_k], level)?);
                }
            }

            if need_concrete_eval {
                let fairness: Vec<tlx_live::Fairness> = self
                    .live
                    .fairness
                    .iter()
                    .map(|f| tlx_live::Fairness { strong: f.strong, enabled: f.enabled, taken: f.taken })
                    .collect();
                if !tlx_live::eval_fairness(&fairness, &state_bits, &step_bits, cycle) {
                    return Err("liveness lasso violates specification fairness constraints".into());
                }
                for name in properties {
                    let violated = self.live.props.iter().enumerate().any(|(idx, (p, prop_f))| {
                        p == name
                            && !tlx_live::eval_lasso(&self.live.alone[idx], &state_bits, &step_bits, cycle)
                            && !tlx_live::eval_lasso(prop_f, &state_bits, &step_bits, cycle)
                    });
                    if !violated {
                        return Err(format!("liveness lasso does not violate reported temporal property `{name}`"));
                    }
                }
            }
            Ok(())
        })
    }

    /// Unreduced concrete copy of `self`: plain fingerprints, full `Next`
    /// (no tau prioritization), no symmetry claim sampling.
    fn plain_model(&self) -> InterpModel {
        let mut plain = self.with_fp_mode(FpMode::Plain);
        plain.tau_action_count = 0;
        plain.claim = None;
        plain
    }

    /// Coarse fingerprint of `vals` under the model's `VIEW` / `SYMMETRY`
    /// reduction, even when `self` (e.g. `EncModel::base`) has `FpMode::Plain`.
    fn reduced_fp(&self, vals: &Arc<[Value]>, level: u32) -> Result<u64, String> {
        if self.fp_mode == FpMode::Reduced {
            self.compute_fp(vals, level, None).map_err(|e| self.error(e).message)
        } else {
            let reduced = self.with_fp_mode(FpMode::Reduced);
            reduced.compute_fp(vals, level, None).map_err(|e| reduced.error(e).message)
        }
    }

    fn validate_state_shapes(&self, states: &[Arc<[Value]>]) -> Result<(), String> {
        if states.is_empty() {
            return Err("empty counterexample trace".into());
        }
        let nvars = self.ip.prog.vars.len();
        for (k, s) in states.iter().enumerate() {
            if s.len() != nvars {
                return Err(format!("state {} has {} variables, expected {nvars}", k + 1, s.len()));
            }
        }
        Ok(())
    }

    fn transitions_volatile(&self, allow_coarse: bool) -> bool {
        if self.ip.uses_trace() {
            return true;
        }
        let mut exprs = Vec::with_capacity(2 + self.constraints.len() + self.action_constraints.len() + usize::from(allow_coarse));
        exprs.push(self.init.clone());
        if let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, &self.ip.cfg) {
            exprs.push(next);
        }
        exprs.extend(self.constraints.iter().cloned());
        exprs.extend(self.action_constraints.iter().cloned());
        if allow_coarse {
            exprs.extend(self.view.iter().cloned());
        }
        autosym::has_volatile_effects(self, &exprs, false)
    }

    /// Initial-state volatility for liveness lassos (`states[0]` is always at
    /// `level = 1`, so `TLCGet("level")` is deterministic here).
    fn init_volatile(&self) -> bool {
        if self.ip.uses_trace() {
            return true;
        }
        let mut exprs = Vec::with_capacity(1 + self.constraints.len());
        exprs.push(self.init.clone());
        exprs.extend(self.constraints.iter().cloned());
        autosym::has_volatile_effects(self, &exprs, false)
    }

    /// Step/constraint volatility for liveness lassos, where lasso index
    /// `k + 1` need not equal BFS discovery depth (so `TLCGet("level")` is
    /// treated as volatile).
    fn liveness_next_volatile(&self) -> bool {
        if self.ip.uses_trace() {
            return true;
        }
        let mut exprs = Vec::with_capacity(1 + self.constraints.len() + self.action_constraints.len());
        if let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, &self.ip.cfg) {
            exprs.push(next);
        }
        exprs.extend(self.constraints.iter().cloned());
        exprs.extend(self.action_constraints.iter().cloned());
        autosym::has_volatile_effects(self, &exprs, true)
    }

    /// Temporal atom/fairness volatility: fails closed when `reify_temporal`
    /// cannot close an atom's environment into pure HIR, and treats
    /// `TLCGet("level")` as volatile on lassos.
    fn live_atoms_volatile(&self) -> bool {
        if self.ip.uses_trace() {
            return true;
        }
        let Some(reified) = self.live.reify_temporal(&self.ip) else {
            return true;
        };
        let exprs: Vec<Expr> = reified.all_exprs().cloned().collect();
        autosym::has_volatile_effects(self, &exprs, true)
    }

    fn constraints_hold(&self, vals: &[Value], level: u32) -> Result<bool, String> {
        self.all_hold(&self.constraints, &Ctx::state(vals, level)).map_err(|e| e.message)
    }

    fn action_constraints_hold(&self, s: &[Value], t: &[Value], level: u32) -> Result<bool, String> {
        if self.action_constraints.is_empty() {
            return Ok(true);
        }
        let t1: Vec<Option<Value>> = t.iter().cloned().map(Some).collect();
        self.all_hold(&self.action_constraints, &Ctx::action(s, &t1, level)).map_err(|e| e.message)
    }

    fn state_admitted(&self, s: &[Value], t: &[Value], level: u32) -> Result<bool, String> {
        Ok(self.constraints_hold(t, level + 1)? && self.action_constraints_hold(s, t, level)?)
    }

    fn verify_init_state(&self, plain: &InterpModel, state: &Arc<[Value]>, require_constraints: bool) -> Result<(), String> {
        if !plain_init_contains(plain, state)? {
            return Err("state 1 is not an initial state of Init".into());
        }
        if require_constraints && !plain.constraints_hold(state, 1)? {
            return Err("state 1 violates CONSTRAINT".into());
        }
        Ok(())
    }

    fn verify_step(
        &self,
        plain: &InterpModel,
        src: &Arc<[Value]>,
        dst: &Arc<[Value]>,
        level: u32,
        require_admitted: bool,
        allow_coarse: bool,
    ) -> Result<(), String> {
        let mut target_fp: Option<u64> = None;
        let mut found = false;
        plain_next_until(plain, src, level, |t| {
            if states_equal(&t, dst) {
                if !require_admitted || plain.state_admitted(src, &t, level)? {
                    found = true;
                    return Ok(false);
                }
                return Ok(true);
            }
            if allow_coarse && (!require_admitted || plain.state_admitted(src, &t, level)?) {
                let want = match target_fp {
                    Some(fp) => fp,
                    None => {
                        let fp = self.reduced_fp(dst, level + 1)?;
                        target_fp = Some(fp);
                        fp
                    }
                };
                let got = self.reduced_fp(&t, level + 1)?;
                if got == want {
                    found = true;
                    return Ok(false);
                }
            }
            Ok(true)
        })?;
        if !found {
            return Err(format!("step {} -> {} is not a valid Next transition", level, level + 1));
        }
        Ok(())
    }

    fn verify_concrete_step_in_succs(
        &self,
        plain: &InterpModel,
        src: &Arc<[Value]>,
        dst: &Arc<[Value]>,
        level: u32,
        succs: &[Arc<[Value]>],
    ) -> Result<(), String> {
        for t in succs {
            if states_equal(t, dst) && plain.state_admitted(src, t, level)? {
                return Ok(());
            }
        }
        Err(format!("step {} -> {} is not a valid Next transition", level, level + 1))
    }

    fn verify_safety_terminal(
        &self,
        plain: &InterpModel,
        kind: SafetyWitnessKind<'_>,
        states: &[Arc<[Value]>],
        transition_volatile: bool,
    ) -> Result<(), String> {
        let last = states.last().expect("non-empty trace");
        let last_level = states.len() as u32;
        match kind {
            SafetyWitnessKind::Invariant { name, .. } => {
                let indices: Vec<usize> =
                    self.invariant_names.iter().enumerate().filter(|(_, n)| n.as_str() == name).map(|(i, _)| i).collect();
                if indices.is_empty() {
                    return Err(format!("reported unknown invariant `{name}`"));
                }
                let exprs: Vec<Expr> = indices.iter().map(|&i| self.invariants[i].clone()).collect();
                if autosym::has_volatile_effects(self, &exprs, false) {
                    return Ok(());
                }
                let cx = Ctx::state(last, last_level);
                let mut violated = false;
                for i in indices {
                    if !plain.invariant_holds(i, &cx).map_err(|e| e.message)? {
                        violated = true;
                        break;
                    }
                }
                if !violated {
                    return Err(format!("invariant `{name}` holds on final state {last_level}"));
                }
                Ok(())
            }
            SafetyWitnessKind::InitProperty { name } => {
                let exprs: Vec<Expr> = self.init_props.iter().filter(|(n, _)| n == name).map(|(_, e)| e.clone()).collect();
                if exprs.is_empty() {
                    return Err(format!("reported unknown initial property `{name}`"));
                }
                if autosym::has_volatile_effects(self, &exprs, false) {
                    return Ok(());
                }
                let cx = Ctx::state(last, 1);
                let mut violated = false;
                for expr in &exprs {
                    if !plain.ip.eval_bool(expr, &Env::default(), &cx).map_err(|e| plain.error(e).message)? {
                        violated = true;
                        break;
                    }
                }
                if !violated {
                    return Err(format!("initial property `{name}` holds on state 1"));
                }
                Ok(())
            }
            SafetyWitnessKind::ActionProperty { name } => {
                let indices: Vec<usize> =
                    self.action_prop_names.iter().enumerate().filter(|(_, n)| n.as_str() == name).map(|(i, _)| i).collect();
                if indices.is_empty() {
                    return Err(format!("reported unknown action property `{name}`"));
                }
                let exprs: Vec<Expr> = indices.iter().map(|&i| self.action_props[i].clone()).collect();
                if autosym::has_volatile_effects(self, &exprs, false) {
                    return Ok(());
                }
                let prev = &states[states.len() - 2];
                let prev_state = State::new(prev.clone(), last_level - 1, 0);
                let last_state = State::new(last.clone(), last_level, 0);
                let mut violated = false;
                for i in indices {
                    if !plain.check_action_property(&prev_state, &last_state, i).map_err(|e| e.message)? {
                        violated = true;
                        break;
                    }
                }
                if !violated {
                    return Err(format!("action property `{name}` holds on final step {} -> {}", last_level - 1, last_level));
                }
                Ok(())
            }
            SafetyWitnessKind::Deadlock { simulation } => {
                if transition_volatile {
                    return Ok(());
                }
                let mut has_successor = false;
                plain_next_until(plain, last, last_level, |t| {
                    if !simulation || plain.state_admitted(last, &t, last_level)? {
                        has_successor = true;
                        return Ok(false);
                    }
                    Ok(true)
                })?;
                if has_successor {
                    return Err(format!("final state {last_level} is not deadlocked"));
                }
                Ok(())
            }
        }
    }

    fn eval_concrete_state_bits(&self, state: &Arc<[Value]>, level: u32, all_succ: &[Arc<[Value]>]) -> Result<Bits, String> {
        let mut bits = Bits::new();
        for (i, atom) in self.live.state_atoms.iter().enumerate() {
            let holds = match atom {
                StateAtom::Pred(_) => self.live.eval_state_atom(&self.ip, i, state, level).map_err(|e| self.error(e).message)?,
                StateAtom::EnabledVia(action_idx, _) => {
                    let mut enabled = false;
                    for succ in std::iter::once(state).chain(all_succ.iter()) {
                        if self
                            .live
                            .eval_action_atom(&self.ip, *action_idx as usize, state, succ, level)
                            .map_err(|e| self.error(e).message)?
                        {
                            enabled = true;
                            break;
                        }
                    }
                    enabled
                }
            };
            if holds {
                bits.set(i as u32, true);
            }
        }
        Ok(bits)
    }

    fn eval_concrete_step_bits(&self, src: &Arc<[Value]>, dst: &Arc<[Value]>, level: u32) -> Result<Bits, String> {
        let mut bits = Bits::new();
        for i in 0..self.live.action_atoms.len() {
            if self.live.eval_action_atom(&self.ip, i, src, dst, level).map_err(|e| self.error(e).message)? {
                bits.set(i as u32, true);
            }
        }
        Ok(bits)
    }
}

fn plain_init_contains(plain: &InterpModel, target: &Arc<[Value]>) -> Result<bool, String> {
    let mut found = false;
    let mut emit = |s1: &[Option<Value>]| {
        let vals = plain.to_state(s1, None, || "The initial state".to_string())?;
        if states_equal(&vals, target) {
            found = true;
            return Ok(false);
        }
        Ok(true)
    };
    plain.ip.init_states(&plain.init, &mut emit).map_err(|e| plain.error(e).message)?;
    Ok(found)
}

fn plain_next_until(
    plain: &InterpModel,
    vals: &Arc<[Value]>,
    level: u32,
    mut visit: impl FnMut(Arc<[Value]>) -> Result<bool, String>,
) -> Result<(), String> {
    let src = State::new(vals.clone(), level, 0);
    let memo = plain.memo(&src);
    let current = std::cell::Cell::new(0usize);
    let stop = std::cell::Cell::new(false);
    let visit_err = std::cell::RefCell::new(None);
    let mut emit = |s1: &[Option<Value>]| {
        let name = &plain.actions[current.get()].name;
        let next_vals = plain.to_state(s1, Some(&src), || format!("Successor state generated by action {name}"))?;
        match visit(next_vals) {
            Ok(go_on) => {
                stop.set(!go_on);
                Ok(go_on)
            }
            Err(msg) => {
                *visit_err.borrow_mut() = Some(msg);
                stop.set(true);
                Ok(false)
            }
        }
    };
    let mut runner = plain.ip.action_runner(&src.vals, level, memo, &mut emit);
    for (i, a) in plain.actions.iter().enumerate() {
        current.set(i);
        runner.run(a).map_err(|e| plain.error(e).message)?;
        if let Some(msg) = visit_err.borrow_mut().take() {
            return Err(msg);
        }
        if stop.get() {
            break;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_runtime::Model;

    fn load_model(name: &str, tla: &str, cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg);
        let path = dir.path().join(format!("{name}.tla"));
        let prog = tlx_sema::Program::load(&path, &[]).expect("program load");
        let cfg = tlx_front::cfg::parse_cfg(cfg).expect("cfg parse");
        let ip = crate::interp::Interp::new(prog, cfg).expect("interp");
        InterpModel::new(ip).expect("model")
    }

    fn s1(n: i64) -> Arc<[Value]> {
        Arc::from([Value::Int(n)])
    }

    #[test]
    fn safety_witness_accepts_valid_and_rejects_corrupted() {
        let tla = r#"---- MODULE SafeWitness ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x < 2
ActionProp == [][x' <= x + 1]_x
BadActionProp == [][x' = x]_x
InitProp == x = 1
====
"#;
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY BadActionProp\nPROPERTY InitProp\n";
        let model = load_model("SafeWitness", tla, cfg);

        // Valid invariant trace: 0 -> 1 -> 2
        model.verify_safety_witness(SafetyWitnessKind::Invariant { name: "Inv", in_init: false }, &[s1(0), s1(1), s1(2)]).unwrap();

        // Non-initial State 1
        let err = model.verify_safety_witness(SafetyWitnessKind::Invariant { name: "Inv", in_init: false }, &[s1(1), s1(2)]).unwrap_err();
        assert!(err.contains("not an initial state"), "{err}");

        // Illegal Next step: 0 -> 2 skips 1
        let err = model.verify_safety_witness(SafetyWitnessKind::Invariant { name: "Inv", in_init: false }, &[s1(0), s1(2)]).unwrap_err();
        assert!(err.contains("not a valid Next transition"), "{err}");

        // Holding invariant on final state: 0 -> 1
        let err = model.verify_safety_witness(SafetyWitnessKind::Invariant { name: "Inv", in_init: false }, &[s1(0), s1(1)]).unwrap_err();
        assert!(err.contains("holds on final state"), "{err}");

        // Valid and invalid deadlock witnesses
        model.verify_safety_witness(SafetyWitnessKind::Deadlock { simulation: false }, &[s1(0), s1(1), s1(2)]).unwrap();
        let err = model.verify_safety_witness(SafetyWitnessKind::Deadlock { simulation: false }, &[s1(0), s1(1)]).unwrap_err();
        assert!(err.contains("not deadlocked"), "{err}");

        // Valid and invalid action-property witnesses
        model.verify_safety_witness(SafetyWitnessKind::ActionProperty { name: "BadActionProp" }, &[s1(0), s1(1)]).unwrap();
        let err = model.verify_safety_witness(SafetyWitnessKind::ActionProperty { name: "BadActionProp" }, &[s1(0)]).unwrap_err();
        assert!(err.contains("at least 2 states"), "{err}");

        // Valid init-property witness
        model.verify_safety_witness(SafetyWitnessKind::InitProperty { name: "InitProp" }, &[s1(0)]).unwrap();
        // Verify witness checking did not perturb composed_states counter
        assert_eq!(model.extra_generated(), 0);
    }

    #[test]
    fn safety_deadlock_distinguishes_bfs_and_simulation_constraints() {
        let tla = r#"---- MODULE DeadlockConstraint ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Constraint == x = 0
====
"#;
        let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Constraint\n";
        let model = load_model("DeadlockConstraint", tla, cfg);

        // State x = 0 has a raw Next successor (x = 1) outside CONSTRAINT:
        // not deadlocked in BFS, deadlocked in simulation.
        let err = model.verify_safety_witness(SafetyWitnessKind::Deadlock { simulation: false }, &[s1(0)]).unwrap_err();
        assert!(err.contains("not deadlocked"), "{err}");
        model.verify_safety_witness(SafetyWitnessKind::Deadlock { simulation: true }, &[s1(0)]).unwrap();
    }

    #[test]
    fn liveness_witness_accepts_fair_violation_and_rejects_invalid() {
        let tla = r#"---- MODULE LiveWitness ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = 0)
Stay == x = 0 /\ x' = 2
Next == Step \/ Stay
Spec == Init /\ [][Next]_x /\ WF_x(Step)
ReachTwo == <>(x = 2)
AlwaysSmall == [](x < 3)
====
"#;
        let cfg = "SPECIFICATION Spec\nPROPERTY ReachTwo\n";
        let model = load_model("LiveWitness", tla, cfg);

        // Valid fair lasso: 0 -> 1 -> 0 (cycle at 0); Step fires infinitely often, x = 2 never reached.
        model.verify_liveness_witness(&["ReachTwo".into()], &[s1(0), s1(1)], 0).unwrap();

        // Unfair stuttering lasso: 0 -> 0 (cycle at 0); Step is enabled at x = 0 so WF_x(Step) fails!
        let err = model.verify_liveness_witness(&["ReachTwo".into()], &[s1(0)], 0).unwrap_err();
        assert!(err.contains("fairness"), "{err}");

        // Lasso where named temporal property actually holds: 0 -> 2 -> 2 (stutters at x = 2 where Step is disabled).
        let err = model.verify_liveness_witness(&["ReachTwo".into()], &[s1(0), s1(2)], 1).unwrap_err();
        assert!(err.contains("does not violate reported temporal property"), "{err}");

        // Unnamed liveness violation without VIEW/SYMMETRY must fail.
        let err = model.verify_liveness_witness(&[], &[s1(0), s1(1)], 0).unwrap_err();
        assert!(err.contains("unnamed liveness violation"), "{err}");

        // Illegal transition in lasso: 0 -> 1 -> 2 (2 is not a successor of 1).
        let err = model.verify_liveness_witness(&["ReachTwo".into()], &[s1(0), s1(1), s1(2)], 2).unwrap_err();
        assert!(err.contains("not a valid Next transition"), "{err}");
    }

    #[test]
    fn coarse_view_and_symmetry_liveness_handle_representative_switches_and_sim_collapse() {
        use tlx_runtime::liveness::{check, check_trace, LiveResult};
        use tlx_runtime::mem::RssGuard;

        // 1. BFS VIEW representative switch (ViewPrefixJump) + CONSTRAINT check.
        let view_tla = r#"---- MODULE ViewPrefixJump ----
EXTENDS Naturals
VARIABLES x, y
V == x
Init == (x = 0 /\ y = 0) \/ (x = 1 /\ y = 5)
Next == \/ (x = 0 /\ y = 0 /\ x' = 1 /\ y' = 0)
        \/ (x = 1 /\ y = 5 /\ x' = 2 /\ y' = 5)
        \/ (x = 2 /\ y = 5 /\ x' = 0 /\ y' = 0)
Constraint == x < 3
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Live == <>(x = 3)
====
"#;
        let view_cfg = "SPECIFICATION Spec\nPROPERTY Live\nVIEW V\nCONSTRAINT Constraint\n";
        let model = load_model("ViewPrefixJump", view_tla, view_cfg);
        let LiveResult::Violated(v) =
            check(&model, &model.liveness_input(), &model, 1, usize::MAX, None, RssGuard::new(usize::MAX, 0), None)
        else {
            panic!("expected ViewPrefixJump liveness violation");
        };
        let lasso_states: Vec<Arc<[Value]>> = v.lasso.states.iter().map(|(s, _)| s.vals.clone()).collect();
        // Verify on both Reduced and Plain-fp-mode base (as EncModel::base uses).
        model.verify_liveness_witness(&v.names, &lasso_states, v.lasso.cycle).unwrap();
        model.with_fp_mode(FpMode::Plain).verify_liveness_witness(&v.names, &lasso_states, v.lasso.cycle).unwrap();
        // A state violating CONSTRAINT in a coarse VIEW lasso must still be rejected.
        let bad_constraint = vec![Arc::from([Value::Int(0), Value::Int(0)]), Arc::from([Value::Int(3), Value::Int(0)])];
        let err = model.verify_liveness_witness(&["Live".into()], &bad_constraint, 0).unwrap_err();
        assert!(err.contains("CONSTRAINT"), "{err}");

        // 2. BFS SYMMETRY representative switch (SymPrefixJump).
        let sym_tla = r#"---- MODULE SymPrefixJump ----
EXTENDS Naturals, TLC
CONSTANTS a, b
VARIABLES p, x
Sym == Permutations({a, b})
Init == (p = a /\ x = 0) \/ (p = b /\ x = 1)
Next == \/ (p = a /\ x = 0 /\ p' = a /\ x' = 1)
        \/ (p = b /\ x = 1 /\ p' = b /\ x' = 2)
        \/ (p = b /\ x = 2 /\ p' = a /\ x' = 0)
Spec == Init /\ [][Next]_<<p, x>> /\ WF_<<p, x>>(Next)
Live == <>(x = 3)
====
"#;
        let sym_cfg = "CONSTANTS a = a b = b\nSPECIFICATION Spec\nPROPERTY Live\nSYMMETRY Sym\n";
        let sym_model = load_model("SymPrefixJump", sym_tla, sym_cfg);
        let LiveResult::Violated(sv) =
            check(&sym_model, &sym_model.liveness_input(), &sym_model, 1, usize::MAX, None, RssGuard::new(usize::MAX, 0), None)
        else {
            panic!("expected SymPrefixJump liveness violation");
        };
        let sym_states: Vec<Arc<[Value]>> = sv.lasso.states.iter().map(|(s, _)| s.vals.clone()).collect();
        sym_model.verify_liveness_witness(&sv.names, &sym_states, sv.lasso.cycle).unwrap();

        // 3. Simulation check_trace with VIEW collapsing consecutive same-VIEW states (ViewSimCollapse).
        let sim_tla = r#"---- MODULE ViewSimCollapse ----
EXTENDS Naturals
VARIABLES x, y
V == x
Init == x = 0 /\ y = 0
Next == \/ (x = 0 /\ y = 0 /\ x' = 1 /\ y' = 0)
        \/ (x = 1 /\ y = 0 /\ x' = 1 /\ y' = 1)
        \/ (x = 1 /\ y = 1 /\ x' = 2 /\ y' = 1)
        \/ (x = 2 /\ y = 1 /\ x' = 0 /\ y' = 0)
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Live == <>(x = 3)
====
"#;
        let sim_cfg = "SPECIFICATION Spec\nPROPERTY Live\nVIEW V\n";
        let sim_model = load_model("ViewSimCollapse", sim_tla, sim_cfg);
        let mk =
            |x: i64, y: i64, lvl: u32| -> State { sim_model.make_state(&[Some(Value::Int(x)), Some(Value::Int(y))], lvl, "sim").unwrap() };
        let trace =
            vec![(mk(0, 0, 1), None), (mk(1, 0, 2), Some(0)), (mk(1, 1, 3), Some(0)), (mk(2, 1, 4), Some(0)), (mk(0, 0, 5), Some(0))];
        let mut succs = Vec::new();
        for (s, _) in &trace {
            let mut out = Vec::new();
            sim_model
                .successors(s, &mut |t, a| {
                    out.push((t, a));
                    true
                })
                .unwrap();
            succs.push(out);
        }
        let LiveResult::Violated(tv) =
            check_trace(&sim_model, &sim_model.liveness_input(), &sim_model, &trace, &succs, &|a, b| a.vals == b.vals)
        else {
            panic!("expected ViewSimCollapse liveness violation");
        };
        let sim_states: Vec<Arc<[Value]>> = tv.lasso.states.iter().map(|(s, _)| s.vals.clone()).collect();
        sim_model.verify_liveness_witness(&tv.names, &sim_states, tv.lasso.cycle).unwrap();
    }

    #[test]
    fn coarse_view_safety_step_uses_reduced_fp_on_plain_fp_mode_base() {
        let tla = r#"---- MODULE ViewSafeWitness ----
EXTENDS Naturals
VARIABLES x, y
V == x
Init == x = 0 /\ y = 0
Next == (x = 0 /\ x' = 1 /\ y' = 1) \/ (x = 1 /\ x' = 2 /\ y' = 2)
Inv == x < 2
====
"#;
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n";
        // Compiled `EncModel::base` uses `FpMode::Plain`; coarse VIEW step matching must still use `VIEW`.
        let model = load_model("ViewSafeWitness", tla, cfg).with_fp_mode(FpMode::Plain);
        let st = |x: i64, y: i64| -> Arc<[Value]> { Arc::from([Value::Int(x), Value::Int(y)]) };
        // (0, 0) -> (1, 99) matches modulo VIEW (x = 1), then (1, 99) -> (2, 2) violates Inv.
        model
            .verify_safety_witness(SafetyWitnessKind::Invariant { name: "Inv", in_init: false }, &[st(0, 0), st(1, 99), st(2, 2)])
            .unwrap();
        // Different VIEW (x = 2 vs x = 1) must still be rejected.
        let err =
            model.verify_safety_witness(SafetyWitnessKind::Invariant { name: "Inv", in_init: false }, &[st(0, 0), st(2, 1)]).unwrap_err();
        assert!(err.contains("not a valid Next transition"), "{err}");
    }

    #[test]
    fn liveness_witness_handles_tlcget_level_and_unreifiable_volatile_atoms() {
        use tlx_runtime::liveness::{check, LiveResult};
        use tlx_runtime::mem::RssGuard;

        // 1. TLCGet("level") in temporal property: x=1 and x=2 are both discovered at BFS level 2,
        // so Live == <>(TLCGet("level") = 3) is violated even though x=2 sits at lasso position 3.
        let lvl_tla = r#"---- MODULE LevelPropLive ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' \in {1, 2}) \/ (x = 1 /\ x' = 2) \/ (x = 2 /\ x' = 1)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == <>(TLCGet("level") = 3)
====
"#;
        let lvl_cfg = "SPECIFICATION Spec\nPROPERTY Live\n";
        let lvl_model = load_model("LevelPropLive", lvl_tla, lvl_cfg);
        let opts = tlx_runtime::Options { workers: 1, ..Default::default() };
        let r = tlx_runtime::explore(&lvl_model, &opts);
        let LiveResult::Violated(v) =
            check(&lvl_model, &lvl_model.liveness_input(), &lvl_model, 1, usize::MAX, r.live_graph, RssGuard::new(usize::MAX, 0), None)
        else {
            panic!("expected LevelPropLive liveness violation");
        };
        let lasso_states: Vec<Arc<[Value]>> = v.lasso.states.iter().map(|(s, _)| s.vals.clone()).collect();
        lvl_model.verify_liveness_witness(&v.names, &lasso_states, v.lasso.cycle).unwrap();
        // Illegal Next transition and unnamed violation are still rejected on LevelPropLive.
        let err = lvl_model.verify_liveness_witness(&["Live".into()], &[s1(0), s1(1), s1(0)], 1).unwrap_err();
        assert!(err.contains("not a valid Next transition"), "{err}");
        let err = lvl_model.verify_liveness_witness(&[], &lasso_states, v.lasso.cycle).unwrap_err();
        assert!(err.contains("unnamed liveness violation"), "{err}");

        // 2. Unreifiable temporal atom hiding volatile TLCGet("distinct") behind a LAMBDA parameter:
        // `reify_temporal` returns `None`, so `live_atoms_volatile` must fail closed without false panic.
        let lam_tla = r#"---- MODULE UnreifiableLive ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = 0)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Check(Op(_)) == <>(Op(x) > 100)
Live == Check(LAMBDA v : v + TLCGet("distinct"))
====
"#;
        let lam_cfg = "SPECIFICATION Spec\nPROPERTY Live\n";
        let lam_model = load_model("UnreifiableLive", lam_tla, lam_cfg);
        assert!(lam_model.live.reify_temporal(&lam_model.ip).is_none(), "expected LAMBDA atom to be unreifiable");
        assert!(lam_model.live_atoms_volatile(), "unreifiable temporal atom must fail closed as volatile");
        lam_model.verify_liveness_witness(&["Live".into()], &[s1(0), s1(1)], 0).unwrap();
        // Concrete Init/Next checks still run even when live_atoms_volatile is true.
        let err = lam_model.verify_liveness_witness(&["Live".into()], &[s1(1), s1(0)], 0).unwrap_err();
        assert!(err.contains("not an initial state"), "{err}");
    }
}

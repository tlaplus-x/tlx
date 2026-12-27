//! Per-`OrderOfSolution` interpreter replay adapter for
//! [`tlx_runtime::liveness::find_error`] (`LiveErrors`), matching TLC's
//! `LiveCheck.addInitState` and `LiveCheck.addNextState` evaluation order.

use std::sync::Arc;

use tlx_runtime::liveness::{SearchAtoms, SlotExpansion};
use tlx_runtime::ModelError;
use tlx_value::Value;

use super::{LiveSpec, STEPS};
use crate::error::EvalError;
use crate::eval::Ctx;

/// The liveness predicates evaluated by the interpreter on the variable
/// values of a state, where TLC evaluates them during its search
/// (`tlx_runtime::liveness::find_error`).
pub struct InterpSearchAtoms<'a, S> {
    pub base: &'a crate::model::InterpModel,
    pub values: &'a (dyn Fn(&S) -> Arc<[Value]> + Sync),
    /// The level of a state (`TLCGet("level")`).
    pub level: &'a (dyn Fn(&S) -> u32 + Sync),
}

impl<S> SearchAtoms<S> for InterpSearchAtoms<'_, S> {
    fn slot_count(&self) -> Result<usize, ModelError> {
        self.base.live.solution_checks().map(|s| s.solutions.len()).map_err(|e| self.base.error(EvalError::new(e.to_string())))
    }

    fn init_slot(&self, slot: usize, s: &S, need_bits: bool) -> Result<Vec<u64>, ModelError> {
        let (live, ip) = (&self.base.live, &self.base.ip);
        let sol = &live.solution_checks().map_err(|e| self.base.error(EvalError::new(e.to_string())))?.solutions[slot];
        if sol.init_tableau.is_empty() {
            return Ok(Vec::new());
        }
        let vs = (self.values)(s);
        let cx = Ctx::state(&vs, (self.level)(s));
        let mut memo = tlx_live::AtomMemo::new(live.state_atoms.len());
        LiveSpec::eval_trie_into(&sol.init_tableau, &mut memo, &mut |i| {
            live.eval_state_atom_ctx(ip, i, &cx).map_err(|e| self.base.error(e))
        })?;
        Ok(if need_bits { memo.to_bits(live.state_atoms.len()) } else { Vec::new() })
    }

    fn expand_slot(&self, slot: usize, s: &S, succ: &[S], need_bits: bool) -> Result<SlotExpansion, ModelError> {
        let (live, ip) = (&self.base.live, &self.base.ip);
        let sched = live.solution_checks().map_err(|e| self.base.error(EvalError::new(e.to_string())))?;
        let sol = &sched.solutions[slot];
        let (vs, ls) = ((self.values)(s), (self.level)(s));
        let vts: Vec<_> = succ.iter().map(|t| ((self.values)(t), (self.level)(t))).collect();
        let n_states = live.state_atoms.len();
        let n_actions = live.action_atoms.len();
        let mut state_memo = tlx_live::AtomMemo::new(n_states);
        let cx = Ctx::state(&vs, ls);
        let bypass = ip.bypass_fast_paths();

        // 1. `check_action` on `(s, t)` for `t` in `[succ..., s]` (stuttering step LAST):
        //    shared fairness prefix first, then slot-specific checks.
        let mut step_bits = Vec::with_capacity(if need_bits { vts.len() + 1 } else { 0 });
        if !sched.fair_action.is_empty() || !sol.check_action.is_empty() {
            STEPS.with(|steps| -> Result<(), ModelError> {
                if !bypass {
                    steps.borrow_mut().from(live, ip, &vs, ls);
                }
                for vt in vts.iter().map(|(v, _)| v).chain(std::iter::once(&vs)) {
                    let th = std::cell::OnceCell::new();
                    let mut t1: Option<Vec<Option<Value>>> = None;
                    let mut action_memo = tlx_live::AtomMemo::new(n_actions);
                    for expr in sched.fair_action.iter().chain(&sol.check_action) {
                        LiveSpec::eval_check_expr_into(
                            expr,
                            &mut state_memo,
                            &mut action_memo,
                            &mut |i| live.eval_state_with_steps(ip, steps, i, &vs, ls, &cx).map_err(|e| self.base.error(e)),
                            &mut |i| {
                                live.eval_step_action_atom(ip, steps, i, &vs, vt, ls, bypass, &th, &mut t1).map_err(|e| self.base.error(e))
                            },
                        )?;
                    }
                    if need_bits {
                        step_bits.push(action_memo.to_bits(n_actions));
                    }
                }
                Ok(())
            })?;
        } else if need_bits {
            step_bits.resize_with(vts.len() + 1, Vec::new);
        }

        // 2. `check_state` on `s`: shared fairness prefix first, then slot-specific checks.
        if !sched.fair_state.is_empty() || !sol.check_state.is_empty() {
            let mut no_action = tlx_live::AtomMemo::default();
            for expr in sched.fair_state.iter().chain(&sol.check_state) {
                LiveSpec::eval_check_expr_into(
                    expr,
                    &mut state_memo,
                    &mut no_action,
                    &mut |i| live.eval_state_atom_ctx(ip, i, &cx).map_err(|e| self.base.error(e)),
                    &mut |_| unreachable!("action atom in check_state"),
                )?;
            }
        }
        let state_bits = if need_bits { state_memo.to_bits(n_states) } else { Vec::new() };

        // 3. `tableau` on `t` for `t` in `[succ..., s]` (stuttering step LAST).
        let mut tab_bits = Vec::with_capacity(if need_bits { vts.len() + 1 } else { 0 });
        if !sol.tableau.is_empty() {
            for (vt, lt) in vts.iter().map(|(v, l)| (v.as_ref(), *l)).chain(std::iter::once((vs.as_ref(), ls))) {
                let tcx = Ctx::state(vt, lt);
                let mut tab_memo = tlx_live::AtomMemo::new(n_states);
                LiveSpec::eval_trie_into(&sol.tableau, &mut tab_memo, &mut |i| {
                    live.eval_state_atom_ctx(ip, i, &tcx).map_err(|e| self.base.error(e))
                })?;
                if need_bits {
                    tab_bits.push(tab_memo.to_bits(n_states));
                }
            }
        } else if need_bits {
            tab_bits.resize_with(vts.len() + 1, Vec::new);
        }

        Ok(SlotExpansion { state_bits, step_bits, tab_bits })
    }

    fn eval_state_atom(&self, s: &S, atom: u32) -> Result<bool, ModelError> {
        let vs = (self.values)(s);
        self.base.live.eval_lasso_state_atom(&self.base.ip, atom as usize, &vs, (self.level)(s)).map_err(|e| self.base.error(e))
    }

    fn eval_action_atom(&self, s: &S, t: &S, atom: u32) -> Result<bool, ModelError> {
        let (vs, vt) = ((self.values)(s), (self.values)(t));
        self.base.live.eval_lasso_action_atom(&self.base.ip, atom as usize, &vs, &vt, (self.level)(s)).map_err(|e| self.base.error(e))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Interp;
    use crate::model::{InterpModel, State};

    fn load_model(name: &str, body: &str, cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::new(name);
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let cfg = tlx_front::cfg::parse_cfg(cfg).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        InterpModel::new(ip).unwrap()
    }

    #[test]
    fn interp_search_atoms_evaluates_check_action_then_check_state_then_tableau_with_stutter_last() {
        let body = "EXTENDS Integers, Sequences\n\
            VARIABLE x\n\
            Init == x = 0\n\
            Next == x < 2 /\\ x' = x + 1\n\
            Spec == Init /\\ [][Next]_x\n\
            PropActAdmittedFirst == ~((x = 1 => (<<>>[x] = 1)) /\\ []<>(<<1>>[x + 2] = 1) /\\ <>[][(x' = 1 /\\ (1 \\div (x' - 1) = 0)) \\/ (x' = 0 /\\ Head(SubSeq(<<>>, 1, x')) = 0)]_x)\n\
            PropActStutterBeforeState == ~((x = 1 => (<<>>[x] = 1)) /\\ []<>(<<1>>[x + 2] = 1) /\\ <>[][x' = 0 /\\ Head(SubSeq(<<>>, 1, x')) = 0]_x)\n\
            PropStateVsTab == ~((x = 1 => (<<>>[x] = 1)) /\\ []<>(<<1>>[x + 2] = 1) /\\ []<><<x' # x>>_x)\n\
            PropTabOnly == ~((x = 1 => (<<>>[x] = 1)) /\\ []<>(x = 0) /\\ []<><<x' # x>>_x)\n";
        let s0 = State::new(Arc::from([Value::Int(0)]), 1, 0);
        let s1 = State::new(Arc::from([Value::Int(1)]), 2, 1);

        // 1. Non-stuttering check_action error wins over stuttering check_action, check_state, and tableau.
        let m1 = load_model("sa-order-1", body, "SPECIFICATION Spec\nPROPERTY PropActAdmittedFirst\n");
        let a1 = InterpSearchAtoms { base: &m1, values: &|s: &State| s.vals.clone(), level: &|s: &State| s.level };
        assert_eq!(a1.slot_count().unwrap(), 1);
        a1.init_slot(0, &s0, false).unwrap();
        let err1 = a1.expand_slot(0, &s0, std::slice::from_ref(&s1), false).unwrap_err();
        assert!(err1.message.contains("\\div is 0"), "expected non-stutter check_action error first, got: {err1}");

        // 2. When non-stuttering check_action succeeds, stuttering check_action wins over check_state and tableau.
        let m1b = load_model("sa-order-1b", body, "SPECIFICATION Spec\nPROPERTY PropActStutterBeforeState\n");
        let a1b = InterpSearchAtoms { base: &m1b, values: &|s: &State| s.vals.clone(), level: &|s: &State| s.level };
        let err1b = a1b.expand_slot(0, &s0, std::slice::from_ref(&s1), false).unwrap_err();
        assert!(err1b.message.contains("Head"), "expected stuttering check_action error before check_state, got: {err1b}");

        // 3. When check_action succeeds, check_state error wins over tableau.
        let m2 = load_model("sa-order-2", body, "SPECIFICATION Spec\nPROPERTY PropStateVsTab\n");
        let a2 = InterpSearchAtoms { base: &m2, values: &|s: &State| s.vals.clone(), level: &|s: &State| s.level };
        let err2 = a2.expand_slot(0, &s0, std::slice::from_ref(&s1), false).unwrap_err();
        assert!(err2.message.contains("index 2 of tuple"), "expected check_state error before tableau, got: {err2}");

        // 4. When check_action and check_state succeed, tableau error on admitted successor fires.
        let m3 = load_model("sa-order-3", body, "SPECIFICATION Spec\nPROPERTY PropTabOnly\n");
        let a3 = InterpSearchAtoms { base: &m3, values: &|s: &State| s.vals.clone(), level: &|s: &State| s.level };
        let err3 = a3.expand_slot(0, &s0, std::slice::from_ref(&s1), false).unwrap_err();
        assert!(err3.message.contains("index 1 of tuple"), "expected tableau error last, got: {err3}");
    }
}

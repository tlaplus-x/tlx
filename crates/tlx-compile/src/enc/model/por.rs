//! Compiled-tier zero-allocation POR guard evaluation and stubborn-set action
//! selection directly over encoded state words and `ValueStore` handles
//! (`EncModel` `TransitionPor`), sharing lowered guard atoms and closure logic
//! with `InterpModel` (`EvalPorPlan`) and cross-checking per-state under
//! `TLX_PARANOID=1`.

use tlx_runtime::{Model, ModelError, PorSelection, TransitionPor};

use super::{fp_paranoid, EState, EncModel};

impl TransitionPor<EState> for EncModel {
    fn select_actions(&self, s: &EState) -> Result<PorSelection, ModelError> {
        self.check_state_model(s);
        let res = match self.base.eval_por_plan() {
            Some(plan) => Ok(plan.select_actions_with(|var, path, pred| self.layout.eval_var_guard(var, &s.words, path, pred))),
            None => Err(ModelError::new("no stubborn-POR plan installed")),
        };
        if self.paranoid {
            let decoded = self.decode(s);
            let expected = self.base.eval_por_select(&decoded.vals);
            match (&res, &expected) {
                (Ok(got), Ok(want)) if got == want => {}
                (Err(_), Err(_)) => {}
                _ => fp_paranoid::mismatch(format_args!(
                    "stubborn-por select_actions mismatch: compiled={res:?}, interp={expected:?} on state:\n{}",
                    self.base.render(&decoded)
                )),
            }
        }
        res
    }

    fn independent_with(&self, action: u32) -> u64 {
        self.base.eval_por_plan().map_or(0, |p| p.independent_with(action))
    }

    fn sleep_set_coarse_safe(&self) -> bool {
        self.base.eval_por_plan().is_some_and(|p| p.sleep_coarse_safe())
    }
}

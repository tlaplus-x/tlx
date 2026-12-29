//! Compiled-tier zero-allocation progress-measure evaluation directly over
//! encoded state words and `ValueStore` handles (`EncModel` `ProgressMeasure`),
//! sharing lowered term/query dispatch with `InterpModel` (`EvalProgressPlan`)
//! and cross-checking per-state under `TLX_PARANOID=1`.

use tlx_runtime::{Model, ModelError, ProgressMeasure};

use super::{fp_paranoid, EState, EncModel};

impl ProgressMeasure<EState> for EncModel {
    fn progress(&self, s: &EState) -> Result<u32, ModelError> {
        self.check_state_model(s);
        let res = match self.base.eval_progress_plan() {
            Some(plan) => plan.eval_with(|var, query| self.layout.eval_var_progress(var, &s.words, query).map_err(ModelError::new)),
            None => Err(ModelError::new("no sweep-line progress measure installed")),
        };
        if self.paranoid {
            let decoded = self.decode(s);
            let expected = self.base.eval_progress(&decoded.vals);
            match (&res, &expected) {
                (Ok(got), Ok(want)) if got == want => {}
                (Err(_), Err(_)) => {}
                _ => fp_paranoid::mismatch(format_args!(
                    "progress_measure mismatch: compiled={res:?}, interp={expected:?} on state:\n{}",
                    self.base.render(&decoded)
                )),
            }
        }
        res
    }
}

//! Encoded liveness atoms and the runtime liveness capability.

use std::cell::OnceCell;
use std::sync::Arc;

use tlx_eval::model::liveness::{AtomBits, AtomMemo, CheckExpr, LiveSpec, StateAtom};
use tlx_runtime::stats;
use tlx_runtime::{ErrorKind, Model, ModelError, SourceMemo};
use tlx_value::Value;

use super::{live_bits, EState, EncModel, PredAt, MISS_MSG};
use crate::settings::InjectKind;

impl EncModel {
    /// The state-atom bits of `s` for liveness checking (natively where
    /// compiled); `out` are the action-atom bits of its outgoing steps.
    pub(super) fn live_state_bits(&self, s: &EState, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        let mut memo = SourceMemo::new(self.base.live.state_atoms.len());
        self.live_state_bits_in(&mut memo, s, out)
    }

    /// Like [`Self::live_state_bits`], reusing and completing per-source-state
    /// atom verdicts cached across outgoing step checks in `memo`.
    fn live_state_bits_in(&self, memo: &mut SourceMemo, s: &EState, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        if self.inject.is_some() && !self.restartable && self.inject_now(&[InjectKind::Miss]).is_some() {
            return Err(ModelError::of_kind(ErrorKind::LayoutMiss, MISS_MSG));
        }
        let live = &self.base.live;
        let decoded = OnceCell::new();
        let (state_memo, direct) = memo.split_state();
        let bypass = self.paranoid || self.base.ip.is_paranoid();
        live.eval_state_checks_into(state_memo, &mut |k| match &live.state_atoms[k] {
            StateAtom::EnabledVia(t, _) if bypass || SourceMemo::bit_set(direct, *t as usize) => self.live_tableau_atom(s, k, &decoded),
            StateAtom::EnabledVia(t, _) => Ok(out.iter().any(|b| b[*t as usize / 64] >> (t % 64) & 1 == 1)),
            StateAtom::Pred(_) => self.live_state_atom(s, k, &decoded),
        })?;
        Ok(state_memo.to_bits(live.state_atoms.len()))
    }

    /// State atom `k` (a predicate, not `EnabledVia`) on `s`, natively where
    /// compiled (`decoded`: the values of `s`, once decoded).
    fn live_state_atom(&self, s: &EState, k: usize, decoded: &OnceCell<Arc<[Value]>>) -> Result<bool, ModelError> {
        let live = &self.base.live;
        let idx = self.live_state[k].expect("compiled state atom");
        let span = stats::span();
        let (holds, path) = self.predicate(
            PredAt { idx, s, t: None, level: s.level, inject: false },
            || None,
            || live.eval_state_atom(&self.base.ip, k, decoded.get_or_init(|| self.values(s)), s.level).map_err(|e| self.base.error(e)),
            |_| format!("liveness state atom {k} on state\n{}", self.render(s)),
        )?;
        span.invariant(idx, path);
        Ok(holds)
    }

    /// State atom `k` for tableau consistency and `check_action` guards on `s`:
    /// compiled predicate when available, direct interpreter evaluation for
    /// `EnabledVia`.
    fn live_tableau_atom(&self, s: &EState, k: usize, decoded: &OnceCell<Arc<[Value]>>) -> Result<bool, ModelError> {
        let live = &self.base.live;
        match &live.state_atoms[k] {
            StateAtom::Pred(_) => self.live_state_atom(s, k, decoded),
            StateAtom::EnabledVia(..) => {
                let v = decoded.get_or_init(|| self.values(s));
                live.eval_state_atom(&self.base.ip, k, v, s.level).map_err(|e| self.base.error(e))
            }
        }
    }

    /// The bits of the tableau state atoms reached on `s` via check-trie
    /// short-circuiting (`AtomBits::tableau_bits`; unreached and non-tableau
    /// atoms remain 0).
    fn live_tableau_bits(&self, s: &EState) -> Result<Vec<u64>, ModelError> {
        let decoded = OnceCell::new();
        self.base.live.eval_tableau_bits_with(|k| self.live_tableau_atom(s, k, &decoded))
    }

    /// Evaluate the initial-node tableau check trie (`tableau_initial_checks`)
    /// on `s` (`AtomBits::init_tableau`).
    fn live_init_tableau(&self, s: &EState) -> Result<(), ModelError> {
        let decoded = OnceCell::new();
        self.base.live.eval_initial_tableau_with(
            |k| self.live_tableau_atom(s, k, &decoded),
            |e| self.base.error(tlx_eval::EvalError::new(e.to_string())),
        )
    }

    /// Evaluate the tableaux' ordered state-predicate check trie on `s`
    /// (`AtomBits::tableau`).
    fn live_tableau(&self, s: &EState) -> Result<(), ModelError> {
        let decoded = OnceCell::new();
        self.base.live.eval_tableau_with(|k| self.live_tableau_atom(s, k, &decoded))
    }

    /// Evaluate a single action atom `k` on step `s -> t` (honoring `mask` and
    /// subscript-totality checks).
    fn live_action_atom(
        &self,
        s: &EState,
        t: &EState,
        k: usize,
        mask: Option<&[u64]>,
        escaped: bool,
        decoded: &OnceCell<(Arc<[Value]>, Arc<[Value]>)>,
    ) -> Result<bool, ModelError> {
        let live = &self.base.live;
        let values = || decoded.get_or_init(|| (self.cached_values(&s.words, true), self.values(t)));
        if mask.is_some_and(|m| m[k / 64] >> (k % 64) & 1 == 0) {
            if escaped || !self.live_action_sub_total[k] {
                let (vs, vt) = values();
                live.check_masked_action_sub(&self.base.ip, k, vs, vt, s.level).map_err(|e| self.base.error(e))?;
            } else if self.paranoid {
                let (vs, vt) = values();
                if let Err(e) = live.check_masked_action_sub(&self.base.ip, k, vs, vt, s.level) {
                    panic!(
                        "paranoid: total-marked liveness action atom {k} subscript failed on step\n{}\n->\n{}\nerror: {e}",
                        self.render(s),
                        self.render(t)
                    );
                }
            }
            return Ok(false);
        }
        let span = stats::span();
        let (holds, path) = self.predicate(
            PredAt { idx: self.live_action + k, s, t: Some(t), level: s.level, inject: false },
            || {
                let (vs, vt) = live.next_steps.get(k).is_some_and(|&b| b).then(values)?;
                live.step_atom(&self.base.ip, k, vs, vt, s.level)
            },
            || {
                let (vs, vt) = values();
                live.eval_action_atom(&self.base.ip, k, vs, vt, s.level).map_err(|e| self.base.error(e))
            },
            |note| format!("liveness action atom {k}{note} on step\n{}\n->\n{}", self.render(s), self.render(t)),
        )?;
        span.aprop(self.live_action + k, path);
        Ok(holds)
    }

    /// Evaluate the action atom `act` of a standalone weak-fairness
    /// `EnabledVia` pair on the zero-overhead compiled fast path, consulting
    /// `ENABLED` on `s` only if `act` raises a non-control evaluation error.
    /// Returns `Ok(None)` when an evaluation error was suppressed because
    /// `ENABLED` is false (so the caller leaves `action_memo[act]` unset for
    /// any subsequent unguarded expression sharing `act`).
    #[allow(clippy::too_many_arguments, reason = "threads per-step decode caches into fast-path WF evaluation")]
    fn eval_standalone_wf_fast(
        &self,
        state_memo: &mut AtomMemo,
        s: &EState,
        t: &EState,
        en: usize,
        act: usize,
        mask: Option<&[u64]>,
        escaped: bool,
        decoded_s: &OnceCell<Arc<[Value]>>,
        decoded_st: &OnceCell<(Arc<[Value]>, Arc<[Value]>)>,
    ) -> Result<Option<bool>, ModelError> {
        match self.live_action_atom(s, t, act, mask, escaped, decoded_st) {
            Ok(b) => Ok(Some(b)),
            Err(e) if e.is_store_full() || e.is_layout_miss() => Err(e),
            Err(e) => {
                let enabled = match state_memo.get(en) {
                    Some(b) => b,
                    None => {
                        let b = self.live_tableau_atom(s, en, decoded_s)?;
                        state_memo.set(en, b);
                        b
                    }
                };
                if enabled {
                    Err(e)
                } else {
                    Ok(None)
                }
            }
        }
    }

    /// Whether `live.check_action` matches `0..n_act` in order where every entry
    /// is either an unconditional action literal or a fast-path standalone
    /// `EnabledVia` weak-fairness pair (`!escaped && live_action_sub_total[k] &&
    /// !has_effects && state_memo.get(en) != Some(false)`).
    fn fast_ordered_action_plan(&self, state_memo: &AtomMemo, escaped: bool, has_effects: bool) -> bool {
        let live = &self.base.live;
        if live.check_action.len() != live.action_atoms.len() {
            return false;
        }
        live.check_action.iter().enumerate().all(|(k, expr)| match expr {
            &CheckExpr::Action(a) => a as usize == k,
            CheckExpr::Not(inner) => matches!(&**inner, &CheckExpr::Action(a) if a as usize == k),
            _ => match live.standalone_wf_enabled_via(expr) {
                Some((en, act)) => {
                    act == k && !escaped && self.live_action_sub_total[act] && !has_effects && state_memo.get(en) != Some(false)
                }
                None => false,
            },
        })
    }

    /// The action-atom bits of the step `s -> t` for liveness checking;
    /// with `mask`, only those of the atoms in it (the others 0).
    pub(super) fn live_action_bits(&self, s: &EState, t: &EState, mask: Option<&[u64]>) -> Result<Vec<u64>, ModelError> {
        let mut memo = AtomMemo::new(self.base.live.state_atoms.len());
        self.live_action_bits_in(&mut memo, s, t, mask)
    }

    /// Like [`Self::live_action_bits`], caching source-state atom verdicts of
    /// `s` across outgoing steps in `state_memo`.
    fn live_action_bits_in(&self, state_memo: &mut AtomMemo, s: &EState, t: &EState, mask: Option<&[u64]>) -> Result<Vec<u64>, ModelError> {
        let live = &self.base.live;
        let n_act = live.action_atoms.len();
        if n_act == 0 && live.check_action.is_empty() {
            return Ok(Vec::new());
        }
        let decoded_s = OnceCell::new();
        let decoded_st = OnceCell::new();
        let escaped = self.escaped(s) || self.escaped(t);
        let has_effects = self.has_effects();
        let paranoid = self.paranoid || self.base.ip.is_paranoid();
        if !paranoid && self.fast_ordered_action_plan(state_memo, escaped, has_effects) {
            return live_bits(n_act, |k| {
                if let Some((en, act)) = live.standalone_wf_enabled_via(&live.check_action[k]) {
                    self.eval_standalone_wf_fast(state_memo, s, t, en, act, mask, escaped, &decoded_s, &decoded_st)
                        .map(|b| b.unwrap_or(false))
                } else {
                    self.live_action_atom(s, t, k, mask, escaped, &decoded_st)
                }
            });
        }
        state_memo.ensure(live.state_atoms.len());
        let mut action_memo = AtomMemo::new(n_act);
        for expr in &live.check_action {
            if let Some((en, act)) = live.standalone_wf_enabled_via(expr) {
                if !paranoid && !escaped && self.live_action_sub_total[act] && !has_effects {
                    if state_memo.get(en) != Some(false) && action_memo.get(act).is_none() {
                        if let Some(holds) =
                            self.eval_standalone_wf_fast(state_memo, s, t, en, act, mask, escaped, &decoded_s, &decoded_st)?
                        {
                            action_memo.set(act, holds);
                        }
                    }
                    continue;
                }
            }
            LiveSpec::eval_check_expr_into(
                expr,
                state_memo,
                &mut action_memo,
                &mut |k| self.live_tableau_atom(s, k, &decoded_s),
                &mut |k| self.live_action_atom(s, t, k, mask, escaped, &decoded_st),
            )?;
        }
        Ok(action_memo.to_bits(n_act))
    }
    /// `ENABLED`-required (`StateAtom::EnabledVia`) action-atom bits on a
    /// constraint-rejected step `s -> t`, skipping non-`ENABLED`, already-
    /// cached/deferred, and mask-excluded atoms and deferring speculative
    /// non-control errors to direct source-order `ENABLED` evaluation in `state_in`.
    fn live_rejected_action_bits(
        &self,
        memo: &mut SourceMemo,
        s: &EState,
        t: &EState,
        mask: Option<&[u64]>,
    ) -> Result<Vec<u64>, ModelError> {
        let live = &self.base.live;
        if !live.has_enabled_via() {
            return Ok(vec![0u64; live.action_atoms.len().div_ceil(64)]);
        }
        let decoded_st = OnceCell::new();
        let escaped = self.escaped(s) || self.escaped(t);
        live.eval_rejected_action_bits_with(
            memo,
            |k| {
                if mask.is_some_and(|m| m[k / 64] >> (k % 64) & 1 == 0) {
                    return Ok(false);
                }
                self.live_action_atom(s, t, k, None, escaped, &decoded_st)
            },
            |e| e.is_store_full() || e.is_layout_miss(),
        )
    }
}

impl AtomBits<EState> for EncModel {
    fn live_input(&self) -> Option<tlx_runtime::liveness::LiveInput<'_>> {
        self.base.live_input()
    }

    fn state(&self, s: &EState, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        self.check_state_model(s);
        self.live_state_bits(s, out)
    }
    fn state_in(&self, memo: &mut SourceMemo, s: &EState, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        self.check_state_model(s);
        self.live_state_bits_in(memo, s, out)
    }
    fn action(&self, s: &EState, t: &EState) -> Result<Vec<u64>, ModelError> {
        self.check_state_model(s);
        self.check_state_model(t);
        self.live_action_bits(s, t, None)
    }
    fn action_in(&self, memo: &mut SourceMemo, s: &EState, t: &EState, mask: Option<&[u64]>) -> Result<Vec<u64>, ModelError> {
        self.check_state_model(s);
        self.check_state_model(t);
        self.live_action_bits_in(&mut memo.state, s, t, mask)
    }
    fn rejected_action_in(&self, memo: &mut SourceMemo, s: &EState, t: &EState, mask: Option<&[u64]>) -> Result<Vec<u64>, ModelError> {
        self.check_state_model(s);
        self.check_state_model(t);
        self.live_rejected_action_bits(memo, s, t, mask)
    }
    fn action_masks(&self) -> Option<&tlx_runtime::ActionMasks> {
        self.base.live.action_masks.as_ref()
    }
    fn action_only(&self, s: &EState, t: &EState, mask: &[u64]) -> Result<Vec<u64>, ModelError> {
        self.check_state_model(s);
        self.check_state_model(t);
        self.live_action_bits(s, t, Some(mask))
    }
    fn init_tableau(&self, t: &EState) -> Result<(), ModelError> {
        self.check_state_model(t);
        self.live_init_tableau(t)
    }
    fn tableau(&self, t: &EState) -> Result<(), ModelError> {
        self.check_state_model(t);
        self.live_tableau(t)
    }
    fn tableau_bits(&self, t: &EState) -> Result<Vec<u64>, ModelError> {
        self.check_state_model(t);
        self.live_tableau_bits(t)
    }
    fn has_action_atoms(&self) -> bool {
        !self.base.live.action_atoms.is_empty()
    }
    fn has_rejected_action_atoms(&self) -> bool {
        self.base.live.has_enabled_via()
    }
    fn has_effects(&self) -> bool {
        self.base.has_effects()
    }
    fn stage_state(&self, t: &EState) -> Option<Box<dyn std::any::Any + Send + Sync>> {
        self.check_state_model(t);
        self.value_store().is_some().then(|| Box::new(self.values(t)) as Box<dyn std::any::Any + Send + Sync>)
    }
    fn action_staged(&self, s: &EState, staged: &(dyn std::any::Any + Send + Sync)) -> Result<Vec<u64>, ModelError> {
        let mut memo = SourceMemo::new(self.base.live.state_atoms.len());
        self.action_staged_in(&mut memo, s, staged, None)
    }
    fn action_staged_in(
        &self,
        memo: &mut SourceMemo,
        s: &EState,
        staged: &(dyn std::any::Any + Send + Sync),
        mask: Option<&[u64]>,
    ) -> Result<Vec<u64>, ModelError> {
        self.check_state_model(s);
        let live = &self.base.live;
        if !live.has_enabled_via() {
            return Ok(vec![0u64; live.action_atoms.len().div_ceil(64)]);
        }
        let vt = staged.downcast_ref::<Arc<[Value]>>().expect("staged EncModel state");
        let decoded_s = OnceCell::new();
        live.eval_rejected_action_bits_with(
            memo,
            |k| {
                if mask.is_some_and(|m| m[k / 64] >> (k % 64) & 1 == 0) {
                    return Ok(false);
                }
                let vs = decoded_s.get_or_init(|| self.cached_values(&s.words, true));
                if !self.paranoid && live.next_steps.get(k).is_some_and(|&b| b) {
                    if let Some(holds) = live.step_atom(&self.base.ip, k, vs, vt, s.level) {
                        return Ok(holds);
                    }
                }
                live.eval_action_atom(&self.base.ip, k, vs, vt, s.level).map_err(|e| self.base.error(e))
            },
            |e| e.is_store_full() || e.is_layout_miss(),
        )
    }
}

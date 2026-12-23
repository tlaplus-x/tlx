//! Encoded-model checks and paranoid equivalence with the interpreter.

use std::cell::OnceCell;
use std::ops::Range;

use tlx_eval::EvalError;
use tlx_native::native::InvAllResult;
use tlx_runtime::stats;
use tlx_runtime::{Model, ModelError};
use tlx_value::Value;

use super::fp_paranoid::{compare_states, mismatch, state_list};
use super::{EState, EncModel, PredAt, StateBatch};

/// Outcome of attempting the fused `tlx_inv_all` fast path over
/// `start..self.pure_native_inv_prefix`.
enum FusedInvStep {
    ContinueAt(usize),
    Violated(usize),
    StoreFullAt(usize),
}

impl EncModel {
    /// Paranoid: compare the compiled successors of `s` by action `i` with
    /// the interpreter's (as multisets: TLC counts duplicates as generated).
    pub(super) fn cross_check(&self, s: &EState, i: usize, compiled: &StateBatch) -> Result<(), ModelError> {
        self.cross_check_range(s, i, compiled, 0..compiled.len())
    }

    /// Paranoid: compare `compiled[range]` against the interpreter's successors
    /// of `s` by action `i`.
    pub(super) fn cross_check_range(&self, s: &EState, i: usize, compiled: &StateBatch, range: Range<usize>) -> Result<(), ModelError> {
        let vs = self.decode_current(s);
        let mut want: Vec<Vec<Value>> = Vec::new();
        // Not `successors_of`: that also fingerprints the successors (VIEW)
        // and counts failing ones as generated, which `finish` does as well.
        // (The compiled run had the side effects.)
        let r = self.base.ip.without_effects(|| self.base.successor_values_of(&vs, i, &mut |t| want.push(t.to_vec())));
        let got: Vec<Vec<Value>> = compiled
            .iter_range(range.clone())
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            .map(|w| unsafe { self.layout.decode_state_unchecked(w) })
            .collect();
        let what = || format!("action {} on state\n{}", self.base.action_names()[i], self.base.render(&vs));
        if let Err(e) = r {
            // Compiled code must have failed (and left it to the
            // interpreter) where the interpreter reports an error.
            mismatch(format_args!(
                "{}\nthe interpreter fails ({}) but compiled code produced {} successor(s):\n{}",
                what(),
                e.message,
                got.len(),
                state_list(&self.base, &got)
            ));
        }
        self.check_store_slots_range(&what, &want, compiled, range)?;
        compare_states(&self.base, &what, want, got);
        Ok(())
    }

    /// Paranoid: verify every action `0..stop_at` emitted by `tlx_next_all`
    /// against `self.base` (exact per-action multiset + tau short-circuiting).
    pub(super) fn cross_check_fused(
        &self,
        s: &EState,
        prio: usize,
        stop_at: usize,
        completed: bool,
        compiled: &StateBatch,
    ) -> Result<(), ModelError> {
        let runs = compiled.runs();
        let mut run_idx = 0usize;
        let mut prev_end = 0usize;
        for a in 0..stop_at {
            let range = if let Some(&(act, end)) = runs.get(run_idx) {
                if act as usize == a {
                    run_idx += 1;
                    let r = prev_end..end;
                    prev_end = end;
                    r
                } else {
                    prev_end..prev_end
                }
            } else {
                prev_end..prev_end
            };
            let emitted = !range.is_empty();
            self.cross_check_range(s, a, compiled, range)?;
            if a < prio && emitted {
                if run_idx != runs.len() {
                    mismatch(format_args!(
                        "tlx_next_all emitted extra actions after prioritized action {} ({} trailing run(s))",
                        self.base.action_names()[a],
                        runs.len() - run_idx
                    ));
                }
                return Ok(());
            }
        }
        if completed && run_idx != runs.len() {
            mismatch(format_args!("tlx_next_all recorded unexpected trailing runs: {:?}", &runs[run_idx..]));
        }
        Ok(())
    }

    /// Paranoid, with value store slots: the multisets of the slots'
    /// handles of the `compiled` states and of the interpreter's `want`
    /// states (stored) must be equal. The store interns by representation,
    /// so this checks that compiled code keeps how every function was built
    /// (`Value` equality, which `compare_states` checks, ignores it).
    pub(super) fn check_store_slots(
        &self,
        what: &dyn Fn() -> String,
        want: &[Vec<Value>],
        compiled: &StateBatch,
    ) -> Result<(), ModelError> {
        self.check_store_slots_range(what, want, compiled, 0..compiled.len())
    }

    fn check_store_slots_range(
        &self,
        what: &dyn Fn() -> String,
        want: &[Vec<Value>],
        compiled: &StateBatch,
        range: Range<usize>,
    ) -> Result<(), ModelError> {
        let Some(sem) = &self.sem else { return Ok(()) };
        let Some(store) = &sem.store else { return Ok(()) };
        let refs: Vec<usize> = (0..self.layout.vars.len()).filter(|&i| sem.ref_vars[i]).collect();
        if refs.is_empty() || want.len() != range.len() {
            return Ok(());
        }
        let mut got: Vec<Vec<u64>> = compiled
            .iter_range(range)
            .map(|w| refs.iter().map(|&i| w[self.layout.var_word_range(i).expect("Shape::Ref is word-aligned").start]).collect())
            .collect();
        let mut exp: Vec<Vec<u64>> = Vec::with_capacity(want.len());
        for s in want {
            let mut row = Vec::with_capacity(refs.len());
            for &i in &refs {
                match store.freeze(&s[i]) {
                    Ok(h) => row.push(h),
                    Err(tlx_layout::store::StoreError::Full) => return Err(self.store_full_error()),
                    Err(_) => row.push(u64::MAX),
                }
            }
            exp.push(row);
        }
        got.sort_unstable();
        exp.sort_unstable();
        if got != exp {
            let show = |hs: &[Vec<u64>]| {
                hs.iter()
                    .map(|h| h.iter().map(|x| format!("{:?}", store.try_thaw(*x))).collect::<Vec<_>>().join(", "))
                    .collect::<Vec<_>>()
                    .join("\n  ")
            };
            mismatch(format_args!(
                "{}\nvalue store slots differ in representation:\ninterpreter:\n  {}\ncompiled:\n  {}",
                what(),
                show(&exp),
                show(&got)
            ));
        }
        Ok(())
    }

    /// Paranoid: compare the compiled initial states with the
    /// interpreter's.
    pub(super) fn cross_check_init(&self, compiled: &StateBatch) -> Result<(), ModelError> {
        let mut want: Vec<Vec<Value>> = Vec::new();
        // The values only (not `init_states_until`: that also fingerprints
        // the states, and a VIEW may fail on them, which `finish` reports).
        // (The compiled run had the side effects.)
        let r = self.base.ip.without_effects(|| {
            self.base.ip.init_states(self.base.init_expr(), &mut |s1| {
                let vals = s1.iter().map(|v| -> Result<Value, EvalError> {
                    Ok(v.as_ref().ok_or_else(|| EvalError::new("an initial state is not completely specified"))?.normalize()?)
                });
                want.push(vals.collect::<Result<_, _>>()?);
                Ok(true)
            })
        });
        let got: Vec<Vec<Value>> = compiled
            .iter()
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            .map(|w| unsafe { self.layout.decode_state_unchecked(w) })
            .collect();
        if let Err(e) = r {
            mismatch(format_args!("Init: the interpreter fails ({}) but compiled code produced {} initial state(s)", e.message, got.len()));
        }
        self.check_store_slots(&|| "Init".to_string(), &want, compiled)?;
        compare_states(&self.base, &|| "Init".to_string(), want, got);
        Ok(())
    }

    /// Attempt the fused `tlx_inv_all` fast path over `start..self.pure_native_inv_prefix`,
    /// cross-checking every evaluated invariant against `self.base` under `TLX_PARANOID=1`.
    fn try_fused_invariants(
        &self,
        s: &EState,
        start: usize,
        decoded: &OnceCell<tlx_eval::model::State>,
    ) -> Result<FusedInvStep, ModelError> {
        let has_store = self.value_store().is_some();
        if start >= self.pure_native_inv_prefix
            || self.escaped(s)
            || stats::on()
            || self.inject.is_some()
            || (has_store && Self::transient_fallback())
        {
            return Ok(FusedInvStep::ContinueAt(start));
        }
        let Some(lib) = self.native_lib(|_| true).filter(|l| l.has_inv_all()) else {
            return Ok(FusedInvStep::ContinueAt(start));
        };
        if has_store {
            tlx_layout::store::clear_full_hit();
        }
        let check_inv = |i: usize, verdict: bool| {
            self.check_verdict(verdict, self.base.check_invariant(decoded.get_or_init(|| self.decode(s)), i).map(|v| v.is_none()), || {
                format!("invariant {} on state\n{}", self.base.invariant_names()[i], self.render(s))
            });
        };
        match self.lib_inv_all(lib, s, start, self.pure_native_inv_prefix - start) {
            InvAllResult::AllHold => {
                if self.paranoid {
                    for i in start..self.pure_native_inv_prefix {
                        check_inv(i, true);
                    }
                }
                Ok(FusedInvStep::ContinueAt(self.pure_native_inv_prefix))
            }
            InvAllResult::Stopped { idx, status } => {
                let idx = idx as usize;
                if self.paranoid {
                    for i in start..idx {
                        check_inv(i, true);
                    }
                }
                if status == 0 {
                    if self.paranoid {
                        check_inv(idx, false);
                    }
                    return Ok(FusedInvStep::Violated(idx));
                }
                if has_store && tlx_layout::store::take_full_hit() {
                    return Ok(FusedInvStep::StoreFullAt(idx));
                }
                let _ = self.native_verdict(status, &[s])?;
                Ok(FusedInvStep::ContinueAt(idx))
            }
        }
    }

    /// The first invariant at or after `start` violated by `s`, if any.
    #[inline(never)]
    pub(super) fn invariants_violated_from(&self, s: &EState, start: usize) -> Result<Option<usize>, ModelError> {
        let decoded = OnceCell::new();
        let next_start = match self.try_fused_invariants(s, start, &decoded)? {
            FusedInvStep::Violated(i) => return Ok(Some(i)),
            FusedInvStep::StoreFullAt(_) => return Err(self.store_full_error()),
            FusedInvStep::ContinueAt(next) => next,
        };
        for i in next_start..self.base.invariant_names().len() {
            let span = stats::span();
            let (holds, path) = self.predicate(
                PredAt { idx: i, s, t: None, level: s.level, inject: true },
                || None,
                || Ok(self.base.check_invariant(decoded.get_or_init(|| self.decode(s)), i)?.is_none()),
                |_| format!("invariant {} on state\n{}", self.base.invariant_names()[i], self.render(s)),
            )?;
            span.invariant(i, path);
            if !holds {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    /// GC-aware `invariants_violated_from`: retries only the failing invariant `i`
    /// across `collect(force_drop_archive)` so earlier invariants' committed
    /// side effects (`TLCSet`, `PrintT`) are never replayed.
    #[inline(never)]
    pub(super) fn invariants_violated_from_gc(
        &self,
        s: &EState,
        start: usize,
        collect: &mut dyn FnMut(bool) -> bool,
    ) -> Result<Option<usize>, ModelError> {
        let decoded = OnceCell::new();
        let next_start = match self.try_fused_invariants(s, start, &decoded)? {
            FusedInvStep::Violated(i) => return Ok(Some(i)),
            FusedInvStep::StoreFullAt(i) => {
                let first_err = self.store_full_error();
                let (holds, _) = self.retry_predicate_gc(
                    PredAt { idx: i, s, t: None, level: s.level, inject: true },
                    &|| None,
                    &|| Ok(self.base.check_invariant(decoded.get_or_init(|| self.decode(s)), i)?.is_none()),
                    &|_| format!("invariant {} on state\n{}", self.base.invariant_names()[i], self.render(s)),
                    collect,
                    first_err,
                )?;
                if !holds {
                    return Ok(Some(i));
                }
                i + 1
            }
            FusedInvStep::ContinueAt(next) => next,
        };
        for i in next_start..self.base.invariant_names().len() {
            let span = stats::span();
            let (holds, path) = self.predicate_gc(
                PredAt { idx: i, s, t: None, level: s.level, inject: true },
                || None,
                || Ok(self.base.check_invariant(decoded.get_or_init(|| self.decode(s)), i)?.is_none()),
                |_| format!("invariant {} on state\n{}", self.base.invariant_names()[i], self.render(s)),
                collect,
            )?;
            span.invariant(i, path);
            if !holds {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    /// Whether every CONSTRAINT holds on `s` (`constraint`).
    #[inline(never)]
    pub(super) fn constraints_hold(&self, s: &EState) -> Result<bool, ModelError> {
        let decoded = OnceCell::new();
        for i in 0..self.base.constraint_exprs().len() {
            let span = stats::span();
            let (holds, path) = self.predicate(
                PredAt { idx: self.constraint_at + i, s, t: None, level: s.level, inject: false },
                || None,
                || self.base.check_constraint(decoded.get_or_init(|| self.decode(s)), i),
                |_| format!("CONSTRAINT {i} on state\n{}", self.render(s)),
            )?;
            span.invariant(self.constraint_at + i, path);
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// GC-aware `constraints_hold`: retries only the failing constraint `i`.
    #[inline(never)]
    pub(super) fn constraints_hold_gc(&self, s: &EState, collect: &mut dyn FnMut(bool) -> bool) -> Result<bool, ModelError> {
        let decoded = OnceCell::new();
        for i in 0..self.base.constraint_exprs().len() {
            let span = stats::span();
            let (holds, path) = self.predicate_gc(
                PredAt { idx: self.constraint_at + i, s, t: None, level: s.level, inject: false },
                || None,
                || self.base.check_constraint(decoded.get_or_init(|| self.decode(s)), i),
                |_| format!("CONSTRAINT {i} on state\n{}", self.render(s)),
                collect,
            )?;
            span.invariant(self.constraint_at + i, path);
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether every ACTION_CONSTRAINT holds on `s -> t` (`action_constraint`).
    #[inline(never)]
    pub(super) fn action_constraints_hold(&self, s: &EState, t: &EState) -> Result<bool, ModelError> {
        let decoded = OnceCell::new();
        for i in 0..self.base.action_constraint_exprs().len() {
            let span = stats::span();
            let (holds, path) = self.predicate(
                PredAt { idx: self.action_constraint_at + i, s, t: Some(t), level: s.level, inject: false },
                || None,
                || {
                    let (vs, vt) = decoded.get_or_init(|| (self.decode_current(s), self.decode(t)));
                    self.base.check_action_constraint(vs, vt, i)
                },
                |_| format!("ACTION_CONSTRAINT {i} on step\n{}\n->\n{}", self.render(s), self.render(t)),
            )?;
            span.aprop(self.action_constraint_at + i, path);
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// GC-aware `action_constraints_hold`: retries only the failing constraint `i`.
    #[inline(never)]
    pub(super) fn action_constraints_hold_gc(
        &self,
        s: &EState,
        t: &EState,
        collect: &mut dyn FnMut(bool) -> bool,
    ) -> Result<bool, ModelError> {
        let decoded = OnceCell::new();
        for i in 0..self.base.action_constraint_exprs().len() {
            let span = stats::span();
            let (holds, path) = self.predicate_gc(
                PredAt { idx: self.action_constraint_at + i, s, t: Some(t), level: s.level, inject: false },
                || None,
                || {
                    let (vs, vt) = decoded.get_or_init(|| (self.decode_current(s), self.decode(t)));
                    self.base.check_action_constraint(vs, vt, i)
                },
                |_| format!("ACTION_CONSTRAINT {i} on step\n{}\n->\n{}", self.render(s), self.render(t)),
                collect,
            )?;
            span.aprop(self.action_constraint_at + i, path);
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The first action property violated by `s -> t`, if any (`check_transition`).
    #[inline(never)]
    pub(super) fn action_property_violated(&self, s: &EState, t: &EState) -> Result<Option<usize>, ModelError> {
        let decoded = OnceCell::new();
        for i in 0..self.base.action_property_names().len() {
            let span = stats::span();
            let (holds, path) = self.predicate(
                PredAt { idx: i, s, t: Some(t), level: s.level, inject: false },
                || None,
                || {
                    let (vs, vt) = decoded.get_or_init(|| (self.decode_current(s), self.decode(t)));
                    self.base.check_action_property(vs, vt, i)
                },
                |_| format!("action property {} on step\n{}\n->\n{}", self.base.action_property_names()[i], self.render(s), self.render(t)),
            )?;
            span.aprop(i, path);
            if !holds {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    /// GC-aware `action_property_violated`: retries only the failing property `i`.
    #[inline(never)]
    pub(super) fn action_property_violated_gc(
        &self,
        s: &EState,
        t: &EState,
        collect: &mut dyn FnMut(bool) -> bool,
    ) -> Result<Option<usize>, ModelError> {
        let decoded = OnceCell::new();
        for i in 0..self.base.action_property_names().len() {
            let span = stats::span();
            let (holds, path) = self.predicate_gc(
                PredAt { idx: i, s, t: Some(t), level: s.level, inject: false },
                || None,
                || {
                    let (vs, vt) = decoded.get_or_init(|| (self.decode_current(s), self.decode(t)));
                    self.base.check_action_property(vs, vt, i)
                },
                |_| format!("action property {} on step\n{}\n->\n{}", self.base.action_property_names()[i], self.render(s), self.render(t)),
                collect,
            )?;
            span.aprop(i, path);
            if !holds {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }

    /// Paranoid: fail unless the compiled verdict `b` of a predicate is the
    /// interpreter's (`interp`); `what` describes the predicate and states.
    pub(super) fn check_verdict(&self, b: bool, interp: Result<bool, ModelError>, what: impl FnOnce() -> String) {
        match interp {
            Ok(x) if x == b => {}
            Ok(x) => mismatch(format_args!("{}\ninterpreter: {x}\ncompiled:    {b}", what())),
            Err(e) => mismatch(format_args!("{}\nthe interpreter fails ({}) but compiled code gives {b}", what(), e.message)),
        }
    }
}

/// The interpreter's side effects across the restarts and resumes of the
/// compiled search.
impl tlx_runtime::Effects for EncModel {
    fn mark(&self) {
        self.base.ip.effects_mark();
    }
    fn worker_end(&self) {
        self.base.ip.effects_worker_end();
    }
    fn replaying(&self, on: bool) {
        self.base.ip.set_suppress_print(on);
    }
    fn interrupts(&self, e: &ModelError) -> bool {
        self.restartable && e.is_layout_miss()
    }
    fn resumes(&self, e: &ModelError) -> bool {
        self.interrupts(e)
    }
}

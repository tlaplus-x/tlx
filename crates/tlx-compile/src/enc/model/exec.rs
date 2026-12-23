//! Compiled, IR, and interpreted execution of `Init` and actions, the
//! predicate ladder, paranoid cross-checks, and GC-aware successor emission.
//!
//! Runs are speculative: a compiled or IR attempt fills a buffer, and the
//! interpreter re-runs the same (state, action) pair or predicate when the
//! attempt fails or is unsupported. The GC-aware variants retry in place so
//! interpreter side effects happen exactly once.

use std::sync::atomic::Ordering;
use std::time::Instant;

use tlx_eval::model::State as VState;
use tlx_native::native::{DedupNextAllResult, NativeLib, OK, STOP};
use tlx_runtime::fpset::{FpProbe, FpProbeView};
use tlx_runtime::stats::{self, Path, C};
use tlx_runtime::{ErrorKind, GcEvent, Model, ModelError, StoreGcRetry, SuccessorEvent};

use super::fingerprint::Fingerprint;
use super::fp_paranoid::mismatch;
use super::symmetry::{orbit_fp_factorized, orbit_fp_semi_factorized, FactorSymmetry, SemiFactorSymmetry, SmallOrbitTable, SymmetryEngine};
use super::tier::{
    raw_probe_factor_sym, raw_probe_of, raw_probe_projected_orbit, raw_probe_projected_view, raw_probe_semi_factor_sym,
    raw_probe_small_orbit, FactorFpCtx, ProjectedViewFpCtx, SemiFactorFpCtx,
};
use super::view::{ProjectedOrbit, ProjectedView, View};
use super::{bailout_debug, BatchLease, EState, EmitGuard, EncModel, PredAt, StateBatch, StateWords, TransientFallbackScope, MISS_MSG};
use crate::enc::adapt::{ACTION, STATE_PRED, TRANS_PRED};
use crate::enc::native::Native;
use crate::exec::fast;
use crate::settings::InjectKind;

/// Active in-kernel duplicate pre-filtering strategy for an `EncModel`.
#[derive(Clone, Copy)]
pub(super) enum DedupMode<'a> {
    None,
    /// Pure `Fingerprint::Words`: inline C `tlxc_fp_words` / JIT `fp_words_ir`
    /// + `tlx_probe_contains` + direct `ProbeCtx` slab writes.
    Words,
    /// Precompiled `SmallOrbitTable` symmetry: inline C `tlxc_small_orbit_fp`
    /// (for pure word-group tables `<= 8` words) or direct `small_orbit_fp_cb`
    /// `fp_fn` (for JIT and multi-word `plan_groups` / `> 8`-word tables) +
    /// inline `tlx_probe_contains` + direct `ProbeCtx` slab writes.
    SmallOrbit(&'a SmallOrbitTable),
    /// General factorized symmetry (`|G| > 256`, plain words): direct
    /// `factor_sym_fp_cb` `fp_fn` + inline `tlx_probe_contains` + direct
    /// `ProbeCtx` slab writes.
    FactorSym(&'a FactorSymmetry),
    /// Semi-factorized symmetry `H x prod_g Sym(K_g)` (`|H| <= 16`, plain
    /// words): direct `semi_factor_sym_fp_cb` `fp_fn` + inline
    /// `tlx_probe_contains` + direct `ProbeCtx` slab writes.
    SemiFactorSym(&'a SemiFactorSymmetry),
    /// Plain `ProjectedView` (no `ProjectedOrbit`, no `Ref`/`Dyn`): direct
    /// `projected_view_fp_cb` `fp_fn` + inline `tlx_probe_contains` + direct
    /// `ProbeCtx` slab writes.
    ProjectedView(&'a ProjectedView),
    /// `ProjectedView` with `ProjectedOrbit` (`SmallOrbitTable` or
    /// `FactorSymmetry`, no `Ref`/`Dyn`): direct `projected_orbit_fp_cb`
    /// `fp_fn` + inline `tlx_probe_contains` + direct `ProbeCtx` slab writes.
    ProjectedOrbit(&'a ProjectedOrbit),
}

impl DedupMode<'_> {
    #[inline(always)]
    pub(super) fn is_active(&self) -> bool {
        !matches!(self, DedupMode::None)
    }
}

impl EncModel {
    // ------------------------------------------------------------------
    // Init and actions

    /// Run Init natively or as IR into `buf`. False if it is not compiled
    /// or failed (then `buf` is meaningless).
    pub(super) fn compiled_init(&self, buf: &mut StateBatch) -> bool {
        if let Some(lib) = self.native_lib(|n| n.has.init) {
            return self.lib_init(lib, buf) == OK;
        }
        if !self.init_exec_ok {
            return false;
        }
        let Some((prog, action)) = self.fast.init.as_ref().map(|action| (&self.fast.prog, action)) else { return false };
        // A large Init run as IR while the native library is being built:
        // switch to native Init as soon as it is ready.
        let pending = self.native.as_ref().is_some_and(|n| n.has.init);
        let mut switch = false;
        let mut emit = |w: &[u64]| {
            buf.push_slice(w);
            if pending && buf.len().is_multiple_of(1024) && self.native_lib(|n| n.has.init).is_some() {
                switch = true;
                return Ok(false);
            }
            Ok(true)
        };
        let ok = fast::run_init_words(&fast::Run::words(&self.base.ip, &self.typing, prog, 0), action, &mut emit).is_ok();
        if switch {
            buf.clear();
            return self.compiled_init(buf);
        }
        ok
    }

    /// Interpreted Init (exact semantics, including error reporting).
    pub(super) fn interpreted_init(&self, out: &mut dyn FnMut(EState)) -> Result<(), ModelError> {
        let mut err = None;
        self.base.init_states(&mut |v| {
            if err.is_none() {
                match self.encode(&v) {
                    Ok(e) => out(e),
                    Err(e) => err = Some(e),
                }
            }
        })?;
        err.map_or(Ok(()), Err)
    }

    /// Interpreted Init with in-place value-store GC retry per initial state so
    /// interpreter side effects run once and generation stops immediately if
    /// `sink` returns false.
    pub(super) fn interpreted_init_gc(&self, sink: &mut dyn FnMut(GcEvent<EState>) -> bool) -> Result<(), ModelError> {
        let has_store = self.value_store().is_some();
        let mut err = None;
        self.base.init_states_while(&mut |v| match self.encode_gc(&v, has_store, sink) {
            Ok(Some(e)) => sink(GcEvent::Emit(e, 0)),
            Ok(None) => false,
            Err(e) => {
                err = Some(e);
                false
            }
        })?;
        err.map_or(Ok(()), Err)
    }

    /// `compiled_successors` of an action that may print: its output is held
    /// back in the returned vector instead of released immediately, so a
    /// `StoreFull` retry or interpreter fallback discards it cleanly and
    /// committed output is released exactly once.
    #[inline(never)]
    fn compiled_successors_printing_hold(&self, s: &EState, i: usize, native: bool, buf: &mut StateBatch) -> (Option<Path>, Vec<String>) {
        let mark = tlx_eval::Interp::hold_begin();
        let ok = self.compiled_successors(s, i, native, buf);
        let lines = tlx_eval::Interp::hold_end(mark);
        if ok.is_some() {
            if self.paranoid {
                self.cross_check_output(s, i, &lines);
            }
            (ok, lines)
        } else {
            (None, Vec::new())
        }
    }

    /// Paranoid: the lines a compiled run of action `i` on `s` printed
    /// (`printed`) are the interpreter's (as multisets).
    fn cross_check_output(&self, s: &EState, i: usize, printed: &[String]) {
        let vs = self.decode_current(s);
        let (_, mut want) =
            tlx_eval::Interp::hold_output(|| self.base.ip.without_effects(|| self.base.successor_values_of(&vs, i, &mut |_| {})));
        let mut got = printed.to_vec();
        want.sort();
        got.sort();
        if want != got {
            let what = format!("action {} on state\n{}", self.base.action_names()[i], self.base.render(&vs));
            mismatch(format_args!("{what}\nthe interpreter prints {want:?} but compiled code printed {got:?}"));
        }
    }

    /// Select the sound in-kernel `FpSet` duplicate pre-filtering mode for this
    /// model, returning `DedupMode::None` whenever any transition predicate,
    /// value store, `TLX_PARANOID`, mismatch injection, escape layout, or
    /// incompatible fingerprint mode is active (precomputed once in `can_dedup`).
    #[inline(always)]
    pub(super) fn dedup_mode(&self) -> DedupMode<'_> {
        if !self.can_dedup {
            return DedupMode::None;
        }
        match &self.fp {
            Fingerprint::Words => DedupMode::Words,
            Fingerprint::Symmetry { engine, .. } => {
                if let Some(tbl) = engine.small_table() {
                    DedupMode::SmallOrbit(tbl)
                } else {
                    match engine {
                        SymmetryEngine::Factorized(fsym) => DedupMode::FactorSym(fsym),
                        SymmetryEngine::SemiFactorized(semi) => DedupMode::SemiFactorSym(semi),
                        SymmetryEngine::Explicit(_) => DedupMode::None,
                    }
                }
            }
            Fingerprint::View(View::Projected(p)) => match &p.orbit {
                None => DedupMode::ProjectedView(p),
                Some(orb) => DedupMode::ProjectedOrbit(orb),
            },
            _ => DedupMode::None,
        }
    }

    #[inline(always)]
    fn dedup_fp(&self, mode: DedupMode<'_>, w: &[u64]) -> u64 {
        match mode {
            DedupMode::Words => tlx_native::fp_words(w),
            DedupMode::SmallOrbit(tbl) => tbl.orbit_fp(w),
            DedupMode::FactorSym(fsym) => orbit_fp_factorized(fsym, &self.layout, w, None),
            DedupMode::SemiFactorSym(semi) => orbit_fp_semi_factorized(semi, &self.layout, w, None),
            DedupMode::ProjectedView(p) => p.plain_words_fp(&self.layout, w),
            DedupMode::ProjectedOrbit(orb) => orb.dedup_fp(w),
            DedupMode::None => unreachable!("dedup_fp requires active DedupMode"),
        }
    }

    #[inline(always)]
    fn call_next_dedup(
        &self,
        lib: &NativeLib,
        s: &EState,
        i: usize,
        buf: &mut StateBatch,
        view: &FpProbeView<'_>,
        mode: DedupMode<'_>,
    ) -> std::ffi::c_int {
        match mode {
            DedupMode::Words => self.lib_next_dedup(lib, s, i, buf, &raw_probe_of(view)),
            DedupMode::SmallOrbit(tbl) => self.lib_next_dedup(lib, s, i, buf, &raw_probe_small_orbit(view, tbl)),
            DedupMode::FactorSym(fsym) => {
                let ctx = FactorFpCtx { fsym, layout: &self.layout };
                self.lib_next_dedup(lib, s, i, buf, &raw_probe_factor_sym(view, &ctx))
            }
            DedupMode::SemiFactorSym(semi) => {
                let ctx = SemiFactorFpCtx { semi, layout: &self.layout };
                self.lib_next_dedup(lib, s, i, buf, &raw_probe_semi_factor_sym(view, &ctx))
            }
            DedupMode::ProjectedView(p) => {
                let ctx = ProjectedViewFpCtx { view: p, layout: &self.layout };
                self.lib_next_dedup(lib, s, i, buf, &raw_probe_projected_view(view, &ctx))
            }
            DedupMode::ProjectedOrbit(orb) => self.lib_next_dedup(lib, s, i, buf, &raw_probe_projected_orbit(view, orb)),
            DedupMode::None => unreachable!("call_next_dedup requires active DedupMode"),
        }
    }

    #[inline(always)]
    fn call_next_all_dedup(
        &self,
        lib: &NativeLib,
        s: &EState,
        prio: u32,
        buf: &mut StateBatch,
        view: &FpProbeView<'_>,
        mode: DedupMode<'_>,
    ) -> DedupNextAllResult {
        match mode {
            DedupMode::Words => self.lib_next_all_dedup(lib, s, prio, buf, &raw_probe_of(view)),
            DedupMode::SmallOrbit(tbl) => self.lib_next_all_dedup(lib, s, prio, buf, &raw_probe_small_orbit(view, tbl)),
            DedupMode::FactorSym(fsym) => {
                let ctx = FactorFpCtx { fsym, layout: &self.layout };
                self.lib_next_all_dedup(lib, s, prio, buf, &raw_probe_factor_sym(view, &ctx))
            }
            DedupMode::SemiFactorSym(semi) => {
                let ctx = SemiFactorFpCtx { semi, layout: &self.layout };
                self.lib_next_all_dedup(lib, s, prio, buf, &raw_probe_semi_factor_sym(view, &ctx))
            }
            DedupMode::ProjectedView(p) => {
                let ctx = ProjectedViewFpCtx { view: p, layout: &self.layout };
                self.lib_next_all_dedup(lib, s, prio, buf, &raw_probe_projected_view(view, &ctx))
            }
            DedupMode::ProjectedOrbit(orb) => self.lib_next_all_dedup(lib, s, prio, buf, &raw_probe_projected_orbit(view, orb)),
            DedupMode::None => unreachable!("call_next_all_dedup requires active DedupMode"),
        }
    }

    /// Run action `i` on `s` natively (if `native`) or as IR into `buf`.
    /// The actual path on success, None if it is not compiled or failed.
    /// (Inlined into `run_action`: called once per action and state, a call
    /// costs about 3% of a search with cheap actions.)
    #[inline(always)]
    pub(super) fn compiled_successors(&self, s: &EState, i: usize, native: bool, buf: &mut StateBatch) -> Option<Path> {
        self.compiled_successors_with_probe(s, i, native, buf, None)
    }

    /// Like [`Self::compiled_successors`], optionally applying read-only
    /// in-kernel `FpSet` duplicate pre-filtering while `view` is live.
    #[inline(always)]
    fn compiled_successors_with_probe(
        &self,
        s: &EState,
        i: usize,
        native: bool,
        buf: &mut StateBatch,
        view: Option<&FpProbeView<'_>>,
    ) -> Option<Path> {
        if self.escaped(s) {
            return None;
        }
        let dedup = view.map(|v| (v, self.dedup_mode())).filter(|(_, m)| m.is_active());
        if let Some(lib) = self.native_lib(|n| native && n.has.actions[i]) {
            let rc = match dedup {
                Some((v, mode)) => self.call_next_dedup(lib, s, i, buf, v, mode),
                None => self.lib_next(lib, s, i, buf),
            };
            return (rc == OK).then(|| self.native_path(ACTION, i));
        }
        let (tpl, param_off) = self.template_for(i)?;
        let f = self.actions[tpl].as_ref()?;
        if !self.exec_ok[tpl] {
            return None;
        }
        let decode = |w: &[u64]| self.cached_values(w, true);
        if let Some((prog, a)) = self.fast.actions[tpl].as_ref().map(|a| (&self.fast.prog, a)) {
            let row_words = self.template_row_words[tpl];
            let params = &self.action_dispatch.param_words[param_off..param_off + row_words];
            let run = fast::Run::words(&self.base.ip, &self.typing, prog, s.level).with_decoder(&decode).with_memo(self.memo.exec_id());
            let r = if let Some((v, mode)) = dedup {
                let mut pending = 0u64;
                let mut emit = |w: &[u64]| {
                    let fp = self.dedup_fp(mode, w);
                    if v.contains_fast(fp) {
                        pending += 1;
                    } else {
                        buf.push_dedup(w, fp, pending);
                        pending = 0;
                    }
                    Ok(true)
                };
                // SAFETY: the matching encoder/program produced these words.
                // Active Dyn handles were published before this call.
                let r = unsafe { fast::run_action_words_with_params(&run, a, &s.words, params, &mut emit) };
                if r.is_ok() {
                    buf.add_trailing_filtered(pending);
                }
                r
            } else {
                let mut emit = |w: &[u64]| {
                    buf.push_slice(w);
                    Ok(true)
                };
                // SAFETY: the matching encoder/program produced these words.
                // Active Dyn handles were published before this call.
                unsafe { fast::run_action_words_with_params(&run, a, &s.words, params, &mut emit) }
            };
            if let Err(e) = &r {
                bailout_debug(&format!("action {}", f.name), e);
            }
            return r.is_ok().then_some(Path::Ir);
        }
        None
    }

    /// The verdict of state predicate `idx` (of `invariants`) on `s` at
    /// level `level` from the IR executor (`pred_exec_ok`); None if it does
    /// not run there or fails (the interpreter then evaluates it).
    fn ir_predicate(&self, s: &EState, idx: usize, level: u32) -> Option<bool> {
        if self.escaped(s) {
            return None;
        }
        if !self.pred_exec_ok[idx] {
            return None;
        }
        let p = &self.invariants[idx];
        let decode = |w: &[u64]| self.cached_values(w, false);
        if let Some((prog, fp)) = self.fast.preds[idx].as_ref().map(|q| (&self.fast.prog, q)) {
            let run = fast::Run::words(&self.base.ip, &self.typing, prog, level).with_decoder(&decode).with_memo(self.memo.exec_id());
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            return match unsafe { fast::eval_pred_words(&run, fp, &s.words) } {
                Ok(b) => Some(b),
                Err(e) => {
                    bailout_debug(&format!("predicate {}", p.name), &e);
                    None
                }
            };
        }
        None
    }

    // ------------------------------------------------------------------
    // predicates: one ladder (`predicate`) for the invariants, CONSTRAINTs,
    // ACTION_CONSTRAINTs, action properties and liveness atoms

    /// Evaluate compiled predicate `p`: natively (unless the adaptive
    /// tiering runs the fallback, see `choose`), else by `steps` (a
    /// liveness action atom decided by a change of its subscript; `|| None`
    /// elsewhere), else in the IR executor (`ir_predicate`,
    /// `ir_trans_predicate`), else by `interp`, the interpreter, which has
    /// the last word (also on a native error: see `native_verdict`). With
    /// TLX_PARANOID every verdict not from `interp` is checked against it;
    /// `what(note)` describes the predicate and its states in a mismatch
    /// (`note`: how `steps` decided, else empty). Also the path taken (for
    /// the statistics).
    #[inline]
    pub(super) fn predicate(
        &self,
        p: PredAt<'_>,
        steps: impl FnOnce() -> Option<bool>,
        interp: impl Fn() -> Result<bool, ModelError>,
        what: impl Fn(&str) -> String,
    ) -> Result<(bool, Path), ModelError> {
        let kind = if p.t.is_some() { TRANS_PRED } else { STATE_PRED };
        let c = self.choose(kind, p.idx);
        let t0 = c.timed.then(Instant::now);
        let r = self.predicate_untimed(p, kind, c.native, steps, &interp, &what);
        if let Some(t0) = t0 {
            self.record(kind, p.idx, c, t0, 0);
        }
        r
    }

    /// GC-aware `predicate`: runs the fast path once, and only on `StoreFull`
    /// enters the cold per-predicate retry loop via `collect(force_drop_archive)`
    /// (falling back to the interpreter on retry 3) without replaying earlier
    /// predicates in the same check list.
    #[inline]
    pub(super) fn predicate_gc(
        &self,
        p: PredAt<'_>,
        steps: impl Fn() -> Option<bool>,
        interp: impl Fn() -> Result<bool, ModelError>,
        what: impl Fn(&str) -> String,
        collect: &mut dyn FnMut(bool) -> bool,
    ) -> Result<(bool, Path), ModelError> {
        match self.predicate(p, &steps, &interp, &what) {
            Err(e) if e.is_store_full() => self.retry_predicate_gc(p, &steps, &interp, &what, collect, e),
            other => other,
        }
    }

    #[cold]
    #[inline(never)]
    pub(super) fn retry_predicate_gc(
        &self,
        p: PredAt<'_>,
        steps: &impl Fn() -> Option<bool>,
        interp: &impl Fn() -> Result<bool, ModelError>,
        what: &impl Fn(&str) -> String,
        collect: &mut dyn FnMut(bool) -> bool,
        first_err: ModelError,
    ) -> Result<(bool, Path), ModelError> {
        let mut last = first_err;
        for stage in StoreGcRetry::STAGES {
            if !collect(stage.force_drop_archive) {
                return Err(last);
            }
            let _fb = stage.transient_fallback.then(TransientFallbackScope::enter);
            match self.predicate(p, steps, interp, what) {
                Err(e) if e.is_store_full() => last = e,
                other => return other,
            }
        }
        Err(last)
    }

    /// `predicate` without the adaptive tiering's timing (natively only if
    /// `native`).
    #[inline]
    fn predicate_untimed(
        &self,
        p: PredAt<'_>,
        kind: usize,
        native: bool,
        steps: impl FnOnce() -> Option<bool>,
        interp: &impl Fn() -> Result<bool, ModelError>,
        what: &impl Fn(&str) -> String,
    ) -> Result<(bool, Path), ModelError> {
        let checked = |b: bool, note: &str| {
            if self.paranoid {
                self.check_verdict(b, interp(), || what(note));
            }
            b
        };
        let has_store = self.value_store().is_some();
        let skip_compiled = has_store && Self::transient_fallback();
        let mut path = Path::Interp;
        if !skip_compiled {
            let native = native && !self.escaped(p.s) && !p.t.is_some_and(|t| self.escaped(t));
            let has = |n: &Native| native && if p.t.is_some() { n.has.action_properties[p.idx] } else { n.has.invariants[p.idx] };
            if let Some(lib) = self.native_lib(has) {
                if has_store {
                    tlx_layout::store::clear_full_hit();
                }
                let mut rc = match p.t {
                    None => self.lib_inv(lib, p.s, p.idx, p.level),
                    Some(t) => self.lib_aprop(lib, p.s, t, p.idx, p.level),
                };
                if p.inject && self.inject.is_some() && (rc == 0 || rc == 1) && self.inject_now(&[InjectKind::Inv]).is_some() {
                    rc = 1 - rc;
                }
                let verdict = match p.t {
                    None => self.native_verdict(rc, &[p.s])?,
                    Some(t) => self.native_verdict(rc, &[p.s, t])?,
                };
                match verdict {
                    Some(b) => return Ok((checked(b, ""), self.native_path(kind, p.idx))),
                    None => {
                        if has_store && tlx_layout::store::take_full_hit() {
                            return Err(self.store_full_error());
                        }
                        path = Path::Fallback;
                    }
                }
            }
        } else {
            path = Path::Fallback;
        }
        if let Some(b) = steps() {
            return Ok((checked(b, " (as a change of its subscript)"), Path::Interp));
        }
        if !skip_compiled {
            if has_store {
                tlx_layout::store::clear_full_hit();
            }
            let ir = match p.t {
                None => self.ir_predicate(p.s, p.idx, p.level),
                Some(t) => self.ir_trans_predicate(p.s, t, p.idx, p.level),
            };
            if let Some(b) = ir {
                return Ok((checked(b, ""), Path::Ir));
            }
            if has_store && tlx_layout::store::take_full_hit() {
                return Err(self.store_full_error());
            }
        }
        Ok((interp()?, path))
    }

    /// The verdict of transition predicate `idx` (of `aprops`) on the step
    /// `s` -> `t` at level `level` from the closure-compiled executor
    /// (`aprop_exec_ok`); None if it does not run there or fails.
    fn ir_trans_predicate(&self, s: &EState, t: &EState, idx: usize, level: u32) -> Option<bool> {
        if self.escaped(s) || self.escaped(t) {
            return None;
        }
        if !self.aprop_exec_ok[idx] {
            return None;
        }
        let (prog, fp) = self.fast.aprops[idx].as_ref().map(|q| (&self.fast.prog, q))?;
        let decode = |w: &[u64]| self.cached_values(w, true);
        let run = fast::Run::words(&self.base.ip, &self.typing, prog, level).with_decoder(&decode).with_memo(self.memo.exec_id());
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        match unsafe { fast::eval_trans_words(&run, fp, &s.words, &t.words) } {
            Ok(b) => Some(b),
            Err(e) => {
                bailout_debug(&format!("action property {}", self.aprops[idx].name), &e);
                None
            }
        }
    }

    /// How `compiled_successors` runs action `i` (None: not compiled).
    pub(super) fn compiled_path(&self, i: usize, native: bool) -> Option<Path> {
        if self.native_lib(|n| native && n.has.actions[i]).is_some() {
            Some(self.native_path(ACTION, i))
        } else {
            (self.action_is_lowered(i) && self.action_exec_ok(i)).then_some(Path::Ir)
        }
    }

    /// Like [`Self::run_action_gc`], without value-store GC, delivering
    /// [`SuccessorEvent`]s and optionally applying read-only in-kernel `FpSet`
    /// duplicate pre-filtering. Any [`FpProbeView`] borrowed from `probe` is
    /// dropped strictly before invoking `sink`.
    pub(super) fn run_action_events(
        &self,
        s: &EState,
        i: usize,
        native: bool,
        probe: Option<FpProbe<'_>>,
        sink: &mut dyn FnMut(SuccessorEvent<EState>) -> bool,
    ) -> (Result<bool, ModelError>, Path) {
        tlx_eval::Interp::begin_random_scope();
        if let Some(e) = &self.escape {
            // Output is held transactionally by compiled_successors_printing_hold.
            // Other effects only have a whole-search journal, not an action
            // transaction, so they must run in the interpreter exactly once.
            if e.irreversible_actions[i] {
                return (self.interpreted_successors(s, i, &mut |t, a| sink(SuccessorEvent::Emit(t, a))), Path::Interp);
            }
            if self.escaped(s) {
                e.guards.add(1);
                if let Some(r) = self.escape_action(s, i, &mut |t, a| sink(SuccessorEvent::Emit(t, a))) {
                    return (r, Path::Fallback);
                }
                e.deopts.add(1);
                return (self.interpreted_successors(s, i, &mut |t, a| sink(SuccessorEvent::Emit(t, a))), Path::Fallback);
            }
        }
        let mut buf = BatchLease::acquire(self.layout.words);
        let has_store = self.value_store().is_some();
        if has_store {
            tlx_layout::store::clear_full_hit();
        }
        let (ok, pending_lines) = if self.action_prints(i) {
            self.compiled_successors_printing_hold(s, i, native, &mut buf)
        } else {
            let view = probe.and_then(|p| p.view());
            let r = self.compiled_successors_with_probe(s, i, native, &mut buf, view.as_ref());
            (r, Vec::new())
        };
        if let Some(path) = ok {
            if self.inject.is_some() {
                // Test hook: a miss where nothing restarts.
                if !self.restartable && self.inject_now(&[InjectKind::Miss]).is_some() {
                    return (Err(ModelError::of_kind(ErrorKind::LayoutMiss, MISS_MSG)), Path::Native);
                }
                self.inject_successors(s, &mut buf);
            }
            if self.paranoid {
                if let Err(e) = self.cross_check(s, i, &buf) {
                    return (Err(e), path);
                }
            }
            if !pending_lines.is_empty() {
                self.base.ip.release_output(pending_lines);
            }
            let r = self.emit_compiled_batch_events(buf, s.level + 1, Some(i as u32), sink);
            (r, path)
        } else {
            drop(buf);
            let compiled = self.compiled_path(i, native).is_some();
            if has_store && tlx_layout::store::take_full_hit() {
                let path = self.compiled_path(i, native).unwrap_or(Path::Ir);
                return (Err(self.store_full_error()), path);
            }
            if let Some(e) = self.escape.as_ref().filter(|_| compiled) {
                e.guards.add(1);
                e.deopts.add(1);
                if let Some(r) = self.escape_action(s, i, &mut |t, a| sink(SuccessorEvent::Emit(t, a))) {
                    return (r, Path::Fallback);
                }
            }
            // (Not counting runs the adaptive tiering gave the interpreter.)
            if self.action_is_lowered(i) && (native || compiled) {
                self.bailouts.add(1);
            }
            let path = if compiled { Path::Fallback } else { Path::Interp };
            (self.interpreted_successors(s, i, &mut |t, a| sink(SuccessorEvent::Emit(t, a))), path)
        }
    }

    /// GC-aware `run_action`: retries compiled action generation across
    /// `GcEvent::Collect` (dropping the archive on retry 2 and falling back to
    /// the interpreter on retry 3 so transient compiled intermediates cannot
    /// starve a small store), releases captured `PrintT` output once the
    /// compiled batch is committed, and finishes/delivers states strictly one
    /// at a time in order so first-failure order is preserved across retries.
    pub(super) fn run_action_gc(
        &self,
        s: &EState,
        i: usize,
        native: bool,
        sink: &mut dyn FnMut(GcEvent<EState>) -> bool,
    ) -> (Result<bool, ModelError>, Path) {
        tlx_eval::Interp::begin_random_scope();
        if let Some(e) = &self.escape {
            if e.irreversible_actions[i] {
                return (self.interpreted_successors_gc(s, i, sink), Path::Interp);
            }
            if self.escaped(s) {
                e.guards.add(1);
                if let Some(r) = self.escape_action(s, i, &mut |t, a| sink(GcEvent::Emit(t, a))) {
                    return (r, Path::Fallback);
                }
                e.deopts.add(1);
                return (self.interpreted_successors_gc(s, i, sink), Path::Fallback);
            }
        }
        let has_store = self.value_store().is_some();
        let mut buf = BatchLease::acquire(self.layout.words);
        let mut tries = 0usize;
        let (ok, pending_lines) = loop {
            buf.clear();
            if has_store {
                tlx_layout::store::clear_full_hit();
            }
            let (ok, lines) = if self.action_prints(i) {
                self.compiled_successors_printing_hold(s, i, native, &mut buf)
            } else {
                (self.compiled_successors(s, i, native, &mut buf), Vec::new())
            };
            if ok.is_some() {
                break (ok, lines);
            }
            if has_store && tlx_layout::store::take_full_hit() {
                if let Some(stage) = StoreGcRetry::COMPILED_STAGES.get(tries) {
                    tries += 1;
                    if !sink(GcEvent::Collect { force_drop_archive: stage.force_drop_archive }) {
                        return (Ok(false), self.compiled_path(i, native).unwrap_or(Path::Ir));
                    }
                    continue;
                }
                // Even archive-free GC could not hold this compiled action's
                // transient intermediates: sweep the aborted attempt and fall
                // back to the interpreter (which evaluates intermediates as
                // `Value` without interning discarded temporaries).
                drop(buf);
                if !sink(GcEvent::Collect { force_drop_archive: true }) {
                    return (Ok(false), Path::Fallback);
                }
                let compiled = self.compiled_path(i, native).is_some();
                if self.action_is_lowered(i) && (native || compiled) {
                    self.bailouts.add(1);
                }
                return (self.interpreted_successors_gc(s, i, sink), Path::Fallback);
            }
            break (None, Vec::new());
        };
        if let Some(path) = ok {
            if self.inject.is_some() {
                if !self.restartable && self.inject_now(&[InjectKind::Miss]).is_some() {
                    return (Err(ModelError::of_kind(ErrorKind::LayoutMiss, MISS_MSG)), Path::Native);
                }
                self.inject_successors(s, &mut buf);
            }
            if self.paranoid {
                if let Err(e) = self.cross_check_gc(s, i, &mut buf, sink) {
                    return (Err(e), path);
                }
            }
            let r = self.emit_compiled_gc(buf, s.level + 1, i as u32, pending_lines, sink);
            (r, path)
        } else {
            drop(buf);
            let compiled = self.compiled_path(i, native).is_some();
            if let Some(e) = self.escape.as_ref().filter(|_| compiled) {
                e.guards.add(1);
                e.deopts.add(1);
                if let Some(r) = self.escape_action(s, i, &mut |t, a| sink(GcEvent::Emit(t, a))) {
                    return (r, Path::Fallback);
                }
            }
            if self.action_is_lowered(i) && (native || compiled) {
                self.bailouts.add(1);
            }
            let path = if compiled { Path::Fallback } else { Path::Interp };
            (self.interpreted_successors_gc(s, i, sink), path)
        }
    }

    /// Paranoid cross-check for compiled successors while keeping `buf` rooted
    /// across any `StoreFull` GC retry triggered by `check_store_slots`.
    fn cross_check_gc(
        &self,
        s: &EState,
        i: usize,
        buf: &mut BatchLease,
        sink: &mut dyn FnMut(GcEvent<EState>) -> bool,
    ) -> Result<(), ModelError> {
        let mut last = match self.cross_check(s, i, buf) {
            Ok(()) => return Ok(()),
            Err(e) if e.is_store_full() => e,
            Err(e) => return Err(e),
        };
        for stage in StoreGcRetry::STAGES {
            let held = buf.take_batch();
            let guard = EmitGuard::push_batch(self.id, held);
            let ok = sink(GcEvent::Collect { force_drop_archive: stage.force_drop_archive });
            buf.restore_batch(guard.take_batch());
            if !ok {
                return Err(last);
            }
            match self.cross_check(s, i, buf) {
                Ok(()) => return Ok(()),
                Err(e) if e.is_store_full() => last = e,
                Err(e) => return Err(e),
            }
        }
        Err(last)
    }

    /// Paranoid cross-check for compiled Init while keeping `buf` rooted
    /// across any `StoreFull` GC retry triggered by `check_store_slots`.
    pub(super) fn cross_check_init_gc(
        &self,
        buf: &mut BatchLease,
        sink: &mut dyn FnMut(GcEvent<EState>) -> bool,
    ) -> Result<(), ModelError> {
        let mut last = match self.cross_check_init(buf) {
            Ok(()) => return Ok(()),
            Err(e) if e.is_store_full() => e,
            Err(e) => return Err(e),
        };
        for stage in StoreGcRetry::STAGES {
            let held = buf.take_batch();
            let guard = EmitGuard::push_batch(self.id, held);
            let ok = sink(GcEvent::Collect { force_drop_archive: stage.force_drop_archive });
            buf.restore_batch(guard.take_batch());
            if !ok {
                return Err(last);
            }
            match self.cross_check_init(buf) {
                Ok(()) => return Ok(()),
                Err(e) if e.is_store_full() => last = e,
                Err(e) => return Err(e),
            }
        }
        Err(last)
    }

    /// Hand compiled states in `batch` to `out` strictly in order; false if
    /// exploration is to stop. Pass `Some(action)` for a single-action batch
    /// (without touching `batch.runs()`), or `None` for a fused tagged batch
    /// whose per-state action IDs live in `batch.runs()`.
    fn emit_compiled_batch(
        &self,
        batch: BatchLease,
        level: u32,
        fixed_action: Option<u32>,
        out: &mut dyn FnMut(EState, u32) -> bool,
    ) -> Result<bool, ModelError> {
        if batch.is_empty() {
            return Ok(true);
        }
        if batch.len() == 1 {
            let action = fixed_action.unwrap_or_else(|| batch.runs().first().map_or(0, |&(a, _)| a));
            let t = self.finish_slice(batch.get(0), level)?;
            drop(batch);
            return Ok(out(t, action));
        }
        if self.value_store().is_none() {
            let mut run_idx = 0usize;
            for (pos, w) in batch.iter().enumerate() {
                let action = match fixed_action {
                    Some(a) => a,
                    None => {
                        let runs = batch.runs();
                        while run_idx < runs.len() && pos >= runs[run_idx].1 {
                            run_idx += 1;
                        }
                        runs.get(run_idx).map_or(0, |&(a, _)| a)
                    }
                };
                let t = self.finish_slice(w, level)?;
                if !out(t, action) {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        // Keep un-emitted states rooted in `PENDING_EMIT` while streaming one
        // state at a time in order so `out` sees the first failure before later
        // states' VIEW/SYMMETRY fingerprints are evaluated.
        let guard = EmitGuard::push_batch(self.id, batch.into_batch());
        loop {
            let next = match fixed_action {
                Some(a) => guard.peek_state().map(|w| (w, a)),
                None => guard.peek_state_tagged(),
            };
            let Some((w, action)) = next else {
                break;
            };
            let fp = self.compute_compiled_fp(&w, level)?;
            let t = self.finish_with_fp(w, level, fp);
            guard.advance();
            if !out(t, action) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Hand compiled states in `batch` to `sink` strictly in order, consuming
    /// precomputed fingerprints and emitting interleaved `Filtered` counts
    /// without re-hashing when in-kernel dedup pre-filtering populated `batch`.
    fn emit_compiled_batch_events(
        &self,
        batch: BatchLease,
        level: u32,
        fixed_action: Option<u32>,
        sink: &mut dyn FnMut(SuccessorEvent<EState>) -> bool,
    ) -> Result<bool, ModelError> {
        if batch.has_dedup() {
            if stats::on() {
                stats::count(C::Fingerprints, batch.len() as u64 + batch.total_filtered());
            }
            let mut run_idx = 0usize;
            let default_action = fixed_action.unwrap_or(0);
            for (pos, w) in batch.iter().enumerate() {
                let action = match fixed_action {
                    Some(a) => a,
                    None => {
                        let runs = batch.runs();
                        while run_idx < runs.len() && pos >= runs[run_idx].1 {
                            run_idx += 1;
                        }
                        runs.get(run_idx).map_or(0, |&(a, _)| a)
                    }
                };
                let filt = batch.filtered_before(pos);
                if filt > 0 && !sink(SuccessorEvent::Filtered { count: filt, action }) {
                    return Ok(false);
                }
                let fp = batch.fp(pos).expect("dedup batch carries precomputed fp");
                let t = self.finish_with_fp(StateWords::from_slice(w), level, fp);
                if !sink(SuccessorEvent::Emit(t, action)) {
                    return Ok(false);
                }
            }
            let trailing = batch.trailing_filtered();
            if trailing > 0 && !sink(SuccessorEvent::Filtered { count: trailing, action: default_action }) {
                return Ok(false);
            }
            return Ok(true);
        }
        self.emit_compiled_batch(batch, level, fixed_action, &mut |t, a| sink(SuccessorEvent::Emit(t, a)))
    }

    /// Hand compiled states in `batch` to `out` strictly in order; false if
    /// exploration is to stop.
    pub(super) fn emit_compiled(
        &self,
        batch: BatchLease,
        level: u32,
        action: u32,
        out: &mut dyn FnMut(EState, u32) -> bool,
    ) -> Result<bool, ModelError> {
        self.emit_compiled_batch(batch, level, Some(action), out)
    }

    /// Fused whole-state native action expansion (`tlx_next_all`) when all
    /// actions are pure-native. Returns `None` if the fused path is ineligible
    /// so `EncModel::successors*` falls through to the per-action loop.
    pub(super) fn run_fused_successors(
        &self,
        s: &EState,
        prio: usize,
        probe: Option<FpProbe<'_>>,
        sink: &mut dyn FnMut(SuccessorEvent<EState>) -> bool,
    ) -> Option<Result<(), ModelError>> {
        if !self.can_fuse_actions || tlx_runtime::live::generating() || stats::on() || self.inject.is_some() || self.escaped(s) {
            return None;
        }
        let lib = self.native_lib(|_| true).filter(|l| l.has_next_all())?;
        if !self.fused_next_ran.load(Ordering::Relaxed) {
            self.fused_next_ran.store(true, Ordering::Relaxed);
        }
        tlx_eval::Interp::begin_random_scope();
        let has_store = self.value_store().is_some();
        if has_store {
            tlx_layout::store::clear_full_hit();
        }
        let mut buf = BatchLease::acquire(self.layout.words);
        let dedup_mode = self.dedup_mode();
        let (rc, states, raw_emitted, failed_action, paused_action) = if dedup_mode.is_active() {
            if let Some(view) = probe.and_then(|p| p.view()) {
                let r = self.call_next_all_dedup(lib, s, prio as u32, &mut buf, &view, dedup_mode);
                // `view` drops here strictly before `emit_compiled_batch_events` calls `sink`.
                (r.rc, r.states, r.raw_emitted, r.failed_action, r.paused_action)
            } else {
                let r = self.lib_next_all(lib, s, prio as u32, &mut buf);
                (r.rc, r.states, r.raw_emitted, r.failed_action, r.paused_action)
            }
        } else {
            let r = self.lib_next_all(lib, s, prio as u32, &mut buf);
            (r.rc, r.states, r.raw_emitted, r.failed_action, r.paused_action)
        };
        if rc == OK || (rc == STOP && paused_action.is_none()) {
            if self.paranoid {
                if let Err(e) = self.cross_check_fused(s, prio, self.action_count(), true, &buf) {
                    return Some(Err(e));
                }
            }
            return Some(self.emit_compiled_batch_events(buf, s.level + 1, None, sink).map(|_| ()));
        }
        // Either the live word budget paused at action `k` (truncating any
        // speculative partial batch of `k`), or action `k` bailed out (`rc < 0`,
        // likewise truncating `k`): in both cases `buf` holds the exact prefix `0..k`.
        let (k, store_full) = if let Some(k) = paused_action {
            if !self.fused_budget_paused.load(Ordering::Relaxed) {
                self.fused_budget_paused.store(true, Ordering::Relaxed);
            }
            let discarded = raw_emitted.saturating_sub(states) as u64;
            if discarded > 0 {
                self.fused_discarded_emits.fetch_add(discarded, Ordering::Relaxed);
            }
            (k as usize, false)
        } else {
            (failed_action.unwrap_or(0) as usize, has_store && tlx_layout::store::take_full_hit())
        };
        if self.paranoid {
            if let Err(e) = self.cross_check_fused(s, prio, k, false, &buf) {
                return Some(Err(e));
            }
        }
        let go = match self.emit_compiled_batch_events(buf, s.level + 1, None, sink) {
            Ok(go) => go,
            Err(e) => return Some(Err(e)),
        };
        // Drain any buffered earlier-action successors (e.g. in `PipeRing`)
        // before deciding whether to replay remaining actions `k..n`.
        if !go || !sink(SuccessorEvent::Flush) {
            return Some(Ok(()));
        }
        if store_full {
            return Some(Err(self.store_full_error()));
        }
        Some(self.sweep_actions_dedup(s, k..self.action_count(), true, probe, sink))
    }

    /// Per-action successor sweep supporting optional read-only `FpSet`
    /// duplicate pre-filtering (`probe` is re-acquired per action and dropped
    /// strictly before `sink`), tau-confluence action prioritization, and
    /// inter-action `Flush` when `drain_actions` is set.
    pub(super) fn sweep_actions_dedup(
        &self,
        s: &EState,
        actions: std::ops::Range<usize>,
        drain_actions: bool,
        probe: Option<FpProbe<'_>>,
        sink: &mut dyn FnMut(SuccessorEvent<EState>) -> bool,
    ) -> Result<(), ModelError> {
        if probe.is_none() || !self.dedup_mode().is_active() {
            return tlx_runtime::model::sweep_actions_pipelined(self, s, actions, drain_actions, sink);
        }
        let prio = self.prioritized_action_count();
        let end = actions.end;
        for i in actions {
            let mut emitted = false;
            let go = self.action_successors_events(s, i as u32, probe, &mut |ev| {
                if matches!(ev, SuccessorEvent::Emit(_, _) | SuccessorEvent::Filtered { count: 1.., .. }) {
                    emitted = true;
                }
                sink(ev)
            })?;
            if !go || (i < prio && emitted) {
                break;
            }
            if drain_actions && i + 1 < end && !sink(SuccessorEvent::Flush) {
                break;
            }
        }
        Ok(())
    }

    /// GC-aware ordered emission of compiled successors: finishes and delivers
    /// states one at a time in order, retrying fingerprinting (VIEW/SYMMETRY)
    /// in place across `GcEvent::Collect` without re-running the action.
    /// Releases captured `PrintT` output once the first state's fingerprinting
    /// succeeds (or immediately if the batch is empty).
    pub(super) fn emit_compiled_gc(
        &self,
        batch: BatchLease,
        level: u32,
        action: u32,
        mut pending_lines: Vec<String>,
        sink: &mut dyn FnMut(GcEvent<EState>) -> bool,
    ) -> Result<bool, ModelError> {
        if batch.is_empty() {
            if !pending_lines.is_empty() {
                self.base.ip.release_output(pending_lines);
            }
            return Ok(true);
        }
        if self.value_store().is_none() {
            for w in batch.iter() {
                let t = match self.finish_slice(w, level) {
                    Ok(t) => t,
                    Err(e) => {
                        if !pending_lines.is_empty() {
                            self.base.ip.release_output(pending_lines);
                        }
                        return Err(e);
                    }
                };
                if !pending_lines.is_empty() {
                    self.base.ip.release_output(std::mem::take(&mut pending_lines));
                }
                if !sink(GcEvent::Emit(t, action)) {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        // Fast path for the common 1-successor action: zero `PENDING_EMIT`
        // touches unless fingerprinting actually hits `StoreFull`.
        if batch.len() == 1 {
            match self.finish_slice(batch.get(0), level) {
                Ok(t) => {
                    drop(batch);
                    if !pending_lines.is_empty() {
                        self.base.ip.release_output(pending_lines);
                    }
                    return Ok(sink(GcEvent::Emit(t, action)));
                }
                Err(e) if e.is_store_full() => {
                    return self.emit_compiled_gc_slow(batch, level, action, pending_lines, sink, Some(e));
                }
                Err(e) => {
                    if !pending_lines.is_empty() {
                        self.base.ip.release_output(pending_lines);
                    }
                    return Err(e);
                }
            }
        }
        self.emit_compiled_gc_slow(batch, level, action, pending_lines, sink, None)
    }

    #[cold]
    #[inline(never)]
    fn emit_compiled_gc_slow(
        &self,
        batch: BatchLease,
        level: u32,
        action: u32,
        mut pending_lines: Vec<String>,
        sink: &mut dyn FnMut(GcEvent<EState>) -> bool,
        mut first_full: Option<ModelError>,
    ) -> Result<bool, ModelError> {
        let guard = EmitGuard::push_batch(self.id, batch.into_batch());
        while let Some(w) = guard.peek_state() {
            let initial = match first_full.take() {
                Some(e) => Err(e),
                None => self.compute_compiled_fp(&w, level),
            };
            let fp = match initial {
                Ok(fp) => fp,
                Err(mut last) if last.is_store_full() => {
                    let mut finished = None;
                    for stage in StoreGcRetry::STAGES {
                        // State at `guard.cursor` remains rooted in `PENDING_EMIT`.
                        if !sink(GcEvent::Collect { force_drop_archive: stage.force_drop_archive }) {
                            return Ok(false);
                        }
                        let _fb = stage.transient_fallback.then(TransientFallbackScope::enter);
                        match self.compute_compiled_fp(&w, level) {
                            Ok(fp) => {
                                finished = Some(fp);
                                break;
                            }
                            Err(e2) if e2.is_store_full() => last = e2,
                            Err(e2) => {
                                if !pending_lines.is_empty() {
                                    self.base.ip.release_output(pending_lines);
                                }
                                return Err(e2);
                            }
                        }
                    }
                    match finished {
                        Some(fp) => fp,
                        None => return Err(last),
                    }
                }
                Err(e) => {
                    if !pending_lines.is_empty() {
                        self.base.ip.release_output(pending_lines);
                    }
                    return Err(e);
                }
            };
            let t = self.finish_with_fp(w, level, fp);
            guard.advance();
            if !pending_lines.is_empty() {
                self.base.ip.release_output(std::mem::take(&mut pending_lines));
            }
            if !sink(GcEvent::Emit(t, action)) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Encode one interpreter state `v`, retrying in place across
    /// `GcEvent::Collect` if `StoreFull` occurs without re-running the
    /// interpreter action. Returns `Ok(None)` if the search stopped during GC.
    fn encode_gc(&self, v: &VState, has_store: bool, sink: &mut dyn FnMut(GcEvent<EState>) -> bool) -> Result<Option<EState>, ModelError> {
        let mut last = match self.encode(v) {
            Ok(e) => return Ok(Some(e)),
            Err(e) if has_store && e.is_store_full() => e,
            Err(e) => return Err(e),
        };
        for stage in StoreGcRetry::STAGES {
            if !sink(GcEvent::Collect { force_drop_archive: stage.force_drop_archive }) {
                return Ok(None);
            }
            let _fb = stage.transient_fallback.then(TransientFallbackScope::enter);
            match self.encode(v) {
                Ok(e) => return Ok(Some(e)),
                Err(e) if e.is_store_full() => last = e,
                Err(e) => return Err(e),
            }
        }
        Err(last)
    }

    /// Successors of `s` by action `i` from the interpreter; false if
    /// exploration is to stop.
    pub(super) fn interpreted_successors(
        &self,
        s: &EState,
        i: usize,
        out: &mut dyn FnMut(EState, u32) -> bool,
    ) -> Result<bool, ModelError> {
        let mut go_on = true;
        let mut err = None;
        self.base.successors_of(&self.decode_current(s), i, &mut |t, act| match self.encode(&t) {
            Ok(e) => {
                if self.escaped(&e) {
                    if let Some(escape) = &self.escape {
                        escape.observe(&t.vals);
                    }
                }
                let go = out(e, act);
                go_on &= go;
                go
            }
            Err(e) => {
                err = Some(e);
                go_on = false;
                false
            }
        })?;
        match err {
            Some(e) => Err(e),
            None => Ok(go_on),
        }
    }

    /// GC-aware interpreted successors: runs `base.successors_of` once and
    /// encodes/delivers each successor strictly in order with in-place GC
    /// retries, keeping interpreter effects (`Print`, `TLCSet`, files) exact
    /// and preserving first-failure order.
    pub(super) fn interpreted_successors_gc(
        &self,
        s: &EState,
        i: usize,
        sink: &mut dyn FnMut(GcEvent<EState>) -> bool,
    ) -> Result<bool, ModelError> {
        let has_store = self.value_store().is_some();
        let mut go_on = true;
        let mut err = None;
        self.base.successors_of(&self.decode_current(s), i, &mut |t, act| match self.encode_gc(&t, has_store, sink) {
            Ok(Some(e)) => {
                if self.escaped(&e) {
                    if let Some(escape) = &self.escape {
                        escape.observe(&t.vals);
                    }
                }
                let go = sink(GcEvent::Emit(e, act));
                go_on &= go;
                go
            }
            Ok(None) => {
                go_on = false;
                false
            }
            Err(e) => {
                err = Some(e);
                go_on = false;
                false
            }
        })?;
        match err {
            Some(e) => Err(e),
            None => Ok(go_on),
        }
    }
}

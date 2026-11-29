//! Semantic fingerprints, VIEW evaluation and SYMMETRY reduction.

use std::cell::RefCell;

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::{InterpModel, StateVals};
use tlx_layout::permute::PermPlan;
use tlx_layout::store::{cmp_tlc_permuted_pin, handle_orbit_facts_pin, ExplicitAtomMap};
use tlx_layout::Shape;
use tlx_native::fp_words;
use tlx_runtime::stats::{self, C, T};
use tlx_runtime::{Model, ModelError};
use tlx_value::Value;

use super::symmetry::{
    apply_factor_img, choose_least_factor_img, orbit_fp, orbit_fp_explicit, orbit_fp_factorized, FactorSymmetry, RefDigests,
    SymmetryEngine, SymmetryPlans,
};
use super::view::{CompiledView, ProjectedView};
use super::{EState, EncModel, View};
use crate::paranoid::{mismatch, state_list};

/// How an `EncModel` fingerprints its states.
#[allow(clippy::large_enum_variant)] // one per model; boxing only adds an indirection on the fingerprint path
pub(super) enum Fingerprint {
    /// `fp_words` of the encoding (no VIEW or SYMMETRY).
    Words,
    /// SYMMETRY on encodings: factorized partition-refinement or explicit
    /// per-element plans (`orbit_fp`, comparing variables in `order`,
    /// narrowest first). When `check_tlc_errors` is set (a full-retention
    /// bijective tuple `VIEW` whose layout contains `Dyn`/`Ref` or non-safe
    /// shapes), states that fail the fast orbit-safety check verify TLC
    /// comparability before hashing so incomparable-value errors match TLC.
    Symmetry { engine: SymmetryEngine, order: Vec<usize>, check_tlc_errors: bool },
    /// VIEW computed into an encoding: the fingerprint is that of the
    /// VIEW's encoding.
    View(View),
    /// VIEW with SYMMETRY: the fingerprint of the VIEW (as in `View`) of
    /// the least state of the orbit in TLC's value order (`order` = TLC's
    /// variable order), chosen directly on encoded words (`LayoutNode::cmp_tlc_words`)
    /// with fallback to `InterpModel::least_factor_perm` / `least_perm` when a
    /// compared variable cannot be ordered on words.
    SymView { engine: SymmetryEngine, order: Vec<usize>, view: View },
    /// By value: the interpreter's (reduced) fingerprint, for a VIEW or
    /// SYMMETRY not handled on encodings (states are decoded for it).
    Values,
}

const DYN_ORBIT_CACHE_SLOTS: usize = 1024;

thread_local! {
    /// Scratch buffers of `EncModel::view_fp`: the extended state and the
    /// VIEW's encoding.
    static VIEW_BUF: RefCell<(Vec<u64>, Vec<u64>)> = const { RefCell::new((Vec::new(), Vec::new())) };
    /// Scratch buffers of `sym_view_fp`: the best permuted encoding so far,
    /// the candidate permutation's encoding, and the winning factorized image.
    static PERM_BUF: RefCell<(Vec<u64>, Vec<u64>, Vec<u16>)> = const { RefCell::new((Vec::new(), Vec::new(), Vec::new())) };
    /// Direct-mapped `(group_id, dyn_handle) -> orbit_cmp_safe` cache (Dyn
    /// handles are process-global and immutable; `group_id != 0`, CODE-11).
    static DYN_ORBIT_CACHE: RefCell<[(u64, u64, bool); DYN_ORBIT_CACHE_SLOTS]> =
        const { RefCell::new([(0, 0, false); DYN_ORBIT_CACHE_SLOTS]) };
}

/// Cached orbit-comparison safety for a trusted published `Dyn` handle of state
/// variable `var_idx` under symmetry group `group_id`.
///
/// # Safety
/// `h` must be a valid published `Dyn` handle (`dynval::lookup_unchecked`).
unsafe fn dyn_is_orbit_cmp_safe(group_id: u64, var_idx: usize, h: u64, base: &InterpModel) -> bool {
    debug_assert_ne!(group_id, 0);
    let has_int_layout = base.scalarset_layouts().and_then(|ls| ls.get(var_idx)).is_some_and(|l| l.has_int_key());
    if has_int_layout {
        // SAFETY: caller upholds `dynval::lookup_unchecked`'s publication contract.
        let v = unsafe { tlx_layout::dynval::lookup_unchecked(h) };
        return base.value_is_orbit_cmp_safe(var_idx, &v);
    }
    let slot = (tlx_base::hash::fmix64(h ^ group_id.rotate_left(23)) as usize) & (DYN_ORBIT_CACHE_SLOTS - 1);
    let hit = DYN_ORBIT_CACHE.with(|c| {
        let (gid, kh, safe) = c.borrow()[slot];
        (gid == group_id && kh == h).then_some(safe)
    });
    if let Some(safe) = hit {
        return safe;
    }
    // SAFETY: caller upholds `dynval::lookup_unchecked`'s publication contract.
    let v = unsafe { tlx_layout::dynval::lookup_unchecked(h) };
    let safe = base.value_is_orbit_cmp_safe(var_idx, &v);
    DYN_ORBIT_CACHE.with(|c| c.borrow_mut()[slot] = (group_id, h, safe));
    safe
}

impl EncModel {
    /// Fingerprint of a state given by its encoding (VIEW and SYMMETRY
    /// handled on encodings, if any).
    #[inline]
    pub(super) fn words_fp(&self, words: &[u64], level: u32) -> Result<u64, ModelError> {
        if stats::on() {
            return self.words_fp_counted(words, level);
        }
        self.words_fp_untimed(words, level)
    }

    /// `words_fp`, counted and timed for the statistics.
    #[inline(never)]
    fn words_fp_counted(&self, words: &[u64], level: u32) -> Result<u64, ModelError> {
        stats::count(C::Fingerprints, 1);
        let span = stats::span();
        let fp = self.words_fp_untimed(words, level);
        span.end(T::Fingerprint);
        fp
    }

    #[inline]
    fn words_fp_untimed(&self, words: &[u64], level: u32) -> Result<u64, ModelError> {
        if let Some(e) = &self.escape {
            if words.len() > self.layout.words {
                return self.escape_fp(e, words, level);
            }
        }
        match &self.fp {
            Fingerprint::View(v) => self.view_fp(v, words, level),
            Fingerprint::Symmetry { engine, order, check_tlc_errors } => {
                if *check_tlc_errors {
                    self.ensure_tlc_orbit_comparable(engine, words)?;
                }
                match engine {
                    SymmetryEngine::Factorized(fsym) => {
                        let fp = orbit_fp_factorized(fsym, &self.layout, words, self.sem.as_ref());
                        if self.paranoid {
                            let has_store = self.value_store().is_some();
                            if has_store {
                                tlx_layout::store::clear_full_hit();
                            }
                            self.check_factor_generators(fsym, words, Some(fp));
                            if has_store {
                                let _ = tlx_layout::store::take_full_hit();
                            }
                        }
                        Ok(fp)
                    }
                    SymmetryEngine::Explicit(plans) => {
                        let has_store = self.value_store().is_some();
                        if has_store {
                            tlx_layout::store::clear_full_hit();
                        }
                        if has_store && self.store_pressure() {
                            return self.symmetry_fp_values(&plans.group, order, words);
                        }
                        if self.paranoid {
                            self.check_permutations(&plans.group, words);
                            if has_store && tlx_layout::store::take_full_hit() {
                                return self.symmetry_fp_values(&plans.group, order, words);
                            }
                        }
                        let fp = orbit_fp_explicit(&plans.group, order, &self.layout, words, self.sem.as_ref(), None)?;
                        if has_store && tlx_layout::store::take_full_hit() {
                            // The failed insertion requested a collection: subsequent
                            // fingerprints take the digest path until it runs. Finish
                            // this one from decoded values instead of rematerializing
                            // the image on a retry.
                            return self.symmetry_fp_values(&plans.group, order, words);
                        }
                        Ok(fp)
                    }
                }
            }
            Fingerprint::SymView { engine, order, view } => self.sym_view_fp(engine, order, view, words, level),
            Fingerprint::Words | Fingerprint::Values => Ok(match &self.sem {
                Some(sem) => sem.fp_state(&self.layout, words),
                None => fp_words(words),
            }),
        }
    }

    fn escape_fp(&self, e: &crate::enc::escape::Escape, words: &[u64], level: u32) -> Result<u64, ModelError> {
        let vals = e.codec.decode(words);
        match &self.fp {
            Fingerprint::View(v) => self.escape_view_fp(v, &vals, level),
            Fingerprint::SymView { view, .. } => {
                let least = self.base.least_state_in_orbit(&vals).inspect_err(|_| self.base.count_generated())?;
                let vals = least.unwrap_or(vals);
                self.escape_view_fp(view, &vals, level)
            }
            Fingerprint::Symmetry { engine, order, check_tlc_errors } => {
                if (*check_tlc_errors || self.base.has_view())
                    && !vals.iter().enumerate().all(|(i, v)| self.base.value_is_orbit_cmp_safe(i, v))
                {
                    let _ = self.base.least_state_in_orbit(&vals).inspect_err(|_| self.base.count_generated())?;
                }
                let key = e.codec.key(words);
                if key.len() == self.layout.words {
                    return orbit_fp(engine, order, &self.layout, &key, self.sem.as_ref(), None);
                }
                match engine {
                    SymmetryEngine::Factorized(_) => {
                        let canon = self.base.canonical_total_orbit(&vals, order)?;
                        let canon_vals = canon.as_deref().unwrap_or(&vals);
                        let canon_words = e.codec.encode(canon_vals).map_err(|x| ModelError::new(format!("escape store: {x:?}")))?;
                        Ok(fp_words(&e.codec.key(&canon_words)))
                    }
                    SymmetryEngine::Explicit(_) => {
                        let mut best = key;
                        for p in 0..self.base.symmetry_maps().len() {
                            let vals = self.escape_permute(&vals, p)?;
                            let words = e.codec.encode(&vals).map_err(|x| ModelError::new(format!("escape store: {x:?}")))?;
                            let key = e.codec.key(&words);
                            let cmp = order.iter().find_map(|&i| {
                                let r = self.layout.var_range(i);
                                let c = key[r.clone()].cmp(&best[r]);
                                let c = c.then_with(|| {
                                    key.get(self.layout.words + i).unwrap_or(&0).cmp(best.get(self.layout.words + i).unwrap_or(&0))
                                });
                                (c != std::cmp::Ordering::Equal).then_some(c)
                            });
                            if cmp == Some(std::cmp::Ordering::Less) {
                                best = key;
                            }
                        }
                        Ok(fp_words(&best))
                    }
                }
            }
            Fingerprint::Words => Ok(fp_words(&e.codec.key(words))),
            Fingerprint::Values => {
                let vals: Vec<_> = vals.into_iter().map(Some).collect();
                self.base.make_state_counted(&vals, level, "state").map(|s| s.fp).map_err(|x| self.base.error(x))
            }
        }
    }

    /// Apply SYMMETRY element `p` to decoded values the way the interpreter
    /// does: `permute_shared` keeps a value that the permutation does not
    /// change, including its function-domain representation (an interval
    /// domain stays an interval, not a rebuilt enumerated function). Rebuilding
    /// unchanged functions changes what `EXCEPT`/application do with
    /// non-integer keys.
    fn escape_permute(&self, vals: &[Value], p: usize) -> Result<Vec<Value>, ModelError> {
        let m = &self.base.symmetry_maps()[p];
        let layouts = self.base.scalarset_layouts();
        vals.iter()
            .enumerate()
            .map(|(i, v)| {
                let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&tlx_value::ScalarsetLayout::Plain);
                let res = if l.has_int_key() {
                    tlx_value::ops::permute_shared_with_layout(v, l, &|s| m.get(&s).cloned())
                } else {
                    tlx_value::ops::permute_shared(v, &|s| m.get(&s).cloned())
                };
                res.map(|image| image.unwrap_or_else(|| v.clone())).map_err(|x| self.base.error(x.into()))
            })
            .collect()
    }

    fn escape_view_fp(&self, v: &View, vals: &[Value], level: u32) -> Result<u64, ModelError> {
        let v = match v {
            View::Projected(p) => return self.projected_values_fp(p, vals, true),
            View::Compiled(c) => c,
        };
        let expr = self.base.view_expr().expect("VIEW");
        let val = self.base.ip.eval(expr, &Env::default(), &Ctx::state(vals, level)).and_then(|x| Ok(x.normalize()?)).map_err(|x| {
            self.base.count_generated();
            self.base.error(x)
        })?;
        let node = v.result_node();
        let mut out = vec![0; node.words()];
        if node.encode_semantic(&val, &mut out).is_err() {
            return tlx_layout::store::digest_of_value(&val)
                .map(|d| fp_words(&[u64::MAX, d]))
                .map_err(|x| ModelError::new(format!("escape VIEW: {x:?}")));
        }
        Ok(self.hash_view_words(v, &out))
    }

    fn hash_view_words(&self, v: &CompiledView, words: &[u64]) -> u64 {
        if let Some(orbit) = &v.orbit {
            return orbit.fingerprint(words);
        }
        match &self.sem {
            Some(sem) => sem.fp_view(v.result_node(), words),
            None => fp_words(words),
        }
    }

    /// Fast per-state check that TLC orbit comparison on `words` cannot raise
    /// an incomparable-value error (used when a bijective full-retention tuple
    /// `VIEW` reduced to `Fingerprint::Symmetry` on a layout containing `Ref`,
    /// `Dyn`, or non-safe shapes).
    fn state_is_orbit_cmp_safe(&self, engine: &SymmetryEngine, words: &[u64]) -> bool {
        if !engine.is_kind_preserving() {
            return false;
        }
        let mut pin = None;
        let group_id = engine.id();
        let is_moved = |a: tlx_value::SymAtom| engine.is_moved(a);
        let var_layouts = self.base.scalarset_layouts();
        for i in 0..self.layout.vars.len() {
            let node = self.layout.node(i);
            if !node.has_dyn_or_ref() && node.is_orbit_cmp_safe() {
                continue;
            }
            if !node.has_dyn() && node.is_orbit_cmp_safe_modulo_ref() {
                if var_layouts.and_then(|ls| ls.get(i)).is_some_and(|l| l.has_int_key()) {
                    return false;
                }
                let Some(sem) = &self.sem else { return false };
                let refs = &sem.state[sem.var_refs[i].clone()];
                if !refs.is_empty() {
                    let Some(store) = &sem.store else { return false };
                    let p = pin.get_or_insert_with(|| store.pin());
                    for &off in refs {
                        if !handle_orbit_facts_pin(p, group_id, words[off], &is_moved).orbit_cmp_safe {
                            return false;
                        }
                    }
                }
                continue;
            }
            if matches!(self.layout.vars[i], Shape::Dyn) {
                let h = words[self.layout.offsets[i]];
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                if !unsafe { dyn_is_orbit_cmp_safe(group_id, i, h, &self.base) } {
                    return false;
                }
                continue;
            }
            if matches!(self.layout.vars[i], Shape::Union(_)) {
                let arm_idx = words[self.layout.offsets[i]] as usize;
                if node.union_arm(arm_idx).is_some_and(|arm| !arm.has_dyn_or_ref() && arm.is_orbit_cmp_safe()) {
                    continue;
                }
            }
            return false;
        }
        true
    }

    /// Ensure TLC orbit comparison on `words` does not raise an evaluation
    /// error; fast-pathed when `state_is_orbit_cmp_safe` succeeds, falling back
    /// to `InterpModel`'s exact fallible orbit walk otherwise.
    fn ensure_tlc_orbit_comparable(&self, engine: &SymmetryEngine, words: &[u64]) -> Result<(), ModelError> {
        if self.state_is_orbit_cmp_safe(engine, words) {
            if self.paranoid {
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                let vals = unsafe { self.layout.decode_state_unchecked(words) };
                if let Err(e) = self.base.least_state_in_orbit(&vals) {
                    mismatch(format_args!(
                        "bijective tuple VIEW orbit-safety check missed TLC comparison error on state\n{}\ninterpreter: Err({e:?})",
                        state_list(&self.base, std::slice::from_ref(&vals))
                    ));
                }
            }
            return Ok(());
        }
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let decode = |i: usize| unsafe { self.layout.node(i).decode_unchecked(&words[self.layout.offsets[i]..]) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        match engine {
            SymmetryEngine::Factorized(_) => {
                let _ = self.base.least_factor_perm(&mut vals).inspect_err(|_| self.base.count_generated())?;
            }
            SymmetryEngine::Explicit(_) => {
                let _ = self.base.least_perm(&mut vals).inspect_err(|_| self.base.count_generated())?;
            }
        }
        Ok(())
    }

    /// Fingerprint of the VIEW of the least state of the SYMMETRY orbit of
    /// the state `words` (see `Fingerprint::SymView`).
    fn sym_view_fp(&self, engine: &SymmetryEngine, order: &[usize], v: &View, words: &[u64], level: u32) -> Result<u64, ModelError> {
        match engine {
            SymmetryEngine::Factorized(fsym) => self.sym_view_fp_factorized(fsym, order, v, words, level),
            SymmetryEngine::Explicit(plans) => self.sym_view_fp_explicit(plans, order, v, words, level),
        }
    }

    /// Replace any `Shape::Ref` handle slots in variable `var`'s encoded slice `dst`
    /// with their semantic store digests.
    fn digest_var_refs(&self, var: usize, dst: &mut [u64]) {
        let Some(sem) = &self.sem else { return };
        let refs = &sem.state[sem.var_refs[var].clone()];
        if refs.is_empty() {
            return;
        }
        let Some(store) = &sem.store else { return };
        let var_lo = self.layout.offsets[var];
        let pin = store.pin();
        for &ro in refs {
            dst[ro - var_lo] = pin.digest(dst[ro - var_lo]);
        }
    }

    /// Canonical fingerprint of a projected variable-tuple `VIEW` after
    /// applying factorized image `img`, writing `Ref` semantic digests directly
    /// (`apply_orbit_unchecked`) without freezing permuted images into `Store`.
    /// Returns `None` if a rare `Ref`+`Dyn` fallback hit store pressure.
    fn projected_view_permuted_factor_fp(&self, fsym: &FactorSymmetry, p: &ProjectedView, img: &[u16], words: &[u64]) -> Option<u64> {
        VIEW_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let out = &mut b.1;
            out.resize(p.words, 0);
            let mut off = 0usize;
            for &var in &p.vars {
                let r = self.layout.var_range(var);
                let w = r.len();
                let plan = &fsym.plans[var];
                let node = self.layout.node(var);
                if plan.is_identity() {
                    out[off..off + w].copy_from_slice(&words[r]);
                    self.digest_var_refs(var, &mut out[off..off + w]);
                    if node.has_dynamic_witness() {
                        node.canonicalize_words(&mut out[off..off + w]);
                    }
                } else if node.has_ref() && !node.has_dyn() {
                    // `apply_orbit_unchecked` writes `Ref` digests directly (zero Store::freeze)
                    // and zeroes trailing dynamic witness / key_variants words; without `Dyn`
                    // slots this matches `projected_view_fp` bit-for-bit.
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_orbit_unchecked(&fsym.fg, img, &words[r], &mut out[off..off + w]) };
                    if node.has_dynamic_witness() {
                        node.canonicalize_orbit_words(&mut out[off..off + w]);
                    }
                } else {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_unchecked(&fsym.fg, img, &words[r], &mut out[off..off + w]) };
                    if node.has_ref() {
                        if tlx_layout::store::take_full_hit() {
                            return None;
                        }
                        self.digest_var_refs(var, &mut out[off..off + w]);
                    }
                    if node.has_dynamic_witness() {
                        node.canonicalize_words(&mut out[off..off + w]);
                    }
                }
                off += w;
            }
            Some(fp_words(out))
        })
    }

    /// Canonical fingerprint of a projected variable-tuple `VIEW` after
    /// applying explicit symmetry element `bp`, digesting permuted `Ref` slots
    /// without freezing them into the value store. Returns `Ok(None)` if a
    /// nested `Ref` permutation hit store pressure.
    fn projected_view_permuted_explicit_fp(
        &self,
        plans: &SymmetryPlans,
        p: &ProjectedView,
        bp: usize,
        words: &[u64],
    ) -> Result<Option<u64>, ModelError> {
        let perm_map = &self.base.symmetry_maps()[bp];
        let perm_plans = &plans.group[bp];
        VIEW_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let out = &mut b.1;
            out.resize(p.words, 0);
            let mut off = 0usize;
            for &var in &p.vars {
                let r = self.layout.var_range(var);
                let w = r.len();
                let plan = &perm_plans[var];
                let node = self.layout.node(var);
                if matches!(self.layout.vars[var], Shape::Ref(_)) && !plan.is_identity() {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    let val = unsafe { node.decode_unchecked(&words[r]) };
                    let layout = self.base.scalarset_layouts().and_then(|ls| ls.get(var)).unwrap_or(&tlx_value::ScalarsetLayout::Plain);
                    let permuted = if layout.has_int_key() {
                        tlx_value::ops::permute_shared_with_layout(&val, layout, &|s| perm_map.get(&s).cloned())
                    } else {
                        tlx_value::ops::permute_shared(&val, &|s| perm_map.get(&s).cloned())
                    }
                    .map_err(|e| ModelError::new(format!("permute Ref variable: {e:?}")))?;
                    let vref = permuted.as_ref().unwrap_or(&val);
                    out[off] =
                        tlx_layout::store::digest_of_value(vref).map_err(|e| ModelError::new(format!("value store digest: {e:?}")))?;
                } else if plan.is_identity() {
                    out[off..off + w].copy_from_slice(&words[r]);
                    self.digest_var_refs(var, &mut out[off..off + w]);
                    if node.has_dynamic_witness() {
                        node.canonicalize_words(&mut out[off..off + w]);
                    }
                } else {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_unchecked(&words[r], &mut out[off..off + w]) };
                    if node.has_ref() && tlx_layout::store::take_full_hit() {
                        return Ok(None);
                    }
                    self.digest_var_refs(var, &mut out[off..off + w]);
                    if node.has_dynamic_witness() {
                        node.canonicalize_words(&mut out[off..off + w]);
                    }
                }
                off += w;
            }
            Ok(Some(fp_words(out)))
        })
    }

    fn sym_view_fp_factorized(
        &self,
        fsym: &FactorSymmetry,
        order: &[usize],
        v: &View,
        words: &[u64],
        level: u32,
    ) -> Result<u64, ModelError> {
        let has_store = self.value_store().is_some();
        if has_store && self.store_pressure() {
            return self.sym_view_fp_values(v, words, level);
        }
        if has_store {
            tlx_layout::store::clear_full_hit();
        }
        if self.paranoid {
            self.check_factor_generators(fsym, words, None);
            if has_store && tlx_layout::store::take_full_hit() {
                return self.sym_view_fp_values(v, words, level);
            }
        }
        let mut store_full = false;
        let word_res = PERM_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let (best_buf, _, img_buf) = &mut *b;
            let non_id = choose_least_factor_img(fsym, order, &self.layout, words, img_buf)?;
            if !non_id {
                if self.paranoid {
                    self.check_sym_view_least_state(words, false, best_buf);
                }
                return Some(self.view_fp(v, words, level));
            }
            if !self.paranoid {
                if let View::Projected(p) = v {
                    return match self.projected_view_permuted_factor_fp(fsym, p, img_buf, words) {
                        Some(fp) => Some(Ok(fp)),
                        None => {
                            store_full = true;
                            None
                        }
                    };
                }
            }
            apply_factor_img(fsym, &self.layout, img_buf, words, best_buf);
            if has_store && tlx_layout::store::take_full_hit() {
                store_full = true;
                return None;
            }
            if self.paranoid {
                self.check_sym_view_least_state(words, true, best_buf);
            }
            let fp = self.view_fp(v, best_buf, level);
            if self.paranoid {
                if let (Ok(want), View::Projected(p)) = (&fp, v) {
                    if let Some(got) = self.projected_view_permuted_factor_fp(fsym, p, img_buf, words) {
                        if got != *want {
                            mismatch(format_args!(
                                "VIEW+SYMMETRY projected_view_permuted_factor_fp mismatch: direct {got:#018x} != full {want:#018x}"
                            ));
                        }
                    }
                }
            }
            Some(fp)
        });
        if store_full {
            return self.sym_view_fp_values(v, words, level);
        }
        if let Some(fp) = word_res {
            return fp;
        }
        // Fallback: decode variables lazily and delegate to `InterpModel::least_factor_perm`
        // (already factorized in `tlx-eval` and supports arbitrary group orders).
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let decode = |i: usize| unsafe { self.layout.node(i).decode_unchecked(&words[self.layout.offsets[i]..]) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        let least = self.base.least_factor_perm(&mut vals).inspect_err(|_| self.base.count_generated())?;
        drop(vals);
        let Some(img) = least else {
            return self.view_fp(v, words, level);
        };
        if !self.paranoid {
            if let View::Projected(p) = v {
                return match self.projected_view_permuted_factor_fp(fsym, p, &img, words) {
                    Some(fp) => Ok(fp),
                    None => self.sym_view_fp_values(v, words, level),
                };
            }
        }
        PERM_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let buf = &mut b.0;
            apply_factor_img(fsym, &self.layout, &img, words, buf);
            if has_store && tlx_layout::store::take_full_hit() {
                return self.sym_view_fp_values(v, words, level);
            }
            self.view_fp(v, buf, level)
        })
    }

    fn sym_view_fp_explicit(&self, plans: &SymmetryPlans, order: &[usize], v: &View, words: &[u64], level: u32) -> Result<u64, ModelError> {
        let group = &plans.group;
        let has_store = self.value_store().is_some();
        if has_store && self.store_pressure() {
            // Completing the winning permutation interns a permuted copy of
            // every `Ref` variable. When the live store is already close to
            // the budget, that allocation cannot fit after reclamation and
            // every retry rematerializes it; choose and evaluate the
            // representative on decoded values and fingerprint only the VIEW
            // result instead.
            return self.sym_view_fp_values(v, words, level);
        }
        if has_store {
            tlx_layout::store::clear_full_hit();
        }
        if self.paranoid {
            self.check_permutations(group, words);
            if has_store && tlx_layout::store::take_full_hit() {
                return self.sym_view_fp_values(v, words, level);
            }
        }
        let direct_projected = !self.paranoid && matches!(v, View::Projected(_));
        let mut store_full = false;
        let word_res = PERM_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let (best_buf, cand_buf, _) = &mut *b;
            let least = self.least_perm_words(plans, order, words, !direct_projected, best_buf, cand_buf)?;
            if direct_projected {
                return match least {
                    None => Some(self.view_fp(v, words, level)),
                    Some(bp) => match v {
                        View::Projected(p) => match self.projected_view_permuted_explicit_fp(plans, p, bp, words) {
                            Ok(Some(fp)) => Some(Ok(fp)),
                            Ok(None) => {
                                store_full = true;
                                None
                            }
                            Err(e) => Some(Err(e)),
                        },
                        View::Compiled(_) => unreachable!(),
                    },
                };
            }
            // Completing the chosen representative permutes its remaining
            // variables, which may intern value-store images. A full store
            // keeps the old handle in the encoding, so retry after reclamation
            // instead of fingerprinting a partially permuted state.
            if has_store && tlx_layout::store::take_full_hit() {
                store_full = true;
                return None;
            }
            if self.paranoid {
                self.check_sym_view_least(group, words, least, best_buf);
            }
            let fp = match least {
                None => self.view_fp(v, words, level),
                Some(_) => self.view_fp(v, best_buf, level),
            };
            if self.paranoid {
                if let (Ok(want), Some(bp), View::Projected(p)) = (&fp, least, v) {
                    if let Ok(Some(got)) = self.projected_view_permuted_explicit_fp(plans, p, bp, words) {
                        if got != *want {
                            mismatch(format_args!(
                                "VIEW+SYMMETRY projected_view_permuted_explicit_fp mismatch: direct {got:#018x} != full {want:#018x}"
                            ));
                        }
                    }
                }
            }
            Some(fp)
        });
        if store_full {
            // The failed insertion requested a collection; subsequent
            // fingerprints take the value path until it runs. Finish this one
            // on decoded values instead of rematerializing the permutation.
            return self.sym_view_fp_values(v, words, level);
        }
        if let Some(fp) = word_res {
            return fp;
        }
        // Fallback: decode variables lazily and delegate to `InterpModel::least_perm`.
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let decode = |i: usize| unsafe { self.layout.node(i).decode_unchecked(&words[self.layout.offsets[i]..]) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        let least = self.base.least_perm(&mut vals).inspect_err(|_| self.base.count_generated())?;
        drop(vals);
        let Some(p) = least else {
            return self.view_fp(v, words, level);
        };
        if !self.paranoid {
            if let View::Projected(proj) = v {
                return match self.projected_view_permuted_explicit_fp(plans, proj, p, words)? {
                    Some(fp) => Ok(fp),
                    None => self.sym_view_fp_values(v, words, level),
                };
            }
        }
        PERM_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let buf = &mut b.0;
            buf.resize(words.len(), 0);
            for (i, plan) in group[p].iter().enumerate() {
                let r = self.layout.var_range(i);

                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                unsafe { plan.apply_unchecked(&words[r.clone()], &mut buf[r]) };
            }
            if has_store && tlx_layout::store::take_full_hit() {
                return self.sym_view_fp_values(v, words, level);
            }
            self.view_fp(v, buf, level)
        })
    }

    /// `Fingerprint::Symmetry` under persistent value-store pressure (or
    /// after an interning attempt failed): compare and hash the same canonical
    /// words, but take each permuted top-level `Ref` variable's digest from its
    /// decoded value instead of interning the image.
    fn symmetry_fp_values(&self, group: &[Vec<PermPlan>], order: &[usize], words: &[u64]) -> Result<u64, ModelError> {
        let digests = RefDigests::new(&self.layout, words, self.base.symmetry_maps(), self.base.scalarset_layouts());
        orbit_fp_explicit(group, order, &self.layout, words, self.sem.as_ref(), Some(&digests))
    }

    /// `SymView` fingerprint under persistent value-store pressure: select the
    /// least state of the SYMMETRY orbit on decoded values (the interpreter's
    /// selection), evaluate the VIEW there, and fingerprint only the VIEW's
    /// encoding. The encoded-word path would intern a permuted copy of every
    /// `Ref` variable before the VIEW is even evaluated.
    fn sym_view_fp_values(&self, v: &View, words: &[u64], level: u32) -> Result<u64, ModelError> {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        let least = self.base.least_state_in_orbit(&vals)?;
        let vals = least.unwrap_or(vals);
        self.view_values_fp(v, &vals, level)
    }

    /// The VIEW fingerprint of decoded values. A VIEW result with `Ref`
    /// positions is encoded with their semantic digests instead of interning
    /// the permuted values, producing exactly the canonical words
    /// `SemFp::fp_view` would hash for the handle encoding.
    fn view_values_fp(&self, v: &View, vals: &[Value], level: u32) -> Result<u64, ModelError> {
        let v = match v {
            View::Projected(p) => return self.projected_values_fp(p, vals, self.escape.is_some()),
            View::Compiled(c) => c,
        };
        let digest_refs = self.sem.as_ref().is_some_and(|s| !s.view.is_empty()) && v.orbit.is_none();
        if !digest_refs {
            return match self.view_encoded(v, vals, level)? {
                ViewEncoded::Words(w) => Ok(self.hash_view_words(v, &w)),
                ViewEncoded::Digest(d) => Ok(fp_words(&[u64::MAX, d])),
            };
        }
        let val = self.view_value(vals, level)?;
        let node = v.result_node();
        let mut out = vec![0u64; node.words()];
        if node.encode_ref_digested(&val, &mut out).is_err() {
            // The value does not fit its inferred shape (or escape mode is
            // active): fall back to the ordinary encoder and its conventions.
            return match self.view_encoded(v, vals, level)? {
                ViewEncoded::Words(w) => Ok(self.hash_view_words(v, &w)),
                ViewEncoded::Digest(d) => Ok(fp_words(&[u64::MAX, d])),
            };
        }
        // The `Ref` positions already hold their semantic digests; only the
        // trailing dynamic witness words remain to be canonicalized.
        if node.has_dynamic_witness() {
            node.canonicalize_words(&mut out);
        }
        Ok(fp_words(&out))
    }

    /// Canonical fingerprint of a projected variable-tuple `VIEW` from decoded
    /// state values. Matches `projected_view_fp` bit-for-bit whenever every
    /// retained variable fits its inline layout, and avoids interning `Ref`
    /// handles into the value store. When `allow_outlier` is set (escape mode),
    /// retained variables that do not fit inline carry their semantic digest in
    /// a fixed suffix slot (`p.words + idx`).
    fn projected_values_fp(&self, p: &ProjectedView, vals: &[Value], allow_outlier: bool) -> Result<u64, ModelError> {
        let mut out = vec![0u64; p.words + p.vars.len()];
        let mut off = 0usize;
        let mut outlier = false;
        let store = self.sem.as_ref().and_then(|s| s.store.as_ref());
        for (idx, &var) in p.vars.iter().enumerate() {
            let node = self.layout.node(var);
            let w = node.words();
            let slot = &mut out[off..off + w];
            let encoded = if allow_outlier {
                let ok = node.encode_semantic(&vals[var], slot).is_ok();
                if ok && !p.ref_offsets.is_empty() {
                    if let Some(store) = store {
                        let pin = store.pin();
                        for &ro in &p.ref_offsets {
                            if (off..off + w).contains(&ro) {
                                out[ro] = pin.digest(out[ro]);
                            }
                        }
                    }
                }
                ok
            } else if node.encode_ref_digested(&vals[var], slot).is_ok() {
                if node.has_dynamic_witness() {
                    node.canonicalize_words(slot);
                }
                true
            } else {
                false
            };
            if !encoded {
                if !allow_outlier {
                    return Err(Self::record_miss(&self.miss, var, vals[var].clone()));
                }
                out[off..off + w].fill(0);
                outlier = true;
                out[p.words + idx] =
                    tlx_layout::store::digest_of_value(&vals[var]).map_err(|x| ModelError::new(format!("escape VIEW: {x:?}")))?;
            }
            off += w;
        }
        if !outlier {
            out.truncate(p.words);
        }
        Ok(fp_words(&out))
    }

    /// Whether an interning attempt already failed and the store is waiting
    /// for its next collection (or a retry escalated to the transient
    /// fallback). Fingerprints then avoid rematerializing permutation images
    /// until the store has been reclaimed.
    fn store_pressure(&self) -> bool {
        Self::transient_fallback() || self.value_store().is_some_and(|s| s.needs_gc())
    }

    /// Select the TLC-least orbit representative directly on encoded words,
    /// visiting the permutations in `sym_plans.visit` (the interpreter's
    /// fallible order, so the first incomparable pair is the same in both
    /// tiers) and comparing variables in `order` (TLC's variable order),
    /// permuting each non-`Ref` variable lazily only while earlier variables
    /// tie and comparing top-level `Shape::Ref` slots on the pinned `Store`
    /// without freezing losing permutations.
    ///
    /// Returns `Some(None)` if `words` itself is least, `Some(Some(p))` if
    /// `sym_plans.group[p]` is least (with the full permuted encoding written
    /// into `best_buf` when `materialize` is set), or `None` if any compared
    /// variable could not be ordered on words (`Dyn`, incomparable union arms,
    /// incomparable `Ref` values, etc.) and must fall back to
    /// `InterpModel::least_perm`.
    fn least_perm_words(
        &self,
        sym_plans: &SymmetryPlans,
        order: &[usize],
        words: &[u64],
        materialize: bool,
        best_buf: &mut Vec<u64>,
        cand_buf: &mut Vec<u64>,
    ) -> Option<Option<usize>> {
        debug_assert_eq!(order.len(), self.layout.vars.len());
        let group = &sym_plans.group;
        let id_atom_map = ExplicitAtomMap::identity();
        let is_moved = |a: tlx_value::SymAtom| sym_plans.moved_keys.binary_search(&a.compact_key()).is_ok();
        best_buf.resize(words.len(), 0);
        cand_buf.resize(words.len(), 0);
        let mut best: Option<usize> = None;
        let mut best_computed: usize = 0;
        let mut ref_deferred = false;

        'perm: for &pi in &sym_plans.visit {
            let plans = &group[pi];
            for (k, &i) in order.iter().enumerate() {
                let r = self.layout.var_range(i);
                let plan_id = plans[i].is_identity();
                let node = self.layout.node(i);
                if !node.has_dyn_or_ref() && plan_id && best.is_none_or(|bp| group[bp][i].is_identity()) {
                    // Identity vs identity on a non-Dyn/Ref variable is always Equal.
                    if best.is_some() && k == best_computed {
                        best_buf[r.clone()].copy_from_slice(&words[r]);
                        best_computed += 1;
                    }
                    continue;
                }
                if node.has_dyn() {
                    return None;
                }
                if node.has_ref() {
                    // Compare top-level `Shape::Ref` directly on the pinned Store
                    // without freezing losing permutations; defer materializing
                    // the winning `Ref` image until after the loop.
                    if !sym_plans.kind_preserving || self.base.scalarset_layouts().and_then(|ls| ls.get(i)).is_some_and(|l| l.has_int_key())
                    {
                        return None;
                    }
                    let Shape::Ref(store) = &self.layout.vars[i] else { return None };
                    let cand_map = sym_plans.atom_maps[pi].as_ref()?;
                    let best_map = match best {
                        None => &id_atom_map,
                        Some(bp) => sym_plans.atom_maps[bp].as_ref()?,
                    };
                    let h = words[r.start];
                    let pin = store.pin();
                    let facts = handle_orbit_facts_pin(&pin, sym_plans.id, h, &is_moved);
                    if !facts.orbit_cmp_safe {
                        return None;
                    }
                    let ord = if !facts.has_moved {
                        std::cmp::Ordering::Equal
                    } else {
                        cmp_tlc_permuted_pin(&pin, h, cand_map, h, best_map).ok()?
                    };
                    ref_deferred = true;
                    if best.is_some() && k == best_computed {
                        best_computed += 1;
                    }
                    match ord {
                        std::cmp::Ordering::Greater => continue 'perm,
                        std::cmp::Ordering::Equal => continue,
                        std::cmp::Ordering::Less => {
                            for &j in &order[..k] {
                                if !self.layout.node(j).has_ref() && plans[j].is_identity() {
                                    let rj = self.layout.var_range(j);
                                    cand_buf[rj.clone()].copy_from_slice(&words[rj]);
                                }
                            }
                            std::mem::swap(best_buf, cand_buf);
                            best = Some(pi);
                            best_computed = k + 1;
                            continue 'perm;
                        }
                    }
                }
                let cand_var: &[u64] = if plan_id {
                    &words[r.clone()]
                } else {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plans[i].apply_unchecked(&words[r.clone()], &mut cand_buf[r.clone()]) };
                    &cand_buf[r.clone()]
                };
                let best_var: &[u64] = match best {
                    None => &words[r.clone()],
                    Some(bp) => {
                        if k == best_computed {
                            if group[bp][i].is_identity() {
                                best_buf[r.clone()].copy_from_slice(&words[r.clone()]);
                            } else {
                                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                                unsafe { group[bp][i].apply_unchecked(&words[r.clone()], &mut best_buf[r.clone()]) };
                            }
                            best_computed += 1;
                        }
                        &best_buf[r.clone()]
                    }
                };
                match node.cmp_tlc_words(cand_var, best_var)? {
                    std::cmp::Ordering::Greater => continue 'perm,
                    std::cmp::Ordering::Equal => {}
                    std::cmp::Ordering::Less => {
                        for &j in &order[..=k] {
                            if !self.layout.node(j).has_ref() && plans[j].is_identity() {
                                let rj = self.layout.var_range(j);
                                cand_buf[rj.clone()].copy_from_slice(&words[rj]);
                            }
                        }
                        std::mem::swap(best_buf, cand_buf);
                        best = Some(pi);
                        best_computed = k + 1;
                        continue 'perm;
                    }
                }
            }
        }

        if materialize {
            if let Some(bp) = best {
                if ref_deferred {
                    for &i in &order[..best_computed] {
                        if self.layout.node(i).has_ref() {
                            let r = self.layout.var_range(i);
                            if group[bp][i].is_identity() {
                                best_buf[r.clone()].copy_from_slice(&words[r]);
                            } else {
                                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                                unsafe { group[bp][i].apply_unchecked(&words[r.clone()], &mut best_buf[r]) };
                            }
                        }
                    }
                }
                for &i in &order[best_computed..] {
                    let r = self.layout.var_range(i);
                    if group[bp][i].is_identity() {
                        best_buf[r.clone()].copy_from_slice(&words[r]);
                    } else {
                        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                        unsafe { group[bp][i].apply_unchecked(&words[r.clone()], &mut best_buf[r]) };
                    }
                }
            }
        }
        Some(best)
    }

    /// Paranoid: word-level `least_perm_words` agrees with `InterpModel::least_perm`
    /// on the chosen orbit representative and its permuted words. Different
    /// permutation indices are fine when they select the same tied minimum:
    /// the compared state decides, while an evaluation error or a genuinely
    /// different representative is still a mismatch.
    fn check_sym_view_least(&self, group: &[Vec<PermPlan>], words: &[u64], word_least: Option<usize>, best_buf: &[u64]) {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let original = unsafe { self.layout.decode_state_unchecked(words) };
        let decode = |i: usize| unsafe { self.layout.node(i).decode_unchecked(&words[self.layout.offsets[i]..]) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        let want = self.base.least_perm(&mut vals);
        drop(vals);
        let interp_least = match want {
            Ok(p) => p,
            Err(e) => mismatch(format_args!(
                "VIEW+SYMMETRY least_perm on state\n{}\ninterpreter: Err({e:?})\ncompiled:    Ok({word_least:?})",
                state_list(&self.base, std::slice::from_ref(&original))
            )),
        };
        // The state the compiled walk selected: its permuted words, or `words`
        // itself for the identity.
        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
        let compiled = unsafe { self.layout.decode_state_unchecked(if word_least.is_some() { best_buf } else { words }) };
        // The state the interpreter selected: its permutation applied to the
        // original values (the identity leaves them unchanged).
        let interp = match interp_least {
            None => original.clone(),
            Some(p) => {
                let Some(perm) = self.base.symmetry_maps().get(p) else {
                    mismatch(format_args!(
                        "VIEW+SYMMETRY least_perm on state\n{}\ninterpreter selected permutation {p} beyond symmetry_maps()",
                        state_list(&self.base, std::slice::from_ref(&original))
                    ))
                };
                let mut out = Vec::with_capacity(original.len());
                let layouts = self.base.scalarset_layouts();
                for (i, v) in original.iter().enumerate() {
                    let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&tlx_value::ScalarsetLayout::Plain);
                    let res = if l.has_int_key() {
                        tlx_value::ops::permute_with_layout(v, l, &|s| perm.get(&s).cloned())
                    } else {
                        tlx_value::ops::permute(v, &|s| perm.get(&s).cloned())
                    };
                    match res {
                        Ok(x) => out.push(x),
                        Err(e) => mismatch(format_args!(
                            "VIEW+SYMMETRY least_perm on state\n{}\ninterpreter permutation {p}: {e:?}\ncompiled:    Ok({word_least:?})",
                            state_list(&self.base, std::slice::from_ref(&original))
                        )),
                    }
                }
                out
            }
        };
        if interp != compiled {
            mismatch(format_args!(
                "VIEW+SYMMETRY least_perm on state\n{}\ninterpreter ({interp_least:?}):\n{}\ncompiled ({word_least:?}):\n{}",
                state_list(&self.base, std::slice::from_ref(&original)),
                state_list(&self.base, std::slice::from_ref(&interp)),
                state_list(&self.base, std::slice::from_ref(&compiled))
            ));
        }
        if let Some(p) = word_least {
            let mut want_words = vec![0u64; words.len()];
            for (i, plan) in group[p].iter().enumerate() {
                let r = self.layout.var_range(i);
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                unsafe { plan.apply_unchecked(&words[r.clone()], &mut want_words[r]) };
            }
            if best_buf != want_words.as_slice() {
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                let st = unsafe { self.layout.decode_state_unchecked(words) };
                mismatch(format_args!(
                    "VIEW+SYMMETRY permuted words (perm {p}) on state\n{}\nexpected: {want_words:?}\ngot:      {best_buf:?}",
                    state_list(&self.base, &[st])
                ));
            }
        }
    }

    /// Paranoid: factorized word-level `SymView` agrees with
    /// `InterpModel::least_state_in_orbit` for any group order (including `|G| > 720`).
    fn check_sym_view_least_state(&self, words: &[u64], non_id: bool, best_buf: &[u64]) {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let original = unsafe { self.layout.decode_state_unchecked(words) };
        let interp = match self.base.least_state_in_orbit(&original) {
            Ok(Some(v)) => v,
            Ok(None) => original.clone(),
            Err(e) => mismatch(format_args!(
                "VIEW+SYMMETRY least_state_in_orbit on state\n{}\ninterpreter: Err({e:?})\ncompiled:    Ok(non_id={non_id})",
                state_list(&self.base, std::slice::from_ref(&original))
            )),
        };
        // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
        let compiled = unsafe { self.layout.decode_state_unchecked(if non_id { best_buf } else { words }) };
        if interp != compiled {
            mismatch(format_args!(
                "VIEW+SYMMETRY factorized least representative on state\n{}\ninterpreter:\n{}\ncompiled (non_id={non_id}):\n{}",
                state_list(&self.base, std::slice::from_ref(&original)),
                state_list(&self.base, std::slice::from_ref(&interp)),
                state_list(&self.base, std::slice::from_ref(&compiled))
            ));
        }
    }

    /// Paranoid: verify every adjacent transposition generator `(k, k+1)` of
    /// every factor applies identically to value-level `ops::permute`, and
    /// (for `Fingerprint::Symmetry`) preserves the exact orbit fingerprint.
    /// Since adjacent transpositions generate `prod_g Sym(K_g)`, this verifies
    /// full orbit invariance in `O(sum_g n_g)` checks even when `|G| > 720`.
    fn check_factor_generators(&self, fsym: &FactorSymmetry, words: &[u64], check_orbit: Option<u64>) {
        let has_store = self.value_store().is_some();
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        let mut gen_img = fsym.fg.identity_img();
        let mut buf = Vec::with_capacity(words.len());
        for factor in fsym.fg.factors.iter() {
            let off = factor.offset;
            for k in 0..factor.keys.len() - 1 {
                gen_img[off + k] = (k + 1) as u16;
                gen_img[off + k + 1] = k as u16;
                apply_factor_img(fsym, &self.layout, &gen_img, words, &mut buf);
                if has_store && tlx_layout::store::peek_full_hit() {
                    return;
                }
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                let got = unsafe { self.layout.decode_state_unchecked(&buf) };
                let layouts = self.base.scalarset_layouts();
                let want: Vec<Value> = vals
                    .iter()
                    .enumerate()
                    .map(|(i, v)| {
                        let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&tlx_value::ScalarsetLayout::Plain);
                        if l.has_int_key() {
                            tlx_value::ops::permute_with_layout(v, l, &|m| fsym.fg.map_atom(m, &gen_img).cloned()).expect("permute")
                        } else {
                            tlx_value::ops::permute(v, &|m| fsym.fg.map_atom(m, &gen_img).cloned()).expect("permute")
                        }
                    })
                    .collect();
                if got != want {
                    mismatch(format_args!(
                        "SYMMETRY (factorized): generator swap ({}, {}) on\n{}\ndecodes to\n{}\ninstead of\n{}",
                        factor.keys[k].to_value(),
                        factor.keys[k + 1].to_value(),
                        state_list(&self.base, std::slice::from_ref(&vals)),
                        state_list(&self.base, &[got]),
                        state_list(&self.base, &[want])
                    ));
                }
                if let Some(expected_fp) = check_orbit {
                    let gen_fp = orbit_fp_factorized(fsym, &self.layout, &buf, self.sem.as_ref());
                    if gen_fp != expected_fp {
                        mismatch(format_args!(
                            "SYMMETRY (factorized): orbit_fp not invariant under generator swap ({}, {}) on\n{}\noriginal fp: {expected_fp:#018x}\nswapped fp:  {gen_fp:#018x}",
                            factor.keys[k].to_value(),
                            factor.keys[k + 1].to_value(),
                            state_list(&self.base, std::slice::from_ref(&vals))
                        ));
                    }
                }
                gen_img[off + k] = k as u16;
                gen_img[off + k + 1] = (k + 1) as u16;
            }
        }
    }

    /// Paranoid: each permutation plan applied to `words` gives the
    /// encoding of the permuted values.
    fn check_permutations(&self, group: &[Vec<PermPlan>], words: &[u64]) {
        let has_store = self.value_store().is_some();
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        let mut buf = vec![0u64; words.len()];
        for (plans, m) in group.iter().zip(self.base.symmetry_maps()) {
            for (i, p) in plans.iter().enumerate() {
                let r = self.layout.var_range(i);

                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                unsafe { p.apply_unchecked(&words[r.clone()], &mut buf[r.clone()]) };
            }
            if has_store && tlx_layout::store::peek_full_hit() {
                return;
            }
            // SAFETY: the matching encoder/program produced these words.
            // Active Dyn handles were published before this call.
            let got = unsafe { self.layout.decode_state_unchecked(&buf) };
            let layouts = self.base.scalarset_layouts();
            let want: Vec<Value> = vals
                .iter()
                .enumerate()
                .map(|(i, v)| {
                    let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&tlx_value::ScalarsetLayout::Plain);
                    if l.has_int_key() {
                        tlx_value::ops::permute_with_layout(v, l, &|s| m.get(&s).cloned()).expect("permute")
                    } else {
                        tlx_value::ops::permute(v, &|s| m.get(&s).cloned()).expect("permute")
                    }
                })
                .collect();
            if got != want {
                mismatch(format_args!(
                    "SYMMETRY: the permuted encoding (permutation {m:?}) of\n{}\ndecodes to\n{}\ninstead of\n{}",
                    state_list(&self.base, std::slice::from_ref(&vals)),
                    state_list(&self.base, &[got]),
                    state_list(&self.base, &[want])
                ));
            }
        }
    }

    /// Fingerprint of the VIEW of the state `words`: zero-copy projection for
    /// variable-tuple VIEWs, otherwise natively, else in the IR executor, else
    /// in the interpreter (all produce the canonical encoding of the VIEW's
    /// value).
    fn view_fp(&self, v: &View, words: &[u64], level: u32) -> Result<u64, ModelError> {
        match v {
            View::Projected(p) => self.projected_view_fp(p, words, level),
            View::Compiled(c) => self.compiled_view_fp(c, words, level),
        }
    }

    /// Zero-copy fingerprint of a variable-tuple `VIEW` directly from the
    /// retained variables' word slices, without compiling a `VIEW` action or
    /// heap-allocating per-state buffers.
    fn projected_view_fp(&self, p: &ProjectedView, words: &[u64], level: u32) -> Result<u64, ModelError> {
        if p.spans.len() == 1 && p.ref_offsets.is_empty() && p.witness_vars.is_empty() {
            let slice = &words[p.spans[0].clone()];
            if self.paranoid {
                self.check_projected_view(p, words, level, slice)?;
            }
            return Ok(fp_words(slice));
        }
        VIEW_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let out = &mut b.1;
            out.clear();
            if out.capacity() < p.words {
                out.reserve(p.words - out.len());
            }
            for r in &p.spans {
                out.extend_from_slice(&words[r.clone()]);
            }
            if !p.ref_offsets.is_empty() {
                if let Some(store) = self.sem.as_ref().and_then(|s| s.store.as_ref()) {
                    let pin = store.pin();
                    for &off in &p.ref_offsets {
                        out[off] = pin.digest(out[off]);
                    }
                }
            }
            for &(var, off) in &p.witness_vars {
                self.layout.node(var).canonicalize_words(&mut out[off..]);
            }
            if self.paranoid {
                self.check_projected_view(p, words, level, out)?;
            }
            Ok(fp_words(out))
        })
    }

    /// Paranoid: verify that the interpreter's `VIEW` evaluation matches the
    /// static variable-tuple skeleton of `p.vars`, and that re-encoding each
    /// retained variable canonically reproduces `got` bit-for-bit.
    fn check_projected_view(&self, p: &ProjectedView, words: &[u64], level: u32, got: &[u64]) -> Result<(), ModelError> {
        fn build_expected(
            ip: &tlx_eval::Interp,
            e: &tlx_sema::hir::Expr,
            vals: &[Value],
            vars: &mut std::slice::Iter<'_, usize>,
        ) -> Option<Value> {
            use tlx_sema::hir::{DefKind, ExprKind as H, OpRef};
            match &*e.kind {
                H::Var(v) => {
                    let expected = *vars.next()?;
                    (v.idx() == expected).then(|| vals[expected].clone())
                }
                H::Tuple(es) => {
                    let parts = es.iter().map(|c| build_expected(ip, c, vals, vars)).collect::<Option<Vec<_>>>()?;
                    Some(Value::tuple(parts))
                }
                H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                    let d = ip.redirect_def(*d);
                    let DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { return None };
                    build_expected(ip, body, vals, vars)
                }
                _ => None,
            }
        }
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        let interp_val = self.view_value(&vals, level)?;
        let mut iter = p.vars.iter();
        let expected_val = build_expected(&self.base.ip, self.base.view_expr().expect("VIEW"), &vals, &mut iter)
            .filter(|_| iter.next().is_none())
            .and_then(|v| v.normalize().ok());
        if expected_val.as_ref() != Some(&interp_val) {
            mismatch(format_args!(
                "projected VIEW structure mismatch on state\n{}\ninterpreter: {interp_val:?}\nprojected:   {expected_val:?}",
                state_list(&self.base, std::slice::from_ref(&vals))
            ));
        }
        let mut want = vec![0u64; p.words];
        let mut off = 0usize;
        for &var in &p.vars {
            let node = self.layout.node(var);
            let w = node.words();
            let slot = &mut want[off..off + w];
            if node.encode_ref_digested(&vals[var], slot).is_err() {
                mismatch(format_args!(
                    "projected VIEW re-encode failed for var {var} on state\n{}",
                    state_list(&self.base, std::slice::from_ref(&vals))
                ));
            }
            if node.has_dynamic_witness() {
                node.canonicalize_words(slot);
            }
            off += w;
        }
        if want.as_slice() != got {
            mismatch(format_args!(
                "projected VIEW canonical words mismatch on state\n{}\nexpected: {want:?}\ngot:      {got:?}",
                state_list(&self.base, std::slice::from_ref(&vals))
            ));
        }
        Ok(())
    }

    fn compiled_view_fp(&self, v: &CompiledView, words: &[u64], level: u32) -> Result<u64, ModelError> {
        let has_store = self.value_store().is_some();
        let skip_compiled = has_store && Self::transient_fallback();
        VIEW_BUF.with(|b| {
            let mut b = b.borrow_mut();
            let (ext, out) = &mut *b;
            ext.clear();
            ext.extend_from_slice(words);
            ext.resize(v.typing.layout.words, 0);
            out.clear();
            if has_store {
                tlx_layout::store::clear_full_hit();
            }
            if !skip_compiled && v.compiled(&self.base, ext, level, out) {
                if self.paranoid {
                    match self.view_interpreted(v, words, level)? {
                        ViewEncoded::Words(want) if *out == want => {}
                        want => {
                            let st = self.base.render(&self.decode(&EState {
                                words: words.into(),
                                level,
                                fp: 0,
                                #[cfg(debug_assertions)]
                                model: self.id,
                            }));
                            mismatch(format_args!("VIEW on state\n{st}\ninterpreter: {want:?}\ncompiled:    {out:?}"));
                        }
                    }
                }
            } else {
                if !skip_compiled && has_store && tlx_layout::store::take_full_hit() {
                    return Err(self.store_full_error());
                }
                match self.view_interpreted(v, words, level)? {
                    ViewEncoded::Words(w) => *out = w,
                    ViewEncoded::Digest(d) => return Ok(fp_words(&[u64::MAX, d])),
                }
            }
            Ok(self.hash_view_words(v, out))
        })
    }

    /// The VIEW's encoding computed by the interpreter; a value that does
    /// not fit its shape is a layout miss of the VIEW definition (or, in
    /// escape mode, a semantic encoding or outlier digest).
    fn view_interpreted(&self, v: &CompiledView, words: &[u64], level: u32) -> Result<ViewEncoded, ModelError> {
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let vals = unsafe { self.layout.decode_state_unchecked(words) };
        self.view_encoded(v, &vals, level)
    }

    /// Evaluate the VIEW expression on decoded state `vals`.
    fn view_value(&self, vals: &[Value], level: u32) -> Result<Value, ModelError> {
        let e = self.base.view_expr().expect("VIEW");
        self.base.ip.eval(e, &Env::default(), &Ctx::state(vals, level)).and_then(|x| Ok(x.normalize()?)).map_err(|e| {
            // (A state whose VIEW fails counts as generated.)
            self.base.count_generated();
            self.base.error(e)
        })
    }

    /// The VIEW of the decoded state `vals`, encoded in the VIEW's shape.
    /// Shared by `view_interpreted` and the pressure path of `sym_view_fp`.
    fn view_encoded(&self, v: &CompiledView, vals: &[Value], level: u32) -> Result<ViewEncoded, ModelError> {
        let val = self.view_value(vals, level)?;
        let node = v.result_node();
        let mut out = vec![0u64; node.words()];
        match node.encode(&val, &mut out) {
            Ok(()) => Ok(ViewEncoded::Words(out)),
            Err(m) if m.store_full => Err(self.store_full_error()),
            Err(_) if self.escape.is_some() => {
                if node.encode_semantic(&val, &mut out).is_ok() {
                    Ok(ViewEncoded::Words(out))
                } else {
                    tlx_layout::store::digest_of_value(&val)
                        .map(ViewEncoded::Digest)
                        .map_err(|x| ModelError::new(format!("escape VIEW: {x:?}")))
                }
            }
            Err(_) => match v.def {
                Some(def) => Err(Self::record_miss(&self.def_miss, def, val)),
                None => Err(ModelError::new("internal error: anonymous VIEW value does not fit its inferred shape")),
            },
        }
    }
}

/// Result of interpreting a `VIEW` expression for fingerprinting.
#[derive(Debug)]
enum ViewEncoded {
    /// Encoded in the VIEW shape's layout (`len == node.words()`).
    Words(Vec<u64>),
    /// Out-of-layout VIEW in escape mode: hash `[u64::MAX, digest]` directly
    /// without walking the VIEW shape's `SemFp` or `ProjectionOrbit`.
    Digest(u64),
}

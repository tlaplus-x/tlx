//! `SymView` orbit selection and TLC orbit-comparability checks on encoded
//! states.

use std::cell::RefCell;

use tlx_eval::{InterpModel, StateVals};
use tlx_layout::permute::PermPlan;
use tlx_layout::store::{cmp_tlc_permuted_pin, handle_orbit_facts_pin, ExplicitAtomMap};
use tlx_layout::Shape;
use tlx_native::fp_words;
use tlx_runtime::ModelError;

use super::symmetry::{
    apply_coset_words, apply_factor_img, choose_least_factor_img, choose_least_semi_factor_words, FactorSymmetry, SemiFactorSymmetry,
    SymmetryEngine, SymmetryPlans,
};
use super::view::{with_view_out_buf, ProjectedView};
use super::{EncModel, View};
use crate::paranoid::mismatch;

const DYN_ORBIT_CACHE_SLOTS: usize = 1024;

thread_local! {
    /// Scratch buffers of `sym_view_fp`: the best permuted encoding so far,
    /// the candidate permutation's encoding, and the winning factorized image.
    static PERM_BUF: RefCell<super::TlsScratch<(Vec<u64>, Vec<u64>, Vec<u16>)>> =
        const { RefCell::new(super::TlsScratch::new((Vec::new(), Vec::new(), Vec::new()))) };
    /// Direct-mapped `(group_id, dyn_handle) -> orbit_cmp_safe` cache (Dyn
    /// handles are process-global and immutable; `group_id != 0`, CODE-11).
    static DYN_ORBIT_CACHE: RefCell<[(u64, u64, bool); DYN_ORBIT_CACHE_SLOTS]> =
        const { RefCell::new([(0, 0, false); DYN_ORBIT_CACHE_SLOTS]) };
}

#[cfg(test)]
pub(super) fn with_perm_buf_for_test<R>(f: impl FnOnce(&mut (Vec<u64>, Vec<u64>, Vec<u16>)) -> R) -> (R, usize) {
    PERM_BUF.with(|b| {
        let mut s = b.borrow_mut();
        let r = s.with_mut(f);
        (r, s.retained_bytes())
    })
}

#[cfg(test)]
pub(super) fn perm_buf_retained_bytes() -> usize {
    PERM_BUF.with(|b| b.borrow().retained_bytes())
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
                let h = words[self.layout.var_word_range(i).expect("Shape::Dyn is word-aligned").start];
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                if !unsafe { dyn_is_orbit_cmp_safe(group_id, i, h, &self.base) } {
                    return false;
                }
                continue;
            }
            let has_int_key = var_layouts.and_then(|ls| ls.get(i)).is_some_and(|l| l.has_int_key());
            let bit_tmp;
            let slice = match self.layout.var_loc(i) {
                tlx_layout::pack::FieldLoc::Words(o) => &words[o..o + node.words()],
                tlx_layout::pack::FieldLoc::Bits(pos) => {
                    bit_tmp = [pos.extract(words)];
                    &bit_tmp[..]
                }
            };
            let mut check_dyn = |h: u64| {
                if has_int_key {
                    return false;
                }
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                unsafe { dyn_is_orbit_cmp_safe(group_id, i, h, &self.base) }
            };
            let mut check_ref = |store: &tlx_layout::store::StoreRef, h: u64| {
                if has_int_key {
                    return false;
                }
                if let Some(sem_store) = self.sem.as_ref().and_then(|s| s.store.as_ref()) {
                    let p = pin.get_or_insert_with(|| sem_store.pin());
                    handle_orbit_facts_pin(p, group_id, h, &is_moved).orbit_cmp_safe
                } else {
                    let p = store.pin();
                    handle_orbit_facts_pin(&p, group_id, h, &is_moved).orbit_cmp_safe
                }
            };
            if !node.slice_is_orbit_cmp_safe(slice, has_int_key, &is_moved, &mut check_dyn, &mut check_ref) {
                return false;
            }
        }
        true
    }

    /// Ensure TLC orbit comparison on `words` does not raise an evaluation
    /// error; fast-pathed when `state_is_orbit_cmp_safe` succeeds, falling back
    /// to `InterpModel`'s exact fallible orbit walk otherwise.
    pub(super) fn ensure_tlc_orbit_comparable(&self, engine: &SymmetryEngine, words: &[u64]) -> Result<(), ModelError> {
        if self.state_is_orbit_cmp_safe(engine, words) {
            if self.paranoid {
                self.check_orbit_cmp_safe(words);
            }
            return Ok(());
        }
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let decode = |i: usize| unsafe { self.layout.decode_var_unchecked(i, words) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        match engine {
            SymmetryEngine::Factorized(_) => {
                let _ = self.base.least_factor_perm(&mut vals).map_err(|e| self.base.count_generated_error(e))?;
            }
            SymmetryEngine::SemiFactorized(_) => {
                let _ = self.base.least_semi_factor_perm(&mut vals).map_err(|e| self.base.count_generated_error(e))?;
            }
            SymmetryEngine::Explicit(_) => {
                let _ = self.base.least_perm(&mut vals).map_err(|e| self.base.count_generated_error(e))?;
            }
        }
        Ok(())
    }

    /// Fingerprint of the VIEW of the least state of the SYMMETRY orbit of
    /// the state `words` (see `Fingerprint::SymView`).
    pub(super) fn sym_view_fp(
        &self,
        engine: &SymmetryEngine,
        order: &[usize],
        v: &View,
        words: &[u64],
        level: u32,
    ) -> Result<u64, ModelError> {
        match engine {
            SymmetryEngine::Factorized(fsym) => self.sym_view_fp_factorized(fsym, order, v, words, level),
            SymmetryEngine::SemiFactorized(semi) => self.sym_view_fp_semi_factorized(semi, order, v, words, level),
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
        let var_lo = self.layout.var_word_range(var).expect("Ref variable is word-aligned").start;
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
        with_view_out_buf(|out| {
            out.resize(p.words, 0);
            let mut off = 0usize;
            for &var in &p.vars {
                let node = self.layout.node(var);
                let w = node.words();
                let bit_tmp;
                let src = match self.layout.var_loc(var) {
                    tlx_layout::pack::FieldLoc::Words(o) => &words[o..o + w],
                    tlx_layout::pack::FieldLoc::Bits(pos) => {
                        bit_tmp = [pos.extract(words)];
                        &bit_tmp[..]
                    }
                };
                let plan = &fsym.plans[var];
                if plan.is_identity() {
                    out[off..off + w].copy_from_slice(src);
                    self.digest_var_refs(var, &mut out[off..off + w]);
                    if node.has_dynamic_witness() {
                        node.canonicalize_words(&mut out[off..off + w]);
                    }
                } else if node.has_ref() && !node.has_dyn() {
                    // `apply_orbit_unchecked` writes `Ref` digests directly (zero Store::freeze)
                    // and zeroes trailing dynamic witness / key_variants words; without `Dyn`
                    // slots this matches `projected_view_fp` bit-for-bit.
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_orbit_unchecked(&fsym.fg, img, src, &mut out[off..off + w]) };
                    if node.has_dynamic_witness() {
                        node.canonicalize_orbit_words(&mut out[off..off + w]);
                    }
                } else {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_unchecked(&fsym.fg, img, src, &mut out[off..off + w]) };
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
        with_view_out_buf(|out| {
            out.resize(p.words, 0);
            let mut off = 0usize;
            for &var in &p.vars {
                let node = self.layout.node(var);
                let w = node.words();
                let bit_tmp;
                let src = match self.layout.var_loc(var) {
                    tlx_layout::pack::FieldLoc::Words(o) => &words[o..o + w],
                    tlx_layout::pack::FieldLoc::Bits(pos) => {
                        bit_tmp = [pos.extract(words)];
                        &bit_tmp[..]
                    }
                };
                let plan = &perm_plans[var];
                if matches!(self.layout.vars[var], Shape::Ref(_)) && !plan.is_identity() {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    let val = unsafe { node.decode_unchecked(src) };
                    let permuted = self
                        .permute_var_value(var, &val, &|s| perm_map.get(&s).cloned())
                        .map_err(|e| ModelError::new(format!("permute Ref variable: {e:?}")))?;
                    let vref = permuted.as_ref().unwrap_or(&val);
                    out[off] =
                        tlx_layout::store::digest_of_value(vref).map_err(|e| ModelError::new(format!("value store digest: {e:?}")))?;
                } else if plan.is_identity() {
                    out[off..off + w].copy_from_slice(src);
                    self.digest_var_refs(var, &mut out[off..off + w]);
                    if node.has_dynamic_witness() {
                        node.canonicalize_words(&mut out[off..off + w]);
                    }
                } else if node.has_ref() && !node.has_dyn() {
                    // Digest nested `Shape::Ref` leaves directly without interning
                    // permuted images into the value store.
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_ref_digested_unchecked(src, &mut out[off..off + w]) };
                    if node.has_dynamic_witness() {
                        node.canonicalize_words(&mut out[off..off + w]);
                    }
                } else {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { plan.apply_unchecked(src, &mut out[off..off + w]) };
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
            b.borrow_mut().with_mut(|(best_buf, _, img_buf)| {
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
            })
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
        let decode = |i: usize| unsafe { self.layout.decode_var_unchecked(i, words) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        let least = self.base.least_factor_perm(&mut vals).map_err(|e| self.base.count_generated_error(e))?;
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
            b.borrow_mut().with_mut(|(buf, _, _)| {
                apply_factor_img(fsym, &self.layout, &img, words, buf);
                if has_store && tlx_layout::store::take_full_hit() {
                    return self.sym_view_fp_values(v, words, level);
                }
                self.view_fp(v, buf, level)
            })
        })
    }

    fn sym_view_fp_semi_factorized(
        &self,
        semi: &SemiFactorSymmetry,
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
            self.check_semi_factor_generators(semi, words, None);
            if has_store && tlx_layout::store::take_full_hit() {
                return self.sym_view_fp_values(v, words, level);
            }
        }
        let word_res = PERM_BUF.with(|b| {
            b.borrow_mut().with_mut(|(best_buf, _, _)| {
                let non_id = choose_least_semi_factor_words(semi, order, &self.layout, words, best_buf)?;
                if self.paranoid {
                    self.check_sym_view_least_state(words, non_id, best_buf);
                }
                Some(self.view_fp(v, if non_id { best_buf } else { words }, level))
            })
        });
        if let Some(fp) = word_res {
            return fp;
        }
        // Fallback: decode variables lazily and delegate to `InterpModel::least_semi_factor_perm`.
        // SAFETY: the matching encoder/program produced these words.
        // Active Dyn handles were published before this call.
        let decode = |i: usize| unsafe { self.layout.decode_var_unchecked(i, words) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        let least = self.base.least_semi_factor_perm(&mut vals).map_err(|e| self.base.count_generated_error(e))?;
        drop(vals);
        let Some((coset_opt, f_img_opt)) = least else {
            return self.view_fp(v, words, level);
        };
        PERM_BUF.with(|b| {
            b.borrow_mut().with_mut(|(buf, tmp, _)| {
                let after_h: &[u64] = match coset_opt {
                    Some(ci) => {
                        tmp.resize(words.len(), 0);
                        apply_coset_words(&self.layout, &semi.cosets[ci], false, words, tmp);
                        tmp.as_slice()
                    }
                    None => words,
                };
                let winning: &[u64] = match f_img_opt.as_deref() {
                    Some(img) => {
                        apply_factor_img(&semi.factor, &self.layout, img, after_h, buf);
                        buf.as_slice()
                    }
                    None => after_h,
                };
                if has_store && tlx_layout::store::take_full_hit() {
                    return self.sym_view_fp_values(v, words, level);
                }
                self.view_fp(v, winning, level)
            })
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
            self.check_permutations(group, words, None);
            if has_store && tlx_layout::store::take_full_hit() {
                return self.sym_view_fp_values(v, words, level);
            }
        }
        let direct_projected = !self.paranoid && matches!(v, View::Projected(_));
        let mut store_full = false;
        let word_res = PERM_BUF.with(|b| {
            b.borrow_mut().with_mut(|(best_buf, cand_buf, _)| {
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
            })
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
        let decode = |i: usize| unsafe { self.layout.decode_var_unchecked(i, words) };
        let mut vals = StateVals::decoded(self.layout.vars.len(), &decode);
        let least = self.base.least_perm(&mut vals).map_err(|e| self.base.count_generated_error(e))?;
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
            b.borrow_mut().with_mut(|(buf, _, _)| {
                buf.resize(words.len(), 0);
                for (i, plan) in group[p].iter().enumerate() {
                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                    unsafe { self.apply_var_perm(plan, i, words, buf) };
                }
                if has_store && tlx_layout::store::take_full_hit() {
                    return self.sym_view_fp_values(v, words, level);
                }
                self.view_fp(v, buf, level)
            })
        })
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

    /// Apply `plan` for state variable `var` into `dst`, copying directly when
    /// `plan` is identity.
    ///
    /// # Safety
    /// `words` must be valid encoded state words for `self.layout`, with
    /// published `Dyn` handles.
    #[inline]
    pub(super) unsafe fn apply_var_perm(&self, plan: &PermPlan, var: usize, words: &[u64], dst: &mut [u64]) {
        // SAFETY: caller upholds `apply_var_perm_in`'s valid-words and Dyn publication contract for `self.layout`.
        unsafe { super::symmetry::apply_var_perm_in(&self.layout, plan, var, words, dst) };
    }

    /// Copy any non-`Ref` identity variables from `prefix` into `dst` so a
    /// newly chosen winning candidate buffer holds all computed prefix slots.
    fn fill_identity_prefix(&self, plans: &[PermPlan], prefix: &[usize], words: &[u64], dst: &mut [u64]) {
        for &j in prefix {
            if !self.layout.node(j).has_ref() && plans[j].is_identity() {
                self.layout.copy_var(j, words, dst);
            }
        }
    }

    /// Materialize deferred `Ref` slots and remaining uncompared variables of
    /// the winning explicit permutation `plans` into `best_buf`.
    ///
    /// # Safety
    /// `words` must be valid encoded state words for `self.layout`, with
    /// published `Dyn` handles.
    unsafe fn materialize_least_perm(
        &self,
        plans: &[PermPlan],
        order: &[usize],
        best_computed: usize,
        ref_deferred: bool,
        words: &[u64],
        best_buf: &mut [u64],
    ) {
        if ref_deferred {
            for &i in &order[..best_computed] {
                if self.layout.node(i).has_ref() {
                    // SAFETY: caller upholds valid-words and Dyn publication contract.
                    unsafe { self.apply_var_perm(&plans[i], i, words, best_buf) };
                }
            }
        }
        for &i in &order[best_computed..] {
            // SAFETY: caller upholds valid-words and Dyn publication contract.
            unsafe { self.apply_var_perm(&plans[i], i, words, best_buf) };
        }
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
        best_buf.clear();
        best_buf.resize(words.len(), 0);
        cand_buf.clear();
        cand_buf.resize(words.len(), 0);
        let mut best: Option<usize> = None;
        let mut best_computed: usize = 0;
        let mut ref_deferred = false;

        'perm: for &pi in &sym_plans.visit {
            let plans = &group[pi];
            for (k, &i) in order.iter().enumerate() {
                let loc = self.layout.var_loc(i);
                let plan_id = plans[i].is_identity();
                let node = self.layout.node(i);
                if !node.has_dyn_or_ref() && plan_id && best.is_none_or(|bp| group[bp][i].is_identity()) {
                    // Identity vs identity on a non-Dyn/Ref variable is always Equal.
                    if best.is_some() && k == best_computed {
                        self.layout.copy_var(i, words, best_buf);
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
                    let h = words[self.layout.var_word_range(i).expect("Shape::Ref is word-aligned").start];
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
                            self.fill_identity_prefix(plans, &order[..k], words, cand_buf);
                            std::mem::swap(best_buf, cand_buf);
                            best = Some(pi);
                            best_computed = k + 1;
                            continue 'perm;
                        }
                    }
                }
                let cand_tmp;
                let best_tmp;
                let (cand_var, best_var): (&[u64], &[u64]) = match loc {
                    tlx_layout::pack::FieldLoc::Words(o) => {
                        let r = o..o + node.words();
                        let cv = if plan_id {
                            &words[r.clone()]
                        } else {
                            // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                            unsafe { plans[i].apply_unchecked(&words[r.clone()], &mut cand_buf[r.clone()]) };
                            &cand_buf[r.clone()]
                        };
                        let bv = match best {
                            None => &words[r.clone()],
                            Some(bp) => {
                                if k == best_computed {
                                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                                    unsafe { self.apply_var_perm(&group[bp][i], i, words, best_buf) };
                                    best_computed += 1;
                                }
                                &best_buf[r.clone()]
                            }
                        };
                        (cv, bv)
                    }
                    tlx_layout::pack::FieldLoc::Bits(pos) => {
                        let c_word = if plan_id {
                            pos.extract(words)
                        } else {
                            let mut tmp = [0u64];
                            // SAFETY: packed variables are witness-free <= 63-bit scalars, bitsets, or fixed-width composites (never `Dyn` or `Ref`).
                            unsafe { plans[i].apply_unchecked(&[pos.extract(words)], &mut tmp) };
                            pos.insert(cand_buf, tmp[0]);
                            tmp[0]
                        };
                        let b_word = match best {
                            None => pos.extract(words),
                            Some(bp) => {
                                if k == best_computed {
                                    // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                                    unsafe { self.apply_var_perm(&group[bp][i], i, words, best_buf) };
                                    best_computed += 1;
                                }
                                pos.extract(best_buf)
                            }
                        };
                        cand_tmp = [c_word];
                        best_tmp = [b_word];
                        (&cand_tmp[..], &best_tmp[..])
                    }
                };
                match node.cmp_tlc_words(cand_var, best_var)? {
                    std::cmp::Ordering::Greater => continue 'perm,
                    std::cmp::Ordering::Equal => {}
                    std::cmp::Ordering::Less => {
                        self.fill_identity_prefix(plans, &order[..=k], words, cand_buf);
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
                // SAFETY: valid words from the matching encoder/program, with published Dyn handles.
                unsafe { self.materialize_least_perm(&group[bp], order, best_computed, ref_deferred, words, best_buf) };
            }
        }
        Some(best)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use tlx_layout::{FcnWitness, Layout, Shape};
    use tlx_runtime::{Options, Outcome};
    use tlx_testkit::spec::load;
    use tlx_value::{Sym, Value};

    use super::super::fingerprint::Fingerprint;
    use super::super::EncModel;
    use crate::settings::Settings;

    fn settings(paranoid: bool, no_native: bool) -> Settings {
        Settings::from_lookup(|k| match k {
            "TLX_PARANOID" if paranoid => Some("1".into()),
            "TLX_NO_NATIVE" if no_native => Some("1".into()),
            _ => None,
        })
        .unwrap()
    }

    fn atom_shape(vals: Vec<Value>) -> Shape {
        let mut vals = vals;
        vals.sort();
        Shape::Atom(vals.into())
    }

    fn record_shape(mut fields: Vec<(Sym, Shape)>) -> Shape {
        fields.sort_by_key(|(k, _)| *k);
        Shape::Record(fields.into())
    }

    /// Positive: bijective tuple VIEW + SYMMETRY with empty-set fields (`learners |-> {}`)
    /// and `Union([Int, Atom(untyped_mv)])` gets `check_tlc_errors == false` statically.
    #[test]
    fn bijective_view_empty_set_and_untyped_mv_union_skips_tlc_error_check() {
        let src = r#"---- MODULE BijectiveEmptySet ----
EXTENDS Integers, TLC
CONSTANT Server
VARIABLES config, votedFor
Sym == Permutations(Server)
V == <<config, votedFor>>
Init ==
    /\ config = [s \in Server |-> [learners |-> {}, voters |-> Server]]
    /\ votedFor = [s \in Server |-> 0]
Next ==
    /\ UNCHANGED config
    /\ \E s \in Server, c \in Server : votedFor' = [votedFor EXCEPT ![s] = c]
===="#;
        let cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE\n";
        let base = Arc::new(load(src, cfg));
        let mut mvs = vec![Value::model_value("s1"), Value::model_value("s2"), Value::model_value("s3")];
        mvs.sort();
        let mv_atom = Shape::Atom(mvs.clone().into());
        let empty_set = Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: tlx_layout::SetWitness::Enumerated };
        let cfg_rec = record_shape(vec![
            (Sym::new("learners"), empty_set),
            (Sym::new("voters"), Shape::Set { elem: Box::new(mv_atom.clone()), max_card: 3, witness: tlx_layout::SetWitness::Enumerated }),
        ]);
        let cfg_fcn =
            Shape::Fcn { dom: mvs.clone().into(), range: Box::new(cfg_rec), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let vf_fcn = Shape::Fcn {
            dom: mvs.into(),
            range: Box::new(Shape::Int { lo: 0, hi: 0 }.join(&mv_atom)),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let layout = Arc::new(Layout::new(vec![cfg_fcn, vf_fcn]));
        let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
        let interp = tlx_runtime::explore(&*base, &opts);
        for no_native in [true, false] {
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings(true, no_native));
            assert!(
                matches!(model.fp, Fingerprint::Symmetry { check_tlc_errors: false, .. }),
                "expected check_tlc_errors == false for empty-set + untyped-MV union layout"
            );
            let got = tlx_runtime::explore(&model, &opts);
            assert_eq!(got.outcome, Outcome::Ok);
            assert_eq!(
                (got.stats.generated, got.stats.distinct, got.stats.depth),
                (interp.stats.generated, interp.stats.distinct, interp.stats.depth)
            );
        }
    }

    /// Positive: nested non-statically-safe Union and Dyn inside Record/Tuple/Fcn are
    /// accepted by `state_is_orbit_cmp_safe` without decoding and match interpreter + paranoid.
    #[test]
    fn nested_mixed_union_and_dyn_orbit_safe_without_decoding() {
        let src = r#"---- MODULE NestedOrbitSafe ----
EXTENDS Integers, TLC
CONSTANT Server
VARIABLES rec, tup
Sym == Permutations(Server)
V == <<rec, tup>>
Init ==
    /\ rec = [learners |-> {}, votedFor |-> [s \in Server |-> 0]]
    /\ tup = <<[s \in Server |-> s], 0>>
Next ==
    /\ \E s \in Server, c \in Server :
         rec' = [rec EXCEPT !.votedFor[s] = c]
    /\ UNCHANGED tup
===="#;
        let cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE\n";
        let base = Arc::new(load(src, cfg));
        let mut mvs = vec![Value::model_value("s1"), Value::model_value("s2"), Value::model_value("s3")];
        mvs.sort();
        // Force a non-statically-safe Union by including a Str in the Atom universe.
        let mixed_atom = atom_shape(vec![Value::str("none"), Value::model_value("s1"), Value::model_value("s2"), Value::model_value("s3")]);
        let mixed_union = Shape::Int { lo: 0, hi: 0 }.join(&mixed_atom);
        let rec_shape = record_shape(vec![
            (Sym::new("learners"), Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: tlx_layout::SetWitness::Enumerated }),
            (
                Sym::new("votedFor"),
                Shape::Fcn { dom: mvs.into(), range: Box::new(mixed_union), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) },
            ),
        ]);
        let tup_shape = Shape::Tuple(Arc::from([Shape::Dyn, Shape::Int { lo: 0, hi: 1 }]));
        let layout = Arc::new(Layout::new(vec![rec_shape, tup_shape]));
        let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
        let interp = tlx_runtime::explore(&*base, &opts);

        let mut raw = vec![0u64; layout.words];
        let mixed_state = vec![
            Value::record(vec![
                (Sym::new("learners"), Value::set_from(vec![]).unwrap()),
                (
                    Sym::new("votedFor"),
                    Value::fcn_rcd_from_pairs(vec![
                        (Value::model_value("s1"), Value::Int(0)),
                        (Value::model_value("s2"), Value::model_value("s1")),
                        (Value::model_value("s3"), Value::Int(0)),
                    ])
                    .unwrap(),
                ),
            ]),
            Value::tuple(vec![
                Value::fcn_rcd_from_pairs(vec![
                    (Value::model_value("s1"), Value::model_value("s1")),
                    (Value::model_value("s2"), Value::model_value("s2")),
                    (Value::model_value("s3"), Value::model_value("s3")),
                ])
                .unwrap(),
                Value::Int(0),
            ]),
        ];
        layout.encode_state(&mixed_state, &mut raw).unwrap();

        for no_native in [true, false] {
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings(true, no_native));
            let Fingerprint::Symmetry { ref engine, check_tlc_errors: true, .. } = model.fp else {
                panic!("expected Fingerprint::Symmetry with check_tlc_errors == true");
            };
            assert!(
                model.state_is_orbit_cmp_safe(engine, &raw),
                "expected nested mixed-Union + Dyn state to be orbit-cmp-safe on encoded words"
            );
            let got = tlx_runtime::explore(&model, &opts);
            assert_eq!(got.outcome, Outcome::Ok);
            assert_eq!(
                (got.stats.generated, got.stats.distinct, got.stats.depth),
                (interp.stats.generated, interp.stats.distinct, interp.stats.depth)
            );
        }
    }

    /// Negative (soundness mutation guard): `f = (s1 :> 1 @@ s2 :> "bad")` wrapped in
    /// Record or Tuple under bijective tuple VIEW + SYMMETRY MUST return
    /// `state_is_orbit_cmp_safe == false` and report the exact same TLC error as `-no-compile`.
    #[test]
    fn nested_incomparable_fcn_in_record_or_tuple_raises_tlc_error() {
        let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
        let mut dom = vec![Value::model_value("s1"), Value::model_value("s2")];
        dom.sort();
        let range_union = Shape::Int { lo: 1, hi: 1 }.join(&atom_shape(vec![Value::str("bad")]));
        let fcn_shape =
            Shape::Fcn { dom: dom.into(), range: Box::new(range_union), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };

        let cases = [
            (
                "Record",
                "w = [f |-> [s \\in S |-> IF s = s1 THEN 1 ELSE \"bad\"]]",
                Shape::Record(Arc::from([(Sym::new("f"), fcn_shape.clone())])),
            ),
            (
                "Tuple",
                "w = <<[s \\in S |-> IF s = s1 THEN 1 ELSE \"bad\"], 0>>",
                Shape::Tuple(Arc::from([fcn_shape, Shape::Int { lo: 0, hi: 0 }])),
            ),
        ];

        for (label, init_w, w_shape) in cases {
            let src = format!(
                r#"---- MODULE NegOrbit{label} ----
EXTENDS Integers, TLC
CONSTANT S, s1
VARIABLES w, flag
Sym == Permutations(S)
V == <<w, flag>>
Init == {init_w} /\ flag = 0
Next == UNCHANGED <<w, flag>>
===="#
            );
            let cfg = "CONSTANT S = {s1, s2}\nCONSTANT s1 = s1\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE\n";
            let base = Arc::new(load(&src, cfg));
            let interp = tlx_runtime::explore(&*base, &opts);
            let Outcome::Error(interp_err) = &interp.outcome else {
                panic!("{label}: expected interpreter TLC incomparable-value error, got {:?}", interp.outcome);
            };
            let layout = Arc::new(Layout::new(vec![w_shape, Shape::Int { lo: 0, hi: 0 }]));
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings(true, true));
            let Fingerprint::Symmetry { ref engine, check_tlc_errors: true, .. } = model.fp else {
                panic!("{label}: expected Fingerprint::Symmetry with check_tlc_errors == true");
            };
            let mut raw = vec![0u64; layout.words];
            let init_vals = {
                let f = Value::fcn_rcd_from_pairs(vec![
                    (Value::model_value("s1"), Value::Int(1)),
                    (Value::model_value("s2"), Value::str("bad")),
                ])
                .unwrap();
                let w = if label == "Record" { Value::record(vec![(Sym::new("f"), f)]) } else { Value::tuple(vec![f, Value::Int(0)]) };
                vec![w, Value::Int(0)]
            };
            layout.encode_state(&init_vals, &mut raw).unwrap();
            assert!(
                !model.state_is_orbit_cmp_safe(engine, &raw),
                "{label}: incomparable Fcn inside {label} must NOT pass state_is_orbit_cmp_safe"
            );

            let got = tlx_runtime::explore(&model, &opts);
            let Outcome::Error(got_err) = &got.outcome else {
                panic!("{label}: expected compiled TLC incomparable-value error, got {:?}", got.outcome);
            };
            assert_eq!(got_err, interp_err, "{label}: compiled error must match interpreter error");
        }
    }

    /// Syntactic perturbation invariance: identical state counts and zero paranoid
    /// mismatches across 2- vs 3-element symmetry sets, Record vs Tuple wrappers,
    /// and reordered bijective VIEW variable tuples (`<<a, b, c>>` vs `<<c, a, b>>`).
    #[test]
    fn syntactic_perturbations_match_interpreter_under_paranoid() {
        let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
        for n_servers in [2usize, 3] {
            let set_lit = if n_servers == 2 { "{s1, s2}" } else { "{s1, s2, s3}" };
            let mut mvs: Vec<Value> = (1..=n_servers).map(|k| Value::model_value(&format!("s{k}"))).collect();
            mvs.sort();
            let mv_atom = Shape::Atom(mvs.clone().into());
            let mut mixed_vals = mvs.clone();
            mixed_vals.push(Value::str("none"));
            let mixed_union = Shape::Int { lo: 0, hi: 0 }.join(&atom_shape(mixed_vals));

            for use_record in [true, false] {
                for view_expr in ["<<a, b, c>>", "<<c, a, b>>"] {
                    let (a_init, a_next, a_shape) = if use_record {
                        (
                            "a = [empty |-> {}, vf |-> [s \\in S |-> 0]]",
                            "\\E s \\in S, t \\in S : a' = [a EXCEPT !.vf[s] = t]",
                            record_shape(vec![
                                (
                                    Sym::new("empty"),
                                    Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: tlx_layout::SetWitness::Enumerated },
                                ),
                                (
                                    Sym::new("vf"),
                                    Shape::Fcn {
                                        dom: mvs.clone().into(),
                                        range: Box::new(mixed_union.clone()),
                                        witness: FcnWitness::Enumerated,
                                        key_variants: Arc::from([]),
                                    },
                                ),
                            ]),
                        )
                    } else {
                        (
                            "a = <<{}, [s \\in S |-> 0]>>",
                            "\\E s \\in S, t \\in S : a' = <<{}, [a[2] EXCEPT ![s] = t]>>",
                            Shape::Tuple(Arc::from([
                                Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: tlx_layout::SetWitness::Enumerated },
                                Shape::Fcn {
                                    dom: mvs.clone().into(),
                                    range: Box::new(mixed_union.clone()),
                                    witness: FcnWitness::Enumerated,
                                    key_variants: Arc::from([]),
                                },
                            ])),
                        )
                    };
                    let src = format!(
                        r#"---- MODULE PerturbSym ----
EXTENDS Integers, TLC
CONSTANT S
VARIABLES a, b, c
Sym == Permutations(S)
V == {view_expr}
Init == {a_init} /\ b \in S /\ c = 0
Next == {a_next} /\ b' = b /\ c' = (c + 1) % 2
===="#
                    );
                    let cfg = format!("CONSTANT S = {set_lit}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE\n");
                    let base = Arc::new(load(&src, &cfg));
                    let interp = tlx_runtime::explore(&*base, &opts);
                    let layout = Arc::new(Layout::new(vec![a_shape, mv_atom.clone(), Shape::Int { lo: 0, hi: 1 }]));
                    let model = EncModel::new(base.clone(), layout, vec![], &settings(true, true));
                    let got = tlx_runtime::explore(&model, &opts);
                    assert_eq!(got.outcome, Outcome::Ok);
                    assert_eq!(
                        (got.stats.generated, got.stats.distinct, got.stats.depth),
                        (interp.stats.generated, interp.stats.distinct, interp.stats.depth),
                        "mismatch for n={n_servers}, record={use_record}, view={view_expr}"
                    );
                }
            }
        }
    }
}

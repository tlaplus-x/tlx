//! Top-level state fingerprinting dispatch (`Fingerprint`), value-store
//! pressure fallback, shared variable-aware permutation helpers, and
//! `TLX_ESCAPE` fingerprinting.
//!
//! `VIEW` evaluation and `ProjectedView` word/digest fingerprinting live in
//! `view`; `SymView` orbit selection and TLC orbit-comparability checks live
//! in `sym_view`; `TLX_PARANOID` differential checkers live in `fp_paranoid`.

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_layout::permute::PermPlan;
use tlx_layout::Layout;
use tlx_native::fp_words;
use tlx_runtime::stats::{self, C, T};
use tlx_runtime::ModelError;
use tlx_value::{ScalarsetLayout, SymAtom, Value, ValueError};

use super::symmetry::{
    orbit_fp, orbit_fp_explicit, orbit_fp_explicit_plans, orbit_fp_factorized, orbit_fp_semi_factorized, RefDigests, SymmetryEngine,
    SymmetryPlans,
};
use super::{EncModel, SemFp, View};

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
                    SymmetryEngine::SemiFactorized(semi) => {
                        let fp = orbit_fp_semi_factorized(semi, &self.layout, words, self.sem.as_ref());
                        if self.paranoid {
                            let has_store = self.value_store().is_some();
                            if has_store {
                                tlx_layout::store::clear_full_hit();
                            }
                            self.check_semi_factor_generators(semi, words, Some(fp));
                            if has_store {
                                let _ = tlx_layout::store::take_full_hit();
                            }
                        }
                        Ok(fp)
                    }
                    SymmetryEngine::Explicit(plans) => {
                        let has_store = self.value_store().is_some();
                        let (fp, used_digest_fallback) =
                            self.explicit_orbit_fp_in(plans, order, &self.layout, self.sem.as_ref(), self.base.scalarset_layouts(), words)?;
                        if !used_digest_fallback && self.paranoid {
                            let check_orbit = (plans.bijective && self.sem.is_none()).then_some((plans, order.as_slice(), fp));
                            self.check_permutations(&plans.group, words, check_orbit);
                            if has_store && tlx_layout::store::take_full_hit() {
                                return self.explicit_orbit_fp_values(
                                    &plans.group,
                                    order,
                                    &self.layout,
                                    self.sem.as_ref(),
                                    self.base.scalarset_layouts(),
                                    words,
                                );
                            }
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

    /// Explicit-symmetry orbit fingerprint over `layout` with value-store
    /// pressure handling (`store_pressure()` and mid-orbit `StoreFull` retry
    /// fall back to `RefDigests` without interning losing permutation images).
    /// Returns `(fp, used_digest_fallback)` so paranoid callers can skip
    /// store-interning permutation walks once digest fallback has been chosen.
    pub(super) fn explicit_orbit_fp_in(
        &self,
        plans: &SymmetryPlans,
        order: &[usize],
        layout: &Layout,
        sem: Option<&SemFp>,
        var_layouts: Option<&[ScalarsetLayout]>,
        words: &[u64],
    ) -> Result<(u64, bool), ModelError> {
        let has_store = sem.and_then(|s| s.store.as_ref()).is_some();
        if has_store {
            tlx_layout::store::clear_full_hit();
        }
        if has_store && self.store_pressure() {
            return self.explicit_orbit_fp_values(&plans.group, order, layout, sem, var_layouts, words).map(|fp| (fp, true));
        }
        let fp = orbit_fp_explicit_plans(plans, order, layout, words, sem, None)?;
        if has_store && tlx_layout::store::take_full_hit() {
            // The failed insertion requested a collection: subsequent
            // fingerprints take the digest path until it runs. Finish
            // this one from decoded values instead of rematerializing
            // the image on a retry.
            return self.explicit_orbit_fp_values(&plans.group, order, layout, sem, var_layouts, words).map(|fp| (fp, true));
        }
        Ok((fp, false))
    }

    /// Explicit-symmetry orbit fingerprint under persistent value-store
    /// pressure (or after an interning attempt failed): compare and hash the
    /// same canonical words, taking each permuted top-level `Ref` slot's digest
    /// from its decoded value instead of interning the image.
    pub(super) fn explicit_orbit_fp_values(
        &self,
        group: &[Vec<PermPlan>],
        order: &[usize],
        layout: &Layout,
        sem: Option<&SemFp>,
        var_layouts: Option<&[ScalarsetLayout]>,
        words: &[u64],
    ) -> Result<u64, ModelError> {
        let digests = RefDigests::new(layout, words, self.base.symmetry_maps(), var_layouts);
        orbit_fp_explicit(group, order, layout, words, sem, Some(&digests))
    }

    /// Whether an interning attempt already failed and the store is waiting
    /// for its next collection (or a retry escalated to the transient
    /// fallback). Fingerprints then avoid rematerializing permutation images
    /// until the store has been reclaimed.
    pub(super) fn store_pressure(&self) -> bool {
        Self::transient_fallback() || self.value_store().is_some_and(|s| s.needs_gc())
    }

    /// Permute a single value of state variable `var` using `map`, respecting
    /// any position-typed `Int` scalarset layout for `var` and preserving
    /// untouched sub-values (including function-domain witnesses) via
    /// `permute_shared[_with_layout]`.
    pub(super) fn permute_var_value(
        &self,
        var: usize,
        val: &Value,
        map: &impl Fn(SymAtom) -> Option<Value>,
    ) -> Result<Option<Value>, ValueError> {
        let layout = self.base.scalarset_layouts().and_then(|ls| ls.get(var)).unwrap_or(&tlx_value::ScalarsetLayout::Plain);
        if layout.has_int_key() {
            tlx_value::ops::permute_shared_with_layout(val, layout, map)
        } else {
            tlx_value::ops::permute_shared(val, map)
        }
    }

    /// Permute every state variable value in `vals` using `map`, preserving
    /// untouched sub-values' function-domain representations (an interval
    /// domain stays an interval rather than being rebuilt as an enumerated
    /// function).
    pub(super) fn permute_state_values(&self, vals: &[Value], map: &impl Fn(SymAtom) -> Option<Value>) -> Result<Vec<Value>, ValueError> {
        vals.iter().enumerate().map(|(i, v)| self.permute_var_value(i, v, map).map(|image| image.unwrap_or_else(|| v.clone()))).collect()
    }

    fn escape_fp(&self, e: &crate::enc::escape::Escape, words: &[u64], level: u32) -> Result<u64, ModelError> {
        let vals = e.codec.decode(words);
        match &self.fp {
            Fingerprint::View(v) => self.escape_view_fp(v, &vals, level),
            Fingerprint::SymView { view, .. } => {
                let least = self.base.least_state_in_orbit(&vals).map_err(|e| self.base.count_generated_error(e))?;
                let vals = least.unwrap_or(vals);
                self.escape_view_fp(view, &vals, level)
            }
            Fingerprint::Symmetry { engine, order, check_tlc_errors } => {
                if (*check_tlc_errors || self.base.has_view())
                    && !vals.iter().enumerate().all(|(i, v)| self.base.value_is_orbit_cmp_safe(i, v))
                {
                    let _ = self.base.least_state_in_orbit(&vals).map_err(|e| self.base.count_generated_error(e))?;
                }
                let key = e.codec.key(words);
                if key.len() == self.layout.words {
                    return orbit_fp(engine, order, &self.layout, &key, self.sem.as_ref(), None);
                }
                match engine {
                    SymmetryEngine::Factorized(_) | SymmetryEngine::SemiFactorized(_) => {
                        let canon = self.base.canonical_total_orbit(&vals, order)?;
                        let canon_vals = canon.as_deref().unwrap_or(&vals);
                        let canon_words = e.codec.encode(canon_vals).map_err(|x| ModelError::new(format!("escape store: {x:?}")))?;
                        Ok(fp_words(&e.codec.key(&canon_words)))
                    }
                    SymmetryEngine::Explicit(_) => {
                        let mut best = key;
                        for m in self.base.symmetry_maps() {
                            let vals = self.permute_state_values(&vals, &|s| m.get(&s).cloned()).map_err(|x| self.base.error(x.into()))?;
                            let words = e.codec.encode(&vals).map_err(|x| ModelError::new(format!("escape store: {x:?}")))?;
                            let key = e.codec.key(&words);
                            let cmp = order.iter().find_map(|&i| {
                                let c = self.layout.cmp_var_raw(i, &key, &best);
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
                self.base.make_state_counted(&vals, level, "state").map(|s| s.fp)
            }
        }
    }

    fn escape_view_fp(&self, v: &View, vals: &[Value], level: u32) -> Result<u64, ModelError> {
        let v = match v {
            View::Projected(p) => return self.projected_values_fp(p, vals, true),
            View::Compiled(c) => c,
        };
        let expr = self.base.view_expr().expect("VIEW");
        let val = self
            .base
            .ip
            .eval(expr, &Env::default(), &Ctx::state(vals, level))
            .and_then(|x| Ok(x.normalize()?))
            .map_err(|x| self.base.count_generated_error(self.base.error(x)))?;
        let node = v.result_node();
        let mut out = vec![0; node.words()];
        if node.encode_semantic(&val, &mut out).is_err() {
            return tlx_layout::store::digest_of_value(&val)
                .map(|d| fp_words(&[u64::MAX, d]))
                .map_err(|x| ModelError::new(format!("escape VIEW: {x:?}")));
        }
        Ok(self.hash_view_words(v, &out))
    }
}

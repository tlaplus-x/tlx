//! Uniform precompiled orbit canonicalizer ([`SmallOrbitTable`]) for small
//! plain-word symmetry groups (`2 <= |G| <= 256`), shared by both
//! `FactorSymmetry` and `SymmetryEngine::Explicit`.

use std::cmp::Ordering;
use std::mem::size_of;
use std::sync::Arc;

use tlx_base::partition::for_each_non_identity_factor_img;
use tlx_layout::pack::FieldGroup;
use tlx_layout::permute::{AtomPerm, FactorGroupSpec, FactorPlan, PermPlan, WordPerm, WordPermBuilder, WordPermPool};
use tlx_layout::Layout;
use tlx_native::fp_words;
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use super::FACTOR_SCRATCH;

#[cfg(test)]
mod tests;

pub(super) const SMALL_ORBIT_MAX_GROUP_ORDER: usize = 256;
pub(super) const SMALL_ORBIT_MAX_BYTES: usize = 2 * 1024 * 1024;
const INLINE_WORDS: usize = 8;

/// Borrowed flat view of a pure word-group [`SmallOrbitTable`] for C-ABI
/// `tlx_orbit_ctx` construction (`plan_groups.is_empty()` and
/// `1 <= layout_words <= ORBIT_MAX_WORDS`).
pub(in crate::enc::model) struct RawWordOrbit<'a> {
    pub(in crate::enc::model) num_perms: u32,
    pub(in crate::enc::model) word_offsets: &'a [u32],
    pub(in crate::enc::model) word_perms: &'a [WordPerm],
    pub(in crate::enc::model) pool: &'a WordPermPool,
}

/// Precompiled orbit canonicalizer for small plain-word symmetry groups.
pub(in crate::enc::model) struct SmallOrbitTable {
    num_perms: usize,
    layout_words: usize,
    pool: WordPermPool,
    word_offsets: Box<[u32]>,
    /// Flat group-major `[group * num_perms + perm]` word permutation table.
    word_perms: Box<[WordPerm]>,
    plan_groups: Box<[(usize, usize, Box<[PermPlan]>)]>,
}

impl SmallOrbitTable {
    /// Compile a [`SmallOrbitTable`] for a factorized group `S_{n_1} x ... x S_{n_k}`.
    pub(super) fn from_factor_group(
        fg: &FactorGroupSpec,
        layout: &Layout,
        factor_plans: &[FactorPlan],
        var_layouts: Option<&[ScalarsetLayout]>,
    ) -> Option<Self> {
        let order = fg
            .factors
            .iter()
            .flat_map(|f| 2..=f.keys.len())
            .try_fold(1usize, |acc, k| acc.checked_mul(k).filter(|&o| o <= SMALL_ORBIT_MAX_GROUP_ORDER))?;
        let num_perms = order.checked_sub(1).filter(|&n| n >= 1)?;
        let active: Vec<bool> = factor_plans.iter().map(|p| !p.is_identity()).collect();
        let var_layout = |i: usize| var_layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
        let est = layout.word_groups().iter().try_fold(0usize, |acc, g| match g {
            FieldGroup::Word { index, words, .. } if *words > 1 && active[*index] => {
                Some(acc.saturating_add(PermPlan::estimate_bytes(&layout.vars[*index], var_layout(*index))?))
            }
            _ => Some(acc),
        })?;
        if est.saturating_mul(num_perms) > SMALL_ORBIT_MAX_BYTES {
            return None;
        }
        let mut row: Vec<Option<PermPlan>> = vec![None; layout.vars.len()];
        Self::build(layout, num_perms, &active, |emit| {
            let mut ok = true;
            for_each_non_identity_factor_img(fg, |img| {
                if !ok {
                    return;
                }
                let (img_owned, fg_owned): (Box<[u16]>, _) = (img.into(), fg.clone());
                let perm: AtomPerm = Arc::new(move |v: &Value| {
                    SymAtom::from_any_value(v)
                        .and_then(|a| fg_owned.lookup(a))
                        .map(|(g, k)| fg_owned.factors[g].keys[img_owned[fg_owned.factors[g].offset + k] as usize].to_value())
                        .unwrap_or_else(|| v.clone())
                });
                for (i, _) in active.iter().enumerate().filter(|(_, &a)| a) {
                    let Some(p) = PermPlan::compile_with_layout(&layout.vars[i], &perm, var_layout(i)) else {
                        ok = false;
                        return;
                    };
                    row[i] = Some(p);
                }
                ok = emit(&|i| row[i].as_ref());
                row.fill(None);
            });
            ok
        })
    }

    /// Compile a [`SmallOrbitTable`] for an explicit subgroup (`SymmetryPlans`).
    pub(super) fn from_explicit_plans(layout: &Layout, group: &[Vec<PermPlan>]) -> Option<Self> {
        let num_perms = group.len();
        if num_perms == 0 || num_perms >= SMALL_ORBIT_MAX_GROUP_ORDER {
            return None;
        }
        let active: Vec<bool> = (0..layout.vars.len()).map(|i| group.iter().any(|ps| !ps[i].is_identity())).collect();
        let mut est = 0usize;
        for g in layout.word_groups() {
            if let FieldGroup::Word { index, words, .. } = g {
                if *words > 1 && active[*index] {
                    for ps in group {
                        est = est.saturating_add(ps[*index].retained_bytes());
                        if est > SMALL_ORBIT_MAX_BYTES {
                            return None;
                        }
                    }
                }
            }
        }
        Self::build(layout, num_perms, &active, |emit| group.iter().all(|ps| emit(&|i| Some(&ps[i]))))
    }

    fn build(
        layout: &Layout,
        num_perms: usize,
        active: &[bool],
        drive: impl FnOnce(&mut dyn for<'a> FnMut(&'a (dyn Fn(usize) -> Option<&'a PermPlan> + 'a)) -> bool) -> bool,
    ) -> Option<Self> {
        if layout.words == 0 || (0..layout.vars.len()).any(|i| layout.node(i).has_dyn_or_ref() || layout.node(i).has_dynamic_witness()) {
            return None;
        }
        let (mut w_meta, mut p_meta) = (Vec::new(), Vec::new());
        for g in layout.word_groups() {
            match g {
                FieldGroup::Packed { word, fields } if fields.iter().any(|&(i, _)| active[i]) => w_meta.push((*word, g)),
                FieldGroup::Word { index, offset, words: 1 } if active[*index] => w_meta.push((*offset, g)),
                FieldGroup::Word { index, offset, words } if *words > 1 && active[*index] => p_meta.push((*offset, *words, *index)),
                _ => {}
            }
        }
        if w_meta.is_empty() && p_meta.is_empty() {
            return None;
        }
        let word_group_bytes =
            w_meta.len().saturating_mul(size_of::<u32>().saturating_add(num_perms.saturating_mul(size_of::<WordPerm>())));
        let base_bytes =
            (size_of::<Self>() - size_of::<WordPermPool>()).saturating_add(word_group_bytes).saturating_add(p_meta.len().saturating_mul(
                size_of::<(usize, usize, Box<[PermPlan]>)>().saturating_add(num_perms.saturating_mul(size_of::<PermPlan>())),
            ));
        if base_bytes.saturating_add(size_of::<WordPermPool>()) > SMALL_ORBIT_MAX_BYTES {
            return None;
        }
        w_meta.sort_by_key(|&(off, _)| off);
        p_meta.sort_by_key(|&(off, w, _)| (w, off));
        let word_offsets: Box<[u32]> = w_meta.iter().map(|&(o, _)| u32::try_from(o).ok()).collect::<Option<Vec<_>>>()?.into();
        let mut word_perms = vec![WordPerm::IDENTITY; w_meta.len().checked_mul(num_perms)?];
        let mut p_specs: Vec<_> = p_meta.into_iter().map(|(o, w, i)| (o, w, i, Vec::with_capacity(num_perms))).collect();

        const ID: PermPlan = PermPlan::Copy(1);
        let (mut builder, mut plan_bytes, mut perm_idx) = (WordPermBuilder::default(), base_bytes, 0usize);
        let ok = drive(&mut |plan_of| {
            if perm_idx >= num_perms {
                return false;
            }
            for (g, &(_, grp)) in w_meta.iter().enumerate() {
                let wp = match grp {
                    FieldGroup::Packed { fields, .. } => builder.compile_packed_word(fields, |i| plan_of(i).unwrap_or(&ID)),
                    FieldGroup::Word { index, .. } => plan_of(*index).and_then(|p| builder.compile_plan(p)),
                };
                let Some(wp) = wp else { return false };
                if builder.pool_bytes().saturating_add(plan_bytes) > SMALL_ORBIT_MAX_BYTES {
                    return false;
                }
                word_perms[g * num_perms + perm_idx] = wp;
            }
            for (_, _, index, perms) in &mut p_specs {
                let Some(p) = plan_of(*index) else { return false };
                plan_bytes = plan_bytes.saturating_add(p.retained_bytes());
                if builder.pool_bytes().saturating_add(plan_bytes) > SMALL_ORBIT_MAX_BYTES {
                    return false;
                }
                perms.push(p.clone());
            }
            perm_idx += 1;
            true
        });
        let table = (ok && perm_idx == num_perms).then(|| Self {
            num_perms,
            layout_words: layout.words,
            pool: builder.finish(),
            word_offsets,
            word_perms: word_perms.into(),
            plan_groups: p_specs.into_iter().map(|(o, w, _, v)| (o, w, v.into())).collect(),
        })?;
        (table.retained_bytes() <= SMALL_ORBIT_MAX_BYTES).then_some(table)
    }

    /// Borrow a flat read-only view for C-ABI `tlx_orbit_ctx` construction
    /// whenever every active variable lowered to `WordPerm` (`plan_groups` is
    /// empty) and total state width fits within `max_words` (`<= 8`).
    #[inline(always)]
    pub(in crate::enc::model) fn raw_word_orbit(&self, max_words: usize) -> Option<RawWordOrbit<'_>> {
        if !self.plan_groups.is_empty() || self.word_offsets.is_empty() || self.layout_words == 0 || self.layout_words > max_words {
            return None;
        }
        Some(RawWordOrbit {
            num_perms: u32::try_from(self.num_perms).ok()?,
            word_offsets: &self.word_offsets,
            word_perms: &self.word_perms,
            pool: &self.pool,
        })
    }

    /// Exact conservative retained footprint of this table in bytes.
    pub(super) fn retained_bytes(&self) -> usize {
        let w = self.word_offsets.len() * size_of::<u32>() + self.word_perms.len() * size_of::<WordPerm>();
        let p: usize = self
            .plan_groups
            .iter()
            .map(|(_, _, ps)| {
                size_of::<(usize, usize, Box<[PermPlan]>)>()
                    + ps.len() * size_of::<PermPlan>()
                    + ps.iter().map(PermPlan::retained_bytes).sum::<usize>()
            })
            .sum();
        (size_of::<Self>() - size_of::<WordPermPool>() + self.pool.retained_bytes()).saturating_add(w).saturating_add(p)
    }

    /// Write the word-ordered canonical representative of plain-word state
    /// `words` into `dst`.
    #[inline]
    pub(super) fn canonicalize_into(&self, words: &[u64], dst: &mut Vec<u64>) {
        let w = words.len();
        dst.resize(w, 0);
        if w <= INLINE_WORDS {
            let mut cand = [0u64; INLINE_WORDS];
            self.canonicalize(words, dst, &mut cand[..w]);
            return;
        }
        FACTOR_SCRATCH.with(|s| {
            let mut scratch = s.borrow_mut();
            let mut cand = scratch.take_words(w);
            self.canonicalize(words, dst, &mut cand);
            scratch.recycle_words(cand);
        });
    }

    /// Word-ordered canonical orbit fingerprint of plain-word state `words`.
    #[inline]
    pub(in crate::enc::model) fn orbit_fp(&self, words: &[u64]) -> u64 {
        let w = words.len();
        if w <= INLINE_WORDS {
            let (mut best, mut cand) = ([0u64; INLINE_WORDS], [0u64; INLINE_WORDS]);
            self.canonicalize(words, &mut best[..w], &mut cand[..w]);
            return fp_words(&best[..w]);
        }
        FACTOR_SCRATCH.with(|s| {
            let mut scratch = s.borrow_mut();
            let (mut best, mut cand) = (scratch.take_words(w), scratch.take_words(w));
            self.canonicalize(words, &mut best, &mut cand);
            let fp = fp_words(&best);
            scratch.recycle_words(cand);
            scratch.recycle_words(best);
            fp
        })
    }

    #[inline(always)]
    fn canonicalize(&self, words: &[u64], best: &mut [u64], cand: &mut [u64]) {
        best.copy_from_slice(words);
        let num_groups = self.word_offsets.len();
        let num_perms = self.num_perms;
        let (off0, src0, mut best0) = if num_groups > 0 {
            let o = self.word_offsets[0] as usize;
            (o, words[o], best[o])
        } else {
            (0, 0, 0)
        };
        'perm: for p in 0..num_perms {
            let mut less = false;
            if num_groups > 0 {
                let Some(c0) = self.word_perms[p].eval_le(&self.pool, src0, best0) else { continue 'perm };
                less = c0 < best0;
                cand[off0] = c0;
                for g in 1..num_groups {
                    let off = self.word_offsets[g] as usize;
                    let wp = &self.word_perms[g * num_perms + p];
                    let c = if !less {
                        let b = best[off];
                        let Some(c) = wp.eval_le(&self.pool, words[off], b) else { continue 'perm };
                        less = c < b;
                        c
                    } else {
                        wp.eval(&self.pool, words[off])
                    };
                    cand[off] = c;
                }
            }
            for &(off, w, ref perms) in &self.plan_groups {
                let end = off + w;
                perms[p].apply(&words[off..end], &mut cand[off..end]);
                if !less {
                    match cand[off..end].cmp(&best[off..end]) {
                        Ordering::Greater => continue 'perm,
                        Ordering::Less => less = true,
                        Ordering::Equal => {}
                    }
                }
            }
            if less {
                if num_groups > 0 {
                    best0 = cand[off0];
                    for &off in &self.word_offsets {
                        let off = off as usize;
                        best[off] = cand[off];
                    }
                }
                self.plan_groups.iter().for_each(|&(off, w, _)| best[off..off + w].copy_from_slice(&cand[off..off + w]));
            }
        }
    }

    #[cfg(test)]
    pub(super) fn active_word_ranges(&self) -> Vec<std::ops::Range<usize>> {
        self.word_offsets.iter().map(|&o| o as usize..o as usize + 1).chain(self.plan_groups.iter().map(|&(o, w, _)| o..o + w)).collect()
    }
}

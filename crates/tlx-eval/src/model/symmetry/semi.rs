//! Semi-factorized direct-product symmetry groups `H x prod_g Sym(K_g)`.
//!
//! Pairs a small explicit kind-preserving bijective residual subgroup `H`
//! (`2 <= |H| <= 64`) with a support-disjoint factorized full-symmetric product
//! `prod_g Sym(K_g)` (`prod_g |K_g|! >= 6`), enabling `O(|H|)` partition-
//! refinement canonicalization per state without materializing
//! `|H| * prod_g |K_g|!` permutations.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::ops::ControlFlow;

use tlx_base::partition::{Partition, INLINE_KEYS};
use tlx_value::{ScalarsetLayout, SymAtom};

use crate::error::EResult;

use super::factor::{FactorizedGroup, FallbackOrder};
use super::{
    cmp_images_with_mode, compose, ChosenPerm, CmpMode, FastPerm, ImageOrder, Perm, PermMap, StateVals, MAX_FALLBACK_SEEN,
    MAX_MATERIALIZED_ORDER,
};

/// A support-disjoint direct product `H x prod_g Sym(K_g)`.
#[derive(Clone)]
pub(super) struct SemiFactorizedGroup {
    /// Non-identity elements of the residual subgroup `H` (`1 <= len <= 63`).
    pub(super) cosets: Vec<FastPerm>,
    /// Original `Perm` maps for `cosets` in the same order.
    pub(super) raw_cosets: Vec<Perm>,
    /// Disjoint full symmetric-group product `prod_g Sym(K_g)`.
    pub(super) fg: FactorizedGroup,
    /// Sorted compact keys of all atoms moved by `H` or `fg`.
    pub(super) moved: Vec<u64>,
    /// Exact group order `(|H|) * fg.order`, saturating at `u128::MAX`.
    pub(super) order: u128,
    /// Deduplicated non-empty generators as `(h_idx, f_img)` pairs (`h_idx == 0`
    /// is identity in `H`, `1..=cosets.len()` indexes `cosets[h_idx - 1]`), for
    /// exact TLC fallible-comparison walk order.
    orig_gens: Vec<(u8, Vec<u16>)>,
    /// Multiplication table `h_mul[a * h_ord + b] = index of (h_a ∘ h_b)` in `0..h_ord`.
    h_mul: Vec<u8>,
}

impl SemiFactorizedGroup {
    pub(super) fn new(gens: &[Perm], raw_cosets: Vec<Perm>, full_factors: Vec<Vec<SymAtom>>) -> EResult<Self> {
        let fg = FactorizedGroup::new(full_factors, FallbackOrder::DisjointFull)?;
        let cosets: Vec<FastPerm> = raw_cosets.iter().map(FastPerm::new).collect();
        let h_ord = cosets.len() + 1;
        let mut h_mul = vec![0u8; h_ord * h_ord];
        for a in 0..h_ord {
            for b in 0..h_ord {
                let idx = if a == 0 {
                    b
                } else if b == 0 {
                    a
                } else {
                    let c = compose(&raw_cosets[a - 1], &raw_cosets[b - 1]);
                    if c.is_empty() {
                        0
                    } else {
                        raw_cosets.iter().position(|p| p == &c).expect("residual subgroup H is closed") + 1
                    }
                };
                h_mul[a * h_ord + b] = idx as u8;
            }
        }
        let h_keys: HashSet<SymAtom> = raw_cosets.iter().flat_map(|p| p.keys().copied()).collect();
        let id_img = fg.identity_img();
        let mut orig_gens: Vec<(u8, Vec<u16>)> = Vec::new();
        for g in gens {
            if g.is_empty() {
                continue;
            }
            let mut h_part: Perm = HashMap::new();
            for (&k, v) in g {
                if h_keys.contains(&k) {
                    h_part.insert(k, v.clone());
                }
            }
            let h_idx = if h_part.is_empty() {
                0u8
            } else {
                (raw_cosets.iter().position(|p| p == &h_part).expect("H generator component in H") + 1) as u8
            };
            let f_img = fg.perm_to_img(g);
            if h_idx == 0 && f_img == id_img {
                continue;
            }
            let entry = (h_idx, f_img);
            if !orig_gens.contains(&entry) {
                orig_gens.push(entry);
            }
        }
        let mut moved: Vec<u64> = cosets
            .iter()
            .flat_map(|p| p.0.iter().map(|(k, _)| *k))
            .chain(fg.factors.iter().flat_map(|f| f.keys.iter().map(|a| a.compact_key())))
            .collect();
        moved.sort_unstable();
        moved.dedup();
        let order = (h_ord as u128).saturating_mul(fg.order);
        Ok(Self { cosets, raw_cosets, fg, moved, order, orig_gens, h_mul })
    }

    #[inline]
    pub(super) fn h_order(&self) -> usize {
        self.cosets.len() + 1
    }

    #[inline]
    pub(super) fn is_moved(&self, atom: SymAtom) -> bool {
        self.moved.binary_search(&atom.compact_key()).is_ok()
    }

    /// Build a `ChosenPerm` for `(coset_idx, f_img)` (`None` when both are identity).
    pub(super) fn to_chosen_perm(&self, coset_idx: Option<usize>, f_img: Option<Vec<u16>>) -> Option<ChosenPerm<'_>> {
        match (coset_idx, f_img) {
            (None, None) => None,
            (Some(ci), None) => Some(ChosenPerm::borrowed(&self.cosets[ci])),
            (None, Some(img)) => Some(ChosenPerm::factor_heap(&self.fg, img)),
            (Some(ci), Some(img)) => {
                if self.fg.total_keys <= INLINE_KEYS {
                    let mut arr = [0u16; INLINE_KEYS];
                    arr[..self.fg.total_keys].copy_from_slice(&img);
                    Some(ChosenPerm::semi_inline(&self.cosets[ci], &self.fg, arr))
                } else {
                    Some(ChosenPerm::semi_heap(&self.cosets[ci], &self.fg, img))
                }
            }
        }
    }

    /// Extract the flat target-index image table from a winning `Partition`.
    pub(super) fn extract_img(&self, part: &Partition) -> Vec<u16> {
        let mut img = vec![0u16; self.fg.total_keys];
        part.fill_img_slice(&self.fg, &mut img);
        img
    }

    /// Materialize all `order - 1` non-identity `Perm` maps in canonical
    /// mixed-radix `(h_idx, fg_rank)` order (`order <= MAX_MATERIALIZED_ORDER`).
    pub(super) fn materialize_perms(&self) -> Vec<Perm> {
        debug_assert!(self.order <= MAX_MATERIALIZED_ORDER);
        let mut out = Vec::with_capacity(self.order.saturating_sub(1) as usize);
        let fg_perms = self.fg.materialize_perms();
        // `h_idx == 0` (identity in H): non-identity elements of `fg`.
        out.extend(fg_perms.iter().cloned());
        // `h_idx == 1..=cosets.len()`: `h` alone, then `h * f` for each non-id `f`.
        for h in &self.raw_cosets {
            out.push(h.clone());
            for f in &fg_perms {
                let mut combined = h.clone();
                combined.extend(f.iter().map(|(&k, v)| (k, v.clone())));
                out.push(combined);
            }
        }
        out
    }

    /// Mixed-radix index into `materialize_perms()` for `(h_idx, f_img)`
    /// (`None` when both are identity).
    pub(super) fn rank_of_semi(&self, h_idx: u8, f_img: Option<&[u16]>) -> Option<usize> {
        debug_assert!(self.order <= MAX_MATERIALIZED_ORDER);
        let fg_ord = self.fg.order as usize;
        let f_rank = f_img.and_then(|img| self.fg.rank_of_img(img)).map_or(0, |r| r + 1);
        let rank = (h_idx as usize) * fg_ord + f_rank;
        rank.checked_sub(1)
    }

    /// Lazily stream every non-identity `(h_idx, f_img)` element of `H x F` in
    /// exact `close_under_composition` BFS order from `orig_gens`, without
    /// capping at order 720.
    pub(super) fn for_each_perm_tlc_order(&self, mut visit: impl FnMut(u8, &[u16]) -> EResult<ControlFlow<()>>) -> EResult<()> {
        let h_ord = self.h_order();
        self.fg.stream_explicit_bfs_closure(
            self.order,
            h_ord,
            self.orig_gens.iter().map(|(h, f)| (*h, f.as_slice())),
            |hi, hj| self.h_mul[hi as usize * h_ord + hj as usize],
            &mut visit,
        )
    }
}

/// Lazily walk permutations of `semi` in exact TLC `close_under_composition`
/// order when `!is_orbit_cmp_safe`, returning the winning `(coset_idx, f_img)`
/// (or `None` for identity).
pub(super) fn choose_semi_factorized_lazy_ordered(
    semi: &SemiFactorizedGroup,
    vals: &mut StateVals,
    order: &[usize],
    layouts: Option<&[ScalarsetLayout]>,
) -> EResult<Option<(Option<usize>, Option<Vec<u16>>)>> {
    let mut support_h: Vec<u64> = Vec::new();
    let mut support_f: Vec<(usize, u16)> = Vec::new();
    let h_moved: Vec<u64> = {
        let mut v: Vec<u64> = semi.cosets.iter().flat_map(|p| p.0.iter().map(|(k, _)| *k)).collect();
        v.sort_unstable();
        v.dedup();
        v
    };
    let mut has_lazy = false;
    for &i in order {
        let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
        let stopped = l
            .visit_sym_atoms(vals.get(i), &mut |atom| match atom {
                Some(a) => {
                    let key = a.compact_key();
                    if h_moved.binary_search(&key).is_ok() && !support_h.contains(&key) {
                        support_h.push(key);
                    } else if let Some((g, k)) = semi.fg.lookup(a) {
                        let entry = (semi.fg.factors[g].offset + k, k as u16);
                        if !support_f.contains(&entry) {
                            support_f.push(entry);
                        }
                    }
                    ControlFlow::Continue(())
                }
                None => ControlFlow::Break(()),
            })
            .is_break();
        if stopped {
            has_lazy = true;
            break;
        }
    }
    let dedup = !has_lazy && (support_h.len() < h_moved.len() || support_f.len() < semi.fg.total_keys);
    let mut seen: HashSet<(Vec<u64>, Vec<u16>)> = HashSet::new();
    let mut h_key: Vec<u64> = Vec::new();
    let mut orders: Vec<Option<ImageOrder>> = std::iter::repeat_with(|| None).take(vals.len()).collect();
    let mut best: Option<(Option<usize>, Option<Vec<u16>>)> = None;
    let id_img = semi.fg.identity_img();

    semi.for_each_perm_tlc_order(|h_idx, f_img| {
        let h_opt = (h_idx > 0).then(|| &semi.cosets[h_idx as usize - 1]);
        if dedup {
            let h_id = match h_opt {
                None => {
                    h_key.clear();
                    h_key.extend_from_slice(&support_h);
                    true
                }
                Some(hp) => {
                    let ok = hp.images(&support_h, &mut h_key);
                    debug_assert!(ok, "semi-factorized coset is atom-valued");
                    h_key == support_h
                }
            };
            let f_id = support_f.iter().all(|&(flat, k)| f_img[flat] == k);
            if h_id && f_id {
                return Ok(ControlFlow::Continue(()));
            }
            let f_key: Vec<u16> = support_f.iter().map(|&(flat, _)| f_img[flat]).collect();
            let key = (h_key.clone(), f_key);
            if seen.contains(&key) {
                return Ok(ControlFlow::Continue(()));
            }
            if seen.len() < MAX_FALLBACK_SEEN {
                seen.insert(key);
            }
        }
        let f_is_id = f_img == id_img.as_slice();
        let cand_pm = PermMap::from_semi(h_opt, &semi.fg, (!f_is_id).then_some(f_img));
        let best_pm = match &best {
            None => PermMap::Id,
            Some((bh, bf)) => PermMap::from_semi(bh.map(|bi| &semi.cosets[bi]), &semi.fg, bf.as_deref()),
        };
        for &i in order {
            let v = vals.get(i);
            let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
            match cmp_images_with_mode(CmpMode::Tlc, cand_pm, v, best_pm, v, l, &mut orders[i])? {
                Ordering::Greater => break,
                Ordering::Equal => {}
                Ordering::Less => {
                    best = Some(((h_idx as usize).checked_sub(1), (!f_is_id).then(|| f_img.to_vec())));
                    orders.iter_mut().for_each(|o| *o = None);
                    break;
                }
            }
        }
        Ok(ControlFlow::Continue(()))
    })?;
    Ok(best)
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use tlx_value::{ScalarsetLayout, Sym, SymAtom, Value};

    use super::super::{ChosenPerm, Group, GroupKind, Perm, StateVals};

    fn atom_m(s: &str) -> SymAtom {
        SymAtom::Model(Sym::new(s))
    }

    fn atom_s(s: &str) -> SymAtom {
        SymAtom::Str(Sym::new(s))
    }

    fn perm_from_pairs(pairs: &[(SymAtom, Value)]) -> Perm {
        pairs.iter().filter(|(k, v)| k.to_value() != *v).map(|(k, v)| (*k, v.clone())).collect()
    }

    fn full_sym_gens(atoms: &[SymAtom]) -> Vec<Perm> {
        let mut out = Vec::new();
        for w in atoms.windows(2) {
            out.push(perm_from_pairs(&[(w[0], w[1].to_value()), (w[1], w[0].to_value())]));
        }
        out
    }

    fn cycle_gen(atoms: &[SymAtom]) -> Perm {
        let n = atoms.len();
        let pairs: Vec<(SymAtom, Value)> = (0..n).map(|i| (atoms[i], atoms[(i + 1) % n].to_value())).collect();
        perm_from_pairs(&pairs)
    }

    fn reflect_gen(atoms: &[SymAtom]) -> Perm {
        let n = atoms.len();
        let pairs: Vec<(SymAtom, Value)> = (0..n).map(|i| (atoms[i], atoms[(n - 1 - i) % n].to_value())).collect();
        perm_from_pairs(&pairs)
    }

    fn apply_chosen(p: Option<ChosenPerm<'_>>, vals: &[Value], layouts: Option<&[ScalarsetLayout]>) -> Vec<Value> {
        match p {
            None => vals.to_vec(),
            Some(cp) => vals
                .iter()
                .enumerate()
                .map(|(i, v)| {
                    let l = layouts.and_then(|ls| ls.get(i)).unwrap_or(&ScalarsetLayout::Plain);
                    cp.apply_with_layout(v, l).unwrap().unwrap_or_else(|| v.clone())
                })
                .collect(),
        }
    }

    fn brute_explicit_group(gens: &[Perm], layouts: Option<Vec<ScalarsetLayout>>) -> Group {
        let mut g = Group::explicit(super::super::closure(gens.to_vec()));
        g.set_layouts(super::super::SymLayoutSpec::from_var_layouts(layouts));
        g
    }

    #[test]
    fn coupled_aut2_times_sym_k_matches_explicit_across_sizes_and_perturbations() {
        let a = [atom_m("sf_a0"), atom_m("sf_a1")];
        let b = [atom_m("sf_b0"), atom_m("sf_b1")];
        let aut2 = perm_from_pairs(&[(a[0], a[1].to_value()), (a[1], a[0].to_value()), (b[0], b[1].to_value()), (b[1], b[0].to_value())]);

        for k_len in [3usize, 4, 5] {
            let ks: Vec<SymAtom> = (0..k_len).map(|i| atom_m(&format!("sf_k{k_len}_{i}"))).collect();
            let mut gens = vec![aut2.clone()];
            gens.extend(full_sym_gens(&ks));
            // Also test reversed generator declaration order.
            let mut rev_gens = gens.clone();
            rev_gens.reverse();

            let semi = Group::from_generators(gens.clone()).unwrap();
            let semi_rev = Group::from_generators(rev_gens).unwrap();
            let exp = brute_explicit_group(&gens, None);

            assert!(matches!(semi.kind, GroupKind::SemiFactorized(_)), "Aut(2) x S_{k_len} must be SemiFactorized");
            assert!(matches!(semi_rev.kind, GroupKind::SemiFactorized(_)), "reversed Aut(2) x S_{k_len} must be SemiFactorized");
            let (cosets, factors) = semi.semi_factorized_symmetry().expect("semi_factorized_symmetry");
            assert_eq!(cosets.len(), 1);
            assert_eq!(factors.len(), 1);
            assert_eq!(factors[0].len(), k_len);
            assert_eq!(semi.symmetry_maps().len(), exp.symmetry_maps().len());
            assert_eq!(semi.symmetry_maps_tlc_order().unwrap().len(), exp.symmetry_maps().len());

            // Sample diverse states (records, functions, sets) and verify identical canonical
            // representatives and orbit partitions.
            let order = [0, 1, 2];
            for (ai, &av) in a.iter().enumerate() {
                for bi in 0..2 {
                    for k0 in 0..k_len {
                        for k1 in 0..k_len {
                            let st = [
                                av.to_value(),
                                Value::fcn_from_pairs(vec![(b[0].to_value(), ks[k0].to_value()), (b[1].to_value(), ks[k1].to_value())])
                                    .unwrap(),
                                Value::set_from(vec![ks[k0].to_value(), ks[(k1 + 1) % k_len].to_value()]).unwrap(),
                            ];
                            let got = apply_chosen(semi.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None);
                            let got_rev = apply_chosen(semi_rev.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None);
                            let want = apply_chosen(exp.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None);
                            assert_eq!(got, want, "least_perm mismatch for k={k_len} ({ai},{bi},{k0},{k1})");
                            assert_eq!(got_rev, want, "reversed least_perm mismatch for k={k_len}");

                            let got_tot = apply_chosen(semi.least_total_state_perm(&st, &order).unwrap(), &st, None);
                            let want_tot = apply_chosen(exp.least_total_state_perm(&st, &order).unwrap(), &st, None);
                            assert_eq!(got_tot, want_tot, "least_total_state_perm mismatch for k={k_len}");

                            let tup = Value::tuple(st.to_vec());
                            let got_one =
                                apply_chosen(semi.least_total_perm_with_layout(&tup, None).unwrap(), std::slice::from_ref(&tup), None);
                            let want_one =
                                apply_chosen(exp.least_total_perm_with_layout(&tup, None).unwrap(), std::slice::from_ref(&tup), None);
                            assert_eq!(got_one, want_one, "least_total_perm_with_layout mismatch for k={k_len}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn cyclic_c4_and_dihedral_d4_multi_factor_match_explicit_and_large_order_skips_materialization() {
        let ring: Vec<SymAtom> = (0..4).map(|i| atom_m(&format!("sf_r{i}"))).collect();
        let k1: Vec<SymAtom> = (0..3).map(|i| atom_m(&format!("sf_m1_{i}"))).collect();
        let k2: Vec<SymAtom> = (0..3).map(|i| atom_s(&format!("sf_s2_{i}"))).collect();

        // 1. C_4 x Sym(K1) (order 4 * 6 = 24)
        let mut c4_gens = vec![cycle_gen(&ring)];
        c4_gens.extend(full_sym_gens(&k1));
        let c4_semi = Group::from_generators(c4_gens.clone()).unwrap();
        let c4_exp = brute_explicit_group(&c4_gens, None);
        assert!(matches!(c4_semi.kind, GroupKind::SemiFactorized(_)));
        assert_eq!(c4_semi.semi_factorized_symmetry().unwrap().0.len(), 3);

        // 2. D_4 x Sym(K1) x Sym(K2) (3 sorts, 2 full factors: Model + Str, order 8 * 6 * 6 = 288)
        let mut d4_gens = vec![cycle_gen(&ring), reflect_gen(&ring)];
        d4_gens.extend(full_sym_gens(&k1));
        d4_gens.extend(full_sym_gens(&k2));
        let d4_semi = Group::from_generators(d4_gens.clone()).unwrap();
        let d4_exp = brute_explicit_group(&d4_gens, None);
        assert!(matches!(d4_semi.kind, GroupKind::SemiFactorized(_)));
        let (d4_cosets, d4_factors) = d4_semi.semi_factorized_symmetry().unwrap();
        assert_eq!(d4_cosets.len(), 7);
        assert_eq!(d4_factors.len(), 2);

        let order = [0, 1, 2];
        for r in 0..4 {
            for a in 0..3 {
                for b in 0..3 {
                    let st = [
                        Value::tuple(vec![ring[r].to_value(), ring[(r + 1) % 4].to_value()]),
                        Value::set_from(vec![k1[a].to_value(), k1[(a + 1) % 3].to_value()]).unwrap(),
                        Value::fcn_from_pairs(vec![
                            (k2[0].to_value(), ring[(r + b) % 4].to_value()),
                            (k2[1].to_value(), ring[(r + 2) % 4].to_value()),
                            (k2[2].to_value(), k2[b].to_value()),
                        ])
                        .unwrap(),
                    ];
                    let got_c4 = apply_chosen(c4_semi.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None);
                    let want_c4 = apply_chosen(c4_exp.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None);
                    assert_eq!(got_c4, want_c4, "C_4 x S_3 mismatch");

                    let got_d4 = apply_chosen(d4_semi.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None);
                    let want_d4 = apply_chosen(d4_exp.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None);
                    assert_eq!(got_d4, want_d4, "D_4 x S_3(Model) x S_3(Str) mismatch");
                }
            }
        }

        // 3. Large order (> 720): C_4 x Sym(6) (order 4 * 720 = 2,880 > 720) must NOT materialize symmetry_maps.
        let k6: Vec<SymAtom> = (0..6).map(|i| atom_m(&format!("sf_k6_{i}"))).collect();
        let mut big_gens = vec![cycle_gen(&ring)];
        big_gens.extend(full_sym_gens(&k6));
        let big = Group::from_generators(big_gens).unwrap();
        assert!(matches!(big.kind, GroupKind::SemiFactorized(_)));
        assert!(big.symmetry_maps().is_empty(), "order 2,880 > 720 must not materialize symmetry_maps");
        assert!(big.symmetry_maps_tlc_order().is_none());
        let st_big = [ring[3].to_value(), k6[5].to_value(), Value::set_from(vec![k6[4].to_value(), k6[2].to_value()]).unwrap()];
        let canon = apply_chosen(big.least_perm(&mut StateVals::Given(&st_big), &order).unwrap(), &st_big, None);
        assert!(big.least_perm(&mut StateVals::Given(&canon), &order).unwrap().is_none(), "canonical state must be fixed point");
    }

    #[test]
    fn int_scalarset_full_factor_with_subgroup_and_fallible_tlc_order_match_explicit() {
        // Position-typed Int scalarset K = {1, 2, 3} with coupled Aut(2) on ModelValues.
        let a = [atom_m("sf_ia0"), atom_m("sf_ia1")];
        let b = [atom_m("sf_ib0"), atom_m("sf_ib1")];
        let ints = [SymAtom::Int(1), SymAtom::Int(2), SymAtom::Int(3)];
        let aut2 = perm_from_pairs(&[(a[0], a[1].to_value()), (a[1], a[0].to_value()), (b[0], b[1].to_value()), (b[1], b[0].to_value())]);
        let mut gens = vec![aut2];
        gens.extend(full_sym_gens(&ints));
        let layouts = vec![ScalarsetLayout::Plain, ScalarsetLayout::IntKey, ScalarsetLayout::Plain];

        let mut semi = Group::from_generators(gens.clone()).unwrap();
        semi.set_layouts(super::super::SymLayoutSpec::from_var_layouts(Some(layouts.clone())));
        let exp = brute_explicit_group(&gens, Some(layouts.clone()));
        assert!(matches!(semi.kind, GroupKind::SemiFactorized(_)));

        let order = [0, 1, 2];
        for (ai, &av) in a.iter().enumerate() {
            for iv in 1..=3i64 {
                // Var 1 is IntKey (permuted by S_3), var 2 is Plain Int (unpermuted!).
                let st = [av.to_value(), Value::Int(iv), Value::Int(3)];
                let got = apply_chosen(semi.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, Some(&layouts));
                let want = apply_chosen(exp.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, Some(&layouts));
                assert_eq!(got, want, "IntKey semi-factorized mismatch ({ai}, {iv})");
                assert_eq!(got[2], Value::Int(3), "Plain Int slot must remain unpermuted");
            }
        }

        // Fallible TLC comparison (`!is_orbit_cmp_safe`): comparing Int vs Str
        // inside a function range must fail identically in SemiFactorized and Explicit.
        let bad_state = [
            Value::fcn_from_pairs(vec![(a[0].to_value(), Value::Int(1)), (a[1].to_value(), Value::Str(Sym::new("sf_untyped")))]).unwrap(),
            Value::Int(2),
            Value::Int(0),
        ];
        assert!(!semi.value_is_orbit_cmp_safe(0, &bad_state[0]));
        let semi_err = semi.least_perm(&mut StateVals::Given(&bad_state), &order).err();
        let exp_err = exp.least_perm(&mut StateVals::Given(&bad_state), &order).err();
        assert!(semi_err.is_some() && exp_err.is_some(), "expected TLC incomparable error: semi={semi_err:?} exp={exp_err:?}");

        // Fallible TLC walk where an earlier variable decides every comparison
        // that would swap `bad_state[0]`'s incompatible values, and a pure
        // factor permutation (`h_idx == 0`) improves the winning representative.
        let probe = [bad_state[0].clone(), Value::Int(3), a[0].to_value()];
        let probe_order = [2, 1, 0];
        let got_probe = apply_chosen(semi.least_perm(&mut StateVals::Given(&probe), &probe_order).unwrap(), &probe, Some(&layouts));
        let want_probe = apply_chosen(exp.least_perm(&mut StateVals::Given(&probe), &probe_order).unwrap(), &probe, Some(&layouts));
        assert_eq!(got_probe, want_probe, "fallible identity-coset factor improvement must match explicit");
        assert_eq!(got_probe[1], Value::Int(1), "IntKey factor must minimize slot 1 under identity coset");
        if let GroupKind::SemiFactorized(s) = &semi.kind {
            assert_eq!(s.rank_of_semi(0, None), None, "identity semi-factor rank must not underflow");
        } else {
            panic!("expected SemiFactorized");
        }
    }

    #[test]
    fn default_orbit_fast_guard_classifies_factorized_semi_and_explicit_groups() {
        let k3: Vec<SymAtom> = (0..3).map(|i| atom_m(&format!("fg_k{i}"))).collect();
        let ring4: Vec<SymAtom> = (0..4).map(|i| atom_m(&format!("fg_r4_{i}"))).collect();
        let ring20: Vec<SymAtom> = (0..20).map(|i| atom_m(&format!("fg_r20_{i}"))).collect();

        // 1. Pure factorized S_3 -> allowed.
        assert!(Group::is_fast_default_orbit_gens(&full_sym_gens(&k3)));
        // 2. SemiFactorized C_4 x S_3 (|H| = 4 <= 16) -> allowed.
        let mut c4_s3 = vec![cycle_gen(&ring4)];
        c4_s3.extend(full_sym_gens(&k3));
        assert!(Group::is_fast_default_orbit_gens(&c4_s3));
        // 3. SemiFactorized C_20 x S_3 (|H| = 20 > 16) -> rejected in default mode.
        let mut c20_s3 = vec![cycle_gen(&ring20)];
        c20_s3.extend(full_sym_gens(&k3));
        assert!(!Group::is_fast_default_orbit_gens(&c20_s3));
        // 4. Small Explicit C_4 (|G| = 4 <= 16) -> allowed.
        assert!(Group::is_fast_default_orbit_gens(&[cycle_gen(&ring4)]));
        // 5. Large Explicit C_20 (|G| = 20 > 16) -> rejected in default mode.
        assert!(!Group::is_fast_default_orbit_gens(&[cycle_gen(&ring20)]));

        // Verify orbit partition on C_4 x S_3 has identical orbit count to Explicit.
        let semi = Group::from_generators(c4_s3.clone()).unwrap();
        let exp = brute_explicit_group(&c4_s3, None);
        let mut semi_orbits = HashSet::new();
        let mut exp_orbits = HashSet::new();
        let order = [0, 1];
        for &rv in &ring4 {
            for &kv in &k3 {
                let st = [rv.to_value(), kv.to_value()];
                semi_orbits.insert(apply_chosen(semi.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None));
                exp_orbits.insert(apply_chosen(exp.least_perm(&mut StateVals::Given(&st), &order).unwrap(), &st, None));
            }
        }
        assert_eq!(semi_orbits, exp_orbits);
        assert_eq!(semi_orbits.len(), 1);
    }
}

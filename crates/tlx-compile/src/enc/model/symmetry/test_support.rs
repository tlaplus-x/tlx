//! Shared fixture builders and differential assertions for factorized
//! `SYMMETRY` tests (`factor_orbit_tests`, `factor_keyed_tests`).

use std::sync::Arc;

use tlx_layout::permute::{FactorGroupSpec, FactorPlan, PermPlan};
use tlx_layout::{Layout, Shape};
use tlx_value::{Sym, SymAtom, Value};

use super::tests::{all_factor_imgs, build_explicit_group, model_atoms};
use super::{
    apply_factor_img, choose_least_factor_img, orbit_fp_explicit, orbit_fp_factorized, orbit_fp_factorized_search, FactorSymmetry,
};

pub(super) fn make_nodes(n: usize, prefix: &str) -> (Vec<Sym>, Vec<SymAtom>, Arc<[Value]>, Shape) {
    let mut syms: Vec<Sym> = (0..n).map(|i| Sym::new(&format!("{prefix}{i}"))).collect();
    syms.sort_unstable();
    let atoms = model_atoms(&syms);
    let vals: Arc<[Value]> = atoms.iter().map(|a| a.to_value()).collect();
    let shape = Shape::Atom(vals.clone());
    (syms, atoms, vals, shape)
}

pub(super) fn compile_factor_sym(fg: &FactorGroupSpec, shapes: Vec<Shape>) -> (Layout, FactorSymmetry) {
    let layout = Layout::new(shapes);
    let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, fg).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    (layout, fsym)
}

pub(super) fn expected_small_table_fp(fsym: &FactorSymmetry, layout: &Layout, words: &[u64]) -> u64 {
    let table = fsym.small_table.as_ref().expect("small table");
    let ranges = table.active_word_ranges();
    let mut best = words.to_vec();
    let mut cand = vec![0u64; words.len()];
    for img in all_factor_imgs(&fsym.fg) {
        apply_factor_img(fsym, layout, &img, words, &mut cand);
        let cmp = ranges.iter().fold(std::cmp::Ordering::Equal, |acc, r| acc.then_with(|| cand[r.clone()].cmp(&best[r.clone()])));
        if cmp == std::cmp::Ordering::Less {
            best.copy_from_slice(&cand);
        }
    }
    tlx_native::fp_words(&best)
}

pub(super) fn assert_factor_orbit_fp(fsym: &FactorSymmetry, explicit: &[Vec<PermPlan>], layout: &Layout, words: &[u64], label: &str) {
    let want_search = orbit_fp_explicit(explicit, &fsym.orbit_order, layout, words, None, None).unwrap();
    let got_search = orbit_fp_factorized_search(fsym, layout, words, None);
    assert_eq!(got_search, want_search, "{label}: branch-and-bound orbit_fp mismatch");
    let got = orbit_fp_factorized(fsym, layout, words, None);
    if fsym.small_table.is_some() {
        let want_small = expected_small_table_fp(fsym, layout, words);
        assert_eq!(got, want_small, "{label}: SmallOrbitTable orbit_fp mismatch");
    } else {
        assert_eq!(got, want_search, "{label}: orbit_fp mismatch");
    }
}

pub(super) fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

pub(super) fn brute_least_state(fg: &FactorGroupSpec, order: &[usize], layout: &Layout, words: &[u64]) -> Vec<Value> {
    let base_vals = layout.decode_state(words);
    let mut best = base_vals.clone();
    for img in all_factor_imgs(fg) {
        let cand: Vec<Value> = base_vals.iter().map(|v| tlx_value::ops::permute(v, &|a| fg.map_atom(a, &img).cloned()).unwrap()).collect();
        let mut less = false;
        for &i in order {
            match cand[i].cmp(&best[i]) {
                std::cmp::Ordering::Less => {
                    less = true;
                    break;
                }
                std::cmp::Ordering::Greater => break,
                std::cmp::Ordering::Equal => {}
            }
        }
        if less {
            best = cand;
        }
    }
    best
}

/// Assert canonical orbit fingerprint, canonical least-state image, and
/// zero steady-state heap allocations across `iters` repeat calls.
#[allow(clippy::too_many_arguments)]
pub(super) fn assert_canon_and_zero_alloc(
    fsym: &FactorSymmetry,
    layout: &Layout,
    state: &[Value],
    canon_state: &[Value],
    tlc_order: &[usize],
    iters: usize,
    label: &str,
) {
    let mut words = vec![0u64; layout.words];
    let mut canon_words = vec![0u64; layout.words];
    layout.encode_state(state, &mut words).unwrap();
    layout.encode_state(canon_state, &mut canon_words).unwrap();

    let fp = orbit_fp_factorized(fsym, layout, &words, None);
    let canon_fp = orbit_fp_factorized(fsym, layout, &canon_words, None);
    assert_eq!(fp, canon_fp, "{label}: orbit_fp must match canonical state");

    let mut img = Vec::new();
    let non_id = choose_least_factor_img(fsym, tlc_order, layout, &words, &mut img).unwrap();
    assert!(non_id, "{label}: state must require a non-identity permutation");
    let mut applied = Vec::new();
    apply_factor_img(fsym, layout, &img, &words, &mut applied);
    assert_eq!(layout.decode_state(&applied), canon_state, "{label}: canonicalized state mismatch");

    let orbit_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..iters {
            assert_eq!(orbit_fp_factorized(fsym, layout, &words, None), canon_fp);
        }
    });
    assert_eq!(orbit_allocs, 0, "{label}: orbit_fp_factorized must perform 0 steady-state allocations");

    let want_img = img.clone();
    let least_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..iters {
            let changed = choose_least_factor_img(fsym, tlc_order, layout, &words, &mut img).unwrap();
            assert!(changed);
            assert_eq!(img, want_img);
        }
    });
    assert_eq!(least_allocs, 0, "{label}: choose_least_factor_img must perform 0 steady-state allocations");
}

/// Verify both `orbit_fp_factorized` and `choose_least_factor_img` against
/// explicit group enumeration across multiple variable declaration orders.
pub(super) fn check_layout_and_states(fg: &FactorGroupSpec, base_shapes: Vec<Shape>, states: &[Vec<Value>], label: &str) {
    let nvars = base_shapes.len();
    let perms: Vec<Vec<usize>> = vec![(0..nvars).collect(), (0..nvars).rev().collect(), (0..nvars).map(|i| (i + 1) % nvars).collect()];
    for (pi, vperm) in perms.iter().enumerate() {
        let shapes: Vec<Shape> = vperm.iter().map(|&i| base_shapes[i].clone()).collect();
        let (layout, fsym) = compile_factor_sym(fg, shapes);
        let explicit = build_explicit_group(fg, &layout);
        let tlc_order: Vec<usize> = (0..nvars).collect();
        let mut words = vec![0u64; layout.words];
        let mut img = Vec::new();
        let mut applied = Vec::new();
        for (si, st) in states.iter().enumerate() {
            let reordered: Vec<Value> = vperm.iter().map(|&i| st[i].clone()).collect();
            layout.encode_state(&reordered, &mut words).unwrap();
            assert_factor_orbit_fp(&fsym, &explicit, &layout, &words, &format!("{label} order={pi} state={si}"));

            if fsym.all_orbit_cmp_safe {
                let non_id = choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img).unwrap();
                let got_vals = if non_id {
                    apply_factor_img(&fsym, &layout, &img, &words, &mut applied);
                    layout.decode_state(&applied)
                } else {
                    reordered.clone()
                };
                let want_vals = brute_least_state(fg, &tlc_order, &layout, &words);
                assert_eq!(got_vals, want_vals, "{label} order={pi} state={si}: choose_least_factor_img mismatch");
            }
        }
    }
}

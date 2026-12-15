//! Steady-state allocation, pool-retention, equivariance, and perturbation tests
//! for factorized `SYMMETRY` canonicalization.

use std::sync::Arc;

use tlx_base::partition::Partition;
use tlx_layout::permute::{FactorGroupSpec, FactorPlan};
use tlx_layout::{FcnWitness, Layout, Shape};
use tlx_value::{Sym, SymAtom, Value};

use super::scratch::FactorScratch;
use super::tests::{all_factor_imgs, build_explicit_group, model_atoms, mv};
use super::{
    apply_factor_img, choose_least_factor_img, orbit_fp_explicit, orbit_fp_factorized, orbit_fp_factorized_search, FactorSymmetry,
    FACTOR_SCRATCH,
};

fn expected_small_table_fp(fsym: &FactorSymmetry, layout: &Layout, words: &[u64]) -> u64 {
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

fn assert_factor_orbit_fp(
    fsym: &FactorSymmetry,
    explicit: &[Vec<tlx_layout::permute::PermPlan>],
    layout: &Layout,
    words: &[u64],
    label: &str,
) {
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

fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[test]
fn factor_scratch_pool_bounds_retained_bytes() {
    let mut scratch = FactorScratch::default();
    assert_eq!(scratch.pool_retained_bytes(), 0);

    // Small buffers are retained and accurately tracked across recycle/take cycles.
    let c_small: Vec<Partition> = Vec::with_capacity(8);
    let w_small: Vec<u64> = Vec::with_capacity(32);
    let i_small: Vec<u64> = Vec::with_capacity(64);
    let c_bytes = c_small.capacity() * std::mem::size_of::<Partition>();
    let w_bytes = w_small.capacity() * std::mem::size_of::<u64>();
    let i_bytes = i_small.capacity() * std::mem::size_of::<u64>();
    scratch.recycle_cands(c_small);
    scratch.recycle_words(w_small);
    scratch.recycle_imgs(i_small);
    assert_eq!(scratch.pool_retained_bytes(), c_bytes + w_bytes + i_bytes);
    assert_eq!(scratch.pool_caps(), (vec![8], vec![32]));
    assert_eq!(scratch.img_pool_caps(), vec![64]);

    // Oversized buffers exceeding the 256 KiB per-worker retention budget are
    // dropped on recycle rather than pinned in TLS, preserving existing small buffers.
    let c_huge: Vec<Partition> = Vec::with_capacity(4_096);
    let w_huge: Vec<u64> = Vec::with_capacity(65_536);
    let i_huge: Vec<u64> = Vec::with_capacity(65_536);
    scratch.recycle_cands(c_huge);
    scratch.recycle_words(w_huge);
    scratch.recycle_imgs(i_huge);
    assert_eq!(scratch.pool_retained_bytes(), c_bytes + w_bytes + i_bytes);
    assert_eq!(scratch.pool_caps(), (vec![8], vec![32]));
    assert_eq!(scratch.img_pool_caps(), vec![64]);

    // Taking buffers back decrements retained bytes cleanly to zero.
    let popped_c = scratch.take_cands();
    let popped_w = scratch.take_words(0);
    let popped_i = scratch.take_imgs();
    assert_eq!(popped_c.capacity(), 8);
    assert_eq!(popped_w.capacity(), 32);
    assert_eq!(popped_i.capacity(), 64);
    assert_eq!(scratch.pool_retained_bytes(), 0);
}

fn brute_least_state(fg: &FactorGroupSpec, order: &[usize], layout: &Layout, words: &[u64]) -> Vec<Value> {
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

#[test]
fn factorized_orbit_and_least_img_zero_alloc_steady_state() {
    let mut txs = [Sym::new("t1"), Sym::new("t2"), Sym::new("t3")];
    let mut keys = [Sym::new("k1"), Sym::new("k2"), Sym::new("k3")];
    let mut vals = [Sym::new("v1"), Sym::new("v2")];
    txs.sort_unstable();
    keys.sort_unstable();
    vals.sort_unstable();
    let f_tx = model_atoms(&txs);
    let f_key = model_atoms(&keys);
    let f_val = model_atoms(&vals);
    let fg = FactorGroupSpec::new(&[&f_tx, &f_key, &f_val]);

    // Unified Atom(9) universe like KeyValueStore/MCKVSSafetyLarge:
    // TxId + Key + Val + fixed NoVal.
    let mut u9: Vec<Value> = f_tx.iter().chain(&f_key).chain(&f_val).map(|a| a.to_value()).collect();
    u9.push(mv("NoVal"));
    u9.sort();
    let s_u9 = Shape::Atom(u9.into());
    let s_tx = Shape::Atom(f_tx.iter().map(|a| a.to_value()).collect());
    let dom_tx: Arc<[Value]> = f_tx.iter().map(|a| a.to_value()).collect();
    let dom_key: Arc<[Value]> = f_key.iter().map(|a| a.to_value()).collect();
    let dom_val: Arc<[Value]> = f_val.iter().map(|a| a.to_value()).collect();

    let bitset_u9 = Shape::Set { elem: Box::new(s_u9.clone()), max_card: 9, witness: tlx_layout::SetWitness::Enumerated };
    let fcn_key_val =
        Shape::Fcn { dom: dom_key.clone(), range: Box::new(s_u9.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let fcn_tx_bitset = Shape::Fcn {
        dom: dom_tx.clone(),
        range: Box::new(bitset_u9.clone()),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let nested_snapshot = Shape::Fcn {
        dom: dom_tx.clone(),
        range: Box::new(fcn_key_val.clone()),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let fcn_tx_atom =
        Shape::Fcn { dom: dom_tx.clone(), range: Box::new(s_u9.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let mut rec_fields = vec![(Sym::new("aa_fcn"), fcn_tx_atom), (Sym::new("zz_tail"), s_u9.clone())];
    rec_fields.sort_by_key(|f| f.0);
    let rec_pending = Shape::Record(rec_fields.into());
    let pair_set = Shape::Set {
        elem: Box::new(Shape::Tuple(vec![s_tx, Shape::Bool].into())),
        max_card: 6,
        witness: tlx_layout::SetWitness::Enumerated,
    };
    // Wide (> 16-word) nested Fcn exercising FactorScratch::word_pool (3 * 3 * 2 = 18 words).
    let wide_fcn = Shape::Fcn {
        dom: dom_tx.clone(),
        range: Box::new(Shape::Fcn {
            dom: dom_key.clone(),
            range: Box::new(Shape::Fcn {
                dom: dom_val.clone(),
                range: Box::new(Shape::Int { lo: 0, hi: i64::MAX }),
                witness: FcnWitness::Enumerated,
                key_variants: Arc::from([]),
            }),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        }),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };

    let layout = Layout::new(vec![bitset_u9, fcn_tx_bitset, fcn_key_val, nested_snapshot, rec_pending, pair_set, wide_fcn]);
    assert!(layout.node(6).words() > 16, "wide_fcn must exceed inline 16-word scratch");
    let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    assert!(fsym.plain_words_orbit);
    assert!(fsym.all_orbit_cmp_safe);

    let t = |i: usize| Value::ModelValue(txs[i]);
    let k = |i: usize| Value::ModelValue(keys[i]);
    let v = |i: usize| Value::ModelValue(vals[i]);

    // State with tied blocks across TxId, Key, Val so branch_keyed (Bits + Words),
    // ordered child branching, branch_general_words, and minimize_across_candidates all run.
    let tx_set = Value::set_from(vec![t(1), t(2)]).unwrap();
    let written = Value::fcn_rcd_from_pairs(vec![
        (t(0), Value::set_from(vec![]).unwrap()),
        (t(1), Value::set_from(vec![k(1), k(2)]).unwrap()),
        (t(2), Value::set_from(vec![k(1), k(2)]).unwrap()),
    ])
    .unwrap();
    let store = Value::fcn_rcd_from_pairs(vec![(k(0), mv("NoVal")), (k(1), v(1)), (k(2), v(1))]).unwrap();
    let snap_t1 = Value::fcn_rcd_from_pairs(vec![(k(0), v(1)), (k(1), v(0)), (k(2), mv("NoVal"))]).unwrap();
    let snap_t2 = Value::fcn_rcd_from_pairs(vec![(k(0), v(1)), (k(1), mv("NoVal")), (k(2), v(0))]).unwrap();
    let snap_t0 = Value::fcn_rcd_from_pairs(vec![(k(0), mv("NoVal")), (k(1), mv("NoVal")), (k(2), mv("NoVal"))]).unwrap();
    let snapshot = Value::fcn_rcd_from_pairs(vec![(t(0), snap_t0), (t(1), snap_t1), (t(2), snap_t2)]).unwrap();
    let rec_val = Value::record(vec![
        (Sym::new("aa_fcn"), Value::fcn_rcd_from_pairs(vec![(t(0), k(2)), (t(1), k(1)), (t(2), k(1))]).unwrap()),
        (Sym::new("zz_tail"), v(1)),
    ]);
    let pairs = Value::set_from(vec![Value::tuple(vec![t(2), Value::TRUE]), Value::tuple(vec![t(1), Value::TRUE])]).unwrap();
    let mk_val_f = |a: i64, b: i64| Value::fcn_rcd_from_pairs(vec![(v(0), Value::Int(a)), (v(1), Value::Int(b))]).unwrap();
    let mk_key_f = |base: i64| {
        Value::fcn_rcd_from_pairs(vec![
            (k(0), mk_val_f(base, base + 1)),
            (k(1), mk_val_f(base + 2, base + 3)),
            (k(2), mk_val_f(base + 2, base + 3)),
        ])
        .unwrap()
    };
    let wide_val = Value::fcn_rcd_from_pairs(vec![(t(0), mk_key_f(10)), (t(1), mk_key_f(20)), (t(2), mk_key_f(20))]).unwrap();

    let state = vec![tx_set, written, store, snapshot, rec_val, pairs, wide_val];
    let mut words = vec![0u64; layout.words];
    layout.encode_state(&state, &mut words).unwrap();

    // Cross-check correctness against explicit enumeration first (both SmallOrbitTable and search).
    let explicit = build_explicit_group(&fg, &layout);
    let expected_search_fp = orbit_fp_explicit(&explicit, &fsym.orbit_order, &layout, &words, None, None).unwrap();
    let expected_fp = if fsym.small_table.is_some() { expected_small_table_fp(&fsym, &layout, &words) } else { expected_search_fp };
    let tlc_order: Vec<usize> = (0..layout.vars.len()).collect();
    let expected_least = brute_least_state(&fg, &tlc_order, &layout, &words);

    // Warmup: 1 call each for orbit_fp_factorized, orbit_fp_factorized_search, and choose_least_factor_img.
    let mut img_out = Vec::new();
    let warm_fp = orbit_fp_factorized(&fsym, &layout, &words, None);
    assert_eq!(warm_fp, expected_fp);
    let warm_search_fp = orbit_fp_factorized_search(&fsym, &layout, &words, None);
    assert_eq!(warm_search_fp, expected_search_fp);
    let warm_non_id = choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img_out).unwrap();
    assert!(warm_non_id, "state must require a non-identity permutation");
    let mut applied = Vec::new();
    apply_factor_img(&fsym, &layout, &img_out, &words, &mut applied);
    assert_eq!(layout.decode_state(&applied), expected_least);

    let caps_before = FACTOR_SCRATCH.with(|s| s.borrow().pool_caps());
    let img_caps_before = FACTOR_SCRATCH.with(|s| s.borrow().img_pool_caps());
    assert!(!caps_before.0.is_empty() || !img_caps_before.is_empty(), "warmup must populate FactorScratch cand_pool or img_pool");

    // 1,000 consecutive orbit_fp_factorized calls (SmallOrbitTable): 0 heap allocations.
    let orbit_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..1_000 {
            let fp = orbit_fp_factorized(&fsym, &layout, &words, None);
            assert_eq!(fp, expected_fp);
        }
    });
    assert_eq!(orbit_allocs, 0, "1,000 steady-state orbit_fp_factorized calls must perform 0 heap allocations");

    // 1,000 consecutive branch-and-bound orbit_fp_factorized_search calls: 0 heap allocations.
    let search_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..1_000 {
            let fp = orbit_fp_factorized_search(&fsym, &layout, &words, None);
            assert_eq!(fp, expected_search_fp);
        }
    });
    let caps_mid = FACTOR_SCRATCH.with(|s| s.borrow().pool_caps());
    assert_eq!(
        search_allocs, 0,
        "1,000 steady-state orbit_fp_factorized_search calls must perform 0 heap allocations (caps before={caps_before:?}, mid={caps_mid:?})"
    );

    // 1,000 consecutive choose_least_factor_img calls: 0 heap allocations.
    let expected_img = img_out.clone();
    let least_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..1_000 {
            let non_id = choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img_out).unwrap();
            assert!(non_id);
            assert_eq!(img_out, expected_img);
        }
    });
    assert_eq!(least_allocs, 0, "1,000 steady-state choose_least_factor_img calls must perform 0 heap allocations");

    let caps_after = FACTOR_SCRATCH.with(|s| s.borrow().pool_caps());
    assert_eq!(caps_before, caps_after, "FactorScratch pools must stay stable with zero growth in steady state");

    // Also verify zero-allocation steady state when a wide (> 16-word) variable
    // breaks ties inside `minimize_across_candidates` (exercising `word_pool`).
    let sym_empty = Value::set_from(vec![]).unwrap();
    let sym_written =
        Value::fcn_rcd_from_pairs(vec![(t(0), sym_empty.clone()), (t(1), sym_empty.clone()), (t(2), sym_empty.clone())]).unwrap();
    let sym_store = Value::fcn_rcd_from_pairs(vec![(k(0), mv("NoVal")), (k(1), mv("NoVal")), (k(2), mv("NoVal"))]).unwrap();
    let sym_snap =
        Value::fcn_rcd_from_pairs(vec![(t(0), sym_store.clone()), (t(1), sym_store.clone()), (t(2), sym_store.clone())]).unwrap();
    let sym_rec = Value::record(vec![
        (Sym::new("aa_fcn"), Value::fcn_rcd_from_pairs(vec![(t(0), t(1)), (t(1), t(0)), (t(2), mv("NoVal"))]).unwrap()),
        (Sym::new("zz_tail"), mv("NoVal")),
    ]);
    let wide_break = Value::fcn_rcd_from_pairs(vec![(t(0), mk_key_f(30)), (t(1), mk_key_f(10)), (t(2), mk_key_f(20))]).unwrap();
    let wide_state = vec![sym_empty.clone(), sym_written, sym_store, sym_snap, sym_rec, sym_empty, wide_break];
    let mut wide_words = vec![0u64; layout.words];
    layout.encode_state(&wide_state, &mut wide_words).unwrap();
    let expected_wide_search_fp = orbit_fp_explicit(&explicit, &fsym.orbit_order, &layout, &wide_words, None, None).unwrap();
    let expected_wide_fp =
        if fsym.small_table.is_some() { expected_small_table_fp(&fsym, &layout, &wide_words) } else { expected_wide_search_fp };
    assert_eq!(orbit_fp_factorized(&fsym, &layout, &wide_words, None), expected_wide_fp);
    assert_eq!(orbit_fp_factorized_search(&fsym, &layout, &wide_words, None), expected_wide_search_fp);
    let wide_caps_before = FACTOR_SCRATCH.with(|s| s.borrow().pool_caps());
    assert!(!wide_caps_before.1.is_empty(), "wide-variable tie-breaking must populate FactorScratch word_pool");
    let wide_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..1_000 {
            assert_eq!(orbit_fp_factorized(&fsym, &layout, &wide_words, None), expected_wide_fp);
            assert_eq!(orbit_fp_factorized_search(&fsym, &layout, &wide_words, None), expected_wide_search_fp);
        }
    });
    assert_eq!(wide_allocs, 0, "1,000 steady-state wide-variable orbit_fp calls must perform 0 heap allocations");
    assert_eq!(FACTOR_SCRATCH.with(|s| s.borrow().pool_caps()), wide_caps_before);

    // Verify zero-allocation steady state across the 16-to-17 (and 20) pending-child
    // boundary for both `orbit_fp_factorized` and `choose_least_factor_img`: a sequence
    // of packed `[S_3 -> S_3]` functions starting with a 3-cycle branches on index 0
    // with 15, 16, and 19 remaining siblings (`<= 64` words total).
    let f_nodes = f_tx.clone();
    let fg_s3 = FactorGroupSpec::new(&[&f_nodes]);
    let s_node = Shape::Atom(f_nodes.iter().map(|a| a.to_value()).collect());
    let dom_node: Arc<[Value]> = f_nodes.iter().map(|a| a.to_value()).collect();
    let fcn_s3 = Shape::Fcn { dom: dom_node, range: Box::new(s_node), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let cycle3 = Value::fcn_rcd_from_pairs(vec![(t(0), t(1)), (t(1), t(2)), (t(2), t(0))]).unwrap();
    let id_fcn = Value::fcn_rcd_from_pairs(vec![(t(0), t(0)), (t(1), t(1)), (t(2), t(2))]).unwrap();
    let tie_break = Value::fcn_rcd_from_pairs(vec![(t(0), t(2)), (t(1), t(2)), (t(2), t(2))]).unwrap();
    for seq_len in [16usize, 17, 20] {
        let seq_shape = Shape::Seq { elem: Box::new(fcn_s3.clone()), max_len: seq_len };
        let seq_layout = Layout::new(vec![seq_shape]);
        assert!(seq_layout.words <= 64);
        let seq_plans = vec![FactorPlan::compile(&seq_layout.vars[0], &fg_s3).unwrap()];
        let seq_fsym = FactorSymmetry::new(fg_s3.clone(), seq_plans, &seq_layout);
        let seq_explicit = build_explicit_group(&fg_s3, &seq_layout);

        let mut elems = Vec::with_capacity(seq_len);
        elems.push(cycle3.clone());
        for _ in 1..(seq_len - 1) {
            elems.push(id_fcn.clone());
        }
        elems.push(tie_break.clone());
        let seq_state = vec![Value::tuple(elems)];
        let mut seq_words = vec![0u64; seq_layout.words];
        seq_layout.encode_state(&seq_state, &mut seq_words).unwrap();

        let want_fp = orbit_fp_explicit(&seq_explicit, &seq_fsym.orbit_order, &seq_layout, &seq_words, None, None).unwrap();
        let want_least = brute_least_state(&fg_s3, &[0], &seq_layout, &seq_words);

        // 1 warmup call each for orbit_fp_factorized and choose_least_factor_img.
        let mut seq_img = Vec::new();
        assert_eq!(orbit_fp_factorized(&seq_fsym, &seq_layout, &seq_words, None), want_fp);
        let seq_non_id = choose_least_factor_img(&seq_fsym, &[0], &seq_layout, &seq_words, &mut seq_img).unwrap();
        assert!(seq_non_id);
        let mut seq_applied = Vec::new();
        apply_factor_img(&seq_fsym, &seq_layout, &seq_img, &seq_words, &mut seq_applied);
        assert_eq!(seq_layout.decode_state(&seq_applied), want_least);

        let seq_orbit_allocs = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert_eq!(orbit_fp_factorized(&seq_fsym, &seq_layout, &seq_words, None), want_fp);
            }
        });
        assert_eq!(seq_orbit_allocs, 0, "seq_len={seq_len}: 1,000 orbit_fp_factorized calls must perform 0 heap allocations");

        let want_img = seq_img.clone();
        let seq_least_allocs = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                let non_id = choose_least_factor_img(&seq_fsym, &[0], &seq_layout, &seq_words, &mut seq_img).unwrap();
                assert!(non_id);
                assert_eq!(seq_img, want_img);
            }
        });
        assert_eq!(seq_least_allocs, 0, "seq_len={seq_len}: 1,000 choose_least_factor_img calls must perform 0 heap allocations");
    }

    // Verify zero-allocation steady state across compound `BitsetRank` variants
    // (`RankPlan::Fcn`, `Map`, `Seq`, `SetComb`) via `branch_general_words` / `apply_item`
    // for both `orbit_fp_factorized` and `choose_least_factor_img`.
    let s_node = Shape::Atom(f_nodes.iter().map(|a| a.to_value()).collect());
    let dom_node: Arc<[Value]> = f_nodes.iter().map(|a| a.to_value()).collect();
    let rank_cases: Vec<(&str, bool, Shape, Value)> = vec![
        (
            "BitsetRank(Fcn)",
            true,
            Shape::Set {
                elem: Box::new(Shape::Fcn {
                    dom: dom_node.clone(),
                    range: Box::new(Shape::Bool),
                    witness: FcnWitness::Enumerated,
                    key_variants: Arc::from([]),
                }),
                max_card: 8,
                witness: tlx_layout::SetWitness::Enumerated,
            },
            Value::set_from(
                vec![Value::fcn_rcd_from_pairs(vec![(t(0), Value::FALSE), (t(1), Value::FALSE), (t(2), Value::TRUE)]).unwrap()],
            )
            .unwrap(),
        ),
        (
            "BitsetRank(Map)",
            false,
            Shape::Set {
                elem: Box::new(Shape::Map {
                    key: Box::new(s_node.clone()),
                    range: Box::new(Shape::Bool),
                    max_card: 3,
                    witness: FcnWitness::Enumerated,
                }),
                max_card: 8,
                witness: tlx_layout::SetWitness::Enumerated,
            },
            Value::set_from(vec![Value::fcn_rcd_from_pairs(vec![(t(2), Value::TRUE)]).unwrap()]).unwrap(),
        ),
        (
            "BitsetRank(Seq)",
            true,
            Shape::Set {
                elem: Box::new(Shape::Seq { elem: Box::new(s_node.clone()), max_len: 2 }),
                max_card: 8,
                witness: tlx_layout::SetWitness::Enumerated,
            },
            Value::set_from(vec![Value::tuple(vec![t(2), t(1)])]).unwrap(),
        ),
        (
            "BitsetRank(SetComb)",
            false,
            Shape::Set {
                elem: Box::new(Shape::Set { elem: Box::new(s_node.clone()), max_card: 2, witness: tlx_layout::SetWitness::Enumerated }),
                max_card: 6,
                witness: tlx_layout::SetWitness::Enumerated,
            },
            Value::set_from(vec![Value::set_from(vec![t(1), t(2)]).unwrap()]).unwrap(),
        ),
    ];
    for (label, expect_tlc, shape, val) in rank_cases {
        let r_layout = Layout::new(vec![shape]);
        assert_eq!(r_layout.words, 1, "{label}: expected 1-word BitsetRank");
        let r_plans = vec![FactorPlan::compile(&r_layout.vars[0], &fg_s3).unwrap()];
        assert!(matches!(r_plans[0], FactorPlan::BitsetRank { .. }), "{label}: expected FactorPlan::BitsetRank");
        let r_fsym = FactorSymmetry::new(fg_s3.clone(), r_plans, &r_layout);
        assert_eq!(r_fsym.all_orbit_cmp_safe, expect_tlc, "{label}: unexpected all_orbit_cmp_safe");
        let r_explicit = build_explicit_group(&fg_s3, &r_layout);
        let mut r_words = vec![0u64; r_layout.words];
        r_layout.encode_state(&[val], &mut r_words).unwrap();

        let want_fp = orbit_fp_explicit(&r_explicit, &r_fsym.orbit_order, &r_layout, &r_words, None, None).unwrap();
        assert_eq!(orbit_fp_factorized(&r_fsym, &r_layout, &r_words, None), want_fp, "{label}: orbit_fp mismatch");

        let r_orbit_allocs = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert_eq!(orbit_fp_factorized(&r_fsym, &r_layout, &r_words, None), want_fp);
            }
        });
        assert_eq!(r_orbit_allocs, 0, "{label}: 1,000 orbit_fp_factorized calls must perform 0 heap allocations");

        if expect_tlc {
            let want_least = brute_least_state(&fg_s3, &[0], &r_layout, &r_words);
            let mut r_img = Vec::new();
            let r_non_id = choose_least_factor_img(&r_fsym, &[0], &r_layout, &r_words, &mut r_img).unwrap();
            let mut r_applied = Vec::new();
            let got_least = if r_non_id {
                apply_factor_img(&r_fsym, &r_layout, &r_img, &r_words, &mut r_applied);
                r_layout.decode_state(&r_applied)
            } else {
                r_layout.decode_state(&r_words)
            };
            assert_eq!(got_least, want_least, "{label}: choose_least_factor_img mismatch");

            let want_img = r_img.clone();
            let r_least_allocs = crate::exec::fast::allocations(|| {
                for _ in 0..1_000 {
                    let non_id = choose_least_factor_img(&r_fsym, &[0], &r_layout, &r_words, &mut r_img).unwrap();
                    assert_eq!(non_id, r_non_id);
                    if non_id {
                        assert_eq!(r_img, want_img);
                    }
                }
            });
            assert_eq!(r_least_allocs, 0, "{label}: 1,000 choose_least_factor_img calls must perform 0 heap allocations");
        }
    }
}

#[test]
fn equivariant_keyed_functions_avoid_factorial_blowup_and_preserve_tie_breaking() {
    let make_nodes = |n: usize, prefix: &str| -> (Vec<Sym>, Vec<SymAtom>, Arc<[Value]>, Shape) {
        let mut syms: Vec<Sym> = (0..n).map(|i| Sym::new(&format!("{prefix}{i}"))).collect();
        syms.sort_unstable();
        let atoms = model_atoms(&syms);
        let vals: Arc<[Value]> = atoms.iter().map(|a| a.to_value()).collect();
        let shape = Shape::Atom(vals.clone());
        (syms, atoms, vals, shape)
    };

    // 1. S_7 fully equivariant record-valued function:
    //    `f = [k \in Node |-> [owner |-> k, ready |-> FALSE]]` + later tie-breaker `chosen = n4`.
    //    Without equivariance recognition, `branch_keyed` materializes 7! = 5,040 tied partitions
    //    (> 800 KiB), blowing the bounded scratch pool on every call.
    {
        let (syms, atoms, dom, s_node) = make_nodes(7, "eq7_");
        let fg = FactorGroupSpec::new(&[&atoms]);
        let mut rec_fields = vec![(Sym::new("owner"), s_node.clone()), (Sym::new("ready"), Shape::Bool)];
        rec_fields.sort_by_key(|f| f.0);
        let fcn_shape = Shape::Fcn {
            dom: dom.clone(),
            range: Box::new(Shape::Record(rec_fields.into())),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let layout = Layout::new(vec![fcn_shape, s_node]);
        assert!(layout.words <= 64);
        let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
        let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
        assert!(fsym.all_orbit_cmp_safe);

        let n = |i: usize| Value::ModelValue(syms[i]);
        let f_val = Value::fcn_rcd_from_pairs(
            (0..7).map(|i| (n(i), Value::record(vec![(Sym::new("owner"), n(i)), (Sym::new("ready"), Value::FALSE)]))).collect(),
        )
        .unwrap();
        // Compare against an already-canonical state where `chosen = n(0)`.
        let state = vec![f_val.clone(), n(4)];
        let canon_state = vec![f_val, n(0)];
        let mut words = vec![0u64; layout.words];
        let mut canon_words = vec![0u64; layout.words];
        layout.encode_state(&state, &mut words).unwrap();
        layout.encode_state(&canon_state, &mut canon_words).unwrap();

        // Both orbit_fp_factorized and choose_least_factor_img must resolve the later
        // tie-breaker (`n(4) -> n(0)`) while keeping `f` identical.
        let tlc_order = [0usize, 1];
        let fp = orbit_fp_factorized(&fsym, &layout, &words, None);
        let canon_fp = orbit_fp_factorized(&fsym, &layout, &canon_words, None);
        assert_eq!(fp, canon_fp, "S_7 equivariant Fcn must match canonical orbit fp after later tie-break");

        let mut img = Vec::new();
        let non_id = choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img).unwrap();
        assert!(non_id, "chosen = n(4) must break tie to a non-identity permutation");
        let mut applied = Vec::new();
        apply_factor_img(&fsym, &layout, &img, &words, &mut applied);
        assert_eq!(layout.decode_state(&applied), canon_state, "later variable must break tie on S_7 equivariant Fcn");

        // Verify 0 heap allocations on repeat calls for both entry points and bounded pool bytes.
        let orbit_allocs = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert_eq!(orbit_fp_factorized(&fsym, &layout, &words, None), canon_fp);
            }
        });
        assert_eq!(orbit_allocs, 0, "S_7 equivariant Fcn: orbit_fp_factorized must perform 0 steady-state allocations");

        let want_img = img.clone();
        let least_allocs = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                let changed = choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img).unwrap();
                assert!(changed);
                assert_eq!(img, want_img);
            }
        });
        assert_eq!(least_allocs, 0, "S_7 equivariant Fcn: choose_least_factor_img must perform 0 steady-state allocations");

        let retained = FACTOR_SCRATCH.with(|s| s.borrow().pool_retained_bytes());
        assert!(retained <= 256 * 1024, "FactorScratch retained bytes ({retained}) must stay within 256 KiB budget");
    }

    // 2. Multi-factor S_7 x S_2 equivariant function:
    //    `f = [k \in Node |-> [owner |-> k, val |-> v1]]` + later tie-breaker `chosen = n5`.
    //    Factor 0 (S_7) is equivariant while factor 1 (S_2) must still refine `v1 -> v0`.
    {
        let (n_syms, n_atoms, dom_n, s_node) = make_nodes(7, "mf7_");
        let (v_syms, v_atoms, _, s_val) = make_nodes(2, "mfv_");
        let fg = FactorGroupSpec::new(&[&n_atoms, &v_atoms]);
        let mut rec_fields = vec![(Sym::new("owner"), s_node.clone()), (Sym::new("val"), s_val)];
        rec_fields.sort_by_key(|f| f.0);
        let fcn_shape = Shape::Fcn {
            dom: dom_n,
            range: Box::new(Shape::Record(rec_fields.into())),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let layout = Layout::new(vec![fcn_shape, s_node]);
        let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
        let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);

        let n = |i: usize| Value::ModelValue(n_syms[i]);
        let v = |i: usize| Value::ModelValue(v_syms[i]);
        let mk_f = |val_i: usize| {
            Value::fcn_rcd_from_pairs(
                (0..7).map(|i| (n(i), Value::record(vec![(Sym::new("owner"), n(i)), (Sym::new("val"), v(val_i))]))).collect(),
            )
            .unwrap()
        };
        let state = vec![mk_f(1), n(5)];
        let canon_state = vec![mk_f(0), n(0)];
        let mut words = vec![0u64; layout.words];
        let mut canon_words = vec![0u64; layout.words];
        layout.encode_state(&state, &mut words).unwrap();
        layout.encode_state(&canon_state, &mut canon_words).unwrap();

        let tlc_order = [0usize, 1];
        let fp = orbit_fp_factorized(&fsym, &layout, &words, None);
        assert_eq!(fp, orbit_fp_factorized(&fsym, &layout, &canon_words, None));

        let mut img = Vec::new();
        assert!(choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img).unwrap());
        let mut applied = Vec::new();
        apply_factor_img(&fsym, &layout, &img, &words, &mut applied);
        assert_eq!(layout.decode_state(&applied), canon_state);

        let orbit_allocs = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert_eq!(orbit_fp_factorized(&fsym, &layout, &words, None), fp);
            }
        });
        assert_eq!(orbit_allocs, 0, "S_7 x S_2 equivariant Fcn: orbit_fp_factorized must perform 0 steady-state allocations");

        let want_img = img.clone();
        let least_allocs = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert!(choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img).unwrap());
                assert_eq!(img, want_img);
            }
        });
        assert_eq!(least_allocs, 0, "S_7 x S_2 equivariant Fcn: choose_least_factor_img must perform 0 steady-state allocations");
    }

    // 3. Partial-equivariant S_8 (1 TRUE + 7 FALSE in words slot, and 1 nil + 7 identity in bits slot)
    //    with a later tie-breaking variable `chosen = n5`.
    //    Exercises `compute_swap_classes` + `merge_factor_classes` in both `dfs_words` and `dfs_bits`.
    {
        let (syms, atoms, dom, s_node) = make_nodes(8, "pe8_");
        let fg = FactorGroupSpec::new(&[&atoms]);
        let n = |i: usize| Value::ModelValue(syms[i]);

        // 3a: Word-slot record payload (`1 TRUE + 7 FALSE`).
        let mut rec_fields = vec![(Sym::new("owner"), s_node.clone()), (Sym::new("ready"), Shape::Bool)];
        rec_fields.sort_by_key(|f| f.0);
        let fcn_words = Shape::Fcn {
            dom: dom.clone(),
            range: Box::new(Shape::Record(rec_fields.into())),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let layout_w = Layout::new(vec![fcn_words, s_node.clone()]);
        let plans_w: Vec<FactorPlan> = layout_w.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
        let fsym_w = FactorSymmetry::new(fg.clone(), plans_w, &layout_w);

        let mk_fw = |true_idx: usize| {
            Value::fcn_rcd_from_pairs(
                (0..8)
                    .map(|i| (n(i), Value::record(vec![(Sym::new("owner"), n(i)), (Sym::new("ready"), Value::Bool(i == true_idx))])))
                    .collect(),
            )
            .unwrap()
        };
        // Minimum puts `ready = FALSE` in slots 0..6 and `ready = TRUE` in slot 7,
        // and the later variable `chosen = n(5)` (in the 7-element FALSE class) maps to `n(0)`.
        let state_w = vec![mk_fw(0), n(5)];
        let canon_w = vec![mk_fw(7), n(0)];
        let mut words_w = vec![0u64; layout_w.words];
        let mut canon_words_w = vec![0u64; layout_w.words];
        layout_w.encode_state(&state_w, &mut words_w).unwrap();
        layout_w.encode_state(&canon_w, &mut canon_words_w).unwrap();

        let tlc_order = [0usize, 1];
        let fp_w = orbit_fp_factorized(&fsym_w, &layout_w, &words_w, None);
        assert_eq!(fp_w, orbit_fp_factorized(&fsym_w, &layout_w, &canon_words_w, None));

        let mut img_w = Vec::new();
        assert!(choose_least_factor_img(&fsym_w, &tlc_order, &layout_w, &words_w, &mut img_w).unwrap());
        let mut applied_w = Vec::new();
        apply_factor_img(&fsym_w, &layout_w, &img_w, &words_w, &mut applied_w);
        assert_eq!(layout_w.decode_state(&applied_w), canon_w);

        let orbit_allocs_w = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert_eq!(orbit_fp_factorized(&fsym_w, &layout_w, &words_w, None), fp_w);
            }
        });
        assert_eq!(orbit_allocs_w, 0, "S_8 partial-equivariant word Fcn: 0 steady-state orbit allocations");

        let want_img_w = img_w.clone();
        let least_allocs_w = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert!(choose_least_factor_img(&fsym_w, &tlc_order, &layout_w, &words_w, &mut img_w).unwrap());
                assert_eq!(img_w, want_img_w);
            }
        });
        assert_eq!(least_allocs_w, 0, "S_8 partial-equivariant word Fcn: 0 steady-state least allocations");

        // 3b: Packed-bits atom payload (`n0 -> zz_nil`, `n1..n7 -> k`) + later `chosen = n5`.
        let mut u_nil: Vec<Value> = atoms.iter().map(|a| a.to_value()).collect();
        u_nil.push(mv("zz_nil"));
        u_nil.sort();
        let s_u_nil = Shape::Atom(u_nil.into());
        let fcn_bits = Shape::Fcn { dom, range: Box::new(s_u_nil), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let layout_b = Layout::new(vec![fcn_bits, s_node]);
        let plans_b: Vec<FactorPlan> = layout_b.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
        let fsym_b = FactorSymmetry::new(fg.clone(), plans_b, &layout_b);

        let mk_fb = |nil_idx: usize| {
            Value::fcn_rcd_from_pairs((0..8).map(|i| (n(i), if i == nil_idx { mv("zz_nil") } else { n(i) })).collect()).unwrap()
        };
        let state_b = vec![mk_fb(0), n(5)];
        let canon_b = vec![mk_fb(7), n(0)];
        let mut words_b = vec![0u64; layout_b.words];
        let mut canon_words_b = vec![0u64; layout_b.words];
        layout_b.encode_state(&state_b, &mut words_b).unwrap();
        layout_b.encode_state(&canon_b, &mut canon_words_b).unwrap();

        let fp_b = orbit_fp_factorized(&fsym_b, &layout_b, &words_b, None);
        assert_eq!(fp_b, orbit_fp_factorized(&fsym_b, &layout_b, &canon_words_b, None));

        let mut img_b = Vec::new();
        assert!(choose_least_factor_img(&fsym_b, &tlc_order, &layout_b, &words_b, &mut img_b).unwrap());
        let mut applied_b = Vec::new();
        apply_factor_img(&fsym_b, &layout_b, &img_b, &words_b, &mut applied_b);
        assert_eq!(layout_b.decode_state(&applied_b), canon_b);

        let orbit_allocs_b = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert_eq!(orbit_fp_factorized(&fsym_b, &layout_b, &words_b, None), fp_b);
            }
        });
        assert_eq!(orbit_allocs_b, 0, "S_8 partial-equivariant bits Fcn: 0 steady-state orbit allocations");

        let want_img_b = img_b.clone();
        let least_allocs_b = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert!(choose_least_factor_img(&fsym_b, &tlc_order, &layout_b, &words_b, &mut img_b).unwrap());
                assert_eq!(img_b, want_img_b);
            }
        });
        assert_eq!(least_allocs_b, 0, "S_8 partial-equivariant bits Fcn: 0 steady-state least allocations");
    }

    // 4. Interleaved optimum & disjoint 2-cycles cross-checked against brute-force explicit enumeration:
    //    Verifies `compute_swap_classes` + `merge_factor_classes` never forces swap-equivalent keys
    //    into contiguous target slots when an interleaved assignment achieves a strictly smaller image.
    {
        // 4a: S_3 interleaved optimum:
        //     `f(n0) = <<0, n2>>`, `f(n1) = <<0, n2>>`, `f(n2) = <<1, n2>>`.
        //     Swap class `{n0, n1}` maps optimally to NON-CONTIGUOUS targets `{0, 2}` (with `n2 -> 1`),
        //     producing `[<<0, n1>>, <<1, n1>>, <<0, n1>>]` which beats both contiguous placements.
        let (syms, atoms, dom, s_node) = make_nodes(3, "il3_");
        let fg = FactorGroupSpec::new(&[&atoms]);
        let n = |i: usize| Value::ModelValue(syms[i]);
        let tup_shape = Shape::Tuple(vec![Shape::Int { lo: 0, hi: 2 }, s_node.clone()].into());
        let fcn_shape = Shape::Fcn { dom, range: Box::new(tup_shape), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let layout = Layout::new(vec![fcn_shape, s_node]);
        let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
        let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
        let explicit = build_explicit_group(&fg, &layout);
        let tlc_order = [0usize, 1];

        let f_interleaved = Value::fcn_rcd_from_pairs(vec![
            (n(0), Value::tuple(vec![Value::Int(0), n(2)])),
            (n(1), Value::tuple(vec![Value::Int(0), n(2)])),
            (n(2), Value::tuple(vec![Value::Int(1), n(2)])),
        ])
        .unwrap();
        let mut words = vec![0u64; layout.words];
        let mut img = Vec::new();
        let mut applied = Vec::new();
        for chosen in 0..3 {
            let st = vec![f_interleaved.clone(), n(chosen)];
            layout.encode_state(&st, &mut words).unwrap();
            assert_factor_orbit_fp(&fsym, &explicit, &layout, &words, &format!("interleaved S_3 chosen={chosen}"));

            let non_id = choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img).unwrap();
            let got_vals = if non_id {
                apply_factor_img(&fsym, &layout, &img, &words, &mut applied);
                layout.decode_state(&applied)
            } else {
                st
            };
            let want_vals = brute_least_state(&fg, &tlc_order, &layout, &words);
            assert_eq!(got_vals, want_vals, "interleaved S_3 chosen={chosen}: choose_least_factor_img mismatch");
        }

        // 4b: S_4 two disjoint 2-cycles (`[n0->n1, n1->n0, n2->n3, n3->n2]`) wrapped in records
        //     + later tie-breaker `chosen`, verified across all 4 choices against explicit enumeration.
        let (s4, a4, d4, sn4) = make_nodes(4, "cy4_");
        let fg4 = FactorGroupSpec::new(&[&a4]);
        let m4 = |i: usize| Value::ModelValue(s4[i]);
        let mut rec4_fields = vec![(Sym::new("next"), sn4.clone()), (Sym::new("tag"), Shape::Bool)];
        rec4_fields.sort_by_key(|f| f.0);
        let rec4 = Shape::Record(rec4_fields.into());
        let fcn4 = Shape::Fcn { dom: d4, range: Box::new(rec4), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let layout4 = Layout::new(vec![fcn4, sn4]);
        let plans4: Vec<FactorPlan> = layout4.vars.iter().map(|s| FactorPlan::compile(s, &fg4).unwrap()).collect();
        let fsym4 = FactorSymmetry::new(fg4.clone(), plans4, &layout4);
        let explicit4 = build_explicit_group(&fg4, &layout4);
        let f_cycles = Value::fcn_rcd_from_pairs(vec![
            (m4(0), Value::record(vec![(Sym::new("next"), m4(1)), (Sym::new("tag"), Value::FALSE)])),
            (m4(1), Value::record(vec![(Sym::new("next"), m4(0)), (Sym::new("tag"), Value::FALSE)])),
            (m4(2), Value::record(vec![(Sym::new("next"), m4(3)), (Sym::new("tag"), Value::FALSE)])),
            (m4(3), Value::record(vec![(Sym::new("next"), m4(2)), (Sym::new("tag"), Value::FALSE)])),
        ])
        .unwrap();
        let mut w4 = vec![0u64; layout4.words];
        for chosen in 0..4 {
            let st = vec![f_cycles.clone(), m4(chosen)];
            layout4.encode_state(&st, &mut w4).unwrap();
            let got_fp = orbit_fp_factorized(&fsym4, &layout4, &w4, None);
            let want_fp = orbit_fp_explicit(&explicit4, &fsym4.orbit_order, &layout4, &w4, None, None).unwrap();
            assert_eq!(got_fp, want_fp, "disjoint 2-cycles S_4 chosen={chosen}: orbit_fp mismatch");

            let non_id = choose_least_factor_img(&fsym4, &tlc_order, &layout4, &w4, &mut img).unwrap();
            let got_vals = if non_id {
                apply_factor_img(&fsym4, &layout4, &img, &w4, &mut applied);
                layout4.decode_state(&applied)
            } else {
                st
            };
            let want_vals = brute_least_state(&fg4, &tlc_order, &layout4, &w4);
            assert_eq!(got_vals, want_vals, "disjoint 2-cycles S_4 chosen={chosen}: choose_least_factor_img mismatch");
        }
    }

    // 5. Coupled cross-factor bijections `owner : Task -> Worker` (`S_7 x S_7` = 14 keys and
    //    `S_8 x S_8` = exact 16-key boundary, 1 packed word each), plus `S_7 x S_7 x S_2` (16 keys
    //    with an untouched 3rd factor), injective `S_3 x S_4`, and 4 disjoint 3-cycles on `S_12`
    //    (exercising `RefineResult::Complete` / `img_pool`).
    for (n_pairs, perm_w, label) in
        [(7usize, vec![3usize, 6, 0, 5, 1, 4, 2], "S_7 x S_7"), (8usize, vec![3usize, 6, 0, 5, 1, 4, 2, 7], "S_8 x S_8")]
    {
        let (t_syms, t_atoms, dom_t, s_task) = make_nodes(n_pairs, &format!("tsk{n_pairs}_"));
        let (w_syms, w_atoms, _, s_worker) = make_nodes(n_pairs, &format!("wrk{n_pairs}_"));
        let fg_pair = FactorGroupSpec::new(&[&t_atoms, &w_atoms]);
        let t = |i: usize| Value::ModelValue(t_syms[i]);
        let w = |i: usize| Value::ModelValue(w_syms[i]);

        // 5a: Single packed-word bijection `owner : Task -> Worker`.
        let fcn_owner = Shape::Fcn {
            dom: dom_t.clone(),
            range: Box::new(s_worker.clone()),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let layout1 = Layout::new(vec![fcn_owner.clone()]);
        assert_eq!(layout1.words, 1, "{label} assignment must fit in one packed word");
        let plans1: Vec<FactorPlan> = layout1.vars.iter().map(|s| FactorPlan::compile(s, &fg_pair).unwrap()).collect();
        let fsym1 = FactorSymmetry::new(fg_pair.clone(), plans1, &layout1);
        assert!(fsym1.all_orbit_cmp_safe);

        let owner_val = Value::fcn_rcd_from_pairs((0..n_pairs).map(|i| (t(i), w(perm_w[i]))).collect()).unwrap();
        let canon_owner = Value::fcn_rcd_from_pairs((0..n_pairs).map(|i| (t(i), w(i))).collect()).unwrap();
        let mut words1 = vec![0u64; layout1.words];
        let mut canon_words1 = vec![0u64; layout1.words];
        layout1.encode_state(std::slice::from_ref(&owner_val), &mut words1).unwrap();
        layout1.encode_state(std::slice::from_ref(&canon_owner), &mut canon_words1).unwrap();

        let fp1 = orbit_fp_factorized(&fsym1, &layout1, &words1, None);
        assert_eq!(fp1, orbit_fp_factorized(&fsym1, &layout1, &canon_words1, None));
        let mut img1 = Vec::new();
        assert!(choose_least_factor_img(&fsym1, &[0], &layout1, &words1, &mut img1).unwrap());
        let mut applied1 = Vec::new();
        apply_factor_img(&fsym1, &layout1, &img1, &words1, &mut applied1);
        assert_eq!(layout1.decode_state(&applied1), vec![canon_owner.clone()]);

        // Verify identity preference on already-canonical assignment.
        let mut id_img = Vec::new();
        assert!(!choose_least_factor_img(&fsym1, &[0], &layout1, &canon_words1, &mut id_img).unwrap());

        let orbit_allocs1 = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert_eq!(orbit_fp_factorized(&fsym1, &layout1, &words1, None), fp1);
            }
        });
        assert_eq!(orbit_allocs1, 0, "{label} bijection: orbit_fp_factorized must perform 0 steady-state allocations");

        let want_img1 = img1.clone();
        let least_allocs1 = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert!(choose_least_factor_img(&fsym1, &[0], &layout1, &words1, &mut img1).unwrap());
                assert_eq!(img1, want_img1);
            }
        });
        assert_eq!(least_allocs1, 0, "{label} bijection: choose_least_factor_img must perform 0 steady-state allocations");
        let retained = FACTOR_SCRATCH.with(|s| s.borrow().pool_retained_bytes());
        assert!(retained <= 256 * 1024, "{label} retained bytes ({retained}) must stay within 256 KiB budget");

        // 5b: Same bijection followed by coupled `selected_task` and `selected_worker`.
        let layout3 = Layout::new(vec![fcn_owner, s_task, s_worker]);
        let plans3: Vec<FactorPlan> = layout3.vars.iter().map(|s| FactorPlan::compile(s, &fg_pair).unwrap()).collect();
        let fsym3 = FactorSymmetry::new(fg_pair.clone(), plans3, &layout3);
        let tlc3 = [0usize, 1, 2];

        // Matched pair (`selected_worker == owner[selected_task]`) canonicalizes to `(id, t0, w0)`;
        // mismatched pair (`selected_worker != owner[selected_task]`) canonicalizes to `(id, t0, w1)`.
        for (sel_t, sel_w, want_w_idx) in [(4usize, perm_w[4], 0usize), (4usize, perm_w[1], 1usize)] {
            let st = vec![owner_val.clone(), t(sel_t), w(sel_w)];
            let want_st = vec![canon_owner.clone(), t(0), w(want_w_idx)];
            let mut w3 = vec![0u64; layout3.words];
            let mut cw3 = vec![0u64; layout3.words];
            layout3.encode_state(&st, &mut w3).unwrap();
            layout3.encode_state(&want_st, &mut cw3).unwrap();

            let fp3 = orbit_fp_factorized(&fsym3, &layout3, &w3, None);
            assert_eq!(fp3, orbit_fp_factorized(&fsym3, &layout3, &cw3, None));

            let mut img3 = Vec::new();
            assert!(choose_least_factor_img(&fsym3, &tlc3, &layout3, &w3, &mut img3).unwrap());
            let mut app3 = Vec::new();
            apply_factor_img(&fsym3, &layout3, &img3, &w3, &mut app3);
            assert_eq!(layout3.decode_state(&app3), want_st);

            let oa3 = crate::exec::fast::allocations(|| {
                for _ in 0..1_000 {
                    assert_eq!(orbit_fp_factorized(&fsym3, &layout3, &w3, None), fp3);
                }
            });
            assert_eq!(oa3, 0, "{label} coupled tie-break: 0 steady-state orbit allocations");

            let want_img3 = img3.clone();
            let la3 = crate::exec::fast::allocations(|| {
                for _ in 0..1_000 {
                    assert!(choose_least_factor_img(&fsym3, &tlc3, &layout3, &w3, &mut img3).unwrap());
                    assert_eq!(img3, want_img3);
                }
            });
            assert_eq!(la3, 0, "{label} coupled tie-break: 0 steady-state least allocations");
        }
    }

    // 5c: `S_7 x S_7 x S_2` (16 keys, untouched 3rd factor) + coupled `(owner, sel_t, sel_w, extra)`.
    {
        let (t_syms, t_atoms, dom_t, s_task) = make_nodes(7, "t7x2_");
        let (w_syms, w_atoms, _, s_worker) = make_nodes(7, "w7x2_");
        let (e_syms, e_atoms, _, s_extra) = make_nodes(2, "e7x2_");
        let fg772 = FactorGroupSpec::new(&[&t_atoms, &w_atoms, &e_atoms]);
        let t = |i: usize| Value::ModelValue(t_syms[i]);
        let w = |i: usize| Value::ModelValue(w_syms[i]);
        let e = |i: usize| Value::ModelValue(e_syms[i]);
        let fcn_owner =
            Shape::Fcn { dom: dom_t, range: Box::new(s_worker.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let layout4 = Layout::new(vec![fcn_owner, s_task, s_worker, s_extra]);
        let plans4: Vec<FactorPlan> = layout4.vars.iter().map(|s| FactorPlan::compile(s, &fg772).unwrap()).collect();
        let fsym4 = FactorSymmetry::new(fg772.clone(), plans4, &layout4);
        let perm_w = [5usize, 2, 6, 0, 4, 1, 3];
        let owner_val = Value::fcn_rcd_from_pairs((0..7).map(|i| (t(i), w(perm_w[i]))).collect()).unwrap();
        let canon_owner = Value::fcn_rcd_from_pairs((0..7).map(|i| (t(i), w(i))).collect()).unwrap();
        let st = vec![owner_val, t(3), w(perm_w[5]), e(1)];
        let want_st = vec![canon_owner, t(0), w(1), e(0)];
        let mut w4 = vec![0u64; layout4.words];
        let mut cw4 = vec![0u64; layout4.words];
        layout4.encode_state(&st, &mut w4).unwrap();
        layout4.encode_state(&want_st, &mut cw4).unwrap();
        let tlc4 = [0usize, 1, 2, 3];
        let fp4 = orbit_fp_factorized(&fsym4, &layout4, &w4, None);
        assert_eq!(fp4, orbit_fp_factorized(&fsym4, &layout4, &cw4, None));
        let mut img4 = Vec::new();
        assert!(choose_least_factor_img(&fsym4, &tlc4, &layout4, &w4, &mut img4).unwrap());
        let mut app4 = Vec::new();
        apply_factor_img(&fsym4, &layout4, &img4, &w4, &mut app4);
        assert_eq!(layout4.decode_state(&app4), want_st);
        let oa4 = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert_eq!(orbit_fp_factorized(&fsym4, &layout4, &w4, None), fp4);
            }
        });
        assert_eq!(oa4, 0, "S_7 x S_7 x S_2 coupled bijection: 0 steady-state orbit allocations");
        let want_img4 = img4.clone();
        let la4 = crate::exec::fast::allocations(|| {
            for _ in 0..1_000 {
                assert!(choose_least_factor_img(&fsym4, &tlc4, &layout4, &w4, &mut img4).unwrap());
                assert_eq!(img4, want_img4);
            }
        });
        assert_eq!(la4, 0, "S_7 x S_7 x S_2 coupled bijection: 0 steady-state least allocations");
    }

    // 5d: Smaller `S_3 x S_3` bijection + `S_3 x S_4` injection into larger factor, exhaustively
    //     cross-checked against brute-force explicit enumeration across later coupled tie-breakers
    //     (`selected_task`, `selected_worker`, and a subset of `Task`).
    {
        let tlc3 = [0usize, 1, 2];
        let (t3s, t3a, d3t, st3) = make_nodes(3, "tsk3_");
        let (w3s, w3a, _, sw3) = make_nodes(3, "wrk3_");
        let fg33 = FactorGroupSpec::new(&[&t3a, &w3a]);
        let t3 = |i: usize| Value::ModelValue(t3s[i]);
        let w3v = |i: usize| Value::ModelValue(w3s[i]);
        let fcn3 =
            Shape::Fcn { dom: d3t.clone(), range: Box::new(sw3.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let tset3 = Shape::Set { elem: Box::new(st3.clone()), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
        let lay3 = Layout::new(vec![fcn3, st3.clone(), sw3, tset3]);
        let pl3: Vec<FactorPlan> = lay3.vars.iter().map(|s| FactorPlan::compile(s, &fg33).unwrap()).collect();
        let fs3 = FactorSymmetry::new(fg33.clone(), pl3, &lay3);
        let exp3 = build_explicit_group(&fg33, &lay3);
        let tlc4 = [0usize, 1, 2, 3];
        let mut buf3 = vec![0u64; lay3.words];
        let mut img3 = Vec::new();
        let mut app3 = Vec::new();
        for assignment in [[0usize, 1, 2], [2, 0, 1]] {
            let f_bij = Value::fcn_rcd_from_pairs((0..3).map(|i| (t3(i), w3v(assignment[i]))).collect()).unwrap();
            for st_i in 0..3 {
                for sw_i in 0..3 {
                    let sub_t = Value::set_from(vec![t3((st_i + 1) % 3)]).unwrap();
                    let st = vec![f_bij.clone(), t3(st_i), w3v(sw_i), sub_t];
                    lay3.encode_state(&st, &mut buf3).unwrap();
                    assert_factor_orbit_fp(&fs3, &exp3, &lay3, &buf3, &format!("S_3 x S_3 bijection {assignment:?} ({st_i},{sw_i})"));

                    let non_id = choose_least_factor_img(&fs3, &tlc4, &lay3, &buf3, &mut img3).unwrap();
                    let got_vals = if non_id {
                        apply_factor_img(&fs3, &lay3, &img3, &buf3, &mut app3);
                        lay3.decode_state(&app3)
                    } else {
                        st
                    };
                    let want_vals = brute_least_state(&fg33, &tlc4, &lay3, &buf3);
                    assert_eq!(got_vals, want_vals, "S_3 x S_3 bijection {assignment:?} ({st_i},{sw_i}): least_img mismatch");
                }
            }
        }

        // Injective `S_3 -> S_4` (1 unused worker) + `(selected_task, selected_worker)`.
        let (w4s, w4a, _, sw4) = make_nodes(4, "wrk4_");
        let fg34 = FactorGroupSpec::new(&[&t3a, &w4a]);
        let w4v = |i: usize| Value::ModelValue(w4s[i]);
        let fcn34 = Shape::Fcn { dom: d3t, range: Box::new(sw4.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let lay34 = Layout::new(vec![fcn34, st3, sw4]);
        let pl34: Vec<FactorPlan> = lay34.vars.iter().map(|s| FactorPlan::compile(s, &fg34).unwrap()).collect();
        let fs34 = FactorSymmetry::new(fg34.clone(), pl34, &lay34);
        let exp34 = build_explicit_group(&fg34, &lay34);
        let mut buf34 = vec![0u64; lay34.words];
        let f_inj = Value::fcn_rcd_from_pairs(vec![(t3(0), w4v(3)), (t3(1), w4v(1)), (t3(2), w4v(2))]).unwrap();
        for st_i in 0..3 {
            for sw_i in 0..4 {
                let st = vec![f_inj.clone(), t3(st_i), w4v(sw_i)];
                lay34.encode_state(&st, &mut buf34).unwrap();
                assert_factor_orbit_fp(&fs34, &exp34, &lay34, &buf34, &format!("S_3 x S_4 injection ({st_i},{sw_i})"));

                let non_id = choose_least_factor_img(&fs34, &tlc3, &lay34, &buf34, &mut img3).unwrap();
                let got_vals = if non_id {
                    apply_factor_img(&fs34, &lay34, &img3, &buf34, &mut app3);
                    lay34.decode_state(&app3)
                } else {
                    st
                };
                let want_vals = brute_least_state(&fg34, &tlc3, &lay34, &buf34);
                assert_eq!(got_vals, want_vals, "S_3 x S_4 injection ({st_i},{sw_i}): least_img mismatch");
            }
        }
    }

    // 5e: Four disjoint 3-cycles on `S_12` (`|Aut| = 3^4 * 4! = 1,944` complete singletons,
    //     zero transpositions): exercises compact `RefineResult::Complete(Vec<u64>)` + `img_pool`
    //     in-place filtering with a later tie-breaker (`chosen = n7`) within the 256 KiB budget.
    {
        let (syms, atoms, dom, s_node) = make_nodes(12, "cy12_");
        let fg12 = FactorGroupSpec::new(&[&atoms]);
        let n = |i: usize| Value::ModelValue(syms[i]);
        let fcn12 = Shape::Fcn { dom, range: Box::new(s_node.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let lay12 = Layout::new(vec![fcn12, s_node]);
        assert_eq!(lay12.words, 1);
        let pl12: Vec<FactorPlan> = lay12.vars.iter().map(|s| FactorPlan::compile(s, &fg12).unwrap()).collect();
        let fs12 = FactorSymmetry::new(fg12.clone(), pl12, &lay12);
        // 4 disjoint 3-cycles: (0,1,2)(3,4,5)(6,7,8)(9,10,11).
        let f_cyc = Value::fcn_rcd_from_pairs((0..12).map(|i| (n(i), n((i / 3) * 3 + (i + 1) % 3))).collect()).unwrap();
        let st = vec![f_cyc.clone(), n(7)];
        let canon = vec![f_cyc, n(0)];
        let mut w12 = vec![0u64; lay12.words];
        let mut cw12 = vec![0u64; lay12.words];
        lay12.encode_state(&st, &mut w12).unwrap();
        lay12.encode_state(&canon, &mut cw12).unwrap();

        let fp12 = orbit_fp_factorized(&fs12, &lay12, &w12, None);
        assert_eq!(fp12, orbit_fp_factorized(&fs12, &lay12, &cw12, None));
        let mut img12 = Vec::new();
        assert!(choose_least_factor_img(&fs12, &[0, 1], &lay12, &w12, &mut img12).unwrap());
        let mut app12 = Vec::new();
        apply_factor_img(&fs12, &lay12, &img12, &w12, &mut app12);
        assert_eq!(lay12.decode_state(&app12), canon);

        let oa12 = crate::exec::fast::allocations(|| {
            for _ in 0..8 {
                assert_eq!(orbit_fp_factorized(&fs12, &lay12, &w12, None), fp12);
            }
        });
        assert_eq!(oa12, 0, "S_12 four 3-cycles: 0 steady-state orbit allocations");
        let want_img12 = img12.clone();
        let la12 = crate::exec::fast::allocations(|| {
            for _ in 0..8 {
                assert!(choose_least_factor_img(&fs12, &[0, 1], &lay12, &w12, &mut img12).unwrap());
                assert_eq!(img12, want_img12);
            }
        });
        assert_eq!(la12, 0, "S_12 four 3-cycles: 0 steady-state least allocations");
        assert!(!FACTOR_SCRATCH.with(|s| s.borrow().img_pool_caps()).is_empty(), "S_12 four 3-cycles must exercise FactorScratch img_pool");
        assert!(FACTOR_SCRATCH.with(|s| s.borrow().pool_retained_bytes()) <= 256 * 1024);
    }
}

/// Verify both `orbit_fp_factorized` and `choose_least_factor_img` against
/// explicit group enumeration across multiple variable declaration orders.
fn check_layout_and_states(fg: &FactorGroupSpec, base_shapes: Vec<Shape>, states: &[Vec<Value>], label: &str) {
    let nvars = base_shapes.len();
    let perms: Vec<Vec<usize>> = vec![(0..nvars).collect(), (0..nvars).rev().collect(), (0..nvars).map(|i| (i + 1) % nvars).collect()];
    for (pi, vperm) in perms.iter().enumerate() {
        let shapes: Vec<Shape> = vperm.iter().map(|&i| base_shapes[i].clone()).collect();
        let layout = Layout::new(shapes);
        let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, fg).unwrap()).collect();
        let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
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

#[test]
fn factorized_orbit_and_least_img_match_explicit_across_perturbations() {
    let mut rng = 0x51a7_cafe_1234_5678u64;

    // 1. 3-factor S_3 x S_3 x S_2 with BOTH unified Atom(9) and disjoint atom universes,
    //    covering BitsetAtom and Map subsets of 0, 1, 2, or all 3 factors (including full masks).
    {
        let mut f0 = [Sym::new("pk1"), Sym::new("pk2"), Sym::new("pk3")];
        let mut f1 = [Sym::new("pt1"), Sym::new("pt2"), Sym::new("pt3")];
        let mut f2 = [Sym::new("pv1"), Sym::new("pv2")];
        f0.sort_unstable();
        f1.sort_unstable();
        f2.sort_unstable();
        let a0 = model_atoms(&f0);
        let a1 = model_atoms(&f1);
        let a2 = model_atoms(&f2);
        let fg = FactorGroupSpec::new(&[&a0, &a1, &a2]);
        let mut u9: Vec<Value> = a0.iter().chain(&a1).chain(&a2).map(|a| a.to_value()).collect();
        u9.push(mv("pNoVal"));
        u9.sort();
        let s_u9 = Shape::Atom(u9.clone().into());
        let s_f0 = Shape::Atom(a0.iter().map(|a| a.to_value()).collect());
        let s_f1 = Shape::Atom(a1.iter().map(|a| a.to_value()).collect());
        let s_f2 = Shape::Atom(a2.iter().map(|a| a.to_value()).collect());
        let dom_f1: Arc<[Value]> = a1.iter().map(|a| a.to_value()).collect();

        // Unified universe layout: BitsetAtom(u9), Map(u9 -> Bool), Fcn(f1 -> BitsetAtom(u9)), Atom(u9)
        let unified_shapes = vec![
            Shape::Set { elem: Box::new(s_u9.clone()), max_card: 9, witness: tlx_layout::SetWitness::Enumerated },
            Shape::Map { key: Box::new(s_u9.clone()), range: Box::new(Shape::Bool), max_card: 9, witness: FcnWitness::Enumerated },
            Shape::Fcn {
                dom: dom_f1.clone(),
                range: Box::new(Shape::Set { elem: Box::new(s_u9.clone()), max_card: 9, witness: tlx_layout::SetWitness::Enumerated }),
                witness: FcnWitness::Enumerated,
                key_variants: Arc::from([]),
            },
            s_u9.clone(),
        ];
        // Explicitly include 0-factor, 1-factor (partial & full), 2-factor, and all-3-factor subsets.
        let mut unified_states = Vec::new();
        let explicit_subsets: Vec<Vec<Value>> = vec![
            vec![],
            vec![mv("pNoVal")],
            a0.iter().map(|a| a.to_value()).collect(),                       // full factor 0 mask
            a1.iter().map(|a| a.to_value()).collect(),                       // full factor 1 mask
            a2.iter().map(|a| a.to_value()).collect(),                       // full factor 2 mask
            a0.iter().chain(&a1).chain(&a2).map(|a| a.to_value()).collect(), // all 3 factors full
            vec![a0[1].to_value(), a2[1].to_value()],
            vec![a0[2].to_value(), a1[0].to_value(), a2[0].to_value(), mv("pNoVal")],
        ];
        for (idx, sub) in explicit_subsets.iter().enumerate() {
            let map_pairs: Vec<(Value, Value)> =
                sub.iter().enumerate().map(|(j, x)| (x.clone(), Value::Bool((j + idx) % 2 == 0))).collect();
            let fcn_pairs: Vec<(Value, Value)> = a1
                .iter()
                .enumerate()
                .map(|(j, k)| {
                    let s = explicit_subsets[(idx + j) % explicit_subsets.len()].clone();
                    (k.to_value(), Value::set_from(s).unwrap())
                })
                .collect();
            unified_states.push(vec![
                Value::set_from(sub.clone()).unwrap(),
                Value::fcn_rcd_from_pairs(map_pairs).unwrap(),
                Value::fcn_rcd_from_pairs(fcn_pairs).unwrap(),
                u9[idx % u9.len()].clone(),
            ]);
        }
        for _ in 0..24 {
            let rand_sub = |rng: &mut u64| {
                let mask = splitmix64(rng);
                let elems: Vec<Value> = u9.iter().enumerate().filter(|(i, _)| (mask >> i) & 1 != 0).map(|(_, v)| v.clone()).collect();
                Value::set_from(elems).unwrap()
            };
            let s0 = rand_sub(&mut rng);
            let m_mask = splitmix64(&mut rng);
            let m_vals = splitmix64(&mut rng);
            let m_pairs: Vec<(Value, Value)> = u9
                .iter()
                .enumerate()
                .filter(|(i, _)| (m_mask >> i) & 1 != 0)
                .map(|(i, v)| (v.clone(), Value::Bool((m_vals >> i) & 1 != 0)))
                .collect();
            let f_pairs: Vec<(Value, Value)> = a1.iter().map(|k| (k.to_value(), rand_sub(&mut rng))).collect();
            let atom_v = u9[(splitmix64(&mut rng) as usize) % u9.len()].clone();
            unified_states.push(vec![s0, Value::fcn_rcd_from_pairs(m_pairs).unwrap(), Value::fcn_rcd_from_pairs(f_pairs).unwrap(), atom_v]);
        }
        check_layout_and_states(&fg, unified_shapes, &unified_states, "unified_s3_s3_s2");

        // Disjoint atom universes layout: Set(f0), Map(f1 -> f2), Fcn(f1 -> Set(f0))
        let disjoint_shapes = vec![
            Shape::Set { elem: Box::new(s_f0.clone()), max_card: 3, witness: tlx_layout::SetWitness::Enumerated },
            Shape::Map { key: Box::new(s_f1), range: Box::new(s_f2), max_card: 3, witness: FcnWitness::Enumerated },
            Shape::Fcn {
                dom: dom_f1,
                range: Box::new(Shape::Set { elem: Box::new(s_f0), max_card: 3, witness: tlx_layout::SetWitness::Enumerated }),
                witness: FcnWitness::Enumerated,
                key_variants: Arc::from([]),
            },
        ];
        let mut disjoint_states = Vec::new();
        for _ in 0..20 {
            let pick_f0 = |rng: &mut u64| {
                let m = splitmix64(rng);
                Value::set_from(a0.iter().enumerate().filter(|(i, _)| (m >> i) & 1 != 0).map(|(_, a)| a.to_value()).collect()).unwrap()
            };
            let mm = splitmix64(&mut rng);
            let mv_bits = splitmix64(&mut rng);
            let m_pairs: Vec<(Value, Value)> = a1
                .iter()
                .enumerate()
                .filter(|(i, _)| (mm >> i) & 1 != 0)
                .map(|(i, a)| (a.to_value(), a2[((mv_bits >> i) & 1) as usize].to_value()))
                .collect();
            let f_pairs: Vec<(Value, Value)> = a1.iter().map(|a| (a.to_value(), pick_f0(&mut rng))).collect();
            disjoint_states.push(vec![
                pick_f0(&mut rng),
                Value::fcn_rcd_from_pairs(m_pairs).unwrap(),
                Value::fcn_rcd_from_pairs(f_pairs).unwrap(),
            ]);
        }
        check_layout_and_states(&fg, disjoint_shapes, &disjoint_states, "disjoint_s3_s3_s2");
    }

    // 2. 2-factor S_3 x S_2 with wide (> 64-bit, 2-word) vs narrow (exact 64-bit, 1-word) bitsets.
    for (pad_count, label) in [(59usize, "exact_64bit_s3_s2"), (62usize, "wide_67bit_s3_s2")] {
        let mut f0 = [Sym::new("wa1"), Sym::new("wa2"), Sym::new("wa3")];
        let mut f1 = [Sym::new("wb1"), Sym::new("wb2")];
        f0.sort_unstable();
        f1.sort_unstable();
        let a0 = model_atoms(&f0);
        let a1 = model_atoms(&f1);
        let fg = FactorGroupSpec::new(&[&a0, &a1]);
        let mut univ: Vec<Value> = (0..pad_count).map(|i| Value::Str(Sym::new(&format!("wpad_{i:02}")))).collect();
        univ.extend(a0.iter().chain(&a1).map(|a| a.to_value()));
        univ.sort();
        let s_u = Shape::Atom(univ.clone().into());
        let shapes = vec![
            Shape::Set { elem: Box::new(s_u.clone()), max_card: 10, witness: tlx_layout::SetWitness::Enumerated },
            Shape::Map { key: Box::new(s_u), range: Box::new(Shape::Int { lo: 0, hi: 2 }), max_card: 6, witness: FcnWitness::Enumerated },
        ];
        let mut states = Vec::new();
        for _ in 0..12 {
            let mut s_elems = Vec::new();
            let m0 = splitmix64(&mut rng);
            for (i, a) in a0.iter().enumerate() {
                if (m0 >> i) & 1 != 0 {
                    s_elems.push(a.to_value());
                }
            }
            for (i, a) in a1.iter().enumerate() {
                if (m0 >> (i + 3)) & 1 != 0 {
                    s_elems.push(a.to_value());
                }
            }
            s_elems.push(univ[(splitmix64(&mut rng) as usize) % univ.len()].clone());
            let mut m_pairs = Vec::new();
            let m1 = splitmix64(&mut rng);
            for (i, a) in a0.iter().chain(&a1).enumerate() {
                if (m1 >> i) & 1 != 0 {
                    m_pairs.push((a.to_value(), Value::Int((splitmix64(&mut rng) % 3) as i64)));
                }
            }
            states.push(vec![Value::set_from(s_elems).unwrap(), Value::fcn_rcd_from_pairs(m_pairs).unwrap()]);
        }
        check_layout_and_states(&fg, shapes, &states, label);
    }

    // 3. 4-factor S_2 x S_2 x S_2 x S_2 with unified Atom(9) universe.
    {
        let factors: Vec<Vec<SymAtom>> = (0..4)
            .map(|g| {
                let mut syms = [Sym::new(&format!("q{g}_1")), Sym::new(&format!("q{g}_2"))];
                syms.sort_unstable();
                model_atoms(&syms)
            })
            .collect();
        let refs: Vec<&[SymAtom]> = factors.iter().map(Vec::as_slice).collect();
        let fg = FactorGroupSpec::new(&refs);
        let mut u: Vec<Value> = factors.iter().flatten().map(|a| a.to_value()).collect();
        u.push(mv("qFixed"));
        u.sort();
        let s_u = Shape::Atom(u.clone().into());
        let dom0: Arc<[Value]> = factors[0].iter().map(|a| a.to_value()).collect();
        let shapes = vec![
            Shape::Set { elem: Box::new(s_u.clone()), max_card: 9, witness: tlx_layout::SetWitness::Enumerated },
            Shape::Fcn {
                dom: dom0,
                range: Box::new(Shape::Set { elem: Box::new(s_u.clone()), max_card: 9, witness: tlx_layout::SetWitness::Enumerated }),
                witness: FcnWitness::Enumerated,
                key_variants: Arc::from([]),
            },
            Shape::Tuple(vec![s_u.clone(), s_u].into()),
        ];
        let mut states = Vec::new();
        for _ in 0..16 {
            let rand_set = |rng: &mut u64| {
                let m = splitmix64(rng);
                Value::set_from(u.iter().enumerate().filter(|(i, _)| (m >> i) & 1 != 0).map(|(_, v)| v.clone()).collect()).unwrap()
            };
            let f_pairs: Vec<(Value, Value)> = factors[0].iter().map(|a| (a.to_value(), rand_set(&mut rng))).collect();
            let tup = Value::tuple(vec![
                u[(splitmix64(&mut rng) as usize) % u.len()].clone(),
                u[(splitmix64(&mut rng) as usize) % u.len()].clone(),
            ]);
            states.push(vec![rand_set(&mut rng), Value::fcn_rcd_from_pairs(f_pairs).unwrap(), tup]);
        }
        check_layout_and_states(&fg, shapes, &states, "four_factor_s2x4");
    }
}

#[test]
fn coupled_injection_unused_block_and_unified_bitset_differential_regressions() {
    // 1. Injective coupling (2 tasks -> 4 workers): Var 0 = [w0, w1] couples Task[0..2) with
    //    Worker[0..2) while leaving Worker[2..4) uncoupled. Var 1 = [w3, w3] must still refine
    //    w3 -> w2 (and mixed used/unused targets must match explicit enumeration).
    {
        let mut t_syms = [Sym::new("inj_t0"), Sym::new("inj_t1")];
        let mut w_syms = [Sym::new("inj_w0"), Sym::new("inj_w1"), Sym::new("inj_w2"), Sym::new("inj_w3")];
        t_syms.sort_unstable();
        w_syms.sort_unstable();
        let t = model_atoms(&t_syms);
        let w = model_atoms(&w_syms);
        let fg = FactorGroupSpec::new(&[&t, &w]);
        let dom_t: Arc<[Value]> = t.iter().map(|a| a.to_value()).collect();
        let s_w = Shape::Atom(w.iter().map(|a| a.to_value()).collect());
        let fcn_tw = Shape::Fcn { dom: dom_t, range: Box::new(s_w), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let f = |i0: usize, i1: usize| {
            Value::fcn_rcd_from_pairs(vec![(t[0].to_value(), w[i0].to_value()), (t[1].to_value(), w[i1].to_value())]).unwrap()
        };
        let states = vec![
            vec![f(0, 1), f(3, 3)],
            vec![f(0, 1), f(2, 3)],
            vec![f(0, 1), f(3, 1)],
            vec![f(1, 0), f(3, 3)],
            vec![f(3, 2), f(1, 1)],
            vec![f(2, 0), f(3, 3)],
        ];
        check_layout_and_states(&fg, vec![fcn_tw.clone(), fcn_tw], &states, "inj_2x4_unused_workers");
    }

    // 2. Coupled unified BitsetAtom & unified Map: both disjoint factor code ranges
    //    (t0 < t1 < w0 < w1) and interleaved/nested ranges (a0 < m0 < m1 < z9).
    let run_coupled_unified = |label: &str, t_names: [&str; 2], w_names: [&str; 2]| {
        let mut t_syms = [Sym::new(t_names[0]), Sym::new(t_names[1])];
        let mut w_syms = [Sym::new(w_names[0]), Sym::new(w_names[1])];
        t_syms.sort_unstable();
        w_syms.sort_unstable();
        let t = model_atoms(&t_syms);
        let w = model_atoms(&w_syms);
        let fg = FactorGroupSpec::new(&[&t, &w]);
        let dom_t: Arc<[Value]> = t.iter().map(|a| a.to_value()).collect();
        let s_w = Shape::Atom(w.iter().map(|a| a.to_value()).collect());
        let fcn_tw = Shape::Fcn { dom: dom_t, range: Box::new(s_w), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let mut univ: Vec<Value> = t.iter().chain(&w).map(|a| a.to_value()).collect();
        univ.sort();
        let s_u = Shape::Atom(univ.clone().into());
        let owner_id = Value::fcn_rcd_from_pairs(vec![(t[0].to_value(), w[0].to_value()), (t[1].to_value(), w[1].to_value())]).unwrap();
        let owner_sw = Value::fcn_rcd_from_pairs(vec![(t[0].to_value(), w[1].to_value()), (t[1].to_value(), w[0].to_value())]).unwrap();

        // Single Tuple(owner, Set(univ)) covering all 16 subsets (including {t0, w1}).
        let tup_shape = Shape::Tuple(
            vec![fcn_tw.clone(), Shape::Set { elem: Box::new(s_u.clone()), max_card: 4, witness: tlx_layout::SetWitness::Enumerated }]
                .into(),
        );
        let mut tup_states = Vec::with_capacity(32);
        for mask in 0u32..16 {
            let elems: Vec<Value> = univ.iter().enumerate().filter(|(i, _)| (mask >> i) & 1 != 0).map(|(_, v)| v.clone()).collect();
            let set_v = Value::set_from(elems).unwrap();
            tup_states.push(vec![Value::tuple(vec![owner_id.clone(), set_v.clone()])]);
            tup_states.push(vec![Value::tuple(vec![owner_sw.clone(), set_v])]);
        }
        check_layout_and_states(&fg, vec![tup_shape], &tup_states, &format!("{label}_tuple_set"));

        // Unified Map(univ -> Bool) after coupled owner bijection.
        let map_shape = Shape::Map { key: Box::new(s_u), range: Box::new(Shape::Bool), max_card: 4, witness: FcnWitness::Enumerated };
        let mut map_states = Vec::new();
        for mask in 0u32..16 {
            for val_bits in [0u32, 0b0101, 0b1010, 0b1111] {
                let pairs: Vec<(Value, Value)> = univ
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| (mask >> i) & 1 != 0)
                    .map(|(i, v)| (v.clone(), Value::Bool((val_bits >> i) & 1 != 0)))
                    .collect();
                map_states.push(vec![owner_id.clone(), Value::fcn_rcd_from_pairs(pairs).unwrap()]);
            }
        }
        check_layout_and_states(&fg, vec![fcn_tw, map_shape], &map_states, &format!("{label}_map"));
    };
    run_coupled_unified("disjoint_2x2", ["cu_t0", "cu_t1"], ["cu_w0", "cu_w1"]);
    // Intern in interleaved order so Sym::Ord puts a0 < m0 < m1 < z9.
    let _interleave_order = (Sym::new("ci_a0"), Sym::new("ci_m0"), Sym::new("ci_m1"), Sym::new("ci_z9"));
    run_coupled_unified("interleaved_2x2", ["ci_a0", "ci_z9"], ["ci_m0", "ci_m1"]);

    // 3. Coupled 3x3 unified BitsetAtom cross-checked against explicit enumeration.
    {
        let mut t_syms = [Sym::new("c3_t0"), Sym::new("c3_t1"), Sym::new("c3_t2")];
        let mut w_syms = [Sym::new("c3_w0"), Sym::new("c3_w1"), Sym::new("c3_w2")];
        t_syms.sort_unstable();
        w_syms.sort_unstable();
        let t = model_atoms(&t_syms);
        let w = model_atoms(&w_syms);
        let fg = FactorGroupSpec::new(&[&t, &w]);
        let dom_t: Arc<[Value]> = t.iter().map(|a| a.to_value()).collect();
        let s_w = Shape::Atom(w.iter().map(|a| a.to_value()).collect());
        let fcn_tw = Shape::Fcn { dom: dom_t, range: Box::new(s_w), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let mut univ: Vec<Value> = t.iter().chain(&w).map(|a| a.to_value()).collect();
        univ.sort();
        let s_u = Shape::Atom(univ.clone().into());
        let owner = Value::fcn_rcd_from_pairs(vec![
            (t[0].to_value(), w[2].to_value()),
            (t[1].to_value(), w[0].to_value()),
            (t[2].to_value(), w[1].to_value()),
        ])
        .unwrap();
        let mut states = Vec::new();
        for mask in [0b000001u32, 0b100001, 0b011011, 0b101110, 0b110011, 0b010101, 0b111000, 0b000111] {
            let elems: Vec<Value> = univ.iter().enumerate().filter(|(i, _)| (mask >> i) & 1 != 0).map(|(_, v)| v.clone()).collect();
            states.push(vec![owner.clone(), Value::set_from(elems).unwrap()]);
        }
        check_layout_and_states(
            &fg,
            vec![fcn_tw, Shape::Set { elem: Box::new(s_u), max_card: 6, witness: tlx_layout::SetWitness::Enumerated }],
            &states,
            "coupled_3x3_unified_set",
        );
    }

    // 4. S_8 x S_8 coupled bijection + unified BitsetAtom (16 keys): 0 steady-state allocs.
    {
        let mut t_syms: Vec<Sym> = (0..8).map(|i| Sym::new(&format!("u8_t{i}"))).collect();
        let mut w_syms: Vec<Sym> = (0..8).map(|i| Sym::new(&format!("u8_w{i}"))).collect();
        t_syms.sort_unstable();
        w_syms.sort_unstable();
        let t = model_atoms(&t_syms);
        let w = model_atoms(&w_syms);
        let fg = FactorGroupSpec::new(&[&t, &w]);
        let dom_t: Arc<[Value]> = t.iter().map(|a| a.to_value()).collect();
        let s_w = Shape::Atom(w.iter().map(|a| a.to_value()).collect());
        let fcn_tw = Shape::Fcn { dom: dom_t, range: Box::new(s_w), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let mut univ: Vec<Value> = t.iter().chain(&w).map(|a| a.to_value()).collect();
        univ.sort();
        let s_u = Shape::Atom(univ.clone().into());
        let layout =
            Layout::new(vec![fcn_tw, Shape::Set { elem: Box::new(s_u), max_card: 16, witness: tlx_layout::SetWitness::Enumerated }]);
        let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
        let fsym = FactorSymmetry::new(fg, plans, &layout);
        let perm = [3usize, 6, 0, 5, 1, 4, 2, 7];
        let owner = Value::fcn_rcd_from_pairs((0..8).map(|i| (t[i].to_value(), w[perm[i]].to_value())).collect()).unwrap();
        let set_v =
            Value::set_from(vec![t[0].to_value(), t[2].to_value(), t[5].to_value(), w[1].to_value(), w[4].to_value(), w[7].to_value()])
                .unwrap();
        let mut words = vec![0u64; layout.words];
        layout.encode_state(&[owner, set_v], &mut words).unwrap();
        let mut img = Vec::new();
        let fp = orbit_fp_factorized(&fsym, &layout, &words, None);
        let _ = choose_least_factor_img(&fsym, &[0, 1], &layout, &words, &mut img).unwrap();
        let oa = crate::exec::fast::allocations(|| {
            for _ in 0..200 {
                assert_eq!(orbit_fp_factorized(&fsym, &layout, &words, None), fp);
            }
        });
        assert_eq!(oa, 0, "S_8 x S_8 coupled + unified BitsetAtom: 0 steady-state orbit allocs");
        let la = crate::exec::fast::allocations(|| {
            for _ in 0..200 {
                let _ = choose_least_factor_img(&fsym, &[0, 1], &layout, &words, &mut img).unwrap();
            }
        });
        assert_eq!(la, 0, "S_8 x S_8 coupled + unified BitsetAtom: 0 steady-state least allocs");
    }
}

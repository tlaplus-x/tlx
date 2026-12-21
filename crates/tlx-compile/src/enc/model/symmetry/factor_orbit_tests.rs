//! Steady-state allocation, pool-retention, and multi-factor perturbation tests
//! for factorized `SYMMETRY` orbit canonicalization.

use std::sync::Arc;

use tlx_base::partition::Partition;
use tlx_layout::permute::{FactorGroupSpec, FactorPlan};
use tlx_layout::{FcnWitness, Layout, SetWitness, Shape};
use tlx_value::{Sym, SymAtom, Value};

use super::scratch::FactorScratch;
use super::test_support::{
    brute_least_state, check_layout_and_states, compile_factor_sym, expected_small_table_fp, make_nodes, splitmix64,
};
use super::tests::{build_explicit_group, model_atoms, mv};
use super::{
    apply_factor_img, choose_least_factor_img, orbit_fp_explicit, orbit_fp_factorized, orbit_fp_factorized_search, FactorSymmetry,
    FACTOR_SCRATCH,
};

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

fn build_unified_kvs_fixture() -> (FactorGroupSpec, Layout, FactorSymmetry, Vec<Sym>, Vec<Sym>, Vec<Sym>) {
    let (txs, f_tx, dom_tx, s_tx) = make_nodes(3, "zt_");
    let (keys, f_key, dom_key, _) = make_nodes(3, "zk_");
    let (vals, f_val, dom_val, _) = make_nodes(2, "zv_");
    let fg = FactorGroupSpec::new(&[&f_tx, &f_key, &f_val]);

    // Unified Atom(9) universe like KeyValueStore/MCKVSSafetyLarge:
    // TxId + Key + Val + fixed NoVal.
    let mut u9: Vec<Value> = f_tx.iter().chain(&f_key).chain(&f_val).map(|a| a.to_value()).collect();
    u9.push(mv("NoVal"));
    u9.sort();
    let s_u9 = Shape::Atom(u9.into());

    let bitset_u9 = Shape::Set { elem: Box::new(s_u9.clone()), max_card: 9, witness: SetWitness::Enumerated };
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
    let mut rec_fields = vec![(Sym::new("aa_fcn"), fcn_tx_atom), (Sym::new("zz_tail"), s_u9)];
    rec_fields.sort_by_key(|f| f.0);
    let rec_pending = Shape::Record(rec_fields.into());
    let pair_set =
        Shape::Set { elem: Box::new(Shape::Tuple(vec![s_tx, Shape::Bool].into())), max_card: 6, witness: SetWitness::Enumerated };
    // Wide (> 16-word) nested Fcn exercising FactorScratch::word_pool (3 * 3 * 2 = 18 words).
    let wide_fcn = Shape::Fcn {
        dom: dom_tx,
        range: Box::new(Shape::Fcn {
            dom: dom_key,
            range: Box::new(Shape::Fcn {
                dom: dom_val,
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

    let (layout, fsym) =
        compile_factor_sym(&fg, vec![bitset_u9, fcn_tx_bitset, fcn_key_val, nested_snapshot, rec_pending, pair_set, wide_fcn]);
    assert!(layout.node(6).words() > 16, "wide_fcn must exceed inline 16-word scratch");
    assert!(fsym.plain_words_orbit);
    assert!(fsym.all_orbit_cmp_safe);
    (fg, layout, fsym, txs, keys, vals)
}

#[test]
fn factorized_orbit_and_least_img_zero_alloc_unified_and_wide() {
    let (fg, layout, fsym, txs, keys, vals) = build_unified_kvs_fixture();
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

    let explicit = build_explicit_group(&fg, &layout);
    let expected_search_fp = orbit_fp_explicit(&explicit, &fsym.orbit_order, &layout, &words, None, None).unwrap();
    let expected_fp = if fsym.small_table.is_some() { expected_small_table_fp(&fsym, &layout, &words) } else { expected_search_fp };
    let tlc_order: Vec<usize> = (0..layout.vars.len()).collect();
    let expected_least = brute_least_state(&fg, &tlc_order, &layout, &words);

    let mut img_out = Vec::new();
    assert_eq!(orbit_fp_factorized(&fsym, &layout, &words, None), expected_fp);
    assert_eq!(orbit_fp_factorized_search(&fsym, &layout, &words, None), expected_search_fp);
    assert!(choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img_out).unwrap());
    let mut applied = Vec::new();
    apply_factor_img(&fsym, &layout, &img_out, &words, &mut applied);
    assert_eq!(layout.decode_state(&applied), expected_least);

    let caps_before = FACTOR_SCRATCH.with(|s| s.borrow().pool_caps());
    let img_caps_before = FACTOR_SCRATCH.with(|s| s.borrow().img_pool_caps());
    assert!(!caps_before.0.is_empty() || !img_caps_before.is_empty(), "warmup must populate FactorScratch cand_pool or img_pool");

    let orbit_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..1_000 {
            assert_eq!(orbit_fp_factorized(&fsym, &layout, &words, None), expected_fp);
        }
    });
    assert_eq!(orbit_allocs, 0, "1,000 steady-state orbit_fp_factorized calls must perform 0 heap allocations");

    let search_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..1_000 {
            assert_eq!(orbit_fp_factorized_search(&fsym, &layout, &words, None), expected_search_fp);
        }
    });
    assert_eq!(search_allocs, 0, "1,000 steady-state orbit_fp_factorized_search calls must perform 0 heap allocations");

    let expected_img = img_out.clone();
    let least_allocs = crate::exec::fast::allocations(|| {
        for _ in 0..1_000 {
            assert!(choose_least_factor_img(&fsym, &tlc_order, &layout, &words, &mut img_out).unwrap());
            assert_eq!(img_out, expected_img);
        }
    });
    assert_eq!(least_allocs, 0, "1,000 steady-state choose_least_factor_img calls must perform 0 heap allocations");
    assert_eq!(caps_before, FACTOR_SCRATCH.with(|s| s.borrow().pool_caps()));

    // Wide (> 16-word) variable breaking ties inside `minimize_across_candidates` (`word_pool`).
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
}

#[test]
fn factorized_orbit_and_least_img_zero_alloc_pending_seq_boundary() {
    // Verify zero-allocation steady state across the 16-to-17 (and 20) pending-child
    // boundary for both `orbit_fp_factorized` and `choose_least_factor_img`.
    let (txs, f_nodes, dom_node, s_node) = make_nodes(3, "ps_");
    let fg_s3 = FactorGroupSpec::new(&[&f_nodes]);
    let t = |i: usize| Value::ModelValue(txs[i]);
    let fcn_s3 = Shape::Fcn { dom: dom_node, range: Box::new(s_node), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let cycle3 = Value::fcn_rcd_from_pairs(vec![(t(0), t(1)), (t(1), t(2)), (t(2), t(0))]).unwrap();
    let id_fcn = Value::fcn_rcd_from_pairs(vec![(t(0), t(0)), (t(1), t(1)), (t(2), t(2))]).unwrap();
    let tie_break = Value::fcn_rcd_from_pairs(vec![(t(0), t(2)), (t(1), t(2)), (t(2), t(2))]).unwrap();

    for seq_len in [16usize, 17, 20] {
        let seq_shape = Shape::Seq { elem: Box::new(fcn_s3.clone()), max_len: seq_len };
        let (seq_layout, seq_fsym) = compile_factor_sym(&fg_s3, vec![seq_shape]);
        assert!(seq_layout.words <= 64);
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

        let mut seq_img = Vec::new();
        assert_eq!(orbit_fp_factorized(&seq_fsym, &seq_layout, &seq_words, None), want_fp);
        assert!(choose_least_factor_img(&seq_fsym, &[0], &seq_layout, &seq_words, &mut seq_img).unwrap());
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
                assert!(choose_least_factor_img(&seq_fsym, &[0], &seq_layout, &seq_words, &mut seq_img).unwrap());
                assert_eq!(seq_img, want_img);
            }
        });
        assert_eq!(seq_least_allocs, 0, "seq_len={seq_len}: 1,000 choose_least_factor_img calls must perform 0 heap allocations");
    }
}

#[test]
fn factorized_orbit_and_least_img_zero_alloc_bitset_rank_variants() {
    // Verify zero-allocation steady state across compound `BitsetRank` variants
    // (`RankPlan::Fcn`, `Map`, `Seq`, `SetComb`) via `branch_general_words` / `apply_item`.
    let (txs, f_nodes, dom_node, s_node) = make_nodes(3, "br_");
    let fg_s3 = FactorGroupSpec::new(&[&f_nodes]);
    let t = |i: usize| Value::ModelValue(txs[i]);

    let rank_cases: Vec<(&str, bool, Shape, Value)> = vec![
        (
            "BitsetRank(Fcn)",
            true,
            Shape::Set {
                elem: Box::new(Shape::Fcn {
                    dom: dom_node,
                    range: Box::new(Shape::Bool),
                    witness: FcnWitness::Enumerated,
                    key_variants: Arc::from([]),
                }),
                max_card: 8,
                witness: SetWitness::Enumerated,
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
                witness: SetWitness::Enumerated,
            },
            Value::set_from(vec![Value::fcn_rcd_from_pairs(vec![(t(2), Value::TRUE)]).unwrap()]).unwrap(),
        ),
        (
            "BitsetRank(Seq)",
            true,
            Shape::Set {
                elem: Box::new(Shape::Seq { elem: Box::new(s_node.clone()), max_len: 2 }),
                max_card: 8,
                witness: SetWitness::Enumerated,
            },
            Value::set_from(vec![Value::tuple(vec![t(2), t(1)])]).unwrap(),
        ),
        (
            "BitsetRank(SetComb)",
            false,
            Shape::Set {
                elem: Box::new(Shape::Set { elem: Box::new(s_node), max_card: 2, witness: SetWitness::Enumerated }),
                max_card: 6,
                witness: SetWitness::Enumerated,
            },
            Value::set_from(vec![Value::set_from(vec![t(1), t(2)]).unwrap()]).unwrap(),
        ),
    ];

    for (label, expect_tlc, shape, val) in rank_cases {
        let (r_layout, r_fsym) = compile_factor_sym(&fg_s3, vec![shape]);
        assert_eq!(r_layout.words, 1, "{label}: expected 1-word BitsetRank");
        assert!(matches!(r_fsym.plans[0], FactorPlan::BitsetRank { .. }), "{label}: expected FactorPlan::BitsetRank");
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
fn factorized_perturbations_three_factor_unified_and_disjoint() {
    let mut rng = 0x51a7_cafe_1234_5678u64;
    let (_, a0, _, s_f0) = make_nodes(3, "pk");
    let (_, a1, dom_f1, s_f1) = make_nodes(3, "pt");
    let (_, a2, _, s_f2) = make_nodes(2, "pv");
    let fg = FactorGroupSpec::new(&[&a0, &a1, &a2]);
    let mut u9: Vec<Value> = a0.iter().chain(&a1).chain(&a2).map(|a| a.to_value()).collect();
    u9.push(mv("pNoVal"));
    u9.sort();
    let s_u9 = Shape::Atom(u9.clone().into());

    // Unified universe layout: BitsetAtom(u9), Map(u9 -> Bool), Fcn(f1 -> BitsetAtom(u9)), Atom(u9)
    let unified_shapes = vec![
        Shape::Set { elem: Box::new(s_u9.clone()), max_card: 9, witness: SetWitness::Enumerated },
        Shape::Map { key: Box::new(s_u9.clone()), range: Box::new(Shape::Bool), max_card: 9, witness: FcnWitness::Enumerated },
        Shape::Fcn {
            dom: dom_f1.clone(),
            range: Box::new(Shape::Set { elem: Box::new(s_u9.clone()), max_card: 9, witness: SetWitness::Enumerated }),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        },
        s_u9,
    ];
    let mut unified_states = Vec::new();
    let explicit_subsets: Vec<Vec<Value>> = vec![
        vec![],
        vec![mv("pNoVal")],
        a0.iter().map(|a| a.to_value()).collect(),
        a1.iter().map(|a| a.to_value()).collect(),
        a2.iter().map(|a| a.to_value()).collect(),
        a0.iter().chain(&a1).chain(&a2).map(|a| a.to_value()).collect(),
        vec![a0[1].to_value(), a2[1].to_value()],
        vec![a0[2].to_value(), a1[0].to_value(), a2[0].to_value(), mv("pNoVal")],
    ];
    for (idx, sub) in explicit_subsets.iter().enumerate() {
        let map_pairs: Vec<(Value, Value)> = sub.iter().enumerate().map(|(j, x)| (x.clone(), Value::Bool((j + idx) % 2 == 0))).collect();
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
        Shape::Set { elem: Box::new(s_f0.clone()), max_card: 3, witness: SetWitness::Enumerated },
        Shape::Map { key: Box::new(s_f1), range: Box::new(s_f2), max_card: 3, witness: FcnWitness::Enumerated },
        Shape::Fcn {
            dom: dom_f1,
            range: Box::new(Shape::Set { elem: Box::new(s_f0), max_card: 3, witness: SetWitness::Enumerated }),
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

#[test]
fn factorized_perturbations_wide_bitsets_and_four_factor() {
    let mut rng = 0x92b4_d00d_cafe_4321u64;

    // 1. 2-factor S_3 x S_2 with wide (> 64-bit, 2-word) vs narrow (exact 64-bit, 1-word) bitsets.
    for (pad_count, label) in [(59usize, "exact_64bit_s3_s2"), (62usize, "wide_67bit_s3_s2")] {
        let (_, a0, _, _) = make_nodes(3, "wa");
        let (_, a1, _, _) = make_nodes(2, "wb");
        let fg = FactorGroupSpec::new(&[&a0, &a1]);
        let mut univ: Vec<Value> = (0..pad_count).map(|i| Value::Str(Sym::new(&format!("wpad_{i:02}")))).collect();
        univ.extend(a0.iter().chain(&a1).map(|a| a.to_value()));
        univ.sort();
        let s_u = Shape::Atom(univ.clone().into());
        let shapes = vec![
            Shape::Set { elem: Box::new(s_u.clone()), max_card: 10, witness: SetWitness::Enumerated },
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

    // 2. 4-factor S_2 x S_2 x S_2 x S_2 with unified Atom(9) universe.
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
        Shape::Set { elem: Box::new(s_u.clone()), max_card: 9, witness: SetWitness::Enumerated },
        Shape::Fcn {
            dom: dom0,
            range: Box::new(Shape::Set { elem: Box::new(s_u.clone()), max_card: 9, witness: SetWitness::Enumerated }),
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
        let tup =
            Value::tuple(vec![u[(splitmix64(&mut rng) as usize) % u.len()].clone(), u[(splitmix64(&mut rng) as usize) % u.len()].clone()]);
        states.push(vec![rand_set(&mut rng), Value::fcn_rcd_from_pairs(f_pairs).unwrap(), tup]);
    }
    check_layout_and_states(&fg, shapes, &states, "four_factor_s2x4");
}

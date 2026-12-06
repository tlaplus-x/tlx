//! Exhaustive orbit-parity tests for `SmallFactorTable` top-field dispatch,
//! 5..=8-bit `Lut8` bitset/atom tabulation, and `<= 8`-bit leaf-cluster fusion.

use std::sync::Arc;

use tlx_layout::permute::{FactorGroupSpec, FactorPlan};
use tlx_layout::{FcnWitness, Layout, Shape};
use tlx_value::{Sym, SymAtom, Value};

use super::super::tests::{all_factor_imgs, model_atoms};
use super::super::{apply_factor_img, orbit_fp_factorized, FactorSymmetry, FACTOR_SCRATCH};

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

#[test]
fn small_factor_top_dispatch_and_lut8_fusion_parity() {
    // 1. OneDispatch & TwoDispatch + 8-bit BitPerm Lut8 + 6-bit fused Atom(8) pairs (S_2 x S_2 x S_3 = 24).
    let k = model_atoms(&[Sym::new("td_k1"), Sym::new("td_k2")]);
    let v = model_atoms(&[Sym::new("td_v1"), Sym::new("td_v2")]);
    let t = model_atoms(&[Sym::new("td_t1"), Sym::new("td_t2"), Sym::new("td_t3")]);
    let noval = SymAtom::Model(Sym::new("td_NoVal"));
    let mut all_atoms: Vec<Value> = k.iter().chain(&v).chain(&t).chain(std::iter::once(&noval)).map(|a| a.to_value()).collect();
    all_atoms.sort();
    let s_atom = Shape::Atom(all_atoms.into());
    let dom_k: Arc<[Value]> = k.iter().map(|a| a.to_value()).collect();
    let dom_t: Arc<[Value]> = t.iter().map(|a| a.to_value()).collect();
    let s_store =
        Shape::Fcn { dom: dom_k.clone(), range: Box::new(s_atom.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let s_tx = Shape::Set { elem: Box::new(s_atom.clone()), max_card: 8 };
    let s_snap =
        Shape::Fcn { dom: dom_t.clone(), range: Box::new(s_store.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let s_written =
        Shape::Fcn { dom: dom_t.clone(), range: Box::new(s_tx.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let fg = FactorGroupSpec::new(&[&k, &v, &t]);

    let lay1 = Layout::new(vec![s_store.clone(), s_tx.clone(), s_snap.clone()]);
    let lay2 = Layout::new(vec![s_store, s_tx, s_snap, s_written.clone(), s_written]);
    assert_eq!(lay1.words, 1);
    assert_eq!(lay2.words, 2);
    let fs1 = FactorSymmetry::new(fg.clone(), lay1.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect(), &lay1);
    let fs2 = FactorSymmetry::new(fg.clone(), lay2.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect(), &lay2);
    let t1 = fs1.small_table.as_ref().expect("OneDispatch");
    let t2 = fs2.small_table.as_ref().expect("TwoDispatch");
    assert!(t1.uses_top_dispatch());
    assert!(t2.uses_top_dispatch());
    assert!(t1.retained_bytes() > t1.pool.retained_bytes() && t1.retained_bytes() <= super::SMALL_FACTOR_MAX_BYTES);
    assert!(t2.retained_bytes() > t2.pool.retained_bytes() && t2.retained_bytes() <= super::SMALL_FACTOR_MAX_BYTES);

    let mk_store = |a: &SymAtom, b: &SymAtom| {
        Value::fcn_rcd_from_pairs(vec![(k[0].to_value(), a.to_value()), (k[1].to_value(), b.to_value())]).unwrap()
    };
    let mk_set = |xs: &[&SymAtom]| Value::set_from(xs.iter().map(|a| a.to_value()).collect()).unwrap();
    let mk_t = |a: Value, b: Value, c: Value| {
        Value::fcn_rcd_from_pairs(vec![(t[0].to_value(), a), (t[1].to_value(), b), (t[2].to_value(), c)]).unwrap()
    };

    let sample_states: Vec<Vec<Value>> = vec![
        // Symmetric top (all tie on store), asymmetric lower word 0 & word 1.
        vec![
            mk_store(&noval, &noval),
            mk_set(&[&t[2]]),
            mk_t(mk_store(&v[1], &noval), mk_store(&noval, &noval), mk_store(&noval, &v[0])),
            mk_t(mk_set(&[&k[1]]), mk_set(&[]), mk_set(&[&k[0]])),
            mk_t(mk_set(&[&t[0]]), mk_set(&[&t[2]]), mk_set(&[])),
        ],
        // Asymmetric top where identity does NOT minimize store.
        vec![
            mk_store(&v[1], &noval),
            mk_set(&[&t[1], &t[2]]),
            mk_t(mk_store(&v[0], &v[1]), mk_store(&v[1], &v[0]), mk_store(&noval, &noval)),
            mk_t(mk_set(&[&k[0], &k[1]]), mk_set(&[&k[1]]), mk_set(&[])),
            mk_t(mk_set(&[]), mk_set(&[&t[0], &t[1]]), mk_set(&[&t[0]])),
        ],
        // Word-0 symmetric across t1<->t2, tie broken solely by word 1.
        vec![
            mk_store(&v[0], &v[1]),
            mk_set(&[&t[0], &t[1]]),
            mk_t(mk_store(&noval, &noval), mk_store(&noval, &noval), mk_store(&v[0], &v[1])),
            mk_t(mk_set(&[&k[0]]), mk_set(&[&k[0]]), mk_set(&[])),
            mk_t(mk_set(&[&t[2]]), mk_set(&[]), mk_set(&[&t[1]])),
        ],
    ];

    for (si, st) in sample_states.iter().enumerate() {
        let mut w1 = vec![0u64; lay1.words];
        lay1.encode_state(&st[..3], &mut w1).unwrap();
        let want1 = expected_small_table_fp(&fs1, &lay1, &w1);
        let mut w2 = vec![0u64; lay2.words];
        lay2.encode_state(st, &mut w2).unwrap();
        let want2 = expected_small_table_fp(&fs2, &lay2, &w2);
        let mut img_w1 = vec![0u64; lay1.words];
        let mut img_w2 = vec![0u64; lay2.words];
        for img in all_factor_imgs(&fg) {
            apply_factor_img(&fs1, &lay1, &img, &w1, &mut img_w1);
            assert_eq!(orbit_fp_factorized(&fs1, &lay1, &img_w1, None), want1, "OneDispatch mismatch on state {si}");
            apply_factor_img(&fs2, &lay2, &img, &w2, &mut img_w2);
            assert_eq!(orbit_fp_factorized(&fs2, &lay2, &img_w2, None), want2, "TwoDispatch mismatch on state {si}");
        }
    }

    // 2. Non-power-of-two Atom(3) fused chunks (`3 * 2b = 6b` -> Lut8 with unreachable raw pattern `3`).
    let a3 = model_atoms(&[Sym::new("a3_0"), Sym::new("a3_1"), Sym::new("a3_2")]);
    let fg3 = FactorGroupSpec::new(&[&a3]);
    let s_a3 = Shape::Atom(a3.iter().map(|a| a.to_value()).collect());
    let dom3: Arc<[Value]> = a3.iter().map(|a| a.to_value()).collect();
    let f3 = Shape::Fcn { dom: dom3, range: Box::new(s_a3.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let lay3 = Layout::new(vec![f3, s_a3]);
    assert_eq!(lay3.words, 1);
    let fs3 = FactorSymmetry::new(fg3.clone(), lay3.vars.iter().map(|s| FactorPlan::compile(s, &fg3).unwrap()).collect(), &lay3);
    assert!(fs3.small_table.as_ref().expect("Atom(3) OneDispatch").uses_top_dispatch());
    let st3 = vec![
        Value::fcn_rcd_from_pairs(vec![
            (a3[0].to_value(), a3[2].to_value()),
            (a3[1].to_value(), a3[0].to_value()),
            (a3[2].to_value(), a3[1].to_value()),
        ])
        .unwrap(),
        a3[2].to_value(),
    ];
    let mut w3 = vec![0u64; lay3.words];
    lay3.encode_state(&st3, &mut w3).unwrap();
    let want3 = expected_small_table_fp(&fs3, &lay3, &w3);
    let mut img_w3 = vec![0u64; lay3.words];
    for img in all_factor_imgs(&fg3) {
        apply_factor_img(&fs3, &lay3, &img, &w3, &mut img_w3);
        assert_eq!(orbit_fp_factorized(&fs3, &lay3, &img_w3, None), want3, "Atom(3) OneDispatch mismatch");
    }
}

#[test]
fn wide_nested_fcn_exceeds_small_factor_budget_and_falls_back() {
    // Reproduces `[1..512 -> [1..32 -> Nodes]]` (1,024 words, |G| = 5! = 120):
    // expanding 119 plans of 16,384 FlatOps each would consume ~100+ MiB, so
    // `SmallFactorTable::try_compile` must reject it pre-allocation and fall back
    // to factorized branch-and-bound search while preserving full orbit invariance.
    let nodes = model_atoms(&[Sym::new("w_n0"), Sym::new("w_n1"), Sym::new("w_n2"), Sym::new("w_n3"), Sym::new("w_n4")]);
    let fg = FactorGroupSpec::new(&[&nodes]);
    let s_node = Shape::Atom(nodes.iter().map(|a| a.to_value()).collect());
    let dom32: Arc<[Value]> = (1..=32i64).map(Value::Int).collect();
    let dom512: Arc<[Value]> = (1..=512i64).map(Value::Int).collect();
    let inner = Shape::Fcn { dom: dom32, range: Box::new(s_node), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let outer = Shape::Fcn { dom: dom512, range: Box::new(inner), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let layout = Layout::new(vec![outer]);
    assert_eq!(layout.words, 1024);

    let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    assert!(fsym.small_table.is_none(), "1,024-word 16,384-entry nested Fcn under S_5 must stay below SmallFactorTable memory budget");

    // Verify factorized fallback produces generator-invariant fingerprints on a non-trivial state.
    let inner_vals: Vec<Value> = (0..512usize)
        .map(|i| {
            let pairs: Vec<(Value, Value)> = (0..32usize).map(|j| (Value::Int((j + 1) as i64), nodes[(i + j) % 5].to_value())).collect();
            Value::fcn_rcd_from_pairs(pairs).unwrap()
        })
        .collect();
    let state_val =
        Value::fcn_rcd_from_pairs(inner_vals.into_iter().enumerate().map(|(i, v)| (Value::Int((i + 1) as i64), v)).collect()).unwrap();
    let mut words = vec![0u64; layout.words];
    layout.encode_state(&[state_val], &mut words).unwrap();
    let base_fp = orbit_fp_factorized(&fsym, &layout, &words, None);
    let mut swapped = Vec::new();
    for k in 0..4usize {
        let mut img = fg.identity_img();
        img.swap(k, k + 1);
        apply_factor_img(&fsym, &layout, &img, &words, &mut swapped);
        assert_eq!(
            orbit_fp_factorized(&fsym, &layout, &swapped, None),
            base_fp,
            "fallback orbit_fp_factorized must stay invariant under swap ({k}, {})",
            k + 1
        );
    }
}

#[test]
fn wide_identity_var_drops_oversized_scratch_buffers() {
    // Small active factor (S_2 on Atom(2)) + huge identity-only variable (> 256 KiB / 8 = 32,768 words):
    // `SmallFactorTable::try_compile` admits the tiny active table, and `orbit_fp` must borrow and
    // drop oversized buffers via `FACTOR_SCRATCH`'s bounded `word_pool` instead of retaining them in TLS.
    let pair = model_atoms(&[Sym::new("idw_a"), Sym::new("idw_b")]);
    let fg = FactorGroupSpec::new(&[&pair]);
    let s_pair = Shape::Atom(pair.iter().map(|a| a.to_value()).collect());
    let wide_words = 40_000usize;
    let s_wide = Shape::Tuple(vec![Shape::Int { lo: i64::MIN, hi: i64::MAX }; wide_words].into());
    let layout = Layout::new(vec![s_pair, s_wide]);
    assert_eq!(layout.words, wide_words + 1);

    let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    let tbl = fsym.small_table.as_ref().expect("tiny active variable with wide identity variable should admit Multi table");
    assert!(tbl.retained_bytes() > tbl.pool.retained_bytes() && tbl.retained_bytes() <= super::SMALL_FACTOR_MAX_BYTES);

    let mut words = vec![0u64; layout.words];
    words[0] = 1; // idw_b
    words[wide_words] = 0xdead_beef;
    let fp1 = orbit_fp_factorized(&fsym, &layout, &words, None);
    let mut swapped = Vec::new();
    apply_factor_img(&fsym, &layout, &[1, 0], &words, &mut swapped);
    assert_eq!(orbit_fp_factorized(&fsym, &layout, &swapped, None), fp1);

    FACTOR_SCRATCH.with(|s| {
        let (_, word_caps) = s.borrow().pool_caps();
        assert!(
            word_caps.iter().all(|&c| c < wide_words),
            "oversized wide-state scratch buffers must not be retained in TLS: {word_caps:?}"
        );
    });
}

//! Equivariant keyed-function, swap-class, coupled cross-factor bijection, and
//! unified bitset regression tests for factorized `SYMMETRY`.

use std::sync::Arc;

use tlx_layout::permute::FactorGroupSpec;
use tlx_layout::{FcnWitness, SetWitness, Shape};
use tlx_value::{Sym, Value};

use super::test_support::{
    assert_canon_and_zero_alloc, assert_factor_orbit_fp, brute_least_state, check_layout_and_states, compile_factor_sym, make_nodes,
};
use super::tests::{build_explicit_group, model_atoms, mv};
use super::{apply_factor_img, choose_least_factor_img, orbit_fp_explicit, orbit_fp_factorized, FACTOR_SCRATCH};

#[test]
fn equivariant_keyed_s7_and_multifactor_zero_alloc() {
    // 1. S_7 fully equivariant record-valued function:
    //    `f = [k \in Node |-> [owner |-> k, ready |-> FALSE]]` + later tie-breaker `chosen = n4`.
    {
        let (syms, atoms, dom, s_node) = make_nodes(7, "eq7_");
        let fg = FactorGroupSpec::new(&[&atoms]);
        let mut rec_fields = vec![(Sym::new("owner"), s_node.clone()), (Sym::new("ready"), Shape::Bool)];
        rec_fields.sort_by_key(|f| f.0);
        let fcn_shape = Shape::Fcn {
            dom,
            range: Box::new(Shape::Record(rec_fields.into())),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let (layout, fsym) = compile_factor_sym(&fg, vec![fcn_shape, s_node]);
        assert!(layout.words <= 64);
        assert!(fsym.all_orbit_cmp_safe);

        let n = |i: usize| Value::ModelValue(syms[i]);
        let f_val = Value::fcn_rcd_from_pairs(
            (0..7).map(|i| (n(i), Value::record(vec![(Sym::new("owner"), n(i)), (Sym::new("ready"), Value::FALSE)]))).collect(),
        )
        .unwrap();
        assert_canon_and_zero_alloc(&fsym, &layout, &[f_val.clone(), n(4)], &[f_val, n(0)], &[0, 1], 1_000, "S_7 equivariant Fcn");
        let retained = FACTOR_SCRATCH.with(|s| s.borrow().pool_retained_bytes());
        assert!(retained <= 256 * 1024, "FactorScratch retained bytes ({retained}) must stay within 256 KiB budget");
    }

    // 2. Multi-factor S_7 x S_2 equivariant function:
    //    `f = [k \in Node |-> [owner |-> k, val |-> v1]]` + later tie-breaker `chosen = n5`.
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
        let (layout, fsym) = compile_factor_sym(&fg, vec![fcn_shape, s_node]);
        let n = |i: usize| Value::ModelValue(n_syms[i]);
        let v = |i: usize| Value::ModelValue(v_syms[i]);
        let mk_f = |val_i: usize| {
            Value::fcn_rcd_from_pairs(
                (0..7).map(|i| (n(i), Value::record(vec![(Sym::new("owner"), n(i)), (Sym::new("val"), v(val_i))]))).collect(),
            )
            .unwrap()
        };
        assert_canon_and_zero_alloc(&fsym, &layout, &[mk_f(1), n(5)], &[mk_f(0), n(0)], &[0, 1], 1_000, "S_7 x S_2 equivariant Fcn");
    }
}

#[test]
fn partial_equivariant_s8_words_and_bits_zero_alloc() {
    // Partial-equivariant S_8 (1 TRUE + 7 FALSE in words slot, and 1 nil + 7 identity in bits slot)
    // with a later tie-breaking variable `chosen = n5`.
    // Exercises `compute_swap_classes` + `merge_factor_classes` in both `dfs_words` and `dfs_bits`.
    let (syms, atoms, dom, s_node) = make_nodes(8, "pe8_");
    let fg = FactorGroupSpec::new(&[&atoms]);
    let n = |i: usize| Value::ModelValue(syms[i]);

    // 1. Word-slot record payload (`1 TRUE + 7 FALSE`).
    let mut rec_fields = vec![(Sym::new("owner"), s_node.clone()), (Sym::new("ready"), Shape::Bool)];
    rec_fields.sort_by_key(|f| f.0);
    let fcn_words = Shape::Fcn {
        dom: dom.clone(),
        range: Box::new(Shape::Record(rec_fields.into())),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let (layout_w, fsym_w) = compile_factor_sym(&fg, vec![fcn_words, s_node.clone()]);
    let mk_fw = |true_idx: usize| {
        Value::fcn_rcd_from_pairs(
            (0..8)
                .map(|i| (n(i), Value::record(vec![(Sym::new("owner"), n(i)), (Sym::new("ready"), Value::Bool(i == true_idx))])))
                .collect(),
        )
        .unwrap()
    };
    assert_canon_and_zero_alloc(&fsym_w, &layout_w, &[mk_fw(0), n(5)], &[mk_fw(7), n(0)], &[0, 1], 1_000, "S_8 partial-equivariant words");

    // 2. Packed-bits atom payload (`n0 -> zz_nil`, `n1..n7 -> k`) + later `chosen = n5`.
    let mut u_nil: Vec<Value> = atoms.iter().map(|a| a.to_value()).collect();
    u_nil.push(mv("zz_nil"));
    u_nil.sort();
    let s_u_nil = Shape::Atom(u_nil.into());
    let fcn_bits = Shape::Fcn { dom, range: Box::new(s_u_nil), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let (layout_b, fsym_b) = compile_factor_sym(&fg, vec![fcn_bits, s_node]);
    let mk_fb = |nil_idx: usize| {
        Value::fcn_rcd_from_pairs((0..8).map(|i| (n(i), if i == nil_idx { mv("zz_nil") } else { n(i) })).collect()).unwrap()
    };
    assert_canon_and_zero_alloc(&fsym_b, &layout_b, &[mk_fb(0), n(5)], &[mk_fb(7), n(0)], &[0, 1], 1_000, "S_8 partial-equivariant bits");
}

#[test]
fn interleaved_optimum_and_disjoint_2cycles_match_explicit() {
    let tlc_order = [0usize, 1];
    let mut img = Vec::new();
    let mut applied = Vec::new();

    // 1. S_3 interleaved optimum: swap class `{n0, n1}` maps optimally to
    //    NON-CONTIGUOUS targets `{0, 2}` (with `n2 -> 1`).
    {
        let (syms, atoms, dom, s_node) = make_nodes(3, "il3_");
        let fg = FactorGroupSpec::new(&[&atoms]);
        let n = |i: usize| Value::ModelValue(syms[i]);
        let tup_shape = Shape::Tuple(vec![Shape::Int { lo: 0, hi: 2 }, s_node.clone()].into());
        let fcn_shape = Shape::Fcn { dom, range: Box::new(tup_shape), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let (layout, fsym) = compile_factor_sym(&fg, vec![fcn_shape, s_node]);
        let explicit = build_explicit_group(&fg, &layout);

        let f_interleaved = Value::fcn_rcd_from_pairs(vec![
            (n(0), Value::tuple(vec![Value::Int(0), n(2)])),
            (n(1), Value::tuple(vec![Value::Int(0), n(2)])),
            (n(2), Value::tuple(vec![Value::Int(1), n(2)])),
        ])
        .unwrap();
        let mut words = vec![0u64; layout.words];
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
            assert_eq!(got_vals, brute_least_state(&fg, &tlc_order, &layout, &words));
        }
    }

    // 2. S_4 two disjoint 2-cycles wrapped in records + later tie-breaker `chosen`.
    {
        let (s4, a4, d4, sn4) = make_nodes(4, "cy4_");
        let fg4 = FactorGroupSpec::new(&[&a4]);
        let m4 = |i: usize| Value::ModelValue(s4[i]);
        let mut rec4_fields = vec![(Sym::new("next"), sn4.clone()), (Sym::new("tag"), Shape::Bool)];
        rec4_fields.sort_by_key(|f| f.0);
        let rec4 = Shape::Record(rec4_fields.into());
        let fcn4 = Shape::Fcn { dom: d4, range: Box::new(rec4), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let (layout4, fsym4) = compile_factor_sym(&fg4, vec![fcn4, sn4]);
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
            assert_eq!(got_vals, brute_least_state(&fg4, &tlc_order, &layout4, &w4));
        }
    }
}

#[test]
fn coupled_cross_factor_bijections_s7_s8_s7x7x2_zero_alloc() {
    // 1. S_7 x S_7 (14 keys) and S_8 x S_8 (16-key boundary) packed-word bijections + coupled tie-breaks.
    for (n_pairs, perm_w, label) in
        [(7usize, vec![3usize, 6, 0, 5, 1, 4, 2], "S_7 x S_7"), (8usize, vec![3usize, 6, 0, 5, 1, 4, 2, 7], "S_8 x S_8")]
    {
        let (t_syms, t_atoms, dom_t, s_task) = make_nodes(n_pairs, &format!("tsk{n_pairs}_"));
        let (w_syms, w_atoms, _, s_worker) = make_nodes(n_pairs, &format!("wrk{n_pairs}_"));
        let fg_pair = FactorGroupSpec::new(&[&t_atoms, &w_atoms]);
        let t = |i: usize| Value::ModelValue(t_syms[i]);
        let w = |i: usize| Value::ModelValue(w_syms[i]);

        let fcn_owner =
            Shape::Fcn { dom: dom_t, range: Box::new(s_worker.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let (layout1, fsym1) = compile_factor_sym(&fg_pair, vec![fcn_owner.clone()]);
        assert_eq!(layout1.words, 1, "{label} assignment must fit in one packed word");
        assert!(fsym1.all_orbit_cmp_safe);

        let owner_val = Value::fcn_rcd_from_pairs((0..n_pairs).map(|i| (t(i), w(perm_w[i]))).collect()).unwrap();
        let canon_owner = Value::fcn_rcd_from_pairs((0..n_pairs).map(|i| (t(i), w(i))).collect()).unwrap();
        assert_canon_and_zero_alloc(
            &fsym1,
            &layout1,
            std::slice::from_ref(&owner_val),
            std::slice::from_ref(&canon_owner),
            &[0],
            1_000,
            &format!("{label} bijection"),
        );

        // Verify identity preference on already-canonical assignment.
        let mut canon_words1 = vec![0u64; layout1.words];
        layout1.encode_state(std::slice::from_ref(&canon_owner), &mut canon_words1).unwrap();
        let mut id_img = Vec::new();
        assert!(!choose_least_factor_img(&fsym1, &[0], &layout1, &canon_words1, &mut id_img).unwrap());
        let retained = FACTOR_SCRATCH.with(|s| s.borrow().pool_retained_bytes());
        assert!(retained <= 256 * 1024, "{label} retained bytes ({retained}) must stay within 256 KiB budget");

        // Same bijection followed by coupled `selected_task` and `selected_worker`.
        let (layout3, fsym3) = compile_factor_sym(&fg_pair, vec![fcn_owner, s_task, s_worker]);
        for (sel_t, sel_w, want_w_idx) in [(4usize, perm_w[4], 0usize), (4usize, perm_w[1], 1usize)] {
            assert_canon_and_zero_alloc(
                &fsym3,
                &layout3,
                &[owner_val.clone(), t(sel_t), w(sel_w)],
                &[canon_owner.clone(), t(0), w(want_w_idx)],
                &[0, 1, 2],
                1_000,
                &format!("{label} coupled tie-break"),
            );
        }
    }

    // 2. S_7 x S_7 x S_2 (16 keys, untouched 3rd factor) + coupled `(owner, sel_t, sel_w, extra)`.
    let (t_syms, t_atoms, dom_t, s_task) = make_nodes(7, "t7x2_");
    let (w_syms, w_atoms, _, s_worker) = make_nodes(7, "w7x2_");
    let (e_syms, e_atoms, _, s_extra) = make_nodes(2, "e7x2_");
    let fg772 = FactorGroupSpec::new(&[&t_atoms, &w_atoms, &e_atoms]);
    let t = |i: usize| Value::ModelValue(t_syms[i]);
    let w = |i: usize| Value::ModelValue(w_syms[i]);
    let e = |i: usize| Value::ModelValue(e_syms[i]);
    let fcn_owner =
        Shape::Fcn { dom: dom_t, range: Box::new(s_worker.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let (layout4, fsym4) = compile_factor_sym(&fg772, vec![fcn_owner, s_task, s_worker, s_extra]);
    let perm_w = [5usize, 2, 6, 0, 4, 1, 3];
    let owner_val = Value::fcn_rcd_from_pairs((0..7).map(|i| (t(i), w(perm_w[i]))).collect()).unwrap();
    let canon_owner = Value::fcn_rcd_from_pairs((0..7).map(|i| (t(i), w(i))).collect()).unwrap();
    assert_canon_and_zero_alloc(
        &fsym4,
        &layout4,
        &[owner_val, t(3), w(perm_w[5]), e(1)],
        &[canon_owner, t(0), w(1), e(0)],
        &[0, 1, 2, 3],
        1_000,
        "S_7 x S_7 x S_2 coupled bijection",
    );
}

#[test]
fn coupled_bijection_injection_and_s12_cycles_match_explicit() {
    let mut img = Vec::new();
    let mut app = Vec::new();

    // 1. S_3 x S_3 bijection + S_3 x S_4 injection exhaustively cross-checked against explicit enumeration.
    let (t3s, t3a, d3t, st3) = make_nodes(3, "tsk3_");
    let (w3s, w3a, _, sw3) = make_nodes(3, "wrk3_");
    let fg33 = FactorGroupSpec::new(&[&t3a, &w3a]);
    let t3 = |i: usize| Value::ModelValue(t3s[i]);
    let w3v = |i: usize| Value::ModelValue(w3s[i]);
    let fcn3 = Shape::Fcn { dom: d3t.clone(), range: Box::new(sw3.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let tset3 = Shape::Set { elem: Box::new(st3.clone()), max_card: 3, witness: SetWitness::Enumerated };
    let (lay3, fs3) = compile_factor_sym(&fg33, vec![fcn3, st3.clone(), sw3, tset3]);
    let exp3 = build_explicit_group(&fg33, &lay3);
    let tlc4 = [0usize, 1, 2, 3];
    let mut buf3 = vec![0u64; lay3.words];
    for assignment in [[0usize, 1, 2], [2, 0, 1]] {
        let f_bij = Value::fcn_rcd_from_pairs((0..3).map(|i| (t3(i), w3v(assignment[i]))).collect()).unwrap();
        for st_i in 0..3 {
            for sw_i in 0..3 {
                let sub_t = Value::set_from(vec![t3((st_i + 1) % 3)]).unwrap();
                let st = vec![f_bij.clone(), t3(st_i), w3v(sw_i), sub_t];
                lay3.encode_state(&st, &mut buf3).unwrap();
                assert_factor_orbit_fp(&fs3, &exp3, &lay3, &buf3, &format!("S_3 x S_3 bijection {assignment:?} ({st_i},{sw_i})"));

                let non_id = choose_least_factor_img(&fs3, &tlc4, &lay3, &buf3, &mut img).unwrap();
                let got_vals = if non_id {
                    apply_factor_img(&fs3, &lay3, &img, &buf3, &mut app);
                    lay3.decode_state(&app)
                } else {
                    st
                };
                assert_eq!(got_vals, brute_least_state(&fg33, &tlc4, &lay3, &buf3));
            }
        }
    }

    let (w4s, w4a, _, sw4) = make_nodes(4, "wrk4_");
    let fg34 = FactorGroupSpec::new(&[&t3a, &w4a]);
    let w4v = |i: usize| Value::ModelValue(w4s[i]);
    let fcn34 = Shape::Fcn { dom: d3t, range: Box::new(sw4.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let (lay34, fs34) = compile_factor_sym(&fg34, vec![fcn34, st3, sw4]);
    let exp34 = build_explicit_group(&fg34, &lay34);
    let tlc3 = [0usize, 1, 2];
    let mut buf34 = vec![0u64; lay34.words];
    let f_inj = Value::fcn_rcd_from_pairs(vec![(t3(0), w4v(3)), (t3(1), w4v(1)), (t3(2), w4v(2))]).unwrap();
    for st_i in 0..3 {
        for sw_i in 0..4 {
            let st = vec![f_inj.clone(), t3(st_i), w4v(sw_i)];
            lay34.encode_state(&st, &mut buf34).unwrap();
            assert_factor_orbit_fp(&fs34, &exp34, &lay34, &buf34, &format!("S_3 x S_4 injection ({st_i},{sw_i})"));

            let non_id = choose_least_factor_img(&fs34, &tlc3, &lay34, &buf34, &mut img).unwrap();
            let got_vals = if non_id {
                apply_factor_img(&fs34, &lay34, &img, &buf34, &mut app);
                lay34.decode_state(&app)
            } else {
                st
            };
            assert_eq!(got_vals, brute_least_state(&fg34, &tlc3, &lay34, &buf34));
        }
    }

    // 2. Four disjoint 3-cycles on `S_12` (`|Aut| = 1,944` complete singletons):
    //    exercises compact `RefineResult::Complete(Vec<u64>)` + `img_pool`.
    let (syms, atoms, dom, s_node) = make_nodes(12, "cy12_");
    let fg12 = FactorGroupSpec::new(&[&atoms]);
    let n = |i: usize| Value::ModelValue(syms[i]);
    let fcn12 = Shape::Fcn { dom, range: Box::new(s_node.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let (lay12, fs12) = compile_factor_sym(&fg12, vec![fcn12, s_node]);
    assert_eq!(lay12.words, 1);
    let f_cyc = Value::fcn_rcd_from_pairs((0..12).map(|i| (n(i), n((i / 3) * 3 + (i + 1) % 3))).collect()).unwrap();
    assert_canon_and_zero_alloc(&fs12, &lay12, &[f_cyc.clone(), n(7)], &[f_cyc, n(0)], &[0, 1], 8, "S_12 four 3-cycles");
    assert!(!FACTOR_SCRATCH.with(|s| s.borrow().img_pool_caps()).is_empty(), "S_12 four 3-cycles must exercise FactorScratch img_pool");
    assert!(FACTOR_SCRATCH.with(|s| s.borrow().pool_retained_bytes()) <= 256 * 1024);
}

#[test]
fn coupled_injection_unused_block_and_unified_bitset_differential() {
    // 1. Injective coupling (2 tasks -> 4 workers) with unused Worker[2..4).
    {
        let (_, t, dom_t, _) = make_nodes(2, "inj_t");
        let (_, w, _, s_w) = make_nodes(4, "inj_w");
        let fg = FactorGroupSpec::new(&[&t, &w]);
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

    // 2. Coupled unified BitsetAtom & unified Map (disjoint and interleaved code ranges).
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

        let tup_shape = Shape::Tuple(
            vec![fcn_tw.clone(), Shape::Set { elem: Box::new(s_u.clone()), max_card: 4, witness: SetWitness::Enumerated }].into(),
        );
        let mut tup_states = Vec::with_capacity(32);
        for mask in 0u32..16 {
            let elems: Vec<Value> = univ.iter().enumerate().filter(|(i, _)| (mask >> i) & 1 != 0).map(|(_, v)| v.clone()).collect();
            let set_v = Value::set_from(elems).unwrap();
            tup_states.push(vec![Value::tuple(vec![owner_id.clone(), set_v.clone()])]);
            tup_states.push(vec![Value::tuple(vec![owner_sw.clone(), set_v])]);
        }
        check_layout_and_states(&fg, vec![tup_shape], &tup_states, &format!("{label}_tuple_set"));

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
    let _interleave_order = (Sym::new("ci_a0"), Sym::new("ci_m0"), Sym::new("ci_m1"), Sym::new("ci_z9"));
    run_coupled_unified("interleaved_2x2", ["ci_a0", "ci_z9"], ["ci_m0", "ci_m1"]);

    // 3. Coupled 3x3 unified BitsetAtom cross-checked against explicit enumeration.
    let (_, t, dom_t, _) = make_nodes(3, "c3_t");
    let (_, w, _, s_w) = make_nodes(3, "c3_w");
    let fg = FactorGroupSpec::new(&[&t, &w]);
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
        vec![fcn_tw, Shape::Set { elem: Box::new(s_u), max_card: 6, witness: SetWitness::Enumerated }],
        &states,
        "coupled_3x3_unified_set",
    );
}

#[test]
fn coupled_s8x8_unified_bitset_zero_alloc() {
    // S_8 x S_8 coupled bijection + unified BitsetAtom (16 keys): 0 steady-state allocs.
    let (_, t, dom_t, _) = make_nodes(8, "u8_t");
    let (_, w, _, s_w) = make_nodes(8, "u8_w");
    let fg = FactorGroupSpec::new(&[&t, &w]);
    let fcn_tw = Shape::Fcn { dom: dom_t, range: Box::new(s_w), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let mut univ: Vec<Value> = t.iter().chain(&w).map(|a| a.to_value()).collect();
    univ.sort();
    let s_u = Shape::Atom(univ.into());
    let (layout, fsym) =
        compile_factor_sym(&fg, vec![fcn_tw, Shape::Set { elem: Box::new(s_u), max_card: 16, witness: SetWitness::Enumerated }]);
    let perm = [3usize, 6, 0, 5, 1, 4, 2, 7];
    let owner = Value::fcn_rcd_from_pairs((0..8).map(|i| (t[i].to_value(), w[perm[i]].to_value())).collect()).unwrap();
    let set_v = Value::set_from(vec![t[0].to_value(), t[2].to_value(), t[5].to_value(), w[1].to_value(), w[4].to_value(), w[7].to_value()])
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

//! Exhaustive orbit-parity, explicit-subgroup, and memory-budget tests for `SmallOrbitTable`.

use std::sync::Arc;

use tlx_layout::permute::{AtomPerm, FactorGroupSpec, FactorPlan, PermPlan};
use tlx_layout::{FcnWitness, Layout, Shape};
use tlx_value::{Sym, SymAtom, Value};

use super::super::tests::{all_factor_imgs, model_atoms};
use super::super::{apply_factor_img, orbit_fp_factorized, FactorSymmetry, FACTOR_SCRATCH};
use super::{SmallOrbitTable, SMALL_ORBIT_MAX_BYTES};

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
fn small_orbit_factorized_packed_and_atom3_parity() {
    // 1. 1-word and 2-word packed nested composites under S_2 x S_2 x S_3 (|G| = 24).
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
    let t1 = fs1.small_table.as_ref().expect("1-word SmallOrbitTable");
    let t2 = fs2.small_table.as_ref().expect("2-word SmallOrbitTable");
    assert!(t1.retained_bytes() > t1.pool.retained_bytes() && t1.retained_bytes() <= SMALL_ORBIT_MAX_BYTES);
    assert!(t2.retained_bytes() > t2.pool.retained_bytes() && t2.retained_bytes() <= SMALL_ORBIT_MAX_BYTES);

    let mk_store = |a: &SymAtom, b: &SymAtom| {
        Value::fcn_rcd_from_pairs(vec![(k[0].to_value(), a.to_value()), (k[1].to_value(), b.to_value())]).unwrap()
    };
    let mk_set = |xs: &[&SymAtom]| Value::set_from(xs.iter().map(|a| a.to_value()).collect()).unwrap();
    let mk_t = |a: Value, b: Value, c: Value| {
        Value::fcn_rcd_from_pairs(vec![(t[0].to_value(), a), (t[1].to_value(), b), (t[2].to_value(), c)]).unwrap()
    };

    let sample_states: Vec<Vec<Value>> = vec![
        vec![
            mk_store(&noval, &noval),
            mk_set(&[&t[2]]),
            mk_t(mk_store(&v[1], &noval), mk_store(&noval, &noval), mk_store(&noval, &v[0])),
            mk_t(mk_set(&[&k[1]]), mk_set(&[]), mk_set(&[&k[0]])),
            mk_t(mk_set(&[&t[0]]), mk_set(&[&t[2]]), mk_set(&[])),
        ],
        vec![
            mk_store(&v[1], &noval),
            mk_set(&[&t[1], &t[2]]),
            mk_t(mk_store(&v[0], &v[1]), mk_store(&v[1], &v[0]), mk_store(&noval, &noval)),
            mk_t(mk_set(&[&k[0], &k[1]]), mk_set(&[&k[1]]), mk_set(&[])),
            mk_t(mk_set(&[]), mk_set(&[&t[0], &t[1]]), mk_set(&[&t[0]])),
        ],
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
            assert_eq!(orbit_fp_factorized(&fs1, &lay1, &img_w1, None), want1, "1-word mismatch on state {si}");
            apply_factor_img(&fs2, &lay2, &img, &w2, &mut img_w2);
            assert_eq!(orbit_fp_factorized(&fs2, &lay2, &img_w2, None), want2, "2-word mismatch on state {si}");
        }
    }

    // 2. Non-power-of-two Atom(3) fused chunks (`3 * 2b = 6b` -> ByteLutOp with unreachable pattern 3).
    let a3 = model_atoms(&[Sym::new("a3_0"), Sym::new("a3_1"), Sym::new("a3_2")]);
    let fg3 = FactorGroupSpec::new(&[&a3]);
    let s_a3 = Shape::Atom(a3.iter().map(|a| a.to_value()).collect());
    let dom3: Arc<[Value]> = a3.iter().map(|a| a.to_value()).collect();
    let f3 = Shape::Fcn { dom: dom3, range: Box::new(s_a3.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let lay3 = Layout::new(vec![f3, s_a3]);
    assert_eq!(lay3.words, 1);
    let fs3 = FactorSymmetry::new(fg3.clone(), lay3.vars.iter().map(|s| FactorPlan::compile(s, &fg3).unwrap()).collect(), &lay3);
    assert!(fs3.small_table.is_some());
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
        assert_eq!(orbit_fp_factorized(&fs3, &lay3, &img_w3, None), want3, "Atom(3) mismatch");
    }
}

#[test]
fn small_orbit_explicit_cyclic_subgroup_parity() {
    // Non-full cyclic subgroup C_4 on 4 atoms (|G| = 4, 3 non-identity rotations):
    // verifies `SmallOrbitTable::from_explicit_plans` gives exact orbit invariance
    // across cyclic shifts while distinguishing states in different C_4 orbits.
    let ns = model_atoms(&[Sym::new("c4_0"), Sym::new("c4_1"), Sym::new("c4_2"), Sym::new("c4_3")]);
    let s_n = Shape::Atom(ns.iter().map(|a| a.to_value()).collect());
    let dom: Arc<[Value]> = ns.iter().map(|a| a.to_value()).collect();
    let s_fcn = Shape::Fcn { dom: dom.clone(), range: Box::new(s_n.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let s_set = Shape::Set { elem: Box::new(s_n.clone()), max_card: 4 };
    let layout = Layout::new(vec![s_fcn, s_set, s_n]);
    assert_eq!(layout.words, 1);

    let rot_perm = |shift: usize| -> AtomPerm {
        let ns_c = ns.clone();
        Arc::new(move |v: &Value| {
            SymAtom::from_any_value(v)
                .and_then(|a| ns_c.iter().position(|x| *x == a))
                .map(|i| ns_c[(i + shift) % 4].to_value())
                .unwrap_or_else(|| v.clone())
        })
    };
    let explicit: Vec<Vec<PermPlan>> = (1..4usize)
        .map(|shift| {
            let p = rot_perm(shift);
            layout.vars.iter().map(|s| PermPlan::compile(s, &p).unwrap()).collect()
        })
        .collect();
    let table = SmallOrbitTable::from_explicit_plans(&layout, &explicit).expect("explicit C_4 SmallOrbitTable");
    assert!(table.retained_bytes() <= SMALL_ORBIT_MAX_BYTES);

    let mk_state = |f: [usize; 4], set: &[usize], cur: usize| -> Vec<u64> {
        let f_val = Value::fcn_rcd_from_pairs((0..4).map(|i| (ns[i].to_value(), ns[f[i]].to_value())).collect()).unwrap();
        let s_val = Value::set_from(set.iter().map(|&i| ns[i].to_value()).collect()).unwrap();
        let mut words = vec![0u64; layout.words];
        layout.encode_state(&[f_val, s_val, ns[cur].to_value()], &mut words).unwrap();
        words
    };

    // Orbit 1: rotate [0, 1, 3, 2], {0, 1}, 2 through all 4 cyclic shifts.
    let base = mk_state([0, 1, 3, 2], &[0, 1], 2);
    let base_fp = table.orbit_fp(&base);
    for shift in 1..4usize {
        let mut rot_f = [0usize; 4];
        for (i, &v) in [0usize, 1, 3, 2].iter().enumerate() {
            rot_f[(i + shift) % 4] = (v + shift) % 4;
        }
        let rot_set: Vec<usize> = [0usize, 1].iter().map(|&i| (i + shift) % 4).collect();
        let w = mk_state(rot_f, &rot_set, (2 + shift) % 4);
        assert_eq!(table.orbit_fp(&w), base_fp, "C_4 rotation {shift} must share orbit_fp");
    }

    // Swapping only 0 <-> 1 is NOT in C_4: its orbit must remain distinct from `base`.
    let non_c4 = mk_state([0, 1, 3, 2], &[0, 2], 2);
    assert_ne!(table.orbit_fp(&non_c4), base_fp, "distinct C_4 orbit should not collide");
}

#[test]
fn wide_nested_fcn_exceeds_small_orbit_budget_and_falls_back() {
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
    assert!(fsym.small_table.is_none(), "1,024-word 16,384-entry nested Fcn under S_5 must stay below SmallOrbitTable memory budget");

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
    let pair = model_atoms(&[Sym::new("idw_a"), Sym::new("idw_b")]);
    let fg = FactorGroupSpec::new(&[&pair]);
    let s_pair = Shape::Atom(pair.iter().map(|a| a.to_value()).collect());
    let wide_words = 40_000usize;
    let s_wide = Shape::Tuple(vec![Shape::Int { lo: i64::MIN, hi: i64::MAX }; wide_words].into());
    let layout = Layout::new(vec![s_pair, s_wide]);
    assert_eq!(layout.words, wide_words + 1);

    let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    let tbl = fsym.small_table.as_ref().expect("tiny active variable with wide identity variable should admit SmallOrbitTable");
    assert!(tbl.retained_bytes() > tbl.pool.retained_bytes() && tbl.retained_bytes() <= SMALL_ORBIT_MAX_BYTES);

    let mut words = vec![0u64; layout.words];
    words[0] = 1;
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

#[test]
fn non_bijective_explicit_symmetry_skips_small_orbit_and_rejects_fcn() {
    use tlx_testkit::spec::load;

    use crate::enc::model::fingerprint::Fingerprint;
    use crate::enc::model::symmetry::{compile_symmetry, SymmetryEngine};
    use crate::enc::model::EncModel;
    use crate::settings::Settings;

    // 1. Non-bijective SYMMETRY { [x \in {a, b} |-> b] } on atoms: compiles explicit plans, skips SmallOrbitTable.
    let src_atom = r#"---- MODULE NonBijAtom ----
CONSTANTS a, b
VARIABLES x, y
Sym == { [z \in {a, b} |-> b] }
Init == x \in {a, b} /\ y \in {a, b}
Next == UNCHANGED <<x, y>>
===="#;
    let cfg_ab = "CONSTANTS a = a b = b\nINIT Init\nNEXT Next\nSYMMETRY Sym\n";
    let base_atom = load(src_atom, cfg_ab);
    let mut ab: Vec<Value> = [Value::ModelValue(Sym::new("a")), Value::ModelValue(Sym::new("b"))].into();
    ab.sort();
    let s_ab = Shape::Atom(ab.clone().into());
    let layout_atom = Layout::new(vec![s_ab.clone(), s_ab.clone()]);
    let mut notes = Vec::new();
    match compile_symmetry(&base_atom, &layout_atom, &mut notes) {
        Some(SymmetryEngine::Explicit(plans)) => {
            assert!(!plans.bijective, "non-bijective map {{a -> b}} must set bijective=false");
            assert!(plans.small_table.is_none(), "non-bijective explicit symmetry must not build SmallOrbitTable");
        }
        other => panic!("expected Explicit symmetry without SmallOrbitTable, got {}", other.is_some()),
    }

    // 2. Non-bijective SYMMETRY { [z \in {a, b} |-> b] } on [{a, b} -> 0..3]: rejected by PermPlan::compile -> fallback.
    let src_fcn = r#"---- MODULE NonBijFcn ----
EXTENDS Naturals
CONSTANTS a, b
VARIABLE f
Sym == { [z \in {a, b} |-> b] }
Init == f = [k \in {a, b} |-> 0]
Next == UNCHANGED f
===="#;
    let base_fcn = load(src_fcn, cfg_ab);
    let s_fcn = Shape::Fcn {
        dom: ab.into(),
        range: Box::new(Shape::Int { lo: 0, hi: 3 }),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let layout_fcn = Layout::new(vec![s_fcn]);
    assert!(
        compile_symmetry(&base_fcn, &layout_fcn, &mut notes).is_none(),
        "non-bijective explicit symmetry on Fcn must return None to fall back to value-level symmetry"
    );

    // 3. Bijective explicit C_3 subgroup under TLX_PARANOID=1 builds SmallOrbitTable and passes orbit-invariance checks.
    let src_c3 = r#"---- MODULE BijC3 ----
CONSTANTS a, b, c
VARIABLES x, y
Sym == { [z \in {a, b, c} |-> IF z = a THEN b ELSE IF z = b THEN c ELSE a] }
Init == x \in {a, b, c} /\ y \in {a, b, c}
Next == UNCHANGED <<x, y>>
===="#;
    let cfg_c3 = "CONSTANTS a = a b = b c = c\nINIT Init\nNEXT Next\nSYMMETRY Sym\n";
    let base_c3 = Arc::new(load(src_c3, cfg_c3));
    let mut abc: Vec<Value> = [Sym::new("a"), Sym::new("b"), Sym::new("c")].into_iter().map(Value::ModelValue).collect();
    abc.sort();
    let s_abc = Shape::Atom(abc.into());
    let layout_c3 = Arc::new(Layout::new(vec![s_abc.clone(), s_abc]));
    let settings = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    let model = EncModel::new(Arc::clone(&base_c3), layout_c3, vec![], &settings);
    let Fingerprint::Symmetry { engine: SymmetryEngine::Explicit(plans), .. } = &model.fp else {
        panic!("expected Explicit symmetry for C_3");
    };
    assert!(plans.bijective && plans.small_table.is_some(), "bijective C_3 must build SmallOrbitTable");
    let opts = tlx_runtime::Options::default();
    let got = tlx_runtime::explore(&model, &opts);
    let want = tlx_runtime::explore(&*base_c3, &opts);
    assert_eq!(got.stats.distinct, want.stats.distinct);
}

#[test]
fn explicit_small_orbit_rejects_oversized_plan_and_row_storage_before_allocating() {
    // 1. 256 x 256 fixed table of 4 atoms under cyclic C_4: each nonidentity PermPlan alone exceeds 2 MiB.
    let atoms = model_atoms(&[Sym::new("ob_0"), Sym::new("ob_1"), Sym::new("ob_2"), Sym::new("ob_3")]);
    let s_atom = Shape::Atom(atoms.iter().map(|a| a.to_value()).collect());
    let dom256: Arc<[Value]> = (1..=256i64).map(Value::Int).collect();
    let inner =
        Shape::Fcn { dom: dom256.clone(), range: Box::new(s_atom.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let outer = Shape::Fcn { dom: dom256, range: Box::new(inner), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let layout = Layout::new(vec![outer]);
    let mut group: Vec<Vec<PermPlan>> = Vec::with_capacity(3);
    for shift in 1..4usize {
        let atoms_c = atoms.clone();
        let perm: AtomPerm = Arc::new(move |v| {
            atoms_c.iter().position(|a| a.to_value() == *v).map(|i| atoms_c[(i + shift) % 4].to_value()).unwrap_or_else(|| v.clone())
        });
        group.push(vec![PermPlan::compile(&layout.vars[0], &perm).expect("table PermPlan")]);
    }
    assert!(
        group[0][0].retained_bytes() > SMALL_ORBIT_MAX_BYTES,
        "256x256 4-atom table PermPlan ({}) must exceed 2 MiB budget",
        group[0][0].retained_bytes()
    );
    let explicit_bytes = crate::exec::fast::allocation_bytes(|| {
        assert!(SmallOrbitTable::from_explicit_plans(&layout, &group).is_none());
    });
    assert!(explicit_bytes < 64 * 1024, "from_explicit_plans must reject before cloning oversized PermPlan (allocated {explicit_bytes} B)");
    let build_bytes = crate::exec::fast::allocation_bytes(|| {
        assert!(SmallOrbitTable::build(&layout, group.len(), &[true], |emit| group.iter().all(|ps| emit(&|i| Some(&ps[i])))).is_none());
    });
    assert!(build_bytes < 64 * 1024, "SmallOrbitTable::build must check plan budget before cloning (allocated {build_bytes} B)");

    // 2. Oversized row storage: 512 1-word active variables x 255 perms exceeds 2 MiB before reserving row Vecs.
    let dom32: Arc<[Value]> = (1..=32i64).map(Value::Int).collect();
    let full_word = Shape::Fcn { dom: dom32, range: Box::new(s_atom), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let wide_layout = Layout::new(vec![full_word; 512]);
    assert_eq!(wide_layout.words, 512);
    let active = vec![true; 512];
    let row_bytes = crate::exec::fast::allocation_bytes(|| {
        assert!(
            SmallOrbitTable::build(&wide_layout, 255, &active, |_| panic!("driver must not run when row storage exceeds 2 MiB")).is_none()
        );
    });
    assert!(row_bytes < 64 * 1024, "row storage must be charged before reserving row Vecs (allocated {row_bytes} B)");
}

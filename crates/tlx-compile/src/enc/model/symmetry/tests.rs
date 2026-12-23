//! Unit tests for encoded-word `SYMMETRY` canonicalization.

use std::sync::Arc;

use tlx_base::partition::Partition;
use tlx_layout::permute::{AtomPerm, FactorGroupSpec, FactorPlan, PermPlan};
use tlx_layout::{FcnWitness, Layout, Shape};
use tlx_testkit::spec::load;
use tlx_value::{Sym, Value};

use crate::enc::model::{EncModel, SemFp};
use crate::settings::Settings;

use super::branch::branch_single_word;
use super::order::{WordOrder, WorkItem};
use super::scratch::{FactorScratch, RefineResult};
use super::{apply_factor_img, least_perm_words_factorized, orbit_fp_explicit, orbit_fp_factorized, FactorSymmetry};

use super::*;

pub(super) fn mv(s: &str) -> Value {
    Value::ModelValue(Sym::new(s))
}

fn atom_shape(xs: &[&str]) -> Shape {
    let mut v: Vec<Value> = xs.iter().map(|s| mv(s)).collect();
    v.sort();
    Shape::Atom(v.into())
}

pub(super) fn all_factor_imgs(fg: &FactorGroupSpec) -> Vec<Vec<u16>> {
    fn lex_perms(n: usize) -> Vec<Vec<u16>> {
        let mut cur: Vec<u16> = (0..n as u16).collect();
        let mut out = Vec::new();
        loop {
            out.push(cur.clone());
            if n < 2 {
                break;
            }
            let mut i = n - 2;
            while cur[i] >= cur[i + 1] {
                if i == 0 {
                    return out;
                }
                i -= 1;
            }
            let mut j = n - 1;
            while cur[j] <= cur[i] {
                j -= 1;
            }
            cur.swap(i, j);
            cur[i + 1..].reverse();
        }
        out
    }
    let per_factor: Vec<Vec<Vec<u16>>> = fg.factors.iter().map(|f| lex_perms(f.keys.len())).collect();
    let mut imgs: Vec<Vec<u16>> = vec![vec![0u16; fg.total_keys]];
    for (g, perms) in per_factor.iter().enumerate() {
        let off = fg.factors[g].offset;
        let mut next = Vec::with_capacity(imgs.len() * perms.len());
        for base in &imgs {
            for p in perms {
                let mut v = base.clone();
                v[off..off + p.len()].copy_from_slice(p);
                next.push(v);
            }
        }
        imgs = next;
    }
    imgs
}

pub(super) fn build_explicit_group(fg: &FactorGroupSpec, layout: &Layout) -> Vec<Vec<PermPlan>> {
    let id = fg.identity_img();
    let mut group = Vec::new();
    for img in all_factor_imgs(fg) {
        if img == id {
            continue;
        }
        let fg_c = fg.clone();
        let perm: AtomPerm = Arc::new(move |v: &Value| {
            tlx_value::SymAtom::from_value(v).and_then(|atom| fg_c.map_atom(atom, &img)).cloned().unwrap_or_else(|| v.clone())
        });
        let plans: Vec<PermPlan> = layout.vars.iter().map(|s| PermPlan::compile(s, &perm).unwrap()).collect();
        group.push(plans);
    }
    group
}

#[test]
fn factorized_orbit_fp_matches_explicit_across_all_shapes() {
    for atom in [SymAtom::Model as fn(Sym) -> SymAtom, SymAtom::Str] {
        check_compound_orbits(atom);
    }
}

fn check_compound_orbits(atom: fn(Sym) -> SymAtom) {
    let mv = |name: &str| atom(Sym::new(name)).to_value();
    let atom_shape = |names: &[&str]| {
        let mut values: Vec<_> = names.iter().map(|name| mv(name)).collect();
        values.sort();
        Shape::Atom(values.into())
    };
    let mut k1 = [Sym::new("a1"), Sym::new("a2"), Sym::new("a3")];
    k1.sort_unstable();
    let mut k2 = [Sym::new("b1"), Sym::new("b2")];
    k2.sort_unstable();
    let fg = FactorGroupSpec::new(&[&k1.iter().copied().map(atom).collect::<Vec<_>>(), &k2.iter().copied().map(atom).collect::<Vec<_>>()]);

    let s_a = atom_shape(&["a1", "a2", "a3"]);
    let s_b = atom_shape(&["b1", "b2"]);
    let mut s_a_nil_vals = vec![mv("a1"), mv("a2"), mv("a3"), mv("nil")];
    s_a_nil_vals.sort();
    let s_a_nil = Shape::Atom(s_a_nil_vals.into());

    let mut dom_a: Vec<Value> = k1.iter().copied().map(|s| atom(s).to_value()).collect();
    dom_a.sort();

    // 0: packed Record with branching field followed by packed Atom (tests PendingItem::PackedAtom)
    let fcn_a_to_a = Shape::Fcn {
        dom: dom_a.clone().into(),
        range: Box::new(s_a_nil.clone()),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let mut rec_fields = vec![(Sym::new("aa_fcn"), fcn_a_to_a.clone()), (Sym::new("zz_tail"), s_b.clone())];
    rec_fields.sort_by_key(|f| f.0);
    let rec_shape = Shape::Record(rec_fields.into());

    // 1: Fcn with word-aligned Record payload (Case A + bulk classes)
    let mut inner_fields = vec![(Sym::new("m"), Shape::Int { lo: 0, hi: 2 }), (Sym::new("p"), s_b.clone())];
    inner_fields.sort_by_key(|f| f.0);
    let fcn_words = Shape::Fcn {
        dom: dom_a.clone().into(),
        range: Box::new(Shape::Record(inner_fields.into())),
        witness: FcnWitness::Dynamic,
        key_variants: Arc::from([]),
    };

    // 2: Map keyed by DirectFactor(0) with packed Atom range
    let map_direct = Shape::Map { key: Box::new(s_a.clone()), range: Box::new(s_b.clone()), max_card: 3, witness: FcnWitness::Enumerated };

    // 3: Bitset over compound Tuple(Atom, Bool) (BitsetRank -> Case B)
    let pair_shape = Shape::Tuple(vec![s_a.clone(), Shape::Bool].into());
    let bitset_pair = Shape::Set { elem: Box::new(pair_shape), max_card: 4, witness: tlx_layout::SetWitness::Enumerated };

    // 4: SeqBits over K_1
    let seq_bits = Shape::Seq { elem: Box::new(s_a.clone()), max_len: 3 };

    // 5: Nested Ref inside Tuple(Bool, Ref)
    let store = tlx_layout::store::StoreRef::new(usize::MAX);
    let nested_ref = Shape::Tuple(vec![Shape::Bool, Shape::Ref(store.clone())].into());

    let layout = Layout::new(vec![rec_shape, fcn_words, map_direct, bitset_pair, seq_bits, nested_ref]);
    let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    let explicit = build_explicit_group(&fg, &layout);
    let sem = SemFp::of(&layout, None);

    let f_rec = |x: i64, p: &str| Value::record(vec![(Sym::new("m"), Value::Int(x)), (Sym::new("p"), mv(p))]);
    let states: Vec<Vec<Value>> = vec![
        vec![
            Value::record(vec![
                (
                    Sym::new("aa_fcn"),
                    Value::fcn_rcd_from_pairs(vec![(mv("a1"), mv("a2")), (mv("a2"), mv("nil")), (mv("a3"), mv("a1"))]).unwrap(),
                ),
                (Sym::new("zz_tail"), mv("b2")),
            ]),
            Value::fcn_rcd_from_pairs(vec![(mv("a1"), f_rec(1, "b2")), (mv("a2"), f_rec(0, "b1")), (mv("a3"), f_rec(0, "b1"))]).unwrap(),
            Value::fcn_rcd_from_pairs(vec![(mv("a2"), mv("b2")), (mv("a3"), mv("b1"))]).unwrap(),
            Value::set_from(vec![Value::tuple(vec![mv("a2"), Value::Bool(true)]), Value::tuple(vec![mv("a3"), Value::Bool(false)])])
                .unwrap(),
            Value::tuple(vec![mv("a3"), mv("a1")]),
            Value::tuple(vec![Value::Bool(true), Value::set_from(vec![mv("a3"), mv("b2")]).unwrap()]),
        ],
        // Tied bulk identical payloads + self-identity map
        vec![
            Value::record(vec![
                (
                    Sym::new("aa_fcn"),
                    Value::fcn_rcd_from_pairs(vec![(mv("a1"), mv("a1")), (mv("a2"), mv("a2")), (mv("a3"), mv("a3"))]).unwrap(),
                ),
                (Sym::new("zz_tail"), mv("b1")),
            ]),
            Value::fcn_rcd_from_pairs(vec![(mv("a1"), f_rec(0, "b2")), (mv("a2"), f_rec(0, "b2")), (mv("a3"), f_rec(0, "b2"))]).unwrap(),
            Value::fcn_rcd_from_pairs(vec![]).unwrap(),
            Value::set_from(vec![]).unwrap(),
            Value::tuple(vec![]),
            Value::tuple(vec![Value::Bool(false), Value::tuple(vec![mv("a2"), mv("b1")])]),
        ],
    ];

    for st in &states {
        let mut words = vec![0u64; layout.words];
        layout.encode_state(st, &mut words).unwrap();
        let got = orbit_fp_factorized(&fsym, &layout, &words, sem.as_ref());
        let want = orbit_fp_explicit(&explicit, &fsym.orbit_order, &layout, &words, sem.as_ref(), None).unwrap();
        assert_eq!(got, want, "factorized orbit_fp must equal exhaustive explicit orbit_fp");

        // Every group element must produce the identical orbit fingerprint.
        for p_plans in &explicit {
            let mut permuted = vec![0u64; layout.words];
            for (i, plan) in p_plans.iter().enumerate() {
                match layout.var_loc(i) {
                    tlx_layout::pack::FieldLoc::Words(o) => {
                        let r = o..o + layout.node(i).words();
                        plan.apply(&words[r.clone()], &mut permuted[r]);
                    }
                    tlx_layout::pack::FieldLoc::Bits(pos) => {
                        let mut tmp = [0u64];
                        plan.apply(&[pos.extract(&words)], &mut tmp);
                        pos.insert(&mut permuted, tmp[0]);
                    }
                }
            }
            let p_fp = orbit_fp_factorized(&fsym, &layout, &permuted, sem.as_ref());
            assert_eq!(p_fp, got, "orbit_fp must be invariant across the entire S_3 x S_2 orbit");
        }
    }
}

#[test]
fn wide_two_word_bitset_is_orbit_invariant() {
    let mut keys: Vec<Sym> = (0..6).map(|i| Sym::new(&format!("m{i}"))).collect();
    keys.sort_unstable();
    let fg = FactorGroupSpec::new(&[&model_atoms(&keys)]);
    let mut univ: Vec<Value> = (0..64).map(|i| Value::Str(Sym::new(&format!("f{i:02}")))).collect();
    univ.extend(keys.iter().copied().map(Value::ModelValue));
    univ.sort();
    let set_shape = Shape::Set { elem: Box::new(Shape::Atom(univ.into())), max_card: 8, witness: tlx_layout::SetWitness::Enumerated };
    let layout = Layout::new(vec![set_shape]);
    assert!(layout.words >= 2, "must exercise multi-word bitset");
    let plans = vec![FactorPlan::compile(&layout.vars[0], &fg).unwrap()];
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    assert!(fsym.wide_bitset[0]);

    let st = vec![Value::set_from(vec![
        Value::Str(Sym::new("f00")),
        Value::ModelValue(keys[1]),
        Value::ModelValue(keys[4]),
        Value::ModelValue(keys[5]),
    ])
    .unwrap()];
    let mut words = vec![0u64; layout.words];
    layout.encode_state(&st, &mut words).unwrap();
    let base_fp = orbit_fp_factorized(&fsym, &layout, &words, None);

    let mut img = fg.identity_img();
    let mut swapped = vec![0u64; layout.words];
    for k in 0..keys.len() - 1 {
        img[k] = (k + 1) as u16;
        img[k + 1] = k as u16;
        apply_factor_img(&fsym, &layout, &img, &words, &mut swapped);
        assert_eq!(orbit_fp_factorized(&fsym, &layout, &swapped, None), base_fp);
        img[k] = k as u16;
        img[k + 1] = (k + 1) as u16;
    }
}

#[test]
fn large_groups_above_720_compile_to_factorized_word_engine() {
    let src = r#"---- MODULE LargeFactor ----
EXTENDS Naturals, TLC
CONSTANTS P, Q, R
VARIABLES x, f
Sym == Permutations(P) \cup Permutations(Q) \cup Permutations(R)
V == <<x, f>>
VProj == <<f>>
Init == x \in P /\ f = [q \in Q |-> [r \in R |-> 0]]
Next == UNCHANGED <<x, f>>
===="#;
    let cfg_noview = "CONSTANTS P = {p1,p2,p3,p4} Q = {q1,q2,q3,q4} R = {r1,r2,r3}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n";
    let cfg_view = format!("{cfg_noview}VIEW V\n");
    let cfg_proj = format!("{cfg_noview}VIEW VProj\n");
    let p_shape = atom_shape(&["p1", "p2", "p3", "p4"]);
    let mut q_dom: Vec<Value> = ["q1", "q2", "q3", "q4"].iter().map(|s| mv(s)).collect();
    q_dom.sort();
    let mut r_dom: Vec<Value> = ["r1", "r2", "r3"].iter().map(|s| mv(s)).collect();
    r_dom.sort();
    let f_shape = Shape::Fcn {
        dom: q_dom.into(),
        range: Box::new(Shape::Fcn {
            dom: r_dom.into(),
            range: Box::new(Shape::Int { lo: 0, hi: 1 }),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        }),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let settings = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();

    let base_nv = Arc::new(load(src, cfg_noview));
    assert!(base_nv.symmetry_maps().is_empty(), "4!*4!*3! = 3456 > 720 must not materialize symmetry_maps");
    let model_nv = EncModel::new(base_nv, Arc::new(Layout::new(vec![p_shape.clone(), f_shape.clone()])), vec![], &settings);
    assert!(
        matches!(model_nv.fp, super::super::fingerprint::Fingerprint::Symmetry { engine: SymmetryEngine::Factorized(_), .. }),
        "expected factorized Symmetry engine for |G|=3456"
    );

    // Full-retention bijective tuple VIEW reduces to factorized Fingerprint::Symmetry.
    let base_v = Arc::new(load(src, &cfg_view));
    let view_def = crate::enc::speculate::view_def(&base_v).unwrap();
    let view_shape = Shape::Tuple(vec![p_shape.clone(), f_shape.clone()].into());
    let model_v =
        EncModel::new(base_v, Arc::new(Layout::new(vec![p_shape.clone(), f_shape.clone()])), vec![(view_def, view_shape)], &settings);
    assert!(
        matches!(model_v.fp, super::super::fingerprint::Fingerprint::Symmetry { engine: SymmetryEngine::Factorized(_), .. }),
        "expected bijective tuple VIEW to reduce to factorized Symmetry engine for |G|=3456"
    );

    // Genuinely projecting VIEW (omitting x) keeps factorized Fingerprint::SymView.
    let base_p = Arc::new(load(src, &cfg_proj));
    let model_p = EncModel::new(base_p, Arc::new(Layout::new(vec![p_shape, f_shape])), vec![], &settings);
    assert!(
        matches!(model_p.fp, super::super::fingerprint::Fingerprint::SymView { engine: SymmetryEngine::Factorized(_), .. }),
        "expected projecting VIEW to use factorized SymView engine for |G|=3456"
    );
}

#[test]
fn sym_view_dynamic_witness_ties_preserve_least_representative_inline_and_heap() {
    // Test both inline (`n = 3 <= INLINE_KEYS`) and heap (`n = 18 > INLINE_KEYS`)
    // bulk-class paths in `dfs_words` when payloads compare equal in TLC order
    // (and Orbit order) despite differing dynamic function-domain witness words.
    for n in [3usize, 18usize] {
        let mut k_a: Vec<Sym> = (1..=n).map(|i| Sym::new(&format!("a{i:02}"))).collect();
        k_a.sort_unstable();
        let mut k_b = vec![Sym::new("b1"), Sym::new("b2")];
        k_b.sort_unstable();
        let fg = FactorGroupSpec::new(&[&model_atoms(&k_a), &model_atoms(&k_b)]);

        let dom_a: Vec<Value> = k_a.iter().copied().map(Value::ModelValue).collect();
        let s_a = Shape::Atom(dom_a.clone().into());
        let s_b = atom_shape(&["b1", "b2"]);
        let inner_fcn = Shape::Fcn {
            dom: vec![Value::Int(1), Value::Int(2)].into(),
            range: Box::new(s_b.clone()),
            witness: FcnWitness::Dynamic,
            key_variants: Arc::from([]),
        };
        let x_shape = Shape::Fcn {
            dom: dom_a.clone().into(),
            range: Box::new(inner_fcn),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let y_shape = Shape::Seq { elem: Box::new(s_a), max_len: n };

        let layout = Layout::new(vec![x_shape, y_shape]);
        let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
        let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
        assert!(fsym.all_orbit_cmp_safe, "dynamic-witness Fcn + Seq must be orbit_cmp_safe");

        // Interval-witness vs enumerated-witness functions over 1..2 -> b2:
        // distinct raw witness words, semantically equal in TLC order.
        let f_interval = Value::fcn_from_pairs(vec![(Value::Int(1), mv("b2")), (Value::Int(2), mv("b2"))]).unwrap();
        let f_enum = Value::fcn_rcd_from_pairs(vec![(Value::Int(1), mv("b2")), (Value::Int(2), mv("b2"))]).unwrap();
        assert_eq!(f_interval, f_enum);

        let x_pairs: Vec<(Value, Value)> =
            dom_a.iter().enumerate().map(|(i, a)| (a.clone(), if i == 1 { f_enum.clone() } else { f_interval.clone() })).collect();
        let x_val = Value::fcn_rcd_from_pairs(x_pairs).unwrap();

        // 1) Already-least `y = <<a01, a02, ..., aN>>` must keep `y` untouched
        //    while minimizing `b2 -> b1` in `x`.
        let y_least = Value::tuple(dom_a.clone());
        let mut words = vec![0u64; layout.words];
        layout.encode_state(&[x_val.clone(), y_least.clone()], &mut words).unwrap();
        let mut best = Vec::new();
        let non_id = least_perm_words_factorized(&fsym, &[0, 1], &layout, &words, &mut best).expect("word-level SymView");
        assert!(non_id, "b2 must be mapped to b1");
        let dec = layout.decode_state(&best);
        assert_eq!(dec[1], y_least, "n={n}: bulk witness-tie grouping must not permute already-least y");

        // 2) Swapping positions 0 and 1 in `y` (moving the enumerated-witness
        //    entry across the tie) must still map back to `y_least`.
        let mut y_swapped_elems = dom_a.clone();
        y_swapped_elems.swap(0, 1);
        let y_swapped = Value::tuple(y_swapped_elems);
        layout.encode_state(&[x_val, y_swapped], &mut words).unwrap();
        let non_id2 = least_perm_words_factorized(&fsym, &[0, 1], &layout, &words, &mut best).expect("word-level SymView");
        assert!(non_id2);
        let dec2 = layout.decode_state(&best);
        assert_eq!(dec2[1], y_least, "n={n}: swapped y must canonicalize to the same least representative");
        assert_eq!(dec2, dec, "n={n}: both states in the orbit must select the identical least state");
    }
}

#[test]
fn orbit_fp_dyn_s8_is_generator_invariant_and_interns_zero_entries() {
    fn has_probe_sym(v: &Value, syms: &[Sym]) -> bool {
        match v {
            Value::ModelValue(m) => syms.contains(m),
            Value::Set(es) | Value::Tuple(es) => es.iter().any(|e| has_probe_sym(e, syms)),
            Value::Record(fs) => fs.iter().any(|(_, e)| has_probe_sym(e, syms)),
            Value::Fcn(ps, _) => ps.iter().any(|(k, e)| has_probe_sym(k, syms) || has_probe_sym(e, syms)),
            _ => false,
        }
    }
    let mut keys: Vec<Sym> = (1..=8).map(|i| Sym::new(&format!("dyn_probe_compile_s8_{i}"))).collect();
    keys.sort_unstable();
    let fg = FactorGroupSpec::new(&[&model_atoms(&keys)]);
    let layout = Layout::new(vec![Shape::Dyn]);
    let plans = vec![FactorPlan::compile(&Shape::Dyn, &fg).unwrap()];
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    assert!(fsym.has_dyn);
    let sem = SemFp::of(&layout, None);

    // Pre-intern the base tuple and its 7 adjacent-transposition generator
    // images BEFORE measuring probe-attributed entries in `dynval`.
    let base_tup = Value::tuple(keys.iter().copied().map(Value::ModelValue).collect());
    let mut base_words = vec![0u64; layout.words];
    layout.encode_state(&[base_tup], &mut base_words).unwrap();

    let mut gen_states: Vec<Vec<u64>> = Vec::new();
    let mut img = fg.identity_img();
    for k in 0..keys.len() - 1 {
        img.swap(k, k + 1);
        let mut buf = Vec::new();
        apply_factor_img(&fsym, &layout, &img, &base_words, &mut buf);
        gen_states.push(buf);
        img.swap(k, k + 1);
    }

    let probe_count =
        || -> usize { tlx_layout::dynval::snapshot().iter().flat_map(|s| s.iter()).filter(|v| has_probe_sym(v, &keys)).count() };
    let before = probe_count();
    assert_eq!(before, 8, "expected exactly base + 7 generator tuples before orbit_fp");
    let base_fp = orbit_fp_factorized(&fsym, &layout, &base_words, sem.as_ref());
    assert_eq!(probe_count(), before, "orbit_fp_factorized on Dyn S_8 must intern 0 probe entries (not 8! = 40,320)");
    for (k, swapped) in gen_states.iter().enumerate() {
        let fp = orbit_fp_factorized(&fsym, &layout, swapped, sem.as_ref());
        assert_eq!(fp, base_fp, "orbit_fp_factorized on Dyn S_8 must be invariant under generator swap ({k}, {})", k + 1);
    }
    assert_eq!(probe_count(), before, "all generator checks of orbit_fp_factorized on Dyn S_8 must intern 0 probe entries");
}

#[test]
fn uniform_dyn_fcn_keeps_single_unpinned_block_as_domain_grows() {
    // Verifies that `Fcn(K_a -> Dyn)` where all keys hold the same value
    // (or TLA+-equal values with distinct `intern_exact` handles) keeps the
    // entire `K_a` domain in ONE unpinned block instead of retaining `n!`
    // tied partitions — across both inline (`n = 10`) and heap (`n = 18`)
    // bulk-class paths.
    for n in [10usize, 18usize] {
        let mut k_a: Vec<Sym> = (1..=n).map(|i| Sym::new(&format!("ud_a{i:02}"))).collect();
        k_a.sort_unstable();
        let mut k_b = vec![Sym::new("ud_b1"), Sym::new("ud_b2")];
        k_b.sort_unstable();
        let fg = FactorGroupSpec::new(&[&model_atoms(&k_a), &model_atoms(&k_b)]);

        let dom_a: Vec<Value> = k_a.iter().copied().map(Value::ModelValue).collect();
        let fcn_dyn = Shape::Fcn {
            dom: dom_a.clone().into(),
            range: Box::new(Shape::Dyn),
            witness: FcnWitness::Enumerated,
            key_variants: Arc::from([]),
        };
        let layout = Layout::new(vec![fcn_dyn]);
        let plans = vec![FactorPlan::compile(&layout.vars[0], &fg).unwrap()];
        let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
        let sem = SemFp::of(&layout, None);

        // Mix identical handles and a semantically-equal `intern_exact`
        // handle (interval vs enumerated function over 1..2 -> ud_b2).
        let v_int =
            Value::fcn_from_pairs(vec![(Value::Int(1), Value::ModelValue(k_b[1])), (Value::Int(2), Value::ModelValue(k_b[1]))]).unwrap();
        let v_enum =
            Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::ModelValue(k_b[1])), (Value::Int(2), Value::ModelValue(k_b[1]))])
                .unwrap();
        assert_eq!(v_int, v_enum);

        let pairs: Vec<(Value, Value)> =
            dom_a.iter().enumerate().map(|(i, a)| (a.clone(), if i == 1 { v_enum.clone() } else { v_int.clone() })).collect();
        let f_val = Value::fcn_rcd_from_pairs(pairs).unwrap();
        let mut words = vec![0u64; layout.words];
        layout.encode_state(&[f_val], &mut words).unwrap();

        // Directly inspect `branch_single_word`: must return 1 partition
        // with `K_a` completely unpinned (`[0..n)`) rather than `n!` partitions.
        let mut scratch = FactorScratch::default();
        let mut part = Partition::default();
        part.reset(&fg);
        let mut canon = vec![0u64; layout.words];
        // SAFETY: valid encoded words from `layout.encode_state`.
        unsafe { fsym.plans[0].apply_orbit_unchecked(&fg, &fsym.id_img, &words, &mut canon) };
        let item = WorkItem {
            plan: &fsym.plans[0],
            node: layout.node(0),
            raw: &words,
            canon: &canon,
            wide_bitset: false,
            group_id: fsym.id,
            coset: None,
        };
        let RefineResult::One(win) = branch_single_word(&fg, part, item, WordOrder::Orbit, &mut scratch) else {
            panic!("n={n}: uniform Dyn payloads must collapse to 1 candidate, not n!");
        };
        assert_eq!(win.block_lo()[0], 0, "n={n}: domain block must start at 0");
        assert_eq!(win.block_hi()[0] as usize, n, "n={n}: entire domain must stay a single free block [0..n)");

        // Verify `orbit_fp_factorized` is invariant under swaps of both factors.
        let base_fp = orbit_fp_factorized(&fsym, &layout, &words, sem.as_ref());
        let mut img = fg.identity_img();
        let mut swapped = Vec::new();
        img.swap(0, 1);
        apply_factor_img(&fsym, &layout, &img, &words, &mut swapped);
        assert_eq!(orbit_fp_factorized(&fsym, &layout, &swapped, sem.as_ref()), base_fp);
        img.swap(0, 1);
        let boff = fg.factors[1].offset;
        img.swap(boff, boff + 1);
        apply_factor_img(&fsym, &layout, &img, &words, &mut swapped);
        assert_eq!(orbit_fp_factorized(&fsym, &layout, &swapped, sem.as_ref()), base_fp);
    }
}

pub(super) fn model_atoms(keys: &[Sym]) -> Vec<tlx_value::SymAtom> {
    keys.iter().copied().map(tlx_value::SymAtom::Model).collect()
}

#[test]
fn string_symmetry_least_words_agree_with_interpreter() {
    let src = tlx_testkit::module("StringOrbit", "VARIABLE x\nInit == x = TRUE\nNext == UNCHANGED x");
    for size in [2, 3] {
        let mut model = load(&src, "INIT Init\nNEXT Next\n");
        let symbols = ["t_a", "t_b", "t_c"].map(Sym::new);
        let atoms: Vec<_> = symbols[..size].iter().copied().map(SymAtom::Str).collect();
        model
            .apply_symmetry(atoms.windows(2).map(|w| HashMap::from([(w[0], w[1].to_value()), (w[1], w[0].to_value())])).collect())
            .unwrap();
        let shape = Shape::Atom(atoms.iter().map(|a| a.to_value()).collect());
        let pair = Shape::Tuple(vec![shape.clone(), Shape::Int { lo: 1, hi: 1 }].into());
        let set = Shape::Set { elem: Box::new(pair), max_card: size, witness: tlx_layout::SetWitness::Enumerated };
        let layout = Layout::new(vec![Shape::Tuple(vec![set, shape, Shape::Atom(vec![Value::ModelValue(symbols[0])].into())].into())]);
        let fg = FactorGroupSpec::new(&[&atoms]);
        let fsym = FactorSymmetry::new(fg.clone(), vec![FactorPlan::compile(&layout.vars[0], &fg).unwrap()], &layout);
        let explicit = build_explicit_group(&fg, &layout);
        let pairs = Value::set_from(atoms.iter().map(|a| Value::tuple(vec![a.to_value(), Value::Int(1)])).collect()).unwrap();
        let state_with = |a: SymAtom| vec![Value::tuple(vec![pairs.clone(), a.to_value(), Value::ModelValue(symbols[0])])];
        for atom in &atoms {
            let state = state_with(*atom);
            let expected = state_with(atoms[0]);
            assert_eq!(model.least_state_in_orbit(&state).unwrap().unwrap_or_else(|| state.clone()), expected);
            let mut words = vec![0; layout.words];
            layout.encode_state(&state, &mut words).unwrap();
            let mut best = Vec::new();
            let moved = least_perm_words_factorized(&fsym, &[0], &layout, &words, &mut best).unwrap();
            assert_eq!(layout.decode_state(if moved { &best } else { &words }), expected);
            let mut canonical = vec![0; layout.words];
            layout.encode_state(&expected, &mut canonical).unwrap();
            assert_eq!(orbit_fp_factorized(&fsym, &layout, &words, None), fp_words(&canonical));
            assert_eq!(orbit_fp_explicit(&explicit, &[0], &layout, &words, None, None).unwrap(), fp_words(&canonical));
        }
    }
}

#[test]
fn sorted_map_and_bool_atom_union_symmetry_words_agree_with_explicit() {
    let mut keys = ["s1", "s2", "s3"].map(Sym::new);
    keys.sort();
    let atoms = model_atoms(&keys);
    let fg = FactorGroupSpec::new(&[&atoms]);
    let s_atom = Shape::Atom(keys.iter().copied().map(Value::ModelValue).collect());
    // Key with Seq field -> SortedMap; second var with Union([Bool, Atom]) -> tests all_orbit_cmp_safe.
    let mut fields = vec![(Sym::new("src"), s_atom.clone()), (Sym::new("seq"), Shape::Seq { elem: Box::new(s_atom.clone()), max_len: 2 })];
    fields.sort_by_key(|f| f.0);
    let smap = Shape::Map {
        key: Box::new(Shape::Record(fields.into())),
        range: Box::new(Shape::Int { lo: 0, hi: 3 }),
        max_card: 4,
        witness: FcnWitness::Enumerated,
    };
    let bool_or_atom = Shape::Union(vec![Shape::Bool, s_atom.clone()].into());
    let layout = Layout::new(vec![smap, bool_or_atom]);
    let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    assert!(fsym.all_orbit_cmp_safe, "SortedMap + Union([Bool, Atom]) must be orbit_cmp_safe");
    let explicit = build_explicit_group(&fg, &layout);

    let mk_rec = |a: Sym, xs: &[Sym]| {
        Value::record(vec![
            (Sym::new("src"), Value::ModelValue(a)),
            (Sym::new("seq"), Value::tuple(xs.iter().copied().map(Value::ModelValue).collect())),
        ])
    };
    let m1 = Value::fcn_from_pairs(vec![(mk_rec(keys[2], &[keys[1]]), Value::Int(1)), (mk_rec(keys[0], &[]), Value::Int(2))]).unwrap();
    let m2 = Value::fcn_from_pairs(vec![(mk_rec(keys[1], &[keys[0]]), Value::Int(1)), (mk_rec(keys[2], &[]), Value::Int(2))]).unwrap();
    let state1 = vec![m1, Value::ModelValue(keys[2])];
    let state2 = vec![m2, Value::ModelValue(keys[1])];
    let mut w1 = vec![0u64; layout.words];
    let mut w2 = vec![0u64; layout.words];
    layout.encode_state(&state1, &mut w1).unwrap();
    layout.encode_state(&state2, &mut w2).unwrap();

    let fp1 = orbit_fp_factorized(&fsym, &layout, &w1, None);
    let fp2 = orbit_fp_factorized(&fsym, &layout, &w2, None);
    assert_eq!(fp1, fp2, "orbit-equivalent sorted map states must share fingerprint");
    assert_eq!(fp1, orbit_fp_explicit(&explicit, &fsym.orbit_order, &layout, &w1, None, None).unwrap());
    let mut best1 = Vec::new();
    let mut best2 = Vec::new();
    let mv1 = least_perm_words_factorized(&fsym, &[0, 1], &layout, &w1, &mut best1).unwrap();
    let mv2 = least_perm_words_factorized(&fsym, &[0, 1], &layout, &w2, &mut best2).unwrap();
    let canon1 = if mv1 { &best1[..] } else { &w1[..] };
    let canon2 = if mv2 { &best2[..] } else { &w2[..] };
    assert_eq!(canon1, canon2);
    // Also verify `least_perm_words_factorized` picks the exact TLC-order minimum
    // across all permutations of S_3 (including the Bool/Atom Union var).
    let expected = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]
        .into_iter()
        .map(|p| {
            let m =
                Value::fcn_from_pairs(vec![(mk_rec(keys[p[2]], &[keys[p[1]]]), Value::Int(1)), (mk_rec(keys[p[0]], &[]), Value::Int(2))])
                    .unwrap();
            vec![m, Value::ModelValue(keys[p[2]])]
        })
        .min_by(|a, b| a[0].cmp(&b[0]).then_with(|| a[1].cmp(&b[1])))
        .unwrap();
    assert_eq!(layout.decode_state(canon1), expected);
}

#[test]
fn sym_view_ref_and_tuple_ref_words_match_interp_without_store_growth() {
    let src = r#"---- MODULE RefSymViewUnit ----
EXTENDS Naturals, TLC
CONSTANT S
VARIABLES bag, pair, extra
Sym == Permutations(S)
Init == bag = {} /\ pair = <<FALSE, {}>> /\ extra = 0
Next == UNCHANGED <<bag, pair, extra>>
===="#;
    let cfg = "CONSTANT S = {rs1, rs2, rs3, rs4}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n";
    let base = load(src, cfg);
    let store = tlx_layout::store::StoreRef::new(usize::MAX);
    let mut keys = [Sym::new("rs1"), Sym::new("rs2"), Sym::new("rs3"), Sym::new("rs4")];
    keys.sort_unstable();
    let fg = FactorGroupSpec::new(&[&model_atoms(&keys)]);
    let layout = Layout::new(vec![
        Shape::Ref(store.clone()),
        Shape::Tuple(vec![Shape::Bool, Shape::Ref(store.clone())].into()),
        Shape::Int { lo: 0, hi: 5 },
    ]);
    let plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    assert!(fsym.all_orbit_cmp_safe_modulo_ref);
    assert!(!fsym.all_orbit_cmp_safe);

    let s = |i: usize| Value::ModelValue(keys[i]);
    let rec = |src: usize, dst: usize, tag: &str| {
        Value::record(vec![(Sym::new("dst"), s(dst)), (Sym::new("src"), s(src)), (Sym::new("tag"), Value::str(tag))])
    };
    let states = vec![
        // Distinct messages fixing a unique non-identity permutation; ties break on `pair`.
        vec![
            Value::fcn_rcd_from_pairs(vec![(rec(3, 1, "vote"), Value::Int(1)), (rec(2, 3, "append"), Value::Int(2))]).unwrap(),
            Value::tuple(vec![Value::TRUE, Value::set_from(vec![s(3), s(0)]).unwrap()]),
            Value::Int(1),
        ],
        // Bag with symmetric tie (2 <-> 3 interchangeable in `bag`, broken by `pair`'s Ref).
        vec![
            Value::set_from(vec![rec(3, 2, "ping"), rec(2, 3, "ping")]).unwrap(),
            Value::tuple(vec![Value::FALSE, Value::tuple(vec![s(3), s(1)])]),
            Value::Int(2),
        ],
        // Empty bag (unmoved Ref) + non-trivial Ref inside Tuple.
        vec![
            Value::set_from(vec![]).unwrap(),
            Value::tuple(vec![Value::TRUE, Value::fcn_rcd_from_pairs(vec![(s(2), s(3)), (s(3), s(1))]).unwrap()]),
            Value::Int(3),
        ],
    ];

    let order = base.var_order(layout.vars.len());
    let mut words = vec![0u64; layout.words];
    let mut img = Vec::new();
    for st in &states {
        layout.encode_state(st, &mut words).unwrap();
        let nodes_before = store.stats().nodes;
        let non_id = choose_least_factor_img(&fsym, order, &layout, &words, &mut img).expect("Ref SymView must stay on words");
        let nodes_after = store.stats().nodes;
        assert_eq!(nodes_before, nodes_after, "choose_least_factor_img must not allocate any new Store nodes during candidate selection");

        let want = base.least_state_in_orbit(st).unwrap().unwrap_or_else(|| st.clone());
        let got: Vec<Value> = if non_id {
            st.iter().map(|v| tlx_value::ops::permute(v, &|a| fg.map_atom(a, &img).cloned()).unwrap()).collect()
        } else {
            st.clone()
        };
        assert_eq!(got, want, "word-level Ref SymView representative must match interpreter");
    }

    // Incomparable Ref payload (typed model value mixed with string in set) must
    // safely return `None` so caller delegates to interpreter's fallible walk.
    let bad_state = vec![
        Value::set_from(vec![Value::tuple(vec![s(2), Value::ModelValue(Sym::new("t_A"))]), Value::tuple(vec![s(3), Value::str("x")])])
            .unwrap(),
        Value::tuple(vec![Value::FALSE, Value::set_from(vec![]).unwrap()]),
        Value::Int(0),
    ];
    layout.encode_state(&bad_state, &mut words).unwrap();
    let nodes_before = store.stats().nodes;
    assert!(choose_least_factor_img(&fsym, order, &layout, &words, &mut img).is_none());
    assert_eq!(store.stats().nodes, nodes_before, "failed Ref orbit safety check must not allocate Store nodes");
}

#[test]
fn bijective_tuple_view_detection_cases() {
    let src = r#"---- MODULE BijViewCases ----
EXTENDS Naturals, TLC
CONSTANT S
VARIABLES x, y
Sym == Permutations(S)
vars == <<x, y>>
VFlat == <<x, y>>
VNested == <<vars>>
VDup == <<x, <<y, x>>>>
VProj == <<x>>
VExpr == <<x, y = x>>
Init == x \in S /\ y \in S
Next == UNCHANGED <<x, y>>
===="#;
    let base_cfg = "CONSTANT S = {b1, b2}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n";
    for (view, expect) in [
        (None, false),
        (Some("VFlat"), true),
        (Some("VNested"), true),
        (Some("VDup"), true),
        (Some("VProj"), false),
        (Some("VExpr"), false),
    ] {
        let cfg = match view {
            Some(v) => format!("{base_cfg}VIEW {v}\n"),
            None => base_cfg.to_string(),
        };
        let model = load(src, &cfg);
        assert_eq!(super::super::view::is_bijective_tuple(&model), expect, "VIEW={view:?}");
    }
}

#[test]
fn explicit_incomparable_ref_and_mixed_untyped_symmetry_report_tlc_errors() {
    let settings = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    let opts = tlx_runtime::Options { workers: 1, check_deadlock: false, ..Default::default() };

    // 1. Explicit cyclic symmetry + projecting VIEW + Shape::Ref with incomparable Fcn keys.
    let src_key = r#"---- MODULE ExplicitIncompKeyUnit ----
EXTENDS TLC
CONSTANTS p1, p2, p3, t_A
VARIABLES f, step
Procs == {p1, p2, p3}
SymCyclic == {
    [p \in Procs |-> p],
    (p1 :> p2 @@ p2 :> p3 @@ p3 :> p1),
    (p1 :> p3 @@ p2 :> p1 @@ p3 :> p2)
}
View == <<f>>
Init == f = ((<<p1, t_A>> :> TRUE) @@ (<<p2, "x">> :> TRUE)) /\ step = 0
Next == UNCHANGED <<f, step>>
===="#;
    let cfg_key =
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 t_A = t_A\nINIT Init\nNEXT Next\nVIEW View\nSYMMETRY SymCyclic\nCHECK_DEADLOCK FALSE\n";
    let base_key = Arc::new(load(src_key, cfg_key));
    assert!(matches!(tlx_runtime::explore(&*base_key, &opts).outcome, tlx_runtime::Outcome::Error(_)));
    let store = tlx_layout::store::StoreRef::new(usize::MAX);
    let model_key = EncModel::new(base_key, Arc::new(Layout::new(vec![Shape::Ref(store), Shape::Int { lo: 0, hi: 1 }])), vec![], &settings);
    assert!(matches!(model_key.fp, super::super::fingerprint::Fingerprint::SymView { engine: SymmetryEngine::Explicit(_), .. }));
    assert!(
        matches!(tlx_runtime::explore(&model_key, &opts).outcome, tlx_runtime::Outcome::Error(_)),
        "explicit SymView with incomparable Ref Fcn keys must preserve TLC error"
    );

    // 2. Non-kind-preserving Permutations({t_1, m}) + bijective VIEW on both Shape::Ref and Shape::Dyn.
    let src_mix = r#"---- MODULE MixedUntypedSymUnit ----
EXTENDS TLC
CONSTANTS t_1, m
VARIABLE s
Sym == Permutations({t_1, m})
View == <<s>>
Init == s = {m, "a"}
Next == UNCHANGED s
===="#;
    let cfg_mix = "CONSTANTS t_1 = t_1 m = m\nINIT Init\nNEXT Next\nVIEW View\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let base_mix = Arc::new(load(src_mix, cfg_mix));
    assert!(matches!(tlx_runtime::explore(&*base_mix, &opts).outcome, tlx_runtime::Outcome::Error(_)));
    let store_mix = tlx_layout::store::StoreRef::new(usize::MAX);
    for (label, shape) in [("Ref", Shape::Ref(store_mix)), ("Dyn", Shape::Dyn)] {
        let model_mix = EncModel::new(base_mix.clone(), Arc::new(Layout::new(vec![shape])), vec![], &settings);
        assert!(
            matches!(
                model_mix.fp,
                super::super::fingerprint::Fingerprint::Symmetry { engine: SymmetryEngine::Explicit(_), check_tlc_errors: true, .. }
            ),
            "{label}: expected explicit bijective Symmetry with check_tlc_errors=true"
        );
        assert!(
            matches!(tlx_runtime::explore(&model_mix, &opts).outcome, tlx_runtime::Outcome::Error(_)),
            "{label}: mixed typed/untyped symmetry must preserve TLC error"
        );
    }
}

#[test]
fn factorized_int_key_tuple_large_group_matches_explicit() {
    // Exercise both record field orders deterministically (fresh unique Syms so
    // `owner < seq` and `seq < owner` do not depend on global intern order).
    for (owner_first, owner_name, seq_name) in
        [(true, "sym_test_int_key_owner_a", "sym_test_int_key_seq_b"), (false, "sym_test_int_key_owner_d", "sym_test_int_key_seq_c")]
    {
        let (k_owner, k_seq) = if owner_first {
            (Sym::new(owner_name), Sym::new(seq_name))
        } else {
            let s = Sym::new(seq_name);
            let o = Sym::new(owner_name);
            (o, s)
        };
        assert_eq!(k_owner < k_seq, owner_first);
        run_factorized_int_key_tuple_large_group_case(k_owner, k_seq);
    }
}

fn run_factorized_int_key_tuple_large_group_case(k_owner: Sym, k_seq: Sym) {
    use tlx_value::ScalarsetLayout;

    // N = 6 => |S_6| = 720 > 256, bypassing SmallOrbitTable and exercising
    // FactorSymmetry refinement, branching, and complete-candidate minimization
    // on IntKey-domain Shape::Tuple encodings (both SlotLayout::Bits and Words).
    let keys: Vec<SymAtom> = (1..=6).map(SymAtom::Int).collect();
    let fg = FactorGroupSpec::new(&[&keys]);

    let int_phase = Shape::Int { lo: 0, hi: 2 };
    let int_proc = Shape::Int { lo: 1, hi: 6 };
    let mut rec_fields = vec![(k_owner, int_proc.clone()), (k_seq, Shape::Seq { elem: Box::new(int_proc.clone()), max_len: 2 })];
    rec_fields.sort_by_key(|f| f.0);
    let word_rec = Shape::Record(rec_fields.into());

    // Var 0: packed SlotLayout::Bits tuple with identity range (plain ints)
    let tup_bits_plain = Shape::Tuple(vec![int_phase; 6].into());
    // Var 1: packed SlotLayout::Bits tuple with non-identity IntKey range
    let tup_bits_intkey = Shape::Tuple(vec![int_proc; 6].into());
    // Var 2: SlotLayout::Words tuple with non-identity Record range
    let tup_words_rec = Shape::Tuple(vec![word_rec; 6].into());

    let l0 = ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) };
    let l1 = ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::IntKey) };
    let l2 = ScalarsetLayout::Func {
        dom: Box::new(ScalarsetLayout::IntKey),
        range: Box::new(
            ScalarsetLayout::Record(Box::new([
                (k_owner, ScalarsetLayout::IntKey),
                (k_seq, ScalarsetLayout::Seq(Box::new(ScalarsetLayout::IntKey))),
            ]))
            .normalize(),
        ),
    };
    let var_layouts = [l0, l1, l2];

    let layout = Layout::new(vec![tup_bits_plain, tup_bits_intkey, tup_words_rec]);
    assert!(layout.node(0).range_node().is_some(), "homogeneous Tuple must expose range_node");
    assert!(layout.node(1).range_node().is_some());
    assert!(layout.node(2).range_node().is_some());
    assert!(
        tlx_layout::LayoutNode::new(&Shape::Tuple(vec![Shape::Bool, Shape::Int { lo: 0, hi: 1 }].into())).range_node().is_none(),
        "heterogeneous Tuple must not expose range_node"
    );
    assert!(tlx_layout::LayoutNode::new(&Shape::Tuple(vec![].into())).range_node().is_none(), "empty Tuple must not expose range_node");

    let plans: Vec<FactorPlan> =
        layout.vars.iter().zip(var_layouts.iter()).map(|(s, l)| FactorPlan::compile_with_layout(s, &fg, l).unwrap()).collect();
    let fsym = FactorSymmetry::new(fg.clone(), plans, &layout);
    assert!(fsym.small_table.is_none(), "S_6 (720 > 256) must bypass SmallOrbitTable");

    let sem = SemFp::of(&layout, None);
    let imgs = all_factor_imgs(&fg);
    assert_eq!(imgs.len(), 720);
    let id = fg.identity_img();
    let explicit: Vec<Vec<PermPlan>> = imgs
        .iter()
        .filter(|img| *img != &id)
        .map(|img| {
            let fg_c = fg.clone();
            let img_c = img.clone();
            let perm: AtomPerm = Arc::new(move |v: &Value| {
                SymAtom::from_any_value(v).and_then(|a| fg_c.map_atom(a, &img_c)).cloned().unwrap_or_else(|| v.clone())
            });
            layout.vars.iter().zip(var_layouts.iter()).map(|(s, l)| PermPlan::compile_with_layout(s, &perm, l).unwrap()).collect()
        })
        .collect();

    let mk_rec = |owner: i64, seq: &[i64]| {
        Value::record(vec![(k_owner, Value::Int(owner)), (k_seq, Value::tuple(seq.iter().map(|&x| Value::Int(x)).collect()))])
    };
    let mk_ints = |xs: &[i64]| Value::tuple(xs.iter().map(|&x| Value::Int(x)).collect());

    let states: Vec<Vec<Value>> = vec![
        // Ties on var 0 (three 0s, three 1s) and var 1 (two 3-cycles), broken in var 2
        // (exercises refine_keyed_slots, branch_single_word, and minimize_complete_candidates).
        vec![
            mk_ints(&[1, 0, 1, 0, 1, 0]),
            mk_ints(&[3, 4, 5, 6, 1, 2]),
            Value::tuple(vec![
                mk_rec(5, &[1, 2]),
                mk_rec(2, &[6]),
                mk_rec(1, &[]),
                mk_rec(6, &[4, 2]),
                mk_rec(3, &[5]),
                mk_rec(4, &[2, 6]),
            ]),
        ],
        // Uniform var 0 + involutions on var 1 + symmetric ties on var 2.
        vec![
            mk_ints(&[2, 2, 2, 2, 2, 2]),
            mk_ints(&[2, 1, 4, 3, 6, 5]),
            Value::tuple(vec![mk_rec(1, &[2]), mk_rec(2, &[1]), mk_rec(3, &[4]), mk_rec(4, &[3]), mk_rec(5, &[6]), mk_rec(6, &[5])]),
        ],
        // Identity-like var 1 with all-distinct var 2 payloads.
        vec![
            mk_ints(&[0, 1, 2, 0, 1, 2]),
            mk_ints(&[1, 2, 3, 4, 5, 6]),
            Value::tuple(vec![
                mk_rec(4, &[1]),
                mk_rec(5, &[2, 3]),
                mk_rec(6, &[]),
                mk_rec(1, &[4, 5]),
                mk_rec(2, &[6]),
                mk_rec(3, &[1, 6]),
            ]),
        ],
        // Self-referential invariant-prefix tie inside one block: keys 1,2 have
        // `len = 1` pointing to key 3 (`len = 2`), so minimizing slot 0 pins
        // key 3 to slot 1 ahead of the other `len = 1` key (proves prefix
        // pre-split must not split tied unpinned minimal classes).
        vec![
            mk_ints(&[0, 0, 0, 1, 1, 1]),
            mk_ints(&[1, 2, 3, 4, 5, 6]),
            Value::tuple(vec![mk_rec(1, &[3]), mk_rec(2, &[3]), mk_rec(3, &[1, 2]), mk_rec(4, &[6]), mk_rec(5, &[6]), mk_rec(6, &[4, 5])]),
        ],
    ];

    let sample_perms = [vec![1, 0, 2, 3, 4, 5], vec![5, 4, 3, 2, 1, 0], vec![2, 5, 0, 4, 1, 3], vec![3, 1, 4, 5, 0, 2]];

    for (idx, st) in states.iter().enumerate() {
        let mut words = vec![0u64; layout.words];
        layout.encode_state(st, &mut words).unwrap();
        let got_fp = orbit_fp_factorized(&fsym, &layout, &words, sem.as_ref());
        let want_fp = orbit_fp_explicit(&explicit, &fsym.orbit_order, &layout, &words, sem.as_ref(), None).unwrap();
        assert_eq!(got_fp, want_fp, "state {idx}: factorized orbit_fp must match explicit S_6 enumeration");

        let mut best_buf = Vec::new();
        let moved = least_perm_words_factorized(&fsym, &[0, 1, 2], &layout, &words, &mut best_buf).expect("word-level least perm");
        let got_min_state = layout.decode_state(if moved { &best_buf } else { &words });
        let mut want_min_state = st.clone();
        let mut cand = vec![0u64; layout.words];
        for img in &imgs {
            apply_factor_img(&fsym, &layout, img, &words, &mut cand);
            let cand_state = layout.decode_state(&cand);
            let ord = cand_state
                .iter()
                .zip(want_min_state.iter())
                .find_map(|(a, b)| match tlx_value::order::cmp_tlc(a, b).unwrap() {
                    std::cmp::Ordering::Equal => None,
                    o => Some(o),
                })
                .unwrap_or(std::cmp::Ordering::Equal);
            if ord == std::cmp::Ordering::Less {
                want_min_state = cand_state;
            }
        }
        assert_eq!(got_min_state, want_min_state, "state {idx}: least_perm_words_factorized must match exhaustive S_6 TLC minimum");

        for img in &sample_perms {
            let mut permuted = vec![0u64; layout.words];
            apply_factor_img(&fsym, &layout, img, &words, &mut permuted);
            assert_eq!(
                orbit_fp_factorized(&fsym, &layout, &permuted, sem.as_ref()),
                got_fp,
                "state {idx}: orbit_fp must be invariant under S_6 permutation {img:?}"
            );
            let mut p_buf = Vec::new();
            let p_moved = least_perm_words_factorized(&fsym, &[0, 1, 2], &layout, &permuted, &mut p_buf).expect("word-level least perm");
            let p_min_state = layout.decode_state(if p_moved { &p_buf } else { &permuted });
            assert_eq!(p_min_state, got_min_state, "state {idx}: canonical image must be invariant under S_6 permutation {img:?}");
        }
    }
}

/// Regression for explicit cyclic symmetry on a composite `Record` containing
/// an inline owner atom alongside a nested `Shape::Ref` history field under
/// value-store pressure: when interning a permuted `hist` image fails due to a
/// tight store budget, the pressure fallback must digest the permuted nested
/// `Ref` handle directly (rather than leaving `hist` unpermuted while permuting
/// `owner`), matching the pressure-free fingerprint exactly and keeping
/// distinct orbits separate.
#[test]
fn explicit_cyclic_nested_ref_record_matches_pressure_free_fp_under_store_full() {
    use super::super::fingerprint::Fingerprint;
    use super::super::EncModel;
    use crate::settings::Settings;
    use std::sync::Arc;
    use tlx_layout::store::StoreRef;
    use tlx_layout::Layout;
    use tlx_testkit::spec::load;

    let src = r#"---- MODULE CyclicNestedRef ----
EXTENDS TLC, Sequences
CONSTANTS p1, p2, p3
VARIABLE r
Procs == {p1, p2, p3}
SymCyclic == {
    [p \in Procs |-> p],
    (p1 :> p2 @@ p2 :> p3 @@ p3 :> p1),
    (p1 :> p3 @@ p2 :> p1 @@ p3 :> p2)
}
Init == r = [owner |-> p1, hist |-> <<p1, p2>>]
Next == UNCHANGED r
===="#;
    let cfg = "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nINIT Init\nNEXT Next\nSYMMETRY SymCyclic\nCHECK_DEADLOCK FALSE\n";
    let base = Arc::new(load(src, cfg));
    let settings = Settings { no_native: true, paranoid: false, ..Settings::global().clone() };

    let mut procs = vec![Value::model_value("p1"), Value::model_value("p2"), Value::model_value("p3")];
    procs.sort();
    let k_hist = Sym::new("hist");
    let k_owner = Sym::new("owner");
    let make_record_shape = |store: StoreRef| {
        let mut fs = vec![(k_owner, Shape::Atom(procs.clone().into())), (k_hist, Shape::Ref(store))];
        fs.sort_by_key(|f| f.0);
        Shape::Record(fs.into())
    };
    let make_state = |owner: &str, h0: &str, h1: &str| {
        vec![Value::record(vec![
            (k_owner, Value::model_value(owner)),
            (k_hist, Value::tuple(vec![Value::model_value(h0), Value::model_value(h1)])),
        ])]
    };

    // 1. Pressure-free oracle with unlimited store budget.
    let roomy_store = StoreRef::new(usize::MAX);
    let roomy_layout = Arc::new(Layout::new(vec![make_record_shape(roomy_store.clone())]));
    let roomy_model = EncModel::new(base.clone(), roomy_layout.clone(), vec![], &settings);
    assert!(matches!(roomy_model.fp, Fingerprint::Symmetry { engine: SymmetryEngine::Explicit(_), .. }));

    let s0 = make_state("p1", "p1", "p2");
    let s1 = make_state("p2", "p2", "p3");
    let s2 = make_state("p3", "p3", "p1");
    let mixed = make_state("p2", "p1", "p2"); // distinct orbit (what partial permutation would fabricate)

    let fp_of = |model: &EncModel, vals: &[Value]| -> u64 {
        let mut w = vec![0u64; model.layout.words];
        model.layout.encode_state(vals, &mut w).expect("encode state");
        model.words_fp(&w, 0).expect("fingerprint")
    };
    let want_orbit_fp = fp_of(&roomy_model, &s0);
    assert_eq!(fp_of(&roomy_model, &s1), want_orbit_fp);
    assert_eq!(fp_of(&roomy_model, &s2), want_orbit_fp);
    let want_mixed_fp = fp_of(&roomy_model, &mixed);
    assert_ne!(want_orbit_fp, want_mixed_fp, "distinct orbits must not collide");

    // 2. Measure the exact bytes of `EncModel::new`'s pinned Init constants
    //    plus one extra tuple node, then choose a tight budget that fits the
    //    encoded state with `< 1` node of headroom (below the 75% soft-GC
    //    watermark on entry when `base_bytes` is small, so the first call hits
    //    `StoreError::Full` mid-orbit and triggers `Store::with_full_hit`, and the
    //    second call enters `store_pressure() == true` directly!).
    let probe_store = StoreRef::new(usize::MAX);
    let probe_layout = Arc::new(Layout::new(vec![make_record_shape(probe_store.clone())]));
    let _probe_model = EncModel::new(base.clone(), probe_layout, vec![], &settings);
    let base_bytes = probe_store.stats().node_bytes as usize;
    probe_store.freeze(&Value::tuple(vec![Value::model_value("p2"), Value::model_value("p3")])).unwrap();
    let one_extra_node_bytes = probe_store.stats().node_bytes as usize - base_bytes;
    assert!(one_extra_node_bytes > 1);

    for (label, state, expected_fp) in
        [("s0", &s0, want_orbit_fp), ("s1", &s1, want_orbit_fp), ("s2", &s2, want_orbit_fp), ("mixed", &mixed, want_mixed_fp)]
    {
        // Room for the encoded state plus `one_extra_node_bytes - 1` bytes:
        // encoding `state` succeeds, but interning ANY new permuted tuple node
        // fails with `StoreError::Full`.
        let encoded_bytes = if matches!(label, "s0" | "mixed") { base_bytes } else { base_bytes + one_extra_node_bytes };
        let budget = encoded_bytes + one_extra_node_bytes - 1;
        let tight_store = StoreRef::new(budget);
        let _gc_guard = tight_store.0.enter_gc_scope();
        let tight_layout = Arc::new(Layout::new(vec![make_record_shape(tight_store.clone())]));
        let tight_model = EncModel::new(base.clone(), tight_layout.clone(), vec![], &settings);
        let mut w = vec![0u64; tight_layout.words];
        tight_layout.encode_state(state, &mut w).expect("initial state fits tight budget");
        let nodes_before = tight_store.stats().nodes;
        // First call: hits `StoreError::Full` on permuted `hist` and retries via `symmetry_fp_values`.
        let got_fp_1 = tight_model.words_fp(&w, 0).expect("first pressure fallback must succeed");
        assert_eq!(got_fp_1, expected_fp, "{label}: mid-orbit store-full fallback must match pressure-free fingerprint");
        assert_eq!(tight_store.stats().nodes, nodes_before, "{label}: tight store must not intern permuted images");
        // Second call: enters `store_pressure() == true` directly.
        let got_fp_2 = tight_model.words_fp(&w, 0).expect("direct store-pressure path must succeed");
        assert_eq!(got_fp_2, expected_fp, "{label}: direct store-pressure path must match pressure-free fingerprint");
        assert_eq!(tight_store.stats().nodes, nodes_before, "{label}: direct pressure path must not intern permuted images");
    }
}

#[test]
fn cmp_invariant_prefix_is_strictly_permutation_invariant_and_sound() {
    use super::order::cmp_invariant_prefix;
    use tlx_layout::permute::{FactorGroupSpec, FactorPlan};
    use tlx_layout::{Layout, Shape};
    use tlx_value::{Sym, SymAtom, Value};

    // Mix fixed atoms below, between, and above moved factor `{h1, h2, h3}` to
    // test both `direct_range` (contiguous) and non-contiguous `inv_class`.
    let mv = Value::model_value;
    let mut contig_u = vec![mv("a0"), mv("h1"), mv("h2"), mv("h3"), mv("z0")];
    contig_u.sort();
    let mut split_u = vec![mv("a0"), mv("h1"), mv("h2"), mv("h2_mid"), mv("h3"), mv("z0")];
    split_u.sort();

    let (kf1, kf2, kf3) = (Sym::new("inv_f1"), Sym::new("inv_f2"), Sym::new("inv_f3"));
    let mut rec_fs = vec![(kf1, Shape::Atom(contig_u.into())), (kf2, Shape::Atom(split_u.into())), (kf3, Shape::Int { lo: 0, hi: 3 })];
    rec_fs.sort_by_key(|f| f.0);
    let s_union = Shape::Union(vec![Shape::Atom(vec![mv("none")].into()), Shape::Record(rec_fs.into())].into());

    let h_keys: Vec<SymAtom> = ["h1", "h2", "h3"].into_iter().map(|s| SymAtom::from_value(&mv(s)).unwrap()).collect();
    let fg = FactorGroupSpec::new(&[&h_keys]);
    let plan = FactorPlan::compile(&s_union, &fg).expect("compile FactorPlan");
    let lay = Layout::new(vec![s_union]);

    let samples = [
        mv("none"),
        Value::record(vec![(kf1, mv("a0")), (kf2, mv("a0")), (kf3, Value::Int(0))]),
        Value::record(vec![(kf1, mv("a0")), (kf2, mv("h1")), (kf3, Value::Int(2))]),
        Value::record(vec![(kf1, mv("a0")), (kf2, mv("h2_mid")), (kf3, Value::Int(1))]),
        Value::record(vec![(kf1, mv("a0")), (kf2, mv("z0")), (kf3, Value::Int(0))]),
        Value::record(vec![(kf1, mv("h1")), (kf2, mv("a0")), (kf3, Value::Int(3))]),
        Value::record(vec![(kf1, mv("h3")), (kf2, mv("z0")), (kf3, Value::Int(0))]),
        Value::record(vec![(kf1, mv("z0")), (kf2, mv("h2")), (kf3, Value::Int(1))]),
    ];
    let encoded: Vec<Vec<u64>> = samples
        .iter()
        .map(|v| {
            let mut w = vec![0u64; lay.words];
            lay.encode_state(std::slice::from_ref(v), &mut w).unwrap();
            w
        })
        .collect();
    let perms = [[0u16, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let mut pa = vec![0u64; lay.words];
    let mut pb = vec![0u64; lay.words];

    for a in &encoded {
        for b in &encoded {
            let base_cmp = cmp_invariant_prefix(&plan, a, b);
            for img in &perms {
                plan.apply(&fg, img, a, &mut pa);
                plan.apply(&fg, img, b, &mut pb);
                assert_eq!(cmp_invariant_prefix(&plan, &pa, &pb), base_cmp, "cmp_invariant_prefix must be strictly permutation-invariant");
                if let Some(ord) = base_cmp {
                    if ord != std::cmp::Ordering::Equal {
                        assert_eq!(pa.cmp(&pb), ord, "Some(Less|Greater) must hold under every permutation");
                    }
                }
            }
        }
    }
}

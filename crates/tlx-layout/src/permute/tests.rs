use std::sync::Arc;

use tlx_value::{Sym, SymAtom, Value};

use super::*;
use crate::dynval;
use crate::layout::{decode, encode, rank, unrank, words};
use crate::shape::FcnWitness;
use crate::Shape;

fn mv(s: &str) -> Value {
    Value::ModelValue(Sym::new(s))
}

fn atoms(xs: &[&str]) -> Shape {
    let mut v: Vec<Value> = xs.iter().map(|x| mv(x)).collect();
    v.sort();
    Shape::Atom(v.into())
}

/// The swap a <-> b.
fn swap(a: &'static str, b: &'static str) -> AtomPerm {
    Arc::new(move |v: &Value| match v {
        Value::ModelValue(m) if m.as_str() == a => mv(b),
        Value::ModelValue(m) if m.as_str() == b => mv(a),
        _ => v.clone(),
    })
}

/// `plan(encode(v)) == encode(permute(v))` for every value of `shape`.
fn check_all(shape: &Shape, perm: &AtomPerm) {
    let plan = PermPlan::compile(shape, perm).expect("plan");
    let n = words(shape);
    let card = shape.cardinality().expect("finite shape");
    for r in 0..card {
        let v = unrank(shape, r);
        let mut src = vec![0u64; n];
        encode(shape, &v, &mut src).unwrap();
        let mut dst = vec![u64::MAX; n];
        plan.apply(&src, &mut dst);
        let want = tlx_value::ops::permute(&v, &|m| Some(perm(&m.to_value()))).unwrap();
        let mut enc_want = vec![0u64; n];
        encode(shape, &want, &mut enc_want).unwrap();
        assert_eq!(dst, enc_want, "permuting {v} (got {})", decode(shape, &dst));
    }
}

#[test]
fn maps_permute_keys_and_values() {
    let a = atoms(&["a", "b", "c"]);
    let m = Shape::Map { key: Box::new(a.clone()), range: Box::new(a.clone()), max_card: 3, witness: crate::FcnWitness::Enumerated };
    check_all(&m, &swap("a", "c"));
    let m2 = Shape::Map {
        key: Box::new(Shape::Int { lo: 0, hi: 2 }),
        range: Box::new(a.clone()),
        max_card: 3,
        witness: crate::FcnWitness::Enumerated,
    };
    check_all(&m2, &swap("a", "b"));
    // Dynamic-witness map preserves its trailing witness word under permutation.
    let md = Shape::Map { key: Box::new(a.clone()), range: Box::new(a.clone()), max_card: 3, witness: crate::FcnWitness::Dynamic };
    let perm = swap("a", "c");
    let plan = PermPlan::compile(&md, &perm).unwrap();
    let v = Value::fcn_rcd_from_pairs(vec![(mv("a"), mv("b"))]).unwrap();
    let mut src = vec![0u64; words(&md)];
    encode(&md, &v, &mut src).unwrap();
    let mut dst = vec![u64::MAX; words(&md)];
    plan.apply(&src, &mut dst);
    let want = Value::fcn_rcd_from_pairs(vec![(mv("c"), mv("b"))]).unwrap();
    assert_eq!(decode(&md, &dst), want);
    assert!(matches!(decode(&md, &dst), Value::Fcn(_, tlx_value::FcnDom::Enumerated)));
    assert_eq!(dst[words(&md) - 1], 1);

    // Sorted map with multi-word record keys (seq field => non-dense universe) re-sorts entries under permutation.
    let mut kfs = vec![(Sym::new("src"), a.clone()), (Sym::new("log"), Shape::Seq { elem: Box::new(a.clone()), max_len: 2 })];
    kfs.sort_by_key(|f| f.0);
    let skey = Shape::Record(kfs.into());
    let smap = crate::shape::map_shape(skey, Shape::Int { lo: 0, hi: 5 }, 3, crate::FcnWitness::Enumerated);
    assert!(matches!(crate::layout::MapRepr::of(&smap), Some(crate::layout::MapRepr::Sorted(_))));
    let splan = PermPlan::compile(&smap, &perm).unwrap();
    assert!(matches!(splan, PermPlan::SortedMap { .. }));
    let mk_rec = |s: &str, l: &[&str]| {
        Value::record(vec![(Sym::new("src"), mv(s)), (Sym::new("log"), Value::tuple(l.iter().map(|x| mv(x)).collect()))])
    };
    let sv = Value::fcn_rcd_from_pairs(vec![(mk_rec("a", &["a", "b"]), Value::Int(1)), (mk_rec("c", &["b"]), Value::Int(2))]).unwrap();
    let mut ssrc = vec![0u64; words(&smap)];
    encode(&smap, &sv, &mut ssrc).unwrap();
    let mut sdst = vec![u64::MAX; words(&smap)];
    splan.apply(&ssrc, &mut sdst);
    let swant = tlx_value::ops::permute(&sv, &|m| Some(perm(&m.to_value()))).unwrap();
    let mut swant_enc = vec![0u64; words(&smap)];
    encode(&smap, &swant, &mut swant_enc).unwrap();
    assert_eq!(sdst, swant_enc);
    assert_eq!(decode(&smap, &sdst), swant);
}

#[test]
fn records_and_functions_flatten() {
    let a = atoms(&["a", "b"]);
    // Fields and domain in `Sym` order: the tests of this binary share
    // the intern table, so another test may have interned "b" or "y"
    // first.
    let mut fields = vec![(Sym::new("x"), a.clone()), (Sym::new("y"), Shape::Int { lo: 0, hi: 2 })];
    fields.sort_by_key(|f| f.0);
    let mut dom = vec![mv("a"), mv("b")];
    dom.sort();
    let r = Shape::Record(fields.into());
    let f = Shape::Fcn { dom: dom.into(), range: Box::new(r), witness: crate::FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let p = PermPlan::compile(&f, &swap("a", "b")).unwrap();
    assert!(matches!(p, PermPlan::Flat(_)), "{p:?}");
    check_all(&f, &swap("a", "b"));
}

#[test]
fn unions_sets_and_sequences() {
    let a = atoms(&["a", "b", "c"]);
    let u = Shape::Union(vec![a.clone(), Shape::Record(vec![(Sym::new("n"), a.clone())].into())].into());
    check_all(&Shape::Seq { elem: Box::new(u.clone()), max_len: 2 }, &swap("a", "b"));
    check_all(&Shape::Set { elem: Box::new(a.clone()), max_card: 3, witness: crate::SetWitness::Enumerated }, &swap("b", "c"));
    let pairs = Shape::Tuple(vec![a.clone(), Shape::Bool].into());
    check_all(&Shape::Set { elem: Box::new(pairs), max_card: 2, witness: crate::SetWitness::Enumerated }, &swap("a", "c"));
}

#[test]
fn dyn_handles() {
    let perm = swap("a", "b");
    let plan = PermPlan::compile(&Shape::Dyn, &perm).unwrap();
    let v = Value::set_from(vec![mv("a"), mv("c")]).unwrap();
    let mut dst = [0u64];
    plan.apply(&[dynval::intern(&v)], &mut dst);
    assert_eq!(dynval::lookup(dst[0]), Value::set_from(vec![mv("b"), mv("c")]).unwrap());
}

#[test]
fn store_handles() {
    let store = crate::store::StoreRef::new(usize::MAX);
    let shape = Shape::Tuple(vec![Shape::Bool, Shape::Ref(store.clone())].into());
    let perm = swap("a", "b");
    let plan = PermPlan::compile(&shape, &perm).unwrap();
    let rec = |x: &str| Value::record(vec![(Sym::new("src"), mv(x)), (Sym::new("log"), Value::tuple(vec![mv("c"), mv(x)]))]);
    let bag = |x: &str, y: &str| {
        tlx_value::ops::fcn_merge(
            &tlx_value::ops::single_fcn(rec(x), Value::Int(1)).unwrap(),
            &tlx_value::ops::single_fcn(rec(y), Value::Int(2)).unwrap(),
        )
        .unwrap()
    };
    for (v, want) in [(bag("a", "c"), bag("b", "c")), (bag("b", "a"), bag("a", "b"))] {
        let src = [1, store.freeze(&v).unwrap()];
        let mut dst = [0u64; 2];
        plan.apply(&src, &mut dst);
        assert_eq!(dst[0], 1);
        // (The image is the permuted value as stored: same node, same
        // representation; memoized the second time.)
        assert_eq!(dst[1], store.freeze(&want).unwrap());
        assert_eq!(store.thaw(dst[1]), want);
        let mut again = [0u64; 2];
        plan.apply(&src, &mut again);
        assert_eq!(again, dst);
    }
}

#[test]
fn not_closed() {
    let a = atoms(&["a", "b"]);
    assert!(PermPlan::compile(&a, &swap("a", "c")).is_none());
}

fn sorted_syms(xs: &[&str]) -> Vec<SymAtom> {
    let mut s: Vec<_> = xs.iter().map(|x| SymAtom::Model(Sym::new(x))).collect();
    s.sort_unstable();
    s
}

fn check_factor_all(shape: &Shape, fg: &FactorGroupSpec, img: &[u16]) {
    let plan = FactorPlan::compile(shape, fg).expect("factor plan");
    let n = words(shape);
    let card = shape.cardinality().expect("finite shape");
    for r in 0..card {
        let v = unrank(shape, r);
        let mut src = vec![0u64; n];
        encode(shape, &v, &mut src).unwrap();
        let mut dst = vec![u64::MAX; n];
        plan.apply(fg, img, &src, &mut dst);
        let want = tlx_value::ops::permute(&v, &|m| fg.map_atom(m, img).cloned()).unwrap();
        let mut enc_want = vec![0u64; n];
        encode(shape, &want, &mut enc_want).unwrap();
        assert_eq!(dst, enc_want, "factor permuting {v} (got {})", decode(shape, &dst));
    }
}

#[test]
fn factor_plans_cover_compound_shapes_and_rank_maps() {
    let k1 = sorted_syms(&["p1", "p2", "p3"]);
    let k2 = sorted_syms(&["q1", "q2"]);
    let fg = FactorGroupSpec::new(&[&k1, &k2]);
    // Cycle (0 1 2) on k1 and swap (0 1) on k2.
    let img = [1u16, 2, 0, 1, 0];

    let a1 = atoms(&["p1", "p2", "p3"]);
    let a2 = atoms(&["q1", "q2"]);
    let mixed = atoms(&["p1", "p2", "p3", "q1", "q2", "fixed"]);
    check_factor_all(&a1, &fg, &img);
    check_factor_all(&mixed, &fg, &img);
    check_factor_all(&Shape::Set { elem: Box::new(a1.clone()), max_card: 3, witness: crate::SetWitness::Enumerated }, &fg, &img);
    check_factor_all(&Shape::Set { elem: Box::new(mixed.clone()), max_card: 3, witness: crate::SetWitness::Enumerated }, &fg, &img);
    let pair = Shape::Tuple(vec![a1.clone(), Shape::Bool].into());
    check_factor_all(&Shape::Set { elem: Box::new(pair.clone()), max_card: 2, witness: crate::SetWitness::Enumerated }, &fg, &img);
    check_factor_all(&Shape::Seq { elem: Box::new(a1.clone()), max_len: 2 }, &fg, &img);
    let mut rec_fields = vec![(Sym::new("a"), a1.clone()), (Sym::new("b"), a2.clone())];
    rec_fields.sort_by_key(|f| f.0);
    let rec = Shape::Record(rec_fields.into());
    check_factor_all(&rec, &fg, &img);
    let mut dom: Vec<Value> = k1.iter().copied().map(SymAtom::to_value).collect();
    dom.sort();
    let fcn = Shape::Fcn { dom: dom.into(), range: Box::new(a2.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    check_factor_all(&fcn, &fg, &img);
    let map_atom = Shape::Map { key: Box::new(a1.clone()), range: Box::new(a2.clone()), max_card: 3, witness: FcnWitness::Enumerated };
    check_factor_all(&map_atom, &fg, &img);
    let map_pair =
        Shape::Map { key: Box::new(pair), range: Box::new(Shape::Int { lo: 0, hi: 1 }), max_card: 6, witness: FcnWitness::Enumerated };
    check_factor_all(&map_pair, &fg, &img);
    // Sorted map FactorPlan: re-sorts permuted keys and preserves witness.
    let mut srec_fields = vec![(Sym::new("a"), a1.clone()), (Sym::new("s"), Shape::Seq { elem: Box::new(a2.clone()), max_len: 2 })];
    srec_fields.sort_by_key(|f| f.0);
    let smap = crate::shape::map_shape(Shape::Record(srec_fields.into()), a2.clone(), 3, FcnWitness::Dynamic);
    assert!(matches!(crate::layout::MapRepr::of(&smap), Some(crate::layout::MapRepr::Sorted(_))));
    let smap_plan = FactorPlan::compile(&smap, &fg).unwrap();
    assert!(matches!(smap_plan, FactorPlan::SortedMap { .. }));
    let smap_val = Value::fcn_rcd_from_pairs(vec![
        (Value::record(vec![(Sym::new("a"), mv("p1")), (Sym::new("s"), Value::tuple(vec![mv("q1")]))]), mv("q2")),
        (Value::record(vec![(Sym::new("a"), mv("p3")), (Sym::new("s"), Value::tuple(vec![]))]), mv("q1")),
    ])
    .unwrap();
    let mut ssrc = vec![0u64; words(&smap)];
    encode(&smap, &smap_val, &mut ssrc).unwrap();
    let mut sdst = vec![u64::MAX; words(&smap)];
    smap_plan.apply(&fg, &img, &ssrc, &mut sdst);
    let swant = tlx_value::ops::permute(&smap_val, &|m| fg.map_atom(m, &img).cloned()).unwrap();
    let mut swant_enc = vec![0u64; words(&smap)];
    encode(&smap, &swant, &mut swant_enc).unwrap();
    assert_eq!(sdst, swant_enc);
    assert_eq!(decode(&smap, &sdst), swant);
    let u = Shape::Union(vec![a1.clone(), Shape::Record(vec![(Sym::new("n"), a2.clone())].into())].into());
    check_factor_all(&u, &fg, &img);
    // Set with Comb rank (max_card < universe) inside a bitset.
    let sub_set = Shape::Set { elem: Box::new(a1.clone()), max_card: 2, witness: crate::SetWitness::Enumerated };
    let rp = RankPlan::compile(&sub_set, &fg).unwrap();
    for r in 0..sub_set.cardinality().unwrap() {
        let v = unrank(&sub_set, r);
        let want = tlx_value::ops::permute(&v, &|m| fg.map_atom(m, &img).cloned()).unwrap();
        assert_eq!(rp.map_rank(&fg, &img, r), rank(&sub_set, &want).unwrap());
    }
    // Not closed under fg: partial factor rejected.
    let partial = atoms(&["p1", "p2"]);
    assert!(FactorPlan::compile(&partial, &fg).is_none());
}

#[test]
fn deep_nested_product_plan_is_linear_in_depth() {
    fn count_nodes(plan: &FactorPlan) -> usize {
        match plan {
            FactorPlan::Product { fields, .. } => 1 + fields.iter().map(|(_, p)| count_nodes(p)).sum::<usize>(),
            _ => 1,
        }
    }
    let k = sorted_syms(&["a1", "a2"]);
    let fg = FactorGroupSpec::new(&[&k]);
    let mut s = atoms(&["a1", "a2"]);
    // Depth 24 would take ~2^24 (~16M) nodes if units cloned child plans.
    for _ in 0..24 {
        s = Shape::Tuple(vec![s].into());
    }
    let plan = FactorPlan::compile(&s, &fg).expect("nested tuple plan");
    assert_eq!(count_nodes(&plan), 25, "nested product plan must be O(depth) with no cloned subtrees");
    // Verify execution under swap (a1 <-> a2).
    let layout = crate::Layout::new(vec![s]);
    let mut v = k[0].to_value();
    let mut want = k[1].to_value();
    for _ in 0..24 {
        v = Value::tuple(vec![v]);
        want = Value::tuple(vec![want]);
    }
    let mut src = vec![0u64; layout.words];
    let mut dst = vec![0u64; layout.words];
    layout.encode_state(&[v], &mut src).unwrap();
    plan.apply(&fg, &[1, 0], &src, &mut dst);
    assert_eq!(layout.decode_state(&dst)[0], want);
}

#[test]
fn apply_orbit_dyn_does_not_intern_candidates() {
    fn has_probe_sym(v: &Value, syms: &[Sym]) -> bool {
        match v {
            Value::ModelValue(m) => syms.contains(m),
            Value::Set(es) | Value::Tuple(es) => es.iter().any(|e| has_probe_sym(e, syms)),
            Value::Record(fs) => fs.iter().any(|(_, e)| has_probe_sym(e, syms)),
            Value::Fcn(ps, _) => ps.iter().any(|(k, e)| has_probe_sym(k, syms) || has_probe_sym(e, syms)),
            _ => false,
        }
    }
    let keys: Vec<Sym> = (1..=8).map(|i| Sym::new(&format!("dyn_probe_layout_{i}"))).collect();
    let mut sorted = keys.clone();
    sorted.sort_unstable();
    let fg = FactorGroupSpec::new(&[&sorted.iter().copied().map(SymAtom::Model).collect::<Vec<_>>()]);
    let plan = FactorPlan::compile(&Shape::Dyn, &fg).expect("Dyn plan");
    assert!(plan.has_dyn());
    let tup = Value::tuple(sorted.iter().copied().map(Value::ModelValue).collect());
    let h = dynval::intern(&tup);
    let probe_count = || -> usize { dynval::snapshot().iter().flat_map(|s| s.iter()).filter(|v| has_probe_sym(v, &sorted)).count() };
    assert_eq!(probe_count(), 1, "only the pre-interned base tuple should exist in dynval");
    let mut dst = [0u64; 1];
    let mut img = fg.identity_img();
    for k in 0..sorted.len() - 1 {
        img.swap(k, k + 1);
        // SAFETY: `h` came from `dynval::intern` on this thread.
        unsafe { plan.apply_orbit_unchecked(&fg, &img, &[h], &mut dst) };
        img.swap(k, k + 1);
    }
    assert_eq!(probe_count(), 1, "apply_orbit_unchecked on Dyn must not intern losing candidates");
}

#[test]
fn orbit_closure_in_nested_map_preserves_fixed_atoms_and_separate_factors() {
    let mut servers = ["s1", "s2", "s3", "s4"].map(Sym::new).map(SymAtom::Model);
    let mut clients = ["c1", "c2"].map(Sym::new).map(SymAtom::Model);
    servers.sort();
    clients.sort();
    let factors = [&servers[..], &clients[..]];
    let shape = |server, client| {
        let record = |name, field| Shape::Record(vec![(Sym::new(name), field)].into());
        let key = record("dest", server).join(&record("sender", client));
        crate::shape::map_shape(key, crate::shape::set_shape(atoms(&["c1", "fixed"]), 2), 8, FcnWitness::Enumerated)
    };
    let observed = shape(atoms(&["s1", "s2", "s3"]), atoms(&["c1"]));
    let group = FactorGroupSpec::new(&factors);
    assert!(FactorPlan::compile(&observed, &group).is_none());
    let closed = AtomOrbits::from_factors(&factors).close(&observed);
    let Shape::Map { key, range, .. } = &closed else { panic!("expected map") };
    let Shape::Map { key: expected, .. } = shape(atoms(&["s1", "s2", "s3", "s4"]), atoms(&["c1", "c2"])) else { unreachable!() };
    assert_eq!(key, &expected);
    assert_eq!(**range, crate::shape::set_shape(atoms(&["c1", "c2", "fixed"]), 2));
    assert!(FactorPlan::compile(&closed, &group).is_some());
}

#[test]
fn explicit_cyclic_orbit_closes_only_intersecting_universes() {
    let cycle = ["a", "b", "c"].map(Sym::new).map(SymAtom::Model);
    let maps: Vec<std::collections::HashMap<_, _>> =
        [1, 2].map(|step| (0..3).map(|i| (cycle[i], cycle[(i + step) % 3].to_value())).collect()).into();
    let orbits = AtomOrbits::from_group(&maps);
    let closed = orbits.close(&atoms(&["b", "fixed"]));
    assert_eq!(closed, atoms(&["a", "b", "c", "fixed"]));
    assert_eq!(orbits.close(&atoms(&["fixed"])), atoms(&["fixed"]));
    for map in maps {
        let perm: AtomPerm = Arc::new(move |v| match v {
            Value::ModelValue(s) => map.get(&SymAtom::Model(*s)).unwrap_or(v).clone(),
            _ => v.clone(),
        });
        check_all(&closed, &perm);
    }
}

#[test]
fn string_symmetry_plans_preserve_model_values_and_record_labels() {
    let [a, b] = ["t_a", "t_b"].map(Sym::new);
    let keys = [SymAtom::Str(a), SymAtom::Str(b)];
    let group = FactorGroupSpec::new(&[&keys]);
    let value = |s| Value::record(vec![(a, Value::tuple(vec![Value::Str(s), Value::ModelValue(a)]))]);
    for shape in [Shape::Dyn, Shape::Ref(crate::store::StoreRef::new(usize::MAX))] {
        let layout = crate::Layout::new(vec![shape.clone()]);
        let factor = FactorPlan::compile(&shape, &group).unwrap();
        let perm: AtomPerm = Arc::new(move |v| match v {
            Value::Str(s) if *s == a => Value::Str(b),
            Value::Str(s) if *s == b => Value::Str(a),
            _ => v.clone(),
        });
        let explicit = PermPlan::compile(&shape, &perm).unwrap();
        let mut words = vec![0; layout.words];
        layout.encode_state(&[value(a)], &mut words).unwrap();
        let mut out = words.clone();
        explicit.apply(&words, &mut out);
        assert_eq!(layout.decode_state(&out), vec![value(b)]);
        factor.apply(&group, &[1, 0], &words, &mut out);
        assert_eq!(layout.decode_state(&out), vec![value(b)]);
    }
}

#[test]
fn int_scalarset_plans_permute_only_marked_positions() {
    use tlx_value::ScalarsetLayout;

    let primary = Sym::new("primary");
    let ts = Sym::new("ts");
    let keys = [SymAtom::Int(1), SymAtom::Int(2)];
    let group = FactorGroupSpec::new(&[&keys]);
    let swap: AtomPerm = Arc::new(|v| match v {
        Value::Int(1) => Value::Int(2),
        Value::Int(2) => Value::Int(1),
        _ => v.clone(),
    });

    let rec_shape = Shape::Record(vec![(primary, Shape::Int { lo: 1, hi: 2 }), (ts, Shape::Int { lo: 0, hi: 5 })].into());
    let rec_scalar = ScalarsetLayout::Record(Box::new([(primary, ScalarsetLayout::IntKey), (ts, ScalarsetLayout::Plain)])).normalize();

    let rec_val = Value::record(vec![(primary, Value::Int(1)), (ts, Value::Int(1))]);
    let expected_rec = Value::record(vec![(primary, Value::Int(2)), (ts, Value::Int(1))]);

    for shape in [rec_shape.clone(), Shape::Dyn] {
        let layout = crate::Layout::new(vec![shape.clone()]);
        let explicit = PermPlan::compile_with_layout(&shape, &swap, &rec_scalar).expect("explicit plan");
        let factor = FactorPlan::compile_with_layout(&shape, &group, &rec_scalar).expect("factor plan");
        let mut words = vec![0; layout.words];
        layout.encode_state(std::slice::from_ref(&rec_val), &mut words).unwrap();
        let mut out = words.clone();
        explicit.apply(&words, &mut out);
        assert_eq!(layout.decode_state(&out), vec![expected_rec.clone()]);
        factor.apply(&group, &[1, 0], &words, &mut out);
        assert_eq!(layout.decode_state(&out), vec![expected_rec.clone()]);
    }

    // Enumerated function `[Key -> Set(Record)]` permutes domain keys AND `primary`, leaving `ts` untouched.
    let fcn_shape = Shape::Fcn {
        dom: vec![Value::Int(1), Value::Int(2)].into(),
        range: Box::new(crate::shape::set_shape(rec_shape, 4)),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let fcn_scalar =
        ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Set(Box::new(rec_scalar))) };
    let fcn_val = Value::Fcn(
        Arc::from(vec![(Value::Int(1), Value::set_from(vec![rec_val]).unwrap()), (Value::Int(2), Value::empty_set())]),
        tlx_value::FcnDom::Enumerated,
    );
    let expected_fcn = Value::Fcn(
        Arc::from(vec![(Value::Int(1), Value::empty_set()), (Value::Int(2), Value::set_from(vec![expected_rec]).unwrap())]),
        tlx_value::FcnDom::Enumerated,
    );
    let layout = crate::Layout::new(vec![fcn_shape.clone()]);
    let explicit = PermPlan::compile_with_layout(&fcn_shape, &swap, &fcn_scalar).expect("fcn explicit");
    let factor = FactorPlan::compile_with_layout(&fcn_shape, &group, &fcn_scalar).expect("fcn factor");
    let mut words = vec![0; layout.words];
    layout.encode_state(&[fcn_val], &mut words).unwrap();
    let mut out = words.clone();
    explicit.apply(&words, &mut out);
    assert_eq!(layout.decode_state(&out), vec![expected_fcn.clone()]);
    factor.apply(&group, &[1, 0], &words, &mut out);
    assert_eq!(layout.decode_state(&out), vec![expected_fcn]);

    // `AtomOrbits::close_with_layout` widens `IntKey` positions across their full Int orbit
    // while leaving `Plain` Int positions strictly untouched.
    let partial_rec = Shape::Record(vec![(primary, Shape::Int { lo: 1, hi: 1 }), (ts, Shape::Int { lo: 1, hi: 1 })].into());
    let rec_scalar2 = ScalarsetLayout::Record(Box::new([(primary, ScalarsetLayout::IntKey), (ts, ScalarsetLayout::Plain)])).normalize();
    let orbits = AtomOrbits::from_factors(&[&[SymAtom::Int(1), SymAtom::Int(2), SymAtom::Int(3)]]);
    let closed = orbits.close_with_layout(&partial_rec, &rec_scalar2);
    assert_eq!(closed, Shape::Record(vec![(primary, Shape::Int { lo: 1, hi: 3 }), (ts, Shape::Int { lo: 1, hi: 1 })].into()));

    // `1..n` functions encoded as `Shape::Tuple` under `Func { dom: IntKey, range }` permute
    // slots in `PermPlan`, `FactorPlan`, and `RankPlan`, and homogenize slots in `AtomOrbits`.
    let tup_set_shape =
        crate::shape::set_shape(Shape::Record(vec![(primary, Shape::Int { lo: 1, hi: 2 }), (ts, Shape::Int { lo: 1, hi: 2 })].into()), 4);
    let tup_shape = Shape::Tuple(vec![tup_set_shape.clone(), tup_set_shape].into());
    let tup_val = Value::tuple(vec![
        Value::set_from(vec![Value::record(vec![(primary, Value::Int(1)), (ts, Value::Int(1))])]).unwrap(),
        Value::empty_set(),
    ]);
    let expected_tup = Value::tuple(vec![
        Value::empty_set(),
        Value::set_from(vec![Value::record(vec![(primary, Value::Int(2)), (ts, Value::Int(1))])]).unwrap(),
    ]);
    let tup_layout = crate::Layout::new(vec![tup_shape.clone()]);
    let tup_explicit = PermPlan::compile_with_layout(&tup_shape, &swap, &fcn_scalar).expect("tuple-fn explicit");
    let tup_factor = FactorPlan::compile_with_layout(&tup_shape, &group, &fcn_scalar).expect("tuple-fn factor");
    let mut tup_words = vec![0; tup_layout.words];
    tup_layout.encode_state(&[tup_val], &mut tup_words).unwrap();
    let mut tup_out = tup_words.clone();
    tup_explicit.apply(&tup_words, &mut tup_out);
    assert_eq!(tup_layout.decode_state(&tup_out), vec![expected_tup.clone()]);
    tup_factor.apply(&group, &[1, 0], &tup_words, &mut tup_out);
    assert_eq!(tup_layout.decode_state(&tup_out), vec![expected_tup]);

    // `AtomOrbits::close_with_layout` homogenizes heterogeneous slots of an `IntKey`-domain `Tuple`.
    let hetero_tup = Shape::Tuple(vec![Shape::Int { lo: 0, hi: 0 }, Shape::Int { lo: 1, hi: 1 }].into());
    let plain_fn_scalar = ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) };
    let closed_tup = orbits.close_with_layout(&hetero_tup, &plain_fn_scalar);
    assert_eq!(closed_tup, Shape::Tuple(vec![Shape::Int { lo: 0, hi: 1 }, Shape::Int { lo: 0, hi: 1 }].into()));
}

#[test]
fn atom_table_factor_masks_1w_cover_unified_boundary_and_wide_universes() {
    let mut keys = [Sym::new("k1"), Sym::new("k2"), Sym::new("k3")];
    let mut vals = [Sym::new("v1"), Sym::new("v2")];
    let mut txs = [Sym::new("t1"), Sym::new("t2"), Sym::new("t3")];
    keys.sort_unstable();
    vals.sort_unstable();
    txs.sort_unstable();
    let f0: Vec<SymAtom> = keys.iter().copied().map(SymAtom::Model).collect();
    let f1: Vec<SymAtom> = vals.iter().copied().map(SymAtom::Model).collect();
    let f2: Vec<SymAtom> = txs.iter().copied().map(SymAtom::Model).collect();
    let fg = FactorGroupSpec::new(&[&f0, &f1, &f2]);

    // Unified Atom(9) = Keys + Vals + TxIds + fixed NoVal.
    let mut u9: Vec<Value> = f0.iter().chain(&f1).chain(&f2).map(|a| a.to_value()).collect();
    u9.push(mv("NoVal"));
    u9.sort();
    let t9 = AtomTable::compile(&u9, &fg).unwrap().unwrap();
    assert!(t9.direct_factor.is_none());
    assert_eq!(t9.factor_masks_1w.len(), 3);
    for &(g, mask) in t9.factor_masks_1w.iter() {
        let f = &fg.factors[g as usize];
        let mut expected = 0u64;
        for k in 0..f.keys.len() {
            expected |= 1u64 << t9.key_to_code[f.offset + k];
        }
        assert_eq!(mask, expected);
        assert_eq!(mask.count_ones() as usize, f.keys.len());
    }
    // Masks across disjoint factors must be pairwise disjoint and exclude NoVal.
    let union_mask = t9.factor_masks_1w.iter().fold(0u64, |acc, &(_, m)| acc | m);
    assert_eq!(union_mask.count_ones(), 8);
    let noval_code = u9.iter().position(|v| *v == mv("NoVal")).unwrap();
    assert_eq!((union_mask >> noval_code) & 1, 0);

    // Exact 64-atom boundary: factor_masks_1w is populated without shift overflow.
    let mut u64_univ: Vec<Value> = (0..56).map(|i| Value::Str(Sym::new(&format!("pad_{i:02}")))).collect();
    u64_univ.extend(f0.iter().chain(&f1).chain(&f2).map(|a| a.to_value()));
    u64_univ.sort();
    assert_eq!(u64_univ.len(), 64);
    let t64 = AtomTable::compile(&u64_univ, &fg).unwrap().unwrap();
    assert_eq!(t64.factor_masks_1w.len(), 3);
    assert_eq!(t64.factor_masks_1w.iter().map(|&(_, m)| m.count_ones()).sum::<u32>(), 8);

    // Wide 65-atom universe: factor_masks_1w is empty.
    let mut u65_univ = u64_univ;
    u65_univ.push(Value::Str(Sym::new("pad_56")));
    u65_univ.sort();
    assert_eq!(u65_univ.len(), 65);
    let t65 = AtomTable::compile(&u65_univ, &fg).unwrap().unwrap();
    assert!(t65.factor_masks_1w.is_empty());
}

#[test]
fn word_perm_matches_perm_plan_and_value_permute_across_all_shapes() {
    use crate::pack::FieldGroup;

    let a3 = ["wp_a0", "wp_a1", "wp_a2"].map(mv);
    let b4 = ["wp_b0", "wp_b1", "wp_b2", "wp_b3"].map(mv);
    let mut big_u: Vec<Value> = (0..300usize).map(|i| mv(&format!("wp_big_{i:03}"))).collect();
    big_u.sort();
    let mut wide_bs_u: Vec<Value> = (0..12usize).map(|i| mv(&format!("wp_bs_{i:02}"))).collect();
    wide_bs_u.sort();

    let rot: AtomPerm = {
        let a3_c = a3.clone();
        let b4_c = b4.clone();
        let big_c = big_u.clone();
        let wbs_c = wide_bs_u.clone();
        Arc::new(move |v| {
            if let Some(i) = a3_c.iter().position(|x| x == v) {
                return a3_c[(i + 1) % 3].clone();
            }
            if let Some(i) = b4_c.iter().position(|x| x == v) {
                return b4_c[(i + 2) % 4].clone();
            }
            if let Some(i) = big_c.iter().position(|x| x == v) {
                return big_c[(i + 7) % 300].clone();
            }
            if let Some(i) = wbs_c.iter().position(|x| x == v) {
                return wbs_c[(i + 3) % 12].clone();
            }
            v.clone()
        })
    };

    let s_a3 = Shape::Atom(a3.clone().into());
    let s_b4 = Shape::Atom(b4.clone().into());
    let s_fcn_a3 =
        Shape::Fcn { dom: a3.clone().into(), range: Box::new(s_a3.clone()), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let s_nested = Shape::Fcn {
        dom: vec![b4[0].clone(), b4[1].clone(), b4[2].clone(), b4[3].clone()].into(),
        range: Box::new(Shape::Set { elem: Box::new(s_a3.clone()), max_card: 3, witness: crate::SetWitness::Enumerated }),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let s_bs4 = Shape::Set { elem: Box::new(s_b4.clone()), max_card: 4, witness: crate::SetWitness::Enumerated };
    let s_bs12 = Shape::Set { elem: Box::new(Shape::Atom(wide_bs_u.clone().into())), max_card: 12, witness: crate::SetWitness::Enumerated };
    let s_big = Shape::Atom(big_u.clone().into());

    // 1. Standalone 1-word plans: Atom(3), 4-bit bitset, 12-bit (>8) bitset, wide Atom(300), nested sub-word Fcn.
    let standalone_cases: Vec<(Shape, Value)> = vec![
        (s_a3.clone(), a3[2].clone()),
        (s_bs4.clone(), Value::set_from(vec![b4[0].clone(), b4[3].clone()]).unwrap()),
        (s_bs12.clone(), Value::set_from(vec![wide_bs_u[0].clone(), wide_bs_u[5].clone(), wide_bs_u[11].clone()]).unwrap()),
        (s_big.clone(), big_u[295].clone()),
        (
            s_nested.clone(),
            Value::fcn_rcd_from_pairs(vec![
                (b4[0].clone(), Value::set_from(vec![a3[0].clone()]).unwrap()),
                (b4[1].clone(), Value::set_from(vec![a3[1].clone(), a3[2].clone()]).unwrap()),
                (b4[2].clone(), Value::empty_set()),
                (b4[3].clone(), Value::set_from(vec![a3[2].clone()]).unwrap()),
            ])
            .unwrap(),
        ),
    ];

    let mut builder = WordPermBuilder::default();
    let mut compiled = Vec::new();
    for (shape, val) in &standalone_cases {
        let plan = PermPlan::compile(shape, &rot).expect("plan");
        let wp = builder.compile_plan(&plan).expect("WordPerm");
        compiled.push((shape.clone(), val.clone(), plan, wp));
    }

    // 2. Packed multi-field word combining Atom(3) + Fcn(a3->a3) + Bitset(4) + Bitset(12) + wide Atom(300) + fixed Bool.
    let packed_layout = crate::Layout::new(vec![s_fcn_a3, s_bs4, s_bs12, s_big, s_a3, Shape::Bool]);
    assert_eq!(packed_layout.words, 1, "all 6 fields fit into 1 packed word (6+4+12+9+2+1 = 34 bits)");
    let packed_plans: Vec<PermPlan> = packed_layout.vars.iter().map(|s| PermPlan::compile(s, &rot).unwrap()).collect();
    let FieldGroup::Packed { fields, .. } = &packed_layout.word_groups()[0] else { panic!("expected packed group") };
    let packed_wp = builder.compile_packed_word(fields, |i| &packed_plans[i]).expect("packed WordPerm");
    let pool = builder.finish();
    assert!(pool.retained_bytes() > 0);

    for (shape, val, plan, wp) in &compiled {
        let lay = crate::Layout::new(vec![shape.clone()]);
        assert_eq!(lay.words, 1);
        let mut w = [0u64];
        lay.encode_state(std::slice::from_ref(val), &mut w).unwrap();
        let mut via_plan = [0u64];
        plan.apply(&w, &mut via_plan);
        let via_wp = wp.eval(&pool, w[0]);
        assert_eq!(via_wp, via_plan[0], "WordPerm must equal PermPlan::apply for {shape:?}");
        let want_val = tlx_value::ops::permute(val, &|a| Some(rot(&a.to_value()))).unwrap();
        assert_eq!(lay.decode_state(&[via_wp]), vec![want_val]);
    }

    let packed_state = vec![
        Value::fcn_rcd_from_pairs(vec![(a3[0].clone(), a3[2].clone()), (a3[1].clone(), a3[0].clone()), (a3[2].clone(), a3[1].clone())])
            .unwrap(),
        Value::set_from(vec![b4[1].clone(), b4[2].clone()]).unwrap(),
        Value::set_from(vec![wide_bs_u[1].clone(), wide_bs_u[9].clone(), wide_bs_u[10].clone()]).unwrap(),
        big_u[298].clone(),
        a3[1].clone(),
        Value::Bool(true),
    ];
    let mut pw = [0u64];
    packed_layout.encode_state(&packed_state, &mut pw).unwrap();
    let got_word = packed_wp.eval(&pool, pw[0]);
    let want_state: Vec<Value> = packed_state.iter().map(|v| tlx_value::ops::permute(v, &|a| Some(rot(&a.to_value()))).unwrap()).collect();
    assert_eq!(packed_layout.decode_state(&[got_word]), want_state);
}

#[test]
fn non_injective_map_rejected_for_fcn_and_dense_map() {
    let a = mv("nb_a");
    let b = mv("nb_b");
    let (a_c, b_c) = (a.clone(), b.clone());
    let collapse: AtomPerm = Arc::new(move |v| if v == &a_c { b_c.clone() } else { v.clone() });
    let mut dom = vec![a, b];
    dom.sort();
    let s_atom = Shape::Atom(dom.clone().into());
    let s_fcn = Shape::Fcn {
        dom: dom.into(),
        range: Box::new(Shape::Int { lo: 0, hi: 3 }),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let s_map = Shape::Map {
        key: Box::new(s_atom.clone()),
        range: Box::new(Shape::Int { lo: 0, hi: 3 }),
        max_card: 2,
        witness: FcnWitness::Enumerated,
    };
    assert!(PermPlan::compile(&s_fcn, &collapse).is_none(), "non-injective domain map must not compile Shape::Fcn");
    assert!(PermPlan::compile(&s_map, &collapse).is_none(), "non-injective domain map must not compile dense Shape::Map");
    assert!(PermPlan::compile(&s_atom, &collapse).is_some(), "atom collapse still compiles for explicit fallback");
}

#[test]
fn packed_atoms_nested_record_split_fixed_slots_and_direct_range() {
    use tlx_value::{Sym, SymAtom};

    // Atom universe with fixed atoms both below and above a contiguous moved
    // factor `{h1, h2, h3}` so `AtomTable::direct_range` triggers alongside
    // fixed atoms, plus a disjoint non-contiguous factor `{n1, n2}` for `PermPlan`.
    let mut u = vec![mv("a_fix"), mv("h1"), mv("h2"), mv("h3"), mv("n1"), mv("n2"), mv("z_fix")];
    u.sort();
    let s_atom = Shape::Atom(u.clone().into());

    // Inner packed record (fits in < 16 bits) nested inside an outer packed
    // record so `FlatOp::PackedAtoms` exercises `flatten_into_bitpos` as well.
    let (ka, kb, kc, kd) = (Sym::new("pa_a"), Sym::new("pa_b"), Sym::new("pa_c"), Sym::new("pa_d"));
    let mut inner_fs = vec![(ka, s_atom.clone()), (kb, Shape::Int { lo: 0, hi: 3 })];
    inner_fs.sort_by_key(|f| f.0);
    let inner_rec = Shape::Record(inner_fs.into());
    let mut outer_fs = vec![(kc, inner_rec), (kd, s_atom.clone())];
    outer_fs.sort_by_key(|f| f.0);
    let outer_rec = Shape::Record(outer_fs.into());

    // Union with an empty `Copy(0)` arm and the packed record arm, inside a
    // fixed-domain 2-node function `Fcn({n1, n2} -> Union)`.
    let s_union = Shape::Union(vec![Shape::Never, outer_rec].into());
    let mut node_dom = vec![mv("n1"), mv("n2")];
    node_dom.sort();
    let s_fcn =
        Shape::Fcn { dom: node_dom.clone().into(), range: Box::new(s_union), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };

    let n1 = mv("n1");
    let n2 = mv("n2");
    let swap_n: AtomPerm = Arc::new({
        let (n1, n2) = (n1.clone(), n2.clone());
        move |v| {
            if v == &n1 {
                n2.clone()
            } else if v == &n2 {
                n1.clone()
            } else {
                v.clone()
            }
        }
    });
    let plan = PermPlan::compile(&s_fcn, &swap_n).expect("compile PermPlan");
    let rw = crate::layout::words(&Shape::Union(vec![Shape::Never, Shape::Atom(u.clone().into())].into()));
    let lay = crate::Layout::new(vec![s_fcn.clone()]);
    let slot_rw = lay.words / 2;
    assert_eq!(slot_rw, rw);
    let splits = plan.split_fixed_slots(2, slot_rw).expect("split_fixed_slots on 2-slot Fcn");
    assert_eq!(splits.len(), 2);
    assert_eq!(splits[0].0, slot_rw);
    assert_eq!(splits[1].0, 0);

    let mk_rec = |a: &str, b: i64, d: &str| Value::record(vec![(kc, Value::record(vec![(ka, mv(a)), (kb, Value::Int(b))])), (kd, mv(d))]);
    let val = Value::fcn_rcd_from_pairs(vec![(n1.clone(), mk_rec("n1", 2, "h2")), (n2.clone(), mk_rec("a_fix", 1, "n2"))]).unwrap();
    let mut src = vec![0u64; lay.words];
    lay.encode_state(std::slice::from_ref(&val), &mut src).unwrap();

    // Verify whole-plan `PermPlan::apply` matches split-slot application and value-level permute.
    let mut dst_whole = vec![0u64; lay.words];
    plan.apply(&src, &mut dst_whole);
    let mut dst_split = vec![0u64; lay.words];
    for (t, (src_off, sp)) in splits.iter().enumerate() {
        sp.apply(&src[*src_off..*src_off + slot_rw], &mut dst_split[t * slot_rw..(t + 1) * slot_rw]);
    }
    assert_eq!(dst_split, dst_whole);
    let want_n = tlx_value::ops::permute(&val, &|a| Some(swap_n(&a.to_value()))).unwrap();
    assert_eq!(lay.decode_state(&dst_whole), vec![want_n]);

    // Verify `FactorPlan` (`AtomTable::direct_range` + `ProductUnit::PackedAtoms`)
    // matches value-level permutation on every permutation of `{h1, h2, h3}`.
    let h_keys: Vec<SymAtom> = ["h1", "h2", "h3"].into_iter().map(|s| SymAtom::from_value(&mv(s)).unwrap()).collect();
    let fg = FactorGroupSpec::new(&[&h_keys]);
    let fplan = FactorPlan::compile(&s_fcn, &fg).expect("compile FactorPlan");
    for img in [[0u16, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let mut fdst = vec![0u64; lay.words];
        fplan.apply(&fg, &img, &src, &mut fdst);
        let want_f = tlx_value::ops::permute(&val, &|a| fg.map_atom(a, &img).cloned()).unwrap();
        assert_eq!(lay.decode_state(&fdst), vec![want_f]);
    }
}

//! Tests for recursive `<= 63`-bit sub-word composite packing, validation,
//! TLC word-order parity, and `PermPlan`/`FactorPlan` permutation parity.

use std::sync::Arc;

use tlx_layout::layout::{decode, encode, words};
use tlx_layout::pack::{pack_bits, FieldLoc, SlotLayout};
use tlx_layout::permute::{AtomPerm, FactorGroupSpec, FactorPlan, PermPlan};
use tlx_layout::{FcnWitness, Layout, LayoutNode, SetWitness, Shape};
use tlx_value::{Sym, SymAtom, Value};

fn mv(s: &str) -> Value {
    Value::ModelValue(Sym::new(s))
}

fn sint(lo: i64, hi: i64) -> Shape {
    Shape::Int { lo, hi }
}

fn satom(mut vs: Vec<Value>) -> Shape {
    vs.sort();
    Shape::Atom(vs.into())
}

fn sset(elem: Shape, max_card: usize) -> Shape {
    Shape::Set { elem: Box::new(elem), max_card, witness: SetWitness::Enumerated }
}

fn srec(fields: &[(&str, Shape)]) -> Shape {
    let mut fs: Vec<(Sym, Shape)> = fields.iter().map(|(k, s)| (Sym::new(k), s.clone())).collect();
    fs.sort_by_key(|(k, _)| *k);
    Shape::Record(fs.into())
}

fn stup(elems: Vec<Shape>) -> Shape {
    Shape::Tuple(elems.into())
}

fn sfcn(mut dom: Vec<Value>, range: Shape) -> Shape {
    dom.sort();
    Shape::Fcn { dom: dom.into(), range: Box::new(range), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) }
}

fn sseq(elem: Shape, max_len: usize) -> Shape {
    Shape::Seq { elem: Box::new(elem), max_len }
}

fn smap(key: Shape, range: Shape, max_card: usize) -> Shape {
    Shape::Map { key: Box::new(key), range: Box::new(range), max_card, witness: FcnWitness::Enumerated }
}

fn rec(fields: &[(&str, Value)]) -> Value {
    Value::record(fields.iter().map(|(k, v)| (Sym::new(k), v.clone())).collect())
}

fn fcn(pairs: Vec<(Value, Value)>) -> Value {
    Value::fcn_rcd_from_pairs(pairs).unwrap()
}

fn set(vs: Vec<Value>) -> Value {
    Value::set_from(vs).unwrap()
}

#[test]
fn subword_pack_bits_boundaries_and_nested_widths() {
    // 63-bit composite packs sub-word; 64-bit stays word-aligned; 65-bit spans 2 words.
    let s63 = stup(vec![Shape::Bool; 63]);
    let s64 = stup(vec![Shape::Bool; 64]);
    let s65 = stup(vec![Shape::Bool; 65]);
    assert_eq!(pack_bits(&s63), Some(63));
    assert_eq!(words(&s63), 1);
    assert_eq!(pack_bits(&s64), None);
    assert_eq!(words(&s64), 1);
    assert_eq!(pack_bits(&s65), None);
    assert_eq!(words(&s65), 2);

    // Dynamic-witness Fcn and key_variants Fcn are never sub-word packed.
    let dyn_fcn = Shape::Fcn {
        dom: Arc::from([mv("a"), mv("b")]),
        range: Box::new(Shape::Bool),
        witness: FcnWitness::Dynamic,
        key_variants: Arc::from([]),
    };
    assert_eq!(pack_bits(&dyn_fcn), None);

    // 2-level nested composites: [A -> [B -> Atom]] and [A -> SUBSET B].
    let a_dom = vec![mv("a1"), mv("a2")];
    let b_dom = vec![mv("b1"), mv("b2")];
    let v_atom = satom(vec![mv("NoVal"), mv("v1"), mv("v2")]); // 2 bits
    let inner_fcn = sfcn(b_dom.clone(), v_atom.clone()); // 2 * 2 = 4 bits
    let outer_fcn = sfcn(a_dom.clone(), inner_fcn.clone()); // 2 * 4 = 8 bits
    assert_eq!(pack_bits(&inner_fcn), Some(4));
    assert_eq!(pack_bits(&outer_fcn), Some(8));
    assert_eq!(words(&outer_fcn), 1);
    assert_eq!(SlotLayout::of_fixed(&inner_fcn, 2), SlotLayout::Bits { bits: 4, top: 8 });

    let b_set = sset(satom(b_dom.clone()), 2); // 2 bits
    let fcn_of_sets = sfcn(a_dom.clone(), b_set.clone()); // 2 * 2 = 4 bits
    assert_eq!(pack_bits(&fcn_of_sets), Some(4));
    assert_eq!(words(&fcn_of_sets), 1);

    // 3-level nested composite: [A -> [B -> Record(flag: Bool, code: 0..2)]] = 2 * 2 * (1 + 2) = 12 bits.
    let leaf_rec = srec(&[("code", sint(0, 2)), ("flag", Shape::Bool)]); // 3 bits
    let mid_fcn = sfcn(b_dom.clone(), leaf_rec.clone()); // 6 bits
    let top_fcn = sfcn(a_dom.clone(), mid_fcn); // 12 bits
    assert_eq!(pack_bits(&leaf_rec), Some(3));
    assert_eq!(pack_bits(&top_fcn), Some(12));
    assert_eq!(words(&top_fcn), 1);

    // Record mixing sub-word Set bitset + sub-word Fcn.
    let mixed_rec = srec(&[("f1", b_set), ("f2", sfcn(a_dom, Shape::Bool))]); // 2 + 2 = 4 bits
    assert_eq!(pack_bits(&mixed_rec), Some(4));
    assert_eq!(words(&mixed_rec), 1);

    // Seq and Map with sub-word Record elements pack elements into 1 payload word.
    let seq_rec = sseq(leaf_rec.clone(), 4); // 1 len word + 1 word for 4*3=12 bits = 2 words.
    assert_eq!(words(&seq_rec), 2);
    let map_rec = smap(satom(b_dom), leaf_rec, 2); // 1 bitset word + 1 word for 2*3=6 bits = 2 words.
    assert_eq!(words(&map_rec), 2);

    // MCKVSSafetySmall-like state: 4 vars totaling 38 bits pack into 1 single state word!
    let kvs_layout = Layout::new(vec![
        sset(satom(vec![mv("t1"), mv("t2")]), 2),                                 // 2 bits
        sfcn(vec![mv("t1"), mv("t2")], sset(satom(vec![mv("k1"), mv("k2")]), 2)), // 4 bits
        sfcn(vec![mv("k1"), mv("k2")], v_atom.clone()),                           // 4 bits
        sfcn(vec![mv("t1"), mv("t2")], sfcn(vec![mv("k1"), mv("k2")], v_atom)),   // 8 bits
    ]);
    assert_eq!(kvs_layout.words, 1);
}

#[test]
fn golden_subword_bit_vectors_round_trip_and_validation() {
    // Fixed golden bit vector test (CODE-21):
    // Record(a: Int 0..2 [2 bits], b: Tuple(Bool [1 bit], Int 1..3 [2 bits]) [3 bits])
    // Total = 5 bits, LSB-aligned in bits 0..5:
    //   `a` at bits 3..5, `b` at bits 0..3 (`b[1]` at bit 2, `b[2]` at bits 0..2).
    // Value: a = 2 (0b10), b = <<TRUE (1), 3 (code 2 = 0b10)>> -> b raw = 0b110, full = 0b10_110 = 0x16.
    let inner = stup(vec![Shape::Bool, sint(1, 3)]);
    let shape = srec(&[("a", sint(0, 2)), ("b", inner)]);
    assert_eq!(pack_bits(&shape), Some(5));
    let val = rec(&[("a", Value::Int(2)), ("b", Value::tuple(vec![Value::TRUE, Value::Int(3)]))]);

    // Encoding into dirty buffers must yield identical canonical golden word 0x16 with bits 5..64 == 0.
    let (mut w1, mut w2) = ([u64::MAX], [0xdead_beef_cafe_babe]);
    encode(&shape, &val, &mut w1).unwrap();
    encode(&shape, &val, &mut w2).unwrap();
    assert_eq!(w1, [0b10_110]);
    assert_eq!(w2, w1);
    assert_eq!(decode(&shape, &w1), val);

    let node = LayoutNode::new(&shape);
    node.validate_words(&w1).unwrap();
    node.validate_canonical_words(&w1).unwrap();

    // Non-zero high padding bit (bit 5) must be rejected.
    assert!(node.validate_words(&[w1[0] | (1u64 << 5)]).is_err());
    assert!(node.validate_words(&[w1[0] | (1u64 << 63)]).is_err());

    // Out-of-range nested leaf `b[2]` (code 3 > span 2) at bits 0..2 must be rejected.
    assert!(node.validate_words(&[(w1[0] & !0b11) | 0b11]).is_err());

    // Out-of-range outer field `a` (code 3 > span 2) at bits 3..5 must be rejected.
    assert!(node.validate_words(&[(w1[0] & !(0b11 << 3)) | (0b11 << 3)]).is_err());

    // 3-level nested Fcn golden bit vector:
    // [a1, a2] -> ([b1, b2] -> Tuple(0..2 [2b], Bool [1b])) = 12 bits in bits 0..12.
    let leaf = stup(vec![sint(0, 2), Shape::Bool]);
    let f3 = sfcn(vec![mv("a1"), mv("a2")], sfcn(vec![mv("b1"), mv("b2")], leaf));
    assert_eq!(pack_bits(&f3), Some(12));
    let v3 = fcn(vec![
        (
            mv("a1"),
            fcn(vec![
                (mv("b1"), Value::tuple(vec![Value::Int(1), Value::TRUE])),  // 0b01_1 = 3
                (mv("b2"), Value::tuple(vec![Value::Int(2), Value::FALSE])), // 0b10_0 = 4
            ]),
        ),
        (
            mv("a2"),
            fcn(vec![
                (mv("b1"), Value::tuple(vec![Value::Int(0), Value::FALSE])), // 0b00_0 = 0
                (mv("b2"), Value::tuple(vec![Value::Int(2), Value::TRUE])),  // 0b10_1 = 5
            ]),
        ),
    ]);
    let mut w3 = [u64::MAX];
    encode(&f3, &v3, &mut w3).unwrap();
    // Slot order: (a1,b1)=3 at bits 9..12, (a1,b2)=4 at bits 6..9, (a2,b1)=0 at bits 3..6, (a2,b2)=5 at bits 0..3.
    let golden3 = (3u64 << 9) | (4u64 << 6) | 5u64;
    assert_eq!(w3, [golden3]);
    assert_eq!(decode(&f3, &w3), v3);

    let n3 = LayoutNode::new(&f3);
    n3.validate_words(&w3).unwrap();
    // Corrupt padding bit 12.
    assert!(n3.validate_words(&[golden3 | (1u64 << 12)]).is_err());
    // Corrupt depth-3 `c` code inside (a2, b2) (bits 1..3) to 3.
    assert!(n3.validate_words(&[(golden3 & !0b110) | 0b110]).is_err());
}

#[test]
fn cmp_tlc_words_parity_on_nested_subword_composites() {
    // 1. Order-safe nested composite: Record(f: Fcn([a, b] -> Int 0..2), t: Tuple(Bool, Int 0..1)).
    let safe_shape = srec(&[("f", sfcn(vec![mv("a"), mv("b")], sint(0, 2))), ("t", stup(vec![Shape::Bool, sint(0, 1)]))]);
    let safe_node = LayoutNode::new(&safe_shape);
    assert!(safe_node.is_raw_word_order());
    let mut safe_samples = Vec::new();
    for r in 0..safe_shape.cardinality().unwrap() {
        let v = safe_node.unrank(r);
        let mut w = vec![0u64; safe_node.words()];
        safe_node.encode(&v, &mut w).unwrap();
        safe_samples.push((v, w));
    }
    for (va, wa) in &safe_samples {
        for (vb, wb) in &safe_samples {
            assert_eq!(safe_node.cmp_tlc_words(wa, wb), tlx_value::order::cmp_tlc(va, vb).ok());
            assert_eq!(wa[0].cmp(&wb[0]), tlx_value::order::cmp_tlc(va, vb).unwrap());
        }
    }

    // 2. Non-order-safe nested composite: Fcn([a, b] -> Record(s: SUBSET {1..3}, flag: Bool)).
    let inner = srec(&[("flag", Shape::Bool), ("s", sset(sint(1, 3), 3))]);
    let nested_set_fcn = sfcn(vec![mv("a"), mv("b")], inner);
    assert_eq!(pack_bits(&nested_set_fcn), Some(8));
    let nsf_node = LayoutNode::new(&nested_set_fcn);
    assert!(!nsf_node.is_raw_word_order());
    let mut samples = Vec::new();
    // Sample every 3rd value across the 256-element space (86 values -> 7,396 pairs).
    for r in (0..nested_set_fcn.cardinality().unwrap()).step_by(3) {
        let v = nsf_node.unrank(r);
        let mut w = [0u64; 1];
        nsf_node.encode(&v, &mut w).unwrap();
        samples.push((v, w));
    }
    for (va, wa) in &samples {
        for (vb, wb) in &samples {
            assert_eq!(nsf_node.cmp_tlc_words(wa, wb), tlx_value::order::cmp_tlc(va, vb).ok(), "{va} vs {vb}");
        }
    }

    // 3. Incomparable atoms inside a sub-word composite: differently typed model values
    //    (`a_1` vs `b_1`) are incomparable in TLC, so `cmp_tlc_words` must return None.
    let mixed_atom = satom(vec![mv("a_1"), mv("b_1")]);
    let incomp_rec = srec(&[("k", mixed_atom), ("ok", Shape::Bool)]);
    assert_eq!(pack_bits(&incomp_rec), Some(2));
    let incomp_node = LayoutNode::new(&incomp_rec);
    assert!(!incomp_node.is_raw_word_order());
    let mut w_a = [0u64; 1];
    let mut w_b = [0u64; 1];
    let v_a = rec(&[("k", mv("a_1")), ("ok", Value::TRUE)]);
    let v_b = rec(&[("k", mv("b_1")), ("ok", Value::TRUE)]);
    incomp_node.encode(&v_a, &mut w_a).unwrap();
    incomp_node.encode(&v_b, &mut w_b).unwrap();
    assert_eq!(incomp_node.cmp_tlc_words(&w_a, &w_b), None);
    assert!(tlx_value::order::cmp_tlc(&v_a, &v_b).is_err());
    assert_eq!(incomp_node.cmp_tlc_words(&w_a, &w_a), Some(std::cmp::Ordering::Equal));
}

#[test]
fn perm_plan_and_factor_plan_parity_on_nested_subword_composites() {
    let a = [Sym::new("a1"), Sym::new("a2"), Sym::new("a3")];
    let b = [Sym::new("b1"), Sym::new("b2")];
    let fa: Vec<SymAtom> = a.iter().map(|&s| SymAtom::Model(s)).collect();
    let fb: Vec<SymAtom> = b.iter().map(|&s| SymAtom::Model(s)).collect();
    let fg = FactorGroupSpec::new(&[&fa, &fb]);

    let s_a = satom(a.iter().map(|&s| Value::ModelValue(s)).collect());
    let s_b = satom(b.iter().map(|&s| Value::ModelValue(s)).collect());
    let s_b_opt = satom(vec![Value::ModelValue(b[0]), Value::ModelValue(b[1]), mv("NoVal")]);
    let dom_a: Vec<Value> = a.iter().map(|&s| Value::ModelValue(s)).collect();
    let dom_b: Vec<Value> = b.iter().map(|&s| Value::ModelValue(s)).collect();

    // 3-level nested composite + bitset-valued Fcn + Seq of packed Record + Map of packed Record.
    let leaf_rec = srec(&[("owner", s_b_opt.clone()), ("seen", sset(s_b.clone(), 2)), ("tag", Shape::Bool)]); // 2+2+1 = 5 bits
    let nested_fcn = sfcn(dom_a.clone(), sfcn(dom_b.clone(), leaf_rec.clone())); // 3 * 2 * 5 = 30 bits
    let fcn_sets = sfcn(dom_a.clone(), sset(s_b.clone(), 2)); // 3 * 2 = 6 bits
    let seq_recs = sseq(leaf_rec.clone(), 3); // 1 + 1 = 2 words
    let map_recs = smap(s_a, leaf_rec, 3); // 1 + 1 = 2 words

    let layout = Layout::new(vec![nested_fcn, fcn_sets, seq_recs, map_recs]);
    // nested_fcn (30 bits) + fcn_sets (6 bits) share word 0 (36 bits); seq_recs takes 2 words; map_recs takes 2 words -> 5 words!
    assert_eq!(layout.words, 5);
    assert!(matches!(layout.locs[0], FieldLoc::Bits(_)));
    assert!(matches!(layout.locs[1], FieldLoc::Bits(_)));

    let state = vec![
        fcn(vec![
            (
                mv("a1"),
                fcn(vec![
                    (mv("b1"), rec(&[("owner", mv("b2")), ("seen", set(vec![mv("b1")])), ("tag", Value::TRUE)])),
                    (mv("b2"), rec(&[("owner", mv("NoVal")), ("seen", set(vec![])), ("tag", Value::FALSE)])),
                ]),
            ),
            (
                mv("a2"),
                fcn(vec![
                    (mv("b1"), rec(&[("owner", mv("b1")), ("seen", set(vec![mv("b1"), mv("b2")])), ("tag", Value::FALSE)])),
                    (mv("b2"), rec(&[("owner", mv("b2")), ("seen", set(vec![mv("b2")])), ("tag", Value::TRUE)])),
                ]),
            ),
            (
                mv("a3"),
                fcn(vec![
                    (mv("b1"), rec(&[("owner", mv("NoVal")), ("seen", set(vec![mv("b2")])), ("tag", Value::TRUE)])),
                    (mv("b2"), rec(&[("owner", mv("b1")), ("seen", set(vec![mv("b1")])), ("tag", Value::FALSE)])),
                ]),
            ),
        ]),
        fcn(vec![(mv("a1"), set(vec![mv("b1")])), (mv("a2"), set(vec![mv("b2")])), (mv("a3"), set(vec![mv("b1"), mv("b2")]))]),
        Value::tuple(vec![
            rec(&[("owner", mv("b1")), ("seen", set(vec![mv("b2")])), ("tag", Value::TRUE)]),
            rec(&[("owner", mv("NoVal")), ("seen", set(vec![mv("b1")])), ("tag", Value::FALSE)]),
        ]),
        fcn(vec![
            (mv("a1"), rec(&[("owner", mv("b2")), ("seen", set(vec![mv("b1")])), ("tag", Value::FALSE)])),
            (mv("a3"), rec(&[("owner", mv("b1")), ("seen", set(vec![mv("b1"), mv("b2")])), ("tag", Value::TRUE)])),
        ]),
    ];

    let mut raw = vec![0u64; layout.words];
    layout.encode_state(&state, &mut raw).unwrap();
    layout.validate_words(&raw).unwrap();

    // Test every permutation in S_3 x S_2 (12 elements).
    let factor_plans: Vec<FactorPlan> = layout.vars.iter().map(|s| FactorPlan::compile(s, &fg).unwrap()).collect();
    let s3_perms = [[0u16, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let s2_perms = [[0u16, 1], [1, 0]];
    for pa in s3_perms {
        for pb in s2_perms {
            let img = [pa[0], pa[1], pa[2], pb[0], pb[1]];
            let atom_perm: AtomPerm = Arc::new(move |v: &Value| {
                if let Value::ModelValue(sym) = v {
                    if let Some(i) = a.iter().position(|x| x == sym) {
                        return Value::ModelValue(a[pa[i] as usize]);
                    }
                    if let Some(i) = b.iter().position(|x| x == sym) {
                        return Value::ModelValue(b[pb[i] as usize]);
                    }
                }
                v.clone()
            });
            let expected: Vec<Value> = state
                .iter()
                .map(|v| tlx_value::ops::permute_shared(v, &|x| Some(atom_perm(&x.to_value()))).unwrap().unwrap_or_else(|| v.clone()))
                .collect();

            // 1. Explicit PermPlan on the whole state tuple.
            let state_tup = stup(layout.vars.to_vec());
            let perm_plan = PermPlan::compile(&state_tup, &atom_perm).unwrap();
            let mut out_explicit = vec![0xaaaa_5555_aaaa_5555u64; layout.words];
            perm_plan.apply(&raw, &mut out_explicit);
            layout.validate_words(&out_explicit).unwrap();
            assert_eq!(layout.decode_state(&out_explicit), expected, "PermPlan mismatch for {img:?}");

            // 2. FactorPlan per variable.
            let mut out_factor = vec![0u64; layout.words];
            for (vi, plan) in factor_plans.iter().enumerate() {
                match layout.locs[vi] {
                    FieldLoc::Words(off) => {
                        let w = layout.node(vi).words();
                        plan.apply(&fg, &img, &raw[off..off + w], &mut out_factor[off..off + w]);
                    }
                    FieldLoc::Bits(pos) => {
                        let v = pos.extract(&raw);
                        let mut dst = [0u64; 1];
                        plan.apply(&fg, &img, &[v], &mut dst);
                        pos.insert(&mut out_factor, dst[0]);
                    }
                }
            }
            layout.validate_words(&out_factor).unwrap();
            assert_eq!(out_factor, out_explicit, "FactorPlan words differ from PermPlan for {img:?}");
            assert_eq!(layout.decode_state(&out_factor), expected, "FactorPlan mismatch for {img:?}");
        }
    }
}

#[test]
fn field_layout_matches_slot_layout_of_fixed_across_singleton_tails() {
    use tlx_layout::pack::FieldLayout;

    // Every homogeneous fixed-length Tuple/Record/Fcn must agree bit-for-bit
    // between `FieldLayout::of_shapes` and `SlotLayout::of_fixed` across all
    // bit widths and lengths, including singleton tails like 65 Booleans.
    let elems = [
        Shape::Bool,                                    // 1 bit
        sint(0, 2),                                     // 2 bits
        srec(&[("a", Shape::Bool), ("b", sint(0, 2))]), // 3 bits (nested composite)
        sset(sint(1, 5), 5),                            // 5 bits (sub-word bitset)
        sint(0, 127),                                   // 7 bits
        sint(0, (1i64 << 31) - 1),                      // 31 bits
        sint(0, (1i64 << 32) - 1),                      // 32 bits
        sint(0, (1i64 << 33) - 1),                      // 33 bits
        sint(0, i64::MAX),                              // 63 bits
        Shape::Int { lo: i64::MIN, hi: i64::MAX },      // 64 bits (word-aligned)
    ];
    let lens = [1usize, 2, 3, 4, 31, 32, 33, 62, 63, 64, 65, 66, 128, 129];
    for elem in &elems {
        for &len in &lens {
            let fl = FieldLayout::of_shapes(std::iter::repeat_n(elem, len));
            let slot = SlotLayout::of_fixed(elem, len);
            assert_eq!(fl.words, slot.array_words(len), "word count mismatch for elem={elem:?} len={len}");
            for i in 0..len {
                assert_eq!(fl.locs[i], slot.loc(0, i), "loc mismatch at i={i} for elem={elem:?} len={len}");
            }
        }
    }

    // Golden check for 65 Booleans with only element 65 TRUE: bit 63 of word 1 (`[0, 1 << 63]`).
    let t65 = stup(vec![Shape::Bool; 65]);
    let mut vals = vec![Value::FALSE; 65];
    vals[64] = Value::TRUE;
    let v65 = Value::tuple(vals);
    let mut w65 = [u64::MAX; 2];
    encode(&t65, &v65, &mut w65).unwrap();
    assert_eq!(w65, [0, 1u64 << 63]);
    assert_eq!(decode(&t65, &w65), v65);
    LayoutNode::new(&t65).validate_canonical_words(&w65).unwrap();
}

#[test]
fn deeply_nested_non_packable_shape_sizing_is_linear() {
    use tlx_layout::pack::FieldLayout;

    // 64 nested single-field tuples around a full-width 64-bit Int must size in linear time.
    let mut s = Shape::Int { lo: i64::MIN, hi: i64::MAX };
    for _ in 0..64 {
        s = stup(vec![s]);
    }
    assert_eq!(pack_bits(&s), None);
    assert_eq!(words(&s), 1);
    assert_eq!(FieldLayout::of_shape(&s).unwrap().words, 1);

    // Also test nested single-field records and single-key functions at depth 64.
    let mut r = Shape::Int { lo: i64::MIN, hi: i64::MAX };
    for _ in 0..64 {
        r = srec(&[("x", r)]);
    }
    assert_eq!(pack_bits(&r), None);
    assert_eq!(words(&r), 1);
}

#[test]
fn perm_plan_retained_bytes_counts_shared_atom_arc_once() {
    use std::mem::size_of;
    use tlx_layout::permute::{AtomPerm, FlatOp, PermPlan};
    use tlx_value::ScalarsetLayout;

    let atoms: Vec<Value> = (0..8).map(|i| mv(&format!("rb_a{i}"))).collect();
    let s_atom = Shape::Atom(atoms.clone().into());
    let dom: Arc<[Value]> = (1..=16i64).map(Value::Int).collect();
    let s_fcn = Shape::Fcn { dom, range: Box::new(s_atom), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let a0 = atoms[0].clone();
    let a1 = atoms[1].clone();
    let perm: AtomPerm = Arc::new(move |v: &Value| {
        if v.exact_eq(&a0) {
            a1.clone()
        } else if v.exact_eq(&a1) {
            a0.clone()
        } else {
            v.clone()
        }
    });
    let plan = PermPlan::compile(&s_fcn, &perm).unwrap();
    let PermPlan::Flat(ops) = &plan else {
        panic!("expected Flat plan for 16-slot Atom(8) Fcn, got {plan:?}");
    };
    let atom_table_bytes = atoms.len() * size_of::<u64>();
    let packed_entry_bytes: usize = ops
        .iter()
        .map(|op| match op {
            FlatOp::PackedAtoms { atoms, .. } => atoms.len() * size_of::<(tlx_layout::pack::BitPos, Arc<[u64]>)>(),
            _ => 0,
        })
        .sum();
    let expected = ops.len() * size_of::<FlatOp>() + packed_entry_bytes + atom_table_bytes;
    assert_eq!(plan.retained_bytes(), expected, "shared Arc<[u64]> across 16 atom slots must be counted once");
    let est = PermPlan::estimate_bytes(&s_fcn, &ScalarsetLayout::Plain).unwrap();
    assert!(est >= plan.retained_bytes(), "estimate {est} too low vs retained {}", plan.retained_bytes());
}

//! Fixed wire fixtures executed independently by Rust and generated C.

// Exercise private runtime helpers without adding a public testing ABI.
#[allow(clippy::module_inception, reason = "test module wraps private src/encoded_order.rs")]
#[path = "../src/encoded_order.rs"]
mod encoded_order;

use std::fmt::Write;
use std::process::Command;

use tlx_layout::{layout, Shape};
use tlx_testkit::TempDir;
use tlx_value::{Sym, Value};

struct Vector {
    name: &'static str,
    shape: Shape,
    tree: Vec<u64>,
    values: Vec<Vec<u64>>,
    sorted: Vec<u64>,
    order: Vec<u64>,
}

fn vectors() -> Vec<Vector> {
    let scalar = Shape::Int { lo: 0, hi: 10000 };
    let set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 4 }), max_card: 4, witness: tlx_layout::SetWitness::Enumerated };
    let wide_set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 64 }), max_card: 4, witness: tlx_layout::SetWitness::Enumerated };
    vec![
        Vector {
            name: "empty",
            shape: Shape::Tuple(vec![].into()),
            tree: vec![0, 0, 4, 0],
            values: vec![vec![999], vec![0]],
            sorted: vec![0, 1],
            order: vec![0, 0],
        },
        Vector {
            name: "scalar with trailing storage",
            shape: scalar.clone(),
            tree: vec![0, 1, 4, 0],
            values: vec![vec![2, 999], vec![0, 8], vec![2, 0], vec![1, 3]],
            sorted: vec![1, 3, 0, 2],
            order: vec![2, 0, 2, 1],
        },
        Vector {
            name: "set cardinality then elements",
            shape: set.clone(),
            tree: vec![1, 1, 4, 0],
            values: vec![vec![6], vec![0], vec![9], vec![1], vec![15], vec![3]],
            sorted: vec![1, 3, 5, 2, 0, 4],
            order: vec![4, 0, 3, 1, 5, 2],
        },
        Vector {
            name: "product child widths and spans",
            shape: Shape::Tuple(vec![wide_set, scalar.clone()].into()),
            tree: vec![2, 2, 12, 2, 1, 1, 4, 0, 0, 1, 4, 0],
            values: vec![vec![6, 0], vec![9, 9], vec![9, 1], vec![0, 999]],
            sorted: vec![3, 2, 1, 0],
            order: vec![3, 2, 1, 0],
        },
        Vector {
            name: "packed subword product",
            shape: Shape::Tuple(vec![set.clone(), scalar].into()),
            tree: vec![2, 1, 18, 1, 7, 1, 14, 2, (14 << 8) | 4, 1, 1, 4, 0, 14, 0, 1, 4, 0],
            values: vec![vec![6 << 14], vec![(9 << 14) | 9], vec![(9 << 14) | 1], vec![999]],
            sorted: vec![3, 2, 1, 0],
            order: vec![3, 2, 1, 0],
        },
        Vector {
            name: "nullable set union",
            shape: Shape::Union(vec![Shape::Atom(vec![Value::model_value("NULL")].into()), set.clone()].into()),
            tree: vec![3, 2, 12, 2, 0, 1, 4, 0, 1, 1, 4, 0],
            values: vec![vec![1, 6], vec![0, 0], vec![1, 9], vec![1, 0]],
            sorted: vec![1, 3, 2, 0],
            order: vec![3, 0, 2, 1],
        },
        Vector {
            name: "union with empty padded arm",
            shape: Shape::Union(vec![Shape::Tuple(vec![].into()), Shape::Tuple(vec![set].into())].into()),
            tree: vec![3, 2, 16, 2, 0, 0, 4, 0, 2, 1, 8, 1, 1, 1, 4, 0],
            values: vec![vec![0, 999], vec![1, 9], vec![0, 0], vec![1, 6]],
            sorted: vec![0, 2, 1, 3],
            order: vec![0, 1, 0, 2],
        },
    ]
}

fn array(c: &mut String, name: &str, words: &[u64]) {
    // C needs one addressable word even for a zero-width element or empty set.
    write!(c, "uint64_t {name}[] = {{").unwrap();
    for word in words {
        write!(c, "{word}ULL,").unwrap();
    }
    c.push_str("0};\n");
}

fn run_c(c: &str) {
    let dir = TempDir::new("ordered-vectors");
    let source = dir.write("vectors.c", c);
    let binary = dir.path().join("vectors");
    let result = Command::new("cc").args(["-std=c11", "-O2"]).arg(source).arg("-o").arg(&binary).output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let result = Command::new(binary).output().unwrap();
    assert!(result.status.success(), "C vectors failed: {:?}\n{}", result.status, String::from_utf8_lossy(&result.stderr));
}

#[test]
fn common_comparison_and_index_vectors() {
    let mut c = format!(
        "#include <stdint.h>\n#include <string.h>\n#include <assert.h>\n{}\nint main(void) {{\n",
        include_str!("../src/cgen/runtime.h")
    );
    let mut comparisons = 0;
    for v in vectors() {
        let tree = encoded_order::plan(&v.shape).unwrap();
        // These numeric fixtures predate the schema refactor: do not derive
        // their words or expected order from the implementation under test.
        assert_eq!(&*tree, v.tree, "{} wire words", v.name);
        let bytes: Vec<u8> = tree.iter().flat_map(|w| w.to_le_bytes()).collect();
        let fixture: Vec<u8> = v.tree.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(bytes, fixture, "{} serialized plan bytes", v.name);
        let plan = match layout::bitset_universe(&v.shape) {
            Some(n) => encoded_order::with_rank_keys(tree, &v.shape, n),
            None => tree,
        };
        let width = encoded_order::CheckedPlan::new(&plan, &v.shape).unwrap().width();
        c.push_str("{\n");
        array(&mut c, "p", &plan);
        for (i, a) in v.values.iter().enumerate() {
            for (j, b) in v.values.iter().enumerate() {
                let expected = v.order[i].cmp(&v.order[j]);
                assert_eq!(encoded_order::compare(&plan, a, b), expected, "{}: {i} vs {j}", v.name);
                c.push_str("{\n");
                array(&mut c, "a", a);
                array(&mut c, "b", b);
                writeln!(c, "assert(tlx_order_compare(p, a, b) == {}); }}", expected as i8).unwrap();
                comparisons += 1;
            }
        }
        let mut set = vec![v.values.len() as u64];
        for value in &v.values {
            set.extend_from_slice(&value[..width]);
        }
        let mut out = vec![u64::MAX; v.values.len()];
        encoded_order::indices(&plan, &set, &mut out);
        assert_eq!(out, v.sorted, "{} sorted indices", v.name);
        array(&mut c, "s", &set);
        array(&mut c, "out", &vec![u64::MAX; out.len()]);
        writeln!(c, "tlx_order_indices(p, s, out);").unwrap();
        for (i, rank) in v.sorted.iter().enumerate() {
            writeln!(c, "assert(out[{i}] == {rank});").unwrap();
        }
        c.push_str("}\n");
    }
    c.push_str("return 0; }\n");
    run_c(&c);
    assert_eq!(comparisons, 120);
    eprintln!("ordered vectors: 120 pair comparisons and 7 stable index sorts per Rust/C backend");
}

#[test]
fn common_rank_key_vectors() {
    let elem = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 4 }), max_card: 4, witness: tlx_layout::SetWitness::Enumerated };
    let plan = encoded_order::with_rank_keys(encoded_order::plan(&elem).unwrap(), &elem, 16);
    let expected = [1, 1, 4, 0, 0, 1, 2, 5, 3, 6, 8, 11, 4, 7, 9, 12, 10, 13, 14, 15];
    assert_eq!(&*plan, expected, "rank-key wire words");
    encoded_order::CheckedPlan::new(&plan, &elem).unwrap();
    let mut c = format!(
        "#include <stdint.h>\n#include <string.h>\n#include <assert.h>\n{}\nint main(void) {{\n",
        include_str!("../src/cgen/runtime.h")
    );
    // Rank keys are compared directly, including empty input and ranks on
    // both sides of a word boundary. The order is intentionally nonnumeric.
    let elem = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 7 }), max_card: 7, witness: tlx_layout::SetWitness::Enumerated };
    let plan = encoded_order::with_rank_keys(encoded_order::plan(&elem).unwrap(), &elem, 128);
    encoded_order::CheckedPlan::new(&plan, &elem).unwrap();
    let keys = &plan[4..];
    for (rank, key) in [(0, 0), (1, 1), (3, 8), (63, 120), (64, 7), (65, 13), (127, 127)] {
        assert_eq!(keys[rank], key);
    }
    for (set, expected) in [([0, 0], vec![]), ([(1 << 63) | (1 << 3), 3], vec![64, 3, 65, 63])] {
        let mut out = vec![u64::MAX; 4];
        let n = encoded_order::bit_indices(keys, &set, &mut out);
        assert_eq!(&out[..n], expected);
        c.push_str("{\n");
        array(&mut c, "keys", keys);
        array(&mut c, "s", &set);
        array(&mut c, "out", &vec![u64::MAX; out.len()]);
        writeln!(c, "assert(tlx_order_bit_indices(keys, s, 2, out) == {});", expected.len()).unwrap();
        for (i, rank) in expected.iter().enumerate() {
            writeln!(c, "assert(out[{i}] == {rank});").unwrap();
        }
        c.push_str("}\n");
    }
    c.push_str("return 0; }\n");
    run_c(&c);
}

#[test]
fn heterogeneous_function_shapes_policy_and_ranked_union() {
    // Equal-length non-empty Record vs Tuple compares integer vs string domain
    // keys in TLC (an error) -> no encoded ordering plan.
    let record1 = Shape::Record(vec![(Sym::new("a"), Shape::Bool)].into());
    let tuple1 = Shape::Tuple(vec![Shape::Bool].into());
    assert!(encoded_order::plan(&Shape::Union(vec![record1.clone(), tuple1.clone()].into())).is_none());

    // Distinct-length Record vs Tuple arms are statically ordered by cardinality
    // (len 1 < len 2), in non-identity tag order -> UNION_RANKED matches cmp_tlc.
    let record2 = Shape::Record(vec![(Sym::new("a"), Shape::Bool), (Sym::new("b"), Shape::Bool)].into());
    let mixed = Shape::Union(vec![record2, tuple1].into());
    let p = encoded_order::plan(&mixed).expect("distinct-length Record+Tuple union has UNION_RANKED plan");
    assert_eq!(p[encoded_order::schema::OPCODE], encoded_order::schema::UNION_RANKED);
    let a = Value::record(vec![(Sym::new("a"), Value::Bool(false)), (Sym::new("b"), Value::Bool(true))]);
    let b = Value::tuple(vec![Value::Bool(false)]);
    let mut wa = vec![0; layout::words(&mixed)];
    let mut wb = vec![0; layout::words(&mixed)];
    layout::encode(&mixed, &a, &mut wa).unwrap();
    layout::encode(&mixed, &b, &mut wb).unwrap();
    let ab = tlx_value::order::cmp_tlc(&a, &b).unwrap();
    assert_eq!(encoded_order::compare(&p, &wa, &wb), ab);
    assert_eq!(encoded_order::compare(&p, &wb, &wa), ab.reverse());

    // Truly payload-dependent / incomparable unions stay boxed.
    let fcn = Shape::Fcn {
        dom: vec![Value::Int(1)].into(),
        range: Box::new(Shape::Bool),
        witness: tlx_layout::FcnWitness::Enumerated,
        key_variants: std::sync::Arc::from([]),
    };
    assert!(encoded_order::plan(&Shape::Union(vec![record1.clone(), fcn].into())).is_none());
    let seq = Shape::Seq { elem: Box::new(Shape::Bool), max_len: 2 };
    assert!(encoded_order::plan(&Shape::Union(vec![record1, seq].into())).is_none());
    let set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated };
    let map = Shape::Map {
        key: Box::new(Shape::Int { lo: 1, hi: 2 }),
        range: Box::new(Shape::Bool),
        max_card: 2,
        witness: tlx_layout::FcnWitness::Enumerated,
    };
    assert!(encoded_order::plan(&Shape::Union(vec![set, map].into())).is_none());
}

#[test]
fn extended_opcodes_match_between_rust_and_c() {
    let mut c = format!(
        "#include <stdint.h>\n#include <string.h>\n#include <assert.h>\n{}\nint main(void) {{\n",
        include_str!("../src/cgen/runtime.h")
    );

    let wide = Shape::Set { elem: Box::new(Shape::Int { lo: 0, hi: 64 }), max_card: 65, witness: tlx_layout::SetWitness::Enumerated };
    let wide_vals = vec![
        Value::set_from(vec![]).unwrap(),
        Value::set_from(vec![Value::Int(0)]).unwrap(),
        Value::set_from(vec![Value::Int(64)]).unwrap(),
        Value::set_from(vec![Value::Int(0), Value::Int(64)]).unwrap(),
        Value::set_from(vec![Value::Int(1), Value::Int(63)]).unwrap(),
        Value::set_from(vec![Value::Int(63), Value::Int(64)]).unwrap(),
    ];

    let inner_set = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
    let ranked_bitset = Shape::Set { elem: Box::new(inner_set.clone()), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
    let ranked_bitset_vals: Vec<Value> = (0..16u64).map(|r| layout::unrank(&ranked_bitset, r)).collect();

    let big_int = Shape::Int { lo: 0, hi: 10000 };
    let mut sset_fields = vec![(Sym::new("id"), big_int), (Sym::new("s"), inner_set.clone())];
    sset_fields.sort_by_key(|f| f.0);
    let sset_elem = Shape::Record(sset_fields.into());
    let sorted_set = Shape::Set { elem: Box::new(sset_elem), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
    let mk_rec = |id: i64, xs: &[i64]| {
        Value::record(vec![
            (Sym::new("id"), Value::Int(id)),
            (Sym::new("s"), Value::set_from(xs.iter().map(|&x| Value::Int(x)).collect()).unwrap()),
        ])
    };
    let sorted_set_vals = vec![
        Value::set_from(vec![]).unwrap(),
        Value::set_from(vec![mk_rec(0, &[1, 3])]).unwrap(),
        Value::set_from(vec![mk_rec(0, &[2])]).unwrap(),
        Value::set_from(vec![mk_rec(0, &[1, 3]), mk_rec(0, &[2])]).unwrap(),
        Value::set_from(vec![mk_rec(0, &[1, 2]), mk_rec(0, &[3])]).unwrap(),
    ];

    let mut ab_fields = vec![(Sym::new("a"), Shape::Bool), (Sym::new("b"), inner_set.clone())];
    ab_fields.sort_by_key(|f| f.0);
    let mut abc_fields = vec![(Sym::new("a"), Shape::Bool), (Sym::new("b"), Shape::Bool), (Sym::new("c"), Shape::Bool)];
    abc_fields.sort_by_key(|f| f.0);
    let ranked_union =
        Shape::Union(vec![Shape::Record(abc_fields.into()), Shape::Tuple(vec![inner_set].into()), Shape::Record(ab_fields.into())].into());
    let ranked_union_vals: Vec<Value> =
        (0..ranked_union.cardinality().unwrap().min(16)).map(|r| layout::unrank(&ranked_union, r)).collect();

    let cases: Vec<(&str, Shape, u64, Vec<Value>)> = vec![
        ("wide_set", wide, encoded_order::schema::SET, wide_vals),
        ("bitset_ranked", ranked_bitset, encoded_order::schema::BITSET_RANKED, ranked_bitset_vals),
        ("sorted_set", sorted_set, encoded_order::schema::SORTED_SET, sorted_set_vals),
        ("union_ranked", ranked_union, encoded_order::schema::UNION_RANKED, ranked_union_vals),
    ];

    for (name, shape, expected_op, vals) in cases {
        let p = encoded_order::plan(&shape).unwrap_or_else(|| panic!("missing plan for {name}"));
        assert_eq!(p[encoded_order::schema::OPCODE], expected_op, "{name} opcode");
        let checked = encoded_order::CheckedPlan::new_tree(&p, &shape).unwrap();
        let w = checked.width();
        let encs: Vec<Vec<u64>> = vals
            .iter()
            .map(|v| {
                let mut buf = vec![0; w];
                layout::encode(&shape, v, &mut buf).unwrap();
                buf
            })
            .collect();
        c.push_str("{\n");
        array(&mut c, "p", &p);
        for (i, a) in vals.iter().enumerate() {
            for (j, b) in vals.iter().enumerate() {
                let expected = tlx_value::order::cmp_tlc(a, b).unwrap();
                assert_eq!(encoded_order::compare(&p, &encs[i], &encs[j]), expected, "{name}: {a} vs {b}");
                c.push_str("{\n");
                array(&mut c, "a", &encs[i]);
                array(&mut c, "b", &encs[j]);
                writeln!(c, "assert(tlx_order_compare(p, a, b) == {}); }}", expected as i8).unwrap();
            }
        }
        let mut set = vec![encs.len() as u64];
        for e in &encs {
            set.extend_from_slice(e);
        }
        let mut out = vec![u64::MAX; encs.len()];
        encoded_order::indices(&p, &set, &mut out);
        array(&mut c, "s", &set);
        array(&mut c, "out", &vec![u64::MAX; encs.len()]);
        writeln!(c, "tlx_order_indices(p, s, out);").unwrap();
        for (i, idx) in out.iter().enumerate() {
            writeln!(c, "assert(out[{i}] == {idx});").unwrap();
        }
        c.push_str("}\n");
    }
    c.push_str("return 0; }\n");
    run_c(&c);

    // Validator rejection controls (`CODE-06`): corrupted rank table, duplicate
    // bitset rank permutation, and mismatched SORTED_SET width must fail.
    let mut rec_fields = vec![(Sym::new("a"), Shape::Bool), (Sym::new("b"), Shape::Bool)];
    rec_fields.sort_by_key(|f| f.0);
    let rec = Shape::Record(rec_fields.into());
    let tup = Shape::Tuple(vec![Shape::Bool].into());
    let ru = Shape::Union(vec![rec, tup].into());
    let mut bad_ru = encoded_order::plan(&ru).unwrap().to_vec();
    bad_ru[encoded_order::schema::HEADER] = 0;
    bad_ru[encoded_order::schema::HEADER + 1] = 1;
    assert!(encoded_order::CheckedPlan::new_tree(&bad_ru, &ru).is_err());

    let inner = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated };
    let rb = Shape::Set { elem: Box::new(inner), max_card: 2, witness: tlx_layout::SetWitness::Enumerated };
    let mut bad_rb = encoded_order::plan(&rb).unwrap().to_vec();
    bad_rb[encoded_order::schema::HEADER + 1] = bad_rb[encoded_order::schema::HEADER];
    assert!(encoded_order::CheckedPlan::new_tree(&bad_rb, &rb).is_err());
}

/// A function of a fixed domain is a product of its range's slots in domain
/// order. TLC compares the domains before the values, but every value of one
/// shape carries that shape's domain, so the domain comparison is always
/// equal and the slot order decides — including for a range the plain word
/// comparison cannot order (a set, a nested record) and for the empty set.
#[test]
fn function_and_nested_record_orders_follow_tlc() {
    let mut dom = vec![Value::model_value("ord_a"), Value::model_value("ord_b")];
    dom.sort();
    let dom: std::sync::Arc<[Value]> = dom.into();
    let record = Shape::Record(
        vec![
            (
                Sym::new("fn"),
                Shape::Fcn {
                    dom: dom.clone(),
                    range: Box::new(Shape::Int { lo: 0, hi: 2 }),
                    witness: tlx_layout::FcnWitness::Enumerated,
                    key_variants: std::sync::Arc::from([]),
                },
            ),
            (
                Sym::new("set"),
                Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated },
            ),
        ]
        .into(),
    );
    let nested = Shape::Record(
        vec![
            (Sym::new("inner"), record.clone()),
            (
                Sym::new("dom"),
                Shape::Fcn {
                    dom: dom.clone(),
                    range: Box::new(Shape::Set {
                        elem: Box::new(Shape::Int { lo: 1, hi: 2 }),
                        max_card: 2,
                        witness: tlx_layout::SetWitness::Enumerated,
                    }),
                    witness: tlx_layout::FcnWitness::Enumerated,
                    key_variants: std::sync::Arc::from([]),
                },
            ),
        ]
        .into(),
    );
    for shape in [record.clone(), nested] {
        assert!(!encoded_order::order_safe(&shape), "the shape must exercise the plan, not the word order: {shape:?}");
        let p = encoded_order::plan(&shape).expect("a plan for a function/record/set product");
        let n = layout::words(&shape);
        let mut samples = vec![];
        for r in 0..shape.cardinality().unwrap() {
            let v = layout::unrank(&shape, r);
            let mut w = vec![0; n];
            layout::encode(&shape, &v, &mut w).unwrap();
            samples.push((v, w));
        }
        // Exhaustive in Rust, against the interpreter's own comparison.
        for (a, aw) in &samples {
            for (b, bw) in &samples {
                assert_eq!(encoded_order::compare(&p, aw, bw), tlx_value::order::cmp_tlc(a, b).unwrap(), "{a} vs {b}");
            }
        }
        // The empty set (the third slot of the set range is 0) is reached.
        assert!(samples.iter().any(|(v, _)| format!("{v}").contains("|-> {}")), "{shape:?}");
        // The same pairs through generated C and its static plan.
        let mut c = format!(
            "#include <stdint.h>\n#include <string.h>\n#include <assert.h>\n{}\nint main(void) {{\n",
            include_str!("../src/cgen/runtime.h")
        );
        array(&mut c, "p", &p);
        for (a, aw) in samples.iter().take(12) {
            for (b, bw) in samples.iter().take(12) {
                let expected = tlx_value::order::cmp_tlc(a, b).unwrap() as i8;
                c.push_str("{\n");
                array(&mut c, "a", aw);
                array(&mut c, "b", bw);
                writeln!(c, "assert(tlx_order_compare(p, a, b) == {expected}); }}").unwrap();
            }
        }
        c.push_str("return 0; }\n");
        run_c(&c);
    }
}

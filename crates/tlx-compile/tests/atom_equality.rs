//! Constant comparisons of a mixed atom universe stay native while preserving
//! errors for differently typed model values (including unreachable shapes),
//! and equality of encoded values stays native where TLC's comparison of the
//! two kinds is total (a union arm-wise, a record against a tuple).
use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_layout::Shape;
use tlx_testkit::diff::{expr_kinds, DiffReport, Harness};
use tlx_testkit::module;
use tlx_value::{Sym, Value};

#[test]
fn mixed_atom_constant_equality_is_native_and_checks_types() {
    let src = module(
        "AtomEquality",
        r#"CONSTANTS A, B, C, U
VARIABLE x
Init == x = A
Next == UNCHANGED x
Same == x = A
Reverse == A = x
OtherType == x = C
Untyped == x = U
String == x = "text"
"#,
    );
    let cfg = "CONSTANTS A = T_a B = T_b C = S_c U = plain\nINIT Init\nNEXT Next\nINVARIANTS Same Reverse OtherType Untyped String\n";
    let mut values: Vec<_> = ["T_a", "T_b", "S_c", "plain"].into_iter().map(|s| Value::ModelValue(Sym::new(s))).collect();
    values.push(Value::str("text"));
    values.sort();
    let h = Harness::with_shapes(&src, cfg, vec![Shape::Atom(Arc::from(values.clone()))]);
    assert!(h.not_native().is_empty(), "constant atom equality needs host regions: {:?}", h.not_native());
    let mut report = DiffReport::default();
    for value in values {
        h.check_state(&[value], &mut report);
    }
    report.assert_ok("atom equality");
    let (ir, native) = report.totals();
    assert_eq!(native.unsupported, 0, "{}", report.render());
    assert!(ir.agree > 0 && native.agree > 0 && ir.both_fail > 0 && native.both_fail > 0, "{}", report.render());
}

/// The IR kinds of the invariant `name`: a boxed operation (`ValOp`,
/// `Interp`) would become a host region in the generated C.
fn kinds(h: &Harness, name: &str) -> BTreeSet<&'static str> {
    let mut kinds = BTreeSet::new();
    for p in &h.invariants {
        if &*p.name == name {
            expr_kinds(&p.body, &mut kinds);
        }
    }
    kinds
}

/// A boxed node is what a host region is made of: `Eq` over two encoded
/// operands is a word comparison in the generated C, a `ValOp` or `Interp`
/// node is a region.
fn assert_not_boxed(h: &Harness, names: &[&str]) {
    for name in names {
        let k = kinds(h, name);
        assert!(!k.contains("ValOp") && !k.contains("Interp"), "{name} is boxed: {k:?}\n{}", h.dump(name));
    }
}

/// A variable holding either `<<>>` or a record: one union of a record arm
/// and an empty-tuple arm. TLC compares two of its values arm-wise (an
/// equal arm index compares the payload, a different one is `false`).
#[test]
fn union_of_record_and_empty_tuple_equality_is_native() {
    let src = module(
        "UnionRecordTupleEquality",
        r#"VARIABLE x
Init == x = <<>>
Next == x' = [a |-> 1, b |-> 2]
AsEmpty == x = <<>>
AsRecord == x = [a |-> 1, b |-> 2]
Mirror == <<>> = x
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS AsEmpty AsRecord Mirror\n";
    let record = Shape::Record(Arc::from(vec![(Sym::new("a"), Shape::Int { lo: 1, hi: 1 }), (Sym::new("b"), Shape::Int { lo: 2, hi: 2 })]));
    let union = Shape::Union(Arc::from(vec![record, Shape::Tuple(Arc::from(Vec::new()))]));
    let h = Harness::with_shapes(&src, cfg, vec![union]);
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    assert_not_boxed(&h, &["AsEmpty", "AsRecord", "Mirror"]);
    for name in ["AsEmpty", "AsRecord", "Mirror"] {
        assert!(kinds(&h, name).contains("Eq"), "{name} lost its encoded equality: {}", h.dump(name));
    }
    let record = record_value(&[("a", 1), ("b", 2)]);
    let mut report = DiffReport::default();
    for value in [Value::tuple(Vec::new()), record] {
        h.check_state(&[value], &mut report);
    }
    report.assert_ok("union equality");
    let (ir, native) = report.totals();
    assert_eq!(native.unsupported, 0, "{}", report.render());
    assert!(ir.agree > 0 && native.agree > 0, "{}", report.render());
}

/// A tuple compared with a union of records: no arm holds a tuple, so the
/// comparison is `false` for every pair and the encodings need no join.
#[test]
fn tuple_against_a_union_of_records_is_native() {
    let src = module(
        "TupleUnionEquality",
        r#"VARIABLES t, h
Init == t = <<1, 2>> /\ h = [a |-> 1]
Next == \/ t' = t /\ h' = [b |-> 2]
        \/ UNCHANGED <<t, h>>
TupleFirst == t = h
UnionFirst == h = t
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS TupleFirst UnionFirst\n";
    let tuple = Shape::Tuple(Arc::from(vec![Shape::Int { lo: 1, hi: 2 }, Shape::Int { lo: 1, hi: 2 }]));
    let union = Shape::Union(Arc::from(vec![
        Shape::Record(Arc::from(vec![(Sym::new("a"), Shape::Int { lo: 1, hi: 1 })])),
        Shape::Record(Arc::from(vec![(Sym::new("b"), Shape::Int { lo: 2, hi: 2 })])),
    ]));
    let h = Harness::with_shapes(&src, cfg, vec![tuple, union]);
    assert!(h.not_native().is_empty(), "{:?}", h.not_native());
    assert_not_boxed(&h, &["TupleFirst", "UnionFirst"]);
    let mut report = h.run_reachable(6);
    h.run_random(&mut tlx_testkit::Rng::new(4411), 60, &mut report);
    report.assert_ok("tuple against a union");
    let (_, native) = report.totals();
    assert_eq!(native.unsupported, 0, "{}", report.render());
    assert!(native.agree > 0, "{}", report.render());
}

/// Two kinds with no common value still evaluate *both* operands: TLC
/// reports an error inside either of them, so a comparison that answers
/// without looking at the values must keep it (`f[3]` is outside its
/// domain, `g[f[3]]` fails before the comparison does).
#[test]
fn disjoint_kinds_evaluate_both_operands() {
    let src = module(
        "DisjointKindEquality",
        r#"EXTENDS Naturals
VARIABLES f, g, h
Init == f = <<1, 2>> /\ g = <<[a |-> 1], [a |-> 1]>> /\ h = <<1, 2>>
Next == UNCHANGED <<f, g, h>>
Found == g[1] = h
Missing == g[f[3]] = h
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS Found Missing\n";
    let ints = Shape::Tuple(Arc::from(vec![Shape::Int { lo: 1, hi: 2 }, Shape::Int { lo: 1, hi: 2 }]));
    let record = Shape::Record(Arc::from(vec![(Sym::new("a"), Shape::Int { lo: 1, hi: 1 })]));
    let g = Shape::Tuple(Arc::from(vec![record.clone(), record]));
    let harness = Harness::with_shapes(&src, cfg, vec![ints.clone(), g, ints.clone()]);
    let ints_value = || Value::tuple(vec![Value::Int(1), Value::Int(2)]);
    let mut report = DiffReport::default();
    harness
        .check_state(&[ints_value(), Value::tuple(vec![record_value(&[("a", 1)]), record_value(&[("a", 1)])]), ints_value()], &mut report);
    report.assert_ok("disjoint kinds");
    let (ir, native) = report.totals();
    // `g[f[3]]` is outside the domain: both tiers report the error.
    assert!(ir.both_fail > 0 && native.both_fail > 0, "{}", report.render());
    assert!(ir.agree > 0 && native.agree > 0, "{}", report.render());
    assert_not_boxed(&harness, &["Found", "Missing"]);
}

/// A record of integer fields (TLC order of the names).
fn record_value(fields: &[(&str, i64)]) -> Value {
    Value::record(fields.iter().map(|(n, v)| (Sym::new(n), Value::Int(*v))).collect())
}

/// A tuple tested for membership in a *sorted* set of records (its element
/// shape has no bitset universe, so the elements are a sorted array). The
/// comparison can never fail and is never true, but the element cannot be
/// re-encoded into the record's encoding either: the tiers have to agree
/// with the interpreter all the same (the guard that keeps membership
/// boxed is `shapes_comparable`, which does not cover this pair).
#[test]
fn tuple_in_a_sorted_record_set_agrees_with_the_interpreter() {
    let src = module(
        "SortedRecordSetMembership",
        r#"EXTENDS Naturals
VARIABLES x, s
Init == x = <<1, 2>> /\ s = {[a |-> i] : i \in 1..5000}
Next == UNCHANGED <<x, s>>
Member == x \in s
Absent == <<3, 4>> \in s
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS Member Absent\n";
    let tuple = Shape::Tuple(Arc::from(vec![Shape::Int { lo: 1, hi: 4 }, Shape::Int { lo: 1, hi: 4 }]));
    let record = Shape::Record(Arc::from(vec![(Sym::new("a"), Shape::Int { lo: 1, hi: 5000 })]));
    let set = Shape::Set { elem: Box::new(record), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
    let h = Harness::with_shapes(&src, cfg, vec![tuple, set]);
    let mut report = DiffReport::default();
    h.check_state(
        &[
            Value::tuple(vec![Value::Int(1), Value::Int(2)]),
            Value::set_from(vec![record_value(&[("a", 1)]), record_value(&[("a", 2)])]).expect("set"),
        ],
        &mut report,
    );
    report.assert_ok("tuple in a sorted record set");
    let (ir, native) = report.totals();
    assert_eq!(ir.wrong + native.wrong + ir.unsupported, 0, "{}", report.render());
    assert!(ir.agree > 0, "{}", report.render());
}

/// Force a Dyn state slot so layout inference cannot specialize the fixture away.
/// The harness runs each predicate against the interpreter, closure executor
/// and a native library loaded without a host-region table.
#[test]
fn dynamic_scalar_predicates_execute_without_host_regions() {
    let mut body = String::from(
        r#"EXTENDS Integers
VARIABLES x, i, b, s
Init == x = 0 /\ i = 0 /\ b = TRUE /\ s = {}
Next == UNCHANGED <<x, i, b, s>>
"#,
    );
    let mut cfg = String::from("INIT Init\nNEXT Next\nINVARIANTS");
    let predicates = [
        "x = i",
        "i = x",
        "x # i",
        "i # x",
        "x < i",
        "i < x",
        "x <= i",
        "i <= x",
        "x > i",
        "i > x",
        "x >= i",
        "i >= x",
        r"x \in i..(i+2)",
        r"x \in 1..5",
        r"x \in Nat",
        r"x \in Int",
        r"x \in s",
        r"x \notin s",
        "x = b",
        "b = x",
        "x # b",
        "b # x",
    ];
    for (index, expr) in predicates.iter().enumerate() {
        body.push_str(&format!("P{index} == {expr}\n"));
        cfg.push_str(&format!(" P{index}"));
    }
    let int = Shape::Int { lo: -8, hi: 8 };
    let shapes = vec![
        Shape::Dyn,
        int.clone(),
        Shape::Bool,
        Shape::Set { elem: Box::new(int), max_card: 3, witness: tlx_layout::SetWitness::Enumerated },
    ];
    let h = Harness::with_shapes(&module("DynamicScalar", &body), &cfg, shapes);
    assert!(h.native.invariants.iter().all(|&native| native), "{:?}", h.not_native());
    assert_eq!(h.lib.as_ref().unwrap().n_regions(), 0);
    for x in [
        Value::Int(-7),
        Value::Int(0),
        Value::Int(3),
        Value::Bool(false),
        Value::Bool(true),
        Value::str("abc"),
        Value::ModelValue(Sym::new("a_1")),
        Value::ModelValue(Sym::new("m")),
    ] {
        let mut report = DiffReport::default();
        h.check_state(
            &[x.clone(), Value::Int(-7), Value::Bool(true), Value::set_from(vec![Value::Int(-7), Value::Int(3)]).unwrap()],
            &mut report,
        );
        report.assert_ok("dynamic scalar");
        for (index, expr) in predicates.iter().enumerate() {
            let comparable = if expr.contains('b') { matches!(x, Value::Bool(_)) } else { matches!(x, Value::Int(_)) };
            if comparable {
                let (ir, native) = report.tallies[&format!("invariant P{index}")];
                assert_eq!((ir.agree, native.agree), (1, 1), "{x:?} {expr}\n{}", report.render());
            }
        }
    }
}

/// `Shape::Dyn` integer & boolean conversion (`IF dyn THEN ...`, `dyn /\ TRUE`,
/// `dyn + 1`) and scalar equality (`dyn = 5`, `5 = dyn`, `dyn = TRUE`, and
/// operand-order errors `(1 \div 0) = dyn` vs `dyn = (1 \div 0)`) lower via
/// `Convert` without `RefOp` and execute natively with zero host regions.
#[test]
fn dynamic_scalar_convert_and_equality_without_refop() {
    let body = r#"EXTENDS Integers
VARIABLES d
Init == d = 0
Next == UNCHANGED d
GuardIf == (IF d THEN 1 ELSE 2) = 1
AndTrue == d /\ TRUE
AddOne == (d + 1) = 6
EqFive == d = 5
FiveEq == 5 = d
EqTrue == d = TRUE
DivZeroLeft == (1 \div 0) = d
DivZeroRight == d = (1 \div 0)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS GuardIf AndTrue AddOne EqFive FiveEq EqTrue DivZeroLeft DivZeroRight\n";
    let h = Harness::with_shapes(&module("DynamicScalarConvert", body), cfg, vec![Shape::Dyn]);
    assert!(h.native.invariants.iter().all(|&native| native), "{:?}", h.not_native());
    assert_eq!(h.lib.as_ref().unwrap().n_regions(), 0);
    for name in ["GuardIf", "AndTrue", "AddOne", "EqFive", "FiveEq", "EqTrue", "DivZeroLeft", "DivZeroRight"] {
        let k = kinds(&h, name);
        assert!(k.contains("Convert"), "{name} missing Convert: {k:?}\n{}", h.dump(name));
        assert!(!k.contains("RefOp"), "{name} must not use RefOp: {k:?}\n{}", h.dump(name));
        assert!(!k.contains("ValOp") && !k.contains("Interp"), "{name} is boxed: {k:?}\n{}", h.dump(name));
    }
    for d in [
        Value::Int(-7),
        Value::Int(0),
        Value::Int(5),
        Value::Bool(false),
        Value::Bool(true),
        Value::str("abc"),
        Value::ModelValue(Sym::new("a_1")),
        Value::ModelValue(Sym::new("m")),
    ] {
        let mut report = DiffReport::default();
        h.check_state(std::slice::from_ref(&d), &mut report);
        report.assert_ok("dynamic scalar convert/eq");
        // Type-error parity when `d` holds a string: every predicate fails in
        // both the interpreter and the compiled tiers.
        if matches!(d, Value::Str(_)) {
            for name in ["GuardIf", "AndTrue", "AddOne", "EqFive", "FiveEq", "EqTrue", "DivZeroLeft", "DivZeroRight"] {
                let (ir, native) = report.tallies[&format!("invariant {name}")];
                assert_eq!((ir.both_fail, native.both_fail), (1, 1), "{d:?} {name}\n{}", report.render());
            }
        }
        // Error-order parity for `(1 \div 0) = d` and `d = (1 \div 0)` on every
        // value, including untyped model values where plain `d = 5` is FALSE.
        for name in ["DivZeroLeft", "DivZeroRight"] {
            let (ir, native) = report.tallies[&format!("invariant {name}")];
            assert_eq!((ir.both_fail, native.both_fail), (1, 1), "{d:?} {name}\n{}", report.render());
        }
        // Native agreement on matching scalar kinds.
        if matches!(d, Value::Bool(_)) {
            for name in ["GuardIf", "AndTrue", "EqTrue"] {
                let (ir, native) = report.tallies[&format!("invariant {name}")];
                assert_eq!((ir.agree, native.agree), (1, 1), "{d:?} {name}\n{}", report.render());
            }
        }
        if matches!(d, Value::Int(_)) {
            for name in ["AddOne", "EqFive", "FiveEq"] {
                let (ir, native) = report.tallies[&format!("invariant {name}")];
                assert_eq!((ir.agree, native.agree), (1, 1), "{d:?} {name}\n{}", report.render());
            }
        }
    }
}

/// Build a canonical `Shape::Atom` sorted in `Value::cmp` (TLC / `Sym` intern)
/// order so `binary_search` during state encoding is independent of test
/// execution order.
fn atom_shape(mut values: Vec<Value>) -> Shape {
    values.sort();
    values.dedup();
    Shape::Atom(Arc::from(values))
}

/// Run `EncModel` BFS across closure, generated C, and Cranelift JIT (all with
/// `TLX_PARANOID=1`) and assert outcome-kind and stats parity against the
/// interpreter (`InterpModel`).
fn assert_backends_match_interp(name: &str, src: &str, cfg: &str, shapes: Vec<Shape>) {
    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::{explore, Options, Outcome};

    let h = Harness::with_shapes(src, cfg, shapes);
    let opts = Options { workers: 1, ..Options::default() };
    let want = explore(&h.base, &opts);

    let mut configs: Vec<(&str, &[(&str, &str)])> = vec![
        ("closure", &[("TLX_NO_NATIVE", "1"), ("TLX_JIT", "0"), ("TLX_PARANOID", "1")]),
        ("c", &[("TLX_JIT", "0"), ("TLX_CC_DELAY_MS", "0"), ("TLX_PARANOID", "1")]),
    ];
    #[cfg(feature = "jit")]
    configs.push(("jit", &[("TLX_JIT", "1"), ("TLX_PARANOID", "1")]));

    for (label, env) in configs {
        let settings = Settings::from_lookup(|k| env.iter().find(|(n, _)| *n == k).map(|(_, v)| v.to_string())).expect("settings");
        let base = Arc::new(tlx_testkit::spec::load(src, cfg));
        let model = EncModel::new(base, h.layout.clone(), Vec::new(), &settings);
        let got = explore(&model, &opts);
        match (&want.outcome, &got.outcome) {
            (Outcome::Error(_), Outcome::Error(e)) => {
                assert!(!e.is_layout_miss(), "{name} [{label}]: expected evaluation error, got layout miss: {e:?}");
            }
            _ => {
                assert_eq!(
                    format!("{:?}", got.outcome),
                    format!("{:?}", want.outcome),
                    "{name} [{label}]: outcome mismatch (notes: {:?})",
                    model.notes
                );
                assert_eq!(
                    (got.stats.distinct, got.stats.generated, got.stats.depth),
                    (want.stats.distinct, want.stats.generated, want.stats.depth),
                    "{name} [{label}]: stats mismatch"
                );
            }
        }
    }
}

/// Strings and typed model values against composites (tuple, record, set,
/// sequence, fixed-domain function, sparse map) must raise TLC comparison
/// errors in either operand order and for both `=` and `#`. Untyped model
/// values remain native and unequal, while still evaluating both operands.
#[test]
fn encoded_atom_against_composite_preserves_tlc_errors_and_untyped_mv_stays_native() {
    use tlx_layout::FcnWitness;

    let src = module(
        "AtomCompositeEq",
        r#"VARIABLES x, y
Init == x = "idle" /\ y = <<1>>
Next == UNCHANGED <<x, y>>
EqXY == x = y
NeqXY == x # y
EqYX == y = x
NeqYX == y # x
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS EqXY NeqXY EqYX NeqYX\n";

    let int_shape = Shape::Int { lo: 1, hi: 2 };
    let tuple_shape = Shape::Tuple(Arc::from(vec![int_shape.clone()]));
    let record_shape = Shape::Record(Arc::from(vec![(Sym::new("a"), int_shape.clone())]));
    let set_shape = Shape::Set { elem: Box::new(int_shape.clone()), max_card: 2, witness: tlx_layout::SetWitness::Enumerated };
    let seq_shape = Shape::Seq { elem: Box::new(int_shape.clone()), max_len: 2 };
    let fcn_shape = Shape::Fcn {
        dom: Arc::from(vec![Value::Int(1)]),
        range: Box::new(int_shape.clone()),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let map_shape =
        Shape::Map { key: Box::new(int_shape.clone()), range: Box::new(int_shape.clone()), max_card: 2, witness: FcnWitness::Enumerated };

    let composites: Vec<(&str, Shape, Value)> = vec![
        ("tuple", tuple_shape.clone(), Value::tuple(vec![Value::Int(1)])),
        ("record", record_shape, record_value(&[("a", 1)])),
        ("set", set_shape, Value::set_from(vec![Value::Int(1)]).unwrap()),
        ("seq", seq_shape, Value::tuple(vec![Value::Int(1)])),
        ("fcn", fcn_shape, Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::Int(1))]).unwrap()),
        ("map", map_shape, Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::Int(1))]).unwrap()),
    ];

    let str_atom = atom_shape(vec![Value::str("busy"), Value::str("idle")]);
    let typed_mv = atom_shape(vec![Value::ModelValue(Sym::new("T_1")), Value::ModelValue(Sym::new("T_2"))]);
    let untyped_mv = atom_shape(vec![Value::ModelValue(Sym::new("u1")), Value::ModelValue(Sym::new("u2"))]);
    let mixed_atom = atom_shape(vec![Value::ModelValue(Sym::new("u1")), Value::ModelValue(Sym::new("T_1")), Value::str("idle")]);

    for (kind, comp_shape, comp_val) in &composites {
        // String vs composite: both polarities and both operand orders error.
        let h_str = Harness::with_shapes(&src, cfg, vec![str_atom.clone(), comp_shape.clone()]);
        let mut rep = DiffReport::default();
        h_str.check_state(&[Value::str("idle"), comp_val.clone()], &mut rep);
        rep.assert_ok(&format!("string vs {kind}"));
        for name in ["EqXY", "NeqXY", "EqYX", "NeqYX"] {
            let (ir, native) = rep.tallies[&format!("invariant {name}")];
            assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "string vs {kind} {name}\n{}", rep.render());
        }

        // Typed model value vs composite: both polarities and both orders error.
        let h_typed = Harness::with_shapes(&src, cfg, vec![typed_mv.clone(), comp_shape.clone()]);
        let mut rep = DiffReport::default();
        h_typed.check_state(&[Value::ModelValue(Sym::new("T_1")), comp_val.clone()], &mut rep);
        rep.assert_ok(&format!("typed mv vs {kind}"));
        for name in ["EqXY", "NeqXY", "EqYX", "NeqYX"] {
            let (ir, native) = rep.tallies[&format!("invariant {name}")];
            assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "typed mv vs {kind} {name}\n{}", rep.render());
        }

        // Untyped model value vs composite: native, zero boxed ops, always unequal.
        let h_untyped = Harness::with_shapes(&src, cfg, vec![untyped_mv.clone(), comp_shape.clone()]);
        assert!(h_untyped.not_native().is_empty(), "untyped mv vs {kind}: {:?}", h_untyped.not_native());
        assert_not_boxed(&h_untyped, &["EqXY", "NeqXY", "EqYX", "NeqYX"]);
        let mut rep = DiffReport::default();
        h_untyped.check_state(&[Value::ModelValue(Sym::new("u1")), comp_val.clone()], &mut rep);
        rep.assert_ok(&format!("untyped mv vs {kind}"));
        for name in ["EqXY", "NeqXY", "EqYX", "NeqYX"] {
            let (ir, native) = rep.tallies[&format!("invariant {name}")];
            assert_eq!((ir.agree, native.agree), (1, 1), "untyped mv vs {kind} {name}\n{}", rep.render());
        }
    }

    // Mixed atom universe (untyped mv + string + typed mv) against tuple:
    // untyped agrees, string and typed mv fail in both orders and polarities.
    let h_mixed = Harness::with_shapes(&src, cfg, vec![mixed_atom, tuple_shape.clone()]);
    for (atom_val, expect_fail) in
        [(Value::ModelValue(Sym::new("u1")), false), (Value::str("idle"), true), (Value::ModelValue(Sym::new("T_1")), true)]
    {
        let mut rep = DiffReport::default();
        h_mixed.check_state(&[atom_val.clone(), Value::tuple(vec![Value::Int(1)])], &mut rep);
        rep.assert_ok(&format!("mixed atom {atom_val:?} vs tuple"));
        for name in ["EqXY", "NeqXY", "EqYX", "NeqYX"] {
            let (ir, native) = rep.tallies[&format!("invariant {name}")];
            if expect_fail {
                assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "{atom_val:?} {name}\n{}", rep.render());
            } else {
                assert_eq!((ir.agree, ir.wrong, native.wrong), (1, 0, 0), "{atom_val:?} {name}\n{}", rep.render());
            }
        }
    }

    // Exact two-state probe (`x = "idle"`, `y = <<1>>`, `x # y` and `x = y`)
    // plus typed-MV probe across closure, C, and JIT under `TLX_PARANOID=1`.
    for (label, inv) in [("eq", "x = y"), ("neq", "x # y"), ("eq_rev", "y = x"), ("neq_rev", "y # x")] {
        let probe_src = module(
            "StringTupleProbe",
            &format!(
                r#"VARIABLES x, y
Init == x = "idle" /\ y = <<1>>
Next == x' = IF x = "idle" THEN "busy" ELSE "idle" /\ y' = y
Inv == {inv}
"#
            ),
        );
        let probe_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        assert_backends_match_interp(label, &probe_src, probe_cfg, vec![str_atom.clone(), tuple_shape.clone()]);

        let typed_probe_src = module(
            "TypedMvTupleProbe",
            &format!(
                r#"CONSTANTS T1, T2
VARIABLES x, y
Init == x = T1 /\ y = <<1>>
Next == x' = IF x = T1 THEN T2 ELSE T1 /\ y' = y
Inv == {inv}
"#
            ),
        );
        let typed_probe_cfg = "CONSTANTS T1 = T_1 T2 = T_2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        assert_backends_match_interp(
            &format!("typed_{label}"),
            &typed_probe_src,
            typed_probe_cfg,
            vec![typed_mv.clone(), tuple_shape.clone()],
        );
    }
}

/// Untyped model value vs tuple with a failing encoded operand on either side
/// must stay native and preserve evaluation of both operands.
#[test]
fn untyped_mv_against_composite_preserves_operand_errors() {
    let untyped_mv = atom_shape(vec![Value::ModelValue(Sym::new("u1")), Value::ModelValue(Sym::new("u2"))]);
    let tuple_shape = Shape::Tuple(Arc::from(vec![Shape::Int { lo: 1, hi: 2 }]));
    let err_src = module(
        "UntypedMvOperandErrors",
        r#"CONSTANTS U1, U2
VARIABLES f, g, u, t, idx
Init == f = <<U1, U2>> /\ g = <<<<1>>, <<2>>>> /\ u = U1 /\ t = <<1>> /\ idx = 3
Next == UNCHANGED <<f, g, u, t, idx>>
FailLeft == f[idx] = t
FailRight == u = g[idx]
FailLeftRev == t = f[idx]
FailRightRev == g[idx] = u
FailLeftNeq == f[idx] # t
FailRightNeq == u # g[idx]
"#,
    );
    let err_cfg = "CONSTANTS U1 = u1 U2 = u2\nINIT Init\nNEXT Next\nINVARIANTS FailLeft FailRight FailLeftRev FailRightRev FailLeftNeq FailRightNeq\n";
    let h_err = Harness::with_shapes(
        &err_src,
        err_cfg,
        vec![
            Shape::Tuple(Arc::from(vec![untyped_mv.clone(), untyped_mv.clone()])),
            Shape::Tuple(Arc::from(vec![tuple_shape.clone(), tuple_shape.clone()])),
            untyped_mv,
            tuple_shape,
            Shape::Int { lo: 1, hi: 3 },
        ],
    );
    assert!(h_err.not_native().is_empty(), "{:?}", h_err.not_native());
    assert_not_boxed(&h_err, &["FailLeft", "FailRight", "FailLeftRev", "FailRightRev", "FailLeftNeq", "FailRightNeq"]);
    let mut rep = DiffReport::default();
    h_err.check_state(
        &[
            Value::tuple(vec![Value::ModelValue(Sym::new("u1")), Value::ModelValue(Sym::new("u2"))]),
            Value::tuple(vec![Value::tuple(vec![Value::Int(1)]), Value::tuple(vec![Value::Int(2)])]),
            Value::ModelValue(Sym::new("u1")),
            Value::tuple(vec![Value::Int(1)]),
            Value::Int(3),
        ],
        &mut rep,
    );
    rep.assert_ok("untyped mv operand errors");
    for name in ["FailLeft", "FailRight", "FailLeftRev", "FailRightRev", "FailLeftNeq", "FailRightNeq"] {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.both_fail, native.both_fail), (1, 1), "{name}\n{}", rep.render());
    }
}

/// Recursive `pair_comparable` through union arms must preserve TLC
/// comparison errors for strings and typed model values while keeping
/// untyped-model-value unions native.
#[test]
fn union_atom_composite_equality_preserves_errors() {
    let int_shape = Shape::Int { lo: 1, hi: 2 };
    let tuple_shape = Shape::Tuple(Arc::from(vec![int_shape.clone()]));
    let record_shape = Shape::Record(Arc::from(vec![(Sym::new("a"), int_shape.clone())]));
    let str_atom = atom_shape(vec![Value::str("idle")]);
    let typed_mv = atom_shape(vec![Value::ModelValue(Sym::new("T_1"))]);
    let untyped_mv = atom_shape(vec![Value::ModelValue(Sym::new("u1"))]);
    let mixed_atom = atom_shape(vec![Value::ModelValue(Sym::new("u1")), Value::str("idle")]);

    // 1. Same-encoding union (`u = v`, `u # v`) and cross-encoding union vs
    //    tuple / record (`u = t`, `t = u`, `u = r`, `r = u`).
    let u_src = module(
        "UnionAtomCompositeEq",
        r#"VARIABLES u, v, t, r
Init == u = <<1>> /\ v = <<1>> /\ t = <<1>> /\ r = [a |-> 1]
Next == UNCHANGED <<u, v, t, r>>
SameEq == u = v
SameNeq == u # v
WithTuple == u = t
TupleWith == t = u
WithRec == u = r
RecWith == r = u
"#,
    );
    let u_cfg = "INIT Init\nNEXT Next\nINVARIANTS SameEq SameNeq WithTuple TupleWith WithRec RecWith\n";

    // String + tuple union: equal arms agree, string vs tuple/record errors.
    let str_union = Shape::Union(Arc::from(vec![str_atom, tuple_shape.clone()]));
    let h_str_u =
        Harness::with_shapes(&u_src, u_cfg, vec![str_union.clone(), str_union.clone(), tuple_shape.clone(), record_shape.clone()]);
    let mut rep = DiffReport::default();
    h_str_u.check_state(
        &[Value::str("idle"), Value::tuple(vec![Value::Int(1)]), Value::tuple(vec![Value::Int(1)]), record_value(&[("a", 1)])],
        &mut rep,
    );
    rep.assert_ok("string union vs tuple/record");
    for name in ["SameEq", "SameNeq", "WithTuple", "TupleWith", "WithRec", "RecWith"] {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "string union {name}\n{}", rep.render());
    }
    let mut rep_eq = DiffReport::default();
    h_str_u
        .check_state(&[Value::str("idle"), Value::str("idle"), Value::tuple(vec![Value::Int(1)]), record_value(&[("a", 1)])], &mut rep_eq);
    rep_eq.assert_ok("string union equal arms");
    for name in ["SameEq", "SameNeq"] {
        let (ir, native) = rep_eq.tallies[&format!("invariant {name}")];
        assert_eq!((ir.agree, ir.wrong, native.wrong), (1, 0, 0), "string union equal {name}\n{}", rep_eq.render());
    }

    // Typed model value + tuple union: typed mv vs tuple/record errors.
    let typed_union = Shape::Union(Arc::from(vec![typed_mv, tuple_shape.clone()]));
    let h_typed_u = Harness::with_shapes(&u_src, u_cfg, vec![typed_union.clone(), typed_union, tuple_shape.clone(), record_shape.clone()]);
    let mut rep = DiffReport::default();
    h_typed_u.check_state(
        &[
            Value::ModelValue(Sym::new("T_1")),
            Value::tuple(vec![Value::Int(1)]),
            Value::tuple(vec![Value::Int(1)]),
            record_value(&[("a", 1)]),
        ],
        &mut rep,
    );
    rep.assert_ok("typed mv union vs tuple/record");
    for name in ["SameEq", "SameNeq", "WithTuple", "TupleWith", "WithRec", "RecWith"] {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "typed union {name}\n{}", rep.render());
    }

    // Mixed (untyped mv + string) + tuple union: untyped agrees, string errors.
    let mixed_union = Shape::Union(Arc::from(vec![mixed_atom, tuple_shape.clone()]));
    let h_mixed_u = Harness::with_shapes(&u_src, u_cfg, vec![mixed_union.clone(), mixed_union, tuple_shape.clone(), record_shape.clone()]);
    for (u_val, expect_fail) in [(Value::ModelValue(Sym::new("u1")), false), (Value::str("idle"), true)] {
        let mut rep = DiffReport::default();
        h_mixed_u.check_state(
            &[u_val.clone(), Value::tuple(vec![Value::Int(1)]), Value::tuple(vec![Value::Int(1)]), record_value(&[("a", 1)])],
            &mut rep,
        );
        rep.assert_ok(&format!("mixed union {u_val:?}"));
        for name in ["SameEq", "SameNeq", "WithTuple", "TupleWith", "WithRec", "RecWith"] {
            let (ir, native) = rep.tallies[&format!("invariant {name}")];
            if expect_fail {
                assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "mixed union {u_val:?} {name}\n{}", rep.render());
            } else {
                assert_eq!((ir.agree, ir.wrong, native.wrong), (1, 0, 0), "mixed union {u_val:?} {name}\n{}", rep.render());
            }
        }
    }

    // Full C + JIT + closure check on same-encoding string+tuple union.
    let union_probe = module(
        "UnionStringTupleProbe",
        r#"VARIABLES u, v
Init == u = "idle" /\ v = <<1>>
Next == UNCHANGED <<u, v>>
Inv == u # v
"#,
    );
    assert_backends_match_interp(
        "union_str_tuple",
        &union_probe,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        vec![str_union.clone(), str_union],
    );

    // Untyped model value + tuple union: same-union and tuple comparisons stay
    // native; against equal-length 1-field record, `u = u1` agrees while
    // `u = <<1>>` raises TLC's integer-vs-string domain comparison error.
    let untyped_union = Shape::Union(Arc::from(vec![untyped_mv, tuple_shape.clone()]));
    let h_untyped_u =
        Harness::with_shapes(&u_src, u_cfg, vec![untyped_union.clone(), untyped_union.clone(), tuple_shape.clone(), record_shape]);
    assert_not_boxed(&h_untyped_u, &["SameEq", "SameNeq", "WithTuple", "TupleWith"]);
    let mut rep = DiffReport::default();
    h_untyped_u.check_state(
        &[
            Value::ModelValue(Sym::new("u1")),
            Value::tuple(vec![Value::Int(1)]),
            Value::tuple(vec![Value::Int(1)]),
            record_value(&[("a", 1)]),
        ],
        &mut rep,
    );
    rep.assert_ok("untyped mv union (mv active)");
    for name in ["SameEq", "SameNeq", "WithTuple", "TupleWith"] {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.agree, native.agree), (1, 1), "untyped union {name}\n{}", rep.render());
    }
    for name in ["WithRec", "RecWith"] {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.agree, ir.wrong, native.wrong), (1, 0, 0), "untyped union mv vs rec {name}\n{}", rep.render());
    }
    let mut rep_tup = DiffReport::default();
    h_untyped_u.check_state(
        &[
            Value::tuple(vec![Value::Int(1)]),
            Value::tuple(vec![Value::Int(1)]),
            Value::tuple(vec![Value::Int(1)]),
            record_value(&[("a", 1)]),
        ],
        &mut rep_tup,
    );
    rep_tup.assert_ok("untyped mv union (tuple active vs 1-field record)");
    for name in ["WithRec", "RecWith"] {
        let (ir, native) = rep_tup.tallies[&format!("invariant {name}")];
        assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "untyped union tuple vs rec {name}\n{}", rep_tup.render());
    }

    // Against an unequal-length 2-field record, the union stays fully native.
    let rec2_shape = Shape::Record(Arc::from(vec![(Sym::new("a"), int_shape.clone()), (Sym::new("b"), int_shape)]));
    let h_untyped_rec2 = Harness::with_shapes(&u_src, u_cfg, vec![untyped_union.clone(), untyped_union, tuple_shape, rec2_shape]);
    assert!(h_untyped_rec2.not_native().is_empty(), "{:?}", h_untyped_rec2.not_native());
    assert_not_boxed(&h_untyped_rec2, &["SameEq", "SameNeq", "WithTuple", "TupleWith", "WithRec", "RecWith"]);
    let mut rep2 = DiffReport::default();
    h_untyped_rec2.check_state(
        &[
            Value::tuple(vec![Value::Int(1)]),
            Value::tuple(vec![Value::Int(1)]),
            Value::tuple(vec![Value::Int(1)]),
            record_value(&[("a", 1), ("b", 2)]),
        ],
        &mut rep2,
    );
    rep2.assert_ok("untyped mv union vs 2-field record");
    for name in ["WithRec", "RecWith"] {
        let (ir, native) = rep2.tallies[&format!("invariant {name}")];
        assert_eq!((ir.agree, native.agree), (1, 1), "untyped union vs 2-field rec {name}\n{}", rep2.render());
    }
}

/// Recursive `pair_comparable` through container shapes (tuples, records,
/// sets, sequences, fixed-domain functions, sparse maps) must preserve TLC
/// comparison errors for strings and typed model values while keeping
/// untyped-model-value containers agreeing natively.
#[test]
fn nested_container_atom_composite_equality_preserves_errors() {
    use tlx_layout::FcnWitness;

    let int_shape = Shape::Int { lo: 1, hi: 2 };
    let tuple_shape = Shape::Tuple(Arc::from(vec![int_shape.clone()]));
    let str_atom = Shape::Atom(Arc::from(vec![Value::str("idle")]));
    let typed_mv = Shape::Atom(Arc::from(vec![Value::ModelValue(Sym::new("T_1"))]));
    let untyped_mv = Shape::Atom(Arc::from(vec![Value::ModelValue(Sym::new("u1"))]));

    let c_src = module(
        "NestedAtomCompositeEq",
        r#"VARIABLES x, y
Init == x = <<"idle">> /\ y = <<<<1>>>>
Next == UNCHANGED <<x, y>>
EqXY == x = y
NeqXY == x # y
EqYX == y = x
NeqYX == y # x
"#,
    );
    let c_cfg = "INIT Init\nNEXT Next\nINVARIANTS EqXY NeqXY EqYX NeqYX\n";
    let nested_cases: Vec<(&str, Shape, Shape, Value, Value, bool)> = vec![
        (
            "tuple_str",
            Shape::Tuple(Arc::from(vec![str_atom.clone()])),
            Shape::Tuple(Arc::from(vec![tuple_shape.clone()])),
            Value::tuple(vec![Value::str("idle")]),
            Value::tuple(vec![Value::tuple(vec![Value::Int(1)])]),
            true,
        ),
        (
            "tuple_typed_mv",
            Shape::Tuple(Arc::from(vec![typed_mv.clone()])),
            Shape::Tuple(Arc::from(vec![tuple_shape.clone()])),
            Value::tuple(vec![Value::ModelValue(Sym::new("T_1"))]),
            Value::tuple(vec![Value::tuple(vec![Value::Int(1)])]),
            true,
        ),
        (
            "record_str",
            Shape::Record(Arc::from(vec![(Sym::new("k"), str_atom.clone())])),
            Shape::Record(Arc::from(vec![(Sym::new("k"), tuple_shape.clone())])),
            Value::record(vec![(Sym::new("k"), Value::str("idle"))]),
            Value::record(vec![(Sym::new("k"), Value::tuple(vec![Value::Int(1)]))]),
            true,
        ),
        (
            "set_str",
            Shape::Set { elem: Box::new(str_atom.clone()), max_card: 1, witness: tlx_layout::SetWitness::Enumerated },
            Shape::Set { elem: Box::new(tuple_shape.clone()), max_card: 1, witness: tlx_layout::SetWitness::Enumerated },
            Value::set_from(vec![Value::str("idle")]).unwrap(),
            Value::set_from(vec![Value::tuple(vec![Value::Int(1)])]).unwrap(),
            true,
        ),
        (
            "set_empty_agrees",
            Shape::Set { elem: Box::new(str_atom.clone()), max_card: 1, witness: tlx_layout::SetWitness::Enumerated },
            Shape::Set { elem: Box::new(tuple_shape.clone()), max_card: 1, witness: tlx_layout::SetWitness::Enumerated },
            Value::empty_set(),
            Value::empty_set(),
            false,
        ),
        (
            "seq_str",
            Shape::Seq { elem: Box::new(str_atom.clone()), max_len: 1 },
            Shape::Seq { elem: Box::new(tuple_shape.clone()), max_len: 1 },
            Value::tuple(vec![Value::str("idle")]),
            Value::tuple(vec![Value::tuple(vec![Value::Int(1)])]),
            true,
        ),
        (
            "fcn_str",
            Shape::Fcn {
                dom: Arc::from(vec![Value::Int(1)]),
                range: Box::new(str_atom.clone()),
                witness: FcnWitness::Enumerated,
                key_variants: Arc::from([]),
            },
            Shape::Fcn {
                dom: Arc::from(vec![Value::Int(1)]),
                range: Box::new(tuple_shape.clone()),
                witness: FcnWitness::Enumerated,
                key_variants: Arc::from([]),
            },
            Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::str("idle"))]).unwrap(),
            Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::tuple(vec![Value::Int(1)]))]).unwrap(),
            true,
        ),
        (
            "map_str",
            Shape::Map { key: Box::new(int_shape.clone()), range: Box::new(str_atom), max_card: 1, witness: FcnWitness::Enumerated },
            Shape::Map { key: Box::new(int_shape), range: Box::new(tuple_shape.clone()), max_card: 1, witness: FcnWitness::Enumerated },
            Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::str("idle"))]).unwrap(),
            Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::tuple(vec![Value::Int(1)]))]).unwrap(),
            true,
        ),
        (
            "tuple_untyped_mv",
            Shape::Tuple(Arc::from(vec![untyped_mv])),
            Shape::Tuple(Arc::from(vec![tuple_shape])),
            Value::tuple(vec![Value::ModelValue(Sym::new("u1"))]),
            Value::tuple(vec![Value::tuple(vec![Value::Int(1)])]),
            false,
        ),
    ];

    for (label, sx, sy, vx, vy, expect_fail) in nested_cases {
        let h = Harness::with_shapes(&c_src, c_cfg, vec![sx, sy]);
        let mut rep = DiffReport::default();
        h.check_state(&[vx, vy], &mut rep);
        rep.assert_ok(label);
        for name in ["EqXY", "NeqXY", "EqYX", "NeqYX"] {
            let (ir, native) = rep.tallies[&format!("invariant {name}")];
            if expect_fail {
                assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "{label} {name}\n{}", rep.render());
            } else {
                assert_eq!((ir.agree, ir.wrong, native.wrong), (1, 0, 0), "{label} {name}\n{}", rep.render());
            }
        }
    }
}

/// Bag-key consumers (`BagIn`, `CopiesIn`, `b (-) SetToBag({...})`) must
/// preserve comparison errors for strings and typed model values against
/// composite bag keys, evaluate non-trivial absent probe expressions (so
/// operand errors are not dropped), and preserve set-normalization errors in
/// multi-element `SetToBag` difference literals.
#[test]
fn bag_key_disjoint_atom_preserves_errors_and_operand_evaluation() {
    use tlx_layout::FcnWitness;

    let int_shape = Shape::Int { lo: 1, hi: 2 };
    let tuple_shape = Shape::Tuple(Arc::from(vec![int_shape.clone()]));
    let bag_shape = Shape::Map {
        key: Box::new(tuple_shape.clone()),
        range: Box::new(Shape::Int { lo: 1, hi: 2 }),
        max_card: 2,
        witness: FcnWitness::Enumerated,
    };
    let str_atom = atom_shape(vec![Value::str("idle")]);
    let typed_mv = atom_shape(vec![Value::ModelValue(Sym::new("T_1"))]);
    let untyped_mv = atom_shape(vec![Value::ModelValue(Sym::new("u1")), Value::ModelValue(Sym::new("u2"))]);

    let src = module(
        "BagKeyAtomDisjoint",
        r#"EXTENDS Bags
VARIABLES b, x
Init == b = SetToBag({<<1>>}) /\ x = "idle"
Next == UNCHANGED <<b, x>>
HasX == BagIn(x, b)
CountX == CopiesIn(x, b) = 0
DiffX == (b (-) SetToBag({x})) = b
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS HasX CountX DiffX\n";
    let nonempty_bag = Value::fcn_rcd_from_pairs(vec![(Value::tuple(vec![Value::Int(1)]), Value::Int(1))]).unwrap();
    let empty_bag = Value::fcn_rcd_from_pairs(Vec::new()).unwrap();

    // String and typed model value against non-empty tuple-keyed bag error;
    // against empty bag they agree.
    for (label, atom_shape, atom_val) in [("str", str_atom, Value::str("idle")), ("typed_mv", typed_mv, Value::ModelValue(Sym::new("T_1")))]
    {
        let h = Harness::with_shapes(&src, cfg, vec![bag_shape.clone(), atom_shape]);
        let mut rep = DiffReport::default();
        h.check_state(&[nonempty_bag.clone(), atom_val.clone()], &mut rep);
        rep.assert_ok(&format!("{label} nonempty bag"));
        for name in ["HasX", "CountX", "DiffX"] {
            let (ir, native) = rep.tallies[&format!("invariant {name}")];
            assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "{label} {name}\n{}", rep.render());
        }
        let mut rep_empty = DiffReport::default();
        h.check_state(&[empty_bag.clone(), atom_val], &mut rep_empty);
        rep_empty.assert_ok(&format!("{label} empty bag"));
        for name in ["HasX", "CountX"] {
            let (ir, native) = rep_empty.tallies[&format!("invariant {name}")];
            assert_eq!((ir.agree, ir.wrong, native.wrong), (1, 0, 0), "{label} empty {name}\n{}", rep_empty.render());
        }
        let (ir_d, native_d) = rep_empty.tallies["invariant DiffX"];
        assert_eq!((ir_d.agree + ir_d.bailout, ir_d.wrong, native_d.wrong), (1, 0, 0), "{label} empty DiffX\n{}", rep_empty.render());
    }
    assert_backends_match_interp("bag_str_nonempty", &src, cfg, vec![bag_shape.clone(), Shape::Atom(Arc::from(vec![Value::str("idle")]))]);

    // Untyped model value against tuple-keyed bag stays native, and a failing
    // encoded probe expression (`f[idx]`) is still evaluated in `BagIn`,
    // `CopiesIn`, and `b (-) SetToBag({f[idx]})`.
    let err_src = module(
        "BagKeyAbsentOperandError",
        r#"EXTENDS Bags
CONSTANTS U1, U2
VARIABLES b, f, idx
Init == b = SetToBag({<<1>>}) /\ f = <<U1, U2>> /\ idx = 3
Next == UNCHANGED <<b, f, idx>>
OkIn == ~BagIn(f[1], b)
OkCount == CopiesIn(f[1], b) = 0
OkDiff == (b (-) SetToBag({f[1]})) = b
ErrIn == BagIn(f[idx], b)
ErrCount == CopiesIn(f[idx], b) = 0
ErrDiff == (b (-) SetToBag({f[idx]})) = b
"#,
    );
    let err_cfg = "CONSTANTS U1 = u1 U2 = u2\nINIT Init\nNEXT Next\nINVARIANTS OkIn OkCount OkDiff ErrIn ErrCount ErrDiff\n";
    let f_shape = Shape::Tuple(Arc::from(vec![untyped_mv.clone(), untyped_mv.clone()]));
    let h_err = Harness::with_shapes(&err_src, err_cfg, vec![bag_shape, f_shape, Shape::Int { lo: 1, hi: 3 }]);
    assert!(h_err.not_native().is_empty(), "{:?}", h_err.not_native());
    assert_not_boxed(&h_err, &["OkIn", "OkCount", "OkDiff", "ErrIn", "ErrCount", "ErrDiff"]);
    let mut rep = DiffReport::default();
    h_err.check_state(
        &[nonempty_bag, Value::tuple(vec![Value::ModelValue(Sym::new("u1")), Value::ModelValue(Sym::new("u2"))]), Value::Int(3)],
        &mut rep,
    );
    rep.assert_ok("bag absent operand evaluation");
    for name in ["OkIn", "OkCount", "OkDiff"] {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.agree, native.agree), (1, 1), "{name}\n{}", rep.render());
    }
    for name in ["ErrIn", "ErrCount", "ErrDiff"] {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.both_fail, native.both_fail), (1, 1), "{name}\n{}", rep.render());
    }

    // Multi-element `b (-) SetToBag({"a", y})` over an untyped-MV bag must
    // still raise the set-normalization comparison error between `"a"` and `<<1>>`.
    let norm_src = module(
        "BagDiffSetNormError",
        r#"EXTENDS Bags
CONSTANT U1
VARIABLES b, y
Init == b = SetToBag({U1}) /\ y = <<1>>
Next == UNCHANGED <<b, y>>
Inv == (b (-) SetToBag({"a", y})) = b
"#,
    );
    let norm_cfg = "CONSTANT U1 = u1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mv_bag = Shape::Map {
        key: Box::new(untyped_mv),
        range: Box::new(Shape::Int { lo: 1, hi: 2 }),
        max_card: 2,
        witness: FcnWitness::Enumerated,
    };
    assert_backends_match_interp("bag_diff_set_norm", &norm_src, norm_cfg, vec![mv_bag, tuple_shape]);
}

/// Equal-size finite function domains with incomparable keys (e.g. `<<1>>` vs
/// `[A |-> 1]`, `<<1, 2>>` vs `[A |-> 1, B |-> 2]`, `0..0` vs `{"A"}`, typed
/// model values, dynamic union/seq arms, and helper operators) must raise TLC
/// comparison errors across interpreter, closure IR, C, Cranelift JIT, and
/// `TLX_VALUE_STORE`, while unequal-size domains and untyped model-value keys
/// remain error-free.
#[test]
fn equal_size_function_domain_comparison_errors_and_controls() {
    let int_shape = Shape::Int { lo: 1, hi: 3 };
    let tup1 = Shape::Tuple(Arc::from(vec![int_shape.clone()]));
    let rec1 = Shape::Record(Arc::from(vec![(Sym::new("A"), int_shape.clone())]));
    let tup2 = Shape::Tuple(Arc::from(vec![int_shape.clone(), int_shape.clone()]));
    let rec2 = Shape::Record(Arc::from(vec![(Sym::new("A"), int_shape.clone()), (Sym::new("B"), int_shape.clone())]));
    let seq2 = Shape::Seq { elem: Box::new(int_shape.clone()), max_len: 2 };
    let union_eq = Shape::Union(Arc::from(vec![rec1.clone(), tup1.clone()]));

    // 1. State-dependent encoded tuple/record, 2-element vs 2-field, dynamic
    //    union arm, seq-vs-record length overlap, and operator-wrapped helper.
    let dyn_src = module(
        "EqualSizeFcnDomainDyn",
        r#"EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANTS m1, t_1
VARIABLES x, t, r, t2, r2, s, u, v
Cmp(a, b) == a # b
Init ==
    /\ x = 1
    /\ t = <<x + 1>>
    /\ r = [A |-> x + 1]
    /\ t2 = <<1, 2>>
    /\ r2 = [A |-> 1, B |-> 2]
    /\ s = <<1>>
    /\ u = <<1>>
    /\ v = [A |-> 1]
Next == UNCHANGED <<x, t, r, t2, r2, s, u, v>>
ErrTR == t # r
ErrRT == r # t
ErrEqTR == t = r
ErrEqRT == r = t
ErrHelper == Cmp(t, r)
Err2 == t2 # r2
Err2Rev == r2 # t2
ErrSeqRec == s # r
ErrRecSeq == r # s
ErrUnion == u # v
ErrUnionRev == v # u
ErrZeroBase == [i \in 0..0 |-> 1] # r
ErrZeroBase2 == [i \in 0..1 |-> i] # r2
ErrTypedMv == [k \in {t_1} |-> 1] # t
ErrSetLit == {t, r} # {}
ErrSetLitRev == {r, t} # {}
ErrSetFcn == {t, [e \in {"A"} |-> 1]} # {}
ErrSetMixed == {t, t2, r} # {}
OkNeq1 == t2 # r
OkNeq2 == r # t2
OkNeq3 == <<>> # r
OkNeqSet1 == {t2, r} # {}
OkNeqSet2 == {r2, t} # {}
OkUntypedKey == [k \in {m1} |-> 1] # t
OkUntypedSet == {[k \in {m1} |-> 1], t} # {}
OkEarlyKey == (m1 :> 1 @@ 2 :> 2) # ("A" :> 1 @@ "B" :> 2)
OkDeferredFinite == IsFiniteSet({t, r})
OkSameArm == u = u
"#,
    );
    let dyn_cfg = concat!(
        "CONSTANTS m1 = m1 t_1 = t_1\nINIT Init\nNEXT Next\nINVARIANTS ",
        "ErrTR ErrRT ErrEqTR ErrEqRT ErrHelper Err2 Err2Rev ErrSeqRec ErrRecSeq ",
        "ErrUnion ErrUnionRev ErrZeroBase ErrZeroBase2 ErrTypedMv ",
        "ErrSetLit ErrSetLitRev ErrSetFcn ErrSetMixed ",
        "OkNeq1 OkNeq2 OkNeq3 OkNeqSet1 OkNeqSet2 OkUntypedKey OkUntypedSet ",
        "OkEarlyKey OkDeferredFinite OkSameArm\n"
    );
    let h = Harness::with_shapes(
        &dyn_src,
        dyn_cfg,
        vec![int_shape.clone(), tup1.clone(), rec1.clone(), tup2, rec2, seq2, union_eq.clone(), union_eq],
    );
    let base_state = vec![
        Value::Int(1),
        Value::tuple(vec![Value::Int(2)]),
        record_value(&[("A", 2)]),
        Value::tuple(vec![Value::Int(1), Value::Int(2)]),
        record_value(&[("A", 1), ("B", 2)]),
        Value::tuple(vec![Value::Int(1)]),
        Value::tuple(vec![Value::Int(1)]),
        record_value(&[("A", 1)]),
    ];
    let mut rep = DiffReport::default();
    h.check_state(&base_state, &mut rep);
    rep.assert_ok("equal-size function domain matrix");
    let err_invs = [
        "ErrTR",
        "ErrRT",
        "ErrEqTR",
        "ErrEqRT",
        "ErrHelper",
        "Err2",
        "Err2Rev",
        "ErrSeqRec",
        "ErrRecSeq",
        "ErrUnion",
        "ErrUnionRev",
        "ErrZeroBase",
        "ErrZeroBase2",
        "ErrTypedMv",
        "ErrSetLit",
        "ErrSetLitRev",
        "ErrSetFcn",
        "ErrSetMixed",
    ];
    for name in err_invs {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.both_fail, ir.wrong, native.wrong), (1, 0, 0), "{name}\n{}", rep.render());
    }
    let ok_invs = [
        "OkNeq1",
        "OkNeq2",
        "OkNeq3",
        "OkNeqSet1",
        "OkNeqSet2",
        "OkUntypedKey",
        "OkUntypedSet",
        "OkEarlyKey",
        "OkDeferredFinite",
        "OkSameArm",
    ];
    for name in ok_invs {
        let (ir, native) = rep.tallies[&format!("invariant {name}")];
        assert_eq!((ir.agree, ir.wrong, native.wrong), (1, 0, 0), "{name}\n{}", rep.render());
    }
    // Unequal-size record vs tuple comparisons stay native without boxing.
    assert_not_boxed(&h, &["OkNeq1", "OkNeq2"]);

    // Seq length 0 and 2 vs 1-field record succeed without error.
    for seq_val in [Value::tuple(vec![]), Value::tuple(vec![Value::Int(1), Value::Int(2)])] {
        let mut st = base_state.clone();
        st[5] = seq_val;
        let mut rep_s = DiffReport::default();
        h.check_state(&st, &mut rep_s);
        rep_s.assert_ok("seq length != 1 vs 1-field record");
        for name in ["ErrSeqRec", "ErrRecSeq"] {
            let (ir, native) = rep_s.tallies[&format!("invariant {name}")];
            assert_eq!((ir.agree, ir.wrong, native.wrong), (1, 0, 0), "{name}\n{}", rep_s.render());
        }
    }
}

/// End-to-end `EncModel` BFS across closure, C, and Cranelift JIT (under
/// `TLX_PARANOID=1`) for equal-size tuple/record, union-typed, and value-store
/// (`Shape::Ref`) function comparisons.
#[test]
fn equal_size_function_domain_backend_probes_match_interp() {
    let int_shape = Shape::Int { lo: 1, hi: 2 };
    let tup1 = Shape::Tuple(Arc::from(vec![int_shape.clone()]));
    let rec1 = Shape::Record(Arc::from(vec![(Sym::new("A"), int_shape)]));
    let union_eq = Shape::Union(Arc::from(vec![rec1.clone(), tup1.clone()]));

    let probe_src = module(
        "EqualSizeFcnProbe",
        r#"VARIABLES t, r
Init == t = <<1>> /\ r = [A |-> 1]
Next == UNCHANGED <<t, r>>
Inv == t # r
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert_backends_match_interp("eq_size_tr", &probe_src, cfg, vec![tup1, rec1]);
    assert_backends_match_interp("eq_size_union", &probe_src, cfg, vec![union_eq.clone(), union_eq]);
    let probe_ref = Shape::Ref(tlx_layout::store::StoreRef::new(1024 * 1024));
    assert_backends_match_interp("eq_size_tr_ref", &probe_src, cfg, vec![probe_ref.clone(), probe_ref]);
}

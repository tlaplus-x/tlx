//! End-to-end compiler, IR, and differential tests for:
//! 1. `EXCEPT` replacements reading already-assigned primed variables and
//!    structural recursive `Seq` mappers (`seq_rec` + `except_path`), plus
//!    unassigned-prime and lazy-argument negative controls.
//! 2. `Shape::Union`-key `EXCEPT` on `Enumerated` `Shape::Fcn` (untyped model
//!    values, absent-key no-op without evaluating RHS, and error preservation
//!    for strings / typed model values).
//! 3. Dynamic `lo..hi` interval membership under `LET`, `\cup`, `\cap`, `\`
//!    and pure `UNION {F(p) : ...}` quantifier flattening (positive IR/native
//!    checks, error-preservation negative tests, and syntactic perturbations).

use std::sync::Arc;

use tlx_compile::enc;
use tlx_eval::InterpModel;
use tlx_layout::{FcnWitness, Shape};
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::{Backend, Consumer, Harness};
use tlx_testkit::{module, seed, spec, Rng};
use tlx_value::{Sym, Value};

fn model(name: &str, src: &str, cfg: &str) -> Arc<InterpModel> {
    Arc::new(spec::load(&module(name, src), cfg))
}

fn mv_shape(names: &[&str]) -> Shape {
    let mut vs: Vec<Value> = names.iter().map(|s| Value::ModelValue(Sym::new(s))).collect();
    vs.sort();
    Shape::Atom(Arc::from(vs))
}

fn str_shape(names: &[&str]) -> Shape {
    let mut vs: Vec<Value> = names.iter().map(|s| Value::Str(Sym::new(s))).collect();
    vs.sort();
    Shape::Atom(Arc::from(vs))
}

fn union_shape(mut arms: Vec<Shape>) -> Shape {
    arms.sort_by_key(Shape::kind_key);
    Shape::Union(Arc::from(arms))
}

// ---------------------------------------------------------------------------
// 1. Primed-RHS & Structural Recursive-Seq `EXCEPT`
// ---------------------------------------------------------------------------

#[test]
fn primed_rhs_and_seq_rec_except_lower_without_interp_or_call() {
    let src = r#"EXTENDS Integers, Sequences
CONSTANTS s1, s2
VARIABLES state, lastProcessed, buf, history
Servers == {s1, s2}

Bump(v) == [zxid |-> v.zxid + 1]

RECURSIVE InitAcksid(_, _)
InitAcksid(txns, src) ==
  IF Len(txns) = 0 THEN <<>>
  ELSE <<[Head(txns) EXCEPT !.acksid = {src}]>> \o InitAcksid(Tail(txns), src)

InitHistory(i) == InitAcksid(buf'[i], i)

Init ==
  /\ state = [s \in Servers |-> 0]
  /\ lastProcessed = [s \in Servers |-> [zxid |-> 0]]
  /\ buf = [s \in Servers |-> <<>>]
  /\ history = [s \in Servers |-> <<>>]

Step ==
  \E i \in Servers :
    /\ lastProcessed[i].zxid < 2
    /\ Len(buf[i]) < 2
    /\ lastProcessed' = [lastProcessed EXCEPT ![i] = Bump(@)]
    /\ state' = [state EXCEPT ![i] = lastProcessed'[i].zxid]
    /\ buf' = [buf EXCEPT ![i] = Append(@, [zxid |-> state'[i], acksid |-> {}])]
    /\ history' = [history EXCEPT ![i] = InitHistory(i)]

Reinit ==
  \E i \in Servers :
    /\ state[i] < 2
    /\ state' = [state EXCEPT ![i] = @ + 1]
    /\ lastProcessed' = lastProcessed
    /\ buf' = buf
    /\ history' = [history EXCEPT ![i] = InitAcksid(buf'[i], i)]

Next == Step \/ Reinit
"#;
    let cfg = "CONSTANTS s1 = s1 s2 = s2\nINIT Init\nNEXT Next\n";
    let h = Harness::new(&module("PrimedSeqRecExcept", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    for name in ["Step", "Reinit"] {
        let ir = h.dump(name);
        assert!(!ir.contains("Interp"), "unexpected Interp in {name}:\n{ir}");
        assert!(!ir.contains("Call"), "unexpected Call in {name}:\n{ir}");
    }
    let kinds = h.node_kinds();
    assert!(kinds.contains("Collect"), "expected seq_rec Collect in lowered IR: {kinds:?}");

    let mut report = h.run_reachable(60);
    h.run_random(&mut Rng::new(seed(0x2061)), 60, &mut report);
    report.assert_ok("primed rhs and seq_rec except");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());
}

#[test]
fn nested_except_at_inside_seq_rec_preserves_lazy_and_lowers_natively() {
    let src = r#"EXTENDS Integers, Sequences
CONSTANTS s1, s2
VARIABLES history
Servers == {s1, s2}

RECURSIVE AddAck(_, _)
AddAck(txns, src) ==
  IF Len(txns) = 0 THEN <<>>
  ELSE <<[Head(txns) EXCEPT !.acksid = @ \cup {src}]>> \o AddAck(Tail(txns), src)

Init ==
  history = [s \in Servers |-> IF s = s1 THEN <<>> ELSE <<[zxid |-> 1, acksid |-> {s}]>>]

Next ==
  \E i \in Servers, j \in Servers :
    history' = [history EXCEPT ![i] = AddAck(history[i], j)]
"#;
    let cfg = "CONSTANTS s1 = s1 s2 = s2\nINIT Init\nNEXT Next\n";
    let h = Harness::new(&module("NestedAtSeqRec", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());
    let ir = h.dump("Next");
    assert!(!ir.contains("Interp"), "unexpected Interp:\n{ir}");
    assert!(!ir.contains("Call"), "unexpected Call:\n{ir}");

    let mut report = h.run_reachable(40);
    h.run_random(&mut Rng::new(seed(0x2062)), 40, &mut report);
    report.assert_ok("nested @ inside seq_rec except");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
}

#[test]
fn unassigned_primed_var_in_except_rhs_reports_error() {
    let src = r#"EXTENDS Integers
VARIABLES y, z
Init == y = [i \in 1..2 |-> 0] /\ z = [i \in 1..2 |-> 1]
Next ==
  /\ y' = [y EXCEPT ![1] = z'[1]]
  /\ z' = z
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let interp = model("UnassignedPrimeExcept", src, cfg);
    let opts = Options { check_deadlock: false, ..Options::default() };
    let interp_out = explore(&*interp, &opts).outcome;
    assert!(matches!(interp_out, Outcome::Error(_)), "expected interpreter unassigned-prime error, got {interp_out:?}");

    let (_enc, comp_rep) = enc::check(interp, &opts, 4).expect("driver");
    assert!(matches!(comp_rep.outcome, Outcome::Error(_)), "expected compiled unassigned-prime error, got {:?}", comp_rep.outcome);
}

#[test]
fn recursive_seq_passing_lazy_set_does_not_normalize() {
    // Regression guard: `preserves_lazy_into_in` must check recursive call
    // arguments so a recursive sequence operator that introduces `SUBSET` on a
    // recursive step does not bypass lazy-set checks.
    let src = r#"EXTENDS Integers, Sequences
VARIABLES s, out
RECURSIVE Bad(_, _)
Bad(xs, x) ==
  IF xs = <<>> THEN <<x>>
  ELSE Bad(Tail(xs), SUBSET {1})
Init == s = <<1>> /\ out = [i \in 1..1 |-> <<{}>>]
Next ==
  /\ s' = s
  /\ out' = [out EXCEPT ![1] = Bad(s, {})]
Inv == out[1][1] = SUBSET {1}
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let h = Harness::new(&module("RecSeqLazyArg", src), cfg);
    let report = h.run_reachable(10);
    report.assert_ok("recursive seq lazy arg");
    let (exec, native) = report.totals();
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
}

// ---------------------------------------------------------------------------
// 2. `Union`-Key `EXCEPT` on `Enumerated` `Fcn`
// ---------------------------------------------------------------------------

#[test]
fn union_key_except_on_untyped_model_values_lowers_natively_and_skips_absent_rhs() {
    let src = r#"EXTENDS Integers
CONSTANTS s1, s2, s3
VARIABLES f, k
Servers == {s1, s2, s3}

Init ==
  /\ f = [s \in Servers |-> 0]
  /\ k \in {0, s1, s2, s3}

Update ==
  /\ f' = [f EXCEPT ![k] = IF k = 0 THEN 1 \div 0 ELSE @ + 1]
  /\ k' = k

Next == Update
Inv == \A s \in Servers : f[s] \in 0..2
"#;
    let cfg = "CONSTANTS s1 = s1 s2 = s2 s3 = s3\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dom: Arc<[Value]> =
        Arc::from(vec![Value::ModelValue(Sym::new("s1")), Value::ModelValue(Sym::new("s2")), Value::ModelValue(Sym::new("s3"))]);
    let f_shape =
        Shape::Fcn { dom, range: Box::new(Shape::Int { lo: 0, hi: 4 }), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
    let k_shape = union_shape(vec![Shape::Int { lo: 0, hi: 0 }, mv_shape(&["s1", "s2", "s3"])]);
    let h = Harness::with_shapes(&module("UnionKeyExceptMv", src), cfg, vec![f_shape, k_shape]);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    let ir = h.dump("Update");
    assert!(!ir.contains("Interp"), "unexpected Interp in Update:\n{ir}");
    let kinds = h.node_kinds();
    assert!(kinds.contains("ExceptIndex"), "expected ExceptIndex in IR: {kinds:?}");
    assert!(kinds.contains("Lookup"), "expected Lookup in IR: {kinds:?}");

    let mut report = h.run_reachable(40);
    h.run_random(&mut Rng::new(seed(0x2063)), 40, &mut report);
    report.assert_ok("union key except on untyped model values");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());
}

#[test]
fn union_key_except_on_string_and_typed_mv_domains_preserves_tlc_error() {
    // String domain + Int key must raise TLC's comparison error when k = 0.
    let str_src = r#"EXTENDS Integers
VARIABLES f, k
Init ==
  /\ f = [s \in {"a", "b"} |-> 0]
  /\ k \in {0, "a", "b"}
Next ==
  /\ f' = [f EXCEPT ![k] = @ + 1]
  /\ k' = k
"#;
    let str_cfg = "INIT Init\nNEXT Next\n";
    let str_dom: Arc<[Value]> = Arc::from(vec![Value::str("a"), Value::str("b")]);
    let str_f = Shape::Fcn {
        dom: str_dom,
        range: Box::new(Shape::Int { lo: 0, hi: 4 }),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let str_k = union_shape(vec![Shape::Int { lo: 0, hi: 0 }, str_shape(&["a", "b"])]);
    let h_str = Harness::with_shapes(&module("UnionKeyExceptStrErr", str_src), str_cfg, vec![str_f, str_k]);
    let rep_str = h_str.run_reachable(10);
    rep_str.assert_ok("union key except string error");
    let (exec, native) = rep_str.totals();
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep_str.render());
    assert!(exec.both_fail > 0, "expected k=0 string-domain error\n{}", rep_str.render());

    // Typed model value domain (`t_1`, `t_2`) + Int key must also error on k = 0.
    let tmv_src = r#"EXTENDS Integers
CONSTANTS t_1, t_2
VARIABLES f, k
Init ==
  /\ f = [s \in {t_1, t_2} |-> 0]
  /\ k \in {0, t_1, t_2}
Next ==
  /\ f' = [f EXCEPT ![k] = @ + 1]
  /\ k' = k
"#;
    let tmv_cfg = "CONSTANTS t_1 = t_1 t_2 = t_2\nINIT Init\nNEXT Next\n";
    let tmv_dom: Arc<[Value]> = Arc::from(vec![Value::ModelValue(Sym::new("t_1")), Value::ModelValue(Sym::new("t_2"))]);
    let tmv_f = Shape::Fcn {
        dom: tmv_dom,
        range: Box::new(Shape::Int { lo: 0, hi: 4 }),
        witness: FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let tmv_k = union_shape(vec![Shape::Int { lo: 0, hi: 0 }, mv_shape(&["t_1", "t_2"])]);
    let h_tmv = Harness::with_shapes(&module("UnionKeyExceptTypedMvErr", tmv_src), tmv_cfg, vec![tmv_f, tmv_k]);
    let rep_tmv = h_tmv.run_reachable(10);
    rep_tmv.assert_ok("union key except typed mv error");
    let (exec, native) = rep_tmv.totals();
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep_tmv.render());
    assert!(exec.both_fail > 0, "expected k=0 typed-mv-domain error\n{}", rep_tmv.render());
}

// ---------------------------------------------------------------------------
// 3. Dynamic Interval `\cup`/`\cap`/`\` & Pure `UNION` Quantifier Flattening
// ---------------------------------------------------------------------------

#[test]
fn dynamic_interval_cup_and_union_quant_lower_natively_across_perturbations() {
    let src = r#"EXTENDS Integers
VARIABLES x, k, n
B(p) == LET s == p * k IN s .. (s + k - 1)
B2(p, q) == LET s == p * k + q IN s .. (s + 1)

Init == x = 0 /\ k = 2 /\ n = 3
Next ==
  /\ x' \in 0..10
  /\ k' \in 2..3
  /\ n' \in 2..3

\* Core dynamic interval `\cup` (both operand orders) and `UNION` quantifiers.
InvCupRight == \A p \in 1..3 : (x \in B(p) \cup {0}) \/ (x > 0)
InvCupLeft  == \A p \in 1..3 : (x \in {0} \cup B(p)) \/ (x > 0)
InvCap      == \A p \in 1..3 : (x \in B(p) \cap (2..6)) <=> (x \in B(p) /\ x \in 2..6)
InvDiff     == \A p \in 1..3 : (x \in B(p) \ {0, 4}) <=> (x \in B(p) /\ x # 0 /\ x # 4)
InvUnionEx  == \E b \in UNION {B(p) : p \in 1..3} : b = x
InvUnionAll == \A b \in UNION {B(p) : p \in 1..3} : b >= k
InvMultiEx  == \E b \in UNION {B2(p, q) : p \in 1..2, q \in 0..(n - 1)} : b = x
InvMultiAll == \A b \in UNION {B2(p, q) : p \in 0..(n - 1), q \in 1..2} : b >= 1
InvDirect   == \A p \in 0..(n - 1) : \E b \in B(p) : b >= p * k
"#;
    let cfg = "\
INIT Init
NEXT Next
INVARIANTS InvCupRight InvCupLeft InvCap InvDiff InvUnionEx InvUnionAll InvMultiEx InvMultiAll InvDirect
";
    let h = Harness::new(&module("DynIntervalSetOps", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    for inv in [
        "invariant InvCupRight",
        "invariant InvCupLeft",
        "invariant InvCap",
        "invariant InvDiff",
        "invariant InvUnionEx",
        "invariant InvUnionAll",
        "invariant InvMultiEx",
        "invariant InvMultiAll",
        "invariant InvDirect",
    ] {
        let ir = h.dump(inv);
        assert!(!ir.contains("ValOp"), "unexpected ValOp in {inv}:\n{ir}");
        assert!(!ir.contains("Interp"), "unexpected Interp in {inv}:\n{ir}");
    }

    let mut report = h.run_reachable(80);
    h.run_random(&mut Rng::new(seed(0x2064)), 80, &mut report);
    report.assert_ok("dynamic interval set ops and union quantifiers");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());

    let target = match h.backend {
        Backend::C => Consumer::C,
        Backend::Jit => Consumer::Jit,
    };
    h.consumers("dynamic interval union quant", &["Exists", "Forall", "IntRange", "IntCmp"], &[])
        .assert_ok()
        .assert_lowered()
        .assert_executed(target)
        .assert_gap(Consumer::Host);
}

#[test]
fn dynamic_interval_and_union_quant_preserve_operand_errors() {
    // 1. `1 \in {1} \cup (1 .. "bad")` must still error (no short-circuit past "bad").
    let bad_cup = r#"EXTENDS Integers
VARIABLES x
Init == x = 1
Next == UNCHANGED x
Inv == x \in ({1} \cup (1 .. "bad"))
"#;
    let h1 = Harness::new(&module("BadCupInterval", bad_cup), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let r1 = h1.run_reachable(5);
    r1.assert_ok("bad cup interval");
    let (e1, n1) = r1.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(e1.wrong + n1.wrong, 0, "{}", r1.render());
    assert!(e1.both_fail > 0, "expected interval type error\n{}", r1.render());

    // 2. `\E b \in UNION {1 .. (IF p = 2 THEN "bad" ELSE 3) : p \in 1..2} : b = 1`
    //    must still raise TLC's integer-interval error rather than returning TRUE on p = 1.
    let bad_union_type = r#"EXTENDS Integers
VARIABLES x
Init == x = 1
Next == UNCHANGED x
Inv == \E b \in UNION {1 .. (IF p = 2 THEN "bad" ELSE 3) : p \in 1..2} : b = x
"#;
    let h2 = Harness::new(&module("BadUnionIntervalType", bad_union_type), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let r2 = h2.run_reachable(5);
    r2.assert_ok("bad union interval type");
    let (e2, n2) = r2.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(e2.wrong + n2.wrong, 0, "{}", r2.render());
    assert!(e2.both_fail > 0, "expected interval type error\n{}", r2.render());

    // 3. Non-total integer bound (`1 \div (p - 2)`) on a later element `p = 2`
    //    must still fail via upfront validation even though `p = 1, b = 1` matches `b = 1`.
    let bad_union_div = r#"EXTENDS Integers
VARIABLES x, m
Init == x = 1 /\ m = 2
Next == UNCHANGED <<x, m>>
Inv == \E b \in UNION {1 .. (2 + (1 \div (p - m))) : p \in 1..2} : b = x
"#;
    let h3 = Harness::new(&module("BadUnionIntervalDiv", bad_union_div), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let r3 = h3.run_reachable(5);
    r3.assert_ok("bad union interval div");
    let (e3, n3) = r3.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(e3.wrong + n3.wrong, 0, "{}", r3.render());
    assert!(e3.both_fail > 0, "expected div-by-zero error on p=2\n{}", r3.render());

    // 4. Strict evaluation of second operand in `{1} \cup (1 .. (1 \div (k - 2)))`.
    let bad_cup_div = r#"EXTENDS Integers
VARIABLES x, k
Init == x = 1 /\ k = 2
Next == UNCHANGED <<x, k>>
Inv == x \in ({1} \cup (1 .. (1 \div (k - 2))))
"#;
    let h4 = Harness::new(&module("BadCupIntervalDiv", bad_cup_div), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let r4 = h4.run_reachable(5);
    r4.assert_ok("bad cup interval div");
    let (e4, n4) = r4.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(e4.wrong + n4.wrong, 0, "{}", r4.render());
    assert!(e4.both_fail > 0, "expected div-by-zero error in right operand\n{}", r4.render());

    // 5. Non-total predicate body must NOT be reordered by UNION flattening:
    //    TLC's normalized union visits `1` first (div by zero) before `3`
    //    (which would short-circuit `\E` to TRUE if flattened in `p` order).
    let pred_order = r#"EXTENDS Integers
VARIABLES n
Init == n = 4
Next == UNCHANGED n
Inv == \E x \in UNION {((n - p) .. (n - p + 1)) \cap (1 .. n) : p \in 1..3} : (x = 3) \/ (1 \div (x - 1) = 10)
"#;
    let h5 = Harness::new(&module("UnionQuantPredOrderErr", pred_order), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let r5 = h5.run_reachable(5);
    r5.assert_ok("union quant predicate error order");
    let (e5, n5) = r5.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(e5.wrong + n5.wrong, 0, "{}", r5.render());
    assert!(e5.both_fail > 0, "expected div-by-zero error in normalized UNION order\n{}", r5.render());

    // 6. A single intersection `(p..n) \cap (1..n)` materializes an eager set
    //    in TLC and must still enforce `-maxSetSize` rather than flattening.
    let cap_limit = r#"EXTENDS Integers
VARIABLES n
Init == n = 1000005
Next == UNCHANGED n
InvUnion == \E x \in UNION {(p .. n) \cap (1 .. n) : p \in 1..2} : x = 1
InvPlain == \E x \in ((1 .. n) \cap (1 .. n)) : x = 1
"#;
    let h6 = Harness::new(&module("UnionCapMaxSetSize", cap_limit), "INIT Init\nNEXT Next\nINVARIANTS InvUnion InvPlain\n");
    let r6 = h6.run_reachable(5);
    r6.assert_ok("single intersection enforces maxSetSize");
    for inv in ["invariant InvUnion", "invariant InvPlain"] {
        let (e6, n6) = r6.tallies.get(inv).expect("inv evaluated");
        assert_eq!(e6.wrong + n6.wrong, 0, "{}", r6.render());
        assert!(e6.both_fail > 0, "expected maxSetSize error in {inv}\n{}", r6.render());
    }

    // 7. 32-bit interval-size overflow during outer `SetMap` normalization must
    //    be preserved instead of returning TRUE from the first interval.
    let i32_interval = r#"EXTENDS Integers
VARIABLES n
Init == n = 0
Next == UNCHANGED n
Inv == \E x \in UNION {0 .. (IF p = 1 THEN n ELSE 2147483647) : p \in 1..2} : x = 0
"#;
    let h7 = Harness::new(&module("UnionIntervalSize32Err", i32_interval), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let r7 = h7.run_reachable(5);
    r7.assert_ok("union interval 32-bit size error");
    let (e7, n7) = r7.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(e7.wrong + n7.wrong, 0, "{}", r7.render());
    assert!(e7.both_fail > 0, "expected 32-bit interval-size error\n{}", r7.render());

    // 8. Flattening a union of plain intervals must still enforce `-maxSetSize`
    //    on the combined union cardinality before evaluating the predicate.
    //    Bounds stay within `int_range`'s 2^20 cap so `interval_span` is `Some`
    //    and the combined `-maxSetSize` guard itself rejects flattening.
    let plain_union_limit = r#"EXTENDS Integers
VARIABLES n
Init == n = 500001
Next == UNCHANGED n
Inv == \E x \in UNION {(p * n) .. (p * n + 500000) : p \in 0..1} : x = 0
"#;
    let h8 = Harness::new(&module("UnionPlainIntervalMaxSetSize", plain_union_limit), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let r8 = h8.run_reachable(5);
    r8.assert_ok("union plain interval maxSetSize");
    let (e8, n8) = r8.tallies.get("invariant Inv").expect("Inv evaluated");
    assert_eq!(e8.wrong + n8.wrong, 0, "{}", r8.render());
    assert!(e8.both_fail > 0, "expected maxSetSize error on plain interval UNION\n{}", r8.render());
}

#[test]
fn union_quant_over_encoded_sets_lowers_natively() {
    let src = r#"EXTENDS Integers
VARIABLES sets, target
Init ==
  /\ sets = [i \in 1..3 |-> {i, i + 1}]
  /\ target = 2
Next ==
  /\ sets' = [sets EXCEPT ![1] = {1, 3}]
  /\ target' \in 1..5
InvEx  == \E x \in UNION {sets[i] : i \in 1..3} : x = target
InvAll == \A x \in UNION {sets[i] : i \in 1..3} : x \in 1..4
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS InvEx InvAll\n";
    let h = Harness::new(&module("UnionQuantEncodedSets", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());
    for inv in ["invariant InvEx", "invariant InvAll"] {
        let ir = h.dump(inv);
        assert!(!ir.contains("ValOp"), "unexpected ValOp in {inv}:\n{ir}");
        assert!(!ir.contains("Interp"), "unexpected Interp in {inv}:\n{ir}");
    }
    let mut report = h.run_reachable(30);
    h.run_random(&mut Rng::new(seed(0x2065)), 30, &mut report);
    report.assert_ok("union quant over encoded sets");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
}

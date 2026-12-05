//! End-to-end compiler, IR, and differential tests for:
//! 1. Compile-time column projection of constant indexed tables (`C[idx].f1...fk`,
//!    `C[idx]...[const_key]`, `Len(C[idx]...)`, and `const_key \in DOMAIN C[idx]...`)
//!    over heterogeneous tuples and 0-based / 1-based / sparse integer functions,
//!    including `LET` vs 0-ary `Def` aliases, primed indices, and exact missing-field
//!    / out-of-bounds error preservation.
//! 2. Pure boolean quantifier simplifications (`\E` / `\A` in expressions):
//!    unused binder elimination, binder-invariant conjunct/disjunct hoisting across
//!    1/2/3 binders, encoded subset domain narrowing (`BigSet -> SmallSet`), and
//!    strict error-order / empty-domain negative tests.

use std::sync::Arc;

use tlx_compile::enc;
use tlx_eval::InterpModel;
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, seed, spec, Rng};

fn model(name: &str, src: &str, cfg: &str) -> Arc<InterpModel> {
    Arc::new(spec::load(&module(name, src), cfg))
}

fn check_both_error(name: &str, src: &str, cfg: &str) {
    let interp = model(name, src, cfg);
    let opts = Options { check_deadlock: false, ..Options::default() };
    let interp_out = explore(&*interp, &opts).outcome;
    assert!(matches!(interp_out, Outcome::Error(_)), "{name}: expected interpreter error, got {interp_out:?}");

    let (_enc, comp_rep) = enc::check(interp, &opts, 4).expect("compiled driver");
    assert!(
        matches!(comp_rep.outcome, Outcome::Error(_)),
        "{name}: expected compiled error matching interpreter, got {:?}",
        comp_rep.outcome
    );
}

fn assert_no_boxed_proj(label: &str, ir: &str) {
    assert!(!ir.contains("ValField"), "{label}: unexpected ValField in IR:\n{ir}");
    assert!(!ir.contains("Apply("), "{label}: unexpected Apply in IR:\n{ir}");
    assert!(!ir.contains("ValOp"), "{label}: unexpected ValOp in IR:\n{ir}");
}

// ---------------------------------------------------------------------------
// 1. Constant-Table Column Projection
// ---------------------------------------------------------------------------

#[test]
fn const_table_column_projection_lowers_without_boxed_ops() {
    let src = r#"EXTENDS Integers, Sequences
VARIABLES l, ok, sender, entriesLen

Log == <<
    [tag |-> "A", x |-> 10, entries |-> <<>>, peers |-> {"s1"}],
    [tag |-> "B", msg |-> [from |-> "s1", term |-> 2], entries |-> <<[t |-> 7]>>, peers |-> {"s1", "s2"}],
    [tag |-> "C", msg |-> [from |-> "s2", term |-> -1], entries |-> <<[t |-> 3], [t |-> 5]>>, peers |-> {}]
>>

line == Log[l]

Init == l = 1 /\ ok = FALSE /\ sender = "s1" /\ entriesLen = 0

StepA ==
    /\ l <= Len(Log)
    /\ line.tag = "A"
    /\ ~("msg" \in DOMAIN line)
    /\ line.x = 10
    /\ Len(line.entries) = 0
    /\ sender \in line.peers
    /\ l' = l + 1
    /\ ok' = FALSE
    /\ sender' = "s1"
    /\ entriesLen' = Len(line.entries)

StepB ==
    /\ l <= Len(Log)
    /\ line.tag = "B"
    /\ "msg" \in DOMAIN line
    /\ line.msg.from = "s1"
    /\ line.msg.term = 2
    /\ line.entries[1].t = 7
    /\ l' = l + 1
    /\ ok' = TRUE
    /\ sender' = line.msg.from
    /\ entriesLen' = Len(line.entries)

StepC ==
    /\ l <= Len(Log)
    /\ line.tag = "C"
    /\ "msg" \in DOMAIN line
    /\ line.msg.from = "s2"
    /\ line.msg.term = -1
    /\ line.entries[2].t = 5
    /\ l' = l + 1
    /\ ok' = TRUE
    /\ sender' = line.msg.from
    /\ entriesLen' = Len(line.entries)

Next == StepA \/ StepB \/ StepC

Inv ==
    (l <= Len(Log)) =>
        ((line.tag = "B" /\ line.msg.from = "s1" /\ line.msg.term = 2)
         \/ ("msg" \notin DOMAIN line /\ line.x = 10)
         \/ (line.tag = "C" /\ line.msg.term = -1))
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let h = Harness::new(&module("ConstTableProj", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    for name in ["StepA", "StepB", "StepC", "Inv"] {
        let ir = h.dump(name);
        assert_no_boxed_proj(name, &ir);
    }
    let inv_ir = h.dump("Inv");
    assert!(inv_ir.contains("Lookup"), "expected Lookup in Inv IR:\n{inv_ir}");
    assert!(inv_ir.contains("Recode"), "expected Recode in Inv IR:\n{inv_ir}");

    let mut report = h.run_reachable(40);
    h.run_random(&mut Rng::new(seed(0x2081)), 40, &mut report);
    report.assert_ok("const table column projection");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
    assert_eq!(native.unsupported, 0, "{}", report.render());
}

#[test]
fn const_table_projection_let_alias_and_zero_based_sparse_fcn() {
    let src = r#"EXTENDS Integers, Sequences, TLC
VARIABLES idx, matched

ZeroBased == [i \in 0..2 |->
    IF i = 0 THEN [tag |-> "A", x |-> 10]
    ELSE IF i = 1 THEN [tag |-> "B", msg |-> [from |-> "s1", term |-> 2]]
    ELSE [tag |-> "C", msg |-> [from |-> "s2", term |-> 9]]]

Sparse == (0 :> [tag |-> "A", v |-> 1]) @@ (2 :> [tag |-> "C", v |-> 3])

Init == idx = 0 /\ matched = FALSE

Next ==
    /\ idx < 2
    /\ LET line == ZeroBased[idx]
           m == line.msg
       IN \/ (line.tag = "A" /\ "msg" \notin DOMAIN line /\ Sparse[idx].v = 1 /\ matched' = FALSE)
          \/ (line.tag = "B" /\ "msg" \in DOMAIN line /\ m.from = "s1" /\ m.term = 2 /\ matched' = TRUE)
    /\ idx' = idx + 1

Inv ==
    LET row == ZeroBased[idx]
    IN (row.tag = "B" /\ row.msg.from = "s1" /\ row.msg.term = 2)
       \/ (row.tag = "A" /\ row.x = 10 /\ Sparse[idx].tag = "A")
       \/ (row.tag = "C" /\ row.msg.term = 9 /\ Sparse[idx].v = 3)
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let h = Harness::new(&module("ConstTableLetZeroBased", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    for name in ["Next", "Inv"] {
        let ir = h.dump(name);
        assert_no_boxed_proj(name, &ir);
        assert!(ir.contains("Lookup"), "expected Lookup in {name} IR:\n{ir}");
    }

    let mut report = h.run_reachable(40);
    h.run_random(&mut Rng::new(seed(0x2082)), 40, &mut report);
    report.assert_ok("const table LET alias and 0-based/sparse Fcn");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
}

#[test]
fn const_table_projection_primed_index_lowers_natively() {
    let src = r#"EXTENDS Integers
VARIABLES l, tagSeen
Log == << [tag |-> "A", v |-> 1], [tag |-> "B", v |-> 2], [tag |-> "C", v |-> 3] >>
line == Log[l]

Init == l = 1 /\ tagSeen = "A"
Next ==
    /\ l < 3
    /\ l' = l + 1
    /\ line'.v = l'
    /\ tagSeen' = line'.tag
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let h = Harness::new(&module("ConstTablePrimed", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());
    let ir = h.dump("Next");
    assert_no_boxed_proj("Next", &ir);
    assert!(ir.contains("Lookup"), "expected Lookup in Next IR:\n{ir}");

    let report = h.run_reachable(20);
    report.assert_ok("const table primed index");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
}

#[test]
fn const_table_missing_field_and_out_of_bounds_preserve_errors() {
    // Missing field `.msg` on row 1 (unguarded).
    let missing_field = r#"EXTENDS Integers
VARIABLES l
Log == << [tag |-> "A", x |-> 10], [tag |-> "B", msg |-> [from |-> "s1", term |-> 2]] >>
line == Log[l]
Init == l = 1
Next == l' = l
Inv == line.msg.term = 2
"#;
    check_both_error("ConstTableMissingField", missing_field, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    // Out-of-bounds index l = 99.
    let oob = r#"EXTENDS Integers
VARIABLES l
Log == << [tag |-> "A", x |-> -1], [tag |-> "B", x |-> 2] >>
line == Log[l]
Init == l = 99
Next == l' = l
Inv == line.x = -1
"#;
    check_both_error("ConstTableOob", oob, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    // Sparse function hole key l = 1 (domain is {0, 2}).
    let sparse_hole = r#"EXTENDS Integers, TLC
VARIABLES l
Sparse == (0 :> [v |-> -1]) @@ (2 :> [v |-> 5])
Init == l = 1
Next == l' = l
Inv == Sparse[l].v = -1
"#;
    check_both_error("ConstTableSparseHole", sparse_hole, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
}

// ---------------------------------------------------------------------------
// 2. Boolean Quantifier Pruning, Guard Hoisting & Subset Narrowing
// ---------------------------------------------------------------------------

#[test]
fn quant_prunes_unused_binder_and_narrows_subset_in_exists_and_forall() {
    let src = r#"EXTENDS Integers, FiniteSets
VARIABLES bcast, flag, target

Big == 1..12

Init == bcast = {} /\ flag = FALSE /\ target = 3

Add ==
    \E m \in Big :
        /\ m \notin bcast
        /\ Cardinality(bcast) < 3
        /\ bcast' = bcast \cup {m}
        /\ flag' = ~flag
        /\ target' = target

CheckExists == \E unused \in 1..4, m \in Big : m \in bcast /\ m > 0
CheckForallImp == \A unused \in 1..4, m \in Big : (m \in bcast) => m <= 12
CheckForallOr == \A m \in Big : (m \notin bcast) \/ m >= 1
CheckHoist == \E a \in 1..4, b \in 1..6 : flag /\ a > 2 /\ b \in bcast /\ a + b > target
CheckTriple == \E u \in 1..3, a \in 1..4, b \in Big : flag /\ a >= 2 /\ b \in bcast /\ a + b >= 3

Next == Add
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT CheckExists CheckForallImp CheckForallOr CheckHoist CheckTriple\n";
    let h = Harness::new(&module("QuantOptCore", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    // `CheckExists`: `unused \in 1..4` eliminated, `m \in Big` narrowed to `m \in bcast` (1 exists loop, no constelems).
    let ex_ir = h.dump("CheckExists");
    assert_eq!(ex_ir.matches("exists ").count(), 1, "expected exactly 1 exists loop in CheckExists:\n{ex_ir}");
    assert!(!ex_ir.contains("constelems"), "expected no constelems loop over 1..4 or Big in CheckExists:\n{ex_ir}");

    // `CheckForallImp` & `CheckForallOr`: single forall over `bcast`, no `constelems`.
    for name in ["CheckForallImp", "CheckForallOr"] {
        let ir = h.dump(name);
        assert_eq!(ir.matches("forall ").count(), 1, "expected 1 forall loop in {name}:\n{ir}");
        assert!(!ir.contains("constelems"), "expected no constelems in {name}:\n{ir}");
    }

    // `CheckTriple`: unused `u \in 1..3` eliminated, `flag` hoisted outside all loops, `b \in Big` narrowed to `b \in bcast`.
    let tri_ir = h.dump("CheckTriple");
    assert_eq!(tri_ir.matches("exists ").count(), 2, "expected 2 exists loops (a and bcast) in CheckTriple:\n{tri_ir}");
    let flag_pos = tri_ir.find("var 1").expect("flag var 1 in CheckTriple");
    let exists_pos = tri_ir.find("exists ").expect("exists in CheckTriple");
    assert!(flag_pos < exists_pos, "expected `flag` hoisted before exists in CheckTriple:\n{tri_ir}");

    let mut report = h.run_reachable(60);
    h.run_random(&mut Rng::new(seed(0x2083)), 60, &mut report);
    report.assert_ok("quantifier pruning, hoisting, and subset narrowing");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());
}

#[test]
fn quant_runtime_unused_binder_and_sorted_map_dom_narrowing() {
    let src = r#"EXTENDS Integers, TLC
VARIABLES rset, mp, x

Init == rset = {} /\ mp = [k \in {} |-> 0] /\ x = 1

Step ==
    \/ /\ rset' = rset \cup {1, 2}
       /\ mp' = (1 :> 10) @@ (200 :> 20)
       /\ x' = x
    \/ /\ rset' = {}
       /\ mp' = [k \in {} |-> 0]
       /\ x' = 2

RuntimeUnusedEx == \E u \in rset : x = 1
RuntimeUnusedAll == \A u \in rset : x = 1
RuntimeUnusedDotDot == \E u \in rset, k \in 1..x : k > 0
MapDomHoist == \E k \in DOMAIN mp : x = 1 /\ mp[k] >= 10
MapDomNarrow == \E k \in 1..250 : k \in DOMAIN mp /\ mp[k] = 20

Next == Step
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT RuntimeUnusedEx RuntimeUnusedAll RuntimeUnusedDotDot MapDomHoist MapDomNarrow\n";
    let h = Harness::new(&module("QuantRuntimeUnused", src), cfg);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "unexpected host regions: {:?}", h.not_native());

    // `RuntimeUnusedEx` and `RuntimeUnusedAll` eliminate the loop into a `BitCard > 0` check.
    for name in ["RuntimeUnusedEx", "RuntimeUnusedAll"] {
        let ir = h.dump(name);
        assert!(!ir.contains("exists ") && !ir.contains("forall "), "expected loop elided in {name}:\n{ir}");
    }
    let dd_ir = h.dump("RuntimeUnusedDotDot");
    assert_eq!(dd_ir.matches("exists ").count(), 1, "expected single IntRange loop in RuntimeUnusedDotDot:\n{dd_ir}");
    let md_ir = h.dump("MapDomNarrow");
    assert!(!md_ir.contains("constelems"), "expected MapDomNarrow to iterate DOMAIN mp directly:\n{md_ir}");

    let report = h.run_reachable(20);
    report.assert_ok("runtime unused binder and map dom narrowing");
    let (exec, native) = report.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", report.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", report.render());

    // Empty-domain guard check: when `rset = {}` and `x = 2`, `(1 \div (x - 2))` must NOT be evaluated!
    let empty_ok = r#"EXTENDS Integers
VARIABLES rset, x
Init == rset = {} /\ x = 2
Next == rset' = rset /\ x' = x
Inv == ~(\E u \in rset : (1 \div (x - 2) > 0) /\ u = 1)
    /\ (\A u \in rset : (1 \div (x - 2) > 0) \/ u = 1)
"#;
    let h2 = Harness::new(&module("QuantEmptyNoError", empty_ok), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let rep2 = h2.run_reachable(10);
    rep2.assert_ok("empty domain must not evaluate hoisted fallible guard");
}

#[test]
fn quant_negative_error_order_prevents_unsound_reordering() {
    // 1. Must NOT reorder `x \in bcast` ahead of fallible `1 \div (x - 2) > 0`.
    let reorder_subset = r#"EXTENDS Integers
VARIABLES bcast
Init == bcast = {1}
Next == bcast' = bcast
Inv == \E x \in 1..3 : (1 \div (x - 2) > 0) /\ (x \in bcast)
"#;
    check_both_error("QuantNoReorderSubset", reorder_subset, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    // 2. Must NOT hoist later invariant `y = 0` (FALSE when y = 1) ahead of fallible `1 \div (x - 2) > 0`.
    let hoist_past_fallible = r#"EXTENDS Integers
VARIABLES y
Init == y = 1
Next == y' = y
Inv == \E x \in 1..3 : (1 \div (x - 2) > 0) /\ (y = 0)
"#;
    check_both_error("QuantNoHoistPastFallible", hoist_past_fallible, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    // 3. Must NOT narrow when BigSet contains elements incomparable with SmallSet (`"a"` vs Int).
    let incomparable = r#"EXTENDS Integers
VARIABLES bcast
Init == bcast = {1}
Next == bcast' = bcast
Inv == \E x \in {1, "a"} : x \in bcast /\ x = 2
"#;
    check_both_error("QuantNoNarrowIncomparable", incomparable, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    // 4. Must NOT hoist a later total guard (`~done` / `done`) ahead of an
    //    earlier unhoisted fallible invariant guard (`<<7>>[i] = 7`), even
    //    after an earlier total guard (`enabled`) already hoisted.
    let hoist_past_fallible_inv_exists = r#"EXTENDS Integers
VARIABLES enabled, done, i
Init == enabled = TRUE /\ done = TRUE /\ i = 2
Next == UNCHANGED <<enabled, done, i>>
Inv == ~(\E x \in 1..3 : x = 1 /\ enabled /\ <<7>>[i] = 7 /\ ~done)
"#;
    check_both_error("QuantNoHoistPastFallibleInvExists", hoist_past_fallible_inv_exists, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    let hoist_past_fallible_inv_forall = r#"EXTENDS Integers
VARIABLES enabled, done, i
Init == enabled = TRUE /\ done = TRUE /\ i = 2
Next == UNCHANGED <<enabled, done, i>>
Inv == \A x \in 1..3 : (x = 1 /\ enabled /\ <<7>>[i] = 7) => done
"#;
    check_both_error("QuantNoHoistPastFallibleInvForall", hoist_past_fallible_inv_forall, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    // 5. Pruning an unused runtime-empty bound must NOT hide enumeration
    //    validation of a remaining non-set domain (in either order or polarity).
    let prune_before_invalid_exists = r#"EXTENDS Integers
VARIABLES pending, i
Rows == <<[members |-> {1}], [members |-> 2]>>
Init == pending = {1} /\ i = 1
Next == pending = {1} /\ pending' = {} /\ i' = 2
Inv == ~(\E u \in pending, y \in Rows[i].members : y = 2)
"#;
    check_both_error("QuantNoPruneSkipInvalidDomExists", prune_before_invalid_exists, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    let prune_before_invalid_forall = r#"EXTENDS Integers
VARIABLES pending, i
Rows == <<[members |-> {1}], [members |-> 2]>>
Init == pending = {1} /\ i = 1
Next == pending = {1} /\ pending' = {} /\ i' = 2
Inv == \A u \in pending, y \in Rows[i].members : y = 1
"#;
    check_both_error("QuantNoPruneSkipInvalidDomForall", prune_before_invalid_forall, "INIT Init\nNEXT Next\nINVARIANT Inv\n");

    let invalid_before_prune_exists = r#"EXTENDS Integers
VARIABLES pending, i
Rows == <<[members |-> {1}], [members |-> 2]>>
Init == pending = {1} /\ i = 1
Next == pending = {1} /\ pending' = {} /\ i' = 2
Inv == ~(\E y \in Rows[i].members, u \in pending : y = 2)
"#;
    check_both_error("QuantNoPruneSkipEarlierInvalidDom", invalid_before_prune_exists, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
}

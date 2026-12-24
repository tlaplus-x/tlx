//! Differential tests for the field-level comparability of a set whose
//! elements are records from several union arms, each arm holding typed model
//! values of one type (CCF's `{history[i] : i \in RwTxResponseCommittedEventIndexes}`),
//! and for the iteration order of an encoded set of sequences.
//!
//! The element shape of the CCF set is a union of records whose `type` (and
//! `status`) fields hold model values: TLC refuses to compare two typed model
//! values of different types, so the layout keeps each arm's field universe to
//! one type (see `tlx-layout`'s `extend_atoms`) and the set is encoded instead
//! of staying in the interpreter. Its consumers are the reachable ones:
//! `SetToSeq` iterates the encoded set in TLC order (the ordering plan covers
//! sequences too, see `encoded_order`'s `order_safe`) and `SortSeq` sorts it
//! with the lowered comparator.
//!
//! The interpreter is the oracle for every state. The invariants below are
//! functions of the sorted sequence, of the set's iteration order and of a
//! comparison TLC refuses to make, so a wrong order, a missing error or a
//! dropped member shows up as a differing verdict.

use tlx_testkit::diff::Harness;

/// CCF's history: three record arms, `type` of one model-value type per arm,
/// one arm holding a sequence, and a set built from the indexes of one arm.
/// `obs` is a set of sequences of different lengths, whose TLC order
/// (lengths first, then the elements) differs from the lexicographic one.
const SPEC: &str = r#"---- MODULE FieldComparability ----
EXTENDS Integers, Sequences, SequencesExt, FiniteSets, TLC

CONSTANT T_a, T_b, S_c

VARIABLES history, obs

Limit == 3

TxID(v, s) == <<v, s>>
View(t) == t[1]
SeqNum(t) == t[2]

Observed(i) == [j \in 1..i |-> j]
Shorty == <<5>>
Longy == <<1, 1>>
Thrice == <<2, 2, 2>>

TxIDStrictlyLessThan(x, y) ==
    \/ View(x) < View(y)
    \/ /\ View(x) = View(y)
       /\ SeqNum(x) < SeqNum(y)

Neverless(x, y) == FALSE

A(i) == [tx |-> i, type |-> T_a]
B(i) == [type |-> T_b, tx_id |-> TxID(0, i), status |-> S_c]
C(i) == [tx |-> i, type |-> T_a, observed |-> Observed(i), tx_id |-> TxID(0, i)]

Init == history = <<>> /\ obs = {}

Next == \/ Len(history) < Limit /\ history' = Append(history, A(Len(history))) /\ UNCHANGED obs
        \/ Len(history) < Limit /\ history' = Append(history, B(Len(history))) /\ UNCHANGED obs
        \/ Len(history) < Limit /\ history' = Append(history, C(Len(history))) /\ UNCHANGED obs
        \/ obs' = obs \cup {Shorty} /\ UNCHANGED history
        \/ obs' = obs \cup {Longy} /\ UNCHANGED history
        \/ obs' = obs \cup {Thrice} /\ UNCHANGED history

Indexes == {i \in DOMAIN history : history[i].type = T_b}
S == {history[i] : i \in Indexes}
Sorted == SortSeq(SetToSeq(S), LAMBDA x, y : TxIDStrictlyLessThan(x.tx_id, y.tx_id))

\* The members, the size, and the order the sort puts them in.
Inv == /\ Len(Sorted) = Cardinality(S)
       /\ \A i \in 1..Len(Sorted) : Sorted[i] \in S
       /\ \A i \in 1..Len(Sorted)-1 : SeqNum(Sorted[i].tx_id) < SeqNum(Sorted[i+1].tx_id)

\* A comparator that never orders makes the sort stable, so the result is the
\* set's iteration order: the first of the sequences is the shortest only when
\* the iteration is TLC's (lengths first; lexicographic would put <<1,1>>
\* before <<5>>).
ObsInv == LET seq == SortSeq(SetToSeq(obs), LAMBDA x, y : Neverless(x, y)) IN
          /\ Len(seq) = Cardinality(obs)
          /\ \A i \in 1..Len(seq)-1 : Len(seq[i]) <= Len(seq[i+1])

\* A field one of the arms does not have: TLC fails while the set map is
\* built, and the compiled tiers must fail too, not answer a value.
ErrInv == Cardinality({history[i].tx_id : i \in DOMAIN history}) >= 0
====
"#;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nINVARIANT ObsInv\nINVARIANT ErrInv\n\
CHECK_DEADLOCK FALSE\nCONSTANT T_a = T_a\nCONSTANT T_b = T_b\nCONSTANT S_c = S_c\n";

/// The layout settles on the shapes above from the reachable states.
fn harness() -> Harness {
    Harness::new(SPEC, CFG)
}

/// The set of union records is encoded and read natively: every state agrees
/// with the interpreter, and no state is answered wrongly.
#[test]
fn union_of_records_with_typed_model_values_is_encoded() {
    let h = harness();
    let report = h.run_reachable(400);
    report.assert_ok(SPEC);
    let (exec, native) = report.tallies.get("invariant Inv").expect("invariant Inv evaluated");
    assert!(exec.agree > 0, "{}", report.render());
    assert_eq!(native.wrong + native.unsupported, 0, "{}", report.render());
    assert!(native.agree > 0, "{}", report.render());
}

/// `SetToSeq` of an encoded set of sequences of different lengths iterates in
/// TLC's order: the stable sort above reproduces it exactly.
#[test]
fn set_of_sequences_iterates_in_tlc_order() {
    let h = harness();
    let report = h.run_reachable(400);
    report.assert_ok(SPEC);
    let (exec, native) = report.tallies.get("invariant ObsInv").expect("invariant ObsInv evaluated");
    assert!(exec.agree > 0, "{}", report.render());
    assert_eq!(native.wrong + native.unsupported, 0, "{}", report.render());
    assert!(native.agree > 0, "{}", report.render());
}

/// An error stays an error: reading a field an arm of the union does not have
/// fails while the set is built, in the interpreter and in the compiled tiers.
#[test]
fn a_missing_field_still_fails_in_a_set_map() {
    let h = harness();
    let report = h.run_reachable(400);
    report.assert_ok(SPEC);
    let (exec, native) = report.tallies.get("invariant ErrInv").expect("invariant ErrInv evaluated");
    assert!(exec.both_fail > 0, "{}", report.render());
    assert!(native.both_fail + native.unsupported > 0, "{}", report.render());
}

#[test]
fn literal_projection_does_not_skip_fallible_unassigned_or_multi_elem_set_components() {
    use std::sync::Arc;
    use tlx_compile::ir::ExprKind;
    use tlx_compile::lower::Lowerer;
    use tlx_compile::types::Typing;
    use tlx_layout::{Layout, Shape};
    use tlx_runtime::{Model, Outcome};
    use tlx_testkit::spec;
    use tlx_value::Value;

    use crate::support::assert_explore_all_backends_and_paranoid;

    // 1. Multi-element set literals in unselected components (`[a |-> {x, "s"}, b |-> 42].b`,
    //    `<<{x, "s"}, 42>>[2]`, `[a |-> {x, "s"}, b |-> 42]["b"]`, 3+ fields/elements,
    //    and operator-wrapped `Op(x).b`) must NOT be skipped by `others_infallible`,
    //    while valid comparable singletons (`[a |-> {x}, b |-> 42].b`, `<<{x}, 42>>[2]`)
    //    still project directly to the selected literal component.
    let set_proj_src = r#"---- MODULE LiteralProjectionInfallibility ----
EXTENDS Integers
VARIABLE x
Op(v) == [a |-> {v, "s"}, b |-> 42]
Op3(v) == [a |-> 0, b |-> {v, "s"}, c |-> 42]
Init == x = 1
Next == x' = x
InvRecField == [a |-> {x, "s"}, b |-> 42].b = 42
InvTupleIdx == <<{x, "s"}, 42>>[2] = 42
InvRecSub == [a |-> {x, "s"}, b |-> 42]["b"] = 42
InvRec3 == [a |-> 0, b |-> {x, "s"}, c |-> 42].c = 42
InvTuple3 == <<0, {x, "s"}, 42>>[3] = 42
InvOpWrap == Op(x).b = 42
InvOpWrap3 == Op3(x).c = 42
InvSingletonRec == [a |-> {x}, b |-> 42].b = 42
InvSingletonTuple == <<{x}, 42>>[2] = 42
InvSingletonSub == [a |-> {x}, b |-> 42]["b"] = 42
====
"#;
    let set_proj_cfg = "INIT Init\nNEXT Next\n\
INVARIANTS InvRecField InvTupleIdx InvRecSub InvRec3 InvTuple3 InvOpWrap InvOpWrap3 \
InvSingletonRec InvSingletonTuple InvSingletonSub\n\
CHECK_DEADLOCK FALSE\n";
    let base = Arc::new(spec::load(set_proj_src, set_proj_cfg));
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 1, hi: 1 }]));
    let mut lw = Lowerer::with_typing(&base.ip, Typing::new(layout.clone()));
    let invs: Vec<_> = base.invariant_exprs().iter().zip(base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
    let by_name = |name: &str| &invs.iter().find(|p| &*p.name == name).unwrap().body;
    for must_not_fold in ["InvRecField", "InvTupleIdx", "InvRecSub", "InvRec3", "InvTuple3", "InvOpWrap", "InvOpWrap3"] {
        assert!(
            !matches!(&*by_name(must_not_fold).kind, ExprKind::Const(Value::Bool(true))),
            "{must_not_fold} must not fold away multi-element set component: {:?}",
            by_name(must_not_fold)
        );
    }
    for must_fold in ["InvSingletonRec", "InvSingletonTuple", "InvSingletonSub"] {
        assert!(
            matches!(&*by_name(must_fold).kind, ExprKind::Const(Value::Bool(true))),
            "{must_fold} with comparable singleton set should still project cleanly: {:?}",
            by_name(must_fold)
        );
    }
    let rep = assert_explore_all_backends_and_paranoid(set_proj_src, set_proj_cfg, &layout, "multi-element vs singleton projection");
    assert_eq!(rep.outcome, Outcome::Ok);

    // 2. Unassigned primed variable in unselected component: `([a |-> y, b |-> 1].b)'`,
    //    `<<y, 1>>[2]'`, `([a |-> y, b |-> 1]["b"])'`, 3+ fields, and operator-wrapped
    //    must raise TLC's unassigned-variable error across all backends and paranoid mode.
    for (label, rhs) in [
        ("primed record field", "([a |-> y, b |-> 1].b)'"),
        ("primed tuple index", "(<<y, 1>>[2])'"),
        ("primed record subscript", "([a |-> y, b |-> 1][\"b\"])'"),
        ("primed 3-field record", "([a |-> 0, b |-> y, c |-> 1].c)'"),
        ("primed op-wrapped record", "(Op.b)'"),
    ] {
        let src = format!(
            "---- MODULE PrimedUnassignedProj ----\n\
EXTENDS Integers\n\
VARIABLES x, y\n\
Op == [a |-> y, b |-> 1]\n\
Init == x = 0 /\\ y = 0\n\
Next == x' = {rhs} /\\ y' = 2\n\
====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let lay = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 2 }]));
        let rep = assert_explore_all_backends_and_paranoid(&src, cfg, &lay, label);
        assert!(matches!(rep.outcome, Outcome::Error(_)), "{label}: expected runtime error, got {:?}", rep.outcome);
    }

    // 3. Unassigned Init variable in unselected component: `Init == x = [a |-> y, b |-> 1].b /\ y = 2`,
    //    tuple index, record subscript, 3+ fields, and operator-wrapped.
    for (label, rhs) in [
        ("init record field", "[a |-> y, b |-> 1].b"),
        ("init tuple index", "<<y, 1>>[2]"),
        ("init record subscript", "[a |-> y, b |-> 1][\"b\"]"),
        ("init 3-field record", "[a |-> 0, b |-> y, c |-> 1].c"),
        ("init op-wrapped record", "Op.b"),
    ] {
        let src = format!(
            "---- MODULE InitUnassignedProj ----\n\
EXTENDS Integers\n\
VARIABLES x, y\n\
Op == [a |-> y, b |-> 1]\n\
Init == x = {rhs} /\\ y = 2\n\
Next == UNCHANGED <<x, y>>\n\
====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let lay = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 2 }]));
        let rep = assert_explore_all_backends_and_paranoid(&src, cfg, &lay, label);
        assert!(matches!(rep.outcome, Outcome::Error(_)), "{label}: expected runtime error, got {:?}", rep.outcome);
    }

    // 4. Out-of-i32 `H::Num` and fallible operator-wrapped/div-by-zero unselected
    //    components must raise errors across all backends and paranoid mode.
    for (label, expr) in [
        ("num overflow record field", "[a |-> 2147483648, b |-> 42].b = 42"),
        ("num overflow tuple index", "<<2147483648, 42>>[2] = 42"),
        ("op-wrapped div-by-zero", "Op(x).b = 42"),
        ("record field div-by-zero", "[a |-> 1 \\div x, b |-> 42].b = 42"),
    ] {
        let src = format!(
            "---- MODULE FallibleProjComponent ----\n\
EXTENDS Integers\n\
VARIABLE x\n\
Op(v) == [a |-> 1 \\div v, b |-> 42]\n\
Init == x = 0\n\
Next == x' = x\n\
Inv == {expr}\n\
====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let lay = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1 }]));
        let rep = assert_explore_all_backends_and_paranoid(&src, cfg, &lay, label);
        assert!(matches!(rep.outcome, Outcome::Error(_)), "{label}: expected runtime error, got {:?}", rep.outcome);
    }

    // 5. Volatile and string-creating unselected components must not be skipped.
    let eff_src = r#"---- MODULE ProjectionEffects ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 1
Next == x' = x
InvVolatile ==
    /\ TLCSet(1, 0)
    /\ [a |-> IF TLCSet(1, TLCGet(1) + 1) THEN 0 ELSE 0, b |-> 42].b = 42
    /\ TLCGet(1) = 1
====
"#;
    let eff_cfg = "INIT Init\nNEXT Next\nINVARIANT InvVolatile\nCHECK_DEADLOCK FALSE\n";
    let eff_lay = Arc::new(Layout::new(vec![Shape::Int { lo: 1, hi: 1 }]));
    let rep = assert_explore_all_backends_and_paranoid(eff_src, eff_cfg, &eff_lay, "volatile unselected component");
    assert_eq!(rep.outcome, Outcome::Ok);
}

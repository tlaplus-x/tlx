//! Lowerings that keep a fold, a clamped sum, an equality of disjoint kinds
//! and a cartesian product with a constant operand native: before them each
//! was a host region (or an interpreter call) in every action that used it.
//! Each test checks that the functions are native and compares the compiled
//! tier with the interpreter on the reachable states and on random states of
//! the layout.
use std::collections::BTreeSet;

use tlx_testkit::diff::{expr_kinds, stmt_kinds, Harness};
use tlx_testkit::module;

/// The IR kinds of every lowered action and invariant of `h`.
fn all_kinds(h: &Harness) -> BTreeSet<&'static str> {
    let mut kinds = BTreeSet::new();
    for f in h.actions.iter().flatten() {
        stmt_kinds(&f.body, &mut kinds);
    }
    for p in &h.invariants {
        expr_kinds(&p.body, &mut kinds);
    }
    kinds
}

/// Native, without boxed nodes, and equal to the interpreter.
fn assert_native_and_agree(h: &Harness, what: &str, seed: u64) {
    assert!(h.not_native().is_empty(), "{what}: not native: {:?}", h.not_native());
    let k = all_kinds(h);
    assert!(!k.contains("ValOp") && !k.contains("Interp"), "{what}: boxed IR {k:?}");
    let mut report = h.run_reachable(2_000);
    h.run_random(&mut tlx_testkit::Rng::new(seed), 200, &mut report);
    report.assert_ok(what);
    let (ir, native) = report.totals();
    assert_eq!(native.unsupported, 0, "{what}: {}", report.render());
    assert!(ir.agree > 0 && native.agree > 0, "{what}: {}", report.render());
}

/// `Sum(S, f)` written as a `RECURSIVE` operator that takes one element with
/// `CHOOSE` and recurses on the rest (the idiom of specs that do not use the
/// Folds module) is lowered to a fold over the encoded set.
#[test]
fn recursive_set_sum_is_a_native_fold() {
    let src = module(
        "SetSumFold",
        r#"EXTENDS Naturals, FiniteSets
CONSTANTS P, Cap
VARIABLE on
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
W == [p \in P |-> 2]
Init == on = {}
Next == \/ \E p \in P : p \notin on /\ Sum(on, W) + W[p] <= Cap /\ on' = on \cup {p}
        \/ \E p \in on : on' = on \ {p}
Inv == Sum(on, W) <= Cap
"#,
    );
    let h = Harness::new(&src, "CONSTANTS P = {a, b, c, d} Cap = 6\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(all_kinds(&h).contains("Fold"), "the sum is not a fold");
    assert_native_and_agree(&h, "set sum", 5101);
}

/// `IF t < k THEN 0 ELSE t` is bounded below by `k`: a sum of such clamped
/// terms over a variable set has addends of one sign, so it folds too (over
/// a constant set the sum is unrolled instead).
#[test]
fn clamped_terms_fold() {
    let src = module(
        "ClampSum",
        r#"EXTENDS Integers
CONSTANT P
VARIABLES d, on
Max0(n) == IF n < 0 THEN 0 ELSE n
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
    IN S2(S)
Init == d = [p \in P |-> 0] /\ on = {}
Next == \/ \E p \in P : \E v \in -2..2 : d' = [d EXCEPT ![p] = v] /\ UNCHANGED on
        \/ \E p \in P : on' = on \cup {p} /\ UNCHANGED d
Over == Sum(on, [p \in P |-> Max0(d[p] - 1)])
Inv == Over <= 3
"#,
    );
    let h = Harness::new(&src, "CONSTANT P = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(all_kinds(&h).contains("Fold"), "the clamped sum is not a fold");
    assert_native_and_agree(&h, "clamped sum", 5102);
}

/// A model value is never equal to a tuple: comparing a variable whose range
/// is model values with a tuple is `FALSE` without a host comparison.
#[test]
fn model_value_against_tuple_is_native() {
    let src = module(
        "AtomTupleEq",
        r#"CONSTANTS G, Nodes, Idx
VARIABLE rsv
Cards == Nodes \X Idx
Init == rsv = [g \in G |-> CHOOSE n \in G : TRUE]
Next == \E g \in G, h \in G : rsv' = [rsv EXCEPT ![g] = h]
Taken(c) == \E g \in G : rsv[g] = c
Inv == \A c \in Cards : ~Taken(c)
"#,
    );
    let h = Harness::new(&src, "CONSTANTS G = {g1, g2} Nodes = {n1, n2} Idx = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_native_and_agree(&h, "model value against tuple", 5103);
}

/// `{x} \X Idx` with a constant `Idx`: the constant is encoded as a bitset
/// so the product is an encoded set, not a host value.
#[test]
fn product_with_a_constant_operand_is_native() {
    let src = module(
        "ConstProduct",
        r#"CONSTANTS Pods, Nodes, Idx
VARIABLE assign
NodeOf(c) == c[1]
Init == assign = [p \in Pods |-> {}]
Put(p) == assign[p] = {} /\ \E n \in Nodes, i \in Idx : assign' = [assign EXCEPT ![p] = {<<n, i>>}]
Move(p) == assign[p] # {} /\ \E c \in assign[p], c2 \in {NodeOf(CHOOSE x \in assign[p] : TRUE)} \X Idx :
              c2 # c /\ assign' = [assign EXCEPT ![p] = {c2}]
Next == \E p \in Pods : Put(p) \/ Move(p)
Inv == \A p \in Pods : assign[p] \subseteq Nodes \X Idx
"#,
    );
    let h = Harness::new(&src, "CONSTANTS Pods = {q1, q2} Nodes = {n1, n2} Idx = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_native_and_agree(&h, "product with a constant", 5104);
}

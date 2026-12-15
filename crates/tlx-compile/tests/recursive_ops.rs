//! `UNION {f(x) : x \in S}` over a runtime `S` (`UnionFold`) and the
//! cartesian product `A \X B` of two encoded sets, both lowered in
//! `lower/sets.rs`.
//!
//! TLC builds the set `{f(x) : x \in S}` before taking its union, so every
//! member is evaluated and an error in any of them is reported even when the
//! union would not need it; the folded lowering runs one loop over `S` in
//! enumeration order, evaluating each member once.
//!
//! - `union_fold_agrees_across_tiers` drives a spec whose invariants union
//!   singletons, two-element sets, filtered sets and a set of a set's own
//!   elements: the closure executor and the native tier (generated C, or the
//!   Cranelift library under `TLX_JIT=1`) must agree with the interpreter on
//!   every reachable and random state;
//! - `union_fold_evaluates_every_member` is the error-versus-value case: one
//!   member divides by zero on the state where the map is not empty, so a
//!   lowering that skipped a member (or that computed a value where TLC
//!   reports an error) would disagree;
//! - `cartesian_product_agrees_across_tiers` covers `\X` over encoded sets:
//!   membership, cardinality, a filter over the product and a nested
//!   quantifier over it, including the empty operand.

use tlx_testkit::diff::{DiffReport, Harness};
use tlx_testkit::{module, seed, Rng};

/// `S` grows, shifts and filters; the invariants union a map of it in four
/// shapes, so the fold is exercised with members of one and of two elements,
/// with a member computed by a filter and with a member enumerated from
/// another set.
const UNIONS: &str = r#"EXTENDS Naturals, FiniteSets
VARIABLES S, T
Init == S = {} /\ T = {1, 2}
Grow == \E i \in 1..4 : i \notin S /\ S' = S \cup {i} /\ T' = T
Shift == S' = {i - 1 : i \in S} /\ T' = T
Filt == S' = {j \in T : j > 1} /\ T' = T \cup {1}
Next == Grow \/ Shift \/ Filt
Inv1 == UNION { {i} : i \in S } = S
Inv2 == UNION { {i, i + 1} : i \in S } \subseteq 0..5
Inv3 == UNION { {j \in T : j > i} : i \in S } \subseteq T
Inv4 == \A i \in S : i \in UNION { {j} : j \in T }
Inv5 == Cardinality(UNION { {i} : i \in S }) <= 4
Inv6 == UNION { {i} : i \in T } \cup S = S \cup T
"#;
const UNIONS_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3 Inv4 Inv5 Inv6\n";

/// `S` starts at `{1}` and gains `2`; the member `5 \div (y - 2)` is a value
/// for `y = 1` and an error for `y = 2`, which TLC reaches because it
/// evaluates every member of the set map before the union.
const MEMBER_ERROR: &str = r#"EXTENDS Naturals, FiniteSets
VARIABLES S
Init == S = {1}
Add == S' = S \cup {2}
Drop == S' = {}
Next == Add \/ Drop
Inv == UNION { {1} \cup {5 \div (y - 2)} : y \in S } = {}
"#;
const MEMBER_ERROR_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// `A` and `B` are sets of small integers over which the product is built;
/// the invariants take its membership, its cardinality, a filter over it and
/// a doubly quantified membership, and `Inv6` reaches the empty product.
const PRODUCTS: &str = r#"EXTENDS Naturals, FiniteSets
VARIABLES A, B
Init == A = {} /\ B = {1, 2}
Grow == \E i \in 1..3 : i \notin A /\ A' = A \cup {i} /\ B' = B
Shrink == A' = A /\ B' = {j \in B : j > 1}
Swap == A' = B /\ B' = A
Next == Grow \/ Shrink \/ Swap
Inv1 == (A \X B) = (A \X B)
Inv2 == Cardinality(A \X B) = Cardinality(A) * Cardinality(B)
Inv3 == \A p \in A \X B : p[1] \in A /\ p[2] \in B
Inv4 == \A a \in A : \A b \in B : <<a, b>> \in A \X B
Inv5 == {p \in A \X B : p[1] = p[2]} \subseteq A \X B
Inv6 == (A = {} \/ B = {}) => (A \X B) = {}
"#;
const PRODUCTS_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3 Inv4 Inv5 Inv6\n";

/// The fold is lowered and every tier agrees on every reachable and random
/// state; no invariant falls back to the interpreter.
#[test]
fn union_fold_agrees_across_tiers() {
    let h = Harness::new(&module("UnionFold", UNIONS), UNIONS_CFG);
    let kinds = h.node_kinds();
    assert!(kinds.contains("UnionFold"), "the case does not lower UnionFold: {kinds:?}");
    assert!(kinds.contains("MapSet"), "the case does not lower MapSet: {kinds:?}");
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "not native: {:?} (notes: {:?})", h.not_native(), h.notes);
    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(0x0f01)), 300, &mut rep);
    rep.assert_ok("union fold");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(native.unsupported, 0, "{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep.render());
}

/// The member that divides by zero is reached, and every tier reports an
/// error for the states where `2 \in S` (never a value).
#[test]
fn union_fold_evaluates_every_member() {
    let h = Harness::new(&module("UnionFoldMemberError", MEMBER_ERROR), MEMBER_ERROR_CFG);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    let mut rep: DiffReport = h.run_reachable(20);
    h.run_random(&mut Rng::new(seed(0x0f02)), 50, &mut rep);
    rep.assert_ok("union fold member error");
    let (exec, native) = rep.totals();
    assert!(exec.both_fail > 0 || native.both_fail > 0, "the error path was not reached\n{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "a tier disagreed with the interpreter\n{}", rep.render());
}

/// The product is lowered and every tier agrees, including on the empty
/// operands and on the states where the elements do not fit the other side's
/// universe.
#[test]
fn cartesian_product_agrees_across_tiers() {
    let h = Harness::new(&module("CartesianProduct", PRODUCTS), PRODUCTS_CFG);
    let kinds = h.node_kinds();
    assert!(kinds.contains("Filter"), "the case does not lower Filter: {kinds:?}");
    assert!(kinds.contains("BitMember"), "the case does not lower BitMember: {kinds:?}");
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "not native: {:?} (notes: {:?})", h.not_native(), h.notes);
    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(0x0f03)), 300, &mut rep);
    rep.assert_ok("cartesian product");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(native.unsupported, 0, "{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep.render());
}

/// Neither lowering delegates to the host: the generated C of both cases
/// reaches the host interpreter for nothing on their paths.
#[test]
fn the_new_lowerings_do_not_delegate_to_the_host() {
    for (name, src, cfg) in [("UnionFoldC", UNIONS, UNIONS_CFG), ("CartesianProductC", PRODUCTS, PRODUCTS_CFG)] {
        let h = Harness::new(&module(name, src), cfg);
        assert!(h.c_src.contains("tlx_"), "{name}: the generated C is empty");
        let callbacks = tlx_testkit::diff::host_callbacks(&h.c_src);
        let delegated: Vec<&String> =
            callbacks.iter().filter(|c| tlx_testkit::diff::HOST_OPERATION_CALLBACKS.contains(&c.as_str())).collect();
        assert!(delegated.is_empty(), "{name} delegates to the host interpreter: {delegated:?} (all callbacks: {callbacks:?})");
    }
}

// ---------------------------------------------------------------------------
// Structural sequence recursion (`lower/seq_rec.rs`)

/// `q` is a queue of `[mtype |-> m]` records: `RemoveNone` (a `CASE`-guarded
/// `Head`/`Tail` filter assigned back to `q`), `MapMtype` (a recursive map
/// rebuilding each record) and `KeepNonZero` (a filter whose element
/// predicate errors on a zero) walk it. `pos` adds up non-negative
/// `[amount |-> a]` records with a recursive `SumMtype`. The empty queue, all
/// elements filtered out, none filtered out and the erroring element are all
/// reachable.
const SEQ_REC: &str = r#"EXTENDS Naturals, Sequences, TLC
CONSTANTS NONE, M1, M2
VARIABLES q, mapped, pos, total
RECURSIVE RemoveNone(_)
RemoveNone(s) == CASE s = <<>> -> <<>>
                   [] s /= <<>> -> IF Head(s).mtype = NONE
                                     THEN RemoveNone(Tail(s))
                                     ELSE <<Head(s)>> \o RemoveNone(Tail(s))
RECURSIVE MapMtype(_)
MapMtype(s) == IF s = <<>> THEN <<>>
               ELSE <<[mtype |-> Head(s).mtype]>> \o MapMtype(Tail(s))
RECURSIVE KeepGood(_)
KeepGood(s) == IF s = <<>> THEN <<>>
               ELSE IF 1 \div (IF Head(s).mtype = M2 THEN 0 ELSE 1) = 1
                    THEN <<Head(s)>> \o KeepGood(Tail(s))
                    ELSE KeepGood(Tail(s))
RECURSIVE SumAmount(_)
SumAmount(s) == IF s = <<>> THEN 0
                ELSE Head(s) + SumAmount(Tail(s))
Init == q = <<>> /\ mapped = <<>> /\ pos = <<>> /\ total = 0
Push == \E m \in {NONE, M1, M2} : Len(q) < 4 /\ q' = Append(q, [mtype |-> m]) /\ UNCHANGED <<mapped, pos, total>>
PushPos == \E a \in 0..3 : Len(pos) < 3 /\ pos' = Append(pos, a) /\ total' = total + a /\ UNCHANGED <<q, mapped>>
Pop == Len(q) > 0 /\ q' = RemoveNone(Tail(q)) /\ mapped' = MapMtype(q) /\ UNCHANGED <<pos, total>>
Map == Len(q) > 0 /\ q' = q /\ mapped' = MapMtype(q) /\ UNCHANGED <<pos, total>>
Next == Push \/ PushPos \/ Pop \/ Map
Inv1 == Len(RemoveNone(mapped)) <= Len(mapped)
Inv2 == total = SumAmount(pos) /\ SumAmount(pos) >= 0 /\ Len(mapped) <= Len(q)
Inv3 == Len(KeepGood(q)) <= Len(q)
"#;
const SEQ_REC_CFG: &str = "CONSTANTS NONE = NONE M1 = M1 M2 = M2\nINIT Init\nNEXT Next\nINVARIANT Inv1 Inv2 Inv3\n";

/// The structural filter, map and sum lower to `SeqFilter`, `Collect` and
/// `Fold`, and every tier agrees with the interpreter on every reachable and
/// random state (no function stays on the general recursive path).
#[test]
fn structural_sequence_recursion_agrees_across_tiers() {
    let h = Harness::new(&module("SeqRec", SEQ_REC), SEQ_REC_CFG);
    let kinds = h.node_kinds();
    assert!(kinds.contains("SeqFilter"), "the case does not lower SeqFilter: {kinds:?}");
    assert!(kinds.contains("Collect"), "the case does not lower Collect: {kinds:?}");
    assert!(kinds.contains("Fold"), "the case does not lower Fold: {kinds:?}");
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "not native: {:?} (notes: {:?})", h.not_native(), h.notes);
    // The loops are fully typed: no host region or boxed node is left in an
    // action or an invariant.
    for (i, a) in h.actions.iter().enumerate() {
        if let Some(a) = a {
            let c = tlx_compile::coverage::Coverage::of_stmt(&a.body);
            assert!(c.fully_typed(), "action {} has boxed/interpreted nodes: {c:?}", h.base.actions()[i].name);
        }
    }
    for p in &h.invariants {
        let mut c = tlx_compile::coverage::Coverage::default();
        c.expr(&p.body);
        assert!(c.fully_typed(), "invariant {} has boxed/interpreted nodes: {c:?}", p.name);
    }
    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(0x0f04)), 300, &mut rep);
    rep.assert_ok("structural sequence recursion");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(native.unsupported, 0, "{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep.render());
}

/// The lowered loops keep the interpreter's error: `1 \div Head(s).mtype`
/// fails on an element with `mtype = 0`, and every tier fails there too.
#[test]
fn structural_sequence_filter_propagates_element_errors() {
    let h = Harness::new(&module("SeqRecError", SEQ_REC), SEQ_REC_CFG);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    let mut rep: DiffReport = h.run_reachable(60);
    h.run_random(&mut Rng::new(seed(0x0f05)), 60, &mut rep);
    rep.assert_ok("structural sequence recursion error");
    let (exec, native) = rep.totals();
    assert!(exec.both_fail > 0 || native.both_fail > 0, "the error path was not reached\n{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "a tier disagreed with the interpreter\n{}", rep.render());
}

/// `src` and `dst` hold the same element shape, but `dst` grows to a longer
/// sequence than `src`: assigning `RemoveNone(src)` to `dst` targets a
/// destination encoding with more room, which `SeqFilter` cannot write (it
/// reads and writes one sequence encoding). The structural recursion must
/// stay on the general path, and every tier must agree with the interpreter.
const WIDER_DESTINATION: &str = r#"EXTENDS Naturals, Sequences
VARIABLES src, dst
RECURSIVE RemoveNone(_)
RemoveNone(s) == IF s = <<>> THEN <<>>
               ELSE IF Head(s) = 0
                    THEN RemoveNone(Tail(s))
                    ELSE <<Head(s)>> \o RemoveNone(Tail(s))
Init == src = <<>> /\ dst = <<>>
GrowSrc == Len(src) < 2 /\ src' = Append(src, 1) /\ UNCHANGED dst
GrowDst == Len(dst) < 5 /\ dst' = Append(dst, 1) /\ UNCHANGED src
Trim == Len(src) > 0 /\ src' = Tail(src) /\ UNCHANGED dst
Copy == dst' = RemoveNone(src) /\ UNCHANGED src
Next == GrowSrc \/ GrowDst \/ Trim \/ Copy
Inv == Len(src) <= 2 /\ Len(dst) <= 5
"#;

#[test]
fn filter_into_a_longer_destination_stays_correct() {
    let h = Harness::new(&module("WiderDestination", WIDER_DESTINATION), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(0x0f06)), 300, &mut rep);
    rep.assert_ok("wider destination");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "a tier disagreed with the interpreter\n{}", rep.render());
}

/// A `LET` in the kept expression hides the sequence parameter inside a
/// separate definition body: `LET k == Len(s) IN k = 1` counts the remaining
/// suffix, and `LET h == Head(s) IN h = "skip"` tests the element itself.
/// Neither is a per-element filter, so the recursion must stay on the
/// general path; a lowering that binds `s` to the element silently keeps the
/// wrong elements on a sequence of strings.
const LET_IN_PREDICATE: &str = r#"EXTENDS Naturals, Sequences
VARIABLES q
RECURSIVE KeepSuffixOne(_)
KeepSuffixOne(s) == IF s = <<>>
                    THEN <<>>
                    ELSE IF (LET k == Len(s) IN k = 1)
                         THEN <<Head(s)>> \o KeepSuffixOne(Tail(s))
                         ELSE KeepSuffixOne(Tail(s))
RECURSIVE DropSkip(_)
DropSkip(s) == IF s = <<>> THEN <<>>
               ELSE IF (LET h == Head(s) IN h = "skip")
                    THEN DropSkip(Tail(s))
                    ELSE <<Head(s)>> \o DropSkip(Tail(s))
Init == q = <<>>
Push == \E x \in {"a", "bb", "skip"} : Len(q) < 3 /\ q' = Append(q, x)
Pop == Len(q) > 0 /\ q' = KeepSuffixOne(q)
Drop == Len(q) > 0 /\ q' = DropSkip(q)
Next == Push \/ Pop \/ Drop
Inv == Len(q) <= 3
"#;

#[test]
fn let_definitions_in_sequence_recursion_stay_correct() {
    let h = Harness::new(&module("LetInPredicate", LET_IN_PREDICATE), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(0x0f07)), 300, &mut rep);
    rep.assert_ok("LET in sequence recursion");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "a tier disagreed with the interpreter\n{}", rep.render());
}

/// `CONSTANT Head <- MyHead` replaces the standard `Head` for the model. A
/// structural sequence recursion must keep that override (the interpreter
/// evaluates `MyHead`), not the builtin `Head`: recognizing `H::Builtin`
/// nodes and lowering them anyway would silently compile the builtin
/// semantics.
const OVERRIDDEN_HEAD: &str = r#"EXTENDS Naturals, Sequences
VARIABLES q
MyHead(s) == 0
RECURSIVE ZeroAll(_)
ZeroAll(s) == IF s = <<>> THEN <<>> ELSE <<Head(s)>> \o ZeroAll(Tail(s))
Init == q = <<>>
Grow == Len(q) < 2 /\ q' = Append(q, 1)
Zero == Len(q) > 0 /\ q' = ZeroAll(q)
Next == Grow \/ Zero
"#;

#[test]
fn overridden_sequence_builtins_stay_on_the_general_path() {
    let src = module("OverriddenHead", OVERRIDDEN_HEAD);
    let h = Harness::new(&src, "INIT Init\nNEXT Next\nCONSTANT Head <- MyHead\n");
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    let mut rep: DiffReport = h.run_reachable(50);
    h.run_random(&mut Rng::new(seed(0x0f08)), 50, &mut rep);
    rep.assert_ok("overridden Head");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "a tier disagreed with the interpreter\n{}", rep.render());
}

// ---------------------------------------------------------------------------
// Extensional set propagation through RECURSIVE calls, LET bindings, and \cup

/// `TransClose(R)` computes the transitive closure of a wait-for relation over
/// `Tasks \X Tasks` (`1..3 \X 1..3`), with `clock` widening the layout's
/// integer shape to `0..6` and `Edge` using both a guarded nonempty `CHOOSE`
/// minimum and function indexing over `1..3`. `NoCycle` must compile 100%
/// natively with `TransClose(...)` hoisted out of `\A t \in Tasks` so it runs
/// once per state, and every tier must agree on acyclic and cyclic states.
const TRANS_CLOSE: &str = r#"EXTENDS Naturals, FiniteSets
Tasks == 1..3
VARIABLES adj, prio, clock
Init == adj = [t \in Tasks |-> {}] /\ prio = [t \in Tasks |-> t] /\ clock = 0
AddEdge == \E a \in Tasks, b \in Tasks :
               /\ a # b
               /\ b \notin adj[a]
               /\ adj' = [adj EXCEPT ![a] = @ \cup {b}]
               /\ prio' = prio
               /\ clock' = (clock + 1) % 7
BumpPrio == \E t \in Tasks :
                /\ prio[t] < 4
                /\ prio' = [prio EXCEPT ![t] = @ + 1]
                /\ adj' = adj
                /\ clock' = (clock + 1) % 7
Next == AddEdge \/ BumpPrio

BestTarget(a) ==
    LET s == {t \in Tasks : t \in adj[a]}
    IN IF s # {} THEN {CHOOSE u \in s : \A v \in s : prio[u] <= prio[v]} ELSE {}

Edge(a, b) ==
    /\ a # b
    /\ (b \in adj[a] \/ b \in BestTarget(a))

RECURSIVE TransClose(_)
TransClose(R) ==
    LET nxt == R \cup {<<a, c>> \in Tasks \X Tasks :
                          \E b \in Tasks : <<a, b>> \in R /\ <<b, c>> \in R}
    IN IF nxt = R THEN R ELSE TransClose(nxt)

NoCycle == \A t \in Tasks :
               <<t, t>> \notin TransClose({<<a, b>> \in Tasks \X Tasks : Edge(a, b)})
InvCard == Cardinality(TransClose({<<a, b>> \in Tasks \X Tasks : Edge(a, b)})) <= 9
InvCap == (TransClose({<<a, b>> \in Tasks \X Tasks : Edge(a, b)}) \cap {<<1, 1>>}) = {}
"#;
const TRANS_CLOSE_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT NoCycle InvCard InvCap\n";

#[test]
fn recursive_trans_close_over_product_filter_is_native_and_hoisted() {
    let h = Harness::new(&module("TransClose", TRANS_CLOSE), TRANS_CLOSE_CFG);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "not native: {:?} (notes: {:?})", h.not_native(), h.notes);
    for p in &h.invariants {
        let mut c = tlx_compile::coverage::Coverage::default();
        c.expr(&p.body);
        assert!(c.fully_typed(), "invariant {} has boxed/interpreted nodes: {c:?}", p.name);
    }
    // `hoist_typed` must hoist `TransClose(...)` out of `\A t \in Tasks` so it
    // runs once per state rather than once per task.
    let no_cycle = h.invariants.iter().find(|p| &*p.name == "NoCycle").expect("NoCycle invariant");
    assert!(
        matches!(
            &*no_cycle.body.kind,
            tlx_compile::ir::ExprKind::Let { value, body, .. }
                if matches!(&*value.kind, tlx_compile::ir::ExprKind::Call { .. })
                    && matches!(&*body.kind, tlx_compile::ir::ExprKind::Forall { .. })
        ),
        "expected hoisted Call outside Forall in NoCycle, got: {:?}",
        no_cycle.body.kind
    );
    let callbacks = tlx_testkit::diff::host_callbacks(&h.c_src);
    let delegated: Vec<&String> = callbacks.iter().filter(|c| tlx_testkit::diff::HOST_OPERATION_CALLBACKS.contains(&c.as_str())).collect();
    assert!(delegated.is_empty(), "TransClose delegates to host interpreter: {delegated:?}");
    let mut rep: DiffReport = h.run_reachable(400);
    h.run_random(&mut Rng::new(seed(0x0f09)), 300, &mut rep);
    rep.assert_ok("recursive TransClose over product filter");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(native.unsupported, 0, "{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep.render());
}

/// Negative soundness test: `SetMode::Exact` must be preserved whenever
/// `TransClose(...)` or a `LET`-bound `\cup` over a lazy product filter is
/// stored into a state variable (`x' = ...`), passed to `IsFiniteSet`, or
/// formatted with `ToString`. Here the product filter predicate divides by
/// zero at `a = 0`, so eagerly materializing under `IsFiniteSet` would turn
/// `TRUE` into a runtime error.
const SET_EXT_EXACT_PRESERVED: &str = r#"EXTENDS Naturals, FiniteSets, TLC
S == 0..2
VARIABLES x, n
RECURSIVE KeepOrStep(_, _)
KeepOrStep(R, k) ==
    LET nxt == R \cup {<<a, b>> \in S \X S : 1 \div a = 1}
    IN IF k = 0 THEN R ELSE KeepOrStep(nxt, k - 1)

Init == x = {} /\ n = 0
StoreRec == n = 0 /\ x' = KeepOrStep({<<1, 1>>}, 0) /\ n' = 1
StoreCup == n = 1 /\ x' = (LET u == {<<1, 1>>} \cup {<<a, b>> \in S \X S : a = b} IN IF u = u THEN u ELSE u) /\ n' = 2
Next == StoreRec \/ StoreCup

InvFiniteRec == IsFiniteSet(KeepOrStep({<<a, b>> \in S \X S : 1 \div a = 1}, 0))
InvFiniteLet ==
    LET u == {<<1, 1>>} \cup {<<a, b>> \in S \X S : 1 \div a = 1}
    IN IsFiniteSet(u) /\ <<1, 1>> \in u
InvStr ==
    LET u == {<<1, 1>>} \cup {<<a, b>> \in S \X S : a = 1 /\ b = 1}
    IN (u = {<<1, 1>>}) /\ (ToString(u) # "")
"#;
const SET_EXT_EXACT_PRESERVED_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT InvFiniteRec InvFiniteLet InvStr\n";

#[test]
fn set_ext_preserves_exact_when_stored_or_observed_non_extensionally() {
    let h = Harness::new(&module("SetExtExactPreserved", SET_EXT_EXACT_PRESERVED), SET_EXT_EXACT_PRESERVED_CFG);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    let mut rep: DiffReport = h.run_reachable(50);
    h.run_random(&mut Rng::new(seed(0x0f0a)), 50, &mut rep);
    rep.assert_ok("SetMode::Exact preserved");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "a tier disagreed with the interpreter\n{}", rep.render());
}

/// Negative soundness test: partial predicates over a lazy constant product
/// `S \X S` (division by zero, out-of-domain function application, or an
/// unguarded `CHOOSE` over a possibly-empty set on unqueried pairs) must NOT
/// be materialized even under `SetMode::SetExt`, so lazy filter error deferral
/// is preserved.
const PARTIAL_PRODUCT_FILTERS: &str = r#"EXTENDS Naturals, FiniteSets
S == 0..2
f == [i \in 1..2 |-> i]
VARIABLES q
Init == q = 1
Step == q' = (q + 1) % 3
Next == Step

RECURSIVE IdSet(_)
IdSet(R) ==
    LET nxt == R \cup {<<a, b>> \in S \X S : 1 \div a = 1}
    IN IF q = 1 THEN R ELSE nxt

InvDivDefer ==
    /\ <<1, 1>> \in {<<a, b>> \in S \X S : 1 \div a = 1}
    /\ <<1, 1>> \in ({<<2, 2>>} \cup {<<a, b>> \in S \X S : 1 \div a = 1})
    /\ <<1, 1>> \in IdSet({<<a, b>> \in S \X S : 1 \div a = 1})
InvOobDefer ==
    /\ <<1, 1>> \in {<<a, b>> \in S \X S : f[a] = b}
    /\ <<1, 1>> \in ({<<2, 2>>} \cup {<<a, b>> \in S \X S : f[a] = b})
InvChooseDefer ==
    <<1, 1>> \in {<<a, b>> \in S \X S : (CHOOSE x \in (IF a = 0 THEN {} ELSE {1}) : TRUE) = 1}
InvQueriedErr ==
    <<q, 1>> \in {<<a, b>> \in S \X S : f[a] = b}
"#;
const PARTIAL_PRODUCT_FILTERS_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT InvDivDefer InvOobDefer InvChooseDefer InvQueriedErr\n";

#[test]
fn partial_product_filter_predicates_preserve_lazy_error_deferral() {
    let h = Harness::new(&module("PartialProductFilters", PARTIAL_PRODUCT_FILTERS), PARTIAL_PRODUCT_FILTERS_CFG);
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    let mut rep: DiffReport = h.run_reachable(50);
    h.run_random(&mut Rng::new(seed(0x0f0b)), 50, &mut rep);
    rep.assert_ok("partial product filter error deferral");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert!(exec.both_fail > 0 || native.both_fail > 0, "queried error path was not reached\n{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "a tier disagreed with the interpreter\n{}", rep.render());
}

/// Multi-parameter sequence recursion (`FilterEq(s, target)`,
/// `FilterAbove(target, s)`, `FoldAcc(lo, s, scale)`, `MapShift(lo, s, scale)`)
/// with the stepping sequence in both first and middle/last positions and inner
/// `LET` bindings lowers to iterative `SeqFilter`, `Collect`, and `Fold` loops
/// without recursive `Call`s or host delegation.
const SEQ_REC_MULTI_ARG: &str = r#"EXTENDS Integers, Sequences
VARIABLES q, lo, scale

RECURSIVE FilterEq(_, _)
FilterEq(s, target) ==
    IF s = <<>> THEN <<>>
    ELSE LET h == Head(s)
         IN IF h = target
            THEN <<h>> \o FilterEq(Tail(s), target)
            ELSE FilterEq(Tail(s), target)

RECURSIVE FilterAbove(_, _)
FilterAbove(target, s) ==
    IF Len(s) = 0 THEN <<>>
    ELSE IF (LET k == s[1] + 1 IN k > target)
         THEN <<Head(s)>> \o FilterAbove(target, Tail(s))
         ELSE FilterAbove(target, Tail(s))

RECURSIVE FoldAcc(_, _, _)
FoldAcc(base, s, mult) ==
    IF s = <<>> THEN 0
    ELSE LET h == Head(s)
             d == h + base
         IN d * mult + FoldAcc(base, Tail(s), mult)

RECURSIVE MapShift(_, _, _)
MapShift(base, s, mult) ==
    IF Len(s) = 0 THEN <<>>
    ELSE LET h == Head(s)
             v == (h - base) * mult
         IN <<v>> \o MapShift(base, Tail(s), mult)

Init == q = <<>> /\ lo = 1 /\ scale = 2
Push == \E x \in 1..4 : Len(q) < 3 /\ q' = Append(q, x) /\ UNCHANGED <<lo, scale>>
Step == lo' = (IF lo = 1 THEN 0 ELSE 1) /\ scale' = (IF scale = 2 THEN 3 ELSE 2) /\ UNCHANGED q
Drop == Len(q) > 0 /\ q' = FilterEq(Tail(q), 2) /\ UNCHANGED <<lo, scale>>
Next == Push \/ Step \/ Drop

InvFilter ==
    /\ Len(FilterEq(q, 2)) <= Len(q)
    /\ Len(FilterAbove(2, q)) <= Len(q)
    /\ FilterEq(<<>>, 1 \div 0) = <<>>
InvFold == FoldAcc(lo, q, scale) >= 0
InvMap == Len(MapShift(lo, q, scale)) = Len(q)
"#;
const SEQ_REC_MULTI_ARG_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT InvFilter InvFold InvMap\n";

#[test]
fn seq_rec_multi_arg_positions_and_inner_let_are_native() {
    let h = Harness::new(&module("SeqRecMultiArg", SEQ_REC_MULTI_ARG), SEQ_REC_MULTI_ARG_CFG);
    let kinds = h.node_kinds();
    assert!(kinds.contains("SeqFilter"), "expected SeqFilter in {kinds:?}");
    assert!(kinds.contains("Collect"), "expected Collect in {kinds:?}");
    assert!(kinds.contains("Fold"), "expected Fold in {kinds:?}");
    assert!(!kinds.contains("Call"), "seq_rec fell back to recursive Call: {kinds:?}");
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "not native: {:?}", h.not_native());
    for p in &h.invariants {
        let mut c = tlx_compile::coverage::Coverage::default();
        c.expr(&p.body);
        assert!(c.fully_typed(), "invariant {} has boxed/interpreted nodes: {c:?}", p.name);
    }
    let callbacks = tlx_testkit::diff::host_callbacks(&h.c_src);
    let delegated: Vec<&String> = callbacks.iter().filter(|c| tlx_testkit::diff::HOST_OPERATION_CALLBACKS.contains(&c.as_str())).collect();
    assert!(delegated.is_empty(), "seq_rec delegated to host: {delegated:?}");
    let mut rep: DiffReport = h.run_reachable(300);
    h.run_random(&mut Rng::new(seed(0x0f0c)), 200, &mut rep);
    rep.assert_ok("multi-arg seq_rec with LET");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(native.unsupported, 0, "{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep.render());
}

/// Extremum `CHOOSE` totality recognizes both operand orientations
/// (`prio[x] <= prio[u]` and reversed `prio[u] >= prio[x]`) even when the key
/// expression contains `Let` bindings (from explicit `LET` or `share_ranks`
/// CSE on repeated tuple ranks), allowing lazy product filters under
/// `SetMode::SetExt` to materialize cleanly without host fallbacks.
const TOTALITY_EXTREMUM_LET: &str = r#"EXTENDS Naturals, FiniteSets
Nodes == 1..3
Pairs == Nodes \X Nodes
VARIABLES prio, active, seen, pick

Init ==
    /\ prio = [n \in Nodes |-> 4 - n]
    /\ active = {<<1, 1>>, <<2, 2>>}
    /\ seen = {<<1, 1>>, <<1, 2>>}
    /\ pick = 1
Step ==
    /\ \E n \in Nodes :
        /\ prio' = [prio EXCEPT ![n] = (@ % 3) + 1]
        /\ active' = IF <<n, n>> \in active THEN active \ {<<n, n>>} ELSE active \cup {<<n, n>>}
        /\ seen' = IF <<n, pick>> \in seen THEN seen \ {<<n, pick>>} ELSE seen \cup {<<n, pick>>}
        /\ pick' = n
Next == Step

Key(n) ==
    LET k == prio[n]
    IN k + k + (IF <<n, n>> \in active THEN 1 ELSE 0)

PairKey(q) ==
    LET k == prio[q[1]]
    IN k + (IF q \in active THEN 1 ELSE 0) + (IF q \in seen THEN 2 ELSE 0)

PickMinFwd(S) == CHOOSE x \in S : \A u \in S : Key(x) <= Key(u)
PickMinRev(S) == CHOOSE x \in S : \A u \in S : Key(u) >= Key(x)
PickPairFwd(S) == CHOOSE x \in S : \A u \in S : PairKey(x) <= PairKey(u)
PickPairRev(S) == CHOOSE x \in S : \A u \in S : PairKey(u) >= PairKey(x)

InvExtremum ==
    /\ <<1, 2>> \in {p \in Pairs :
            LET S == {p[1], p[2]}
            IN S # {} /\ PickMinFwd(S) \in S /\ PickMinRev(S) \in S}
    /\ Cardinality({p \in Pairs :
            LET S == {q \in active : q[1] <= p[1]}
            IN IF S # {} THEN PickPairFwd(S) = PickPairRev(S) ELSE TRUE}) >= 1
"#;
const TOTALITY_EXTREMUM_LET_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT InvExtremum\n";

#[test]
fn totality_extremum_choose_symmetric_with_let_cse_is_native() {
    use std::sync::Arc;
    use tlx_layout::Shape;
    use tlx_value::Value;
    let node = Shape::Int { lo: 1, hi: 3 };
    let pair = Shape::Tuple(Arc::from(vec![node.clone(), node.clone()]));
    let pair_set = Shape::Set { elem: Box::new(pair), max_card: 9, witness: tlx_layout::SetWitness::Enumerated };
    let prio = Shape::Fcn {
        dom: Arc::from(vec![Value::Int(1), Value::Int(2), Value::Int(3)]),
        range: Box::new(node.clone()),
        witness: tlx_layout::FcnWitness::Interval,
        key_variants: Arc::from([]),
    };
    let h = Harness::with_shapes(
        &module("TotalityExtremumLet", TOTALITY_EXTREMUM_LET),
        TOTALITY_EXTREMUM_LET_CFG,
        vec![prio, pair_set.clone(), pair_set, node],
    );
    assert!(h.notes.is_empty(), "not lowered: {:?}", h.notes);
    assert!(h.not_native().is_empty(), "not native: {:?}\n{}", h.not_native(), h.dump("InvExtremum"));
    for p in &h.invariants {
        let mut c = tlx_compile::coverage::Coverage::default();
        c.expr(&p.body);
        assert!(c.fully_typed(), "invariant {} has boxed/interpreted nodes: {c:?}", p.name);
    }
    let callbacks = tlx_testkit::diff::host_callbacks(&h.c_src);
    let delegated: Vec<&String> = callbacks.iter().filter(|c| tlx_testkit::diff::HOST_OPERATION_CALLBACKS.contains(&c.as_str())).collect();
    assert!(delegated.is_empty(), "totality extremum delegated to host: {delegated:?}");
    let mut rep: DiffReport = h.run_reachable(200);
    h.run_random(&mut Rng::new(seed(0x0f0d)), 150, &mut rep);
    rep.assert_ok("totality extremum CHOOSE symmetric with LET/CSE");
    let (exec, native) = rep.totals();
    assert!(exec.agree > 0 && native.agree > 0, "nothing compared\n{}", rep.render());
    assert_eq!(native.unsupported, 0, "{}", rep.render());
    assert_eq!(exec.wrong + native.wrong, 0, "{}", rep.render());
}

// ---------------------------------------------------------------------------
// Recursive action-conjunct lowering, coinductive may_branch/may_assign,
// LET-aware def-use counts, RECURSION_UNROLL bounds, and monotone work budget

fn paranoid_backends() -> Vec<(&'static str, tlx_compile::settings::Settings)> {
    use tlx_compile::settings::Settings;
    let c_settings = Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("0".into()),
        "TLX_NATIVE_SYNC" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    let ir_settings = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" | "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    #[cfg(feature = "jit")]
    {
        let jit_settings = Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("only".into()),
            "TLX_PARANOID" => Some("1".into()),
            _ => None,
        })
        .unwrap();
        vec![("ir-paranoid", ir_settings), ("c-paranoid", c_settings), ("jit-paranoid", jit_settings)]
    }
    #[cfg(not(feature = "jit"))]
    {
        vec![("ir-paranoid", ir_settings), ("c-paranoid", c_settings)]
    }
}

/// Run `src`/`cfg` through `-interp` and every compiled backend (`ir-paranoid`,
/// `c-paranoid`, `jit-paranoid`) with `TLX_PARANOID=1` and `-tlc` compatibility
/// enabled so exact `distinct`, `generated`, and `depth` counts are checked.
fn assert_all_backends_match_interp(name: &str, src: &str, cfg: &str, expect_all_lowered: bool) -> (u64, u64) {
    use std::sync::Arc;
    use tlx_compile::enc::EncModel;
    use tlx_runtime::{explore, Options, Outcome};

    let full_src = module(name, src);
    let h = Harness::new(&full_src, cfg);
    if expect_all_lowered {
        let lowered = h.actions.iter().filter(|a| a.is_some()).count();
        assert_eq!(lowered, h.actions.len(), "{name}: expected all actions lowered, notes: {:?}", h.notes);
    }

    let base = Arc::new(tlx_testkit::spec::load(&full_src, cfg));
    base.ip.set_compatibility(true);
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let interp = explore(&*base, &opts);
    assert_eq!(interp.outcome, Outcome::Ok, "{name}: interp outcome={:?}", interp.outcome);

    for (backend, settings) in paranoid_backends() {
        let model = EncModel::new(base.clone(), h.layout.clone(), vec![], &settings);
        let rep = explore(&model, &opts);
        assert_eq!(rep.outcome, Outcome::Ok, "{name} on {backend}: outcome={:?}", rep.outcome);
        assert_eq!(rep.stats.distinct, interp.stats.distinct, "{name} distinct on {backend}");
        assert_eq!(rep.stats.generated, interp.stats.generated, "{name} generated on {backend}");
        assert_eq!(rep.stats.depth, interp.stats.depth, "{name} depth on {backend}");
    }
    (interp.stats.distinct, interp.stats.generated)
}

#[test]
fn apa_fold_set_nested_let_and_perturbations_lower_and_match_all_backends() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // 1. Canonical 2-nested-LET ApaFoldSet before primed assignment (`tlx-003`).
    let nested_const = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
L(acc, elem) == acc /\ elem > 0
Init == x = 0
Next == ApaFoldSet(L, TRUE, {1, 2}) /\ x' = x
"#;
    let (d, g) = assert_all_backends_match_interp("ApaFoldConst", nested_const, cfg, true);
    assert_eq!((d, g), (1, 2));

    // 2. Record-set fold returning FALSE -> TRUE before x' = x + 1.
    let record_set = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
LRec(acc, elem) == acc \/ elem.f
Init == x = 0
Next == x < 2 /\ ApaFoldSet(LRec, FALSE, {[f |-> TRUE], [f |-> FALSE]}) /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("ApaFoldRecSet", record_set, cfg, true);
    assert_eq!((d, g), (3, 3));

    // 3. Single multi-def LET perturbation + fold before vs. after assignment + 0..n-1 vs. 1..n.
    let single_let_and_order = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE FoldSingle(_, _, _)
FoldSingle(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
             T == S \ {w}
         IN FoldSingle(Op, Op(v, w), T)
AllNonNeg(acc, elem) == acc /\ elem >= 0
AllPos(acc, elem) == acc /\ elem > 0
Init == x = 0
Next ==
    /\ x < 3
    /\ FoldSingle(AllNonNeg, TRUE, 0..9)
    /\ x' = x + 1
    /\ FoldSingle(AllPos, TRUE, 1..10)
"#;
    let (d, g) = assert_all_backends_match_interp("ApaFoldSingleLetOrder", single_let_and_order, cfg, true);
    assert_eq!((d, g), (4, 4));

    // 4. Dynamic state-variable set (both small and > RECURSION_UNROLL) + LET/LAMBDA helpers.
    let dynamic_deep = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
L(acc, elem) == acc /\ elem >= 0
Init == x = 0
Next ==
    /\ x < 8
    /\ ApaFoldSet(L, TRUE, {x, x + 1})
    /\ (LET Keep(a, e) == a /\ e <= 10 IN ApaFoldSet(Keep, TRUE, 1..x))
    /\ ApaFoldSet(LAMBDA a, e : a /\ e >= 0, TRUE, 0..x)
    /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("ApaFoldDynamicDeep", dynamic_deep, cfg, true);
    assert_eq!((d, g), (9, 9));

    // 5. Lazy argument error deferral (`defers_arg_errors`) preserved when shortcutting to `test`.
    let defer_errors = r#"EXTENDS Integers
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
Skip(flag, err) == IF flag THEN TRUE ELSE err
LDefer(acc, elem) == IF elem = 0 THEN TRUE ELSE acc
Init == x = 0
Next == x < 2 /\ Skip(x = 0, 1 \div x = 1) /\ ApaFoldSet(LDefer, 1 \div x = 1, {0}) /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("ActionDeferErrors", defer_errors, cfg, true);
    assert_eq!((d, g), (3, 3));
}

#[test]
fn branching_recursive_action_guard_preserves_multiplicity_and_deep_fallback() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // 1. Genuinely branching recursive fold within `<= RECURSION_UNROLL` (constant and dynamic).
    // For S of size k >= 1, OrOp(acc, e) == (acc /\ e > 0) \/ (e > 0) yields k + 1 paths:
    //   k=0: 1, k=1: 2, k=2: 3, k=3: 4, k=4: 5 -> total transitions = 1+2+3+4+5 = 15, plus 1 init = 16 generated.
    let branching_dynamic_shallow = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE OrFold(_, _, _)
OrFold(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN OrFold(Op, Op(v, w), T)
OrOp(a, b) == (a /\ b > 0) \/ (b > 0)
Init == x = 0
Next == x < 5 /\ OrFold(OrOp, TRUE, 1..x) /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("BranchingDynamicShallow", branching_dynamic_shallow, cfg, true);
    assert_eq!((d, g), (6, 16));

    // 2. Dynamic branching recursive fold exceeding `RECURSION_UNROLL` (x goes up to 8):
    // states with x <= 6 run compiled; x = 7, 8 hit `Fail` and fall back per-(state, action).
    // Total transitions = sum_{k=0..7} (k + 1) = 36, plus 1 init = 37 generated.
    let branching_dynamic_deep = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE OrFold(_, _, _)
OrFold(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN OrFold(Op, Op(v, w), T)
OrOp(a, b) == (a /\ b > 0) \/ (b > 0)
Init == x = 0
Next == x < 8 /\ OrFold(OrOp, TRUE, 1..x) /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("BranchingDynamicDeep", branching_dynamic_deep, cfg, true);
    assert_eq!((d, g), (9, 37));

    // 3. Constant-driven branching recursive fold > RECURSION_UNROLL (size 10 <= CONST_RECURSION_UNROLL):
    // 11 paths per step for x = 0, 1 -> 22 transitions + 1 init = 23 generated.
    let branching_const_deep = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE OrFold(_, _, _)
OrFold(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN OrFold(Op, Op(v, w), T)
OrOp(a, b) == (a /\ b > 0) \/ (b > 0)
Init == x = 0
Next == x < 2 /\ OrFold(OrOp, TRUE, 1..10) /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("BranchingConstDeep", branching_const_deep, cfg, true);
    assert_eq!((d, g), (3, 23));

    // 4. Operator-switching recursion: starts with PureOp, switches to OrOp on recursive step.
    // Coinductive `may_branch` must detect the changed operator argument and preserve exact multiplicity.
    let op_switching = r#"EXTENDS Naturals
VARIABLE x
PureOp(a, b) == a /\ b > 0
OrOp(a, b) == (a /\ b > 0) \/ (b > 0)
RECURSIVE SwitchRec(_, _, _)
SwitchRec(Op(_, _), v, n) ==
    IF n = 0 THEN v
    ELSE SwitchRec(OrOp, Op(v, n), n - 1)
Init == x = 0
Next == x < 2 /\ SwitchRec(PureOp, TRUE, 3) /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("OpSwitchingBranch", op_switching, cfg, true);
    // n=3: PureOp(TRUE, 3) -> 1 path; n=2: OrOp(..., 2) -> 2; n=1: OrOp(..., 1) -> 3 paths per step.
    assert_eq!((d, g), (3, 7));

    // 5. Higher-order recursive fold whose operator argument assigns `x'`:
    // Coinductive `may_assign` must detect the assignment and NOT shortcut to `self.test`.
    let assigning_fold = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
AssignOp(acc, elem) == acc /\ x' = elem
Init == x = 0
Next == ApaFoldSet(AssignOp, TRUE, {1})
"#;
    let (d, g) = assert_all_backends_match_interp("AssigningFold", assigning_fold, cfg, true);
    assert_eq!((d, g), (2, 3));

    // 6. Level-polymorphic non-action-level helper forwarding primed assignments (`Both(x' = 1, y' = 2)`):
    // `may_assign` must inspect value arguments even when `!ip.is_action_level(Both)`.
    let assigning_value_arg = r#"EXTENDS Naturals
VARIABLES x, y
Both(a, b) == a /\ b
Init == x = 0 /\ y = 0
Next == x < 2 /\ Both(x' = x + 1, y' = x)
"#;
    let (d, g) = assert_all_backends_match_interp("AssigningValueArg", assigning_value_arg, cfg, true);
    assert_eq!((d, g), (3, 3));

    // 7. Multi-use branching 0-ary LET in statement position (`let_temps` caches `b`,
    // yet statement enumeration expands `b` and must preserve 2*2 = 4 paths per step).
    let cached_branching_let = r#"EXTENDS Naturals
VARIABLE x
Init == x = 0
Next ==
    /\ x < 2
    /\ LET b == (x = 0 \/ x = 0)
       IN b /\ b
    /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("CachedBranchingLet", cached_branching_let, cfg, true);
    assert_eq!((d, g), (2, 5));
}

#[test]
fn indirect_and_recursive_action_assignments_lower_natively_without_error_fallback() {
    use tlx_compile::ir::Stmt;

    fn stmt_flags(s: &Stmt) -> (bool, bool) {
        match s {
            Stmt::Assign { body, .. } => {
                let (_, err) = stmt_flags(body);
                (true, err)
            }
            Stmt::Error(_) => (false, true),
            Stmt::Guard { then, .. } | Stmt::ForEach { body: then, .. } | Stmt::Let { body: then, .. } => stmt_flags(then),
            Stmt::If { then, els, .. } => {
                let (a1, e1) = stmt_flags(then);
                let (a2, e2) = stmt_flags(els);
                (a1 || a2, e1 || e2)
            }
            Stmt::Branches(bs) => bs.iter().fold((false, false), |(a, e), b| {
                let (a2, e2) = stmt_flags(b);
                (a || a2, e || e2)
            }),
            Stmt::Repeat { body, rest, .. } => {
                let (a1, e1) = stmt_flags(body);
                let (a2, e2) = stmt_flags(rest);
                (a1 || a2, e1 || e2)
            }
            Stmt::Compose { first, second, paths, .. } => {
                let (a1, e1) = stmt_flags(first);
                let (a2, e2) = stmt_flags(second);
                paths.iter().fold((a1 || a2, e1 || e2), |(a, e), p| {
                    let (a3, e3) = stmt_flags(&p.rest);
                    (a || a3, e || e3)
                })
            }
            Stmt::Then { first, paths } => {
                let (a1, e1) = stmt_flags(first);
                paths.iter().fold((a1, e1), |(a, e), p| {
                    let (a2, e2) = stmt_flags(&p.rest);
                    (a || a2, e || e2)
                })
            }
            Stmt::Emit | Stmt::Stop | Stmt::Count(_) => (false, false),
        }
    }

    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let cases = [
        (
            "AssignLhsHelper",
            r#"EXTENDS Naturals
VARIABLE x
Assign(lhs, rhs) == lhs = rhs
Init == x = 0
Next == x < 2 /\ Assign(x', x + 1)
"#,
            (3, 3),
        ),
        (
            "WrapLetAssign",
            r#"EXTENDS Naturals
VARIABLE x
Wrap(p) == LET Inner == p IN Inner
Init == x = 0
Next == x < 2 /\ Wrap(x' = x + 1)
"#,
            (3, 3),
        ),
        (
            "RecAssignTarget",
            r#"EXTENDS Naturals
VARIABLE x
RECURSIVE RecAssign(_, _, _)
RecAssign(n, lhs, rhs) ==
    IF n = 0 THEN lhs = rhs
    ELSE RecAssign(n - 1, x', 1)
Init == x = 0
Next == x = 0 /\ RecAssign(1, 1, 1)
"#,
            (2, 2),
        ),
    ];

    for (name, src, expected) in cases {
        let h = Harness::new(&module(name, src), cfg);
        let action = h.actions[0].as_ref().unwrap_or_else(|| panic!("{name}: action not lowered: {:?}", h.notes));
        let (has_assign, has_error) = stmt_flags(&action.body);
        assert!(has_assign && !has_error, "{name}: expected native Stmt::Assign without Stmt::Error, got:\n{}", h.dump("Next"));
        let counts = assert_all_backends_match_interp(name, src, cfg, true);
        assert_eq!(counts, expected, "{name}");
    }
}

#[test]
fn deferred_error_args_not_hoisted_before_guards_across_multi_use_loops_and_calls() {
    use tlx_compile::ir::{Expr, ExprKind, IntOp, Stmt};

    fn expr_has_div(e: &Expr) -> bool {
        if matches!(&*e.kind, ExprKind::IntBin(IntOp::DivFloor, _, _)) {
            return true;
        }
        let mut found = false;
        e.for_each_child(&mut |c| found |= expr_has_div(c));
        found
    }

    fn expr_has_eager_div_binding(e: &Expr) -> bool {
        match &*e.kind {
            ExprKind::Let { value, body, .. } => expr_has_div(value) || expr_has_eager_div_binding(body),
            ExprKind::Call { args, .. } => args.iter().any(expr_has_div),
            _ => {
                let mut found = false;
                e.for_each_child(&mut |c| found |= expr_has_eager_div_binding(c));
                found
            }
        }
    }

    fn stmt_has_eager_div_binding(s: &Stmt) -> bool {
        let mut found = false;
        s.for_each_expr_deep(&mut |e| found |= expr_has_eager_div_binding(e));
        found
    }

    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let cases = [
        (
            "DeferMultiUse",
            r#"EXTENDS Integers
VARIABLE x
Guard(flag, val) == IF flag THEN TRUE ELSE (val = 1 /\ val = 1)
Init == x = 0
Next == x < 2 /\ Guard(x = 0, 1 \div x) /\ x' = x + 1
"#,
            (3, 3),
        ),
        (
            "DeferRepeatedQuant",
            r#"EXTENDS Integers
VARIABLE x
Guard2(flag, val) == IF flag THEN TRUE ELSE (\A y \in {1, 2} : y <= val)
Init == x = 0
Next == x < 2 /\ Guard2(x = 0, 2 \div x) /\ x' = x + 1
"#,
            (3, 3),
        ),
        (
            "DeferRecursiveCallee",
            r#"EXTENDS Integers
VARIABLE x
RECURSIVE RecGuard(_, _)
RecGuard(n, val) == IF n = 0 THEN TRUE ELSE (val = 1 /\ RecGuard(n - 1, val))
Init == x = 0
Next == x < 2 /\ RecGuard(x, 1 \div x) /\ x' = x + 1
"#,
            (3, 3),
        ),
        (
            "DeferApaFoldMultiUse",
            r#"EXTENDS Integers
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
LDefer2(acc, elem) == IF elem = 0 THEN TRUE ELSE (acc /\ acc)
Init == x = 0
Next == x < 2 /\ ApaFoldSet(LDefer2, 1 \div x = 1, {0}) /\ x' = x + 1
"#,
            (3, 3),
        ),
    ];

    for (name, src, expected) in cases {
        let h = Harness::new(&module(name, src), cfg);
        let action = h.actions[0].as_ref().unwrap_or_else(|| panic!("{name}: action not lowered: {:?}", h.notes));
        assert!(
            !stmt_has_eager_div_binding(&action.body),
            "{name}: deferred `1 \\div x` was eagerly hoisted into Let/Call before guard:\n{}",
            h.dump("Next")
        );
        // Direct IR/native differential check (no EncModel error fallback): zero faults on x = 0.
        let rep = h.run_reachable(20);
        rep.assert_ok(name);
        let (exec, native) = rep.totals();
        assert_eq!(exec.both_fail + native.both_fail, 0, "{name}: unexpected runtime fault\n{}", rep.render());
        assert_eq!(exec.wrong + native.wrong, 0, "{name}: tier disagreed\n{}", rep.render());

        let counts = assert_all_backends_match_interp(name, src, cfg, true);
        assert_eq!(counts, expected, "{name}");
    }
}

#[test]
fn recursive_self_calls_inside_let_do_not_blow_up() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // Both self-calls inside LET definitions (`RecTwoLet`), and split 1-in-LET + 1-in-body (`RecSplitLet`),
    // plus linear recursion with 1 self-call inside a LET (`RecLinearLet`).
    let src = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE RecTwoLet(_)
RecTwoLet(n) ==
    IF n <= 1 THEN 1
    ELSE LET a == RecTwoLet(n - 1)
             b == RecTwoLet(n - 2)
         IN a + b
RECURSIVE RecSplitLet(_)
RecSplitLet(n) ==
    IF n <= 1 THEN 1
    ELSE LET a == RecSplitLet(n - 1)
         IN a + RecSplitLet(n - 2)
RECURSIVE RecLinearLet(_)
RecLinearLet(n) ==
    IF n = 0 THEN 0
    ELSE LET r == RecLinearLet(n - 1)
         IN r + 1
Init == x = 0
Next ==
    /\ x < 5
    /\ RecTwoLet(x + 2) = RecSplitLet(x + 2)
    /\ RecLinearLet(x) = x
    /\ x' = x + 1
"#;
    let (d, g) = assert_all_backends_match_interp("RecSelfCallsInLet", src, cfg, true);
    assert_eq!((d, g), (6, 6));
}

#[test]
fn adversarial_branching_recursive_work_budget_terminates_cleanly() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // Exponentially branching binary recursion in statement position before an assignment:
    // must terminate quickly under `RECURSION_UNROLL` + `WORK_BUDGET` and match `-interp`.
    let src = r#"EXTENDS Naturals
VARIABLE x
RECURSIVE OrTree(_)
OrTree(n) ==
    IF n = 0 THEN TRUE
    ELSE OrTree(n - 1) \/ OrTree(n - 1)
Init == x = 0
Next == x < 3 /\ OrTree(x + 2) /\ x' = x + 1
"#;
    // x=0: 2^2=4, x=1: 2^3=8, x=2: 2^4=16 -> 28 transitions + 1 init = 29 generated.
    let (d, g) = assert_all_backends_match_interp("AdversarialOrTree", src, cfg, false);
    assert_eq!((d, g), (4, 29));
}

#[test]
fn recursive_short_circuit_and_out_of_order_strict_outline_natively() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // 1. Multi-arg RECURSIVE op with short-circuit base case (`S = {} \/ d = 0`):
    // self-call passes `d - 1` (in-progress `Call`) and outer call passes bounded `r - 1`.
    let reach_src = r#"EXTENDS Integers
VARIABLES s, r
RECURSIVE Reach(_, _)
Reach(S, d) ==
    IF S = {} \/ d = 0 THEN {}
    ELSE LET nxt == {y \in 1..4 : \E v \in S : y = v + 1}
         IN nxt \cup Reach(nxt, d - 1)
Init == s = {1} /\ r = 2
Next ==
    /\ r < 4
    /\ s' = s \cup Reach(s, r - 1)
    /\ r' = r + 1
"#;
    let h = Harness::new(&module("ReachShortCircuit", reach_src), cfg);
    assert!(h.not_native().is_empty(), "ReachShortCircuit not native: {:?} (notes: {:?})", h.not_native(), h.notes);
    assert!(h.node_kinds().contains("Call"), "ReachShortCircuit should emit Call, got {:?}", h.node_kinds());
    let rep = h.run_reachable(20);
    rep.assert_ok("ReachShortCircuit");
    let (d, g) = assert_all_backends_match_interp("ReachShortCircuit", reach_src, cfg, true);
    assert_eq!((d, g), (3, 3));

    // 2. Out-of-order strict prefix (`cur` checked before `seq`, `target` non-strict):
    // outlines natively when `target` is total (`x + 1`), and defers lazily when `target` can fail (`1 \div x`).
    let total_src = r#"EXTENDS Integers, Sequences
VARIABLES seq, x
RECURSIVE FirstMatch(_, _, _)
FirstMatch(s, target, cur) ==
    IF cur > Len(s) THEN cur
    ELSE IF s[cur] = target THEN cur
    ELSE FirstMatch(s, target, cur + 1)
Init == seq \in {<<1, 2>>, <<1, 2, 3>>} /\ x = 0
Next ==
    /\ x < 2
    /\ seq' = seq
    /\ x' = IF FirstMatch(Tail(seq), x + 1, 1) > 0 THEN x + 1 ELSE x
"#;
    let h2 = Harness::new(&module("OutOfOrderStrictTotal", total_src), cfg);
    assert!(
        h2.not_native().is_empty(),
        "OutOfOrderStrictTotal not native: {:?} (notes: {:?}, layout: {:?})\n{}",
        h2.not_native(),
        h2.notes,
        h2.layout.vars,
        h2.dump("Next")
    );
    assert!(h2.node_kinds().contains("Call"), "OutOfOrderStrictTotal should emit Call, got {:?}", h2.node_kinds());
    let rep2 = h2.run_reachable(20);
    rep2.assert_ok("OutOfOrderStrictTotal");

    let defer_src = r#"EXTENDS Integers, Sequences
VARIABLES x
RECURSIVE FirstMatch(_, _, _)
FirstMatch(s, target, cur) ==
    IF cur > Len(s) THEN cur
    ELSE IF s[cur] = target THEN cur
    ELSE FirstMatch(s, target, cur + 1)
Init == x = 0
Next ==
    /\ x < 2
    /\ FirstMatch(IF x = 0 THEN <<>> ELSE <<1>>, 1 \div x, 1) >= 1
    /\ x' = x + 1
"#;
    let h3 = Harness::new(&module("OutOfOrderStrictDefer", defer_src), cfg);
    let rep3 = h3.run_reachable(20);
    rep3.assert_ok("OutOfOrderStrictDefer");
    let (e3, n3) = rep3.totals();
    assert_eq!(e3.both_fail + n3.both_fail, 0, "unexpected fault on deferred arg:\n{}", rep3.render());
    let (d3, g3) = assert_all_backends_match_interp("OutOfOrderStrictDefer", defer_src, cfg, true);
    assert_eq!((d3, g3), (3, 3));
}

#[test]
fn recursive_lazy_fn_coinductive_may_assign_and_may_branch() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // 1. Recursive LET function in statement position (VoteProof/C9 `SafeAt` shape):
    // `may_assign` must detect the `FnBody` cycle coinductively and return `false`
    // so path counting lowers all `Vote` actions instead of hitting `STMT_BUDGET`.
    let let_fn_src = r#"EXTENDS Integers, FiniteSets
VARIABLES s, votes
Vals == 0..2
Ok(b, v) ==
    LET SA[bb \in 0..3] ==
            \/ bb = 0
            \/ \E c \in -1..(bb - 1) :
                 /\ (c # -1) => SA[c]
                 /\ c \in s \/ v \in s
    IN SA[b]
Init == s = {0} /\ votes = {}
Vote == \E b \in 0..2, v \in Vals :
    /\ Ok(b, v)
    /\ Cardinality(votes) < 2
    /\ votes' = votes \cup {<<b, v>>}
    /\ UNCHANGED s
Next == Vote
"#;
    let h1 = Harness::new(&module("RecLetFnPathCount", let_fn_src), cfg);
    assert!(h1.notes.is_empty(), "RecLetFnPathCount failed to lower all actions: {:?}", h1.notes);
    assert!(h1.not_native().is_empty(), "RecLetFnPathCount not native: {:?}", h1.not_native());
    let rep1 = h1.run_reachable(100);
    rep1.assert_ok("RecLetFnPathCount");
    assert_all_backends_match_interp("RecLetFnPathCount", let_fn_src, cfg, false);

    // 2. Module-level recursive function (empty `LEnv::binds` on each `def_env`
    // call) plus non-branching recursive function (`may_branch` coinductive cycle).
    let mod_fn_src = r#"EXTENDS Integers
VARIABLES s, x
Safe[bb \in 0..3] ==
    \/ bb = 0
    \/ \E c \in -1..(bb - 1) :
         /\ (c # -1) => Safe[c]
         /\ c \in s
ChainOk[bb \in 0..3] ==
    IF bb = 0 THEN TRUE ELSE (bb - 1 \in s /\ ChainOk[bb - 1])
Init == s = {0, 1} /\ x = 0
Next ==
    /\ x < 2
    /\ Safe[2]
    /\ ChainOk[2]
    /\ x' = x + 1
    /\ UNCHANGED s
"#;
    let h2 = Harness::new(&module("RecModFnPathCount", mod_fn_src), cfg);
    assert!(h2.notes.is_empty(), "RecModFnPathCount failed to lower: {:?}", h2.notes);
    assert!(h2.not_native().is_empty(), "RecModFnPathCount not native: {:?}", h2.not_native());
    let rep2 = h2.run_reachable(20);
    rep2.assert_ok("RecModFnPathCount");
    let (d2, g2) = assert_all_backends_match_interp("RecModFnPathCount", mod_fn_src, cfg, false);
    assert!(d2 == 3 && g2 > 3, "expected 3 distinct states with path-counted multiplicity, got ({d2}, {g2})");

    // 3. Recursive function that genuinely assigns a primed variable: `may_assign`
    // must still return `true` so it is never mistakenly path-counted.
    let assign_fn_src = r#"EXTENDS Integers
VARIABLE x
AssignRec[bb \in 0..2] ==
    IF bb = 0 THEN x' = x + 1 ELSE AssignRec[bb - 1]
Init == x = 0
Next == x < 2 /\ AssignRec[x]
"#;
    let (d3, g3) = assert_all_backends_match_interp("RecFnAssign", assign_fn_src, cfg, false);
    assert_eq!((d3, g3), (3, 3));

    // 4. Distinct `base: Env` closures sharing one `LET` lambda body with empty
    // `LEnv::binds` (from action splitting): `env_key` must distinguish
    // `env.base.ptr_id()` so swapped operator arguments `(P, Q)` vs `(Q, P)`
    // do not falsely collide on `OpKey::Lambda`.
    let base_env_branch_src = r#"EXTENDS Integers
VARIABLE x
NoBranch(y) == x >= 0 /\ y = 0
DoBranch(y) == x >= 0 /\ (y = 1 \/ y = 1)
RECURSIVE Rec(_, _, _)
Rec(n, P(_), Q(_)) == IF n = 0 THEN P(1) ELSE Rec(n - 1, Q, P)
Run(n, P(_), Q(_)) == x < 2 /\ Rec(n, P, Q) /\ x' = x + 1
RECURSIVE Mk(_, _, _)
Mk(k, A(_), Prev(_)) ==
    LET L(y) == A(y)
    IN \/ \E d \in (IF k = 1 THEN {1} ELSE {}) : Run(d, Prev, L)
       \/ \E d \in (IF k = 0 THEN {1} ELSE {}) : Mk(d, DoBranch, L)
Init == x = 0
Next == Mk(0, NoBranch, NoBranch)
"#;
    let h4 = Harness::new(&module("DistinctBaseEnvBranch", base_env_branch_src), cfg);
    let rep4 = h4.run_reachable(10);
    rep4.assert_ok("DistinctBaseEnvBranch");
    let (d4, g4) = assert_all_backends_match_interp("DistinctBaseEnvBranch", base_env_branch_src, cfg, false);
    assert_eq!((d4, g4), (3, 5));

    let base_env_assign_src = r#"EXTENDS Integers
VARIABLE x
NoAssign(y) == x >= 0 /\ y = 0
DoAssign(y) == x' = x + y
RECURSIVE Rec(_, _, _)
Rec(n, P(_), Q(_)) == IF n = 0 THEN P(1) ELSE Rec(n - 1, Q, P)
Run(n, P(_), Q(_)) == x < 2 /\ Rec(n, P, Q)
RECURSIVE Mk(_, _, _)
Mk(k, A(_), Prev(_)) ==
    LET L(y) == A(y)
    IN \/ \E d \in (IF k = 1 THEN {1} ELSE {}) : Run(d, Prev, L)
       \/ \E d \in (IF k = 0 THEN {1} ELSE {}) : Mk(d, DoAssign, L)
Init == x = 0
Next == Mk(0, NoAssign, NoAssign)
"#;
    let h5 = Harness::new(&module("DistinctBaseEnvAssign", base_env_assign_src), cfg);
    assert!(h5.notes.is_empty(), "DistinctBaseEnvAssign failed to lower: {:?}", h5.notes);
    let rep5 = h5.run_reachable(10);
    rep5.assert_ok("DistinctBaseEnvAssign");
    let (d5, g5) = assert_all_backends_match_interp("DistinctBaseEnvAssign", base_env_assign_src, cfg, false);
    assert_eq!((d5, g5), (3, 3));
}

//! Structural set-to-sequence `CHOOSE` recursion lowering (`lower/set_rec.rs`).
//!
//! Exercises forward (`<<G(x)>> \o F(..., T \ {x}, ...)`) and reverse
//! (`Append(F(..., T \ {x}, ...), G(x))`, `F(..., T \ {x}, ...) \o <<G(x)>>`)
//! set-to-sequence recursions over BitSet, Interval, and Sorted sets (including
//! heterogeneous tuple unions like `BlockDag!OrderSet`), multi-parameter
//! context passing, syntactic perturbations, `into` destination coercion, and
//! soundness / error-order negative controls across closure IR, C, JIT, and
//! `TLX_PARANOID=1`.

use std::sync::Arc;

use tlx_compile::coverage::Coverage;
use tlx_compile::enc::EncModel;
use tlx_layout::Shape;
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::{host_callbacks, Harness, HOST_OPERATION_CALLBACKS};
use tlx_testkit::module;

use crate::support::{all_kinds, assert_explore_all_backends_and_paranoid, assert_native_and_agree, backends};

/// Assert every action and invariant in `h` is fully typed (0 host fallback
/// regions) and generated C has zero host-operation callbacks.
fn assert_fully_typed_zero_host(h: &Harness, what: &str) {
    assert!(h.notes.is_empty(), "{what}: lowering notes: {:?}", h.notes);
    for (i, a) in h.actions.iter().enumerate() {
        if let Some(a) = a {
            let c = Coverage::of_stmt(&a.body);
            assert!(c.fully_typed(), "{what}: action {} has boxed/interpreted nodes: {c:?}", h.base.actions()[i].name);
        }
    }
    for p in &h.invariants {
        let mut c = Coverage::default();
        c.expr(&p.body);
        assert!(c.fully_typed(), "{what}: invariant {} has boxed/interpreted nodes: {c:?}", p.name);
    }
    if !h.not_native().is_empty() {
        panic!("{what}: not native: {:?} (c_src len={}, kinds={:?})", h.not_native(), h.c_src.len(), all_kinds(h));
    }
    let callbacks = host_callbacks(&h.c_src);
    let delegated: Vec<&String> = callbacks.iter().filter(|c| HOST_OPERATION_CALLBACKS.contains(&c.as_str())).collect();
    assert!(delegated.is_empty(), "{what}: generated C delegates to host: {delegated:?}");
}

/// Forward (`<<G(x)>> \o F(T \ {x})`) and both reverse spellings
/// (`Append(F(T \ {x}), G(x))` and `F(T \ {x}) \o <<G(x)>>`) over BitSet,
/// Interval (`1..n` and interval-witnessed state variable), and Sorted
/// heterogeneous tuple sets (`{<<>>} \cup (Node \X (1..3))`), plus `OrderSet`
/// feeding a `Linearize`-style structural sequence consumer, all compile with
/// 0 host fallback regions and match the interpreter across `closure`, `c`,
/// `jit`, and `TLX_PARANOID=1`.
#[test]
fn set_seq_collect_forward_and_reverse_across_set_representations() {
    // 1. BitSet + dynamic Interval (`1..n`) + interval-witnessed variable `iv`:
    //    forward `\o`, reverse `Append`, and reverse `\o` with mapped `G(x)`.
    let bitset_and_interval = module(
        "SetSeqBitSetInterval",
        r#"EXTENDS Integers, Sequences, FiniteSets
CONSTANTS Nodes
VARIABLES s, n, iv, outFwd, outRevApp, outRevCat
RECURSIVE FwdMap(_)
FwdMap(T) == IF T = {} THEN <<>>
             ELSE LET x == CHOOSE y \in T : TRUE
                  IN <<x * 2 + 1>> \o FwdMap(T \ {x})
RECURSIVE RevAppend(_)
RevAppend(T) == IF T = {} THEN <<>>
                ELSE LET x == CHOOSE y \in T : TRUE
                     IN Append(RevAppend(T \ {x}), x * 2 + 1)
RECURSIVE RevConcat(_)
RevConcat(T) == IF T = {} THEN <<>>
                ELSE LET x == CHOOSE y \in T : TRUE
                     IN RevConcat(T \ {x}) \o <<x>>
Init == s = {} /\ n = 0 /\ iv = 1..0 /\ outFwd = <<>> /\ outRevApp = <<>> /\ outRevCat = <<>>
Grow == /\ \E k \in 1..4 : k \notin s /\ s' = s \cup {k}
        /\ n' = IF n < 3 THEN n + 1 ELSE n
        /\ iv' = 1..n'
        /\ outFwd' = FwdMap(s')
        /\ outRevApp' = RevAppend(1..n')
        /\ outRevCat' = RevConcat(iv')
Shrink == /\ \E k \in s : s' = s \ {k}
          /\ n' = IF n > 0 THEN n - 1 ELSE 0
          /\ iv' = 1..n'
          /\ outFwd' = FwdMap(s')
          /\ outRevApp' = RevAppend(1..n')
          /\ outRevCat' = RevConcat(iv')
Next == Grow \/ Shrink
Inv == /\ Len(outFwd) = Cardinality(s)
       /\ Len(outRevApp) = n
       /\ Len(outRevCat) = Cardinality(iv)
       /\ \A i \in 1..Len(outRevApp) : outRevApp[i] = (n + 1 - i) * 2 + 1
       /\ \A i \in 1..Len(outRevCat) : outRevCat[i] = n + 1 - i
       /\ \A i \in 1..Len(outFwd) :
            \A j \in 1..Len(outFwd) : i < j => outFwd[i] < outFwd[j]
"#,
    );
    let bi_cfg = "CONSTANTS Nodes = {n1, n2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_bi = Harness::new(&bitset_and_interval, bi_cfg);
    let kinds_bi = all_kinds(&h_bi);
    assert!(kinds_bi.contains("Collect"), "expected Collect in {kinds_bi:?}");
    assert!(kinds_bi.contains("SeqIndex"), "expected SeqIndex for reverse Collect in {kinds_bi:?}");
    assert_fully_typed_zero_host(&h_bi, "bitset+interval");
    assert_native_and_agree(&h_bi, "bitset+interval", 6101);
    assert_explore_all_backends_and_paranoid(&bitset_and_interval, bi_cfg, &h_bi.layout, "bitset+interval");

    // 2. Heterogeneous tuple vertex set (`{<<>>} \cup (Node \X (1..3))`, like
    //    `BlockDag!OrderSet`) feeding a `Linearize`-style structural sequence
    //    consumer (`LinearizeRounds` maps vertices to their round number).
    let block_dag_like = module(
        "BlockDagOrderSetLinearize",
        r#"EXTENDS Integers, Sequences, FiniteSets
CONSTANTS Node
VARIABLES verts, ordered, rounds
RECURSIVE OrderSet(_)
OrderSet(S) == IF S = {}
    THEN <<>>
    ELSE LET e == CHOOSE e \in S : TRUE
         IN Append(OrderSet(S \ {e}), e)
RECURSIVE LinearizeRounds(_)
LinearizeRounds(seq) == IF seq = <<>>
    THEN <<>>
    ELSE <<IF Head(seq) = <<>> THEN 0 ELSE Head(seq)[2]>> \o LinearizeRounds(Tail(seq))
Init == verts = {<<>>} /\ ordered = OrderSet({<<>>}) /\ rounds = LinearizeRounds(ordered)
AddGenesis == /\ Cardinality(verts) < 4
              /\ <<>> \notin verts
              /\ verts' = verts \cup {<<>>}
              /\ ordered' = OrderSet(verts')
              /\ rounds' = LinearizeRounds(ordered')
AddVertex == /\ Cardinality(verts) < 4
             /\ \E nd \in Node, r \in 1..3 :
                <<nd, r>> \notin verts
                /\ verts' = verts \cup {<<nd, r>>}
                /\ ordered' = OrderSet(verts')
                /\ rounds' = LinearizeRounds(ordered')
Drop == /\ verts # {}
        /\ \E v \in verts :
           verts' = verts \ {v}
           /\ ordered' = OrderSet(verts')
           /\ rounds' = LinearizeRounds(ordered')
Next == AddGenesis \/ AddVertex \/ Drop
Inv == /\ Len(ordered) = Cardinality(verts)
       /\ Len(rounds) = Len(ordered)
       /\ \A i \in 1..Len(ordered) : ordered[i] \in verts
       /\ \A i \in 1..Len(ordered) :
            \A j \in 1..Len(ordered) : i # j => ordered[i] # ordered[j]
"#,
    );
    let dag_cfg = "CONSTANTS Node = {\"n1\", \"n2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_dag = Harness::new(&block_dag_like, dag_cfg);
    let kinds_dag = all_kinds(&h_dag);
    assert!(kinds_dag.contains("Collect"), "expected Collect for BlockDag OrderSet in {kinds_dag:?}");
    assert!(kinds_dag.contains("SeqIndex"), "expected SeqIndex for reverse OrderSet in {kinds_dag:?}");
    assert_fully_typed_zero_host(&h_dag, "blockdag_orderset");
    assert_native_and_agree(&h_dag, "blockdag_orderset", 6102);
    assert_explore_all_backends_and_paranoid(&block_dag_like, dag_cfg, &h_dag.layout, "blockdag_orderset");

    // 3. Sorted (non-bitset) set of heterogeneous tuples (`{<<>>, <<"n1", 100>>,
    //    <<"n2", 5000>>, <<"n1", 9000>>}`: large integer span forces `Sorted`
    //    set encoding rather than bitset).
    let sorted_set = module(
        "SortedTupleOrderSet",
        r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLES S, seqFwd, seqRev
RECURSIVE OrderFwd(_)
OrderFwd(T) == IF T = {} THEN <<>>
               ELSE LET e == CHOOSE y \in T : TRUE
                    IN <<e>> \o OrderFwd(T \ {e})
RECURSIVE OrderRev(_)
OrderRev(T) == IF T = {} THEN <<>>
               ELSE LET e == CHOOSE y \in T : TRUE
                    IN Append(OrderRev(T \ {e}), e)
Init == S = {} /\ seqFwd = <<>> /\ seqRev = <<>>
AddEmpty == <<>> \notin S /\ S' = S \cup {<<>>} /\ seqFwd' = OrderFwd(S') /\ seqRev' = OrderRev(S')
AddPair == \E nd \in {"n1", "n2"}, v \in {100, 5000, 9000} :
             Cardinality(S) < 3 /\ <<nd, v>> \notin S
             /\ S' = S \cup {<<nd, v>>} /\ seqFwd' = OrderFwd(S') /\ seqRev' = OrderRev(S')
Next == AddEmpty \/ AddPair
Inv == /\ Len(seqFwd) = Cardinality(S)
       /\ Len(seqRev) = Cardinality(S)
       /\ \A i \in 1..Len(seqFwd) : seqFwd[i] = seqRev[Len(seqRev) + 1 - i]
"#,
    );
    let sorted_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_sorted = Harness::new(&sorted_set, sorted_cfg);
    assert!(
        matches!(&h_sorted.layout.vars[0], Shape::Set { elem, .. } if tlx_layout::layout::bitset_universe(elem).is_none()),
        "expected Sorted (non-bitset) set shape for S, got {:?}",
        h_sorted.layout.vars[0]
    );
    let kinds_sorted = all_kinds(&h_sorted);
    assert!(kinds_sorted.contains("Collect"), "expected Collect for Sorted set in {kinds_sorted:?}");
    assert_fully_typed_zero_host(&h_sorted, "sorted_tuple_set");
    assert_native_and_agree(&h_sorted, "sorted_tuple_set", 6103);
    assert_explore_all_backends_and_paranoid(&sorted_set, sorted_cfg, &h_sorted.layout, "sorted_tuple_set");
}

/// Syntactic perturbations: negated empty test `IF S # {}`, swapped `{} = S`,
/// `CASE` guards, 2+ invariant parameters `F(k, S, offset)` with stepping set
/// at arbitrary positions, multi-param `Sum(k, S, offset)`, outer & inner `LET`
/// helpers (0-ary, parameterized, and `x`/`rest` aliases), and deferred
/// argument errors on `S = {}`.
#[test]
fn set_rec_syntactic_perturbations_and_multi_param() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cases: &[(&str, &str)] = &[
        (
            "neq_empty_and_swapped_eq",
            r#"RECURSIVE OrdA(_, _, _)
OrdA(k, S, off) ==
    IF S # {}
    THEN LET x == CHOOSE y \in S : TRUE
         IN Append(OrdA(k, S \ {x}, off), x * k + off)
    ELSE <<>>
RECURSIVE OrdB(_, _, _)
OrdB(k, S, off) ==
    IF {} = S THEN <<>>
    ELSE LET x == CHOOSE y \in S : TRUE
         IN <<x * k + off>> \o OrdB(k, S \ {x}, off)"#,
        ),
        (
            "case_and_inner_let_helpers_and_aliases",
            r#"RECURSIVE OrdA(_, _, _)
OrdA(k, S, off) ==
    LET base == off + 1
    IN CASE S = {} -> <<>>
         [] OTHER -> LET x == CHOOSE y \in S : TRUE
                         e == x
                         rest == S \ {e}
                         Scale(z) == z * k + (base - 1)
                     IN OrdA(k, rest, off) \o <<Scale(e)>>
RECURSIVE OrdB(_, _, _)
OrdB(k, S, off) ==
    CASE {} # S -> LET x == CHOOSE y \in S : TRUE
                       val == x * k + off
                   IN <<val>> \o OrdB(k, S \ {x}, off)
      [] {} = S -> <<>>"#,
        ),
        (
            "let_recursive_and_set_last_param",
            r#"OrdA(k, S, off) ==
    LET RECURSIVE Go(_, _, _)
        Go(a, b, T) == IF T = {} THEN <<>>
                       ELSE LET x == CHOOSE y \in T : TRUE
                            IN Append(Go(a, b, T \ {x}), x * a + b)
    IN Go(k, off, S)
OrdB(k, S, off) ==
    LET RECURSIVE Go(_, _)
        Go(T, b) == IF T = {} THEN <<>>
                    ELSE LET x == CHOOSE y \in T : TRUE
                         IN <<x * k + b>> \o Go(T \ {x}, b)
    IN Go(S, off)"#,
        ),
    ];

    for (idx, (label, defs)) in cases.iter().enumerate() {
        let src = module(
            &format!("SetRecPerturb{idx}"),
            &format!(
                r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLES curS, curK, outA, outB
{defs}
RECURSIVE SumScaled(_, _, _)
SumScaled(scale, T, off) ==
    IF T = {{}} THEN 0
    ELSE LET x == CHOOSE y \in T : TRUE
         IN (x * scale + off) + SumScaled(scale, T \ {{x}}, off)
Init == curS = {{}} /\ curK = 2 /\ outA = <<>> /\ outB = <<>>
Grow == \E v \in 1..3 : v \notin curS /\ curS' = curS \cup {{v}} /\ curK' = curK /\ outA' = OrdA(curK, curS', 1) /\ outB' = OrdB(curK, curS', 1)
Bump == curK < 3 /\ curK' = curK + 1 /\ curS' = curS /\ outA' = OrdA(curK', curS, 1) /\ outB' = OrdB(curK', curS, 1)
Next == Grow \/ Bump
Inv == /\ Len(outA) = Cardinality(curS)
       /\ Len(outB) = Cardinality(curS)
       /\ \A i \in 1..Len(outA) : outA[i] = outB[Len(outB) + 1 - i]
       /\ SumScaled(curK, curS, 1) >= 0
       /\ (curS = {{}} => Len(OrdA(1 \div (IF curS = {{}} THEN 0 ELSE 1), curS, 1)) = 0)
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        let kinds = all_kinds(&h);
        assert!(kinds.contains("Collect"), "{label}: expected Collect in {kinds:?}");
        assert!(kinds.contains("Fold"), "{label}: expected Fold for multi-param Sum in {kinds:?}");
        assert_fully_typed_zero_host(&h, label);
        assert_native_and_agree(&h, label, 6200 + idx as u64);
        assert_explore_all_backends_and_paranoid(&src, cfg, &h.layout, label);
    }
}

/// Destination coercion (`into: Some(wider_seq_sid)`):
/// - wider `max_len` AND wider element integer range (`1..3` collected into
///   `Shape::Seq { elem: Int(0..10), max_len: 6 }`),
/// - wider union element shape (`Node \X (1..2)` collected into
///   `Shape::Seq { elem: Union([Tuple([]), Tuple([Node, Int(1..2)])]), max_len: 6 }`),
/// - shorter destination `max_len` (`Cardinality(S) <= 2 /\ dst' = OrderSet(S)`).
#[test]
fn set_seq_collect_destination_coercion_into_wider_and_shorter_seq() {
    let src = module(
        "SetSeqIntoDest",
        r#"EXTENDS Integers, Sequences, FiniteSets
CONSTANTS Node
VARIABLES S, wideInt, shortInt, pairs, wideUnion
RECURSIVE OrderFwd(_)
OrderFwd(T) == IF T = {} THEN <<>>
               ELSE LET x == CHOOSE y \in T : TRUE
                    IN <<x>> \o OrderFwd(T \ {x})
RECURSIVE OrderRev(_)
OrderRev(T) == IF T = {} THEN <<>>
               ELSE LET x == CHOOSE y \in T : TRUE
                    IN Append(OrderRev(T \ {x}), x)
Init == S = {} /\ wideInt = <<0, 10, 0, 10, 0, 10>> /\ shortInt = <<>> /\ pairs = {} /\ wideUnion = << <<>> >>
GrowS == /\ \E x \in 1..3 : x \notin S /\ S' = S \cup {x}
         /\ wideInt' = OrderRev(S')
         /\ shortInt' = IF Cardinality(S') <= 2 THEN OrderFwd(S') ELSE shortInt
         /\ UNCHANGED <<pairs, wideUnion>>
GrowP == /\ Cardinality(pairs) < 2
         /\ \E p \in Node \X (1..2) : p \notin pairs /\ pairs' = pairs \cup {p}
         /\ wideUnion' = OrderRev(pairs')
         /\ UNCHANGED <<S, wideInt, shortInt>>
Next == GrowS \/ GrowP
Inv == /\ Len(wideInt) <= 6
       /\ Len(shortInt) <= 2
       /\ Len(wideUnion) <= 2
"#,
    );
    let cfg = "CONSTANTS Node = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert!(
        matches!(h.layout.vars[1], Shape::Seq { max_len, .. } if max_len >= 6),
        "expected wider wideInt shape, got {:?}",
        h.layout.vars[1]
    );
    assert!(
        matches!(h.layout.vars[2], Shape::Seq { max_len, .. } if max_len <= 4),
        "expected bounded shortInt shape, got {:?}",
        h.layout.vars[2]
    );
    assert!(
        matches!(&h.layout.vars[4], Shape::Seq { elem, .. } if matches!(elem.as_ref(), Shape::Union(_))),
        "expected union element shape for wideUnion, got {:?}",
        h.layout.vars[4]
    );
    let kinds = all_kinds(&h);
    assert!(kinds.contains("Collect"), "expected Collect in {kinds:?}");
    assert_fully_typed_zero_host(&h, "into_dest_coercion");
    assert_native_and_agree(&h, "into_dest_coercion", 6301);
    assert_explore_all_backends_and_paranoid(&src, cfg, &h.layout, "into_dest_coercion");
}

/// Negative / soundness controls that MUST decline `Collect` and preserve exact
/// interpreter parity:
/// 1. Set whose iteration order is not TLC's (`typed_iter_in(s, false)` declines:
///    set of sorted maps with non-rank-ordered tuple keys),
/// 2. Body mentioning `S` outside `S \ {x}` (directly and through a `LET` def),
/// 3. Volatile `PrintT` inside `G(x)`,
/// 4. String-creating `ToString(x)` in `reverse = true`,
/// 5. Non-invariant extra parameter (`k + 1` in recursive call),
/// 6. Overridden `Append` builtin (`Append <- MyAppend`).
#[test]
fn set_seq_collect_negative_soundness_guards() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Set of sorted maps (keys span 1..5000, exceeding MAX_BITSET_UNIVERSE so
    //    `Shape::Map` uses SortedMap without an `encoded_order::plan`):
    //    `typed_iter_in(s, false)` returns boxed `Ty::Val`, so `set_rec_call`
    //    must decline `Collect`.
    let non_tlc_order = module(
        "SetSeqNonTlcOrder",
        r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLES S, out
M1 == [k \in {1, 5000} |-> k]
M2 == [k \in {1} |-> 1]
RECURSIVE OrderMaps(_)
OrderMaps(T) == IF T = {} THEN <<>>
                ELSE LET x == CHOOSE y \in T : TRUE
                     IN <<x[1]>> \o OrderMaps(T \ {x})
Init == S = {M1} /\ out = <<>>
Add == S' = {M1, M2} /\ out' = OrderMaps(S')
Next == Add
Inv == Len(out) <= 2
"#,
    );
    let h = Harness::new(&non_tlc_order, cfg);
    assert!(!all_kinds(&h).contains("Collect"), "non-TLC-ordered set must not emit Collect: {:?}", all_kinds(&h));
    assert_explore_all_backends_and_paranoid(&non_tlc_order, cfg, &h.layout, "non_tlc_order");

    // 2. Body mentioning `T` outside `T \ {x}` (direct & through inner LET).
    for (idx, (label, step)) in [
        ("mentions_T_direct", "Append(F(T \\ {x}), x + Cardinality(T))"),
        ("mentions_T_via_let", "LET n == Cardinality(T) IN Append(F(T \\ {x}), x + n)"),
    ]
    .iter()
    .enumerate()
    {
        let src = module(
            &format!("SetSeqMentionsS{idx}"),
            &format!(
                r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLE S
RECURSIVE F(_)
F(T) == IF T = {{}} THEN <<>>
        ELSE LET x == CHOOSE y \in T : TRUE
             IN {step}
Init == S = {{}}
Next == \E v \in 1..3 : v \notin S /\ S' = S \cup {{v}}
Inv == Len(F(S)) = Cardinality(S)
"#
            ),
        );
        let h = Harness::new(&src, cfg);
        assert!(!all_kinds(&h).contains("Collect"), "{label}: must not emit Collect: {:?}", all_kinds(&h));
        assert_explore_all_backends_and_paranoid(&src, cfg, &h.layout, label);
    }

    // 3. Volatile `PrintT` inside `G(x)`.
    let volatile_g = module(
        "SetSeqVolatileG",
        r#"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE S
RECURSIVE F(_)
F(T) == IF T = {} THEN <<>>
        ELSE LET x == CHOOSE y \in T : TRUE
             IN Append(F(T \ {x}), IF PrintT(x) THEN x ELSE 0)
Init == S = {1}
Next == S' = {1, 2}
Inv == Len(F(S)) = Cardinality(S)
"#,
    );
    let h = Harness::new(&volatile_g, cfg);
    assert!(!all_kinds(&h).contains("Collect"), "volatile PrintT must not emit Collect: {:?}", all_kinds(&h));
    assert_explore_all_backends_and_paranoid(&volatile_g, cfg, &h.layout, "volatile_g");

    // 4. String-creating `ToString(x)` in `reverse = true` (checked with
    //    `Len(ToString(x))` so the element type is still an encodable `Int`,
    //    proving it is the string-creation guard—not `Ty::Val`—that declines).
    let makes_strings_rev = module(
        "SetSeqMakesStringsRev",
        r#"EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE S
RECURSIVE F(_)
F(T) == IF T = {} THEN <<>>
        ELSE LET x == CHOOSE y \in T : TRUE
             IN Append(F(T \ {x}), Len(ToString(x)))
Init == S = {}
Next == \E v \in 1..3 : v \notin S /\ S' = S \cup {v}
Inv == Len(F(S)) = Cardinality(S)
"#,
    );
    let h = Harness::new(&makes_strings_rev, cfg);
    assert!(!all_kinds(&h).contains("Collect"), "ToString in reverse must not emit Collect: {:?}", all_kinds(&h));
    assert_explore_all_backends_and_paranoid(&makes_strings_rev, cfg, &h.layout, "makes_strings_rev");

    // 5. Non-invariant extra parameter (`k + 1` in recursive step).
    let non_inv_param = module(
        "SetSeqNonInvParam",
        r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLE S
RECURSIVE F(_, _)
F(k, T) == IF T = {} THEN <<>>
           ELSE LET x == CHOOSE y \in T : TRUE
                IN <<x + k>> \o F(k + 1, T \ {x})
Init == S = {}
Next == \E v \in 1..3 : v \notin S /\ S' = S \cup {v}
Inv == Len(F(0, S)) = Cardinality(S)
"#,
    );
    let h = Harness::new(&non_inv_param, cfg);
    assert!(!all_kinds(&h).contains("Collect"), "non-invariant extra param must not emit Collect: {:?}", all_kinds(&h));
    assert_explore_all_backends_and_paranoid(&non_inv_param, cfg, &h.layout, "non_inv_param");

    // 6. Overridden `Append` builtin via `.cfg`.
    let overridden_append = module(
        "SetSeqOverriddenAppend",
        r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLE S
MyAppend(s, v) == <<v>> \o s
RECURSIVE F(_)
F(T) == IF T = {} THEN <<>>
        ELSE LET x == CHOOSE y \in T : TRUE
             IN Append(F(T \ {x}), x)
Init == S = {}
Next == \E v \in 1..3 : v \notin S /\ S' = S \cup {v}
Inv == S = {1, 2} => F(S) = <<1, 2>>
"#,
    );
    let ov_cfg = "CONSTANTS Append <- MyAppend\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&overridden_append, ov_cfg);
    assert!(!all_kinds(&h).contains("Collect"), "overridden Append must not emit Collect: {:?}", all_kinds(&h));
    assert_explore_all_backends_and_paranoid(&overridden_append, ov_cfg, &h.layout, "overridden_append");
}

/// Error-order parity for `reverse = true`: when `G(e_1)` raises division by
/// zero (`1 \div 0`) and `G(e_2)` raises out-of-domain function application
/// (`[k \in {1} |-> k][2]`), `Append(F(S \ {x}), G(x))` lowers natively to
/// `Collect`, fails at runtime, delegates back to the interpreter, and reports
/// TLC's exact first error (`G(2)`, the domain error) across `closure`, `c`,
/// `jit`, and `TLX_PARANOID=1` in both `-tlc` and default modes.
#[test]
fn set_seq_collect_reverse_preserves_exact_tlc_error_order() {
    let src = module(
        "SetSeqReverseErrorOrder",
        r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLE S
G(x) == IF x = 1 THEN 1 \div (x - 1) ELSE [k \in {1} |-> k][x]
RECURSIVE F(_)
F(T) == IF T = {} THEN <<>>
        ELSE LET x == CHOOSE y \in T : TRUE
             IN Append(F(T \ {x}), G(x))
Init == S = {1, 2}
Next == S' = S
Inv == Len(F(S)) = 2
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::with_shapes(
        &src,
        cfg,
        vec![Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2, witness: tlx_layout::SetWitness::Enumerated }],
    );
    let kinds = all_kinds(&h);
    assert!(kinds.contains("Collect"), "expected reverse Collect in {kinds:?}");
    assert!(kinds.contains("SeqIndex"), "expected SeqIndex in {kinds:?}");

    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    for compat in [false, true] {
        let base = Arc::new(tlx_testkit::spec::load(&src, cfg));
        base.ip.set_compatibility(compat);
        let interp = explore(base.as_ref(), &opts);
        let Outcome::Error(ref want_err) = interp.outcome else {
            panic!("expected interpreter error (compat={compat}), got {:?}", interp.outcome);
        };
        assert!(
            !want_err.message.contains("zero") && want_err.message.to_lowercase().contains("domain"),
            "expected domain error from G(2) in TLC reverse order, got: {:?}",
            want_err
        );
        for paranoid in [false, true] {
            for (backend, settings) in backends(paranoid) {
                let model = EncModel::new(base.clone(), h.layout.clone(), vec![], &settings);
                let got = explore(&model, &opts);
                let Outcome::Error(ref got_err) = got.outcome else {
                    panic!("compat={compat} paranoid={paranoid} {backend}: expected error, got {:?}", got.outcome);
                };
                assert_eq!(
                    (got_err.kind, &got_err.message),
                    (want_err.kind, &want_err.message),
                    "compat={compat} paranoid={paranoid} {backend}: error mismatch"
                );
            }
        }
    }
}

/// Reverse sequence additive recursion `F(Tail(s)) + G(Head(s))`:
/// - when `G` creates strings (`ToString`), declines forward `Fold` so `-tlc`
///   evaluates `G` in reverse sequence order (`s[Len(s)]` before `s[1]`),
///   matching TLC's `CHOOSE` string order;
/// - when `G` is pure integer arithmetic, still compiles to `Fold` natively.
#[test]
fn seq_rec_reverse_sum_preserves_tlc_string_order_while_pure_folds() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };

    // 1. Reverse sum with `ToString` inside `G`: `F(<<10, 20>>)` evaluates
    //    `F(<<20>>)` before `G(10)`, interning `b + 20` before `b + 10`.
    //    Each backend run uses a fresh integer base so no prior run can seed
    //    the global interner.
    let make_str_src = |b: u64| {
        module(
            "SeqRecReverseSumStrings",
            &format!(
                r#"EXTENDS Integers, Sequences, TLC
VARIABLE s
G(v) == IF ToString({b} + v) # "" THEN v ELSE 0
RECURSIVE F(_)
F(seq) == IF seq = <<>> THEN 0 ELSE F(Tail(seq)) + G(Head(seq))
Init == s = <<10, 20>>
Next == s' = s
Inv ==
  /\ F(s) = 30
  /\ (CHOOSE t \in {{ToString({b} + 10), ToString({b} + 20)}} : TRUE) = ToString({b} + 20)
"#
            ),
        )
    };
    let mut seq_base: u64 = 83_100_000;
    let h_str =
        Harness::with_shapes(&make_str_src(seq_base), cfg, vec![Shape::Seq { elem: Box::new(Shape::Int { lo: 10, hi: 20 }), max_len: 2 }]);
    seq_base += 100;
    assert!(!all_kinds(&h_str).contains("Fold"), "reverse seq sum with ToString must not emit Fold: {:?}", all_kinds(&h_str));
    let base_str = Arc::new(tlx_testkit::spec::load(&make_str_src(seq_base), cfg));
    seq_base += 100;
    base_str.ip.set_compatibility(true);
    let irep = explore(base_str.as_ref(), &opts);
    assert_eq!(irep.outcome, Outcome::Ok, "SeqRecReverseSumStrings interp: {:?}", irep.outcome);
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let run_base = Arc::new(tlx_testkit::spec::load(&make_str_src(seq_base), cfg));
            seq_base += 100;
            run_base.ip.set_compatibility(true);
            let em = EncModel::new(run_base, h_str.layout.clone(), vec![], &settings);
            let got = explore(&em, &opts);
            assert_eq!(got.outcome, Outcome::Ok, "SeqRecReverseSumStrings paranoid={paranoid} {backend}: {:?}", got.outcome);
        }
    }

    // 2. Positive control: pure integer `F(Tail(s)) + G(Head(s))` still
    //    compiles to `Fold` with zero host fallback.
    let pure_src = module(
        "SeqRecReverseSumPure",
        r#"EXTENDS Integers, Sequences
VARIABLE s
G(v) == v * 2 + 1
RECURSIVE F(_)
F(seq) == IF seq = <<>> THEN 0 ELSE F(Tail(seq)) + G(Head(seq))
Init == s = <<1, 2, 3>>
Next == s' = IF Len(s) > 0 THEN Tail(s) ELSE <<1, 2, 3>>
Inv == F(s) >= 0
"#,
    );
    let h_pure = Harness::with_shapes(&pure_src, cfg, vec![Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_len: 3 }]);
    assert!(all_kinds(&h_pure).contains("Fold"), "pure reverse seq sum must still emit Fold: {:?}", all_kinds(&h_pure));
    assert_fully_typed_zero_host(&h_pure, "SeqRecReverseSumPure");
    assert_native_and_agree(&h_pure, "SeqRecReverseSumPure", 6299);
    assert_explore_all_backends_and_paranoid(&pure_src, cfg, &h_pure.layout, "SeqRecReverseSumPure");
}

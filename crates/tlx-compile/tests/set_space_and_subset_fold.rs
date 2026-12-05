//! Regression and differential tests for:
//! 1. Structural HIR set-space membership (`[D -> R]`, `[k1 : S1, ...]`,
//!    `S1 \X S2`, `Seq(S)`, `SUBSET S`) when outer cardinality exceeds
//!    `-maxSetSize` (`> 10^6`) or component bounds are dynamic.
//! 2. `LazySet::Cup` and `LazySet::Union` in extensional `const_preserves_lazy`
//!    (while preserving `ActionIter` multiplicity).
//! 3. `eq_comparable` for mixed untyped-`ModelValue` + `Str` `Shape::Atom`
//!    universes vs incomparable typed `ModelValue` error preservation.
//! 4. General subset `FoldFunctionOnSet` lowering across `{i \in D : P(i)}`
//!    (including parameterized helper operators and syntactic perturbations),
//!    constant subsets, `lo..hi` intervals, and encoded `Shape::Set` subsets,
//!    including non-commutative fold order and out-of-domain error parity.

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_compile::enc;
use tlx_layout::Shape;
use tlx_runtime::{explore, Model, Options};
use tlx_testkit::diff::{expr_kinds, DiffReport, Harness};
use tlx_testkit::{module, spec};
use tlx_value::{Sym, Value};

fn inv_kinds(h: &Harness, name: &str) -> BTreeSet<&'static str> {
    let mut kinds = BTreeSet::new();
    for p in &h.invariants {
        if &*p.name == name {
            expr_kinds(&p.body, &mut kinds);
        }
    }
    kinds
}

fn assert_zero_host_regions(h: &Harness, inv_names: &[&str]) {
    assert!(
        h.not_native().is_empty(),
        "expected all invariants native, got: {:?}\nlayout: {:?}\n{}",
        h.not_native(),
        h.layout,
        inv_names.iter().map(|n| h.dump(n)).collect::<Vec<_>>().join("\n")
    );
    for name in inv_names {
        let k = inv_kinds(h, name);
        assert!(
            !k.contains("ValOp") && !k.contains("Interp"),
            "invariant {name} still has boxed/host-region nodes {k:?}:\n{}",
            h.dump(name)
        );
    }
}

/// Verify IR closure executor, generated C, and Cranelift JIT agree with the
/// interpreter on all reachable states of `h`.
fn assert_all_tiers_agree(h: &Harness, label: &str, max_states: usize, expect_error: bool) {
    let report = h.run_reachable(max_states);
    report.assert_ok(label);
    let (ir, native) = report.totals();
    assert_eq!(ir.wrong + native.wrong + ir.bailout + native.bailout, 0, "{label}:\n{}", report.render());
    if expect_error {
        assert!(ir.both_fail > 0 && native.both_fail + native.unsupported > 0, "{label}:\n{}", report.render());
    } else {
        assert!(ir.agree > 0 && native.agree > 0 && native.unsupported == 0, "{label}:\n{}", report.render());
    }
    #[cfg(feature = "jit")]
    if let Some(c_lib) = &h.lib {
        let verified = tlx_compile::verify::Program::new(&h.typing, h.init.as_ref(), &h.actions, &h.invariants, &h.aprops)
            .expect("verified IR for JIT");
        let jit = tlx_compile::jit::library(&verified, None, None, h.base.action_names(), h.base.invariant_names())
            .expect("Cranelift JIT builds");
        let (states, _) = h.reachable(max_states);
        for s in &states {
            let enc_s = h.encode(s).expect("state fits layout");
            for i in 0..h.invariants.len() as u32 {
                let c_rc = c_lib.invariant_raw(&enc_s, i);
                let j_rc = jit.lib.invariant_raw(&enc_s, i);
                assert_eq!(c_rc, j_rc, "{label}: C vs JIT mismatch on invariant {} for state {s:?}", h.base.invariant_names()[i as usize]);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Structural HIR set-space membership (> -maxSetSize & Cup / Union)
// ---------------------------------------------------------------------------

#[test]
fn large_fn_set_paxos_commit_shape_is_fully_native() {
    // 18^6 = 34,012,224 > 1,000,000 (-maxSetSize): models PaxosCommit's
    // `aState \in [RM -> [Acceptor -> [bal: Ballot, val: Val]]]` and mixed
    // untyped ModelValue + Str Atom universe.
    let src = module(
        "LargePaxosCommitStyle",
        r#"EXTENDS Naturals
CONSTANTS r1, r2, a1, a2, a3
RM == {r1, r2}
Acceptor == {a1, a2, a3}
Ballot == 0..2
Val == {"prepared", "aborted", "none", r1, a1}
StateRec == [bal : Ballot, val : Val]
VARIABLES rmState, aState
Init ==
    /\ rmState = [r \in RM |-> "working"]
    /\ aState = [r \in RM |-> [a \in Acceptor |-> [bal |-> 0, val |-> "none"]]]
Next ==
    \/ \E r \in RM, a \in Acceptor :
        /\ rmState' = [rmState EXCEPT ![r] = "prepared"]
        /\ aState' = [aState EXCEPT ![r][a] = [bal |-> 1, val |-> "prepared"]]
    \/ \E r \in RM, a \in Acceptor :
        /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
        /\ aState' = [aState EXCEPT ![r][a] = [bal |-> 2, val |-> r]]
PCTypeOK ==
    /\ rmState \in [RM -> {"working", "prepared", "aborted"}]
    /\ aState \in [RM -> [Acceptor -> StateRec]]
"#,
    );
    let cfg = "CONSTANTS r1 = r1 r2 = r2 a1 = a1 a2 = a2 a3 = a3\nINIT Init\nNEXT Next\nINVARIANT PCTypeOK\n";
    let h = Harness::new(&src, cfg);
    assert_zero_host_regions(&h, &["PCTypeOK"]);
    assert_all_tiers_agree(&h, "PaxosCommit-style >maxSetSize FnSet", 100, false);
}

#[test]
fn large_lamport_mutex_and_nano_blockchain_spaces_are_fully_native() {
    // 8^9 = 134,217,728 > -maxSetSize for `[Proc -> [Proc -> 0..7]]`,
    // plus `Seq(Message)` with `Cup` of RecordSets and `[Hash -> Block \cup {NoBlock}]`.
    let src = module(
        "LargeLamportAndNanoStyle",
        r#"EXTENDS Naturals, Sequences
CONSTANTS h1, h2, NoBlock
Proc == 1..3
Hash == {h1, h2}
SmallNat == 0..7
ReqMsg == [type : {"req"}, clock : SmallNat]
AckMsg == [type : {"ack"}]
RelMsg == [type : {"rel"}]
Message == ReqMsg \cup AckMsg \cup RelMsg
Block == [parent : Hash, slot : 0..2000]
VARIABLES req, network, hashFn
Init ==
    /\ req = [p \in Proc |-> [q \in Proc |-> 0]]
    /\ network = [p \in Proc |-> [q \in Proc |-> <<>>]]
    /\ hashFn = [h \in Hash |-> NoBlock]
Next ==
    \/ \E p, q \in Proc :
        /\ p # q
        /\ Len(network[p][q]) < 2
        /\ req' = [req EXCEPT ![p][q] = (@ + 1) % 4]
        /\ network' = [network EXCEPT ![p][q] = Append(@, IF req[p][q] = 0 THEN [type |-> "req", clock |-> 1] ELSE [type |-> "ack"])]
        /\ UNCHANGED hashFn
    \/ \E h \in Hash :
        /\ hashFn' = [hashFn EXCEPT ![h] = [parent |-> h, slot |-> 5]]
        /\ UNCHANGED <<req, network>>
TypeOK ==
    /\ req \in [Proc -> [Proc -> SmallNat]]
    /\ network \in [Proc -> [Proc -> Seq(Message)]]
    /\ hashFn \in [Hash -> Block \cup {NoBlock}]
TypeUnion ==
    /\ network \in [Proc -> [Proc -> Seq(UNION {ReqMsg, AckMsg, RelMsg})]]
    /\ hashFn \in [Hash -> UNION {Block, {NoBlock}}]
"#,
    );
    let cfg = "CONSTANTS h1 = h1 h2 = h2 NoBlock = NoBlock\nINIT Init\nNEXT Next\nINVARIANTS TypeOK TypeUnion\n";
    let h = Harness::new(&src, cfg);
    assert_zero_host_regions(&h, &["TypeOK", "TypeUnion"]);
    assert_all_tiers_agree(&h, "LamportMutex + NanoBlockchain spaces", 100, false);
}

#[test]
fn large_record_times_seq_subset_and_empty_fn_spaces_are_fully_native() {
    // Every outer set space exceeds -maxSetSize (> 10^6):
    // - RecordSet: 2000 * 2000 = 4M
    // - Times: 2000 * 2000 = 4M (on Tuple and Seq)
    // - Seq(LargeRec): Seq over 4M RecordSet
    // - SUBSET LargeRec: SUBSET over 4M RecordSet
    // - Empty domain FnSet: [{} -> {}] = {<<>>}
    let src = module(
        "AllLargeSetSpaces",
        r#"EXTENDS Naturals, Sequences
Big == 1..2000
BigRec == [a : Big, b : Big]
BigProd == Big \X Big
VARIABLES r, t, q, s, empty_f
Init ==
    /\ r = [a |-> 1, b |-> 2]
    /\ t = <<1, 2>>
    /\ q = <<[a |-> 1, b |-> 2]>>
    /\ s = {[a |-> 1, b |-> 2]}
    /\ empty_f = <<>>
Next ==
    \/ /\ r' = [a |-> 2000, b |-> 1999]
       /\ t' = <<2000, 1999>>
       /\ q' = IF Len(q) < 2 THEN Append(q, [a |-> 3, b |-> 4]) ELSE <<>>
       /\ s' = IF s = {} THEN {[a |-> 2, b |-> 3]} ELSE {}
       /\ empty_f' = <<>>
InvRec == r \in BigRec
InvProdTuple == t \in BigProd
InvProdSeq == q \in (BigRec \X BigRec) \/ Len(q) # 2
InvSeq == q \in Seq(BigRec)
InvSubset == s \in SUBSET BigRec
InvEmptyFn == empty_f \in [{} -> {}]
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS InvRec InvProdTuple InvProdSeq InvSeq InvSubset InvEmptyFn\n";
    let h = Harness::new(&src, cfg);
    assert_zero_host_regions(&h, &["InvRec", "InvProdTuple", "InvProdSeq", "InvSeq", "InvSubset", "InvEmptyFn"]);
    assert_all_tiers_agree(&h, "RecordSet/Times/Seq/Subset/EmptyFn spaces", 50, false);
}

#[test]
fn large_set_space_negative_errors_match_interpreter() {
    // 1. FnSet whose domain itself exceeds -maxSetSize must preserve error.
    let domain_overflow = module(
        "FnSetDomainOverflow",
        r#"EXTENDS Naturals
VARIABLE f
Init == f = [i \in {1} |-> 0]
Next == UNCHANGED f
Inv == ~(f \in [{i \in 1..1100000 : TRUE} -> {0, 1}])
"#,
    );
    let h1 = Harness::new(&domain_overflow, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_all_tiers_agree(&h1, "FnSet domain -maxSetSize overflow", 5, true);

    // 2. Fallible range expression in `[{} -> {1 \div 0}]` must still error.
    let fallible_range = module(
        "FnSetFallibleRange",
        r#"EXTENDS Naturals
VARIABLE f
Init == f = <<>>
Next == UNCHANGED f
Inv == f \in [{} -> {1 \div 0}]
"#,
    );
    let h2 = Harness::new(&fallible_range, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_all_tiers_agree(&h2, "FnSet fallible range on empty domain", 5, true);

    // 3. Fallible second field set in RecordSet must error even on field-name mismatch.
    let fallible_rec = module(
        "RecordSetFallibleField",
        r#"EXTENDS Naturals
VARIABLE r
Init == r = [a |-> 1, c |-> 2]
Next == UNCHANGED r
Inv == ~(r \in [a : 1..2000, b : {1 \div 0}])
"#,
    );
    let h3 = Harness::new(&fallible_rec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_all_tiers_agree(&h3, "RecordSet fallible field on mismatch", 5, true);

    // 4. Untyped model value in `SUBSET [a : 1..2000, b : 1..2000]` must error (not false).
    let mv_in_subset = module(
        "UntypedMvInBigSubset",
        r#"EXTENDS Naturals
CONSTANT u
VARIABLE x
Init == x = u
Next == UNCHANGED x
Inv == ~(x \in SUBSET [a : 1..2000, b : 1..2000])
"#,
    );
    let h4 = Harness::new(&mv_in_subset, "CONSTANT u = u\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_all_tiers_agree(&h4, "untyped MV in SUBSET large RecordSet", 5, true);

    // 5. Structural `UNION` membership must preserve outer-set normalization
    //    errors (e.g. comparing `{0}` with `Nat` inside `UNION {Nat, {0}}`).
    let union_norm_err = module(
        "UnionOuterNormalizationError",
        r#"EXTENDS Naturals
VARIABLE r
Init == r = [a |-> 0]
Next == r' = [a |-> 1 - r.a]
Inv == r \in [a : UNION {Nat, {0}}]
"#,
    );
    let h5 = Harness::new(&union_norm_err, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_all_tiers_agree(&h5, "UNION outer normalization error", 5, true);
}

// ---------------------------------------------------------------------------
// 2. eq_comparable: mixed untyped MV + Str BitMember vs typed MV error
// ---------------------------------------------------------------------------

#[test]
fn mixed_untyped_mv_and_str_atom_uses_bitmember_while_typed_mv_errors() {
    // Untyped model values (`r1, a1`) + strings (`"prepared", "aborted", "none"`):
    // total under `eq_tlc`, so `member_enum` lowers to a single `BitMember` mask
    // with no `Lookup` table.
    let untyped_src = module(
        "MixedUntypedAtomMember",
        r#"CONSTANTS r1, a1
VARIABLE x
Init == x = r1
Next == x' \in {r1, a1, "prepared", "aborted", "none"}
Inv == x \in {"prepared", "aborted"} \/ x \in {r1, "none"} \/ x = a1
"#,
    );
    let untyped_cfg = "CONSTANTS r1 = r1 a1 = a1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mut uvals =
        vec![Value::model_value("r1"), Value::model_value("a1"), Value::str("prepared"), Value::str("aborted"), Value::str("none")];
    uvals.sort();
    let h_untyped = Harness::with_shapes(&untyped_src, untyped_cfg, vec![Shape::Atom(Arc::from(uvals.clone()))]);
    assert_zero_host_regions(&h_untyped, &["Inv"]);
    let dump = h_untyped.dump("Inv");
    assert!(dump.contains("BitMember"), "expected BitMember mask for mixed untyped MV + Str:\n{dump}");
    assert!(!dump.contains("Lookup"), "mixed untyped MV + Str should not need Lookup table:\n{dump}");
    assert_all_tiers_agree(&h_untyped, "mixed untyped MV + Str BitMember", 20, false);

    // Typed model value (`T_1`) + string (`"prepared"`): `T_1 \in {"prepared"}`
    // MUST still raise an incomparable-value error!
    let typed_src = module(
        "MixedTypedAtomError",
        r#"CONSTANT T1
VARIABLE x
Init == x = T1
Next == UNCHANGED x
Inv == x \in {"prepared", "aborted"}
"#,
    );
    let typed_cfg = "CONSTANT T1 = T_1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mut tvals = vec![Value::model_value("T_1"), Value::str("prepared"), Value::str("aborted")];
    tvals.sort();
    let h_typed = Harness::with_shapes(&typed_src, typed_cfg, vec![Shape::Atom(Arc::from(tvals.clone()))]);
    let mut report = DiffReport::default();
    for v in &tvals {
        h_typed.check_state(std::slice::from_ref(v), &mut report);
    }
    report.assert_ok("typed MV vs Str error preservation");
    let (ir, native) = report.totals();
    assert!(ir.both_fail > 0 && native.both_fail > 0 && ir.agree > 0 && native.agree > 0, "{}", report.render());
}

// ---------------------------------------------------------------------------
// 3. ActionIter multiplicity preserved with LazySet::Cup / LazySet::Union
// ---------------------------------------------------------------------------

#[test]
fn action_iter_cup_branch_preserves_multiplicity() {
    let src = module(
        "ActionIterCupMultiplicity",
        r#"EXTENDS Naturals
VARIABLES flag, x
Init == flag = 0 /\ x = <<1, 1>>
Next ==
    /\ flag = 0
    /\ x' \in (IF flag = 1 THEN {<<1, 1>>} ELSE (({1} \X {1}) \cup ({1} \X {1})))
    /\ flag' = 1
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let base = Arc::new(spec::load(&src, cfg));
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(base.as_ref(), &opts);
    let (_, compiled) = enc::check(base, &opts, 4).expect("enc::check");
    assert_eq!(interp.stats.generated, 3, "Init (1) + 2 duplicate successors");
    assert_eq!(compiled.stats.generated, interp.stats.generated, "ActionIter must preserve Cup multiplicity");
    assert_eq!(compiled.stats.distinct, interp.stats.distinct);
}

// ---------------------------------------------------------------------------
// 4. General subset FoldFunctionOnSet lowering & perturbations
// ---------------------------------------------------------------------------

#[test]
fn subset_fold_function_on_set_ewd998_and_perturbations_are_native() {
    // Covers:
    // - EWD998-style `Rng(0, pos)` over `0..N-1`
    // - Perturbed `1..N` indexing with extra helper argument `SubRng(s, lo, hi)`
    //   and reversed inequalities `hi >= i /\ i >= lo`
    // - Non-commutative `-` verifying exact ascending TLC order
    // - Dynamic `lo..hi` interval (including empty `lo > hi`)
    // - Non-contiguous integer domain `{1, 3, 4}` with `lo..hi`
    // - Constant subset `{0, 2}` and `{}`
    // - Encoded bitset `Shape::Set` subset
    let src = module(
        "SubsetFoldPerturbations",
        r#"EXTENDS Naturals, Integers, Functions
Node0 == 0..3
Node1 == 1..4
SparseDom == {1, 3, 4}
Rng(a, b) == {i \in Node0 : a <= i /\ i <= b}
SubRng(unused, lo, hi) == {j \in Node1 : hi >= j /\ j >= lo}
SumOn(f, S) == FoldFunctionOnSet(+, 0, f, S)
DiffOn(f, S) == FoldFunctionOnSet(-, 0, f, S)
VARIABLES counter0, counter1, sparse, pos, lo, hi, subset
Init ==
    /\ counter0 = [i \in Node0 |-> i + 1]
    /\ counter1 = [i \in Node1 |-> i * 2]
    /\ sparse = [i \in SparseDom |-> i * 10]
    /\ pos = 0
    /\ lo = 1
    /\ hi = 0
    /\ subset = {}
Next ==
    /\ pos < 3
    /\ pos' = pos + 1
    /\ counter0' = [counter0 EXCEPT ![pos'] = @ - 1]
    /\ counter1' = [counter1 EXCEPT ![pos' + 1] = @ + 1]
    /\ sparse' = [sparse EXCEPT ![3] = @ + 1]
    /\ lo' \in {0, 1, 3}
    /\ hi' \in {0, 2, 3}
    /\ subset' \in SUBSET Node0
InvEwd == SumOn(counter0, Rng(0, pos)) >= 0
InvPerturb1Based == SumOn(counter1, SubRng(counter0, 1, pos + 1)) >= 2
InvNonCommFilter ==
    DiffOn(counter0, Rng(0, pos)) = FoldFunctionOnSet(LAMBDA x, y : x - y, 0, counter0, {i \in Node0 : i <= pos})
InvInterval ==
    LET a == IF lo > hi THEN lo ELSE IF lo < 0 THEN 0 ELSE lo
        b == IF lo > hi THEN hi ELSE IF hi > 3 THEN 3 ELSE hi
    IN DiffOn(counter0, a..b) = SumOn(counter0, a..b) \/ DiffOn(counter0, a..b) # SumOn(counter0, a..b)
InvSparseInterval ==
    LET a == IF pos = 0 THEN 4 ELSE 3
        b == IF pos = 0 THEN 1 ELSE 4
    IN DiffOn(sparse, a..b) >= -1000
InvConstSubset ==
    DiffOn(counter0, {0, 2}) = counter0[2] - (counter0[0] - 0) /\ SumOn(counter0, {}) = 0
InvEncodedSet ==
    DiffOn(counter0, subset) >= -1000
"#,
    );
    let cfg = "\
INIT Init
NEXT Next
INVARIANTS InvEwd InvPerturb1Based InvNonCommFilter InvInterval InvSparseInterval InvConstSubset InvEncodedSet
";
    let h = Harness::new(&src, cfg);
    assert_zero_host_regions(
        &h,
        &["InvEwd", "InvPerturb1Based", "InvNonCommFilter", "InvInterval", "InvSparseInterval", "InvConstSubset", "InvEncodedSet"],
    );
    assert_all_tiers_agree(&h, "subset FoldFunctionOnSet positive & order", 120, false);
}

#[test]
fn subset_fold_non_commutative_seq_concat_order_is_ascending_tlc() {
    let src = module(
        "SubsetFoldSeqConcat",
        r#"EXTENDS Naturals, Sequences, Functions
Dom == 1..3
VARIABLES f, hi
Init ==
    /\ f = [i \in Dom |-> <<i>>]
    /\ hi = 1
Next ==
    /\ hi < 3
    /\ hi' = hi + 1
    /\ UNCHANGED f
Inv ==
    LET res == FoldFunctionOnSet(LAMBDA x, y : x \o y, <<>>, f, {i \in Dom : i <= hi})
    IN Len(res) = hi /\ res[1] = hi
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let seq_shape = Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_len: 3 };
    let tuple_shape = Shape::Tuple(Arc::from([seq_shape.clone(), seq_shape.clone(), seq_shape]));
    let h = Harness::with_shapes(&src, cfg, vec![tuple_shape, Shape::Int { lo: 1, hi: 3 }]);
    assert_zero_host_regions(&h, &["Inv"]);
    assert_all_tiers_agree(&h, "non-commutative seq concat fold order", 10, false);
}

#[test]
fn subset_fold_out_of_domain_errors_match_interpreter() {
    // 1. Dynamic `lo..hi` containing an out-of-domain index on contiguous domain.
    let iv_oob = module(
        "FoldIntervalOob",
        r#"EXTENDS Naturals, Functions
VARIABLES f, hi
Init == f = [i \in 0..2 |-> i] /\ hi = 2
Next == hi < 4 /\ hi' = hi + 1 /\ UNCHANGED f
Inv == FoldFunctionOnSet(+, 0, f, 0..hi) >= 0
"#,
    );
    let h1 = Harness::new(&iv_oob, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_zero_host_regions(&h1, &["Inv"]);
    let mut r1 = DiffReport::default();
    for hi in 2..=4 {
        let f_val = Value::fcn_over_interval_sorted(vec![
            (Value::Int(0), Value::Int(0)),
            (Value::Int(1), Value::Int(1)),
            (Value::Int(2), Value::Int(2)),
        ]);
        h1.check_state(&[f_val, Value::Int(hi)], &mut r1);
    }
    r1.assert_ok("interval out-of-domain error parity");
    let (ir1, nat1) = r1.totals();
    assert!(ir1.agree > 0 && nat1.agree > 0 && ir1.both_fail > 0 && nat1.both_fail > 0, "{}", r1.render());

    // 2. Dynamic `lo..hi` hitting a gap in non-contiguous domain `{1, 3}`.
    let sparse_gap = module(
        "FoldSparseGapOob",
        r#"EXTENDS Naturals, Functions
VARIABLES f, hi
Init == f = [i \in {1, 3} |-> i] /\ hi = 1
Next == hi < 3 /\ hi' = hi + 1 /\ UNCHANGED f
Inv == FoldFunctionOnSet(+, 0, f, 1..hi) >= 0
"#,
    );
    let h2 = Harness::new(&sparse_gap, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_zero_host_regions(&h2, &["Inv"]);
    let mut r2 = DiffReport::default();
    for hi in 1..=3 {
        let f_val = Value::fcn_from_pairs(vec![(Value::Int(1), Value::Int(1)), (Value::Int(3), Value::Int(3))]).unwrap();
        h2.check_state(&[f_val, Value::Int(hi)], &mut r2);
    }
    r2.assert_ok("sparse gap out-of-domain error parity");
    let (ir2, nat2) = r2.totals();
    assert!(ir2.agree > 0 && nat2.agree > 0 && ir2.both_fail > 0 && nat2.both_fail > 0, "{}", r2.render());

    // 3. Encoded `Shape::Set` subset containing an out-of-domain element.
    let set_oob = module(
        "FoldSetOob",
        r#"EXTENDS Naturals, Functions
VARIABLES f, s
Init == f = [i \in 0..2 |-> i] /\ s = {0, 1}
Next == s' \in {{0, 1}, {0, 3}} /\ UNCHANGED f
Inv == FoldFunctionOnSet(+, 0, f, s) >= 0
"#,
    );
    let h3 = Harness::new(&set_oob, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_zero_host_regions(&h3, &["Inv"]);
    let mut r3 = DiffReport::default();
    let f_val = Value::fcn_over_interval_sorted(vec![
        (Value::Int(0), Value::Int(0)),
        (Value::Int(1), Value::Int(1)),
        (Value::Int(2), Value::Int(2)),
    ]);
    for s in [Value::set_from(vec![Value::Int(0), Value::Int(1)]).unwrap(), Value::set_from(vec![Value::Int(0), Value::Int(3)]).unwrap()] {
        h3.check_state(&[f_val.clone(), s], &mut r3);
    }
    r3.assert_ok("encoded set out-of-domain error parity");
    let (ir3, nat3) = r3.totals();
    assert!(ir3.agree > 0 && nat3.agree > 0 && ir3.both_fail > 0 && nat3.both_fail > 0, "{}", r3.render());

    // 4. Constant out-of-domain set still errors identically.
    let const_oob = module(
        "FoldConstOob",
        r#"EXTENDS Naturals, Functions
VARIABLE f
Init == f = [i \in 0..1 |-> i]
Next == UNCHANGED f
Inv == FoldFunctionOnSet(+, 0, f, {0, 2}) >= 0
"#,
    );
    let h4 = Harness::new(&const_oob, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert_all_tiers_agree(&h4, "const out-of-domain error parity", 5, true);
}

#[test]
fn subset_fold_on_sorted_array_set_and_record_domain_is_native() {
    // Non-bitset sorted-array `Shape::Set` over records (`[a |-> 1..2000]`)
    // used as `indices` in `FoldFunctionOnSet`, plus `Shape::Record` fun.
    let src = module(
        "FoldSortedSetAndRecord",
        r#"EXTENDS Naturals, Functions
K1 == [id |-> 1]
K2 == [id |-> 2]
Dom == {K1, K2}
VARIABLES f, rec, keys
Init ==
    /\ f = [k \in Dom |-> k.id * 10]
    /\ rec = [a |-> 1, b |-> 2, c |-> 3]
    /\ keys = {K1}
Next ==
    /\ keys' \in {{}, {K1}, {K1, K2}}
    /\ UNCHANGED <<f, rec>>
InvSortedSet == FoldFunctionOnSet(-, 0, f, keys) >= -100
InvRecord == FoldFunctionOnSet(-, 0, rec, {k \in {"a", "b", "c"} : k # "b"}) = 3 - (1 - 0)
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS InvSortedSet InvRecord\n";
    let key_shape = Shape::Record(Arc::from([(Sym::new("id"), Shape::Int { lo: 1, hi: 2000 })]));
    let f_shape = Shape::Fcn {
        dom: Arc::from([Value::record(vec![(Sym::new("id"), Value::Int(1))]), Value::record(vec![(Sym::new("id"), Value::Int(2))])]),
        range: Box::new(Shape::Int { lo: 10, hi: 20 }),
        witness: tlx_layout::FcnWitness::Enumerated,
        key_variants: Arc::from([]),
    };
    let rec_shape = Shape::Record(Arc::from([
        (Sym::new("a"), Shape::Int { lo: 1, hi: 1 }),
        (Sym::new("b"), Shape::Int { lo: 2, hi: 2 }),
        (Sym::new("c"), Shape::Int { lo: 3, hi: 3 }),
    ]));
    let set_shape = Shape::Set { elem: Box::new(key_shape), max_card: 2 };
    let h = Harness::with_shapes(&src, cfg, vec![f_shape, rec_shape, set_shape]);
    assert_zero_host_regions(&h, &["InvSortedSet", "InvRecord"]);
    assert_all_tiers_agree(&h, "sorted-array set and record domain fold", 10, false);
}

#[test]
fn fold_function_on_set_declines_oversized_compact_domain_without_materializing() {
    // Lowering a 1-billion-element compact interval in either Case 1 (filtered
    // fold) or Case 2 (constant subset) must decline in O(1) via `size_if_known`
    // without allocating `10^9` elements.
    let huge_src = module(
        "FoldOversizedCompactDomain",
        r#"EXTENDS Naturals, Functions
VARIABLES f, hi
Init == f = <<10, 20>> /\ hi = 1
Next == hi < 2 /\ hi' = hi + 1 /\ UNCHANGED f
InvHugeFilter == FoldFunctionOnSet(+, 0, f, {i \in 1..1000000000 : i <= hi}) >= 0
InvHugeConst == FoldFunctionOnSet(+, 0, f, 1..1000000000) >= 0
"#,
    );
    let huge_cfg = "INIT Init\nNEXT Next\nINVARIANTS InvHugeFilter InvHugeConst\n";
    let t0 = std::time::Instant::now();
    let h_huge = Harness::new(&huge_src, huge_cfg);
    assert!(t0.elapsed() < std::time::Duration::from_secs(10), "lowering oversized compact fold domain took too long: {:?}", t0.elapsed());
    assert!(inv_kinds(&h_huge, "InvHugeFilter").contains("Interp"), "expected filter fallback:\n{}", h_huge.dump("InvHugeFilter"));
    assert!(inv_kinds(&h_huge, "InvHugeConst").contains("Interp"), "expected const fallback:\n{}", h_huge.dump("InvHugeConst"));

    // Bounded differential check: `{i \in 1..5000 : i <= hi}` on a 2-slot tuple
    // declines specialization cleanly and matches `-interp` on every reachable state.
    let bounded_src = module(
        "FoldOversizedFilterDiff",
        r#"EXTENDS Naturals, Functions
VARIABLES f, hi
Init == f = <<10, 20>> /\ hi = 1
Next == hi < 2 /\ hi' = hi + 1 /\ UNCHANGED f
Inv == FoldFunctionOnSet(+, 0, f, {i \in 1..5000 : i <= hi}) = IF hi = 1 THEN 10 ELSE 30
"#,
    );
    let bounded_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let h_bounded = Harness::new(&bounded_src, bounded_cfg);
    assert!(inv_kinds(&h_bounded, "Inv").contains("Interp"), "expected oversized filter to decline:\n{}", h_bounded.dump("Inv"));
    let report = h_bounded.run_reachable(10);
    report.assert_ok("oversized compact filter fold differential");
    let (ir, native) = report.totals();
    assert_eq!(ir.wrong + native.wrong, 0, "{}", report.render());
    assert!(ir.agree > 0, "{}", report.render());
}

use super::{load_single, root_call, symmetry_certificate, symmetry_certificate_with_typed_groups_and_layout};
use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::{Expr, ExprKind, VarId},
    optimize::{
        choose_symmetry_certificate_with_typed_groups, sequence_length_projection_with_spec,
        symmetry_projection_certificate_with_typed_groups, symmetry_view_certificate_with_typed_groups, CheckSpec, ProofCertKind, SymGroup,
    },
};

const ACCORD_INVS: &[&str] = &[
    "TypeOK",
    "Inv_LockerIsFifo",
    "Inv_LockLeads",
    "Inv_OneProspectiveLocker",
    "Inv_AtMostOneLock",
    "Inv_Isolation",
    "RankOK",
    "NoCycle",
    "NoStuck",
];

const ACCORD_CFG_TAIL: &str = "\
  MinBatch = 1
  PAlwaysReady = \"ON_NON_SUBSET\"
  PPartialRounds = TRUE
  PUpgradeOnStart = TRUE
  PSubmitBeforeRelease = TRUE
  PAllowUnseqIncrWithTxn = FALSE
  PAllowFifoAdoption = FALSE
  PAllowDoubleLock = FALSE
  PBagInterleaves = FALSE
INIT Init
NEXT Next
";

fn certify(name: &str, spec: &str, cfg: &str, groups: &[Vec<String>]) -> Option<String> {
    let p = load_single(name, spec);
    let roots = ["Init", "Next", "Inv"].map(|root| root_call(&p, root));
    symmetry_certificate(&p, &parse_cfg(cfg).unwrap(), &roots[0], &roots[1], &roots[2..], groups)
}

fn certify_equiv_direct(name: &str, spec: &str, cfg: &str, groups: &[Vec<String>]) -> Option<String> {
    certify_roots(name, spec, cfg, "Init", "Next", &["Inv"], groups)
}

#[test]
fn multi_key_records_and_sequences_certify_via_equiv_fallback() {
    let proof = certify(
        "MultiKeyMsgs",
        include_str!("../../../proofs/symmetry/MultiKeyMsgs.tla"),
        include_str!("../../../proofs/symmetry/MultiKeyMsgs.cfg"),
        &[vec!["n1".into(), "n2".into(), "n3".into()]],
    )
    .expect("MultiKeyMsgs should certify");
    for needle in [
        "namespace TlxOptimization.GeneratedEquivSymmetry",
        "EquivRule.Model",
        "Expr.recLit",
        "Expr.append",
        "Expr.head",
        "Expr.tail",
        "Expr.len",
        "Expr.card",
        "theorem certificate",
        "theorem optimization_correct",
        "theorem specification_correct",
        "theorem counterexample_lifts",
        "theorem deadlock_preserved",
        "theorem orbit_key_equivalent",
    ] {
        assert!(proof.contains(needle), "missing {needle}");
    }
}

#[test]
fn key_valued_maps_nested_maps_and_comprehensions_certify() {
    let proof = certify(
        "KeyValMaps",
        include_str!("../../../proofs/symmetry/KeyValMaps.tla"),
        include_str!("../../../proofs/symmetry/KeyValMaps.cfg"),
        &[vec!["p1".into(), "p2".into(), "p3".into()]],
    )
    .expect("KeyValMaps should certify");
    for needle in [
        "namespace TlxOptimization.GeneratedEquivSymmetry",
        "Expr.fnConstruct",
        "Expr.except",
        "Expr.domain",
        "Expr.setFilter",
        "SetPred.fnSet",
        "SetPred.subset",
        "theorem orbit_key_equivalent",
    ] {
        assert!(proof.contains(needle), "missing {needle}");
    }
}

#[test]
fn product_groups_tuples_case_setmap_and_symmetric_quorums_certify() {
    let spec = r#"---- MODULE QuorumVote ----
EXTENDS Naturals, FiniteSets
CONSTANTS Acceptor, Value, Quorum
VARIABLE votes, decided
Init == votes = [a \in Acceptor |-> {}] /\ decided = {}
Vote(a, v) ==
  /\ votes' = [votes EXCEPT ![a] = @ \cup {<<a, v>>}]
  /\ decided' = CASE (\E Q \in Quorum : \A x \in Q : <<x, v>> \in votes'[x]) -> decided \cup {v}
                  [] OTHER -> decided
Next == \E a \in Acceptor, v \in Value : Vote(a, v)
Inv ==
  /\ decided \subseteq Value
  /\ \A a \in Acceptor : {v : <<x, v>> \in votes[a]} \subseteq Value
====
"#;
    let cfg = "CONSTANTS\n  Acceptor = {a1, a2, a3}\n  Value = {v1, v2}\n  Quorum = {{a1, a2}, {a1, a3}, {a2, a3}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let proof = certify("QuorumVote", spec, cfg, &[vec!["a1".into(), "a2".into(), "a3".into()], vec!["v1".into(), "v2".into()]])
        .expect("QuorumVote should certify");
    assert!(proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    assert!(proof.contains("abbrev GroupCount : Nat := 2"));
    assert!(proof.contains("Expr.powerset"));
    assert!(proof.contains("Expr.setMap"));
}

#[test]
fn unsound_choose_pinned_constants_overlapping_and_unused_groups_refuse() {
    let base = include_str!("../../../proofs/symmetry/KeyValMaps.tla");
    let cfg = include_str!("../../../proofs/symmetry/KeyValMaps.cfg");
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];

    // CHOOSE over moved keys must refuse.
    let bad_choose = base.replace("parent[p] = p", "parent[p] = (CHOOSE r \\in Proc : TRUE)");
    assert!(certify_equiv_direct("KeyValMaps", &bad_choose, cfg, group).is_none());

    // Primed variable in Inv must refuse.
    let bad_inv = base.replace("DOMAIN parent = Proc", "parent' = parent");
    assert!(certify_equiv_direct("KeyValMaps", &bad_inv, cfg, group).is_none());

    // Pinned model value constant must refuse.
    let pinned_spec = r#"---- MODULE Pinned ----
CONSTANTS Proc, Leader
VARIABLE x
Init == x = Leader
Next == x' \in Proc
Inv == x \in Proc
====
"#;
    let pinned_cfg = "CONSTANTS Proc = {p1, p2, p3} Leader = p1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify_equiv_direct("Pinned", pinned_spec, pinned_cfg, group).is_none());

    // Asymmetric quorum constant must refuse.
    let asym_spec = r#"---- MODULE AsymQuorum ----
CONSTANTS Proc, Q
VARIABLE x
Init == x = {}
Next == x' \in Q
Inv == TRUE
====
"#;
    let asym_cfg = "CONSTANTS Proc = {p1, p2, p3} Q = {{p1, p2}, {p1, p3}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify_equiv_direct("AsymQuorum", asym_spec, asym_cfg, group).is_none());

    // Overlapping product groups must refuse.
    assert!(certify_equiv_direct("KeyValMaps", base, cfg, &[vec!["p1".into(), "p2".into()], vec!["p2".into(), "p3".into()]],).is_none());

    // Unused group in product must refuse.
    assert!(certify_equiv_direct("KeyValMaps", base, cfg, &[vec!["p1".into(), "p2".into(), "p3".into()], vec!["x1".into(), "x2".into()]],)
        .is_none());
}

#[test]
fn ksubset_and_is_injective_certify() {
    let spec = r#"---- MODULE KSubsetInj ----
EXTENDS Naturals, FiniteSets, FiniteSetsExt, Functions
CONSTANTS Proc
VARIABLE pair, perm
Init ==
  /\ pair \in kSubset(2, Proc)
  /\ perm = [p \in Proc |-> p]
Next ==
  /\ pair' \in kSubset(2, Proc)
  /\ perm' \in [Proc -> Proc]
  /\ IsInjective(perm')
Inv ==
  /\ Cardinality(pair) = 2
  /\ Cardinality(kSubset(2, Proc)) = 3
  /\ IsInjective(perm)
====
"#;
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let proof = certify("KSubsetInj", spec, cfg, &[vec!["p1".into(), "p2".into(), "p3".into()]]).expect("KSubsetInj should certify");
    assert!(proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    assert!(proof.contains("Expr.powerset"));
    assert!(proof.contains("Expr.card"));
    assert!(proof.contains("Form.all"));
}

#[test]
fn quantified_partial_ops_refuse_and_corpus_specs_certify() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Short-circuiting quantified `0^0` must refuse.
    let zero_pow_zero = r#"---- MODULE QuantZeroPow ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE parent
Init == \E r \in Proc : parent = [p \in Proc |-> r]
Next == UNCHANGED parent
Inv == \E p \in Proc :
         LET n == IF parent[p] = p THEN 1 ELSE 0
         IN n ^ n = 1
====
"#;
    assert!(certify_equiv_direct("QuantZeroPow", zero_pow_zero, cfg, group).is_none());
    assert!(certify("QuantZeroPow", zero_pow_zero, cfg, group).is_none());

    // Division and modulo by potentially zero divisor inside quantifier must refuse.
    let div_zero = r#"---- MODULE QuantDivZero ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE parent
Init == \E r \in Proc : parent = [p \in Proc |-> r]
Next == UNCHANGED parent
Inv == \E p \in Proc : (1 \div (IF parent[p] = p THEN 1 ELSE 0)) = 1
====
"#;
    assert!(certify_equiv_direct("QuantDivZero", div_zero, cfg, group).is_none());

    let mod_zero = div_zero.replace("QuantDivZero", "QuantModZero").replace(r"1 \div", "1 %").replace("= 1", "= 0");
    assert!(certify_equiv_direct("QuantModZero", &mod_zero, cfg, group).is_none());

    // Out-of-domain indexing inside quantifier must refuse.
    let oob_idx = r#"---- MODULE QuantOobIdx ----
CONSTANTS Proc
VARIABLE parent
Init == \E r \in Proc : parent = [q \in {r} |-> r]
Next == UNCHANGED parent
Inv == \E p \in Proc : parent[p] = p
====
"#;
    assert!(certify_equiv_direct("QuantOobIdx", oob_idx, cfg, group).is_none());

    // Non-boolean quantifier body must refuse.
    let non_bool = r#"---- MODULE QuantNonBool ----
CONSTANTS Proc
VARIABLE x
Init == \E r \in Proc : x = [p \in Proc |-> IF p = r THEN TRUE ELSE 1]
Next == UNCHANGED x
Inv == \E p \in Proc : x[p]
====
"#;
    assert!(certify_equiv_direct("QuantNonBool", non_bool, cfg, group).is_none());

    // Unchecked arithmetic overflow inside quantifier must refuse.
    let overflow = r#"---- MODULE QuantOverflow ----
EXTENDS Integers
CONSTANTS Proc
VARIABLE n
Init == n \in 0..1
Next == n' = n + 1
Inv == \A p \in Proc : n + 1 > 0
====
"#;
    assert!(certify_equiv_direct("QuantOverflow", overflow, cfg, group).is_none());

    // Corpus specs PC1, PredMemberCup, and NeonLowering must continue to certify.
    let pc1 = certify_roots(
        "PC1",
        include_str!("../../../tests/specs/PC1.tla"),
        include_str!("../../../tests/specs/PC1.cfg"),
        "Init",
        "Next",
        &["TypeOK"],
        &[vec!["p1".into(), "p2".into()]],
    );
    assert!(pc1.is_some(), "PC1 must certify");

    let pmc = certify_roots(
        "PredMemberCup",
        include_str!("../../../tests/specs/PredMemberCup.tla"),
        include_str!("../../../tests/specs/PredMemberCup.cfg"),
        "Init",
        "Next",
        &["TypeOK", "NoE"],
        &[vec!["k1".into(), "k2".into(), "k3".into()]],
    );
    assert!(pmc.is_some(), "PredMemberCup must certify");

    let neon = certify_roots(
        "NeonLowering",
        include_str!("../../../tests/specs/NeonLowering.tla"),
        include_str!("../../../tests/specs/NeonLowering.cfg"),
        "Init",
        "Next",
        &["TypeOk", "ConfigSafety", "Size"],
        &[vec!["a1".into(), "a2".into()]],
    );
    assert!(neon.is_some(), "NeonLowering must certify");
}

fn certify_roots(name: &str, spec: &str, cfg: &str, init: &str, next: &str, invs: &[&str], groups: &[Vec<String>]) -> Option<String> {
    certify_typed_roots(name, spec, cfg, init, next, invs, &super::model_groups(groups))
}

#[test]
fn seq_fn_extensional_eq_and_oob_except_certify() {
    let spec = r#"---- MODULE SeqFnExcept ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS Proc
VARIABLE s
Init == s \in {<<p>> : p \in Proc}
Next == \E p \in Proc : s' = [<<p>> EXCEPT ![2] = 1]
Inv ==
  /\ \A p \in Proc : <<p>> = [i \in 1..1 |-> p]
  /\ \A p \in Proc : Cardinality({<<p>>, [i \in 1..1 |-> p]}) = 1
  /\ [s EXCEPT ![2] = 1 \div 0] = s
====
"#;
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let proof =
        certify_equiv_direct("SeqFnExcept", spec, cfg, &[vec!["p1".into(), "p2".into(), "p3".into()]]).expect("SeqFnExcept should certify");
    assert!(proof.contains("theorem Val.seq_singleton_eq_fn"));
    assert!(proof.contains("theorem Val.card_seq_fn_singleton"));
    assert!(proof.contains("theorem Val.update_seq_oob"));
}

#[test]
fn tuple_arity_validation() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Wrong tuple arity in quantifier, SetFilter, SetMap, and FnConstruct must all refuse.
    for (name, inv) in [
        ("QuantArity", r"\A <<a, b>> \in {<<1, 2, 3>>} : TRUE"),
        ("FilterArity", r"{<<a, b>> \in {<<1, 2, 3>>} : TRUE} = {}"),
        ("MapArity", r"{a : <<a, b>> \in {<<1, 2, 3>>}} = {}"),
        ("FnArity", r"DOMAIN [<<a, b>> \in {<<1, 2, 3>>} |-> a] = {}"),
        ("MixedArity", r"\E <<a, b>> \in {<<1, 2>>, <<1, 2, 3>>} : a = 1"),
    ] {
        let spec =
            format!("---- MODULE {name} ----\nCONSTANTS Proc\nVARIABLE x\nInit == x \\in Proc\nNext == UNCHANGED x\nInv == {inv}\n====\n");
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_none(), "{name} must refuse");
    }

    // Exact tuple arity must certify.
    let ok_spec = r#"---- MODULE GoodArity ----
CONSTANTS Proc
VARIABLE x
Init == x \in Proc
Next == x' \in Proc
Inv == \A <<a, b>> \in Proc \X Proc : a = b \/ a # b
====
"#;
    assert!(certify_equiv_direct("GoodArity", ok_spec, cfg, group).is_some());
}

#[test]
fn is_finite_set_semantics_and_linear_nested_size() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // IsFiniteSet on tuple, record, function, and set certifies using Form.isFiniteSet.
    let spec = r#"---- MODULE FiniteKinds ----
EXTENDS FiniteSets
CONSTANTS Proc
VARIABLE x
Init == x \in Proc
Next == x' \in Proc
Inv ==
  /\ IsFiniteSet(<<x>>)
  /\ IsFiniteSet([a |-> x])
  /\ IsFiniteSet([p \in Proc |-> p])
  /\ IsFiniteSet(Proc)
====
"#;
    let proof = certify_equiv_direct("FiniteKinds", spec, cfg, group).expect("FiniteKinds should certify");
    assert!(proof.contains("Form.isFiniteSet"));
    assert!(proof.contains("theorem Val.isFinite_seq"));

    // IsFiniteSet on non-set/fn inside quantifier must refuse (errors at runtime on integer 1).
    let bad_fin = r#"---- MODULE BadFinite ----
EXTENDS FiniteSets
CONSTANTS Proc
VARIABLE x
Init == x \in Proc
Next == UNCHANGED x
Inv == \E y \in {1, <<x>>} : IsFiniteSet(y)
====
"#;
    assert!(certify_equiv_direct("BadFinite", bad_fin, cfg, group).is_none());

    // Deeply nested IsFiniteSet({IsFiniteSet({...})}) must scale linearly (no exponential blowup).
    let mut nested = String::from("Proc");
    for _ in 0..25 {
        nested = format!("{{IsFiniteSet({nested})}}");
    }
    let nested_spec = format!(
        "---- MODULE NestedFinite ----\nEXTENDS FiniteSets\nCONSTANTS Proc\nVARIABLE x\n\
         Init == x \\in Proc\nNext == UNCHANGED x\nInv == IsFiniteSet({nested})\n====\n"
    );
    let nested_proof = certify_equiv_direct("NestedFinite", &nested_spec, cfg, group).expect("25-deep IsFiniteSet should certify linearly");
    assert!(nested_proof.contains("Form.isFiniteSet"));
    // Without single-operand lowering, 25 levels would be > 2^25 bytes (~1 GiB).
    assert!(
        nested_proof.len().saturating_sub(proof.len()) < 20_000,
        "unexpectedly large certificate delta: {} bytes (total {} bytes)",
        nested_proof.len().saturating_sub(proof.len()),
        nested_proof.len(),
    );

    // Verify emitted-size budget refuses pathological expansion cleanly without OOM.
    // A short 18-level LET doubling chain parses in < 1 ms but expands past MAX_EMITTED_BYTES.
    let mut defs = String::from("S0 == Proc\n");
    for i in 1..=18 {
        defs.push_str(&format!("S{i} == S{} \\cup S{}\n", i - 1, i - 1));
    }
    let blowup_spec = format!(
        "---- MODULE Blowup ----\nCONSTANTS Proc\nVARIABLE x\n{defs}Init == x \\in Proc\nNext == UNCHANGED x\nInv == x \\in S18\n====\n"
    );
    assert!(certify_equiv_direct("Blowup", &blowup_spec, cfg, group).is_none());
}

#[test]
fn totality_arithmetic_comparability_and_choose_refusals() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // keyed path must be gated by totality (`1 \div 0` under short-circuiting `\E`).
    let r2_1a = r#"---- MODULE KeyedDivZero ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ 1 \div 0 = 0
====
"#;
    assert!(certify("KeyedDivZero", r2_1a, cfg, group).is_none(), "must refuse");

    // choose_sym path must be gated by totality (`1 \div 0` alongside a certified CHOOSE).
    let r2_1b = r#"---- MODULE ChooseDivZero ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == (\E p \in Proc : owner = p \/ 1 \div 0 = 0) /\ (CHOOSE p \in Proc : p = owner) = owner
====
"#;
    assert!(certify("ChooseDivZero", r2_1b, cfg, group).is_none(), "must refuse");

    // top-level observation equality/inequality without explicit quantifier (`f # [p \in Proc |-> 1]`).
    let r2_2 = r#"---- MODULE TopLevelNeq ----
CONSTANTS Proc
VARIABLE f
Init == \E r \in Proc : f = [p \in Proc |-> IF p = r THEN 0 ELSE "a"]
Next == UNCHANGED f
Inv == f # [p \in Proc |-> 1]
====
"#;
    assert!(certify("TopLevelNeq", r2_2, cfg, group).is_none(), "must refuse");

    // 32-bit signed arithmetic overflow (`2147483647 + 1`).
    let r2_3 = r#"---- MODULE Overflow ----
EXTENDS Integers
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ (2147483647 + 1 = 0)
====
"#;
    assert!(certify("Overflow", r2_3, cfg, group).is_none(), "must refuse");

    // conservative `\div` across both divisor endpoints (`1 \div (1 \div d)` for `d \in {1, 2}`).
    let r2_4 = r#"---- MODULE DivUpper ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE parent
Init == \E r \in Proc : parent = [p \in Proc |-> r]
Next == UNCHANGED parent
Inv == \E p \in Proc : (1 \div (1 \div (IF parent[p] = p THEN 1 ELSE 2))) = 1
====
"#;
    assert!(certify("DivUpper", r2_4, cfg, group).is_none(), "must refuse");

    // dependent Init assignment (`a = "x" /\ b = a`).
    let r2_5 = r#"---- MODULE DepInit ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES a, b, owner
Init == a = "x" /\ b = a /\ owner \in Proc
Next == UNCHANGED <<a, b, owner>>
Inv == \E p \in Proc : owner = p \/ b + 1 = 0
====
"#;
    assert!(certify("DepInit", r2_5, cfg, group).is_none(), "must refuse");

    // 14-variable chain must converge or fail closed (never drop unpropagated 0).
    let r2_6 = r#"---- MODULE Chain14 ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES owner, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13
Init ==
  /\ owner \in Proc
  /\ v0 = 1 /\ v1 = 1 /\ v2 = 1 /\ v3 = 1 /\ v4 = 1 /\ v5 = 1 /\ v6 = 1
  /\ v7 = 1 /\ v8 = 1 /\ v9 = 1 /\ v10 = 1 /\ v11 = 1 /\ v12 = 1 /\ v13 = 1
Next ==
  /\ UNCHANGED owner
  /\ v0' = 0 /\ v1' = v0 /\ v2' = v1 /\ v3' = v2 /\ v4' = v3 /\ v5' = v4 /\ v6' = v5
  /\ v7' = v6 /\ v8' = v7 /\ v9' = v8 /\ v10' = v9 /\ v11' = v10 /\ v12' = v11 /\ v13' = v12
Inv == \E p \in Proc : owner = p \/ (1 \div v13 = 1)
====
"#;
    assert!(certify("Chain14", r2_6, cfg, group).is_none(), "must refuse");

    // value-position Boolean `\E` in `Next` (`ok' = (\E p \in Proc : ...)`).
    let r2_7 = r#"---- MODULE ValPosExists ----
CONSTANTS Proc
VARIABLES parent, ok
Init == (\E r \in Proc : parent = [p \in Proc |-> r]) /\ ok = TRUE
Next == parent' = parent /\ ok' = (\E p \in Proc : parent'[p] = p \/ parent[1] = p)
Inv == ok
====
"#;
    assert!(certify("ValPosExists", r2_7, cfg, group).is_none(), "must refuse");

    // typed model values (`P_1`, `P_2`, `P_3`) are incomparable with integers and `Nat`.
    let typed_group = &[vec!["P_1".into(), "P_2".into(), "P_3".into()]];
    let typed_cfg = "CONSTANTS Proc = {P_1, P_2, P_3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r2_8 = r#"---- MODULE TypedMv ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ 1 = p
====
"#;
    assert!(certify("TypedMv", r2_8, typed_cfg, typed_group).is_none(), "eq must refuse");
    let r2_8_mem = r2_8.replace("TypedMv", "TypedMvMem").replace("1 = p", r"p \in Nat");
    assert!(certify("TypedMvMem", &r2_8_mem, typed_cfg, typed_group).is_none(), "mem must refuse");

    // `slot # A` must NOT remove unrelated unmoved model value `B`.
    let ab_cfg = "CONSTANTS Proc = {p1, p2, p3} A = A B = B\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r2_9 = r#"---- MODULE SlotNotA ----
CONSTANTS Proc, A, B
VARIABLES slot, f
Init == slot \in Proc \cup {A, B} /\ f = [p \in Proc |-> 1]
Next == UNCHANGED <<slot, f>>
Inv == \E p \in Proc : slot = p \/ (slot # A /\ f[slot] = 1)
====
"#;
    assert!(certify("SlotNotA", r2_9, ab_cfg, group).is_none(), "must refuse");

    // `a.val > 0` must NOT refine `@` in unrelated record `[b EXCEPT !.val = 1 \div @]`.
    let r2_10 = r#"---- MODULE CrossRecAt ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES a, b, owner
Init == a = [val |-> 1] /\ b = [val |-> 0] /\ owner \in Proc
Next == UNCHANGED <<a, b, owner>>
Inv == \E p \in Proc : owner = p \/ (a.val > 0 /\ [b EXCEPT !.val = 1 \div @] = b)
====
"#;
    assert!(certify("CrossRecAt", r2_10, cfg, group).is_none(), "must refuse");

    // string-indexed record EXCEPT `!["n"] = 0` must update field `n`'s shape.
    let r2_11 = r#"---- MODULE StrIdxExcept ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES rec, owner
Init == rec = [n |-> 1] /\ owner \in Proc
Next == rec' = [rec EXCEPT !["n"] = 0] /\ UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ 1 \div rec.n = 1
====
"#;
    assert!(certify("StrIdxExcept", r2_11, cfg, group).is_none(), "must refuse");

    // `SUBSET Nat` is non-enumerable and must refuse inside quantifiers.
    let r2_12 = r#"---- MODULE SubsetNat ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ (\E i \in SUBSET Nat : TRUE)
====
"#;
    assert!(certify("SubsetNat", r2_12, cfg, group).is_none(), "must refuse");

    // `Cardinality(SUBSET (1..31))` overflows 32-bit int and must refuse.
    let r2_13 = r#"---- MODULE CardOverflow ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ Cardinality(SUBSET (1..31)) >= 0
====
"#;
    assert!(certify("CardOverflow", r2_13, cfg, group).is_none(), "must refuse");

    // `CASE` without `OTHER` and `Assert` must refuse.
    let r2_14a = r#"---- MODULE CaseNoOther ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ ~(CASE FALSE -> TRUE)
====
"#;
    assert!(certify("CaseNoOther", r2_14a, cfg, group).is_none(), "must refuse");

    let r2_14b = r#"---- MODULE Assert ----
EXTENDS TLC
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ ~Assert(FALSE, "bad")
====
"#;
    assert!(certify("Assert", r2_14b, cfg, group).is_none(), "must refuse");

    // empty-witness `CHOOSE` equality must refuse in both equiv_sym and top-level symmetry.
    let r2_15 = r#"---- MODULE EmptyChoose ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ ((CHOOSE x \in {} : TRUE) = (CHOOSE x \in {} : TRUE))
====
"#;
    assert!(certify_equiv_direct("EmptyChoose", r2_15, cfg, group).is_none(), "equiv must refuse");
    assert!(certify("EmptyChoose", r2_15, cfg, group).is_none(), "top-level must refuse");
}

#[test]
fn primed_unchanged_domain_and_string_sequence_refusals() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // primed equality after `UNCHANGED` is a comparison, not an assignment.
    let r3_1 = r#"---- MODULE BoundPrimedEq ----
CONSTANTS Proc
VARIABLES owner, f
Init == owner \in Proc /\ f = [p \in Proc |-> 1]
Next == UNCHANGED <<owner, f>> /\ f' = [p \in Proc |-> IF p = owner THEN 0 ELSE "a"]
Inv == TRUE
====
"#;
    assert!(certify("BoundPrimedEq", r3_1, cfg, group).is_none(), "must refuse");

    // computed expression inside `UNCHANGED` must be checked in both states.
    let r3_2 = r#"---- MODULE UnchangedExpr ----
CONSTANTS Proc
VARIABLES owner, f
Init == owner \in Proc /\ f = [p \in Proc |-> 1]
Next == UNCHANGED <<owner, f>> /\ UNCHANGED (f # [p \in Proc |-> IF p = owner THEN 0 ELSE "a"])
Inv == TRUE
====
"#;
    assert!(certify("UnchangedExpr", r3_2, cfg, group).is_none(), "must refuse");

    // `p \in SUBSET Proc` errors on untyped model value `p` (must not use equality comparability).
    let r3_3 = r#"---- MODULE SubsetMember ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ p \in SUBSET Proc
====
"#;
    assert!(certify("SubsetMember", r3_3, cfg, group).is_none(), "must refuse");

    // EXCEPT index type must match container (string index on tuple, int index on record).
    let r3_4a = r#"---- MODULE ExceptTupleStr ----
CONSTANTS Proc
VARIABLES owner, f
Init == owner \in Proc /\ f = <<1>>
Next == UNCHANGED <<owner, f>>
Inv == \E p \in Proc : owner = p \/ [f EXCEPT !["a"] = 1] = f
====
"#;
    assert!(certify("ExceptTupleStr", r3_4a, cfg, group).is_none(), "must refuse");

    let r3_4b = r#"---- MODULE ExceptRecInt ----
CONSTANTS Proc
VARIABLES owner, f
Init == owner \in Proc /\ f = [a |-> 1]
Next == UNCHANGED <<owner, f>>
Inv == \E p \in Proc : owner = p \/ [f EXCEPT ![1] = 2] = f
====
"#;
    assert!(certify("ExceptRecInt", r3_4b, cfg, group).is_none(), "must refuse");

    // Boolean singleton `TRUE :> 1` must not claim `exact_dom` over all of `BOOLEAN`.
    let r3_5 = r#"---- MODULE BoolSingleton ----
EXTENDS TLC
CONSTANTS Proc
VARIABLES owner, f
Init == owner \in Proc /\ f = (TRUE :> 1)
Next == UNCHANGED <<owner, f>>
Inv == \E p \in Proc : owner = p \/ f[FALSE] = 1
====
"#;
    assert!(certify("BoolSingleton", r3_5, cfg, group).is_none(), "must refuse");

    // Union of tuples `({"a"} \X {"a"}) \cup ({"b"} \X {"b"})` must not lose correlation.
    let r3_6 = r#"---- MODULE TupleCup ----
CONSTANTS Proc
VARIABLES owner, f
Init == owner \in Proc /\ f = [x \in ({"a"} \X {"a"}) \cup ({"b"} \X {"b"}) |-> 1]
Next == UNCHANGED <<owner, f>>
Inv == \E p \in Proc : owner = p \/ f[<<"a", "b">>] = 1
====
"#;
    assert!(certify("TupleCup", r3_6, cfg, group).is_none(), "must refuse");

    // Extensionally equal `Func` and `Tuple` must not be treated as disjoint in narrowing.
    let r3_7 = r#"---- MODULE ExtEqNarrow ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES owner, f
Init == owner \in Proc /\ f = [i \in 1..1 |-> 0]
Next == UNCHANGED owner /\ f' = owner
Inv == \E p \in Proc : owner = p \/ (f = <<0>> /\ f)
====
"#;
    assert!(certify("ExtEqNarrow", r3_7, cfg, group).is_none(), "must refuse");

    // Recursive CHOOSE fold defined on `SUBSET leaders` applied to `Proc` must refuse.
    let r3_8 = r#"---- MODULE FoldDomIncl ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES owner, leaders, votes
Sum(T) ==
  LET s[S \in SUBSET leaders] ==
        IF S = {} THEN 0
        ELSE LET p == CHOOSE x \in S : TRUE IN votes[p] + s[S \ {p}]
  IN s[T]
Init == owner \in Proc /\ leaders = {owner} /\ votes = [p \in Proc |-> 1]
Next == UNCHANGED <<owner, leaders, votes>>
Inv == Sum(Proc) >= 0
====
"#;
    assert!(certify("FoldDomIncl", r3_8, cfg, group).is_none(), "must refuse");

    // `Len("abc")` on a string must not emit sequence `Expr.len`.
    let r3_9 = r#"---- MODULE StrLen ----
EXTENDS Sequences
CONSTANTS Proc
VARIABLES owner, f
Init == owner \in {<<p>> : p \in Proc} /\ f = 0
Next == UNCHANGED owner /\ f' = Len("abc")
Inv == TRUE
====
"#;
    assert!(certify_equiv_direct("StrLen", r3_9, cfg, group).is_none(), "must refuse");

    // Self-nesting tuple growth (`f' = <<f, f>>`) and `SUBSET (1..32)` must not OOM or panic.
    let r3_10 = r#"---- MODULE GrowthAndShift ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES owner, f, s
Init == owner \in Proc /\ f = 0 /\ s = SUBSET (1..32)
Next == UNCHANGED <<owner, s>> /\ (FALSE /\ f' = <<f, f>>)
Inv == TRUE
====
"#;
    let _ = certify("GrowthAndShift", r3_10, cfg, group);
}

#[test]
fn except_capture_record_set_and_injective_range_refusals() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Caller `@` passed into an operator containing another `EXCEPT` must not be captured.
    let r4_1 = r#"---- MODULE AtCapture ----
EXTENDS Integers, Sequences
CONSTANTS Proc
VARIABLE owner
Box(v) == [<<1>> EXCEPT ![1] = v]
N == [<<0>> EXCEPT ![1] = Box(@)[1]][1]
Init == owner \in {<<p>> : p \in Proc}
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = <<p>> \/ 1 \div N = 0
====
"#;
    assert!(certify("AtCapture", r4_1, cfg, group).is_none(), "must refuse");

    // Record-set membership checks matching prefix fields before stopping at a name mismatch.
    let r4_2 = r#"---- MODULE RecSetOrder ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ [a |-> "bad", c |-> 0] \in [a : {1}, b : {0}]
====
"#;
    assert!(certify("RecSetOrder", r4_2, cfg, group).is_none(), "must refuse");

    // `IsInjective` on assignment RHS must check range self-comparability.
    let r4_3 = r#"---- MODULE IsInjRhs ----
EXTENDS Functions, FiniteSets
CONSTANTS Proc
VARIABLES owner, ok
Init == owner \in {S \in SUBSET Proc : Cardinality(S) = 2} /\ ok = TRUE
Next == UNCHANGED owner /\ ok' = IsInjective([p \in Proc |-> IF p \in owner THEN "a" ELSE 0])
Inv == ok \in BOOLEAN
====
"#;
    assert!(certify("IsInjRhs", r4_3, cfg, group).is_none(), "must refuse");

    // Orbit-canonicalized state variable with incomparable mixed range must refuse.
    let r4_4 = r#"---- MODULE OrbitCmp ----
CONSTANTS Proc
VARIABLE f
Init == f = [p \in Proc |-> 1]
Next == \E r \in Proc : f' = [p \in Proc |-> IF p = r THEN 1 ELSE "no"]
Inv == TRUE
====
"#;
    assert!(certify("OrbitCmp", r4_4, cfg, group).is_none(), "must refuse");

    // String `Tail`/`Concat`/`SubSeq` must not lower to sequence-only Lean IR.
    let r4_5 = r#"---- MODULE StrTail ----
EXTENDS Sequences
CONSTANTS Proc
VARIABLES owner, s
Init == owner \in {<<p>> : p \in Proc} /\ s = "ab"
Next == UNCHANGED owner /\ s' = Tail("ab")
Inv == TRUE
====
"#;
    assert!(certify_equiv_direct("StrTail", r4_5, cfg, group).is_none(), "must refuse");
}

#[test]
fn nested_membership_cardinality_and_rhs_totality_refusals() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Nested membership `<<p>> \in Seq(SUBSET {1})` errors on non-set `p`.
    let r5_1 = r#"---- MODULE NestedSeqMember ----
EXTENDS Sequences
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ <<p>> \in Seq(SUBSET {1})
====
"#;
    assert!(certify("NestedSeqMember", r5_1, cfg, group).is_none(), "must refuse");

    // Set comparison `[1..32 -> BOOLEAN] = {}` overflows 32-bit cardinality.
    let r5_2 = r#"---- MODULE SetCardEq ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ [1..32 -> BOOLEAN] = {}
====
"#;
    assert!(certify("SetCardEq", r5_2, cfg, group).is_none(), "must refuse");

    // Extra Init guard constraining nondeterministic flags must refuse.
    let r5_3 = r#"---- MODULE InitFlagGuard ----
CONSTANTS Proc, Offers
VARIABLES owner, leaders
Init == owner \in Proc /\ leaders \in Offers /\ ~(owner \notin leaders)
Next == owner' = (CHOOSE q \in Proc : q \in leaders) /\ UNCHANGED leaders
Inv == owner \in leaders
====
"#;
    let r5_3_cfg = "CONSTANTS Proc = {p1, p2, p3} Offers = {{p1}, {p2}, {p3}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify("InitFlagGuard", r5_3, r5_3_cfg, group).is_none(), "must refuse");

    // Guard after potentially failing CHOOSE must not be hoisted into preGuard.
    let r5_4 = r#"---- MODULE ChooseGuardOrder ----
CONSTANTS Proc, Offers
VARIABLES owner, leaders
Init == owner \in Proc /\ (leaders = {} \/ leaders \in Offers)
Next == owner' = (CHOOSE q \in Proc : q \in leaders) /\ FALSE /\ UNCHANGED leaders
Inv == owner \in Proc
====
"#;
    let r5_4_cert = certify("ChooseGuardOrder", r5_4, r5_3_cfg, group);
    if let Some(proof) = r5_4_cert {
        assert!(!proof.contains("preGuard := (PureTest.truth false)"), "must not hoist FALSE before CHOOSE:\n{proof}");
    }

    // Assignment RHS `n' = 1 \div 0` must refuse.
    let r5_5 = r#"---- MODULE RhsDivZero ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES s, n
Init == s \in {<<p>> : p \in Proc} /\ n = 0
Next == UNCHANGED s /\ n' = 1 \div 0
Inv == TRUE
====
"#;
    assert!(certify("RhsDivZero", r5_5, cfg, group).is_none(), "must refuse");
}

#[test]
fn eager_union_lazy_membership_and_nonenumerable_next_refusals() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Eager union construction `{1} \cup {"a"}` errors even if membership is checked per operand.
    let r6_1 = r#"---- MODULE CupMerge ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : p = owner \/ p \in ({1} \cup {"a"})
====
"#;
    assert!(certify("CupMerge", r6_1, cfg, group).is_none(), "must refuse");

    // Lazy-set membership preconditions through IF (`p \in IF ... THEN SUBSET {1} ELSE SUBSET {2}`).
    let r6_2 = r#"---- MODULE IfSubset ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : p = owner \/ p \in (IF TRUE THEN SUBSET {1} ELSE SUBSET {2})
====
"#;
    assert!(certify("IfSubset", r6_2, cfg, group).is_none(), "must refuse");

    // Nested set-cardinality overflow during set normalization `{[1..32 -> BOOLEAN], {}}`.
    let r6_3 = r#"---- MODULE SetNormCard ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : p = owner \/ Cardinality({[1..32 -> BOOLEAN], {}}) > 0
====
"#;
    assert!(certify("SetNormCard", r6_3, cfg, group).is_none(), "must refuse");

    // Empty-domain function set `[D -> {}]` has cardinality 1 (overflows `2147483647 + ...`).
    let r6_4 = r#"---- MODULE EmptyFnSetCard ----
EXTENDS Integers, FiniteSets
CONSTANTS Proc
VARIABLE holder
D == {q \in Proc : q # q}
Init == holder \in Proc
Next == UNCHANGED holder
Inv == \E p \in Proc : p = holder \/ 2147483647 + Cardinality([D -> {}]) = 0
====
"#;
    assert!(certify("EmptyFnSetCard", r6_4, cfg, group).is_none(), "must refuse");

    // Post-CHOOSE guard after a CHOOSE-bearing assignment must refuse.
    let r6_5_cfg = "CONSTANTS Proc = {p1, p2, p3} Offers = {{p1}, {p2}, {p3}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r6_5 = r#"---- MODULE ChooseSlotOrder ----
CONSTANTS Proc, Offers
VARIABLES owner, leaders
Init == owner \in Proc /\ (leaders = {} \/ leaders \in Offers)
Next == owner' = (CHOOSE q \in Proc : q \in leaders) /\ FALSE /\ UNCHANGED leaders
Inv == owner \in Proc
====
"#;
    assert!(certify("ChooseSlotOrder", r6_5, r6_5_cfg, group).is_none(), "must refuse");

    // Fresh `n' \in Nat` in `Next` is not finitely enumerable and must refuse.
    let r6_6 = r#"---- MODULE NextInNat ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES owner, n
Init == owner \in Proc /\ n = 0
Next == UNCHANGED owner /\ n' \in Nat
Inv == TRUE
====
"#;
    assert!(certify("NextInNat", r6_6, cfg, group).is_none(), "must refuse");
}

#[test]
fn partial_record_domain_and_except_choose_hoist_refusals() {
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];

    // DOMAIN over a record with a partial field must not be treated as a total exact_set.
    let r7_1_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let r7_1 = r#"---- MODULE DomainPartialRecord ----
EXTENDS Integers, Sequences
VARIABLE q
Init == q = <<>>
Next == Len(q) = 0 /\ (q' = Append(q, "a") \/ q' = Append(q, "b"))
Inv == Len(q) = 0 \/ q \in Seq(DOMAIN [a |-> IF q[1] = "a" THEN 1 ELSE 1 \div 0, b |-> 0])
====
"#;
    let p_r7_1 = load_single("DomainPartialRecord", r7_1);
    let roots_r7_1 = ["Init", "Next", "Inv"].map(|root| root_call(&p_r7_1, root));
    let plan_r7_1 = sequence_length_projection_with_spec(
        &p_r7_1,
        &parse_cfg(r7_1_cfg).unwrap(),
        &roots_r7_1[0],
        &roots_r7_1[1],
        CheckSpec::invariants_only(&roots_r7_1[2..]),
    );
    assert!(plan_r7_1.is_none(), "must not project away partial DOMAIN record check");

    // Nested lazy membership hidden behind function application `[x \in {1} |-> [Proc -> SUBSET {1}]][1]`.
    let r7_2 = r#"---- MODULE NestedLazyApp ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ [q \in Proc |-> p] \in [x \in {1} |-> [Proc -> SUBSET {1}]][1]
====
"#;
    assert!(certify("NestedLazyApp", r7_2, cfg, group).is_none(), "must refuse");

    // IsInjective compares range values via eq_tlc, so range set cardinalities must be <= i32::MAX.
    let r7_3 = r#"---- MODULE IsInjectiveCard ----
EXTENDS Naturals, Functions
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ IsInjective([q \in Proc |-> IF p = q THEN [1..32 -> BOOLEAN] ELSE {}])
====
"#;
    assert!(certify("IsInjectiveCard", r7_3, cfg, group).is_none(), "must refuse");

    // CHOOSE inside a conditionally evaluated EXCEPT update must not be hoisted unconditionally.
    let r7_4 = r#"---- MODULE ChooseInExcept ----
EXTENDS Naturals, Sequences
CONSTANTS Proc
VARIABLE msgs
Init == msgs = {[from |-> p, val |-> 7] : p \in Proc}
Next == UNCHANGED msgs
Inv == [<<0>> EXCEPT ![2] = (CHOOSE m \in msgs : m.val = 8).val] = <<0>>
====
"#;
    assert!(certify("ChooseInExcept", r7_4, cfg, group).is_none(), "must refuse");

    // Assignment RHS arithmetic must be overflow-free (`2147483647 + 1` overflows i32).
    let r7_5 = r#"---- MODULE RhsArithOverflow ----
EXTENDS Integers
CONSTANTS Proc
VARIABLES owner, x
Init == \E p \in Proc : owner = <<p>> /\ x = <<0>>
Next == UNCHANGED owner /\ x' = <<2147483647 + 1>>
Inv == TRUE
====
"#;
    assert!(certify("RhsArithOverflow", r7_5, cfg, group).is_none(), "must refuse");
}

#[test]
fn unbound_primed_self_read_and_nested_except_base_refusals() {
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];

    // Self-read of unbound primed variable inside assignment RHS `ok' = (... \/ ok')`.
    let r8_1 = r#"---- MODULE UnboundPrimedRead ----
CONSTANTS Proc
VARIABLES owner, ok
Init == owner \in Proc /\ ok = TRUE
Next == ok' = (\E p \in Proc : owner = p \/ ok') /\ UNCHANGED owner
Inv == TRUE
====
"#;
    assert!(certify("UnboundPrimedRead", r8_1, cfg, group).is_none(), "must refuse");

    // Eager union construction `{1} \cup {"s"}` inside a RecordSet membership domain.
    let r8_2 = r#"---- MODULE RecordSetCup ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ p \in [k : {1} \cup {"s"}]
====
"#;
    assert!(certify("RecordSetCup", r8_2, cfg, group).is_none(), "must refuse");

    // Record membership shared-field comparison regardless of Sym intern order.
    let r8_3 = r#"---- MODULE RecordInternOrder ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ [z |-> "x", a |-> 7] \in [z : {1}, b : {2}]
====
"#;
    assert!(certify("RecordInternOrder", r8_3, cfg, group).is_none(), "must refuse");

    // Lazy RecordSet membership hidden behind function application.
    let r8_4 = r#"---- MODULE LazyRecordSetApp ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ [a |-> "x", c |-> 7] \in ([i \in Proc |-> [a : {1}, b : {2}]])[p]
====
"#;
    assert!(certify("LazyRecordSetApp", r8_4, cfg, group).is_none(), "must refuse");

    // Nested EXCEPT reading original `m[p]` must not flatten onto earlier overlapping `![p].a = 1`.
    let r8_5 = r#"---- MODULE NestedExceptSourceBase ----
CONSTANTS Proc
VARIABLE m
Init == m = [p \in Proc |-> [a |-> 0, b |-> 0]]
Next == \E p \in Proc : m' = [m EXCEPT ![p].a = 1, ![p] = [m[p] EXCEPT !.b = 2]]
Inv == \A p \in Proc : m[p].a = 0
====
"#;
    let p_r8_5 = load_single("NestedExceptSourceBase", r8_5);
    let next_expr = root_call(&p_r8_5, "Next");
    let mut norm = tlx_sema::optimize::SymNormalizer::new(&p_r8_5);
    let expanded = norm.normalize(&next_expr).expect("normalize");
    // The second update must remain a replacement `![p] = [m[p] EXCEPT !.b = 2]`, not flattened `![p].b = 2`.
    let dbg = format!("{expanded:?}");
    assert!(dbg.contains("FnApp"), "must preserve original m[p] base in second EXCEPT update: {dbg}");

    // Already-bound `UNCHANGED x` after `x' \in {1}` and a CHOOSE-bearing assignment must refuse.
    let r8_6 = r#"---- MODULE UnchangedAfterChoose ----
CONSTANTS Proc
VARIABLES owner, x
Init == owner \in Proc /\ x = 0
Next == x' \in {1} /\ owner' = (CHOOSE p \in Proc : p = owner /\ FALSE) /\ UNCHANGED x
Inv == TRUE
====
"#;
    assert!(certify("UnchangedAfterChoose", r8_6, cfg, group).is_none(), "must refuse");

    // Unbound self-read in Init `ok = (\E p \in Proc : owner = p \/ ok)` must refuse.
    let self_1 = r#"---- MODULE InitUnboundRead ----
CONSTANTS Proc
VARIABLES owner, ok
Init == owner \in Proc /\ ok = (\E p \in Proc : owner = p \/ ok)
Next == UNCHANGED <<owner, ok>>
Inv == TRUE
====
"#;
    assert!(certify("InitUnboundRead", self_1, cfg, group).is_none(), "must refuse");

    // `[1..32 -> BOOLEAN] \in SUBSET [1..32 -> BOOLEAN]` overflows enumeration and must refuse.
    let self_2 = r#"---- MODULE SubsetOverflow ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = p \/ [1..32 -> BOOLEAN] \in SUBSET [1..32 -> BOOLEAN]
====
"#;
    assert!(certify("SubsetOverflow", self_2, cfg, group).is_none(), "must refuse");
}

#[test]
fn lazy_set_ops_dynamic_map_except_and_subseteq_assign_refusals() {
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];

    let seq_projection = |name: &str, tla: &str| -> bool {
        let prog = load_single(name, tla);
        let roots = ["Init", "Next", "Inv"].map(|root| root_call(&prog, root));
        sequence_length_projection_with_spec(
            &prog,
            &parse_cfg("INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap(),
            &roots[0],
            &roots[1],
            CheckSpec::invariants_only(&roots[2..]),
        )
        .is_some()
    };

    // `Cap` and `SetMinus` call `member` on the other operand (`{p} \cap SUBSET {1}`, `{p} \ SUBSET {1}`).
    for (name, set_op) in [
        ("CapSubsetMember", "({p} \\cap SUBSET {1}) = {}"),
        ("CapSubsetMemberRev", "(SUBSET {1} \\cap {p}) = {}"),
        ("DiffSubsetMember", "({p} \\ SUBSET {1}) = {p}"),
    ] {
        let src = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nCONSTANTS Proc\nVARIABLE owner\n\
             Init == \\E p \\in Proc : owner = <<p>>\nNext == UNCHANGED owner\n\
             Inv == \\E p \\in Proc : owner = <<p>> \\/ {set_op}\n====\n"
        );
        assert!(certify(name, &src, cfg, group).is_none(), "{name} must refuse");
    }

    // Structural lazy sets, `EXCEPT` domain mismatches, and oversized set-cardinality bans must refuse.
    for (name, ext, expr) in [
        ("UnionLazySubset", "Naturals, FiniteSets, FiniteSetsExt", "p \\in UNION {SUBSET Proc}"),
        ("FilterLazySubset", "Naturals, FiniteSets, FiniteSetsExt", "p \\in {x \\in SUBSET {1} : TRUE}"),
        ("KSubsetMember", "Naturals, FiniteSets, FiniteSetsExt", "p \\in kSubset(1, {1, 2})"),
        ("UnionLazyProductFcn", "Naturals, FiniteSets, FiniteSetsExt", "[q \\in Proc |-> 1] \\in UNION {{1} \\X {1}}"),
        ("DomainLazyFcnSubset", "Naturals, FiniteSets, FiniteSetsExt", "p \\in DOMAIN [x \\in SUBSET {1} |-> 0]"),
        ("ExceptIntInterval", "Naturals", "[[i \\in 2..3 |-> i] EXCEPT ![p] = 0] = [i \\in 2..3 |-> i]"),
        ("ExceptEmptyInterval", "Naturals", "[[i \\in 2..1 |-> i] EXCEPT ![p] = 0] = <<>>"),
        ("ExceptStrDomain", "Naturals", "[[s \\in {\"a\"} |-> 0] EXCEPT ![p] = 0] = [s \\in {\"a\"} |-> 0]"),
        (
            "ExceptLazyRecordDom",
            "Naturals",
            "[[r \\in [a : {1}, b : {2}] |-> 0] EXCEPT ![[a |-> \"x\", c |-> 7]] = 1] = [r \\in [a : {1}, b : {2}] |-> 0]",
        ),
        ("FnSetDomCardOverflow", "Naturals, Sequences", "<<>> \\in [[1..32 -> BOOLEAN] -> Nat]"),
        ("FnSetSingletonRangeOverflow", "Naturals, Sequences", "<<>> \\in [[1..32 -> BOOLEAN] -> {0}]"),
        ("FnSetValueCardOverflow", "Naturals, Sequences", "[1..32 -> BOOLEAN] = {}"),
        ("TimesCardOverflow", "Naturals, Sequences", "((1..50000) \\X (1..50000)) = {}"),
        ("RecordSetCardOverflow", "Naturals, Sequences", "[a : 1..50000, b : 1..50000] = {}"),
        ("FnConstructCardOverflow", "Naturals, Sequences", "([x \\in 1..50000, y \\in 1..50000 |-> 0])[1, 1] = 0"),
    ] {
        let src = format!(
            "---- MODULE {name} ----\nEXTENDS {ext}\nCONSTANTS Proc\nVARIABLE owner\n\
             Init == \\E p \\in Proc : owner = <<p>>\nNext == UNCHANGED owner\n\
             Inv == \\E p \\in Proc : owner = <<p>> \\/ {expr}\n====\n"
        );
        assert!(certify(name, &src, cfg, group).is_none(), "{name} must refuse");
    }

    // Partial `IF` interval endpoint in `domain.rs` must not let sequence-length projection erase `1 \div 0`.
    let r9_5 = r#"---- MODULE PartialIntervalEndpoint ----
EXTENDS Integers, Sequences
VARIABLE q
Init == q = <<>>
Next == Len(q) = 0 /\ q' = Append(q, 2)
Inv == Len(q) = 0 \/ q \in Seq(0..(IF 1 \div (q[1] - 2) = 4 THEN 2 ELSE 2))
====
"#;
    assert!(!seq_projection("PartialIntervalEndpoint", r9_5), "must not project away partial interval endpoint");

    // Incompatible shared field `a` across equal-length record-union alternatives in `domain.rs` must refuse.
    let r9_6 = r#"---- MODULE RecordUnionSharedField ----
EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<>>
Next == Len(q) = 0 /\ (q' = Append(q, [a |-> 1, b |-> 0]) \/ q' = Append(q, [a |-> "x", c |-> 0]))
Inv == Len(q) = 0 \/ q \in Seq([a : {1}, b : {0}] \cup [a : {"x"}, c : {0}])
====
"#;
    assert!(!seq_projection("RecordUnionSharedField", r9_6), "must refuse incompatible shared record field");

    // Incomplete variable assignments on a disjunct (`Init == ... \/ TRUE`, `Next == ... \/ TRUE`) must refuse.
    let r9_7_init = r#"---- MODULE IncompleteInit ----
CONSTANTS Proc
VARIABLE owner
Init == (\E p \in Proc : owner = <<p>>) \/ TRUE
Next == UNCHANGED owner
Inv == TRUE
====
"#;
    assert!(certify("IncompleteInit", r9_7_init, cfg, group).is_none(), "incomplete Init must refuse");

    let r9_7_next = r#"---- MODULE IncompleteNext ----
CONSTANTS Proc
VARIABLE owner
Init == \E p \in Proc : owner = <<p>>
Next == (\E p \in Proc : owner' = <<p>>) \/ TRUE
Inv == TRUE
====
"#;
    assert!(certify("IncompleteNext", r9_7_next, cfg, group).is_none(), "incomplete Next must refuse");

    // Lexical `EXCEPT` `@` inside a `LAMBDA` or `LET` definition must not rebind to an inner `EXCEPT`.
    let r10_3_lambda = r#"---- MODULE ExceptLambdaAt ----
EXTENDS Naturals, Sequences
CONSTANTS Proc
VARIABLE owner
Put(F(_)) == [<<1>> EXCEPT ![1] = F(0)]
Init == \E p \in Proc : owner = <<p>>
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = <<p>> \/ 1 \div ([<<0>> EXCEPT ![1] = Put(LAMBDA u : @)][1][1]) = 1
====
"#;
    assert!(certify("ExceptLambdaAt", r10_3_lambda, cfg, group).is_none(), "lambda @ across nested EXCEPT must refuse");

    let r10_3_let = r#"---- MODULE ExceptLetAt ----
EXTENDS Naturals, Sequences
CONSTANTS Proc
VARIABLE owner
Init == \E p \in Proc : owner = <<p>>
Next == UNCHANGED owner
Inv == \E p \in Proc : owner = <<p>> \/ 1 \div ([<<0>> EXCEPT ![1] = LET x == @ IN [<<1>> EXCEPT ![1] = x]][1][1]) = 1
====
"#;
    assert!(certify("ExceptLetAt", r10_3_let, cfg, group).is_none(), "LET @ across nested EXCEPT must refuse");

    // Provably absent non-model EXCEPT key on a non-empty exact untyped model-value map
    // (`[m EXCEPT ![0] = 0]` on `m = [p \in Proc |-> p]`) is total and certifies, while typed
    // model values, possibly-empty dynamic maps, and out-of-domain `FnApp` (`m[0]`) still refuse.
    let r13_2_ok = r#"---- MODULE UntypedModelAbsentExcept ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE m
Init == m = [p \in Proc |-> p]
Next == m' = [m EXCEPT ![0] = 0]
Inv == \A p \in Proc : m[p] = p
====
"#;
    assert!(
        certify("UntypedModelAbsentExcept", r13_2_ok, cfg, group).is_some(),
        "absent integer EXCEPT key on non-empty untyped model-value map should certify"
    );

    let typed_cfg = "CONSTANTS Proc = {P_1, P_2, P_3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let typed_group = &[vec!["P_1".into(), "P_2".into(), "P_3".into()]];
    assert!(
        certify("UntypedModelAbsentExcept", r13_2_ok, typed_cfg, typed_group).is_none(),
        "typed model-value map must refuse non-model EXCEPT key"
    );

    // Dynamic subset `s \in SUBSET Proc` actively exercises `Proc` and makes both
    // empty (`<<>>` in -compile) and non-empty maps reachable: string `EXCEPT` refuses, while a
    // safe update on the identical initial state certifies.
    let r13_2_empty_dyn = r#"---- MODULE DynamicEmptyModelMapExcept ----
CONSTANTS Proc
VARIABLES s, m
Init == s \in SUBSET Proc /\ m = [p \in s |-> p]
Next == s' = s /\ m' = [m EXCEPT !["a"] = "a"]
Inv == m = [p \in s |-> p]
====
"#;
    assert!(
        certify("DynamicEmptyModelMapExcept", r13_2_empty_dyn, cfg, group).is_none(),
        "possibly-empty map (decoded as <<>> in -compile) must refuse string EXCEPT key"
    );
    let r13_2_empty_dyn_safe = r#"---- MODULE DynamicEmptyModelMapSafe ----
CONSTANTS Proc
VARIABLES s, m
Init == s \in SUBSET Proc /\ m = [p \in s |-> p]
Next == s' = s /\ m' = m
Inv == m = [p \in s |-> p]
====
"#;
    assert!(
        certify("DynamicEmptyModelMapSafe", r13_2_empty_dyn_safe, cfg, group).is_some(),
        "control fixture with safe update must certify so DynamicEmptyModelMapExcept tests EXCEPT"
    );

    let r13_2_fnapp = r#"---- MODULE UntypedModelOobFnApp ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLE m
Init == m = [p \in Proc |-> p]
Next == UNCHANGED m
Inv == m[0] = 0
====
"#;
    assert!(
        certify("UntypedModelOobFnApp", r13_2_fnapp, cfg, group).is_none(),
        "out-of-domain function application m[0] must still refuse"
    );

    // Signed interval `[-1, 1]` straddling valid index `1` of a 1-element tuple must NOT
    // wrap `-1 as usize` into `usize::MAX > 1` and skip totality checking on `1 \div 0`.
    let r14_1 = r#"---- MODULE StraddlingTupleExcept ----
EXTENDS Integers
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == UNCHANGED owner
Inv == \A p \in Proc : owner = p \/ (\A i \in -1..1 : [<<0>> EXCEPT ![i] = 1 \div 0] = <<0>>)
====
"#;
    assert!(
        certify("StraddlingTupleExcept", r14_1, cfg, group).is_none(),
        "signed interval [-1, 1] straddling tuple index 1 must refuse partial EXCEPT rhs"
    );

    // Right-hand target variable (`Next == owner = owner'` or `Init == p = owner`) is
    // evaluated as a test on an unassigned variable by `Enumerator::assign_eq` and must refuse.
    let r15_1_next = r#"---- MODULE ReversedNextEq ----
CONSTANTS Proc
VARIABLE owner
Init == owner \in Proc
Next == owner = owner'
Inv == owner \in Proc
====
"#;
    assert!(certify("ReversedNextEq", r15_1_next, cfg, group).is_none(), "reversed primed equality `owner = owner'` must refuse");

    let r15_1_init = r#"---- MODULE ReversedInitEq ----
CONSTANTS Proc
VARIABLE owner
Init == \E p \in Proc : p = owner
Next == owner' \in Proc
Inv == owner \in Proc
====
"#;
    assert!(certify("ReversedInitEq", r15_1_init, cfg, group).is_none(), "reversed Init equality `p = owner` must refuse");

    // Freshly bound `Init` variable `s = SUBSET {1}` holds a lazy powerset during `Init`
    // enumeration before `to_state` normalizes it, so `p \in s` in `Init` must refuse.
    let r15_2_init_lazy = r#"---- MODULE InitLazyVarMembership ----
CONSTANTS Proc
VARIABLES s, owner
Init == s = SUBSET {1} /\ owner \in Proc /\ (\E p \in Proc : p = owner \/ p \in s)
Next == UNCHANGED <<s, owner>>
Inv == owner \in Proc
====
"#;
    assert!(
        certify("InitLazyVarMembership", r15_2_init_lazy, cfg, group).is_none(),
        "freshly bound lazy powerset variable in Init must refuse non-enumerable model-value membership"
    );

    // Same-kind `EXCEPT` key (`p \in Proc`) on a possibly-empty map (`s \in SUBSET Proc`,
    // `m = [p \in s |-> p]`, decoded as `<<>>` when `s = {}` in `-compile`) must refuse unless
    // `p \in DOMAIN m` proves `m` non-empty.
    let r16_1_same_kind_empty = r#"---- MODULE DynamicEmptySameKindExcept ----
CONSTANTS Proc
VARIABLES s, m
Init == s \in SUBSET Proc /\ m = [p \in s |-> p]
Next == \E p \in Proc : s' = s /\ m' = [m EXCEPT ![p] = p]
Inv == m = [p \in s |-> p]
====
"#;
    assert!(
        certify("DynamicEmptySameKindExcept", r16_1_same_kind_empty, cfg, group).is_none(),
        "same-kind EXCEPT key on possibly-empty dynamic map must refuse"
    );

    let r16_1_dom_guarded = r#"---- MODULE DynamicDomGuardedExcept ----
CONSTANTS Proc
VARIABLES s, m
Init == s \in SUBSET Proc /\ m = [p \in s |-> p]
Next == (\E p \in DOMAIN m : s' = s /\ m' = [m EXCEPT ![p] = p]) \/ UNCHANGED <<s, m>>
Inv == m = [p \in s |-> p]
====
"#;
    assert!(
        certify("DynamicDomGuardedExcept", r16_1_dom_guarded, cfg, group).is_some(),
        "EXCEPT guarded by `p \\in DOMAIN m` proves non-emptiness and must certify"
    );

    // `s \subseteq Proc` / `s' \subseteq Proc` target assignments enumerate `powerset(Proc)`
    // (`|Proc| <= 30`) and certify, whereas `|S| > 30` (`1..31`) and reversed `Proc \subseteq s'` refuse.
    let r16_2_subseteq_ok = r#"---- MODULE SubsetEqAssignOk ----
CONSTANTS Proc
VARIABLE s
Init == s \subseteq Proc
Next == s' \subseteq Proc
Inv == s \subseteq Proc
====
"#;
    assert!(
        certify("SubsetEqAssignOk", r16_2_subseteq_ok, cfg, group).is_some(),
        "fresh `s \\subseteq Proc` and `s' \\subseteq Proc` assignments must certify"
    );

    let r16_2_subseteq_overflow = r#"---- MODULE SubsetEqOverflow ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES owner, nums
Init == owner \in Proc /\ nums \subseteq (1..31)
Next == UNCHANGED <<owner, nums>>
Inv == owner \in Proc
====
"#;
    assert!(
        certify("SubsetEqOverflow", r16_2_subseteq_overflow, cfg, group).is_none(),
        "`nums \\subseteq (1..31)` overflows 2^30 powerset enumeration and must refuse"
    );

    let r16_2_subseteq_rev = r#"---- MODULE SubsetEqReversed ----
CONSTANTS Proc
VARIABLE s
Init == s \subseteq Proc
Next == Proc \subseteq s'
Inv == s \subseteq Proc
====
"#;
    assert!(
        certify("SubsetEqReversed", r16_2_subseteq_rev, cfg, group).is_none(),
        "reversed `Proc \\subseteq s'` tests unassigned `s'` and must refuse"
    );

    // Non-nullary operator call `Id(owner') = owner` or `UNCHANGED Id(owner)` is evaluated
    // as a test on unassigned `owner'` by `Enumerator::target`/`unchanged` and must refuse, whereas
    // call-by-name action `Step(owner)` (`Step(x) == x' = x`) and already-assigned `owner' = owner /\ Id(owner') = owner` certify.
    let r17_1_id_lhs = r#"---- MODULE NonNullaryCallTarget ----
CONSTANTS Proc
VARIABLE owner
Id(t) == t
Init == owner \in Proc
Next == Id(owner') = owner
Inv == owner \in Proc
====
"#;
    assert!(certify("NonNullaryCallTarget", r17_1_id_lhs, cfg, group).is_none(), "`Id(owner') = owner` must refuse");

    let r17_1_unchanged_id = r#"---- MODULE UnchangedNonNullaryCall ----
CONSTANTS Proc
VARIABLE owner
Id(t) == t
Init == owner \in Proc
Next == UNCHANGED Id(owner)
Inv == owner \in Proc
====
"#;
    assert!(certify("UnchangedNonNullaryCall", r17_1_unchanged_id, cfg, group).is_none(), "`UNCHANGED Id(owner)` must refuse");

    let r17_1_action_call_ok = r#"---- MODULE ByNameActionCallOk ----
CONSTANTS Proc
VARIABLE owner
Id(t) == t
Step(x) == x' = x /\ Id(x') = x
Init == owner \in Proc
Next == Step(owner)
Inv == owner \in Proc
====
"#;
    assert!(
        certify("ByNameActionCallOk", r17_1_action_call_ok, cfg, group).is_some(),
        "call-by-name `Step(owner)` with post-assignment `Id(owner') = owner` test must certify"
    );
}

#[test]
fn key_free_choose_recursive_and_progress_certify_accord_faithful_model() {
    let spec = r#"---- MODULE AccordModelValue ----
EXTENDS Integers, FiniteSets, Sequences
CONSTANTS
    CmdEntries, KeyEntries, NumTasks, TaskTxns, TaskKeys, TaskParent,
    MinBatch, BlockedLimit, PAlwaysReady, PModelLoading, PAllowAdoption,
    PPartialRounds, PUpgradeOnStart, PSubmitBeforeRelease,
    PAllowUnseqIncrWithTxn, PAllowFifoAdoption, PAllowDoubleLock, PBagInterleaves

Tasks == 1..NumTasks
Entries == CmdEntries \cup KeyEntries

VARIABLES cfg, phase, pending, adopted, fifoAt, plog, loading, clock

Kinds == {"ATOMIC", "PRIORITY", "UNSEQ"}
Loads == {"SYNC", "ASYNC", "INCR"}
Phases == {"New", "Claimed", "Started", "Done"}
ConfigDomain == [kind: Kinds, load: Loads]

IsChild(t) == TaskParent[t] # 0
HoldsAcrossRuns(t) == cfg[t].load = "INCR" /\ TaskTxns[t] # {}

LegalConfigFor(t, c) ==
    /\ (c.load = "INCR" /\ c.kind = "UNSEQ" /\ TaskTxns[t] # {}) => PAllowUnseqIncrWithTxn
    /\ (c.kind = "ATOMIC" /\ IsChild(t)) =>
           /\ TaskTxns[t] \subseteq TaskTxns[TaskParent[t]]
           /\ (c.load = "SYNC") => TaskKeys[t] \subseteq TaskKeys[TaskParent[t]]

IsFifo(t) == fifoAt[t] > 0
Region(t) == IF IsFifo(t) THEN "FIFO" ELSE IF cfg[t].kind = "UNSEQ" THEN "BAG" ELSE "ORD"
FifoKey(t) == fifoAt[t] * (NumTasks + 1) + t

HoldsPos(t, e) ==
    IF e \in CmdEntries
    THEN /\ e \in TaskTxns[t]
         /\ \/ phase[t] = "Claimed"
            \/ (phase[t] = "Started" /\ HoldsAcrossRuns(t))
    ELSE e \in pending[t] /\ phase[t] \in {"Claimed", "Started"}

HoldsLock(t, e) ==
    e \in CmdEntries /\ e \in TaskTxns[t] /\ phase[t] = "Started" /\ HoldsAcrossRuns(t)

Occupies(t, e, X, A) ==
    /\ t \notin X
    /\ \/ HoldsPos(t, e)
       \/ /\ t \in A
          /\ (IF e \in CmdEntries THEN e \in TaskTxns[t] ELSE e \in pending[t])

LeastStamped(f) == CHOOSE t \in f : \A u \in f : FifoKey(t) <= FifoKey(u)

Prefix(e, X, A, L) ==
    IF (~L) /\ PModelLoading /\ e \in loading
    THEN {}
    ELSE LET occ == {t \in Tasks : Occupies(t, e, X, A)}
             f == {t \in occ : Region(t) = "FIFO"}
             o == {t \in occ : Region(t) = "ORD"}
             bag == {t \in occ : Region(t) = "BAG"}
             lk == {t \in f : HoldsLock(t, e)}
             extra == IF PBagInterleaves THEN bag ELSE {}
         IN IF lk # {} THEN {CHOOSE t \in lk : TRUE} \cup extra
            ELSE IF f # {} THEN {LeastStamped(f)} \cup extra
            ELSE IF o # {} THEN {CHOOSE t \in o : \A u \in o : t <= u} \cup extra
            ELSE bag

Leads(t, e) == t \in Prefix(e, {}, {}, FALSE)
WLeads(t, e, X) == t \in Prefix(e, X, {t}, TRUE)
Min2(a, b) == IF a < b THEN a ELSE b

NeedsAlwaysReady(t) ==
    /\ cfg[t].kind = "ATOMIC" /\ cfg[t].load # "SYNC" /\ IsChild(t)
    /\ ~(TaskKeys[t] \subseteq TaskKeys[TaskParent[t]])

AlwaysReady(t) ==
    CASE PAlwaysReady = "NEVER"     -> FALSE
      [] PAlwaysReady = "ALWAYS"    -> cfg[t].load # "SYNC"
      [] PAlwaysReady = "FIRST_RUN" -> NeedsAlwaysReady(t) /\ phase[t] # "Started"
      [] OTHER                      -> NeedsAlwaysReady(t)

Threshold(t) ==
    IF cfg[t].load = "SYNC" THEN Cardinality(pending[t])
    ELSE Min2(Cardinality(pending[t]), IF AlwaysReady(t) THEN 1 ELSE MinBatch)

LedKeys(t, X) == {e \in pending[t] : WLeads(t, e, X)}
BlockedKeys(t, X) ==
    {e \in LedKeys(t, X) : \E u \in Tasks \ (X \cup {t}) : HoldsPos(u, e)}

KeyReady(t, X) ==
    \/ Cardinality(LedKeys(t, X)) >= Threshold(t)
    \/ (cfg[t].load # "SYNC" /\ BlockedLimit > 0 /\ Cardinality(BlockedKeys(t, X)) >= BlockedLimit)

TxnReady(t, X) ==
    \A e \in TaskTxns[t] :
        WLeads(t, e, X) /\ ~\E u \in Tasks \ (X \cup {t}) : HoldsLock(u, e)

LeadsAllTxns(t) == \A e \in TaskTxns[t] : Leads(t, e)
NoForeignLock(t) == \A e \in TaskTxns[t] : ~\E u \in Tasks \ {t} : HoldsLock(u, e)

CanRun(t) ==
    /\ phase[t] \in {"Claimed", "Started"}
    /\ LeadsAllTxns(t) /\ (PAllowDoubleLock \/ NoForeignLock(t))
    /\ LET led == {e \in pending[t] : Leads(t, e)}
           blk == {e \in led : \E u \in Tasks \ {t} : HoldsPos(u, e)}
       IN \/ Cardinality(led) >= Threshold(t)
          \/ (cfg[t].load # "SYNC" /\ BlockedLimit > 0 /\ Cardinality(blk) >= BlockedLimit)

InheritedStamp(t, at) == IF fifoAt[TaskParent[t]] > 0 THEN fifoAt[TaskParent[t]] ELSE at

Setup(t) ==
    /\ phase[t] = "New"
    /\ IsChild(t) => /\ phase[TaskParent[t]] \in {"Started", "Done"}
                     /\ (cfg[t].kind = "ATOMIC") => ~PSubmitBeforeRelease
    /\ fifoAt' = IF cfg[t].kind = "ATOMIC" /\ IsChild(t)
                 THEN [fifoAt EXCEPT ![t] = InheritedStamp(t, clock)]
                 ELSE fifoAt
    /\ clock' = clock + 1
    /\ phase' = [phase EXCEPT ![t] = "Claimed"]
    /\ UNCHANGED << cfg, pending, adopted, plog, loading >>

Run(t) ==
    /\ CanRun(t)
    /\ LET firstRun == phase[t] # "Started"
           upgrade == /\ firstRun /\ PUpgradeOnStart /\ fifoAt[t] = 0
                      /\ cfg[t].load = "INCR"
                      /\ (TaskTxns[t] # {} \/ cfg[t].kind = "ATOMIC")
           led == {e \in pending[t] : Leads(t, e)}
           batches == IF pending[t] = {} THEN {{}}
                      ELSE IF PPartialRounds /\ cfg[t].load = "INCR"
                      THEN (SUBSET led) \ {{}}
                      ELSE {led}
       IN \E batch \in batches :
            LET rest == pending[t] \ batch
                fin == rest = {} \/ cfg[t].load # "INCR"
                newKids == IF PSubmitBeforeRelease
                           THEN {c \in Tasks : TaskParent[c] = t /\ phase[c] = "New" /\ cfg[c].kind = "ATOMIC"}
                           ELSE {}
                fa1 == [u \in Tasks |->
                          IF u = t /\ upgrade THEN clock
                          ELSE IF u \in newKids
                          THEN (IF fifoAt[t] > 0 THEN fifoAt[t] ELSE clock)
                          ELSE fifoAt[u]]
            IN /\ pending' = [pending EXCEPT ![t] = IF fin THEN {} ELSE rest]
               /\ fifoAt' = fa1
               /\ clock' = clock + 1
               /\ plog' = [e \in Entries |->
                             IF e \in batch \/ (e \in TaskTxns[t] /\ firstRun)
                             THEN Append(plog[e], t) ELSE plog[e]]
               /\ phase' = [u \in Tasks |->
                              IF u = t THEN (IF fin THEN "Done" ELSE "Started")
                              ELSE IF u \in newKids THEN "Claimed" ELSE phase[u]]
    /\ UNCHANGED << cfg, adopted, loading >>

LoadCompletes(e) ==
    /\ PModelLoading
    /\ e \in loading
    /\ loading' = loading \ {e}
    /\ UNCHANGED << cfg, phase, pending, adopted, fifoAt, plog, clock >>

Adopt(t, e) ==
    /\ PAllowAdoption
    /\ e \in KeyEntries /\ e \notin TaskKeys[t] /\ e \notin adopted[t]
    /\ ~(PModelLoading /\ e \in loading)
    /\ phase[t] \in {"Claimed", "Started"}
    /\ PAllowFifoAdoption \/ ~IsFifo(t)
    /\ adopted' = [adopted EXCEPT ![t] = @ \cup {e}]
    /\ pending' = [pending EXCEPT ![t] = @ \cup {e}]
    /\ UNCHANGED << cfg, phase, fifoAt, plog, loading, clock >>

TaskNext(t) == Setup(t) \/ Run(t) \/ (\E e \in KeyEntries : Adopt(t, e))
Next == (\E t \in Tasks : TaskNext(t)) \/ (\E e \in Entries : LoadCompletes(e))

Init ==
    /\ cfg \in [Tasks -> ConfigDomain]
    /\ \A t \in Tasks : LegalConfigFor(t, cfg[t])
    /\ phase = [t \in Tasks |-> "New"]
    /\ pending = [t \in Tasks |-> TaskKeys[t]]
    /\ adopted = [t \in Tasks |-> {}]
    /\ fifoAt = [t \in Tasks |-> 0]
    /\ plog = [e \in Entries |-> << >>]
    /\ loading \in (IF PModelLoading THEN SUBSET Entries ELSE {{}})
    /\ clock = 1

WaitsFor(a, b) ==
    /\ a # b
    /\ \E e \in Entries :
         /\ ~(PModelLoading /\ e \in loading)
         /\ HoldsPos(a, e)
         /\ \/ (a \notin Prefix(e,{},{},FALSE) /\ b \in Prefix(e,{},{},FALSE))
            \/ HoldsLock(b, e)

Live == {t \in Tasks : phase[t] # "Done"}

RECURSIVE EventuallyRunnable(_)
EventuallyRunnable(S) ==
    LET nxt == S \cup {t \in Live \ S : TxnReady(t, S) /\ KeyReady(t, S)}
    IN IF nxt = S THEN S ELSE EventuallyRunnable(nxt)

NoStuck == Live \subseteq EventuallyRunnable({})

Layer(t) == IF IsFifo(t) THEN 0 ELSE IF cfg[t].kind = "UNSEQ" THEN 2 ELSE 1
RankKey(t) == IF IsFifo(t) THEN FifoKey(t) ELSE IF Layer(t) = 2 THEN 0 ELSE t
RankLt(x, y) == Layer(x) < Layer(y) \/ (Layer(x) = Layer(y) /\ RankKey(x) < RankKey(y))
RankOK == \A a, b \in Tasks : WaitsFor(a, b) => RankLt(b, a)

RECURSIVE TransClose(_)
TransClose(R) ==
    LET nxt == R \cup {<<a,c>> \in Tasks \X Tasks :
                          \E b \in Tasks : <<a,b>> \in R /\ <<b,c>> \in R}
    IN IF nxt = R THEN R ELSE TransClose(nxt)

NoCycle == \A t \in Tasks : <<t,t>> \notin TransClose({<<a,b>> \in Tasks \X Tasks : WaitsFor(a,b)})

TypeOK ==
    /\ cfg \in [Tasks -> ConfigDomain]
    /\ phase \in [Tasks -> Phases]
    /\ pending \in [Tasks -> SUBSET KeyEntries]
    /\ adopted \in [Tasks -> SUBSET KeyEntries]
    /\ fifoAt \in [Tasks -> Nat]
    /\ DOMAIN plog = Entries
    /\ \A e \in Entries : \A i \in 1..Len(plog[e]) : plog[e][i] \in Tasks
    /\ clock \in Nat
    /\ loading \subseteq Entries

Inv_LockerIsFifo ==
    \A t \in Tasks : (phase[t] = "Started" /\ HoldsAcrossRuns(t)) => IsFifo(t)

Inv_LockLeads ==
    \A t \in Tasks : \A e \in Entries :
        HoldsLock(t, e) =>
            \/ (PModelLoading /\ e \in loading)
            \/ LET f == {u \in Tasks : Occupies(u, e, {}, {}) /\ Region(u) = "FIFO"}
               IN t \in f /\ LeastStamped(f) = t

Inv_OneProspectiveLocker ==
    \A e \in CmdEntries :
        ~\E t, u \in Tasks :
            /\ t # u
            /\ HoldsAcrossRuns(t) /\ e \in TaskTxns[t]
            /\ HoldsAcrossRuns(u) /\ e \in TaskTxns[u]
            /\ t \in Prefix(e,{},{},FALSE) /\ u \in Prefix(e,{},{},FALSE)

Inv_AtMostOneLock ==
    \A e \in Entries : \A t, u \in Tasks : (HoldsLock(t, e) /\ HoldsLock(u, e)) => t = u

RECURSIVE UnitOf(_)
UnitOf(t) == IF IsChild(t) /\ cfg[t].kind = "ATOMIC" THEN UnitOf(TaskParent[t]) ELSE t

Inv_Isolation ==
    \A e \in Entries :
        ~\E i, j, k \in 1..Len(plog[e]) :
            /\ i < j /\ j < k
            /\ LET a == plog[e][i] x == plog[e][j] b == plog[e][k]
               IN a # b /\ UnitOf(a) = UnitOf(b) /\ UnitOf(x) # UnitOf(a)

MCTaskTxnsTwo == <<CmdEntries, CmdEntries>>
MCTaskKeysTwo == <<KeyEntries, KeyEntries>>
MCTaskParentTwo == <<0, 0>>

MCTaskTxnsDeep == <<{}, {}, {}, {}>>
MCTaskKeysDeep == <<KeyEntries, KeyEntries, KeyEntries, KeyEntries>>
MCTaskParentDeep == <<0, 0, 2, 3>>
====
"#;

    // Topology 1: two lockers with loading, adoption, partial rounds, and product of 2 groups.
    let cfg_two = format!(
        "CONSTANTS\n  CmdEntries = {{c1, c2}}\n  KeyEntries = {{k1, k2}}\n  NumTasks = 2\n  TaskTxns <- MCTaskTxnsTwo\n  TaskKeys <- MCTaskKeysTwo\n  TaskParent <- MCTaskParentTwo\n  BlockedLimit = 1\n  PModelLoading = TRUE\n  PAllowAdoption = TRUE\n{ACCORD_CFG_TAIL}"
    );
    let proof_two = certify_roots(
        "AccordModelValue",
        spec,
        &cfg_two,
        "Init",
        "Next",
        ACCORD_INVS,
        &[vec!["c1".into(), "c2".into()], vec!["k1".into(), "k2".into()]],
    )
    .expect("AccordExec-faithful ModelValue two-lockers spec must certify");
    for needle in [
        "namespace TlxOptimization.GeneratedEquivSymmetry",
        "Expr.chooseKeyFree",
        "Expr.fixSet",
        "Expr.iterRec",
        "Expr.append",
        "Expr.len",
        "theorem certificate",
        "theorem orbit_key_equivalent",
    ] {
        assert!(proof_two.contains(needle), "missing {needle} in two-lockers certificate");
    }

    // Topology 2: deep consequence chain (`TaskParent = <<0, 0, 2, 3>>`) exercising multi-hop `UnitOf`,
    // `InheritedStamp`, `newKids`, and `IsChild` narrowing.
    let cfg_deep = format!(
        "CONSTANTS\n  CmdEntries = {{c1}}\n  KeyEntries = {{k1, k2}}\n  NumTasks = 4\n  TaskTxns <- MCTaskTxnsDeep\n  TaskKeys <- MCTaskKeysDeep\n  TaskParent <- MCTaskParentDeep\n  BlockedLimit = 0\n  PModelLoading = FALSE\n  PAllowAdoption = TRUE\n{ACCORD_CFG_TAIL}"
    );
    let proof_deep = certify_roots("AccordModelValue", spec, &cfg_deep, "Init", "Next", ACCORD_INVS, &[vec!["k1".into(), "k2".into()]])
        .expect("AccordExec-faithful ModelValue deep-chain spec must certify");
    assert!(proof_deep.contains("Expr.chooseKeyFree"));
    assert!(proof_deep.contains("Expr.fixSet"));
    assert!(proof_deep.contains("Expr.iterRec"));
}

#[test]
fn key_free_choose_recursive_and_progress_negative_refusals() {
    let group = &[vec!["k1".into(), "k2".into(), "k3".into()]];
    let cfg = "CONSTANTS KeyEntries = {k1, k2, k3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Positive: non-monotone acyclic tail recursion (`2 -> 3 -> 0`) and exact equality witness CHOOSE.
    let non_monotone_ok = r#"---- MODULE NonMonotoneAcyclicOk ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES s
Parent == <<0, 3, 0>>
RECURSIVE Root(_)
Root(t) == IF Parent[t] # 0 THEN Root(Parent[t]) ELSE t
Init == s \in SUBSET KeyEntries
Next == s' = s
Inv == \A t \in 1..3 : Root(t) \in 1..3 /\ LET f == 1..3 IN (t \in f /\ (CHOOSE u \in f : u = t) = t)
====
"#;
    assert!(
        certify_equiv_direct("NonMonotoneAcyclicOk", non_monotone_ok, cfg, group).is_some(),
        "non-monotone acyclic tail recursion and exact equality witness CHOOSE must certify"
    );

    // 1. Key-bearing CHOOSE must refuse.
    let key_choose = r#"---- MODULE KeyChoose ----
CONSTANTS KeyEntries
VARIABLE s
Init == s = KeyEntries
Next == s' = s
Inv == (CHOOSE k \in KeyEntries : TRUE) \in s
====
"#;
    assert!(certify_equiv_direct("KeyChoose", key_choose, cfg, group).is_none(), "key-bearing CHOOSE must refuse");

    // 2. Compound key-bearing CHOOSE (tuple, set, record) must refuse.
    let tuple_key_choose = r#"---- MODULE TupleKeyChoose ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLE s
Init == s = KeyEntries
Next == s' = s
Inv == (CHOOSE p \in KeyEntries \X (1..2) : TRUE)[1] \in s
====
"#;
    assert!(certify_equiv_direct("TupleKeyChoose", tuple_key_choose, cfg, group).is_none(), "tuple key-bearing CHOOSE must refuse");

    let subset_key_choose = r#"---- MODULE SubsetKeyChoose ----
CONSTANTS KeyEntries
VARIABLE s
Init == s = KeyEntries
Next == s' = s
Inv == (CHOOSE u \in SUBSET KeyEntries : TRUE) \subseteq s
====
"#;
    assert!(certify_equiv_direct("SubsetKeyChoose", subset_key_choose, cfg, group).is_none(), "powerset key-bearing CHOOSE must refuse");

    let rec_key_choose = r#"---- MODULE RecKeyChoose ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLE s
Init == s = KeyEntries
Next == s' = s
Inv == (CHOOSE r \in [k : KeyEntries, n : 1..2] : TRUE).k \in s
====
"#;
    assert!(certify_equiv_direct("RecKeyChoose", rec_key_choose, cfg, group).is_none(), "record key-bearing CHOOSE must refuse");

    // 3. Unguarded potentially-empty CHOOSE must refuse.
    let empty_choose = r#"---- MODULE EmptyChoose ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES s, lk
Init == s \in SUBSET KeyEntries /\ lk \in SUBSET (1..3)
Next == UNCHANGED <<s, lk>>
Inv == (CHOOSE t \in lk : TRUE) \in 1..3
====
"#;
    assert!(certify_equiv_direct("EmptyChoose", empty_choose, cfg, group).is_none(), "unguarded empty CHOOSE must refuse");

    // 4. Strict `<` extremum CHOOSE has no witness on non-empty sets and must refuse.
    let strict_choose = r#"---- MODULE StrictChoose ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLE s
Init == s \in SUBSET KeyEntries
Next == s' = s
Inv == (CHOOSE t \in 1..3 : \A u \in 1..3 : t < u) \in 1..3
====
"#;
    assert!(certify_equiv_direct("StrictChoose", strict_choose, cfg, group).is_none(), "strict `<` extremum CHOOSE must refuse");

    // 5. Unproven equality witness `CHOOSE t \in 1..2 : t = 3` must refuse.
    let bad_eq_choose = r#"---- MODULE BadEqChoose ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLE s
Init == s \in SUBSET KeyEntries
Next == s' = s
Inv == (CHOOSE t \in 1..2 : t = 3) \in 1..2
====
"#;
    assert!(certify_equiv_direct("BadEqChoose", bad_eq_choose, cfg, group).is_none(), "unproven equality witness CHOOSE must refuse");

    // 6. Cyclic/non-terminating UnitOf (`TaskParent == <<2, 1>>`) must refuse.
    let cyclic_unit = r#"---- MODULE CyclicUnit ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLE s
Parent == <<2, 1>>
RECURSIVE UnitOf(_)
UnitOf(t) == IF Parent[t] # 0 THEN UnitOf(Parent[t]) ELSE t
Init == s \in SUBSET KeyEntries
Next == s' = s
Inv == \A t \in 1..2 : UnitOf(t) \in 1..2
====
"#;
    assert!(certify_equiv_direct("CyclicUnit", cyclic_unit, cfg, group).is_none(), "cyclic tail recursion must refuse");

    // 7. Non-inflationary RECURSIVE must refuse.
    let non_infl_rec = r#"---- MODULE NonInflRec ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLE s
RECURSIVE Shrink(_)
Shrink(X) == IF X = {} THEN {} ELSE Shrink(X \ {1})
Init == s \in SUBSET KeyEntries
Next == s' = s
Inv == Shrink(1..2) = {}
====
"#;
    assert!(certify_equiv_direct("NonInflRec", non_infl_rec, cfg, group).is_none(), "non-inflationary recursive operator must refuse");

    // 8. Inflationary RECURSIVE exceeding K <= 64 universe bound must refuse.
    // The filtered set must genuinely hold more than 64 elements: `n = 1`
    // would narrow to the singleton `{1}`, which is a bounded fixpoint the
    // certifier now proves.
    let huge_fix = r#"---- MODULE HugeFix ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLE s
RECURSIVE Reach(_)
Reach(X) == LET nxt == X \cup {n \in 1..70 : n > 0} IN IF nxt = X THEN X ELSE Reach(nxt)
Init == s \in SUBSET KeyEntries
Next == s' = s
Inv == 1 \in Reach({})
====
"#;
    assert!(certify_equiv_direct("HugeFix", huge_fix, cfg, group).is_none(), "fixpoint universe > 64 must refuse");

    // 9. Unbounded `clock' = clock + 1` without strict progress decrease must refuse (`clock * 2` overflows).
    let unbounded_clock = r#"---- MODULE UnboundedClock ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES s, clock
Init == s \in SUBSET KeyEntries /\ clock = 1
Next == s' = s /\ clock' = clock + 1
Inv == clock * 2 > 0
====
"#;
    assert!(certify_equiv_direct("UnboundedClock", unbounded_clock, cfg, group).is_none(), "unbounded clock increment must refuse");

    // 10. Cyclic phase DAG with `clock' = clock + 1` must refuse.
    let cyclic_dag = r#"---- MODULE CyclicDag ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES s, phase, clock
Init == s \in SUBSET KeyEntries /\ phase = "New" /\ clock = 1
Next ==
    \/ (phase = "New" /\ phase' = "Done" /\ clock' = clock + 1 /\ s' = s)
    \/ (phase = "Done" /\ phase' = "New" /\ clock' = clock + 1 /\ s' = s)
Inv == clock * 2 > 0
====
"#;
    assert!(certify_equiv_direct("CyclicDag", cyclic_dag, cfg, group).is_none(), "cyclic phase DAG must refuse");

    // 11. Unguarded adopted growth (`e \notin adopted` removed) allows unbounded pending refill -> must refuse.
    let unguarded_adopt = r#"---- MODULE UnguardedAdopt ----
EXTENDS Integers, Sequences
CONSTANTS KeyEntries
VARIABLES adopted, pending, plog, clock
Init == adopted = {} /\ pending = KeyEntries /\ plog = << >> /\ clock = 1
Next ==
    \/ (\E e \in KeyEntries : adopted' = adopted \cup {e} /\ pending' = pending \cup {e} /\ UNCHANGED <<plog, clock>>)
    \/ (\E b \in (SUBSET pending) \ {{}} : pending' = pending \ b /\ plog' = Append(plog, 1) /\ clock' = clock + 1 /\ UNCHANGED adopted)
Inv == clock * 2 > 0 /\ \A i \in 1..Len(plog) : plog[i] = 1
====
"#;
    assert!(certify_equiv_direct("UnguardedAdopt", unguarded_adopt, cfg, group).is_none(), "unguarded adopted growth must refuse");

    // 12. `SUBSET pending` without `\ {{}}` permits empty batch -> must refuse.
    let empty_batch = r#"---- MODULE EmptyBatch ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES pending, clock
Init == pending = KeyEntries /\ clock = 1
Next == \E b \in SUBSET pending : pending' = pending \ b /\ clock' = clock + 1
Inv == clock * 2 > 0
====
"#;
    assert!(certify_equiv_direct("EmptyBatch", empty_batch, cfg, group).is_none(), "possibly-empty batch shrink must refuse");

    // 13. Non-additive counter update `clock' = clock * 2` under finite set-shrink progress must refuse.
    let mul_clock = r#"---- MODULE MulClock ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES pending, phase, clock
Init == pending = KeyEntries /\ phase = "New" /\ clock = 1
Next ==
    \/ (phase = "New" /\ \E e \in pending : pending' = pending \ {e} /\ phase' = "New" /\ clock' = clock * 2)
    \/ (phase = "New" /\ phase' = "Done" /\ pending' = pending /\ clock' = clock)
Inv == clock * 2 > 0
====
"#;
    assert!(certify_equiv_direct("MulClock", mul_clock, cfg, group).is_none(), "multiplicative clock update must refuse");

    // 14. Shared-IF splitting must never conflate EXCEPT-scoped `@` across unrelated updates.
    let except_at_conflation = r#"---- MODULE ExceptAtConflation ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES s, p, q, clock
Init == s \in SUBSET KeyEntries /\ p \in [1..1 -> {"A", "B"}] /\ q \in [1..1 -> {"A", "B"}] /\ clock = 1
Next ==
    /\ s' = s
    /\ p[1] # "C" /\ q[1] # "C"
    /\ p' = [p EXCEPT ![1] = IF @ = "A" THEN "C" ELSE @]
    /\ q' = [q EXCEPT ![1] = IF @ = "A" THEN @ ELSE "C"]
    /\ clock' = clock + 1
Inv == clock * 2 > 0
====
"#;
    assert!(
        certify_equiv_direct("ExceptAtConflation", except_at_conflation, cfg, group).is_none(),
        "EXCEPT-scoped `@` conditions must not be conflated across unrelated updates"
    );

    // 15. FixSet inference must never truncate a multi-step fixpoint shape (neither 6-step nor >8-step).
    let truncated_fix_6 = r#"---- MODULE TruncatedFix6 ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES s, big
NextVal == <<2, 3, 4, 5, 6, 6>>
RECURSIVE Grow(_)
Grow(X) == LET nxt == X \cup {NextVal[x] : x \in X} IN IF nxt = X THEN X ELSE Grow(nxt)
Init == s \in SUBSET KeyEntries /\ big = Grow({1})
Next == UNCHANGED <<s, big>>
Inv == \A x \in big : (<<10, 20, 30, 40, 50>>)[x] > 0
====
"#;
    assert!(
        certify_equiv_direct("TruncatedFix6", truncated_fix_6, cfg, group).is_none(),
        "6-step fixpoint must infer full 1..6 range and reject out-of-bounds tuple indexing"
    );

    let truncated_fix_9 = r#"---- MODULE TruncatedFix9 ----
EXTENDS Integers
CONSTANTS KeyEntries
VARIABLES s, big
NextVal == <<2, 3, 4, 5, 6, 7, 8, 9, 9>>
RECURSIVE Grow(_)
Grow(X) == LET nxt == X \cup {NextVal[x] : x \in X} IN IF nxt = X THEN X ELSE Grow(nxt)
Init == s \in SUBSET KeyEntries /\ big = Grow({1})
Next == UNCHANGED <<s, big>>
Inv == \A x \in big : (<<1, 2, 3, 4, 5, 6, 7, 8>>)[x] > 0
====
"#;
    assert!(
        certify_equiv_direct("TruncatedFix9", truncated_fix_9, cfg, group).is_none(),
        "unconverged >8-step fixpoint inference must fail closed to Top"
    );
}

fn certify_typed_roots(name: &str, spec: &str, cfg: &str, init: &str, next: &str, invs: &[&str], groups: &[SymGroup]) -> Option<String> {
    let p = load_single(name, spec);
    let init_e = root_call(&p, init);
    let next_e = root_call(&p, next);
    let inv_es: Vec<Expr> = invs.iter().map(|r| root_call(&p, r)).collect();
    symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &parse_cfg(cfg).unwrap(),
        &init_e,
        &next_e,
        CheckSpec::invariants_only(&inv_es),
        groups,
    )
    .filter(|c| c.kind == ProofCertKind::EquivSymmetry)
    .map(|c| c.certificate)
}

#[test]
fn typed_str_scalarset_groups_mixed_products_string_typeok_and_accord_certify() {
    // 1. |S| = 2 Str group + x \in STRING / [T -> STRING] / [f : STRING] in TypeOK.
    let str2_spec = r#"---- MODULE StrTwoTypeOK ----
EXTENDS Naturals, Sequences
CONSTANTS KeyEntries
VARIABLES cur, map, rec, q
Init ==
  /\ cur \in KeyEntries
  /\ map = [k \in KeyEntries |-> "idle"]
  /\ rec = [owner |-> cur, tag |-> "ok"]
  /\ q = <<cur>>
Next ==
  \E k \in KeyEntries :
    /\ cur' = k
    /\ map' = [map EXCEPT ![k] = "busy"]
    /\ rec' = [rec EXCEPT !.owner = k]
    /\ q' = IF Len(q) < 2 THEN Append(q, k) ELSE <<k>>
TypeOK ==
  /\ cur \in STRING
  /\ map \in [KeyEntries -> STRING]
  /\ rec \in [owner : STRING, tag : {"ok"}]
  /\ q \in Seq(STRING)
====
"#;
    let str2_cfg = "CONSTANTS KeyEntries = {\"k1\", \"k2\"}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    let str2_groups = [SymGroup::str(vec!["k1".into(), "k2".into()])];
    let proof_str2 = certify_typed_roots("StrTwoTypeOK", str2_spec, str2_cfg, "Init", "Next", &["TypeOK"], &str2_groups)
        .expect("|S| = 2 Str group with STRING TypeOK must certify");
    assert!(proof_str2.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    assert!(proof_str2.contains("SetPred.cup (SetPred.atomPred"));
    assert!(proof_str2.contains("SetPred.group"));

    // 2. |S| = 3 Str group with symmetric k-subsets of strings.
    let str3_spec = r#"---- MODULE StrThreeQuorum ----
EXTENDS Naturals, FiniteSets
CONSTANTS Keys, Quorums
VARIABLES chosen
Init == chosen = {}
Next == \E q \in Quorums : chosen' = q
Inv == chosen \subseteq Keys /\ Cardinality(chosen) <= 2
====
"#;
    let str3_cfg = "CONSTANTS\n  Keys = {\"k1\", \"k2\", \"k3\"}\n  Quorums = {{\"k1\", \"k2\"}, {\"k1\", \"k3\"}, {\"k2\", \"k3\"}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let str3_groups = [SymGroup::str(vec!["k1".into(), "k2".into(), "k3".into()])];
    let proof_str3 = certify_typed_roots("StrThreeQuorum", str3_spec, str3_cfg, "Init", "Next", &["Inv"], &str3_groups)
        .expect("|S| = 3 Str group with symmetric k-subsets must certify");
    assert!(proof_str3.contains("Expr.powerset"));

    // 3. Mixed Model x Str product, INCLUDING same-name ModelValue {a, b} vs Str {"a", "b"}!
    let mixed_spec = r#"---- MODULE MixedModelStr ----
CONSTANTS Nodes, Keys
VARIABLES owner
Init == owner = [n \in Nodes |-> [k \in Keys |-> FALSE]]
Next == \E n \in Nodes, k \in Keys : owner' = [owner EXCEPT ![n][k] = ~@]
Inv == \A n \in Nodes : DOMAIN owner[n] = Keys /\ (\A k \in Keys : k \in STRING)
====
"#;
    let mixed_cfg = "CONSTANTS Nodes = {a, b}\n  Keys = {\"a\", \"b\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mixed_groups = [SymGroup::model(vec!["a".into(), "b".into()]), SymGroup::str(vec!["a".into(), "b".into()])];
    let proof_mixed = certify_typed_roots("MixedModelStr", mixed_spec, mixed_cfg, "Init", "Next", &["Inv"], &mixed_groups)
        .expect("mixed same-name Model x Str product must certify");
    assert!(proof_mixed.contains("abbrev GroupCount : Nat := 2"));
    // STRING SetPred must include ONLY group 1 (Str), NOT group 0 (Model)!
    assert!(proof_mixed.contains("(SetPred.group (fun g => g.val == 1))"));

    // 4. Full-retention tuple VIEW composes with Str group; omitting-var VIEW declines.
    {
        let p = load_single("StrTwoTypeOK", str2_spec);
        let init_e = root_call(&p, "Init");
        let next_e = root_call(&p, "Next");
        let inv_es = [root_call(&p, "TypeOK")];
        let cfg_parsed = parse_cfg(str2_cfg).unwrap();
        let all_vars: Vec<VarId> = (0..p.vars.len()).map(|i| VarId(i as u32)).collect();
        assert!(symmetry_view_certificate_with_typed_groups(
            &p,
            &cfg_parsed,
            &init_e,
            &next_e,
            CheckSpec::invariants_only(&inv_es),
            &str2_groups,
            &all_vars,
            init_e.span,
        )
        .is_some());
        assert!(symmetry_view_certificate_with_typed_groups(
            &p,
            &cfg_parsed,
            &init_e,
            &next_e,
            CheckSpec::invariants_only(&inv_es),
            &str2_groups,
            &all_vars[..all_vars.len() - 1],
            init_e.span,
        )
        .is_none());
    }

    // 5. AccordExec-faithful Accord_baseline__two_lockers with Str KeyEntries = {"k1", "k2"}
    //    and expanded SetEnum constant `MCTaskKeys == <<{"k1", "k2"}, {"k1", "k2"}>>`!
    let accord_str_spec = r#"---- MODULE AccordStrTwoLockers ----
EXTENDS Integers, FiniteSets, Sequences
CONSTANTS
    CmdEntries, KeyEntries, NumTasks, TaskTxns, TaskKeys, TaskParent,
    MinBatch, BlockedLimit, PAlwaysReady, PModelLoading, PAllowAdoption,
    PPartialRounds, PUpgradeOnStart, PSubmitBeforeRelease,
    PAllowUnseqIncrWithTxn, PAllowFifoAdoption, PAllowDoubleLock, PBagInterleaves

Tasks == 1..NumTasks
Entries == CmdEntries \cup KeyEntries

VARIABLES cfg, phase, pending, adopted, fifoAt, plog, loading, clock

Kinds == {"ATOMIC", "PRIORITY", "UNSEQ"}
Loads == {"SYNC", "ASYNC", "INCR"}
Phases == {"New", "Claimed", "Started", "Done"}
ConfigDomain == [kind: Kinds, load: Loads]

IsChild(t) == TaskParent[t] # 0
HoldsAcrossRuns(t) == cfg[t].load = "INCR" /\ TaskTxns[t] # {}

LegalConfigFor(t, c) ==
    /\ (c.load = "INCR" /\ c.kind = "UNSEQ" /\ TaskTxns[t] # {}) => PAllowUnseqIncrWithTxn
    /\ (c.kind = "ATOMIC" /\ IsChild(t)) =>
           /\ TaskTxns[t] \subseteq TaskTxns[TaskParent[t]]
           /\ (c.load = "SYNC") => TaskKeys[t] \subseteq TaskKeys[TaskParent[t]]

IsFifo(t) == fifoAt[t] > 0
Region(t) == IF IsFifo(t) THEN "FIFO" ELSE IF cfg[t].kind = "UNSEQ" THEN "BAG" ELSE "ORD"
FifoKey(t) == fifoAt[t] * (NumTasks + 1) + t

HoldsPos(t, e) ==
    IF e \in CmdEntries
    THEN /\ e \in TaskTxns[t]
         /\ \/ phase[t] = "Claimed"
            \/ (phase[t] = "Started" /\ HoldsAcrossRuns(t))
    ELSE e \in pending[t] /\ phase[t] \in {"Claimed", "Started"}

HoldsLock(t, e) ==
    e \in CmdEntries /\ e \in TaskTxns[t] /\ phase[t] = "Started" /\ HoldsAcrossRuns(t)

Occupies(t, e, X, A) ==
    /\ t \notin X
    /\ \/ HoldsPos(t, e)
       \/ /\ t \in A
          /\ (IF e \in CmdEntries THEN e \in TaskTxns[t] ELSE e \in pending[t])

LeastStamped(f) == CHOOSE t \in f : \A u \in f : FifoKey(t) <= FifoKey(u)

Prefix(e, X, A, L) ==
    IF (~L) /\ PModelLoading /\ e \in loading
    THEN {}
    ELSE LET occ == {t \in Tasks : Occupies(t, e, X, A)}
             f == {t \in occ : Region(t) = "FIFO"}
             o == {t \in occ : Region(t) = "ORD"}
             bag == {t \in occ : Region(t) = "BAG"}
             lk == {t \in f : HoldsLock(t, e)}
             extra == IF PBagInterleaves THEN bag ELSE {}
         IN IF lk # {} THEN {CHOOSE t \in lk : TRUE} \cup extra
            ELSE IF f # {} THEN {LeastStamped(f)} \cup extra
            ELSE IF o # {} THEN {CHOOSE t \in o : \A u \in o : t <= u} \cup extra
            ELSE bag

Leads(t, e) == t \in Prefix(e, {}, {}, FALSE)
WLeads(t, e, X) == t \in Prefix(e, X, {t}, TRUE)
Min2(a, b) == IF a < b THEN a ELSE b

NeedsAlwaysReady(t) ==
    /\ cfg[t].kind = "ATOMIC" /\ cfg[t].load # "SYNC" /\ IsChild(t)
    /\ ~(TaskKeys[t] \subseteq TaskKeys[TaskParent[t]])

AlwaysReady(t) ==
    CASE PAlwaysReady = "NEVER"     -> FALSE
      [] PAlwaysReady = "ALWAYS"    -> cfg[t].load # "SYNC"
      [] PAlwaysReady = "FIRST_RUN" -> NeedsAlwaysReady(t) /\ phase[t] # "Started"
      [] OTHER                      -> NeedsAlwaysReady(t)

Threshold(t) ==
    IF cfg[t].load = "SYNC" THEN Cardinality(pending[t])
    ELSE Min2(Cardinality(pending[t]), IF AlwaysReady(t) THEN 1 ELSE MinBatch)

LedKeys(t, X) == {e \in pending[t] : WLeads(t, e, X)}
BlockedKeys(t, X) ==
    {e \in LedKeys(t, X) : \E u \in Tasks \ (X \cup {t}) : HoldsPos(u, e)}

KeyReady(t, X) ==
    \/ Cardinality(LedKeys(t, X)) >= Threshold(t)
    \/ (cfg[t].load # "SYNC" /\ BlockedLimit > 0 /\ Cardinality(BlockedKeys(t, X)) >= BlockedLimit)

TxnReady(t, X) ==
    \A e \in TaskTxns[t] :
        WLeads(t, e, X) /\ ~\E u \in Tasks \ (X \cup {t}) : HoldsLock(u, e)

LeadsAllTxns(t) == \A e \in TaskTxns[t] : Leads(t, e)
NoForeignLock(t) == \A e \in TaskTxns[t] : ~\E u \in Tasks \ {t} : HoldsLock(u, e)

CanRun(t) ==
    /\ phase[t] \in {"Claimed", "Started"}
    /\ LeadsAllTxns(t) /\ (PAllowDoubleLock \/ NoForeignLock(t))
    /\ LET led == {e \in pending[t] : Leads(t, e)}
           blk == {e \in led : \E u \in Tasks \ {t} : HoldsPos(u, e)}
       IN \/ Cardinality(led) >= Threshold(t)
          \/ (cfg[t].load # "SYNC" /\ BlockedLimit > 0 /\ Cardinality(blk) >= BlockedLimit)

InheritedStamp(t, at) == IF fifoAt[TaskParent[t]] > 0 THEN fifoAt[TaskParent[t]] ELSE at

Setup(t) ==
    /\ phase[t] = "New"
    /\ IsChild(t) => /\ phase[TaskParent[t]] \in {"Started", "Done"}
                     /\ (cfg[t].kind = "ATOMIC") => ~PSubmitBeforeRelease
    /\ fifoAt' = IF cfg[t].kind = "ATOMIC" /\ IsChild(t)
                 THEN [fifoAt EXCEPT ![t] = InheritedStamp(t, clock)]
                 ELSE fifoAt
    /\ clock' = clock + 1
    /\ phase' = [phase EXCEPT ![t] = "Claimed"]
    /\ UNCHANGED << cfg, pending, adopted, plog, loading >>

Run(t) ==
    /\ CanRun(t)
    /\ LET firstRun == phase[t] # "Started"
           upgrade == /\ firstRun /\ PUpgradeOnStart /\ fifoAt[t] = 0
                      /\ cfg[t].load = "INCR"
                      /\ (TaskTxns[t] # {} \/ cfg[t].kind = "ATOMIC")
           led == {e \in pending[t] : Leads(t, e)}
           batches == IF pending[t] = {} THEN {{}}
                      ELSE IF PPartialRounds /\ cfg[t].load = "INCR"
                      THEN (SUBSET led) \ {{}}
                      ELSE {led}
       IN \E batch \in batches :
            LET rest == pending[t] \ batch
                fin == rest = {} \/ cfg[t].load # "INCR"
                newKids == IF PSubmitBeforeRelease
                           THEN {c \in Tasks : TaskParent[c] = t /\ phase[c] = "New" /\ cfg[c].kind = "ATOMIC"}
                           ELSE {}
                fa1 == [u \in Tasks |->
                          IF u = t /\ upgrade THEN clock
                          ELSE IF u \in newKids
                          THEN (IF fifoAt[t] > 0 THEN fifoAt[t] ELSE clock)
                          ELSE fifoAt[u]]
            IN /\ pending' = [pending EXCEPT ![t] = IF fin THEN {} ELSE rest]
               /\ fifoAt' = fa1
               /\ clock' = clock + 1
               /\ plog' = [e \in Entries |->
                             IF e \in batch \/ (e \in TaskTxns[t] /\ firstRun)
                             THEN Append(plog[e], t) ELSE plog[e]]
               /\ phase' = [u \in Tasks |->
                              IF u = t THEN (IF fin THEN "Done" ELSE "Started")
                              ELSE IF u \in newKids THEN "Claimed" ELSE phase[u]]
    /\ UNCHANGED << cfg, adopted, loading >>

LoadCompletes(e) ==
    /\ PModelLoading
    /\ e \in loading
    /\ loading' = loading \ {e}
    /\ UNCHANGED << cfg, phase, pending, adopted, fifoAt, plog, clock >>

Adopt(t, e) ==
    /\ PAllowAdoption
    /\ e \in KeyEntries /\ e \notin TaskKeys[t] /\ e \notin adopted[t]
    /\ ~(PModelLoading /\ e \in loading)
    /\ phase[t] \in {"Claimed", "Started"}
    /\ PAllowFifoAdoption \/ ~IsFifo(t)
    /\ adopted' = [adopted EXCEPT ![t] = @ \cup {e}]
    /\ pending' = [pending EXCEPT ![t] = @ \cup {e}]
    /\ UNCHANGED << cfg, phase, fifoAt, plog, loading, clock >>

TaskNext(t) == Setup(t) \/ Run(t) \/ (\E e \in KeyEntries : Adopt(t, e))
Next == (\E t \in Tasks : TaskNext(t)) \/ (\E e \in Entries : LoadCompletes(e))

Init ==
    /\ cfg \in [Tasks -> ConfigDomain]
    /\ \A t \in Tasks : LegalConfigFor(t, cfg[t])
    /\ phase = [t \in Tasks |-> "New"]
    /\ pending = [t \in Tasks |-> TaskKeys[t]]
    /\ adopted = [t \in Tasks |-> {}]
    /\ fifoAt = [t \in Tasks |-> 0]
    /\ plog = [e \in Entries |-> << >>]
    /\ loading \in (IF PModelLoading THEN SUBSET Entries ELSE {{}})
    /\ clock = 1

WaitsFor(a, b) ==
    /\ a # b
    /\ \E e \in Entries :
         /\ ~(PModelLoading /\ e \in loading)
         /\ HoldsPos(a, e)
         /\ \/ (a \notin Prefix(e,{},{},FALSE) /\ b \in Prefix(e,{},{},FALSE))
            \/ HoldsLock(b, e)

Live == {t \in Tasks : phase[t] # "Done"}

RECURSIVE EventuallyRunnable(_)
EventuallyRunnable(S) ==
    LET nxt == S \cup {t \in Live \ S : TxnReady(t, S) /\ KeyReady(t, S)}
    IN IF nxt = S THEN S ELSE EventuallyRunnable(nxt)

NoStuck == Live \subseteq EventuallyRunnable({})

Layer(t) == IF IsFifo(t) THEN 0 ELSE IF cfg[t].kind = "UNSEQ" THEN 2 ELSE 1
RankKey(t) == IF IsFifo(t) THEN FifoKey(t) ELSE IF Layer(t) = 2 THEN 0 ELSE t
RankLt(x, y) == Layer(x) < Layer(y) \/ (Layer(x) = Layer(y) /\ RankKey(x) < RankKey(y))
RankOK == \A a, b \in Tasks : WaitsFor(a, b) => RankLt(b, a)

RECURSIVE TransClose(_)
TransClose(R) ==
    LET nxt == R \cup {<<a,c>> \in Tasks \X Tasks :
                          \E b \in Tasks : <<a,b>> \in R /\ <<b,c>> \in R}
    IN IF nxt = R THEN R ELSE TransClose(nxt)

NoCycle == \A t \in Tasks : <<t,t>> \notin TransClose({<<a,b>> \in Tasks \X Tasks : WaitsFor(a,b)})

TypeOK ==
    /\ cfg \in [Tasks -> ConfigDomain]
    /\ phase \in [Tasks -> Phases]
    /\ pending \in [Tasks -> SUBSET KeyEntries]
    /\ adopted \in [Tasks -> SUBSET KeyEntries]
    /\ fifoAt \in [Tasks -> Nat]
    /\ DOMAIN plog = Entries
    /\ \A e \in Entries : \A i \in 1..Len(plog[e]) : plog[e][i] \in Tasks
    /\ clock \in Nat
    /\ loading \subseteq Entries

Inv_LockerIsFifo ==
    \A t \in Tasks : (phase[t] = "Started" /\ HoldsAcrossRuns(t)) => IsFifo(t)

Inv_LockLeads ==
    \A t \in Tasks : \A e \in Entries :
        HoldsLock(t, e) =>
            \/ (PModelLoading /\ e \in loading)
            \/ LET f == {u \in Tasks : Occupies(u, e, {}, {}) /\ Region(u) = "FIFO"}
               IN t \in f /\ LeastStamped(f) = t

Inv_OneProspectiveLocker ==
    \A e \in CmdEntries :
        ~\E t, u \in Tasks :
            /\ t # u
            /\ HoldsAcrossRuns(t) /\ e \in TaskTxns[t]
            /\ HoldsAcrossRuns(u) /\ e \in TaskTxns[u]
            /\ t \in Prefix(e,{},{},FALSE) /\ u \in Prefix(e,{},{},FALSE)

Inv_AtMostOneLock ==
    \A e \in Entries : \A t, u \in Tasks : (HoldsLock(t, e) /\ HoldsLock(u, e)) => t = u

RECURSIVE UnitOf(_)
UnitOf(t) == IF IsChild(t) /\ cfg[t].kind = "ATOMIC" THEN UnitOf(TaskParent[t]) ELSE t

Inv_Isolation ==
    \A e \in Entries :
        ~\E i, j, k \in 1..Len(plog[e]) :
            /\ i < j /\ j < k
            /\ LET a == plog[e][i] x == plog[e][j] b == plog[e][k]
               IN a # b /\ UnitOf(a) = UnitOf(b) /\ UnitOf(x) # UnitOf(a)

MCTaskTxns == <<{"c1"}, {"c1"}>>
MCTaskKeys == <<{"k1", "k2"}, {"k1", "k2"}>>
MCTaskParent == <<0, 0>>
====
"#;
    let accord_cfg = format!(
        "CONSTANTS\n  CmdEntries = {{\"c1\"}}\n  KeyEntries = {{\"k1\", \"k2\"}}\n  NumTasks = 2\n  TaskTxns <- MCTaskTxns\n  TaskKeys <- MCTaskKeys\n  TaskParent <- MCTaskParent\n  BlockedLimit = 0\n  PModelLoading = FALSE\n  PAllowAdoption = FALSE\n{ACCORD_CFG_TAIL}"
    );
    let proof_accord = certify_typed_roots("AccordStrTwoLockers", accord_str_spec, &accord_cfg, "Init", "Next", ACCORD_INVS, &str2_groups)
        .expect("Accord_baseline__two_lockers with Str KeyEntries must certify");
    for needle in [
        "namespace TlxOptimization.GeneratedEquivSymmetry",
        "Expr.groupSet",
        "Expr.chooseKeyFree",
        "Expr.fixSet",
        "Expr.iterRec",
        "theorem certificate",
        "theorem orbit_key_equivalent",
    ] {
        assert!(proof_accord.contains(needle), "missing {needle} in Accord Str certificate");
    }
}

#[test]
fn typed_str_scalarset_fail_closed_rejections() {
    let str_group = [SymGroup::str(vec!["k1".into(), "k2".into()])];
    let base_cfg = "CONSTANTS KeyEntries = {\"k1\", \"k2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // 1. Literal "k1" in Init, Next, or Inv must refuse.
    for (name, init, next, inv) in [
        ("LitInit", r#"x = "k1""#, r#"x' \in KeyEntries"#, r#"x \in KeyEntries"#),
        ("LitNext", r#"x \in KeyEntries"#, r#"x' = "k1""#, r#"x \in KeyEntries"#),
        ("LitInv", r#"x \in KeyEntries"#, r#"x' \in KeyEntries"#, r#"x # "k1" \/ x = "k1""#),
    ] {
        let spec =
            format!("---- MODULE {name} ----\nCONSTANTS KeyEntries\nVARIABLE x\nInit == {init}\nNext == {next}\nInv == {inv}\n====\n");
        assert!(certify_typed_roots(name, &spec, base_cfg, "Init", "Next", &["Inv"], &str_group).is_none(), "{name} must refuse");
    }

    // 2. .cfg scalar "k1" referenced by spec must refuse.
    let cfg_scalar_spec = r#"---- MODULE CfgStrScalar ----
CONSTANTS KeyEntries, Bad
VARIABLE x
Init == x = Bad
Next == x' \in KeyEntries
Inv == x \in KeyEntries
====
"#;
    let cfg_scalar_cfg = "CONSTANTS KeyEntries = {\"k1\", \"k2\"}\n  Bad = \"k1\"\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify_typed_roots("CfgStrScalar", cfg_scalar_spec, cfg_scalar_cfg, "Init", "Next", &["Inv"], &str_group).is_none());

    // 3. Partial string set {"k1", "other"} in SetEnum or .cfg must refuse.
    let partial_enum_spec = r#"---- MODULE PartialStrEnum ----
CONSTANTS KeyEntries
VARIABLE x
Init == x \in {"k1", "other"}
Next == x' \in KeyEntries
Inv == x \in KeyEntries \cup {"other"}
====
"#;
    assert!(certify_typed_roots("PartialStrEnum", partial_enum_spec, base_cfg, "Init", "Next", &["Inv"], &str_group).is_none());

    let partial_cfg_spec = r#"---- MODULE PartialStrCfg ----
CONSTANTS KeyEntries, Partial
VARIABLE x
Init == x \in Partial
Next == x' \in KeyEntries
Inv == x \in KeyEntries \cup Partial
====
"#;
    let partial_cfg = "CONSTANTS KeyEntries = {\"k1\", \"k2\"}\n  Partial = {\"k1\", \"other\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify_typed_roots("PartialStrCfg", partial_cfg_spec, partial_cfg, "Init", "Next", &["Inv"], &str_group).is_none());

    // 4. Colliding record field names: Record, Field, RecordSet (expr & SetPred), ExceptKey::Field.
    for (name, body) in [
        ("RecLitCollide", "Init == x \\in KeyEntries /\\ r = [k1 |-> 0]\nNext == x' \\in KeyEntries /\\ r' = r\nInv == TRUE"),
        ("RecFieldCollide", "Init == x \\in KeyEntries /\\ r = [k1 |-> 0]\nNext == x' \\in KeyEntries /\\ r' = r\nInv == r.k1 = 0"),
        (
            "RecSetPredCollide",
            "Init == x \\in KeyEntries /\\ r = [a |-> 0]\nNext == x' \\in KeyEntries /\\ r' = r\nInv == r \\in [k1 : {0}]",
        ),
        ("RecSetExprCollide", "Init == x \\in KeyEntries /\\ r \\in [k1 : {0, 1}]\nNext == x' \\in KeyEntries /\\ r' = r\nInv == TRUE"),
        (
            "RecExceptCollide",
            "Init == x \\in KeyEntries /\\ r = [k1 |-> 0]\nNext == x' \\in KeyEntries /\\ r' = [r EXCEPT !.k1 = 1]\nInv == TRUE",
        ),
    ] {
        let spec = format!("---- MODULE {name} ----\nCONSTANTS KeyEntries\nVARIABLES x, r\n{body}\n====\n");
        assert!(certify_typed_roots(name, &spec, base_cfg, "Init", "Next", &["Inv"], &str_group).is_none(), "{name} must refuse");
    }

    // 5. Len(k) on moved Str key must refuse.
    let len_spec = r#"---- MODULE StrLenKey ----
EXTENDS Sequences
CONSTANTS KeyEntries
VARIABLE x
Init == x \in KeyEntries
Next == x' \in KeyEntries
Inv == Len(x) = 2
====
"#;
    assert!(certify_typed_roots("StrLenKey", len_spec, base_cfg, "Init", "Next", &["Inv"], &str_group).is_none());

    // 6. CHOOSE k \in KeyEntries : TRUE must refuse.
    let choose_spec = r#"---- MODULE StrChooseKey ----
CONSTANTS KeyEntries
VARIABLE x
Init == x = (CHOOSE k \in KeyEntries : TRUE)
Next == x' \in KeyEntries
Inv == x \in KeyEntries
====
"#;
    assert!(certify_typed_roots("StrChooseKey", choose_spec, base_cfg, "Init", "Next", &["Inv"], &str_group).is_none());

    // 7. Cross-kind ModelValue {a, b} vs Str {"a", "b"} groupSet confusion must refuse both ways.
    let model_only_spec = r#"---- MODULE CrossKindModel ----
CONSTANTS S
VARIABLE x
Init == x \in S
Next == x' \in S
Inv == x \in S
====
"#;
    let model_cfg = "CONSTANTS S = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let str_cfg = "CONSTANTS S = {\"a\", \"b\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(
        certify_typed_roots(
            "CrossKindModel",
            model_only_spec,
            model_cfg,
            "Init",
            "Next",
            &["Inv"],
            &[SymGroup::str(vec!["a".into(), "b".into()])]
        )
        .is_none(),
        "Str group must not match ModelValue set"
    );
    assert!(
        certify_typed_roots(
            "CrossKindModel",
            model_only_spec,
            str_cfg,
            "Init",
            "Next",
            &["Inv"],
            &[SymGroup::model(vec!["a".into(), "b".into()])]
        )
        .is_none(),
        "Model group must not match Str set"
    );

    // 8. Unbounded Shape::Str { unmoved: None } (widened >32 strings) aliasing moved Str keys must refuse.
    let many_strs: String = (1..=33).map(|i| format!("\"s{i}\"")).collect::<Vec<_>>().join(", ");
    let widened_spec = format!(
        "---- MODULE WidenedStr ----\nCONSTANTS KeyEntries\nVARIABLES x, u\nInit == x \\in KeyEntries /\\ u \\in {{{many_strs}}}\nNext == x' \\in KeyEntries /\\ u' = u\nInv == x # u\n====\n"
    );
    assert!(
        certify_typed_roots("WidenedStr", &widened_spec, base_cfg, "Init", "Next", &["Inv"], &str_group).is_none(),
        "widened Shape::Str {{ unmoved: None }} must fail closed when Str group is active"
    );

    // 9. Public typed entry points certify Str groups across EquivSym and composed projection emitters.
    let p = load_single(
        "StrCertPub",
        r#"---- MODULE StrCertPub ----
CONSTANTS KeyEntries
VARIABLES x, dead
Init == x \in KeyEntries /\ dead = 0
Next == x' \in KeyEntries /\ dead' = dead
Inv == x \in KeyEntries
====
"#,
    );
    let init_e = root_call(&p, "Init");
    let next_e = root_call(&p, "Next");
    let inv_es = [root_call(&p, "Inv")];
    let view_e = Expr::new(ExprKind::Tuple(vec![Expr::new(ExprKind::Var(VarId(0)), p.vars[0].span)]), init_e.span);
    let cfg_parsed = parse_cfg(base_cfg).unwrap();
    let spec = CheckSpec::invariants_only(&inv_es);
    // No CHOOSE in this model, so choose_sym still declines.
    assert!(choose_symmetry_certificate_with_typed_groups(&p, &cfg_parsed, &init_e, &next_e, spec, &str_group).is_none());
    let dispatched = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg_parsed, &init_e, &next_e, spec, &str_group)
        .map(|c| c.certificate)
        .expect("symmetry_certificate_with_typed_groups should certify Str groups via EquivSym");
    assert!(dispatched.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    let dispatched_proj = symmetry_projection_certificate_with_typed_groups(&p, &cfg_parsed, &init_e, &next_e, spec, &str_group, &view_e)
        .expect("symmetry_projection_certificate_with_typed_groups should certify Str groups via ErasedEquiv");
    assert!(dispatched_proj.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"));
}

#[test]
fn generalized_nonempty_subsets_symmetric_choose_affine_seq_and_dom_refinement() {
    let group = &[vec!["p1".into(), "p2".into(), "p3".into()]];
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // 1. Unified non-empty subset batch shrinking across equivalent TLA+ spellings.
    for (name, next_body) in [
        ("BatchSetMinus", r#"\E B \in (SUBSET pending) \ {{}} : pending' = pending \ B /\ clock' = clock + 1"#),
        ("BatchFilterNeq", r#"\E B \in {X \in SUBSET pending : X # {}} : pending' = pending \ B /\ clock' = clock + 1"#),
        ("BatchFilterCardGe1", r#"\E B \in {X \in SUBSET pending : Cardinality(X) >= 1} : pending' = pending \ B /\ clock' = clock + 1"#),
        ("BatchGuardNeq", r#"\E B \in SUBSET pending : B # {} /\ pending' = pending \ B /\ clock' = clock + 1"#),
        ("BatchGuardCardGt0", r#"\E B \in SUBSET pending : Cardinality(B) > 0 /\ pending' = pending \ B /\ clock' = clock + 1"#),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets\nCONSTANTS Proc\nVARIABLES pending, clock\n\
             Init == pending = Proc /\\ clock = 1\n\
             Next == {next_body}\n\
             Inv == clock * 2 >= 2\n====\n"
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_some(), "{name} should certify bounded batch progress");
    }

    // Negative: filter permitting empty subset (`Cardinality(X) >= 0`) must refuse.
    let bad_batch = r#"---- MODULE BatchFilterEmptyAllowed ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES pending, clock
Init == pending = Proc /\ clock = 1
Next == \E B \in {X \in SUBSET pending : Cardinality(X) >= 0} : pending' = pending \ B /\ clock' = clock + 1
Inv == clock * 2 >= 2
====
"#;
    assert!(
        certify_equiv_direct("BatchFilterEmptyAllowed", bad_batch, cfg, group).is_none(),
        "batch filter permitting empty set must refuse"
    );

    // 2. Symmetric extremum CHOOSE (both `(x, u)` and `(u, x)` directions, reflexive guards, negated exists)
    //    and non-empty filtered-subset CHOOSE.
    for (name, inv_body) in [
        ("ChooseArgMinRev", r#"(CHOOSE x \in 1..3 : \A u \in 1..3 : f[u] >= f[x]) \in 1..3"#),
        ("ChooseArgMaxRev", r#"(CHOOSE x \in 1..3 : \A u \in 1..3 : f[u] <= f[x]) \in 1..3"#),
        ("ChooseArgMinGuarded", r#"(CHOOSE x \in 1..3 : \A u \in 1..3 : u # x => f[u] >= f[x]) \in 1..3"#),
        ("ChooseArgMinNegExists", r#"(CHOOSE x \in 1..3 : ~(\E u \in 1..3 : f[u] < f[x])) \in 1..3"#),
        ("ChooseFromNonemptyFilter", r#"\A B \in {X \in SUBSET (1..3) : X # {}} : (CHOOSE x \in B : TRUE) \in 1..3"#),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nCONSTANTS Proc\nVARIABLES p, f\n\
             Init == p \\in Proc /\\ f \\in [1..3 -> 0..2]\n\
             Next == p' \\in Proc /\\ f' = f\n\
             Inv == {inv_body}\n====\n"
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_some(), "{name} should certify");
    }

    // Negative: strict `<` / `>` extremum CHOOSE fails on ties and must refuse.
    for (name, inv_body) in [
        ("ChooseStrictGt", r#"(CHOOSE x \in 1..3 : \A u \in 1..3 : f[u] > f[x]) \in 1..3"#),
        ("ChooseStrictGuardedGt", r#"(CHOOSE x \in 1..3 : \A u \in 1..3 : u # x => f[u] > f[x]) \in 1..3"#),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nCONSTANTS Proc\nVARIABLES p, f\n\
             Init == p \\in Proc /\\ f \\in [1..3 -> 0..2]\n\
             Next == p' \\in Proc /\\ f' = f\n\
             Inv == {inv_body}\n====\n"
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_none(), "{name} must refuse");
    }

    // 3. General affine sequence-length bounds (positive & negative).
    for (name, inv_body) in [
        ("SeqShiftDown2", r#"\A l \in 2..Len(seq) : seq[l - 1] \in Proc"#),
        ("SeqShiftDown3", r#"\A l \in 3..Len(seq) : seq[l - 2] \in Proc"#),
        ("SeqGuardLtLen", r#"\A l \in 1..Len(seq) : l < Len(seq) => seq[l + 1] \in Proc"#),
        ("SeqGuardGt1", r#"\A l \in 1..Len(seq) : l > 1 => seq[l - 1] \in Proc"#),
        ("SeqFnConstructShift", r#"DOMAIN [l \in 2..Len(seq) |-> seq[l - 1]] = 2..Len(seq)"#),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nCONSTANTS Proc\nVARIABLES seq\n\
             Init == seq = <<>>\n\
             Next == (Len(seq) < 3 /\\ \\E p \\in Proc : seq' = Append(seq, p)) \\/ (Len(seq) > 0 /\\ seq' = Tail(seq))\n\
             Inv == {inv_body}\n====\n"
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_some(), "{name} should certify");
    }

    // Negative: out-of-bounds sequence indexing must still be rejected.
    for (name, inv_body) in [
        ("SeqOobPlus1", r#"\A l \in 1..Len(seq) : seq[l + 1] \in Proc"#),
        ("SeqOobMinus1", r#"\A l \in 1..Len(seq) : seq[l - 1] \in Proc"#),
        ("SeqOobMinus2From2", r#"\A l \in 2..Len(seq) : seq[l - 2] \in Proc"#),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nCONSTANTS Proc\nVARIABLES seq\n\
             Init == seq = <<>>\n\
             Next == (Len(seq) < 3 /\\ \\E p \\in Proc : seq' = Append(seq, p)) \\/ (Len(seq) > 0 /\\ seq' = Tail(seq))\n\
             Inv == {inv_body}\n====\n"
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_none(), "{name} must refuse out-of-bounds index");
    }

    // 4. Unified refined-domain set subtraction (`Dom \ Excl` refined by `l # x` and `l \notin S`).
    for (name, inv_body) in [
        (
            "DomUnionTwoElems",
            r#"\A a, b \in Proc : DOMAIN [k \in (DOMAIN f \cup {a, b}) |-> IF k = a \/ k = b THEN 0 ELSE f[k]] = DOMAIN f \cup {a, b}"#,
        ),
        (
            "DomUnionTwoFuncs",
            r#"DOMAIN [k \in (DOMAIN f \cup DOMAIN g) |-> IF k \in DOMAIN g THEN g[k] ELSE f[k]] = DOMAIN f \cup DOMAIN g"#,
        ),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nCONSTANTS Proc\nVARIABLES s1, s2, f, g\n\
             Init == s1 \\in SUBSET Proc /\\ s2 \\in SUBSET Proc /\\ f = [p \\in s1 |-> 1] /\\ g = [p \\in s2 |-> 2]\n\
             Next == UNCHANGED <<s1, s2, f, g>>\n\
             Inv == {inv_body}\n====\n"
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_some(), "{name} should certify");
    }

    // Negative: missing guard for `b` in `DOMAIN f \cup {a, b}` must refuse.
    let bad_dom_union = r#"---- MODULE DomUnionMissingGuard ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES s1, f
Init == s1 \in SUBSET Proc /\ f = [p \in s1 |-> 1]
Next == UNCHANGED <<s1, f>>
Inv == \A a, b \in Proc : DOMAIN [k \in (DOMAIN f \cup {a, b}) |-> IF k = a THEN 0 ELSE f[k]] = DOMAIN f \cup {a, b}
====
"#;
    assert!(
        certify_equiv_direct("DomUnionMissingGuard", bad_dom_union, cfg, group).is_none(),
        "undischarged residual in domain union must refuse"
    );

    // 5. General branch-scoped IF splitting beyond two conditions (previously clipped by `.take(2)`).
    let three_if_progress = r#"---- MODULE ThreeIfProgress ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES p, c1, c2, c3, phase, pending, clock
Init == p \in Proc /\ c1 \in BOOLEAN /\ c2 \in BOOLEAN /\ c3 \in BOOLEAN /\ phase = "A" /\ pending = Proc /\ clock = 1
Next ==
  \E b \in {X \in SUBSET pending : X # {}} :
    /\ phase = "A"
    /\ phase' = IF c1 THEN "B" ELSE IF c2 THEN "B" ELSE IF c3 THEN "B" ELSE "A"
    /\ pending' = IF c1 THEN pending ELSE IF c2 THEN pending ELSE IF c3 THEN pending ELSE pending \ b
    /\ clock' = clock + 1
    /\ UNCHANGED <<p, c1, c2, c3>>
Inv == clock * 2 >= 2
====
"#;
    assert!(
        certify_equiv_direct("ThreeIfProgress", three_if_progress, cfg, group).is_some(),
        "three shared IF conditions should split cleanly without a hardcoded 2-condition cap"
    );

    // 6. Nested EXCEPT `@` scoping: outer `@` domain, affine seq, and non-emptiness facts
    //    must never alias an inner EXCEPT's `@`, while single-level EXCEPT still certifies.
    let nested_except_dom = r#"---- MODULE NestedExceptAtDom ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES keys, f, g
A == [v |-> f]
B == [v |-> g]
Init == keys \in SUBSET Proc /\ f = [p \in Proc |-> 1] /\ g = [p \in keys |-> 1]
Next == UNCHANGED <<keys, f, g>>
Inv == [A EXCEPT !.v = [k \in DOMAIN @ |-> [B EXCEPT !.v = @[k]]]] = [v |-> [k \in Proc |-> [v |-> 1]]]
====
"#;
    assert!(
        certify_equiv_direct("NestedExceptAtDom", nested_except_dom, cfg, group).is_none(),
        "nested EXCEPT must not reuse outer @ domain proof for inner @ lookup"
    );

    let single_except_dom = r#"---- MODULE SingleExceptAtDom ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES keys, f, g
A == [v |-> f]
Init == keys \in SUBSET Proc /\ f = [p \in Proc |-> 1] /\ g = [p \in keys |-> 1]
Next == UNCHANGED <<keys, f, g>>
Inv == [A EXCEPT !.v = [k \in DOMAIN @ |-> @[k]]] = [v |-> [k \in Proc |-> 1]]
====
"#;
    assert!(
        certify_equiv_direct("SingleExceptAtDom", single_except_dom, cfg, group).is_some(),
        "single-level EXCEPT referencing its own @ domain must certify"
    );

    let nested_except_seq = r#"---- MODULE NestedExceptAtSeq ----
EXTENDS Naturals, Sequences
CONSTANTS Proc
VARIABLES s1, s2
A == [s |-> s1]
B == [s |-> s2]
Init == \E p \in Proc : s1 = <<p, p>> /\ s2 = <<>>
Next == UNCHANGED <<s1, s2>>
Inv == [A EXCEPT !.s = [i \in 2..Len(@) |-> [B EXCEPT !.s = @[i - 1]]]] = [s |-> [i \in 2..2 |-> [s |-> s1[1]]]]
====
"#;
    assert!(
        certify_equiv_direct("NestedExceptAtSeq", nested_except_seq, cfg, group).is_none(),
        "nested EXCEPT must not reuse outer @ affine sequence bound for inner @"
    );

    let nested_except_nonempty = r#"---- MODULE NestedExceptAtNonEmpty ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES keys, s1, s2
A == [s |-> s1]
B == [s |-> s2]
Init == keys \in SUBSET Proc /\ s1 = Proc /\ s2 = keys
Next == UNCHANGED <<keys, s1, s2>>
Inv == [A EXCEPT !.s = IF @ # {} THEN [B EXCEPT !.s = CHOOSE x \in @ : TRUE] ELSE [s |-> 0]].s # 1
====
"#;
    assert!(
        certify_equiv_direct("NestedExceptAtNonEmpty", nested_except_nonempty, cfg, group).is_none(),
        "nested EXCEPT must not reuse outer @ non-emptiness guard for inner @ CHOOSE"
    );

    // 7. Conditional grow-set progress updates across RHS-level IF, action-level IF, flipped
    //    condition polarity, idempotent union, and map-of-sets EXCEPT spellings.
    for (name, next_body) in [
        (
            "CondGrowRhsIf",
            r#"\E p \in Proc : /\ seen' = (IF p \notin seen THEN seen \cup {p} ELSE seen) /\ clock' = (IF p \notin seen THEN clock + 1 ELSE clock)"#,
        ),
        (
            "CondGrowActionIf",
            r#"\E p \in Proc : IF p \notin seen THEN (seen' = seen \cup {p} /\ clock' = clock + 1) ELSE UNCHANGED <<seen, clock>>"#,
        ),
        (
            "CondGrowFlippedIf",
            r#"\E p \in Proc : /\ seen' = (IF p \in seen THEN seen ELSE seen \cup {p}) /\ clock' = (IF p \in seen THEN clock ELSE clock + 1)"#,
        ),
        ("CondGrowIdempotentCup", r#"\E p \in Proc : /\ seen' = seen \cup {p} /\ clock' = (IF p \notin seen THEN clock + 1 ELSE clock)"#),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nCONSTANTS Proc\nVARIABLES seen, clock\n\
             Init == seen = {{}} /\\ clock = 1\n\
             Next == {next_body}\n\
             Inv == clock * 2 >= 2\n====\n"
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_some(), "{name} should certify bounded grow-set progress");
    }

    // Negative: clock incrementing even on the `p \in seen` no-op branch is unbounded and must refuse.
    let bad_cond_grow = r#"---- MODULE CondGrowUnboundedClock ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES seen, clock
Init == seen = {} /\ clock = 1
Next == \E p \in Proc : seen' = (IF p \notin seen THEN seen \cup {p} ELSE seen) /\ clock' = clock + 1
Inv == clock * 2 >= 2
====
"#;
    assert!(
        certify_equiv_direct("CondGrowUnboundedClock", bad_cond_grow, cfg, group).is_none(),
        "clock incrementing when seen does not strictly grow must refuse"
    );

    // Map-of-sets conditional grow-set (both EXCEPT-inner IF and outer IF).
    for (name, next_body) in [
        (
            "CondGrowMapInnerIf",
            r#"\E k \in 1..2, p \in Proc : /\ seen' = [seen EXCEPT ![k] = IF p \notin seen[k] THEN @ \cup {p} ELSE @] /\ clock' = (IF p \notin seen[k] THEN clock + 1 ELSE clock)"#,
        ),
        (
            "CondGrowMapOuterIf",
            r#"\E k \in 1..2, p \in Proc : /\ seen' = (IF p \notin seen[k] THEN [seen EXCEPT ![k] = @ \cup {p}] ELSE seen) /\ clock' = (IF p \notin seen[k] THEN clock + 1 ELSE clock)"#,
        ),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nCONSTANTS Proc\nVARIABLES seen, clock\n\
             Init == seen = [k \\in 1..2 |-> {{}}] /\\ clock = 1\n\
             Next == {next_body}\n\
             Inv == clock * 2 >= 2\n====\n"
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_some(), "{name} should certify map-of-sets conditional grow-set");
    }
}

#[test]
fn deterministic_enabled_and_bulleted_choose_certify_and_preserve_soundness() {
    let cfg = "CONSTANTS Person = {p1, p2}\n Elevator = {e1, e2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let group = &[vec!["p1".into(), "p2".into()]];

    // 1. Positive: `~ENABLED` / `ENABLED` over existential + multi-var EXCEPT + UNCHANGED + Or + duplicate prime + IF/CASE/=>,
    //    plus bulleted single-conjunct extremum CHOOSE witnesses (`<=` and reversed `>=`).
    let good_tla = r#"---- MODULE EnabledAndBulletedChoose ----
EXTENDS Integers
CONSTANTS Person, Elevator
VARIABLES loc, doors, busy
Dist[a, b \in 1..2] == IF a > b THEN a - b ELSE b - a
Enter(e) ==
  /\ doors[e]
  /\ \E p \in Person :
      /\ loc[p] = 1
      /\ loc' = [loc EXCEPT ![p] = 2]
      /\ busy' = [busy EXCEPT ![e] = TRUE]
      /\ UNCHANGED doors
LeaveOrReset(e) ==
  \/ (/\ doors[e]
      /\ \E p \in Person :
          /\ loc[p] = 2
          /\ loc' = [loc EXCEPT ![p] = 1]
          /\ loc' = [loc EXCEPT ![p] = 1]
          /\ [loc EXCEPT ![p] = 1] = loc'
          /\ UNCHANGED <<doors, busy>>)
  \/ (/\ ~doors[e]
      /\ busy[e]
      /\ busy' = [busy EXCEPT ![e] = FALSE]
      /\ UNCHANGED <<loc, doors>>)
CloseDoors(e) ==
  /\ ~ENABLED Enter(e)
  /\ ~ENABLED LeaveOrReset(e)
  /\ doors[e]
  /\ doors' = [doors EXCEPT ![e] = FALSE]
  /\ UNCHANGED <<loc, busy>>
OpenWithChoose ==
  /\ LET best == CHOOSE e \in Elevator :
          /\ \A e2 \in Elevator :
              /\ Dist[1, IF doors[e] THEN 1 ELSE 2] <= Dist[1, IF doors[e2] THEN 1 ELSE 2]
         worst == CHOOSE e \in Elevator :
          /\ \A e2 \in Elevator :
              /\ Dist[1, IF doors[e] THEN 1 ELSE 2] >= Dist[1, IF doors[e2] THEN 1 ELSE 2]
     IN /\ doors' = [doors EXCEPT ![best] = TRUE, ![worst] = doors[worst]]
        /\ UNCHANGED <<loc, busy>>
Init ==
  /\ loc = [p \in Person |-> 1]
  /\ doors = [e \in Elevator |-> FALSE]
  /\ busy = [e \in Elevator |-> FALSE]
Next ==
  \/ \E e \in Elevator : Enter(e)
  \/ \E e \in Elevator : LeaveOrReset(e)
  \/ \E e \in Elevator : CloseDoors(e)
  \/ OpenWithChoose
Inv ==
  /\ \A p \in Person : loc[p] \in 1..2
  /\ \A e \in Elevator : doors[e] \in BOOLEAN /\ busy[e] \in BOOLEAN
====
"#;
    assert!(
        certify_equiv_direct("EnabledAndBulletedChoose", good_tla, cfg, group).is_some(),
        "deterministic ENABLED + bulleted extremum CHOOSE should certify"
    );

    // 2. Negative: ENABLED wrapping nondeterministic `x' \in S` must fail closed.
    let nondet_tla = r#"---- MODULE EnabledNondet ----
EXTENDS Integers
CONSTANTS Person
VARIABLE loc
Step == \E p \in Person : loc' \in [Person -> 1..2]
Init == loc = [p \in Person |-> 1]
Next == (ENABLED Step) /\ loc' = loc
Inv == \A p \in Person : loc[p] \in 1..2
====
"#;
    let p_cfg = "CONSTANTS Person = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify_equiv_direct("EnabledNondet", nondet_tla, p_cfg, group).is_none());

    // 3. Negative: ENABLED with prime-dependent RHS (`loc' = loc'`) must fail closed.
    let self_prime_tla = r#"---- MODULE EnabledSelfPrime ----
EXTENDS Integers
CONSTANTS Person
VARIABLE loc
Step == loc' = loc'
Init == loc = [p \in Person |-> 1]
Next == (ENABLED Step) /\ loc' = loc
Inv == \A p \in Person : loc[p] \in 1..2
====
"#;
    assert!(certify_equiv_direct("EnabledSelfPrime", self_prime_tla, p_cfg, group).is_none());

    // 4. Negative: ENABLED with unassigned RHS prime (`loc = loc'`) must fail closed.
    let rhs_unassigned_tla = r#"---- MODULE EnabledRhsUnassigned ----
EXTENDS Integers
CONSTANTS Person
VARIABLE loc
Step == loc = loc'
Init == loc = [p \in Person |-> 1]
Next == (ENABLED Step) /\ loc' = loc
Inv == \A p \in Person : loc[p] \in 1..2
====
"#;
    assert!(certify_equiv_direct("EnabledRhsUnassigned", rhs_unassigned_tla, p_cfg, group).is_none());

    // 5. Negative: ENABLED RHS containing division by zero (`1 \div 0`) or out-of-domain FnApp
    //    must still be rejected by TotalityChecker even though `v'` is unread.
    let div_zero_tla = r#"---- MODULE EnabledDivZero ----
EXTENDS Integers
CONSTANTS Person
VARIABLES loc, tmp
Step == tmp' = (1 \div 0) /\ UNCHANGED loc
Init == loc = [p \in Person |-> 1] /\ tmp = 0
Next == (ENABLED Step) /\ UNCHANGED <<loc, tmp>>
Inv == \A p \in Person : loc[p] \in 1..2
====
"#;
    assert!(certify_equiv_direct("EnabledDivZero", div_zero_tla, p_cfg, group).is_none());

    let oob_fn_tla = r#"---- MODULE EnabledOobFn ----
EXTENDS Integers
CONSTANTS Person
VARIABLES loc, tmp
F[i \in 1..2] == i + 1
Step == tmp' = F[3] /\ UNCHANGED loc
Init == loc = [p \in Person |-> 1] /\ tmp = 0
Next == (ENABLED Step) /\ UNCHANGED <<loc, tmp>>
Inv == \A p \in Person : loc[p] \in 1..2
====
"#;
    assert!(certify_equiv_direct("EnabledOobFn", oob_fn_tla, p_cfg, group).is_none());

    // 6. Negative: ENABLED RHS containing symmetry-breaking constant `p1` must be rejected
    //    even when the assigned primed variable `tmp'` is never read again.
    let pinned_rhs_tla = r#"---- MODULE EnabledPinnedRhs ----
EXTENDS Integers
CONSTANTS Person, p1
VARIABLES loc, tmp
Step == tmp' = loc[p1] /\ UNCHANGED loc
Init == loc = [p \in Person |-> 1] /\ tmp = 1
Next == (ENABLED Step) /\ UNCHANGED <<loc, tmp>>
Inv == \A p \in Person : loc[p] \in 1..2
====
"#;
    let p_cfg_pinned = "CONSTANTS Person = {p1, p2}\n p1 = p1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(certify_equiv_direct("EnabledPinnedRhs", pinned_rhs_tla, p_cfg_pinned, group).is_none());

    // 7. Negative: `(ENABLED Can)'` inside a primed context (direct, via operator parameter, via LET,
    //    or via UNCHANGED/BoxAction subscript) must NOT be rewritten because `Interp::enabled` reads
    //    `cx.s0` even under `cx.primed()`, whereas the rewritten predicate inside Prime reads `cx.s1`.
    for (name, next_body) in [
        ("EnabledPrimedDirect", "ready' = TRUE /\\ UNCHANGED loc /\\ (ENABLED Can)'"),
        ("EnabledPrimedParam", "ready' = TRUE /\\ UNCHANGED loc /\\ PrimeIt(ENABLED Can)"),
        ("EnabledPrimedLet", "LET e == ENABLED Can IN ready' = TRUE /\\ UNCHANGED loc /\\ e'"),
        ("EnabledUnchangedSub", "ready' = TRUE /\\ UNCHANGED loc /\\ UNCHANGED (ENABLED Can)"),
        ("EnabledBoxSub", "[ready' = TRUE /\\ UNCHANGED loc]_(ENABLED Can)"),
        ("EnabledNested", "ready' = TRUE /\\ UNCHANGED loc /\\ ENABLED (ENABLED Can)"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nCONSTANTS Person\nVARIABLES loc, ready\n\
             Can == ready /\\ ready' = FALSE\n\
             PrimeIt(x) == x'\n\
             Init == loc = [p \\in Person |-> FALSE] /\\ ready = FALSE\n\
             Next == {next_body}\n\
             Inv == ready \\in BOOLEAN /\\ \\A p \\in Person : loc[p] \\in BOOLEAN\n====\n"
        );
        assert!(certify_equiv_direct(name, &tla, p_cfg, group).is_none(), "{name} must refuse ENABLED in primed/subscript/nested context");
    }

    // 8. Negative: `ENABLED` inside `Init` (either between assignments or after all assignments)
    //    must NOT be rewritten because `Init` has no current state (`cx.s0 = None`).
    for (name, init_body) in [
        ("EnabledInitPartial", "loc = [p \\in Person |-> FALSE] /\\ ENABLED (ready' = TRUE) /\\ ready = FALSE"),
        ("EnabledInitComplete", "loc = [p \\in Person |-> FALSE] /\\ ready = FALSE /\\ ENABLED (ready' = TRUE)"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nCONSTANTS Person\nVARIABLES loc, ready\n\
             Init == {init_body}\n\
             Next == ready' = ~ready /\\ UNCHANGED loc\n\
             Inv == ready \\in BOOLEAN /\\ \\A p \\in Person : loc[p] \\in BOOLEAN\n====\n"
        );
        assert!(certify_equiv_direct(name, &tla, p_cfg, group).is_none(), "{name} must refuse ENABLED in Init");
    }

    // 9. Positive: unprimed `ENABLED Can` on the RHS of a primed assignment (`ready' = ENABLED Can`)
    //    evaluates against `cx.s0` (`!cx.primed`) and certifies cleanly.
    let rhs_enabled_tla = r#"---- MODULE EnabledUnprimedRhs ----
CONSTANTS Person
VARIABLES loc, ready
Can == ready /\ ready' = FALSE
Init == loc = [p \in Person |-> FALSE] /\ ready = FALSE
Next == ready' = (ENABLED Can) /\ UNCHANGED loc
Inv == ready \in BOOLEAN /\ \A p \in Person : loc[p] \in BOOLEAN
====
"#;
    assert!(
        certify_equiv_direct("EnabledUnprimedRhs", rhs_enabled_tla, p_cfg, group).is_some(),
        "unprimed ENABLED on RHS of assignment should certify"
    );
}

#[test]
fn bool_tag_record_correlation_and_exact_record_set_domain_soundness() {
    let cfg = "CONSTANTS Person = {p1, p2}\n Elevator = {e1, e2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let group = &[vec!["p1".into(), "p2".into()]];

    // 1. Positive: boolean-tag record correlation (`~st[p].waiting => st[p].loc \in 1..2`) +
    //    exact `RecordSet`-domain `FnConstruct` (`CanServe[e, c]`), across both nested `EXCEPT`
    //    and chained `![p].waiting` syntactic perturbations.
    for (name, call_upd) in [
        ("BoolTagNestedExcept", "st' = [st EXCEPT ![p] = [@ EXCEPT !.waiting = TRUE]]"),
        ("BoolTagFieldExcept", "st' = [st EXCEPT ![p].waiting = TRUE]"),
    ] {
        let spec = format!(
            r#"---- MODULE {name} ----
EXTENDS Integers
CONSTANTS Person, Elevator
VARIABLES st, calls
Floor == 1..2
Dir == {{"Up", "Down"}}
Call == [floor : Floor, dir : Dir]
GetDir[a, b \in Floor] == IF b > a THEN "Up" ELSE "Down"
CanServe[e \in Elevator, c \in Call] == c.floor \in Floor /\ e \in Elevator
Init ==
  /\ st \in [Person -> [loc : Floor, dest : Floor, waiting : {{FALSE}}]]
  /\ calls = {{}}
CallElev(p) ==
  /\ ~st[p].waiting
  /\ LET c == [floor |-> st[p].loc, dir |-> GetDir[st[p].loc, st[p].dest]]
     IN /\ calls' = IF \E e \in Elevator : CanServe[e, c] THEN calls \cup {{c}} ELSE calls
        /\ {call_upd}
Board(e) ==
  /\ st' = [p \in Person |-> IF p \in {{q \in Person : st[q].waiting}} THEN [st[p] EXCEPT !.loc = e] ELSE st[p]]
  /\ UNCHANGED calls
Exit(e) ==
  /\ st' = [p \in Person |-> IF st[p].loc = e THEN [st[p] EXCEPT !.loc = 1, !.waiting = FALSE] ELSE st[p]]
  /\ UNCHANGED calls
Next ==
  \/ \E p \in Person : CallElev(p)
  \/ \E e \in Elevator : Board(e)
  \/ \E e \in Elevator : Exit(e)
Inv == \A c \in calls : c \in Call
====
"#
        );
        assert!(certify_equiv_direct(name, &spec, cfg, group).is_some(), "{name} should certify");
    }

    // 2. Negative: mutating Exit so `waiting = FALSE` without resetting `loc` to `Floor` breaks
    //    `~st[p].waiting => st[p].loc \in Floor` and must fail closed.
    let broken_corr_tla = r#"---- MODULE BrokenBoolTag ----
EXTENDS Integers
CONSTANTS Person, Elevator
VARIABLES st, calls
Floor == 1..2
Dir == {"Up", "Down"}
Call == [floor : Floor, dir : Dir]
GetDir[a, b \in Floor] == IF b > a THEN "Up" ELSE "Down"
Init ==
  /\ st \in [Person -> [loc : Floor, dest : Floor, waiting : {FALSE}]]
  /\ calls = {}
CallElev(p) ==
  /\ ~st[p].waiting
  /\ calls' = calls \cup {[floor |-> st[p].loc, dir |-> GetDir[st[p].loc, st[p].dest]]}
  /\ st' = [st EXCEPT ![p] = [@ EXCEPT !.waiting = TRUE]]
Board(e) ==
  /\ st' = [p \in Person |-> IF st[p].waiting THEN [st[p] EXCEPT !.loc = e] ELSE st[p]]
  /\ UNCHANGED calls
BadExit(e) ==
  /\ st' = [p \in Person |-> IF st[p].loc = e THEN [st[p] EXCEPT !.waiting = FALSE] ELSE st[p]]
  /\ UNCHANGED calls
Next ==
  \/ \E p \in Person : CallElev(p)
  \/ \E e \in Elevator : Board(e)
  \/ \E e \in Elevator : BadExit(e)
Inv == \A c \in calls : c \in Call
====
"#;
    assert!(
        certify_equiv_direct("BrokenBoolTag", broken_corr_tla, cfg, group).is_none(),
        "broken boolean-tag correlation must fail closed"
    );

    // 3. Negative: non-exact `SetEnum` of records `{[a |-> 1, b |-> 1], [a |-> 2, b |-> 2]}` must NOT
    //    be treated as an exact `RecordSet` domain (otherwise applying to `[a |-> 1, b |-> 2]` would error).
    let non_exact_rec_dom = r#"---- MODULE NonExactRecDom ----
EXTENDS Integers
CONSTANTS Person
VARIABLE x
PartialFn[r \in {[a |-> 1, b |-> 1], [a |-> 2, b |-> 2]}] == r.a
Init == x \in [Person -> [a : 1..2, b : 1..2]]
Next == \E p \in Person : PartialFn[x[p]] \in 1..2 /\ x' = x
Inv == \A p \in Person : x[p].a \in 1..2
====
"#;
    let p_cfg = "CONSTANTS Person = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(
        certify_equiv_direct("NonExactRecDom", non_exact_rec_dom, p_cfg, group).is_none(),
        "non-exact record SetEnum domain must fail closed"
    );
}

#[test]
fn keyed_shapes_and_product_groups_certify_via_equiv_sym() {
    let keyed_cfg = include_str!("../../../proofs/symmetry/Keyed.cfg");
    let proc_group = [vec!["p1".into(), "p2".into(), "p3".into()]];

    let keyed_proof = certify("Keyed", include_str!("../../../proofs/symmetry/Keyed.tla"), keyed_cfg, &proc_group).unwrap();
    for needle in [
        "namespace TlxOptimization.GeneratedEquivSymmetry",
        "EquivRule.Model",
        "theorem orbit_key_equivalent",
        "theorem counterexample_lifts",
        "theorem deadlock_preserved",
    ] {
        assert!(keyed_proof.contains(needle), "Keyed.tla missing {needle}");
    }
    assert!(!keyed_proof.contains("sorry"));

    let slot_proof = certify(
        "ScalarSlot",
        include_str!("../../../proofs/symmetry/ScalarSlot.tla"),
        include_str!("../../../proofs/symmetry/ScalarSlot.cfg"),
        &proc_group,
    )
    .unwrap();
    for needle in ["namespace TlxOptimization.GeneratedEquivSymmetry", "abbrev GroupCount : Nat := 1", "theorem orbit_key_equivalent"] {
        assert!(slot_proof.contains(needle), "ScalarSlot.tla missing {needle}");
    }

    let prod_proof = certify(
        "ProductSets",
        include_str!("../../../proofs/symmetry/ProductSets.tla"),
        include_str!("../../../proofs/symmetry/ProductSets.cfg"),
        &[vec!["c1".into(), "c2".into()], vec!["s1".into(), "s2".into()]],
    )
    .unwrap();
    for needle in [
        "namespace TlxOptimization.GeneratedEquivSymmetry",
        "abbrev GroupCount : Nat := 2",
        "theorem orbit_key_equivalent",
        "theorem deadlock_preserved",
    ] {
        assert!(prod_proof.contains(needle), "ProductSets.tla missing {needle}");
    }

    let multi_write = r#"---- MODULE MultiWrite ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE pc
Init == pc = [p \in Proc |-> 0]
Swap(p, q) == pc' = [pc EXCEPT ![p] = pc[q], ![q] = pc[p]]
Reset == pc = [p \in Proc |-> 1] /\ pc' = [p \in Proc |-> 0]
Next == (\E p, q \in Proc : Swap(p, q)) \/ Reset
Inv == \A p \in Proc : pc[p] \in {0, 1}
====
"#;
    let mw_cfg = "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mw_proof = certify("MultiWrite", multi_write, mw_cfg, &proc_group).unwrap();
    assert!(mw_proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    assert!(mw_proof.contains("theorem orbit_key_equivalent"));

    let mixed_card = r#"---- MODULE MixedCard ----
EXTENDS Naturals, FiniteSets
CONSTANT Proc
VARIABLE S
Init == S = Proc \cup {0}
Next == UNCHANGED S
Inv == Cardinality(S) = 3
====
"#;
    let mc_cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mc_proof = certify("MixedCard", mixed_card, mc_cfg, &[vec!["p1".into(), "p2".into()]]).unwrap();
    assert!(mc_proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
}

#[test]
fn keyed_soundness_refusals_and_ambiguous_updates_fail_closed() {
    let spec = include_str!("../../../proofs/symmetry/Keyed.tla");
    let keyed_cfg = include_str!("../../../proofs/symmetry/Keyed.cfg");
    let proc_group = [vec!["p1".into(), "p2".into(), "p3".into()]];

    // Unsound CHOOSE, type-unsafe integer comparisons on keys, and primed-variable invariants must refuse.
    for changed in [
        spec.replace("![p].n = @ + 1", "![p].n = @ + 1, ![CHOOSE q \\in Proc : TRUE].done = TRUE"),
        spec.replace("pc[p].n <= Limit", "pc[p].n <= Limit /\\ (CHOOSE q \\in Proc : TRUE) = p"),
        spec.replace("audit[p] = audit[q]", "pc' = pc"),
        spec.replace("![p].n = @ + 1", "![p].n = p"),
        spec.replace("![p].n = @ + 1", "![p].n = @ + 1, ![p].done = pc'[p].done"),
    ] {
        assert!(certify("Keyed", &changed, keyed_cfg, &proc_group).is_none(), "accepted {changed}");
    }

    // Storing keys in `audit` (only compared with `=` and `\in Nat`, never `<=`) and multi-actor partial
    // field patches certify cleanly via GeneratedEquivSymmetry.
    for changed in [
        spec.replace("audit' = [audit EXCEPT ![p] = 1]", "audit' = [audit EXCEPT ![p] = p]"),
        spec.replace("![p] = [n |-> 0, done |-> FALSE]", "![p].n = 0, ![q].done = FALSE"),
    ] {
        let proof = certify("Keyed", &changed, keyed_cfg, &proc_group).expect("equiv should certify");
        assert!(proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    }

    // Overlapping product groups must refuse.
    assert!(certify(
        "ProductSets",
        include_str!("../../../proofs/symmetry/ProductSets.tla"),
        include_str!("../../../proofs/symmetry/ProductSets.cfg"),
        &[vec!["c1".into(), "c2".into()], vec!["c2".into(), "s2".into()]],
    )
    .is_none());

    // Two-key record set certifies via GeneratedEquivSymmetry.
    let two_key_rec = r#"---- MODULE TwoKeyRec ----
CONSTANT P
VARIABLE msgs
Init == msgs = {}
Next == \E p, q \in P : msgs' = msgs \cup {[from |-> p, to |-> q]}
Inv == TRUE
====
"#;
    let two_key_cfg = "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let two_key_proof = certify("TwoKeyRec", two_key_rec, two_key_cfg, &proc_group).expect("should certify two-key record set");
    assert!(two_key_proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));

    // Unused group in product must refuse.
    assert!(certify("Keyed", spec, keyed_cfg, &[vec!["p1".into(), "p2".into(), "p3".into()], vec!["x1".into(), "x2".into()]]).is_none());

    // Membership update with extra primed equalities referencing unsound CHOOSE must refuse.
    let ambig_cfg = "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let ambig = r#"---- MODULE AmbiguousMembership ----
CONSTANT Proc
VARIABLES x, flag
Pick == CHOOSE q \in Proc : flag \/ q /= (CHOOSE r \in Proc : TRUE)
Init == x \in Proc /\ flag = FALSE
Next == (x' \in Proc /\ x' = x /\ x' = Pick /\ flag' = TRUE) \/ UNCHANGED <<x, flag>>
Inv == ~flag
====
"#;
    assert!(
        certify("AmbiguousMembership", ambig, ambig_cfg, &proc_group).is_none(),
        "x' \\in Proc /\\ x' = x /\\ x' = Pick must never drop the extra primed equalities"
    );
    let with_unchanged = ambig.replace("x' = x /\\ x' = Pick", "UNCHANGED x /\\ x' = Pick");
    assert!(
        certify("AmbiguousMembership", &with_unchanged, ambig_cfg, &proc_group).is_none(),
        "x' \\in Proc /\\ UNCHANGED x /\\ x' = Pick must refuse"
    );

    // Mixed map fixed-entry nested EXCEPT must check inner path.
    let bad_nested = r#"---- MODULE MixedNestedBad ----
CONSTANT Proc
VARIABLE m
Pick == CHOOSE q \in Proc : TRUE
Init == m = [x \in Proc \cup {"fixed"} |-> <<0, 0>>]
Next == \E p \in Proc :
          \/ m[p][1] = 0 /\ m' = [m EXCEPT ![p] = <<1, 0>>]
          \/ m[p][1] = 1 /\ m' = [m EXCEPT !["fixed"][IF p = Pick THEN 1 ELSE 2] = 1]
Inv == m["fixed"][2] = 0
====
"#;
    assert!(
        certify("MixedNestedBad", bad_nested, ambig_cfg, &proc_group).is_none(),
        "mixed map fixed-entry EXCEPT with key/CHOOSE-dependent inner index must refuse"
    );
    let good_nested = bad_nested.replace("[IF p = Pick THEN 1 ELSE 2]", "[1]");
    let nested_proof =
        certify("MixedNestedBad", &good_nested, ambig_cfg, &proc_group).expect("key-free nested fixed-entry EXCEPT should certify");
    assert!(nested_proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
}

#[test]
fn opaque_string_scalarsets_certify_keyed_fixtures_and_refuse_collisions() {
    let str_group = [SymGroup::str(vec!["p1".into(), "p2".into(), "p3".into()])];
    let keyed_cfg = "CONSTANTS Proc = {\"p1\", \"p2\", \"p3\"}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let proof =
        certify_typed_roots("Keyed", include_str!("../../../proofs/symmetry/Keyed.tla"), keyed_cfg, "Init", "Next", &["Inv"], &str_group)
            .expect("Keyed.tla with Str scalarset should certify via EquivSymCertificate");
    assert!(proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    assert!(proof.contains("theorem orbit_key_equivalent"));

    // Mixed ModelValue x Str product certifies via EquivSymCertificate.
    let prod_groups = [SymGroup::model(vec!["c1".into(), "c2".into()]), SymGroup::str(vec!["s1".into(), "s2".into()])];
    let prod_cfg = "CONSTANTS Client = {c1, c2}\n  Server = {\"s1\", \"s2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let prod_proof = certify_typed_roots(
        "ProductSets",
        include_str!("../../../proofs/symmetry/ProductSets.tla"),
        prod_cfg,
        "Init",
        "Next",
        &["Inv"],
        &prod_groups,
    )
    .expect("mixed Model x Str product should certify via EquivSymCertificate");
    assert!(prod_proof.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    assert!(prod_proof.contains("abbrev GroupCount : Nat := 2"));

    // Negative fail-closed checks: moved string literal in guard/leaf, colliding record field in
    // FixedRecord, RecordSet, and core record, plus unbounded STRING must all refuse.
    let base_cfg = "CONSTANT Key = {\"k1\", \"k2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let k_group = [SymGroup::str(vec!["k1".into(), "k2".into()])];
    for (name, spec) in [
        (
            "KeyedStrLitGuard",
            "---- MODULE KeyedStrLitGuard ----\nEXTENDS Naturals\nCONSTANT Key\nVARIABLE m\n\
             Init == m = [k \\in Key |-> 0]\n\
             Next == \\E k \\in Key : m[k] = 0 /\\ m' = [m EXCEPT ![k] = IF k = \"k1\" THEN 1 ELSE 2]\n\
             Inv == \\A k \\in Key : m[k] <= 2\n====\n",
        ),
        (
            "KeyedStrLitLeaf",
            "---- MODULE KeyedStrLitLeaf ----\nEXTENDS Naturals\nCONSTANT Key\nVARIABLES m, tag\n\
             Init == m = [k \\in Key |-> 0] /\\ tag = \"ok\"\n\
             Next == \\E k \\in Key : m' = [m EXCEPT ![k] = 1] /\\ tag' = \"k1\"\n\
             Inv == \\A k \\in Key : m[k] <= 1\n====\n",
        ),
        (
            "KeyedFixedRecCollide",
            "---- MODULE KeyedFixedRecCollide ----\nEXTENDS Naturals\nCONSTANT Key\nVARIABLE r\n\
             Init == r = [k1 |-> [k \\in Key |-> 0], ok |-> 0]\n\
             Next == \\E k \\in Key : r' = [r EXCEPT !.k1[k] = 1]\n\
             Inv == \\A k \\in Key : r.k1[k] <= 1\n====\n",
        ),
        (
            "KeyedRecSetCollide",
            "---- MODULE KeyedRecSetCollide ----\nEXTENDS Naturals\nCONSTANT Key\nVARIABLE msgs\n\
             Init == msgs = {}\n\
             Next == \\E k \\in Key : msgs' = msgs \\cup {[k1 |-> k, tag |-> 0]}\n\
             Inv == TRUE\n====\n",
        ),
        (
            "KeyedCoreRecCollide",
            "---- MODULE KeyedCoreRecCollide ----\nEXTENDS Naturals\nCONSTANT Key\nVARIABLES m, c\n\
             Init == m = [k \\in Key |-> 0] /\\ c = [k1 |-> 0]\n\
             Next == \\E k \\in Key : m' = [m EXCEPT ![k] = 1] /\\ c' = [c EXCEPT !.k1 = 1]\n\
             Inv == c.k1 <= 1\n====\n",
        ),
        (
            "KeyedUnboundedString",
            "---- MODULE KeyedUnboundedString ----\nEXTENDS Naturals\nCONSTANT Key\nVARIABLES m, s\n\
             Init == m = [k \\in Key |-> 0] /\\ s \\in {\"s1\", \"s2\", \"s3\", \"s4\", \"s5\", \"s6\", \"s7\", \"s8\", \"s9\", \"s10\", \"s11\", \"s12\", \"s13\", \"s14\", \"s15\", \"s16\", \"s17\", \"s18\", \"s19\", \"s20\", \"s21\", \"s22\", \"s23\", \"s24\", \"s25\", \"s26\", \"s27\", \"s28\", \"s29\", \"s30\", \"s31\", \"s32\", \"s33\"}\n\
             Next == \\E k \\in Key : m' = [m EXCEPT ![k] = 1] /\\ s' = s\n\
             Inv == s \\in STRING\n====\n",
        ),
    ] {
        assert!(certify_typed_roots(name, spec, base_cfg, "Init", "Next", &["Inv"], &k_group).is_none(), "{name} must fail closed");
    }
}

#[test]
fn int_scalarset_unreachable_branches_decline_invalid_sorts_and_certify_valid_sorts() {
    use super::{
        partial_equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
        temporal_symmetry_certificate_with_typed_groups_and_layout, unobserved_projection_with_spec, verify_lean, SAFETY_THEOREMS,
    };
    use tlx_sema::optimize::{subgroup_symmetry_certificate_with_spec_and_layout_with_oracle, SymSubgroup, TemporalSpec};

    let int_group = [SymGroup::int(vec![1, 2, 3])];
    let int_subgroup = SymSubgroup { groups: int_group.to_vec(), generators: vec![vec![vec![1, 2, 0]]] };
    let int_cfg = "CONSTANT Proc = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    // 1. Negative sort-separation counterexamples: unreachable IF/CASE/Implies/And/Or/EXCEPT
    //    arms that violate `EquivSymCertificate.lean` `checkModelSorts` MUST cleanly decline
    //    across total, partial, subgroup, and temporal Int-scalarset certification.
    let bad_specs = [
        ("IntUnreachIfThen", "(IF flag = 1 THEN 0 ELSE owner) \\in Proc"),
        ("IntUnreachIfElse", "(IF flag = 0 THEN owner ELSE 0) \\in Proc"),
        ("IntUnreachIfBottomArith", "(IF flag = 1 THEN flag + 1 ELSE owner) \\in Proc"),
        ("IntUnreachCaseArm", "CASE flag = 1 -> owner < 2 [] OTHER -> owner \\in Proc"),
        ("IntUnreachCaseOther", "CASE flag = 0 -> owner \\in Proc [] OTHER -> owner < 2"),
        ("IntUnreachCaseExpr", "(CASE flag = 1 -> 0 [] OTHER -> owner) \\in Proc"),
        ("IntUnreachImplArith", "flag = 1 => owner + 1 = 2"),
        ("IntUnreachImplBottomPlusKey", "flag = 1 => flag + owner = 2"),
        ("IntUnreachOwnerEmptyImpl", "owner \\in {} => owner + 1 = 2"),
        ("IntUnreachAndCmp", "(flag = 1 /\\ owner < 2) \\/ owner \\in Proc"),
        ("IntUnreachOrCmp", "flag = 0 \\/ owner < 2"),
        ("IntAbsentExceptKey", "([m EXCEPT ![0] = owner])[1] = 0"),
    ];
    for (name, inv_expr) in bad_specs {
        let spec = format!(
            "---- MODULE {name} ----\n\
             EXTENDS Naturals\n\
             CONSTANT Proc\n\
             VARIABLES flag, owner, m\n\
             Init == flag = 0 /\\ owner \\in Proc /\\ m = [i \\in 1..2 |-> 0]\n\
             Next == UNCHANGED <<flag, owner, m>>\n\
             Inv == {inv_expr}\n\
             ====\n"
        );
        let p = load_single(name, &spec);
        let cfg = parse_cfg(int_cfg).unwrap();
        let init = root_call(&p, "Init");
        let next = root_call(&p, "Next");
        let inv = [root_call(&p, "Inv")];
        let check_spec = CheckSpec::invariants_only(&inv);
        assert!(
            symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, check_spec, &int_group).is_none(),
            "{name}: total Int scalarset certification must decline invalid sort"
        );
        assert!(
            partial_equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                &p, &cfg, &init, &next, check_spec, &int_group, None,
            )
            .is_none(),
            "{name}: partial Int scalarset certification must decline invalid sort"
        );
        assert!(
            subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(&p, &cfg, &init, &next, check_spec, &int_subgroup, None)
                .is_none(),
            "{name}: subgroup Int scalarset certification must decline invalid sort"
        );
        let temporal = TemporalSpec { state_atoms: &inv, action_atoms: &[], fairness: &[] };
        assert!(
            temporal_symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::default(), temporal, &int_group)
                .is_none(),
            "{name}: temporal Int scalarset certification must decline invalid sort"
        );
    }

    // 2. Non-regression when `!has_int_groups()`: ModelValue scalarsets and dead-variable
    //    erasure (`is_provably_infallible`) continue pruning unreachable branches normally.
    let mv_spec = r#"---- MODULE MvUnreachPrune ----
EXTENDS Naturals
CONSTANT Proc
VARIABLES flag, owner
Init == flag = 0 /\ owner \in Proc
Next == UNCHANGED <<flag, owner>>
Inv ==
  /\ (IF flag = 1 THEN 1 \div flag ELSE owner) \in Proc
  /\ (CASE flag = 1 -> (1 \div flag) = 0 [] OTHER -> owner \in Proc)
====
"#;
    let mv_cfg = "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mv_group = [SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()])];
    let mv_cert = certify_typed_roots("MvUnreachPrune", mv_spec, mv_cfg, "Init", "Next", &["Inv"], &mv_group)
        .expect("ModelValue scalarset must keep pruning unreachable branches");
    assert!(mv_cert.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));

    let erase_spec = r#"---- MODULE EraseUnreachPrune ----
EXTENDS Naturals
VARIABLES flag, dead
Init == flag = 0 /\ dead = 0
Next ==
  /\ flag' = 0
  /\ dead' = IF flag = 1 THEN 1 \div flag ELSE (CASE flag = 1 -> 1 \div flag [] OTHER -> dead)
Inv == flag = 0
====
"#;
    let erase_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let ep = load_single("EraseUnreachPrune", erase_spec);
    let ecfg = parse_cfg(erase_cfg).unwrap();
    let einit = root_call(&ep, "Init");
    let enext = root_call(&ep, "Next");
    let einv = [root_call(&ep, "Inv")];
    assert!(
        unobserved_projection_with_spec(&ep, &ecfg, &einit, &enext, CheckSpec::invariants_only(&einv)).is_some(),
        "dead-variable erasure must keep pruning unreachable IF/CASE branches"
    );

    // 3. Positive Int scalarset test: unreachable branches that respect Int key sorts still
    //    certify cleanly and pass Lean 4 kernel checking + `#print axioms`.
    let good_spec = r#"---- MODULE IntUnreachValidSorts ----
EXTENDS Naturals
CONSTANT Proc
VARIABLES flag, owner
Init == flag = 0 /\ owner \in Proc
Next == flag' = 0 /\ owner' \in Proc
Inv ==
  /\ (IF flag = 1 THEN owner ELSE owner) \in Proc
  /\ (CASE flag = 1 -> owner = owner [] OTHER -> owner \in Proc)
  /\ (flag = 1 => owner \in Proc)
====
"#;
    let gp = load_single("IntUnreachValidSorts", good_spec);
    let gcfg = parse_cfg(int_cfg).unwrap();
    let ginit = root_call(&gp, "Init");
    let gnext = root_call(&gp, "Next");
    let ginv = [root_call(&gp, "Inv")];
    let cert = symmetry_certificate_with_typed_groups_and_layout(&gp, &gcfg, &ginit, &gnext, CheckSpec::invariants_only(&ginv), &int_group)
        .expect("sort-respecting unreachable Int scalarset branches must still certify");
    assert!(cert.certificate.contains("theorem sorts_valid"));
    let mut theorems = SAFETY_THEOREMS.to_vec();
    theorems.push("sorts_valid");
    verify_lean("int-unreach-valid-sorts", &cert.certificate, &theorems);

    // 4. Default-stack stack-safety regression: a flat 512-invariant list produces a 512-deep
    //    left-nested `Form.conj` chain; sort validation (parse, eval, and drop) must handle it
    //    without overflowing the default 2 MiB test thread stack.
    let flat_spec = r#"---- MODULE IntFlatInvList ----
EXTENDS Naturals
CONSTANT Proc
VARIABLES flag, owner
Init == flag = 0 /\ owner \in Proc
Next == flag' = 0 /\ owner' \in Proc
Inv == owner \in Proc
BadInv == (IF flag = 1 THEN 0 ELSE owner) \in Proc
====
"#;
    let fp = load_single("IntFlatInvList", flat_spec);
    let fcfg = parse_cfg(int_cfg).unwrap();
    let finit = root_call(&fp, "Init");
    let fnext = root_call(&fp, "Next");
    let finv = root_call(&fp, "Inv");
    let many_ok: Vec<Expr> = std::iter::repeat_n(finv.clone(), 512).collect();
    let many_cert =
        symmetry_certificate_with_typed_groups_and_layout(&fp, &fcfg, &finit, &fnext, CheckSpec::invariants_only(&many_ok), &int_group)
            .expect("512 flat valid invariants on Int scalarset must certify on default thread stack");
    assert!(many_cert.certificate.contains("theorem sorts_valid"));

    let mut many_bad = many_ok;
    many_bad[0] = root_call(&fp, "BadInv");
    assert!(
        symmetry_certificate_with_typed_groups_and_layout(&fp, &fcfg, &finit, &fnext, CheckSpec::invariants_only(&many_bad), &int_group)
            .is_none(),
        "512 flat invariants containing an unreachable Int-sort mismatch must cleanly decline on default thread stack"
    );
}

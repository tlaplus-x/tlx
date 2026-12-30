//! End-to-end integration tests for Lean-certified temporal symmetry
//! (`GeneratedTemporalSymmetry` and `GeneratedTemporalSubgroupSymmetry`) and
//! recorded quotient liveness checking with finite-orbit concrete lasso unrolling.

use std::time::Duration;

fn run(spec: &str, cfg: &str, args: &[&str], env: &[(&str, &str)]) -> tlx_testkit::cli::Run {
    let dir = tlx_testkit::TempDir::with_spec("temporal-sym", spec, cfg);
    tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla"])
        .args(args)
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .envs(env.iter().copied())
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run()
}

fn read_single_lean(proof_dir: &std::path::Path) -> String {
    let entries: Vec<_> = std::fs::read_dir(proof_dir).unwrap().map(|e| e.unwrap().path().join("Optimization.lean")).collect();
    assert_eq!(entries.len(), 1, "expected 1 certificate under {}, found {entries:?}", proof_dir.display());
    std::fs::read_to_string(&entries[0]).unwrap()
}

const MODEL_SPEC: &str = r#"---- MODULE Spec ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT Proc
VARIABLE pc

Init == pc = [p \in Proc |-> 0]
Step == \E p \in Proc : pc[p] < 2 /\ pc' = [pc EXCEPT ![p] = @ + 1]
Next == Step \/ UNCHANGED pc
Spec == Init /\ [][Next]_pc /\ WF_pc(Step)

StateOk == \A p \in Proc : pc[p] <= 2
ActOk == \A p \in Proc : pc'[p] >= pc[p]

PassEventually == <>(\A p \in Proc : pc[p] = 2)
PassEventuallyAlways == <>[](\A p \in Proc : pc[p] = 2)
PassInfOften == []<>(\E p \in Proc : pc[p] = 2)
FailInfOften == []<>(\A p \in Proc : pc[p] = 0)
====
"#;

const STR_AND_INT_SPEC: &str = r#"---- MODULE Spec ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT Proc
VARIABLE pc

Init == pc = [p \in Proc |-> 0]
Step == \E p \in Proc : pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1]
Next == Step \/ UNCHANGED pc
Spec == Init /\ [][Next]_pc /\ SF_pc(Step)

PassLive == <>(\A p \in Proc : pc[p] = 1)
FailLive == []<>(\A p \in Proc : pc[p] = 0)
====
"#;

#[test]
fn positive_temporal_symmetry_across_scalarset_kinds_and_tiers() {
    // 1. Model scalarset with WF, CONSTRAINT, ACTION_CONSTRAINT, passing properties,
    //    -stats json scope/preserved checks, and generated Lean proof output.
    let pass_cfg = "\
CONSTANT Proc = {p1, p2, p3}
SPECIFICATION Spec
CONSTRAINT StateOk
ACTION_CONSTRAINT ActOk
PROPERTY PassEventually
PROPERTY PassEventuallyAlways
PROPERTY PassInfOften
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::with_spec("temporal-sym-model-pass", MODEL_SPEC, pass_cfg);
    let proof_dir = dir.join("proofs");
    let r = tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla", "-stats", "json=stats.json"])
        .env("TLX_PROOF_DIR", &proof_dir)
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("safety and liveness checks"), "{}", r.text());
    assert!(r.stdout.contains("10 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", r.text());
    assert!(r.stdout.contains("certificate generated"), "{}", r.text());
    let stats = std::fs::read_to_string(dir.join("stats.json")).unwrap();
    assert!(stats.contains(r#""scope":"safety+liveness""#), "{stats}");
    assert!(stats.contains(r#""V-live""#), "{stats}");
    let lean = read_single_lean(&proof_dir);
    assert!(lean.contains("GeneratedTemporalSymmetry"), "{lean}");
    assert!(!lean.contains("sorry"), "{lean}");

    // Cross-tier, multi-worker, periodic liveness, and TLX_PARANOID=1 agreement
    // on both passing and failing specs.
    let fail_cfg = "\
CONSTANT Proc = {p1, p2, p3}
SPECIFICATION Spec
PROPERTY FailInfOften
CHECK_DEADLOCK FALSE
";
    for (cfg, expected_code) in [(pass_cfg, 0), (fail_cfg, 13)] {
        let tlc = run(MODEL_SPEC, cfg, &["-tlc"], &[]);
        let noauto = run(MODEL_SPEC, cfg, &["-noautosymmetry"], &[]);
        assert_eq!(tlc.code, expected_code, "{}", tlc.text());
        assert_eq!(noauto.code, expected_code, "{}", noauto.text());
        assert!(tlc.stdout.contains("27 distinct states found"), "{}", tlc.text());
        assert!(noauto.stdout.contains("27 distinct states found"), "{}", noauto.text());

        for (args, env) in [
            (&["-interp"][..], &[][..]),
            (&["-compile"][..], &[][..]),
            (&["-compile", "-workers", "4"][..], &[][..]),
            (&["-compile"][..], &[("TLX_PARANOID", "1")][..]),
            (&["-compile", "-stats"][..], &[("TLX_LIVE_CHECK_FIRST", "2")][..]),
        ] {
            let out = run(MODEL_SPEC, cfg, args, env);
            assert_eq!(out.code, expected_code, "args={args:?} env={env:?}\n{}", out.text());
            assert!(out.stdout.contains("safety and liveness checks"), "args={args:?}\n{}", out.text());
            if expected_code == 0 {
                assert!(out.stdout.contains("10 distinct states found"), "args={args:?}\n{}", out.text());
            } else {
                assert!(out.stdout.contains("Error: Temporal property FailInfOften was violated."), "args={args:?}\n{}", out.text());
            }
        }
    }

    // 2. Str scalarset and 1..n Int scalarset with SF_pc(Step), both passing and failing.
    for (label, const_line) in [("str", r#"CONSTANT Proc = {"a", "b", "c"}"#), ("int", "CONSTANT Proc = {1, 2, 3}")] {
        let pass_cfg = format!("{const_line}\nSPECIFICATION Spec\nPROPERTY PassLive\nCHECK_DEADLOCK FALSE\n");
        let fail_cfg = format!("{const_line}\nSPECIFICATION Spec\nPROPERTY FailLive\nCHECK_DEADLOCK FALSE\n");
        for tier in ["-interp", "-compile"] {
            let pass = run(STR_AND_INT_SPEC, &pass_cfg, &[tier], &[]);
            assert_eq!(pass.code, 0, "{label} {tier}:\n{}", pass.text());
            assert!(pass.stdout.contains("safety and liveness checks"), "{label} {tier}:\n{}", pass.text());
            assert!(
                pass.stdout.contains("4 distinct states found, 0 states left on queue (symmetry-reduced)."),
                "{label} {tier}:\n{}",
                pass.text()
            );

            let fail = run(STR_AND_INT_SPEC, &fail_cfg, &[tier], &[]);
            assert_eq!(fail.code, 13, "{label} {tier}:\n{}", fail.text());
            assert!(fail.stdout.contains("safety and liveness checks"), "{label} {tier}:\n{}", fail.text());
            assert!(fail.stdout.contains("Error: Temporal property FailLive was violated."), "{label} {tier}:\n{}", fail.text());
        }
    }
}

#[test]
fn twist_cycle_swap_and_ring_subgroup_produce_concrete_lassos() {
    // 1. k = 2 swap twist cycle: 2 concrete states (`owner = p1` and `owner = p2`)
    //    collapse into 1 quotient orbit; `owner` alternates p1 -> p2 -> p1 under WF.
    let swap_spec = r#"---- MODULE Spec ----
EXTENDS TLC
CONSTANT Proc
VARIABLES owner, done

Init == (\E p \in Proc : owner = p) /\ done = FALSE
Swap == \E p \in Proc : p /= owner /\ owner' = p /\ UNCHANGED done
Next == Swap
Spec == Init /\ [][Next]_<<owner, done>> /\ WF_<<owner, done>>(Swap)
Live == []<>(done = TRUE)
====
"#;
    let swap_cfg = "CONSTANT Proc = {p1, p2}\nSPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";

    // 2. k = 3 cyclic ring subgroup (`GeneratedTemporalSubgroupSymmetry`):
    //    3 concrete states collapse into 1 quotient orbit; token rotates p1 -> p2 -> p3 -> p1.
    let ring_spec = r#"---- MODULE Spec ----
EXTENDS TLC
CONSTANTS Proc, p1, p2, p3
VARIABLES tok, done

NextNode == (p1 :> p2) @@ (p2 :> p3) @@ (p3 :> p1)
Init == (\E p \in Proc : tok = p) /\ done = FALSE
Rotate == tok' = NextNode[tok] /\ UNCHANGED done
Next == Rotate
Spec == Init /\ [][Next]_<<tok, done>> /\ WF_<<tok, done>>(Rotate)
Live == []<>(done = TRUE)
====
"#;
    let ring_cfg =
        "CONSTANTS Proc = {p1, p2, p3}\n  p1 = p1\n  p2 = p2\n  p3 = p3\nSPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";

    // Verify GeneratedTemporalSubgroupSymmetry on the ring spec.
    let ring_dir = tlx_testkit::TempDir::with_spec("temporal-sym-ring-proof", ring_spec, ring_cfg);
    let ring_proofs = ring_dir.join("proofs");
    let r = tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla"])
        .env("TLX_PROOF_DIR", &ring_proofs)
        .dir(&ring_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(r.code, 13, "{}", r.text());
    assert!(r.stdout.contains("safety and liveness checks"), "{}", r.text());
    let lean = read_single_lean(&ring_proofs);
    assert!(lean.contains("GeneratedTemporalSubgroupSymmetry"), "{lean}");
    assert!(!lean.contains("sorry"), "{lean}");

    for (args, env) in [
        (&["-interp"][..], &[][..]),
        (&["-compile"][..], &[][..]),
        (&["-compile", "-workers", "4"][..], &[][..]),
        (&["-compile"][..], &[("TLX_PARANOID", "1")][..]),
    ] {
        // Swap twist: 1 quotient state, 2 distinct concrete states in a non-stuttering cycle.
        let s = run(swap_spec, swap_cfg, args, env);
        assert_eq!(s.code, 13, "swap args={args:?} env={env:?}\n{}", s.text());
        assert!(s.stdout.contains("1 distinct states found"), "swap args={args:?}\n{}", s.text());
        assert!(s.stdout.contains("State 1:"), "swap:\n{}", s.text());
        assert!(s.stdout.contains("State 2:"), "swap must unroll to 2 concrete states:\n{}", s.text());
        assert!(!s.stdout.contains("State 3:"), "swap cycle should have 2 states:\n{}", s.text());
        assert!(s.stdout.contains("Back to state 1:"), "swap must close concretely back to state 1:\n{}", s.text());
        assert!(!s.stdout.contains("Stuttering"), "swap twist must not falsely stutter:\n{}", s.text());
        assert!(s.stdout.contains("owner = p1") && s.stdout.contains("owner = p2"), "swap must show both concrete states:\n{}", s.text());

        // Ring subgroup twist: 1 quotient state, 3 distinct concrete states in a non-stuttering cycle.
        let g = run(ring_spec, ring_cfg, args, env);
        assert_eq!(g.code, 13, "ring args={args:?} env={env:?}\n{}", g.text());
        assert!(g.stdout.contains("1 distinct states found"), "ring args={args:?}\n{}", g.text());
        assert!(g.stdout.contains("State 1:"), "ring:\n{}", g.text());
        assert!(g.stdout.contains("State 2:"), "ring:\n{}", g.text());
        assert!(g.stdout.contains("State 3:"), "ring must unroll to 3 concrete states:\n{}", g.text());
        assert!(!g.stdout.contains("State 4:"), "ring cycle should have 3 states:\n{}", g.text());
        assert!(g.stdout.contains("Back to state 1:"), "ring must close concretely back to state 1:\n{}", g.text());
        assert!(!g.stdout.contains("Stuttering"), "ring twist must not falsely stutter:\n{}", g.text());
        assert!(
            g.stdout.contains("tok = p1") && g.stdout.contains("tok = p2") && g.stdout.contains("tok = p3"),
            "ring must visit all 3 concrete states:\n{}",
            g.text()
        );
    }
}

#[test]
fn bijective_view_and_declared_symmetry_augmentation_under_liveness() {
    // 1. Bijective tuple VIEW (`<<pc, phase>>`) with temporal property certifies and reduces,
    //    whereas an omitting VIEW (`<<pc>>`) is refused under liveness.
    let view_spec = r#"---- MODULE Spec ----
EXTENDS TLC, Naturals
CONSTANT Proc
VARIABLES pc, phase

Init == pc = [p \in Proc |-> 0] /\ phase = 0
Step == \E p \in Proc : pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1] /\ phase' = 1
Next == Step \/ UNCHANGED <<pc, phase>>
Spec == Init /\ [][Next]_<<pc, phase>> /\ WF_<<pc, phase>>(Step)
Live == <>(\A p \in Proc : pc[p] = 1)
BijView == <<pc, phase>>
OmitView == <<pc>>
====
"#;
    let bij_cfg = "CONSTANT Proc = {p1, p2, p3}\nSPECIFICATION Spec\nPROPERTY Live\nVIEW BijView\nCHECK_DEADLOCK FALSE\n";
    let bij = run(view_spec, bij_cfg, &["-compile"], &[]);
    assert_eq!(bij.code, 0, "{}", bij.text());
    assert!(bij.stdout.contains("safety and liveness checks"), "{}", bij.text());
    assert!(bij.stdout.contains("4 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", bij.text());

    let omit_cfg = "CONSTANT Proc = {p1, p2, p3}\nSPECIFICATION Spec\nPROPERTY Live\nVIEW OmitView\nCHECK_DEADLOCK FALSE\n";
    let omit = run(view_spec, omit_cfg, &["-compile", "-stats"], &[]);
    assert_eq!(omit.code, 0, "{}", omit.text());
    assert!(omit.stdout.contains("Optimizations: none applicable."), "{}", omit.text());
    assert!(omit.stdout.contains("8 distinct states found"), "{}", omit.text());

    // 2. Declared .cfg SYMMETRY augmented with an additional automatic factor under liveness.
    let aug_spec = r#"---- MODULE Spec ----
EXTENDS TLC, Naturals
CONSTANTS A, B
VARIABLES fa, fb

SymA == Permutations(A)
Init == fa = [a \in A |-> 0] /\ fb = [b \in B |-> 0]
StepA == \E a \in A : fa[a] = 0 /\ fa' = [fa EXCEPT ![a] = 1] /\ UNCHANGED fb
StepB == \E b \in B : fb[b] = 0 /\ fb' = [fb EXCEPT ![b] = 1] /\ UNCHANGED fa
Next == StepA \/ StepB \/ UNCHANGED <<fa, fb>>
Spec == Init /\ [][Next]_<<fa, fb>> /\ WF_<<fa, fb>>(StepA \/ StepB)
Live == <>(\A a \in A : fa[a] = 1)
====
"#;
    let aug_cfg = "\
CONSTANTS
  A = {a1, a2}
  B = {b1, b2}
SYMMETRY SymA
SPECIFICATION Spec
PROPERTY Live
CHECK_DEADLOCK FALSE
";
    let aug = run(aug_spec, aug_cfg, &["-compile"], &[]);
    assert_eq!(aug.code, 0, "{}", aug.text());
    assert!(aug.stdout.contains("safety and liveness checks"), "{}", aug.text());
    // Full state space is 4 * 4 = 16; SymA alone gives 3 * 4 = 12; SymA x SymB gives 3 * 3 = 9.
    assert!(aug.stdout.contains("9 distinct states found"), "{}", aug.text());
}

#[test]
fn syntactic_perturbations_certify_uniformly() {
    // Reordered variable declarations, helper operator indirections, and flipped
    // equality/disjunction operand orders must all certify identically.
    let spec = r#"---- MODULE Spec ----
EXTENDS TLC, Naturals
CONSTANT Proc
VARIABLES phase, pc

IsDone(p) == 1 = pc[p]
AllDone == \A p \in Proc : IsDone(p)
Advance(p) == (0 = pc[p]) /\ (pc' = [pc EXCEPT ![p] = 1]) /\ (phase' = phase)
Init == (phase = 0) /\ (pc = [p \in Proc |-> 0])
Next == UNCHANGED <<phase, pc>> \/ (\E p \in Proc : Advance(p))
Spec == Init /\ [][Next]_<<phase, pc>> /\ WF_<<phase, pc>>(\E p \in Proc : Advance(p))
Live == <>AllDone
====
"#;
    let cfg = "CONSTANT Proc = {p1, p2, p3}\nSPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    for tier in ["-interp", "-compile"] {
        let r = run(spec, cfg, &[tier], &[]);
        assert_eq!(r.code, 0, "{tier}:\n{}", r.text());
        assert!(r.stdout.contains("safety and liveness checks"), "{tier}:\n{}", r.text());
        assert!(r.stdout.contains("4 distinct states found, 0 states left on queue (symmetry-reduced)."), "{tier}:\n{}", r.text());
    }
}

#[test]
fn asymmetric_fairness_and_properties_fail_closed() {
    let base = r#"---- MODULE Spec ----
EXTENDS TLC, Naturals
CONSTANTS Proc, p1
VARIABLE pc

Init == pc = [p \in Proc |-> 0]
Step(p) == pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1]
Next == (\E p \in Proc : Step(p)) \/ UNCHANGED pc

SpecPerAtom == Init /\ [][Next]_pc /\ WF_pc(Step(p1))
SpecQuantFair == Init /\ [][Next]_pc /\ (\A p \in Proc : WF_pc(Step(p)))
SpecSym == Init /\ [][Next]_pc /\ WF_pc(\E p \in Proc : Step(p))

SymProp == <>(\E p \in Proc : pc[p] = 1)
AsymStateProp == []<>(pc[p1] = 0)
AsymActionProp == []<>(<<Step(p1)>>_pc)
====
"#;
    let cases = [
        ("per-atom WF", "SpecPerAtom", "SymProp", 0),
        ("quantified per-atom WF", "SpecQuantFair", "SymProp", 0),
        ("asymmetric state property", "SpecSym", "AsymStateProp", 13),
        ("asymmetric action property", "SpecSym", "AsymActionProp", 13),
    ];
    for (label, spec_name, prop_name, expected_code) in cases {
        let cfg =
            format!("CONSTANTS Proc = {{p1, p2, p3}}\n  p1 = p1\nSPECIFICATION {spec_name}\nPROPERTY {prop_name}\nCHECK_DEADLOCK FALSE\n");
        let r = run(base, &cfg, &["-compile", "-stats"], &[]);
        assert_eq!(r.code, expected_code, "{label}:\n{}", r.text());
        assert!(r.stdout.contains("Optimizations: none applicable."), "{label} must refuse symmetry:\n{}", r.text());
        assert!(r.stdout.contains("8 distinct states found"), "{label} must explore full 8 states:\n{}", r.text());
    }
}

#[test]
fn partial_temporal_sym_full_subgroup_and_perturbations_match_across_tiers() {
    // 1. Full-product partial temporal symmetry with unchecked arithmetic inside
    // SetMap & FnConstruct, post-disjunction shared primed filter, and WF_vars.
    let spec = r#"---- MODULE Spec ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES pc, delta, pkgs, round

vars == <<pc, delta, pkgs, round>>

Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ delta = [i \in Proc |-> [j \in Proc |-> 0]]
  /\ pkgs = {[k |-> p, age |-> 0] : p \in Proc}
  /\ round = 0

Step(p) ==
  /\ pc[p] = "idle"
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ delta' = [delta EXCEPT ![p] = [j \in Proc |-> delta[p][j] + 1]]
  /\ pkgs' = {[k |-> x.k, age |-> IF x.k = p THEN x.age + 1 ELSE x.age] : x \in pkgs}
  /\ round' = round

Reset ==
  /\ \A p \in Proc : pc[p] = "done"
  /\ pc' = [p \in Proc |-> "idle"]
  /\ delta' = [i \in Proc |-> [j \in Proc |-> 0]]
  /\ pkgs' = {[k |-> p, age |-> 0] : p \in Proc}
  /\ round' = IF round < 2 THEN round + 1 ELSE 0

AnyStep == \E p \in Proc : Step(p)
Next == (AnyStep \/ Reset) /\ round' <= 2
Spec == Init /\ [][Next]_vars /\ WF_vars(AnyStep) /\ WF_vars(Reset)
TypeOK == pc \in [Proc -> {"idle", "done"}] /\ round \in 0..2
PassLive == []<>(\A p \in Proc : pc[p] = "done")
FailLive == []<>(round = 0) /\ []<>(round = 3)
====
"#;
    // Syntactic perturbation: swapped disjunct order, reordered variables, helper indirection.
    let perturbed = r#"---- MODULE Spec ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES round, pkgs, delta, pc

vars == <<round, pkgs, delta, pc>>
AllDone == \A p \in Proc : "done" = pc[p]

Init ==
  /\ round = 0
  /\ pkgs = {[age |-> 0, k |-> p] : p \in Proc}
  /\ delta = [i \in Proc |-> [j \in Proc |-> 0]]
  /\ pc = [p \in Proc |-> "idle"]

DoReset ==
  /\ AllDone
  /\ round' = IF round < 2 THEN round + 1 ELSE 0
  /\ pkgs' = {[age |-> 0, k |-> p] : p \in Proc}
  /\ delta' = [i \in Proc |-> [j \in Proc |-> 0]]
  /\ pc' = [p \in Proc |-> "idle"]

DoStep(p) ==
  /\ "idle" = pc[p]
  /\ round' = round
  /\ pkgs' = {[age |-> IF p = x.k THEN x.age + 1 ELSE x.age, k |-> x.k] : x \in pkgs}
  /\ delta' = [delta EXCEPT ![p] = [j \in Proc |-> delta[p][j] + 1]]
  /\ pc' = [pc EXCEPT ![p] = "done"]

AnyStep == \E p \in Proc : DoStep(p)
Next == (DoReset \/ AnyStep) /\ 2 >= round'
Spec == Init /\ [][Next]_vars /\ WF_vars(DoReset) /\ WF_vars(AnyStep)
TypeOK == round \in 0..2 /\ pc \in [Proc -> {"idle", "done"}]
PassLive == []<>AllDone
FailLive == []<>(round = 3)
====
"#;
    for (label, src, proc_val, expect_int_sorts) in [
        ("model", spec, "{p1, p2, p3}", false),
        ("perturbed-str", perturbed, "{\"p1\", \"p2\", \"p3\"}", false),
        ("int-scalarset", spec, "{1, 2, 3}", true),
    ] {
        let pass_cfg =
            format!("SPECIFICATION Spec\nCONSTANT Proc = {proc_val}\nINVARIANT TypeOK\nPROPERTY PassLive\nCHECK_DEADLOCK FALSE\n");
        let base = run(src, &pass_cfg, &["-interp", "-tlc"], &[]);
        assert_eq!(base.code, 0, "{label} -tlc:\n{}", base.text());

        for tier in ["-interp", "-compile"] {
            let dir = tlx_testkit::TempDir::with_spec(&format!("ptk-{label}"), src, &pass_cfg);
            let proof_dir = dir.join("proofs");
            let r = tlx_testkit::tlx_default!()
                .args(["check", "Spec.tla", tier])
                .env("TLX_PROOF_DIR", &proof_dir)
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(r.code, 0, "{label}/{tier}:\n{}", r.text());
            assert!(r.stdout.contains("safety and liveness checks"), "{label}/{tier}:\n{}", r.text());
            assert!(
                r.stdout.contains("12 distinct states found, 0 states left on queue (symmetry-reduced)."),
                "{label}/{tier}:\n{}",
                r.text()
            );
            let lean = read_single_lean(&proof_dir);
            assert!(lean.contains("namespace TlxOptimization.GeneratedPartialTemporalSymmetry"), "{label}/{tier}");
            assert!(lean.contains("theorem error_free_temporal_optimization_correct"), "{label}/{tier}");
            if expect_int_sorts {
                assert!(lean.contains("theorem sorts_valid"), "{label}/{tier}: Int scalarset must emit sorts_valid");
            }
            assert!(!lean.contains("sorry"), "{label}/{tier}");
        }

        // Liveness violation must lift a genuine concrete lasso counterexample.
        let fail_cfg =
            format!("SPECIFICATION Spec\nCONSTANT Proc = {proc_val}\nINVARIANT TypeOK\nPROPERTY FailLive\nCHECK_DEADLOCK FALSE\n");
        for tier in ["-interp", "-compile"] {
            let r = run(src, &fail_cfg, &[tier], &[("TLX_PARANOID", "1")]);
            assert_eq!(r.code, 13, "{label}/{tier} fail:\n{}", r.text());
            assert!(r.stdout.contains("safety and liveness checks"), "{label}/{tier} fail:\n{}", r.text());
            assert!(r.stdout.contains("Back to state "), "{label}/{tier} fail missing lasso:\n{}", r.text());
        }
    }

    // 2. Partial temporal subgroup symmetry (ring Z_3 + unchecked arithmetic).
    let sub_spec =
        include_str!("../../../proofs/symmetry/PartialTemporalSubgroup.tla").replace("MODULE PartialTemporalSubgroup", "MODULE Spec");
    let sub_cfg = include_str!("../../../proofs/symmetry/PartialTemporalSubgroup.cfg");
    for tier in ["-interp", "-compile"] {
        let dir = tlx_testkit::TempDir::with_spec("ptk-sub", &sub_spec, sub_cfg);
        let proof_dir = dir.join("proofs");
        let r = tlx_testkit::tlx_default!()
            .args(["check", "Spec.tla", tier])
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(r.code, 0, "subgroup/{tier}:\n{}", r.text());
        assert!(r.stdout.contains("safety and liveness checks"), "subgroup/{tier}:\n{}", r.text());
        assert!(r.stdout.contains("9 distinct states found"), "subgroup/{tier}:\n{}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedPartialTemporalSubgroupSymmetry"), "subgroup/{tier}");
        assert!(lean.contains("theorem generators_valid"), "subgroup/{tier}");
        assert!(!lean.contains("sorry"), "subgroup/{tier}");
    }
}

#[test]
fn partial_temporal_sym_preserves_runtime_errors_equivariantly() {
    // Unchecked arithmetic / sequence indexing error reachable only after a
    // symmetric step must be reported with the exact same non-zero exit code as -tlc.
    let spec = r#"---- MODULE Spec ----
EXTENDS Naturals, Sequences
CONSTANT Proc
VARIABLES pc, log
vars == <<pc, log>>
Init == pc = [p \in Proc |-> 0] /\ log = <<>>
Step(p) == pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1] /\ log' = Append(log, p)
Crash == (\E p \in Proc : pc[p] = 1) /\ Head(<<>>) = 0 /\ UNCHANGED vars
Next == (\E p \in Proc : Step(p)) \/ Crash
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == <>(\E p \in Proc : pc[p] = 1)
====
"#;
    let cfg = "SPECIFICATION Spec\nCONSTANT Proc = {p1, p2, p3}\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    let base = run(spec, cfg, &["-interp", "-tlc"], &[]);
    assert_ne!(base.code, 0, "baseline must fail on Head(<<>>):\n{}", base.text());
    for tier in ["-interp", "-compile"] {
        let r = run(spec, cfg, &[tier], &[("TLX_PARANOID", "1")]);
        assert_eq!(r.code, base.code, "{tier} must preserve runtime error exit code:\n{}", r.text());
    }

    // Short-circuiting explicit `ENABLED` with order-dependent runtime error
    // inside moved-key `\E p \in Proc` MUST NOT certify partial temporal symmetry
    // (neither in a `PROPERTY` state atom nor in a non-`Next`-covered fairness
    // enabled predicate), preserving the depth-30 division-by-zero error (exit 255).
    let delayed_spec = r#"---- MODULE Spec ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE owner, pc
vars == <<owner, pc>>
Init == owner \in Proc /\ pc = 0
Next == UNCHANGED owner /\ pc' = IF pc < 30 THEN pc + 1 ELSE 0
CanRun == \E p \in Proc : /\ (IF p = owner THEN TRUE ELSE 1 \div (30 - pc) = 0)
                           /\ UNCHANGED owner /\ pc' \in {0, 1}
Spec == Init /\ [][Next]_vars
Live == []<>(ENABLED CanRun)
====
"#;
    let delayed_cfg = "SPECIFICATION Spec\nCONSTANT Proc = {p1, p2, p3}\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    for tier in ["-interp", "-compile"] {
        let base = run(delayed_spec, delayed_cfg, &[tier, "-noautosymmetry", "-workers", "1"], &[("TLX_PARANOID", "1")]);
        let auto = run(delayed_spec, delayed_cfg, &[tier, "-workers", "1"], &[("TLX_PARANOID", "1")]);
        assert_eq!(base.code, 255, "delayed baseline/{tier}:\n{}", base.text());
        assert_eq!(auto.code, 255, "delayed auto/{tier} must not hide division-by-zero:\n{}", auto.text());
        assert!(!auto.stdout.contains("Optimizations: symmetry"), "delayed auto/{tier} must refuse symmetry:\n{}", auto.text());
    }

    let delayed_fair_spec = delayed_spec
        .replace("Spec == Init /\\ [][Next]_vars", "Spec == Init /\\ [][Next]_vars /\\ WF_vars(CanRun)")
        .replace("Live == []<>(ENABLED CanRun)", "Live == []<>(pc = 0)");
    for tier in ["-interp", "-compile"] {
        let base = run(&delayed_fair_spec, delayed_cfg, &[tier, "-noautosymmetry", "-workers", "1"], &[("TLX_PARANOID", "1")]);
        let auto = run(&delayed_fair_spec, delayed_cfg, &[tier, "-workers", "1"], &[("TLX_PARANOID", "1")]);
        assert_eq!(base.code, 255, "delayed-fair baseline/{tier}:\n{}", base.text());
        assert_eq!(auto.code, 255, "delayed-fair auto/{tier} must not hide division-by-zero:\n{}", auto.text());
        assert!(!auto.stdout.contains("Optimizations: symmetry"), "delayed-fair auto/{tier} must refuse symmetry:\n{}", auto.text());
    }

    // Fairness-only `ENABLED <<Pick>>_progress` with a `Next`-covered body under a
    // shared post-filter (`(Pick \/ Reset) /\ selected' = owner'`) MUST still require
    // strict totality on `progress'` across all candidate witnesses of `Pick` (even
    // witnesses discarded by `Next`'s post-filter), refusing partial certification so
    // the out-of-domain lookup at `pc = 29` (exit 255) is never hidden.
    let lookup_spec = r#"---- MODULE Spec ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE owner, selected, pc
vars == <<owner, selected, pc>>
Init == owner \in Proc /\ selected = owner /\ pc = 0
Pick == \E p \in Proc : /\ pc < 30 /\ selected' = p /\ UNCHANGED owner /\ pc' = pc + 1
Reset == pc = 30 /\ pc' = 0 /\ UNCHANGED <<selected, owner>>
Next == (Pick \/ Reset) /\ selected' = owner'
progress == IF pc < 30 THEN pc ELSE [p \in {owner} |-> pc][selected]
Spec == Init /\ [][Next]_vars /\ WF_progress(Pick)
Live == <>(pc = 30)
====
"#;
    let lookup_cfg = "SPECIFICATION Spec\nCONSTANT Proc = {p1, p2, p3}\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    for tier in ["-interp", "-compile"] {
        let tlc = run(lookup_spec, lookup_cfg, &[tier, "-tlc", "-workers", "1"], &[("TLX_PARANOID", "1")]);
        let base = run(lookup_spec, lookup_cfg, &[tier, "-noautosymmetry", "-workers", "1"], &[("TLX_PARANOID", "1")]);
        let auto = run(lookup_spec, lookup_cfg, &[tier, "-workers", "1"], &[("TLX_PARANOID", "1")]);
        assert_eq!(tlc.code, 255, "lookup -tlc/{tier}:\n{}", tlc.text());
        assert_eq!(base.code, 255, "lookup baseline/{tier}:\n{}", base.text());
        assert_eq!(auto.code, 255, "lookup auto/{tier} must not hide out-of-domain lookup:\n{}", auto.text());
        assert!(!auto.stdout.contains("Optimizations: symmetry"), "lookup auto/{tier} must refuse symmetry:\n{}", auto.text());
    }
}

#[test]
fn erased_temporal_scratch_certifies_and_refuses_unsound_cases() {
    // 1. Positive: ErasedTemporalScratch (record-domain folding + TypeOK discharge +
    // primed scratch + WF_vars(Next)) + chained scratch + liveness violation lasso.
    let scratch_spec =
        include_str!("../../../proofs/symmetry/ErasedTemporalScratch.tla").replace("MODULE ErasedTemporalScratch", "MODULE Spec");
    let scratch_cfg = include_str!("../../../proofs/symmetry/ErasedTemporalScratch.cfg");
    for tier in ["-interp", "-compile"] {
        let dir = tlx_testkit::TempDir::with_spec("erased-temp", &scratch_spec, scratch_cfg);
        let proof_dir = dir.join("proofs");
        let r = tlx_testkit::tlx_default!()
            .args(["check", "Spec.tla", tier, "-optimize", "-noautosymmetry"])
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(r.code, 0, "scratch/{tier}:\n{}", r.text());
        assert!(r.stdout.contains("unobserved-state-projection (bus;"), "scratch/{tier}:\n{}", r.text());
        assert!(r.stdout.contains("3 distinct states found"), "scratch/{tier}:\n{}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedErasedTemporal"), "scratch/{tier}");
        assert!(lean.contains("theorem fairSubPreserved"), "scratch/{tier}");
        assert!(lean.contains("theorem reduced_lasso_lifts"), "scratch/{tier}");
        assert!(!lean.contains("sorry"), "scratch/{tier}");
    }

    // Chained primed scratch (a' = pc /\ b' = a' + 1 /\ pc' = b') + liveness violation lasso.
    let chain_spec = r#"---- MODULE Spec ----
EXTENDS Integers
VARIABLES pc, a, b
vars == <<pc, a, b>>
Init == pc = 0 /\ a = 0 /\ b = 0
Step == pc < 2 /\ a' = pc /\ b' = a' + 1 /\ pc' = b'
Reset == pc = 2 /\ pc' = 0 /\ UNCHANGED <<a, b>>
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
TypeOK == pc \in 0..2 /\ a \in Int /\ b \in Int
PassLive == []<>(pc = 0)
FailLive == []<>(pc = 3)
====
"#;
    let chain_pass = "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY PassLive\nCHECK_DEADLOCK FALSE\n";
    let chain_fail = "SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTY FailLive\nCHECK_DEADLOCK FALSE\n";
    for tier in ["-interp", "-compile"] {
        let rp = run(chain_spec, chain_pass, &[tier, "-optimize", "-noautosymmetry"], &[("TLX_PARANOID", "1")]);
        assert_eq!(rp.code, 0, "chain-pass/{tier}:\n{}", rp.text());
        assert!(rp.stdout.contains("unobserved-state-projection (a, b;"), "chain-pass/{tier}:\n{}", rp.text());
        assert!(rp.stdout.contains("3 distinct states found"), "chain-pass/{tier}:\n{}", rp.text());

        let rf = run(chain_spec, chain_fail, &[tier, "-optimize", "-noautosymmetry"], &[("TLX_PARANOID", "1")]);
        assert_eq!(rf.code, 13, "chain-fail/{tier}:\n{}", rf.text());
        assert!(rf.stdout.contains("unobserved-state-projection (a, b;"), "chain-fail/{tier}:\n{}", rf.text());
        assert!(rf.stdout.contains("Back to state "), "chain-fail/{tier} missing concrete lasso:\n{}", rf.text());
    }

    // 2. Negative (fairSubPreserved): branch writes hidden `bus'` while leaving retained `pc`
    // UNCHANGED under `WF_vars(Next)` -> MUST refuse erasing `bus`!
    let bad_sub_spec = r#"---- MODULE Spec ----
EXTENDS Integers
VARIABLES pc, bus
vars == <<pc, bus>>
Init == pc = 0 /\ bus = 0
IdleWrite == pc = 0 /\ pc' = pc /\ bus' = 1 - bus
Advance == pc = 0 /\ pc' = 1 /\ bus' = 0
Done == pc = 1 /\ pc' = 1 /\ UNCHANGED bus
Next == IdleWrite \/ Advance \/ Done
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == <>(pc = 1)
====
"#;
    let bad_sub_cfg = "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    let base_bad = run(bad_sub_spec, bad_sub_cfg, &["-interp", "-tlc"], &[]);
    let opt_bad = run(bad_sub_spec, bad_sub_cfg, &["-interp", "-optimize", "-noautosymmetry"], &[]);
    assert_eq!(base_bad.code, 13, "baseline should find IdleWrite cycle violating <>(pc=1):\n{}", base_bad.text());
    assert_eq!(opt_bad.code, 13, "opt must NOT erase bus and miss the IdleWrite cycle:\n{}", opt_bad.text());
    assert!(!opt_bad.stdout.contains("unobserved-state-projection"), "must refuse fairSubPreserved violation:\n{}", opt_bad.text());

    // 3. Negative (non-memoryless history var): `log' = Append(log, pc)` must refuse ErasedTemporal.
    let hist_spec = r#"---- MODULE Spec ----
EXTENDS Naturals, Sequences
VARIABLES pc, log
vars == <<pc, log>>
Init == pc = 0 /\ log = <<>>
Step == pc < 2 /\ pc' = pc + 1 /\ log' = Append(log, pc)
Reset == pc = 2 /\ pc' = 0 /\ log' = <<>>
Next == Step \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == []<>(pc = 0)
====
"#;
    let hist_cfg = "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    let hist_r = run(hist_spec, hist_cfg, &["-interp", "-optimize", "-noautosymmetry"], &[]);
    assert_eq!(hist_r.code, 0, "{}", hist_r.text());
    assert!(!hist_r.stdout.contains("unobserved-state-projection"), "must refuse non-memoryless log:\n{}", hist_r.text());

    // 4. Negative (falsifiable TypeOK conjunct): `bus \in [val: 0..1, ...]` is violated when val=2!
    let bad_type_spec = scratch_spec.replace("bus \\in [val: Int,", "bus \\in [val: 0..1,");
    let bad_t_base = run(&bad_type_spec, scratch_cfg, &["-interp", "-tlc"], &[]);
    let bad_t_opt = run(&bad_type_spec, scratch_cfg, &["-interp", "-optimize", "-noautosymmetry"], &[]);
    assert_eq!(bad_t_base.code, 12, "baseline must catch TypeOK violation:\n{}", bad_t_base.text());
    assert_eq!(bad_t_opt.code, 12, "opt must NOT discharge falsifiable TypeOK:\n{}", bad_t_opt.text());
    assert!(!bad_t_opt.stdout.contains("unobserved-state-projection"), "must not erase bus with violated TypeOK:\n{}", bad_t_opt.text());
}

#[test]
fn erased_temporal_fair_sub_computed_neg_unchanged_and_constrained_enabled() {
    let base_cfg = "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";

    // 1. Computed fairness subscript (`sub == <<x, h /\ y>>`): even though `Tick`
    // frames `h`, whether `(h /\ y)' ≠ (h /\ y)` depends on unprimed `h`. Must refuse
    // erasure and preserve the `<>y` violation (exit 13).
    let computed_sub_spec = r#"---- MODULE Spec ----
VARIABLES x, y, h
vars == <<x, y, h>>
Init == x = FALSE /\ y = FALSE /\ h = FALSE
Start(v) == x = FALSE /\ x' = TRUE /\ h' = v /\ UNCHANGED y
Tick == x /\ y' = ~y /\ UNCHANGED <<x, h>>
Next == Start(TRUE) \/ Start(FALSE) \/ Tick
sub == <<x, h /\ y>>
Spec == Init /\ [][Next]_vars /\ WF_sub(Next)
Live == <>y
====
"#;
    for tier in ["-interp", "-compile"] {
        let base = run(computed_sub_spec, base_cfg, &[tier, "-noproject", "-noautosymmetry"], &[("TLX_PARANOID", "1")]);
        let opt = run(computed_sub_spec, base_cfg, &[tier, "-noautosymmetry"], &[("TLX_PARANOID", "1")]);
        assert_eq!(base.code, 13, "computed-sub baseline/{tier}:\n{}", base.text());
        assert_eq!(opt.code, 13, "computed-sub/{tier}:\n{}", opt.text());
        assert!(!opt.stdout.contains("unobserved-state-projection"), "must refuse computed hidden subscript/{tier}:\n{}", opt.text());
    }

    // 2. Negated tuple UNCHANGED (`~(UNCHANGED <<x, y>>)` under `WF_<<x, h>>`):
    // changing only `y` satisfies `~(UNCHANGED <<x, y>>)` while leaving `x` unchanged.
    // Must refuse erasure and pass (exit 0) without unreplayable lassos.
    let guard_tuple_spec = r#"---- MODULE Spec ----
VARIABLES x, y, h
vars == <<x, y, h>>
Init == x = FALSE /\ y = FALSE /\ h = FALSE
Tick == ~x /\ UNCHANGED x /\ y' = ~y /\ h' = TRUE /\ ~(UNCHANGED <<x, y>>)
Advance == ~x /\ x' = TRUE /\ UNCHANGED <<y, h>>
Next == Tick \/ Advance
sub == <<x, h>>
Spec == Init /\ [][Next]_vars /\ WF_sub(Next)
Live == <>x
====
"#;
    for tier in ["-interp", "-compile"] {
        let base = run(guard_tuple_spec, base_cfg, &[tier, "-noproject", "-noautosymmetry"], &[("TLX_PARANOID", "1")]);
        let opt = run(guard_tuple_spec, base_cfg, &[tier, "-noautosymmetry"], &[("TLX_PARANOID", "1")]);
        assert_eq!(base.code, 0, "guard-tuple baseline/{tier}:\n{}", base.text());
        assert_eq!(opt.code, 0, "guard-tuple/{tier}:\n{}", opt.text());
        assert!(!opt.stdout.contains("unobserved-state-projection"), "must refuse partial-tuple ~(UNCHANGED)/{tier}:\n{}", opt.text());
    }

    // 3. Positive control: `~(UNCHANGED <<x, y>>)` when BOTH `x` and `y` belong
    // to retained `sub == <<x, y, h>>` validly proves `sub_C' ≠ sub_C`, certifies
    // `GeneratedErasedTemporal`, and preserves the `<>x` violation with a valid concrete lasso.
    let valid_tuple_spec = guard_tuple_spec.replace("sub == <<x, h>>", "sub == <<x, y, h>>");
    for tier in ["-interp", "-compile"] {
        let base = run(&valid_tuple_spec, base_cfg, &[tier, "-noproject", "-noautosymmetry"], &[("TLX_PARANOID", "1")]);
        assert_eq!(base.code, 13, "valid-neg-unchanged baseline/{tier}:\n{}", base.text());
        let dir = tlx_testkit::TempDir::with_spec("valid-neg-unchanged", &valid_tuple_spec, base_cfg);
        let proof_dir = dir.join("proofs");
        let r = tlx_testkit::tlx_default!()
            .args(["check", "Spec.tla", tier, "-noautosymmetry"])
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(r.code, 13, "valid-neg-unchanged/{tier}:\n{}", r.text());
        assert!(r.stdout.contains("unobserved-state-projection (h;"), "valid-neg-unchanged/{tier}:\n{}", r.text());
        assert!(r.stdout.contains("Back to state "), "valid-neg-unchanged/{tier} missing concrete lasso:\n{}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedErasedTemporal"), "valid-neg-unchanged/{tier}");
        assert!(!lean.contains(" ∧ sem.fairSub "), "branchStep must derive change from source guard, not conjoin sem.fairSub");
    }

    // 4. Constrained fairness enabledness (`CONSTRAINT Limit` rejects the only `Next`
    // step, which still counts for `ENABLED <<Next>>_vars` via raw successors).
    let bound_spec = r#"---- MODULE Spec ----
VARIABLES x, h
vars == <<x, h>>
Init == x = FALSE /\ h = FALSE
Next == x' = ~x /\ h' = x
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Limit == ~x
Live == <>x
====
"#;
    let bound_cfg = "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\nCONSTRAINT Limit\n";
    for tier in ["-interp", "-compile"] {
        let dir = tlx_testkit::TempDir::with_spec("bound-constrained", bound_spec, bound_cfg);
        let proof_dir = dir.join("proofs");
        let r = tlx_testkit::tlx_default!()
            .args(["check", "Spec.tla", tier, "-noautosymmetry"])
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(r.code, 0, "bound/{tier}:\n{}", r.text());
        assert!(r.stdout.contains("unobserved-state-projection (h;"), "bound/{tier}:\n{}", r.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedErasedTemporal"), "bound/{tier}");
        assert!(lean.contains("tp.rawOrStutterConcrete"), "bound/{tier} must use rawOrStutter for graph-step enabledness");
        assert!(lean.contains("tp.rawOrStutterReduced"), "bound/{tier} must use rawOrStutter for reduced graph-step enabledness");
        assert!(!lean.contains(" ∧ sem.fairSub "), "bound/{tier} branchStep must not conjoin sem.fairSub");
    }
}

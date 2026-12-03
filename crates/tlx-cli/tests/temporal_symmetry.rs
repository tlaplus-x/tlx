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

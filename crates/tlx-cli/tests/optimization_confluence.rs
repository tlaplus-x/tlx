//! Integration tests for Lean-certified well-founded tau-confluence action
//! prioritization (`ConfluenceCertificate.lean`).

fn extract_counts(stdout: &str) -> (u64, u64) {
    for line in stdout.lines() {
        if let Some((gen_part, rest)) = line.split_once(" states generated, ") {
            if let Some((dist_part, _)) = rest.split_once(" distinct states found") {
                let generated = gen_part.trim().parse::<u64>().unwrap();
                let distinct = dist_part.trim().parse::<u64>().unwrap();
                return (generated, distinct);
            }
        }
    }
    panic!("could not find state counts in output:\n{stdout}");
}

fn read_single_lean(dir: &std::path::Path) -> String {
    let entries: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path().join("Optimization.lean")).collect();
    assert_eq!(entries.len(), 1, "expected 1 generated Lean file in {}", dir.display());
    std::fs::read_to_string(&entries[0]).unwrap()
}

const STAGED_SPEC: &str = r#"---- MODULE Staged ----
EXTENDS Naturals

CONSTANTS Workers
VARIABLES pc, shared

Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ shared = 0

Prep(w) ==
  /\ pc[w] = "prep"
  /\ pc' = [pc EXCEPT ![w] = "ready"]
  /\ UNCHANGED shared

Commit(w) ==
  /\ pc[w] = "ready"
  /\ shared' = (shared + 1) % 3
  /\ pc' = [pc EXCEPT ![w] = "prep"]

Next == \E w \in Workers : Prep(w) \/ Commit(w)

TypeOK ==
  /\ pc \in [Workers -> {"prep", "ready"}]
  /\ shared \in 0..2

Safety == shared < 3
====
"#;

const STAGED_CFG: &str =
    "CONSTANTS\n  Workers = {w1, w2, w3}\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  Safety\nCHECK_DEADLOCK FALSE\n";

#[test]
fn phase_measure_reduces_identically_across_interp_compile_and_workers() {
    let dir = tlx_testkit::TempDir::with_spec("conf-staged", STAGED_SPEC, STAGED_CFG);

    let base =
        tlx_testkit::tlx_default!().check("Staged.tla").args(["-interp", "-workers", "1", "-noautosymmetry", "-noproject"]).dir(&dir).run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (base_gen, base_dist) = extract_counts(&base.stdout);

    let interp_opt = tlx_testkit::tlx_default!()
        .check("Staged.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir.join("proofs-interp"))
        .dir(&dir)
        .run();
    assert_eq!(interp_opt.code, 0, "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("tau-confluence-prioritization"), "{}", interp_opt.text());
    let (opt_gen, opt_dist) = extract_counts(&interp_opt.stdout);
    assert!(opt_dist < base_dist, "expected fewer distinct states: {opt_dist} vs {base_dist}");
    assert!(opt_gen < base_gen, "expected fewer generated states: {opt_gen} vs {base_gen}");

    let lean = read_single_lean(&dir.join("proofs-interp"));
    assert!(lean.contains("namespace TlxOptimization.GeneratedConfluence"));
    assert!(lean.contains("theorem certificate : ConfluenceCert"));
    assert!(!lean.contains("sorry"));

    // Compiled tier under TLX_PARANOID=1 and 1/2/4 workers must match -interp counts exactly.
    for workers in ["1", "2", "4"] {
        let comp = tlx_testkit::tlx_default!()
            .check("Staged.tla")
            .args(["-compile", "-workers", workers, "-noautosymmetry", "-optimize"])
            .env("TLX_PARANOID", "1")
            .env("TLX_PROOF_DIR", dir.join(format!("proofs-c-{workers}")))
            .dir(&dir)
            .run();
        assert_eq!(comp.code, 0, "{}", comp.text());
        assert!(comp.stdout.contains("tau-confluence-prioritization"), "{}", comp.text());
        assert_eq!(extract_counts(&comp.stdout), (opt_gen, opt_dist), "workers={workers}");
    }
}

#[test]
fn gc_value_store_path_matches_interp_under_confluence() {
    // Unbounded-shape sequence of records with indexed content observation
    // forces Shape::Ref / value-store GC loop (`action_successors_gc`) in
    // compiled mode without triggering `sequence-length-projection`.
    let spec = r#"---- MODULE GcConfluence ----
EXTENDS Naturals, Sequences
CONSTANTS Workers
VARIABLES pc, log
Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ log = <<>>
Prep(w) ==
  /\ pc[w] = "prep"
  /\ pc' = [pc EXCEPT ![w] = "ready"]
  /\ UNCHANGED log
AppendLog(w) ==
  /\ pc[w] = "ready"
  /\ Len(log) < 3
  /\ log' = Append(log, [who |-> w, idx |-> Len(log)])
  /\ pc' = [pc EXCEPT ![w] = "done"]
Next == \E w \in Workers : Prep(w) \/ AppendLog(w)
Inv ==
  /\ Len(log) <= 3
  /\ \A i \in 1..Len(log) : log[i].who \in Workers /\ log[i].idx = i - 1
====
"#;
    let cfg = "CONSTANTS Workers = {w1, w2, w3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("conf-gc", spec, cfg);

    let base = tlx_testkit::tlx_default!()
        .check("GcConfluence.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-noproject"])
        .dir(&dir)
        .run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (_, base_dist) = extract_counts(&base.stdout);

    let interp_opt = tlx_testkit::tlx_default!()
        .check("GcConfluence.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir.join("proofs-i"))
        .dir(&dir)
        .run();
    assert_eq!(interp_opt.code, 0, "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("tau-confluence-prioritization"), "{}", interp_opt.text());
    let opt_counts = extract_counts(&interp_opt.stdout);
    assert!(opt_counts.1 < base_dist);

    let comp_opt = tlx_testkit::tlx_default!()
        .check("GcConfluence.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_VALUE_STORE", "1")
        .env("TLX_PROOF_DIR", dir.join("proofs-c"))
        .dir(&dir)
        .run();
    assert_eq!(comp_opt.code, 0, "{}", comp_opt.text());
    assert!(comp_opt.stdout.contains("tau-confluence-prioritization"), "{}", comp_opt.text());
    assert_eq!(extract_counts(&comp_opt.stdout), opt_counts);

    // Violating GC spec exercises `replay::find_next_state` under `store_gc` + `successors_gc`.
    let bad_gc = spec.replace("Len(log) <= 3", "Len(log) < 2");
    let dir_bad = tlx_testkit::TempDir::with_spec("conf-gc-cex", &bad_gc, cfg);
    let gc_cex = tlx_testkit::tlx_default!()
        .check("GcConfluence.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_VALUE_STORE", "1")
        .dir(&dir_bad)
        .run();
    assert_eq!(gc_cex.code, 12, "{}", gc_cex.text());
    assert!(gc_cex.stdout.contains("tau-confluence-prioritization"), "{}", gc_cex.text());
    assert!(gc_cex.stdout.contains("Invariant Inv is violated"), "{}", gc_cex.text());
}

#[test]
fn nat_decrement_and_bounded_increment_measures_certify_and_reduce() {
    // 1. Direct Nat decrement measure (`n > 0 /\ n' = n - 1`).
    let dec_spec = r#"---- MODULE NatDec ----
EXTENDS Naturals
VARIABLES n, x
Init == n = 3 /\ x = 0
Drain == n > 0 /\ n' = n - 1 /\ UNCHANGED x
StepX == x < 3 /\ x' = x + 1 /\ UNCHANGED n
Next == Drain \/ StepX
Inv == n \in Nat /\ x <= 3
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("conf-nat-dec", dec_spec, cfg);
    let base = tlx_testkit::tlx_default!().check("NatDec.tla").args(["-interp", "-noautosymmetry", "-noproject"]).dir(&dir).run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (_, base_dist) = extract_counts(&base.stdout);

    let opt = tlx_testkit::tlx_default!()
        .check("NatDec.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .run();
    assert_eq!(opt.code, 0, "{}", opt.text());
    assert!(opt.stdout.contains("tau-confluence-prioritization"), "{}", opt.text());
    let (_, opt_dist) = extract_counts(&opt.stdout);
    assert!(opt_dist < base_dist, "expected fewer distinct states: {opt_dist} vs {base_dist}");
    let lean = read_single_lean(&dir.join("proofs"));
    assert!(lean.contains(".direct"));
    assert!(lean.contains(".dec 1"));

    // 2. Bounded Nat increment measure (`n < 3 /\ n' = n + 1`).
    let inc_spec = r#"---- MODULE NatInc ----
EXTENDS Naturals
VARIABLES n, x
Init == n = 0 /\ x = 0
Fill == n < 3 /\ n' = n + 1 /\ UNCHANGED x
StepX == x < 3 /\ x' = x + 1 /\ UNCHANGED n
Next == Fill \/ StepX
Inv == n \in Nat /\ x <= 3
====
"#;
    let dir2 = tlx_testkit::TempDir::with_spec("conf-nat-inc", inc_spec, cfg);
    let base2 = tlx_testkit::tlx_default!().check("NatInc.tla").args(["-interp", "-noautosymmetry", "-noproject"]).dir(&dir2).run();
    assert_eq!(base2.code, 0, "{}", base2.text());
    let (_, base2_dist) = extract_counts(&base2.stdout);

    let opt2 = tlx_testkit::tlx_default!()
        .check("NatInc.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", dir2.join("proofs"))
        .dir(&dir2)
        .run();
    assert_eq!(opt2.code, 0, "{}", opt2.text());
    assert!(opt2.stdout.contains("tau-confluence-prioritization"), "{}", opt2.text());
    let (_, opt2_dist) = extract_counts(&opt2.stdout);
    assert!(opt2_dist < base2_dist, "expected fewer distinct states: {opt2_dist} vs {base2_dist}");
    let lean2 = read_single_lean(&dir2.join("proofs"));
    assert!(lean2.contains(".toBound 3"));
    assert!(lean2.contains(".inc 1"));
}

#[test]
fn counterexample_and_deadlock_are_preserved() {
    // 1. Invariant violation must be detected and lifted to a genuine trace.
    let bad_spec = STAGED_SPEC.replace("Safety == shared < 3", "Safety == shared < 2");
    let dir = tlx_testkit::TempDir::with_spec("conf-cex", &bad_spec, STAGED_CFG);
    let base = tlx_testkit::tlx_default!().check("Staged.tla").args(["-interp", "-noautosymmetry"]).dir(&dir).run();
    assert_eq!(base.code, 12, "{}", base.text());
    let opt = tlx_testkit::tlx_default!()
        .check("Staged.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .run();
    assert_eq!(opt.code, 12, "{}", opt.text());
    assert!(opt.stdout.contains("tau-confluence-prioritization"), "{}", opt.text());
    assert!(opt.stdout.contains("Invariant Safety is violated"), "{}", opt.text());
    assert!(opt.stdout.contains("shared = 2"), "{}", opt.text());

    // 2. Deadlock must be detected identically when CHECK_DEADLOCK TRUE.
    let dl_spec = r#"---- MODULE DeadlockConf ----
EXTENDS Naturals
CONSTANTS Workers
VARIABLES pc, shared
Init == pc = [w \in Workers |-> "prep"] /\ shared = 0
Prep(w) == pc[w] = "prep" /\ pc' = [pc EXCEPT ![w] = "ready"] /\ UNCHANGED shared
Finish(w) == pc[w] = "ready" /\ shared < 2 /\ shared' = shared + 1 /\ pc' = [pc EXCEPT ![w] = "done"]
Next == \E w \in Workers : Prep(w) \/ Finish(w)
Inv == shared <= 2
====
"#;
    let dl_cfg = "CONSTANTS Workers = {w1, w2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK TRUE\n";
    let dir_dl = tlx_testkit::TempDir::with_spec("conf-dl", dl_spec, dl_cfg);
    let base_dl = tlx_testkit::tlx_default!().check("DeadlockConf.tla").args(["-interp", "-noautosymmetry"]).dir(&dir_dl).run();
    assert_eq!(base_dl.code, 11, "{}", base_dl.text());
    let opt_dl = tlx_testkit::tlx_default!()
        .check("DeadlockConf.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", dir_dl.join("proofs"))
        .dir(&dir_dl)
        .run();
    assert_eq!(opt_dl.code, 11, "{}", opt_dl.text());
    assert!(opt_dl.stdout.contains("tau-confluence-prioritization"), "{}", opt_dl.text());
    assert!(opt_dl.stdout.contains("Deadlock reached"), "{}", opt_dl.text());
}

#[test]
fn fail_closed_on_invalid_confluence_and_constrained_specs() {
    // 1. Invariant observes `pc[w] = "prep"`, so Prep(w) hides an observation boundary.
    let obs_all =
        STAGED_SPEC.replace("Safety == shared < 3", "Safety == shared < 3 /\\ \\A w \\in Workers : (pc[w] = \"prep\" => shared <= 2)");
    let dir1b = tlx_testkit::TempDir::with_spec("conf-obs-all", &obs_all, STAGED_CFG);
    let r1b = tlx_testkit::tlx_default!()
        .check("Staged.tla")
        .args(["-interp", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir1b.join("proofs"))
        .dir(&dir1b)
        .run();
    assert_eq!(r1b.code, 0, "{}", r1b.text());
    assert!(!r1b.stdout.contains("tau-confluence-prioritization"), "{}", r1b.text());

    // 2. Non-commuting sibling reads `pc` across workers without mutex.
    let noncomm_spec = STAGED_SPEC.replace("Commit(w) ==", "Commit(w) == (\\E u \\in Workers : pc[u] = \"ready\") /\\");
    let dir2 = tlx_testkit::TempDir::with_spec("conf-noncomm", &noncomm_spec, STAGED_CFG);
    let r2 = tlx_testkit::tlx_default!()
        .check("Staged.tla")
        .args(["-interp", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir2.join("proofs"))
        .dir(&dir2)
        .run();
    assert_eq!(r2.code, 0, "{}", r2.text());
    assert!(!r2.stdout.contains("tau-confluence-prioritization"), "{}", r2.text());

    // 3. Runtime-error-before-guard in sibling action must NOT be hidden by tau.
    let err_spec = r#"---- MODULE ErrBeforeGuard ----
EXTENDS Integers
VARIABLES p, x
Init == p = "a" /\ x = 0
Tau == p = "a" /\ p' = "b" /\ UNCHANGED x
Bad == (1 \div 0 = 0) /\ p = "b" /\ x' = 1 /\ UNCHANGED p
Other == x < 1 /\ x' = x + 1 /\ UNCHANGED p
Next == Tau \/ Bad \/ Other
Inv == x <= 1
====
"#;
    let err_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir3 = tlx_testkit::TempDir::with_spec("conf-err-guard", err_spec, err_cfg);
    let r3 = tlx_testkit::tlx_default!()
        .check("ErrBeforeGuard.tla")
        .args(["-interp", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir3.join("proofs"))
        .dir(&dir3)
        .run();
    assert_ne!(r3.code, 0, "division by zero must NOT be hidden: {}", r3.text());
    assert!(!r3.stdout.contains("tau-confluence-prioritization"), "{}", r3.text());

    // 4. Non-reflexive `ACTION_CONSTRAINT`, `AngleAction`, tau-observing `PROPERTY`, temporal
    //    `PROPERTY`, and `-tlc` decline, while tau-preserving `CONSTRAINT` and tau-invisible
    //    reflexive `[][A]_sub` `PROPERTY` now certify.
    let con_spec = STAGED_SPEC.replace(
        "====",
        "StateCon == shared <= 2\nBadActCon == shared' /= shared\nAngleCon == <<shared' = (shared + 1) % 3>>_<<pc, shared>>\nActProp == [][shared' >= 0]_shared\nObsActProp == [][shared' >= 0]_<<pc, shared>>\nLiveProp == <>(shared = 1)\n====",
    );
    for extra_cfg in ["CONSTRAINT StateCon\n", "PROPERTY ActProp\n"] {
        let cfg = format!("{STAGED_CFG}{extra_cfg}");
        let dir_c = tlx_testkit::TempDir::with_spec("conf-constrained-ok", &con_spec, &cfg);
        let rc = tlx_testkit::tlx_default!()
            .check("Staged.tla")
            .args(["-interp", "-noautosymmetry", "-optimize"])
            .env("TLX_PROOF_DIR", dir_c.join("proofs"))
            .dir(&dir_c)
            .run();
        assert_eq!(rc.code, 0, "expected certification for {extra_cfg}: {}", rc.text());
        assert!(rc.stdout.contains("tau-confluence-prioritization"), "expected confluence for {extra_cfg}: {}", rc.text());
        let lean = read_single_lean(&dir_c.join("proofs"));
        assert!(lean.contains("theorem constrained_optimization_correct"), "missing constrained theorem for {extra_cfg}");
    }
    for extra_cfg in ["ACTION_CONSTRAINT BadActCon\n", "ACTION_CONSTRAINT AngleCon\n", "PROPERTY ObsActProp\n", "PROPERTY LiveProp\n"] {
        let cfg = format!("{STAGED_CFG}{extra_cfg}");
        let dir_c = tlx_testkit::TempDir::with_spec("conf-constrained-refuse", &con_spec, &cfg);
        let rc = tlx_testkit::tlx_default!()
            .check("Staged.tla")
            .args(["-interp", "-noautosymmetry", "-optimize"])
            .env("TLX_PROOF_DIR", dir_c.join("proofs"))
            .dir(&dir_c)
            .run();
        assert!(!rc.stdout.contains("tau-confluence-prioritization"), "must refuse {extra_cfg}: {}", rc.text());
    }

    // 5. `-tlc` mode bypasses optimization completely.
    let dir_tlc = tlx_testkit::TempDir::with_spec("conf-tlc", STAGED_SPEC, STAGED_CFG);
    let r_tlc = tlx_testkit::tlx_default!().check("Staged.tla").args(["-interp", "-tlc", "-optimize"]).dir(&dir_tlc).run();
    assert_eq!(r_tlc.code, 0, "{}", r_tlc.text());
    assert!(!r_tlc.stdout.contains("tau-confluence-prioritization"), "{}", r_tlc.text());
}

#[test]
fn nested_except_with_dynamic_outer_index_preserves_inner_read_and_violation() {
    // Regression: in `table' = [table EXCEPT ![row][pc] = TRUE]`, `row` is
    // state-dependent; the inner index `pc` MUST still be recorded as read so
    // `Prep` (`pc = "prep" -> "ready"`) cannot prioritize ahead of `Write` and
    // hide the reachable `table[1]["prep"] = TRUE` violation of `Inv`.
    let spec = r#"---- MODULE NestedExceptRead ----
EXTENDS Naturals
VARIABLES pc, row, table
Init ==
  /\ pc = "prep"
  /\ row = 1
  /\ table = [r \in {1, 2} |-> [p \in {"prep", "ready"} |-> FALSE]]
Prep ==
  /\ pc = "prep"
  /\ pc' = "ready"
  /\ UNCHANGED <<row, table>>
Write ==
  /\ table' = [table EXCEPT ![row][pc] = TRUE]
  /\ UNCHANGED <<pc, row>>
Next == Prep \/ Write
Inv == ~table[1]["prep"]
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("conf-nested-except", spec, cfg);

    let base =
        tlx_testkit::tlx_default!().check("NestedExceptRead.tla").args(["-interp", "-workers", "1", "-noautosymmetry"]).dir(&dir).run();
    assert_eq!(base.code, 12, "{}", base.text());
    assert!(base.stdout.contains("Invariant Inv is violated"), "{}", base.text());

    for tier in ["-interp", "-compile"] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("NestedExceptRead.tla")
            .args([tier, "-workers", "1", "-noautosymmetry", "-optimize"])
            .env("TLX_PROOF_DIR", dir.join(format!("proofs-{tier}")))
            .dir(&dir);
        if tier == "-compile" {
            cmd.env("TLX_PARANOID", "1");
        }
        let opt = cmd.run();
        assert_eq!(opt.code, 12, "tier={tier}: {}", opt.text());
        assert!(opt.stdout.contains("Invariant Inv is violated"), "tier={tier}: {}", opt.text());
        assert!(!opt.stdout.contains("tau-confluence-prioritization"), "tier={tier}: {}", opt.text());
    }
}

#[test]
fn syntactic_perturbation_invariance_certifies_and_matches_counts() {
    // 1. Reordered `Next` disjuncts (`Commit(w) \/ Prep(w)` vs `Prep(w) \/ Commit(w)`)
    //    must certify and achieve identical reduced counts.
    let dir_a = tlx_testkit::TempDir::with_spec("conf-order-a", STAGED_SPEC, STAGED_CFG);
    let ra = tlx_testkit::tlx_default!()
        .check("Staged.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .dir(&dir_a)
        .run();
    assert_eq!(ra.code, 0, "{}", ra.text());
    assert!(ra.stdout.contains("tau-confluence-prioritization"), "{}", ra.text());

    let reordered = STAGED_SPEC.replace("Prep(w) \\/ Commit(w)", "Commit(w) \\/ Prep(w)");
    let dir_b = tlx_testkit::TempDir::with_spec("conf-order-b", &reordered, STAGED_CFG);
    let rb = tlx_testkit::tlx_default!()
        .check("Staged.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .dir(&dir_b)
        .run();
    assert_eq!(rb.code, 0, "{}", rb.text());
    assert!(rb.stdout.contains("tau-confluence-prioritization"), "{}", rb.text());
    assert_eq!(extract_counts(&rb.stdout), extract_counts(&ra.stdout));

    // 2. Reversed inequalities (`0 < n`, `Bound > m`), `0..2` vs `1..3` domain,
    //    `.cfg` constant override (`Bound <- MCBound`), and `ConstOracle` evaluation
    //    of closed `IF/THEN/ELSE` expressions.
    let cfg_override_spec = r#"---- MODULE PerturbedNat ----
EXTENDS Naturals
CONSTANT Bound
VARIABLES n, x
MCBound == IF 1 < 2 THEN 3 ELSE 0
Init == n = Bound /\ x = 0
StepX == x < 3 /\ x' = x + 1 /\ UNCHANGED n
Drain == 0 < n /\ n' = n - 1 /\ UNCHANGED x
Next == StepX \/ Drain
Inv == n \in Nat /\ x \in 0..3
====
"#;
    let cfg_ov = "CONSTANT Bound <- MCBound\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_ov = tlx_testkit::TempDir::with_spec("conf-cfg-ov", cfg_override_spec, cfg_ov);
    let rov = tlx_testkit::tlx_default!()
        .check("PerturbedNat.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", dir_ov.join("proofs"))
        .dir(&dir_ov)
        .run();
    assert_eq!(rov.code, 0, "{}", rov.text());
    assert!(rov.stdout.contains("tau-confluence-prioritization"), "{}", rov.text());
    let lean_ov = read_single_lean(&dir_ov.join("proofs"));
    assert!(lean_ov.contains("theorem const_subst_sound"), "expected structured ConstSubst confluence theorem");
    assert!(lean_ov.contains("const_subst_confluence_certificate"));

    // 3. Bounded increment with reversed guard (`3 > n`) and `1..3` vs `0..2` index domain
    //    plus multi-parameter action split (`\E a \in A, b \in B : ...`).
    let multiparam_spec = r#"---- MODULE MultiParam ----
EXTENDS Naturals
VARIABLES pc, shared
A == 0..1
B == 1..2
Init == pc = [k \in {1, 2, 3, 4} |-> "prep"] /\ shared = 0
Prep(a, b) ==
  /\ pc[a * 2 + b] = "prep"
  /\ pc' = [pc EXCEPT ![a * 2 + b] = "ready"]
  /\ UNCHANGED shared
Commit(a, b) ==
  /\ pc[a * 2 + b] = "ready"
  /\ shared < 2
  /\ shared' = shared + 1
  /\ pc' = [pc EXCEPT ![a * 2 + b] = "done"]
Next == \E a \in A, b \in B : Commit(a, b) \/ Prep(a, b)
Inv == shared <= 2
====
"#;
    let mp_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_mp = tlx_testkit::TempDir::with_spec("conf-multiparam", multiparam_spec, mp_cfg);
    let base_mp = tlx_testkit::tlx_default!().check("MultiParam.tla").args(["-interp", "-noautosymmetry", "-noproject"]).dir(&dir_mp).run();
    assert_eq!(base_mp.code, 0, "{}", base_mp.text());
    let opt_mp = tlx_testkit::tlx_default!()
        .check("MultiParam.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .dir(&dir_mp)
        .run();
    assert_eq!(opt_mp.code, 0, "{}", opt_mp.text());
    assert!(opt_mp.stdout.contains("tau-confluence-prioritization"), "{}", opt_mp.text());
    assert!(extract_counts(&opt_mp.stdout).1 < extract_counts(&base_mp.stdout).1);
}

#[test]
fn nested_bounded_quantifiers_in_safety_and_guards_stay_bounded() {
    // Regression: 5 nested `\E i \in 1..32` (`32^5 = 33,554,432` tuples) in `Safety`
    // must hit the cumulative unroll budget rather than hanging during startup analysis.
    let nested_safety = STAGED_SPEC.replace(
        "Safety == shared < 3",
        "Safety == shared < 3 /\\ (\\E a \\in 1..32 : \\E b \\in 1..32 : \\E c \\in 1..32 : \\E d \\in 1..32 : \\E e \\in 1..32 : a + b + c + d + e >= 5)",
    );
    let dir = tlx_testkit::TempDir::with_spec("conf-nested-quant", &nested_safety, STAGED_CFG);
    let opt =
        tlx_testkit::tlx_default!().check("Staged.tla").args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"]).dir(&dir).run();
    assert_eq!(opt.code, 0, "{}", opt.text());
    assert!(opt.stdout.contains("tau-confluence-prioritization"), "{}", opt.text());

    // When the nested quantifier mentions `pc`, conservative fallback marks `pc` observed
    // and fails closed without hanging.
    let nested_pc = STAGED_SPEC.replace(
        "Safety == shared < 3",
        "Safety == shared < 3 /\\ (\\E a \\in 1..32 : \\E b \\in 1..32 : \\E c \\in 1..32 : \\E d \\in 1..32 : \\E e \\in 1..32 : a + b + c + d + e >= 5 /\\ (\\A w \\in Workers : pc[w] = pc[w]))",
    );
    let dir_pc = tlx_testkit::TempDir::with_spec("conf-nested-quant-pc", &nested_pc, STAGED_CFG);
    let pc_res = tlx_testkit::tlx_default!()
        .check("Staged.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .dir(&dir_pc)
        .run();
    assert_eq!(pc_res.code, 0, "{}", pc_res.text());
    assert!(!pc_res.stdout.contains("tau-confluence-prioritization"), "{}", pc_res.text());
}

#[test]
fn constrained_2d_fifo_clock_certifies_and_matches_across_tiers_and_workers() {
    // MCLamportMutex-shaped constrained 2D-slot FIFO/channel + Lamport clock + SetUnion acks.
    let spec = r#"---- MODULE ConstrainedFifoClock ----
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS Proc, MaxClock
VARIABLES pc, clock, ack, chan, net

Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ clock = [p \in Proc |-> 0]
  /\ ack = [p \in Proc |-> {}]
  /\ chan = [p \in Proc |-> [q \in Proc |-> "empty"]]
  /\ net = [p \in Proc |-> [q \in Proc |-> <<>>]]

Request(p) ==
  /\ pc[p] = "idle"
  /\ clock[p] <= MaxClock
  /\ \A q \in Proc : chan[p][q] = "empty"
  /\ clock' = [clock EXCEPT ![p] = @ + 1]
  /\ pc' = [pc EXCEPT ![p] = "waiting"]
  /\ chan' = [chan EXCEPT ![p] = [q \in Proc |-> "sent"]]
  /\ net' = [net EXCEPT ![p] = [q \in Proc |-> Append(@[q], clock[p] + 1)]]
  /\ UNCHANGED ack

ReceiveAck(p, q) ==
  /\ chan[p][q] = "sent"
  /\ chan' = [chan EXCEPT ![p][q] = "delivered"]
  /\ net' = [net EXCEPT ![p][q] = Tail(@)]
  /\ ack' = [ack EXCEPT ![p] = @ \cup {q}]
  /\ UNCHANGED <<pc, clock>>

Enter(p) ==
  /\ pc[p] = "waiting"
  /\ Proc \subseteq ack[p]
  /\ pc' = [pc EXCEPT ![p] = "crit"]
  /\ UNCHANGED <<clock, ack, chan, net>>

Exit(p) ==
  /\ pc[p] = "crit"
  /\ \A q \in Proc : chan[p][q] = "delivered"
  /\ pc' = [pc EXCEPT ![p] = "idle"]
  /\ ack' = [ack EXCEPT ![p] = {}]
  /\ chan' = [chan EXCEPT ![p] = [q \in Proc |-> "empty"]]
  /\ UNCHANGED <<clock, net>>

Next ==
  \E p \in Proc :
    \/ Request(p)
    \/ (\E q \in Proc : ReceiveAck(p, q))
    \/ Enter(p)
    \/ Exit(p)

ClockConstraint == \A p \in Proc : clock[p] <= MaxClock
StepConstraint == clock' = clock \/ \A p \in Proc : clock'[p] >= clock[p]
TypeOK ==
  /\ pc \in [Proc -> {"idle", "waiting", "crit"}]
  /\ clock \in [Proc -> Nat]
  /\ ack \in [Proc -> SUBSET Proc]
  /\ chan \in [Proc -> [Proc -> {"empty", "sent", "delivered"}]]
Safety == \A p \in Proc : clock[p] <= MaxClock + 1
====
"#;
    let cfg = "\
CONSTANTS
  Proc = {p1, p2, p3}
  MaxClock = 1
INIT Init
NEXT Next
CONSTRAINT ClockConstraint
ACTION_CONSTRAINT StepConstraint
INVARIANTS
  TypeOK
  Safety
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::with_spec("conf-2d-fifo", spec, cfg);

    let base = tlx_testkit::tlx_default!()
        .check("ConstrainedFifoClock.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-noproject"])
        .dir(&dir)
        .run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (base_gen, base_dist) = extract_counts(&base.stdout);

    let interp_opt = tlx_testkit::tlx_default!()
        .check("ConstrainedFifoClock.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir.join("proofs-i"))
        .dir(&dir)
        .run();
    assert_eq!(interp_opt.code, 0, "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("tau-confluence-prioritization"), "{}", interp_opt.text());
    let (opt_gen, opt_dist) = extract_counts(&interp_opt.stdout);
    assert!(opt_dist < base_dist, "expected fewer distinct states: {opt_dist} vs {base_dist}");
    assert!(opt_gen < base_gen, "expected fewer generated states: {opt_gen} vs {base_gen}");
    let lean = read_single_lean(&dir.join("proofs-i"));
    assert!(lean.contains("theorem constrained_optimization_correct"));
    assert!(lean.contains("def antiMonoObsSet"));
    assert!(!lean.contains("sorry"));

    for workers in ["1", "4"] {
        let comp = tlx_testkit::tlx_default!()
            .check("ConstrainedFifoClock.tla")
            .args(["-compile", "-workers", workers, "-noautosymmetry", "-optimize"])
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .run();
        assert_eq!(comp.code, 0, "workers={workers}: {}", comp.text());
        assert!(comp.stdout.contains("tau-confluence-prioritization"), "workers={workers}: {}", comp.text());
        assert_eq!(extract_counts(&comp.stdout), (opt_gen, opt_dist), "workers={workers}");
    }
}

#[test]
fn constrained_monotone_setunion_dag_round_certifies_and_reduces() {
    // TLCSailfish2-shaped constrained DAG/round model with monotone `SetUnion` vertices,
    // anti-monotone set invariant, and upward-monotone cardinality quorum guard.
    let spec = r#"---- MODULE ConstrainedDagRound ----
EXTENDS Naturals, FiniteSets

CONSTANTS Nodes, MaxRound
VARIABLES round, stage, dag

Rounds == 1..MaxRound

Init ==
  /\ round = [n \in Nodes |-> 1]
  /\ stage = [n \in Nodes |-> [r \in Rounds |-> "init"]]
  /\ dag = [r \in Rounds |-> {}]

Prepare(n, r) ==
  /\ stage[n][r] = "init"
  /\ stage' = [stage EXCEPT ![n][r] = "sent"]
  /\ dag' = [dag EXCEPT ![r] = @ \cup {n}]
  /\ UNCHANGED round

Advance(n) ==
  /\ round[n] <= MaxRound
  /\ Cardinality(dag[1]) >= 2
  /\ round' = [round EXCEPT ![n] = @ + 1]
  /\ UNCHANGED <<stage, dag>>

Next ==
  \E n \in Nodes :
    \/ (\E r \in Rounds : Prepare(n, r))
    \/ Advance(n)

RoundConstraint == \A n \in Nodes : round[n] <= MaxRound
TypeOK ==
  /\ round \in [Nodes -> Nat]
  /\ stage \in [Nodes -> [Rounds -> {"init", "sent"}]]
  /\ \A r \in Rounds : \A x \in dag[r] : x \in Nodes
RoundBound == \A n \in Nodes : round[n] <= MaxRound + 1
====
"#;
    let cfg = "\
CONSTANTS
  Nodes = {n1, n2, n3}
  MaxRound = 2
INIT Init
NEXT Next
CONSTRAINT RoundConstraint
INVARIANTS
  TypeOK
  RoundBound
CHECK_DEADLOCK FALSE
";
    let dir = tlx_testkit::TempDir::with_spec("conf-dag-round", spec, cfg);

    let base = tlx_testkit::tlx_default!()
        .check("ConstrainedDagRound.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-noproject"])
        .dir(&dir)
        .run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (_, base_dist) = extract_counts(&base.stdout);

    let interp_opt = tlx_testkit::tlx_default!()
        .check("ConstrainedDagRound.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .run();
    assert_eq!(interp_opt.code, 0, "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("tau-confluence-prioritization"), "{}", interp_opt.text());
    let opt_counts = extract_counts(&interp_opt.stdout);
    assert!(opt_counts.1 < base_dist, "expected fewer distinct states: {} vs {base_dist}", opt_counts.1);
    let lean = read_single_lean(&dir.join("proofs"));
    assert!(lean.contains(".union"));
    assert!(lean.contains("theorem constrained_optimization_correct"));

    let comp_opt = tlx_testkit::tlx_default!()
        .check("ConstrainedDagRound.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .dir(&dir)
        .run();
    assert_eq!(comp_opt.code, 0, "{}", comp_opt.text());
    assert_eq!(extract_counts(&comp_opt.stdout), opt_counts);
}

#[test]
fn two_d_single_writer_disk_and_onesided_right_mover_with_perturbations() {
    // DiskSynod-shaped 2D single-writer disk micro-step (`disk[d][p]`, `blocksRead[p][d]`)
    // combined with one-sided Right-Mover `SetUnion` (`seen[p]' = seen[p] \cup {d}`) and
    // upward-monotone `MonoGuard` existential/cardinality reader (`Decide(p)`), plus
    // syntactic perturbations (operand order, helper defs, `PhaseNe`/`PhaseIn`, reversed disjuncts).
    let spec_a = r#"---- MODULE DiskSynodShape ----
EXTENDS Naturals, FiniteSets

CONSTANTS Proc, Disk
VARIABLES pc, disk, blocksRead, seen, decided

Init ==
  /\ pc = [p \in Proc |-> "read"]
  /\ disk = [d \in Disk |-> [p \in Proc |-> 0]]
  /\ blocksRead = [p \in Proc |-> [d \in Disk |-> "unread"]]
  /\ seen = [p \in Proc |-> {}]
  /\ decided = [p \in Proc |-> FALSE]

Phase0Read(p, d) ==
  /\ blocksRead[p][d] = "unread"
  /\ blocksRead' = [blocksRead EXCEPT ![p][d] = "done"]
  /\ seen' = [seen EXCEPT ![p] = @ \cup {[disk |-> d, bal |-> disk[d][p]]}]
  /\ UNCHANGED <<pc, disk, decided>>

Decide(p) ==
  /\ pc[p] = "read"
  /\ \E m \in seen[p] : m.bal >= 0
  /\ Cardinality({m \in seen[p] : m.bal >= 0}) >= 2
  /\ pc' = [pc EXCEPT ![p] = "decided"]
  /\ decided' = [decided EXCEPT ![p] = TRUE]
  /\ UNCHANGED <<disk, blocksRead, seen>>

WriteDisk(p, d) ==
  /\ pc[p] /= "read"
  /\ blocksRead[p][d] = "done"
  /\ disk[d][p] < 1
  /\ disk' = [disk EXCEPT ![d][p] = @ + 1]
  /\ UNCHANGED <<pc, blocksRead, seen, decided>>

Next ==
  \E p \in Proc :
    \/ (\E d \in Disk : Phase0Read(p, d))
    \/ Decide(p)
    \/ (\E d \in Disk : WriteDisk(p, d))

Inv ==
  /\ \A p \in Proc : \A m \in seen[p] : m.disk \in Disk /\ m.bal >= 0
  /\ \A p \in Proc : decided[p] => pc[p] = "decided"
====
"#;
    // Syntactic perturbation: reversed disjuncts, helper defs, `{elem} \cup @`,
    // `2 <= Cardinality(...)`, `pc[p] \in {"decided"}` instead of `pc[p] /= "read"`,
    // flipped comparisons (`"unread" = ...`, `1 > ...`, `1 + @`).
    let spec_b = r#"---- MODULE DiskSynodShape ----
EXTENDS Naturals, FiniteSets

CONSTANTS Proc, Disk
VARIABLES pc, disk, blocksRead, seen, decided

HasQuorum(s) == 2 <= Cardinality({m \in s : 0 <= m.bal})
HasAny(s) == \E m \in s : 0 <= m.bal
AddBlock(s, d, b) == {[disk |-> d, bal |-> b]} \cup s

Init ==
  /\ pc = [p \in Proc |-> "read"]
  /\ disk = [d \in Disk |-> [p \in Proc |-> 0]]
  /\ blocksRead = [p \in Proc |-> [d \in Disk |-> "unread"]]
  /\ seen = [p \in Proc |-> {}]
  /\ decided = [p \in Proc |-> FALSE]

Phase0Read(p, d) ==
  /\ "unread" = blocksRead[p][d]
  /\ blocksRead' = [blocksRead EXCEPT ![p][d] = "done"]
  /\ seen' = [seen EXCEPT ![p] = AddBlock(@, d, disk[d][p])]
  /\ UNCHANGED <<pc, disk, decided>>

Decide(p) ==
  /\ "read" = pc[p]
  /\ HasQuorum(seen[p])
  /\ HasAny(seen[p])
  /\ pc' = [pc EXCEPT ![p] = "decided"]
  /\ decided' = [decided EXCEPT ![p] = TRUE]
  /\ UNCHANGED <<disk, blocksRead, seen>>

WriteDisk(p, d) ==
  /\ pc[p] \in {"decided"}
  /\ "done" = blocksRead[p][d]
  /\ 1 > disk[d][p]
  /\ disk' = [disk EXCEPT ![d][p] = 1 + @]
  /\ UNCHANGED <<pc, blocksRead, seen, decided>>

Next ==
  \E p \in Proc :
    \/ (\E d \in Disk : WriteDisk(p, d))
    \/ Decide(p)
    \/ (\E d \in Disk : Phase0Read(p, d))

Inv ==
  /\ \A p \in Proc : \A m \in seen[p] : m.disk \in Disk /\ 0 <= m.bal
  /\ \A p \in Proc : decided[p] => "decided" = pc[p]
====
"#;
    let cfg = "CONSTANTS\n  Proc = {p1, p2}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_a = tlx_testkit::TempDir::with_spec("conf-disk-a", spec_a, cfg);
    let dir_b = tlx_testkit::TempDir::with_spec("conf-disk-b", spec_b, cfg);

    let base = tlx_testkit::tlx_default!()
        .check("DiskSynodShape.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-noproject"])
        .dir(&dir_a)
        .run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (_, base_dist) = extract_counts(&base.stdout);

    let ra = tlx_testkit::tlx_default!()
        .check("DiskSynodShape.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .dir(&dir_a)
        .run();
    assert_eq!(ra.code, 0, "{}", ra.text());
    assert!(ra.stdout.contains("tau-confluence-prioritization"), "{}", ra.text());
    assert!(ra.stdout.contains("Phase0Read (x4)") && ra.stdout.contains("WriteDisk (x4)"), "{}", ra.text());
    let opt_counts = extract_counts(&ra.stdout);
    assert!(opt_counts.1 < base_dist, "expected fewer distinct states: {} vs {base_dist}", opt_counts.1);

    let rb = tlx_testkit::tlx_default!()
        .check("DiskSynodShape.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .dir(&dir_b)
        .run();
    assert_eq!(rb.code, 0, "{}", rb.text());
    assert!(rb.stdout.contains("tau-confluence-prioritization"), "{}", rb.text());
    assert!(rb.stdout.contains("Phase0Read (x4)") && rb.stdout.contains("WriteDisk (x4)"), "{}", rb.text());
    assert_eq!(extract_counts(&rb.stdout), opt_counts, "perturbation counts must match");

    // Tightening Inv so `decided[p]` triggers a violation must still be detected under prioritization.
    let bad = spec_a.replace("  /\\ \\A p \\in Proc : decided[p] => pc[p] = \"decided\"", "  /\\ \\A p \\in Proc : ~decided[p]");
    let dir_bad = tlx_testkit::TempDir::with_spec("conf-disk-bad", &bad, cfg);
    let rbad = tlx_testkit::tlx_default!()
        .check("DiskSynodShape.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .dir(&dir_bad)
        .run();
    assert_eq!(rbad.code, 12, "{}", rbad.text());
    assert!(rbad.stdout.contains("tau-confluence-prioritization"), "{}", rbad.text());
    assert!(rbad.stdout.contains("Invariant Inv is violated"), "{}", rbad.text());
}

#[test]
fn declared_symmetry_and_int_scalarset_compose_with_confluence() {
    let tla = include_str!("../../../proofs/confluence/ConstrainedSetClock.tla");
    let decl_cfg = include_str!("../../../proofs/confluence/ConstrainedSetClock.cfg");

    // 1. Declared `.cfg` `SYMMETRY Perms` composes with constrained 2D + SetUnion confluence
    //    and strictly reduces beyond declared SYMMETRY alone across -interp/-compile/workers.
    let dir_decl = tlx_testkit::TempDir::with_spec("conf-decl-sym", tla, decl_cfg);
    let decl_base =
        tlx_testkit::tlx_default!().check("ConstrainedSetClock.tla").args(["-interp", "-workers", "1", "-noproject"]).dir(&dir_decl).run();
    assert_eq!(decl_base.code, 0, "{}", decl_base.text());
    let (_, decl_base_dist) = extract_counts(&decl_base.stdout);

    let decl_opt = tlx_testkit::tlx_default!()
        .check("ConstrainedSetClock.tla")
        .args(["-interp", "-workers", "1", "-optimize"])
        .env("TLX_SYMMETRY_PARANOID", "1")
        .env("TLX_PROOF_DIR", dir_decl.join("proofs-decl"))
        .dir(&dir_decl)
        .run();
    assert_eq!(decl_opt.code, 0, "{}", decl_opt.text());
    assert!(decl_opt.stdout.contains("tau-confluence-prioritization"), "{}", decl_opt.text());
    assert!(decl_opt.stdout.contains("composed with symmetry Permutations(Proc)"), "{}", decl_opt.text());
    let decl_opt_counts = extract_counts(&decl_opt.stdout);
    assert!(decl_opt_counts.1 < decl_base_dist, "composed {} vs declared-only {decl_base_dist}", decl_opt_counts.1);
    let lean_decl = read_single_lean(&dir_decl.join("proofs-decl"));
    assert!(lean_decl.contains("namespace TlxOptimization.GeneratedConfluenceSymmetry"));
    assert!(lean_decl.contains("theorem constrained_optimization_correct"));
    assert!(lean_decl.contains("theorem symmetry_constrained_certificate"));

    for workers in ["1", "4"] {
        let comp = tlx_testkit::tlx_default!()
            .check("ConstrainedSetClock.tla")
            .args(["-compile", "-workers", workers, "-optimize"])
            .env("TLX_PARANOID", "1")
            .dir(&dir_decl)
            .run();
        assert_eq!(comp.code, 0, "workers={workers}: {}", comp.text());
        assert_eq!(extract_counts(&comp.stdout), decl_opt_counts, "workers={workers}");
    }

    // 2. Automatic `SymGroupKind::Int` scalarset (`1..3` AND `0..2` perturbation) composes
    //    with constrained 2D + SetUnion confluence, emits `sorts_valid`, and matches counts.
    for (tag, proc_set) in [("conf-int-1based", "{1, 2, 3}"), ("conf-int-0based", "{0, 1, 2}")] {
        let int_cfg = format!(
            "CONSTANTS\n  Proc = {proc_set}\n  MaxClock = 1\nINIT Init\nNEXT Next\nCONSTRAINT ClockConstraint\nACTION_CONSTRAINT StepConstraint\nPROPERTY StepProp\nINVARIANTS\n  TypeOK\n  ClockBounded\nCHECK_DEADLOCK FALSE\n"
        );
        let dir_int = tlx_testkit::TempDir::with_spec(tag, tla, &int_cfg);
        let r_int = tlx_testkit::tlx_default!()
            .check("ConstrainedSetClock.tla")
            .args(["-compile", "-workers", "1", "-optimize"])
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", dir_int.join("proofs-int"))
            .dir(&dir_int)
            .run();
        assert_eq!(r_int.code, 0, "{tag}: {}", r_int.text());
        assert!(r_int.stdout.contains("tau-confluence-prioritization"), "{tag}: {}", r_int.text());
        assert!(r_int.stdout.contains("composed with symmetry Permutations(Proc)"), "{tag}: {}", r_int.text());
        assert_eq!(extract_counts(&r_int.stdout), decl_opt_counts, "{tag} must match model-value counts");
        let lean_int = read_single_lean(&dir_int.join("proofs-int"));
        assert!(lean_int.contains("theorem sorts_valid :"));
        assert!(lean_int.contains("checkConfluenceSymModelSorts"));
        assert!(lean_int.contains("theorem constrained_optimization_correct"));
    }

    // 3. Fail-closed revert when declared `.cfg` `SYMMETRY` is broken / uncertified:
    //    `Init` breaks symmetry on `p1`, so uncertified tau-confluence MUST NOT remain installed.
    let broken_sym_tla =
        tla.replace("clock = [p \\in Proc |-> 0]", "clock = [p \\in Proc |-> IF p = CHOOSE x \\in Proc : x = x THEN 0 ELSE 0]");
    let broken_sym_cfg = "\
CONSTANTS
  Proc = {p1, p2, p3}
  p1 = p1
  MaxClock = 1
INIT Init
NEXT Next
SYMMETRY Perms
CONSTRAINT ClockConstraint
INVARIANTS
  TypeOK
  ClockBounded
CHECK_DEADLOCK FALSE
";
    let broken_init_tla = broken_sym_tla.replace("CONSTANTS Proc, MaxClock", "CONSTANTS Proc, MaxClock, p1").replace(
        "clock = [p \\in Proc |-> IF p = CHOOSE x \\in Proc : x = x THEN 0 ELSE 0]",
        "clock = [p \\in Proc |-> IF p = p1 THEN 1 ELSE 0]",
    );
    let dir_broken = tlx_testkit::TempDir::with_spec("conf-broken-decl-sym", &broken_init_tla, broken_sym_cfg);
    let r_broken =
        tlx_testkit::tlx_default!().check("ConstrainedSetClock.tla").args(["-interp", "-workers", "1", "-optimize"]).dir(&dir_broken).run();
    assert_eq!(r_broken.code, 0, "{}", r_broken.text());
    assert!(
        !r_broken.stdout.contains("tau-confluence-prioritization"),
        "uncertified declared SYMMETRY must fail closed and revert confluence:\n{}",
        r_broken.text()
    );
}

#[test]
fn negative_soundness_constraint_boundary_and_nonmonotone_set_reads() {
    // 1. Tau action crossing `CONSTRAINT` boundary (`c' = c + 1` with `CONSTRAINT c <= 1`) MUST refuse.
    let cross_spec = r#"---- MODULE CrossConstraint ----
EXTENDS Naturals
VARIABLES c, x
Init == c = 0 /\ x = 0
TauCross == c < 2 /\ c' = c + 1 /\ UNCHANGED x
Other == x < 2 /\ x' = x + 1 /\ UNCHANGED c
Next == TauCross \/ Other
Con == c <= 1
Inv == x <= 2
====
"#;
    let cross_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Con\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_cross = tlx_testkit::TempDir::with_spec("conf-cross-con", cross_spec, cross_cfg);
    let r_cross =
        tlx_testkit::tlx_default!().check("CrossConstraint.tla").args(["-interp", "-noautosymmetry", "-optimize"]).dir(&dir_cross).run();
    assert_eq!(r_cross.code, 0, "{}", r_cross.text());
    assert!(!r_cross.stdout.contains("tau-confluence-prioritization"), "{}", r_cross.text());

    // 2. Boundary-check invariant (`¬ constraint u ∧ ¬ safe u`):
    //    Valid tau (`pc: "a" -> "b"`) preserves `CONSTRAINT` and `INVARIANT` while sibling `Jump`
    //    produces an un-admitted boundary successor violating BOTH `CONSTRAINT` (`x <= 1`) AND `Inv` (`x <= 1`).
    //    Confluence MUST STILL detect the boundary invariant violation (exit 12)!
    let boundary_spec = r#"---- MODULE BoundaryViolation ----
EXTENDS Naturals
VARIABLES pc, x
Init == pc = "a" /\ x = 0
Tau == pc = "a" /\ pc' = "b" /\ UNCHANGED x
Jump == x < 2 /\ x' = 2 /\ UNCHANGED pc
Next == Tau \/ Jump
Con == x <= 1
Inv == x <= 1
====
"#;
    let boundary_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Con\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_b = tlx_testkit::TempDir::with_spec("conf-boundary-viol", boundary_spec, boundary_cfg);
    for args in [
        vec!["-interp", "-workers", "1", "-noautosymmetry", "-noproject"],
        vec!["-interp", "-workers", "1", "-noautosymmetry", "-optimize"],
        vec!["-compile", "-workers", "1", "-noautosymmetry", "-optimize"],
    ] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("BoundaryViolation.tla").args(&args).dir(&dir_b);
        if args.contains(&"-compile") {
            cmd.env("TLX_PARANOID", "1");
        }
        let r = cmd.run();
        assert_eq!(r.code, 12, "args={args:?}: {}", r.text());
        assert!(r.stdout.contains("Invariant Inv is violated"), "args={args:?}: {}", r.text());
        if args.contains(&"-optimize") {
            assert!(r.stdout.contains("tau-confluence-prioritization"), "args={args:?}: {}", r.text());
        }
    }

    // 2b. Boundary-only masking case (`Con == x <= 1`, `Inv == x <= 1 \/ pc = "b"`):
    //     `Jump` before `Tau` reaches un-admitted `(pc="a", x=2)` violating `Inv`,
    //     while `Tau` then `Jump` reaches `(pc="b", x=2)` where `Inv` holds.
    //     Prioritizing `Tau` would mask the un-admitted boundary violation, so confluence
    //     MUST refuse and report `Invariant Inv is violated` in both `-interp` and `-compile`.
    let mask_spec = boundary_spec.replace("Inv == x <= 1", "Inv == x <= 1 \\/ pc = \"b\"");
    let dir_mask = tlx_testkit::TempDir::with_spec("conf-boundary-mask", &mask_spec, boundary_cfg);
    for args in [
        vec!["-interp", "-workers", "1", "-noautosymmetry", "-optimize"],
        vec!["-compile", "-workers", "1", "-noautosymmetry", "-optimize"],
    ] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("BoundaryViolation.tla").args(&args).dir(&dir_mask);
        if args.contains(&"-compile") {
            cmd.env("TLX_PARANOID", "1");
        }
        let r = cmd.run();
        assert_eq!(r.code, 12, "boundary-mask args={args:?}: {}", r.text());
        assert!(r.stdout.contains("Invariant Inv is violated"), "boundary-mask args={args:?}: {}", r.text());
        assert!(
            !r.stdout.contains("tau-confluence-prioritization"),
            "boundary-mask must refuse tau-confluence args={args:?}: {}",
            r.text()
        );
    }

    // 3. Non-monotone set read under `SetUnion` (`s = {}`, `Cardinality(s) = 0`, `1 \notin s`)
    //    MUST refuse prioritization and detect reachable violation that only fires when `s = {}`.
    for (tag, guard) in
        [("conf-nonmono-eq-empty", "s = {}"), ("conf-nonmono-card-eq", "Cardinality(s) = 0"), ("conf-nonmono-notin", "1 \\notin s")]
    {
        let nm_spec = format!(
            r#"---- MODULE NonMonoSet ----
EXTENDS Naturals, FiniteSets
VARIABLES pc, s, bad
Init == pc = "a" /\ s = {{}} /\ bad = FALSE
Tau == pc = "a" /\ pc' = "b" /\ s' = s \cup {{1}} /\ UNCHANGED bad
Trap == {guard} /\ bad' = TRUE /\ UNCHANGED <<pc, s>>
Next == Tau \/ Trap
Inv == ~bad
====
"#
        );
        let nm_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let dir_nm = tlx_testkit::TempDir::with_spec(tag, &nm_spec, nm_cfg);
        let r_nm = tlx_testkit::tlx_default!()
            .check("NonMonoSet.tla")
            .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
            .env("TLX_PARANOID", "1")
            .dir(&dir_nm)
            .run();
        assert_eq!(r_nm.code, 12, "{tag}: must still catch violation: {}", r_nm.text());
        assert!(!r_nm.stdout.contains("tau-confluence-prioritization"), "{tag}: must refuse non-monotone read: {}", r_nm.text());
    }
}

#[test]
fn mono_guard_short_circuit_preserves_checked_overflow_across_tiers() {
    // Regression: growing `msgs` via `SetUnion` (`msgs \cup {1}`) can add an earlier
    // witness that short-circuits `\E m \in msgs : m + 1 <= 10` (with or without `TLCEval`),
    // streaming `Cardinality({m \in msgs : m + 1 <= 10}) >= 1`, or a disjunctive guard
    // `(1 \in msgs) \/ (1 \div 0 = 0)`, hiding a reachable checked runtime error (`compat.md` §0).
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (tag, guard, expected_err) in [
        ("conf-err-tlceval-exists", r"TLCEval(\E m \in msgs : m + 1 <= 10)", "Overflow"),
        ("conf-err-plain-exists", r"(\E m \in msgs : m + 1 <= 10)", "Overflow"),
        ("conf-err-card-filter", r"Cardinality({m \in msgs : m + 1 <= 10}) >= 1", "Overflow"),
        ("conf-err-disj-shortcircuit", r"((1 \in msgs) \/ (1 \div 0 = 0))", r"The second argument of \div is 0"),
    ] {
        let spec = format!(
            r#"---- MODULE Probe ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLES pc, msgs, ready, done
Init == pc = "init" /\ msgs = {{2147483647}} /\ ready = FALSE /\ done = FALSE
Deliver == pc = "init" /\ pc' = "sent" /\ msgs' = msgs \cup {{1}} /\ UNCHANGED <<ready, done>>
Start == ~ready /\ ready' = TRUE /\ UNCHANGED <<pc, msgs, done>>
Check == ready /\ ~done /\ {guard} /\ done' = TRUE /\ UNCHANGED <<pc, msgs, ready>>
Next == Deliver \/ Start \/ Check
Inv == done => ready
====
"#
        );
        let dir = tlx_testkit::TempDir::with_spec(tag, &spec, cfg);
        let plain = tlx_testkit::tlx_default!().check("Probe.tla").args(["-interp", "-tlc", "-workers", "1"]).dir(&dir).run();
        assert_ne!(plain.code, 0, "{tag} plain must error: {}", plain.text());
        assert!(plain.text().contains(expected_err), "{tag} plain missing {expected_err}: {}", plain.text());

        for mode in ["-interp", "-compile"] {
            let mut cmd = tlx_testkit::tlx_default!();
            cmd.check("Probe.tla").args([mode, "-workers", "1"]).dir(&dir);
            if mode == "-compile" {
                cmd.env("TLX_PARANOID", "1");
            }
            let r = cmd.run();
            assert_eq!(r.code, plain.code, "{tag} default {mode} must preserve plain error exit: {}", r.text());
            assert!(r.text().contains(expected_err), "{tag} default {mode} missing {expected_err}: {}", r.text());
            assert!(
                !r.stdout.contains("tau-confluence-prioritization"),
                "{tag} default {mode} must not relax non-total guard read: {}",
                r.text()
            );
        }
    }
}

#[test]
fn overlapping_numeric_phase_labels_preserve_standalone_and_composed_confluence() {
    let base_tla = include_str!("../../../proofs/confluence/ConstrainedSetClock.tla");
    let num_tla = base_tla
        .replace("\"idle\"", "0")
        .replace("\"waiting\"", "1")
        .replace("\"crit\"", "2")
        .replace("\"empty\"", "0")
        .replace("\"sent\"", "1")
        .replace("\"delivered\"", "2");
    let mk_cfg = |proc_set: &str| {
        format!(
            "CONSTANTS\n  Proc = {proc_set}\n  MaxClock = 1\nINIT Init\nNEXT Next\nCONSTRAINT ClockConstraint\nACTION_CONSTRAINT StepConstraint\nPROPERTY StepProp\nINVARIANTS\n  TypeOK\n  ClockBounded\nCHECK_DEADLOCK FALSE\n"
        )
    };

    // 1. Disjoint Int scalarset `Proc = {10, 11, 12}` with numeric `0/1/2` phases composes (55 / 34).
    let dir_10 = tlx_testkit::TempDir::with_spec("conf-numphase-10", &num_tla, &mk_cfg("{10, 11, 12}"));
    let r_10 = tlx_testkit::tlx_default!().check("ConstrainedSetClock.tla").args(["-interp", "-workers", "1"]).dir(&dir_10).run();
    assert_eq!(r_10.code, 0, "{}", r_10.text());
    assert!(r_10.stdout.contains("tau-confluence-prioritization (DeliverAck (x9), Enter (x3);"), "{}", r_10.text());
    assert!(r_10.stdout.contains("composed with symmetry Permutations(Proc)"), "{}", r_10.text());
    assert_eq!(extract_counts(&r_10.stdout), (55, 34));

    // 2. Overlapping `Proc = {0, 1, 2}` where `TypeOK` writes `{0, 1, 2}` (so `EquivSym` declines):
    //    default mode MUST still install all 12 standalone tau actions (190 / 135) instead of falling back to 5,809 / 1,331.
    let dir_0 = tlx_testkit::TempDir::with_spec("conf-numphase-0", &num_tla, &mk_cfg("{0, 1, 2}"));
    for mode in ["-interp", "-compile"] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("ConstrainedSetClock.tla").args([mode, "-workers", "1"]).dir(&dir_0);
        if mode == "-compile" {
            cmd.env("TLX_PARANOID", "1");
        }
        let r_0 = cmd.run();
        assert_eq!(r_0.code, 0, "{mode}: {}", r_0.text());
        assert!(r_0.stdout.contains("tau-confluence-prioritization (DeliverAck (x9), Enter (x3);"), "{mode}: {}", r_0.text());
        assert_eq!(extract_counts(&r_0.stdout), (190, 135), "{mode}");
    }

    // 3. Overlapping `Proc = {0, 1, 2}` with superset `0..3` in `TypeOK` (sort-separated `Plain` leaf):
    //    position-based `ScalarsetLayout` keeps `pc`/`chan` as `Phase` slots and composes full `Permutations(Proc)` (55 / 34)!
    let sep_tla = num_tla.replace("{0, 1, 2}", "0..3");
    let dir_sep = tlx_testkit::TempDir::with_spec("conf-numphase-0-sep", &sep_tla, &mk_cfg("{0, 1, 2}"));
    let r_sep = tlx_testkit::tlx_default!()
        .check("ConstrainedSetClock.tla")
        .args(["-compile", "-workers", "1"])
        .env("TLX_PARANOID", "1")
        .env("TLX_SYMMETRY_PARANOID", "1")
        .dir(&dir_sep)
        .run();
    assert_eq!(r_sep.code, 0, "{}", r_sep.text());
    assert!(r_sep.stdout.contains("tau-confluence-prioritization (DeliverAck (x9), Enter (x3);"), "{}", r_sep.text());
    assert!(r_sep.stdout.contains("composed with symmetry Permutations(Proc)"), "{}", r_sep.text());
    assert_eq!(extract_counts(&r_sep.stdout), (55, 34));
}

#[test]
fn declared_symmetry_augments_with_disjoint_int_scalarset_and_confluence() {
    let base_tla = include_str!("../../../proofs/confluence/ConstrainedSetClock.tla");
    let mixed_tla = base_tla
        .replace("CONSTANTS Proc, MaxClock", "CONSTANTS Proc, Disk, MaxClock")
        .replace("VARIABLES pc, clock, ack, chan", "VARIABLES pc, clock, ack, chan, busy")
        .replace(
            "  /\\ chan = [p \\in Proc |-> [q \\in Proc |-> \"empty\"]]",
            "  /\\ chan = [p \\in Proc |-> [q \\in Proc |-> \"empty\"]]\n  /\\ busy = [d \\in Disk |-> FALSE]",
        )
        .replace("  /\\ UNCHANGED ack", "  /\\ UNCHANGED <<ack, busy>>")
        .replace("  /\\ UNCHANGED <<pc, clock>>", "  /\\ UNCHANGED <<pc, clock, busy>>")
        .replace("  /\\ UNCHANGED <<clock, ack, chan>>", "  /\\ UNCHANGED <<clock, ack, chan, busy>>")
        .replace("  /\\ UNCHANGED clock", "  /\\ UNCHANGED <<clock, busy>>")
        .replace("    \\/ Exit(p)", "    \\/ Exit(p)\n  \\/ (\\E d \\in Disk : busy' = [busy EXCEPT ![d] = ~@] /\\ UNCHANGED vars)")
        .replace(
            "ClockBounded == \\A p \\in Proc : clock[p] <= MaxClock + 1",
            "ClockBounded == (\\A p \\in Proc : clock[p] <= MaxClock + 1) /\\ (busy \\in [Disk -> BOOLEAN])",
        );
    let decl_cfg = "\
CONSTANTS
  Proc = {p1, p2, p3}
  Disk = {10, 11}
  MaxClock = 1
INIT Init
NEXT Next
SYMMETRY Perms
CONSTRAINT ClockConstraint
ACTION_CONSTRAINT StepConstraint
PROPERTY StepProp
INVARIANTS
  TypeOK
  ClockBounded
CHECK_DEADLOCK FALSE
";
    let auto_cfg = decl_cfg.replace("SYMMETRY Perms\n", "");

    let dir_auto = tlx_testkit::TempDir::with_spec("conf-mixed-auto", &mixed_tla, &auto_cfg);
    let r_auto = tlx_testkit::tlx_default!().check("ConstrainedSetClock.tla").args(["-interp", "-workers", "1"]).dir(&dir_auto).run();
    assert_eq!(r_auto.code, 0, "auto: {}", r_auto.text());
    let auto_counts = extract_counts(&r_auto.stdout);

    let dir_decl = tlx_testkit::TempDir::with_spec("conf-mixed-decl", &mixed_tla, decl_cfg);
    for mode in ["-interp", "-compile"] {
        let proof_dir = dir_decl.join(format!("proofs-{mode}"));
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("ConstrainedSetClock.tla")
            .args([mode, "-workers", "1", "-optimize"])
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir_decl);
        if mode == "-compile" {
            cmd.env("TLX_PARANOID", "1");
        }
        let r = cmd.run();
        assert_eq!(r.code, 0, "decl {mode}: {}", r.text());
        assert!(r.stdout.contains("tau-confluence-prioritization (DeliverAck (x9), Enter (x3);"), "decl {mode}: {}", r.text());
        assert!(
            r.stdout.contains("Permutations(Proc)") && r.stdout.contains("Permutations(Disk)"),
            "decl {mode} must augment with disjoint Int factor Disk:\n{}",
            r.text()
        );
        assert_eq!(extract_counts(&r.stdout), auto_counts, "decl {mode} must match auto Disk x Proc counts");
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedConfluenceSymmetry"), "decl {mode}");
        assert!(lean.contains("theorem sorts_valid :"), "decl {mode} missing Int sort certificate");
        assert!(lean.contains("theorem constrained_optimization_correct"), "decl {mode}");
    }
}

#[test]
fn stutter_action_checks_preserve_partial_errors_and_allow_total_stutter_first() {
    let seq_tla = "\
---- MODULE ActionStutterSeq ----
EXTENDS Naturals, Sequences
VARIABLES pc, q
Init == pc = \"a\" /\\ q = <<1>>
Tau == pc = \"a\" /\\ pc' = \"b\" /\\ UNCHANGED q
Drain == Len(q) > 0 /\\ q' = Tail(q) /\\ UNCHANGED pc
Next == Tau \\/ Drain
Inv == Len(q) <= 1
Step == q' = Tail(q)
Prop == [][Step]_q
AC == Step \\/ q' = q
ACSafe == q' = q \\/ Step
ACPartialEq == (Tail(q))' = Tail(q)
ACPartialUnch == UNCHANGED Tail(q)
====
";
    let ovf_tla = "\
---- MODULE ActionStutterOvf ----
EXTENDS Naturals
VARIABLES pc, x
Init == pc = \"a\" /\\ x = 2147483646
Tau == pc = \"a\" /\\ pc' = \"b\" /\\ UNCHANGED x
Tick == x < 2147483647 /\\ x' = x + 1 /\\ UNCHANGED pc
Next == Tau \\/ Tick
Inv == x >= 0
Step == x' = x + 1
Prop == [][Step]_x
AC == Step \\/ x' = x
ACSafe == x' = x \\/ Step
ACPartialEq == (x + 1)' = x + 1
ACPartialUnch == UNCHANGED (x + 1)
====
";
    let mk_cfg = |clause: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{clause}\nCHECK_DEADLOCK FALSE\n");

    let cases: [(&str, &str, &str, &str, &[&str]); 2] = [
        (
            "seq",
            "ActionStutterSeq.tla",
            seq_tla,
            "Tail",
            &["PROPERTY Prop", "ACTION_CONSTRAINT AC", "ACTION_CONSTRAINT ACPartialEq", "ACTION_CONSTRAINT ACPartialUnch"],
        ),
        (
            "ovf",
            "ActionStutterOvf.tla",
            ovf_tla,
            "Overflow",
            &["PROPERTY Prop", "ACTION_CONSTRAINT AC", "ACTION_CONSTRAINT ACPartialEq", "ACTION_CONSTRAINT ACPartialUnch"],
        ),
    ];

    for (tag, file, tla, err_needle, failing_clauses) in cases {
        for (idx, clause) in failing_clauses.iter().enumerate() {
            let dir = tlx_testkit::TempDir::with_spec(&format!("conf-stutter-err-{tag}-{idx}"), tla, &mk_cfg(clause));
            let r_tlc = tlx_testkit::tlx_default!().check(file).args(["-interp", "-tlc", "-workers", "1"]).dir(&dir).run();
            assert_ne!(r_tlc.code, 0, "{tag}/{clause} plain must error: {}", r_tlc.text());
            assert!(r_tlc.text().contains(err_needle), "{tag}/{clause} plain missing {err_needle}: {}", r_tlc.text());

            for mode in ["-interp", "-compile"] {
                let mut cmd = tlx_testkit::tlx_default!();
                cmd.check(file).args([mode, "-workers", "1"]).dir(&dir);
                if mode == "-compile" {
                    cmd.env("TLX_PARANOID", "1");
                }
                let r = cmd.run();
                assert_ne!(r.code, 0, "{tag}/{clause} {mode} hid runtime error: {}", r.text());
                assert!(r.text().contains(err_needle), "{tag}/{clause} {mode} missing {err_needle}: {}", r.text());
                assert!(!r.stdout.contains("tau-confluence-prioritization"), "{tag}/{clause} {mode}: {}", r.text());
            }
        }

        // Safe stutter-first disjunction short-circuits the partial arm on every
        // stuttering tau edge and therefore certifies cleanly across tiers.
        let dir_safe = tlx_testkit::TempDir::with_spec(&format!("conf-stutter-safe-{tag}"), tla, &mk_cfg("ACTION_CONSTRAINT ACSafe"));
        let r_tlc = tlx_testkit::tlx_default!().check(file).args(["-interp", "-tlc", "-workers", "1"]).dir(&dir_safe).run();
        assert_eq!(r_tlc.code, 0, "{tag} safe plain: {}", r_tlc.text());
        for mode in ["-interp", "-compile"] {
            let mut cmd = tlx_testkit::tlx_default!();
            cmd.check(file).args([mode, "-workers", "1"]).dir(&dir_safe);
            if mode == "-compile" {
                cmd.env("TLX_PARANOID", "1");
            }
            let r = cmd.run();
            assert_eq!(r.code, 0, "{tag} safe {mode}: {}", r.text());
            assert!(r.stdout.contains("tau-confluence-prioritization (Tau;"), "{tag} safe {mode}: {}", r.text());
            assert_eq!(extract_counts(&r.stdout), (3, 3), "{tag} safe {mode}: {}", r.text());
        }
    }
}

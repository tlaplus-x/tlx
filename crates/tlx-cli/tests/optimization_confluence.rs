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

    let base = tlx_testkit::tlx_default!().check("Staged.tla").args(["-interp", "-workers", "1", "-noautosymmetry"]).dir(&dir).run();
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

    let base = tlx_testkit::tlx_default!().check("GcConfluence.tla").args(["-interp", "-workers", "1", "-noautosymmetry"]).dir(&dir).run();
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
    let base = tlx_testkit::tlx_default!().check("NatDec.tla").args(["-interp", "-noautosymmetry"]).dir(&dir).run();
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
    let base2 = tlx_testkit::tlx_default!().check("NatInc.tla").args(["-interp", "-noautosymmetry"]).dir(&dir2).run();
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

    // 4. `ACTION_CONSTRAINT`, diamond-sensitive `[][A]_sub`, temporal `PROPERTY`, and `-tlc` decline.
    let con_spec = STAGED_SPEC.replace(
        "====",
        "BadCon == pc[w1] /= \"ready\"\nActCon == shared' >= 0\nSensitiveActProp == [][shared' >= 0]_<<pc, shared>>\nLiveProp == <>(shared = 1)\n====",
    );
    for extra_cfg in ["CONSTRAINT BadCon\n", "ACTION_CONSTRAINT ActCon\n", "PROPERTY SensitiveActProp\n", "PROPERTY LiveProp\n"] {
        let cfg = format!("{STAGED_CFG}{extra_cfg}");
        let dir_c = tlx_testkit::TempDir::with_spec("conf-constrained", &con_spec, &cfg);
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
    let base_mp = tlx_testkit::tlx_default!().check("MultiParam.tla").args(["-interp", "-noautosymmetry"]).dir(&dir_mp).run();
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

const CONSTRAINED_DRAIN_SPEC: &str = r#"---- MODULE ConstrainedDrain ----
EXTENDS Naturals, FiniteSets

CONSTANTS Workers, Items, MaxShared

VARIABLES pc, pending, shared

Limit == MaxShared
MCLimit == MaxShared

Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ pending = [w \in Workers |-> Items]
  /\ shared = 0

Advance(w) ==
  /\ pc[w] = "prep"
  /\ pc' = [pc EXCEPT ![w] = "drain"]
  /\ pending' = [pending EXCEPT ![w] = Items]
  /\ UNCHANGED shared

Drain(w) ==
  /\ pc[w] = "drain"
  /\ pending[w] /= {}
  /\ LET x == CHOOSE y \in pending[w] : TRUE
     IN pending' = [pending EXCEPT ![w] = pending[w] \ {x}]
  /\ UNCHANGED <<pc, shared>>

Commit(w) ==
  /\ pc[w] = "drain"
  /\ pending[w] = {}
  /\ shared < Limit
  /\ shared' = shared + 1
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ UNCHANGED pending

Next ==
  \E w \in Workers : Advance(w) \/ Drain(w) \/ Commit(w)

TypeOK ==
  /\ pc \in [Workers -> {"prep", "drain"}]
  /\ pending \in [Workers -> SUBSET Items]
  /\ shared \in 0..Limit

Safety == shared <= Limit

InitProp == shared = 0

StateCon == shared <= Limit /\ (\A w \in Workers : Cardinality(pending[w]) <= Cardinality(Items))

MonotoneShared == [][shared' >= shared]_shared
====
"#;

const CONSTRAINED_DRAIN_CFG: &str = "CONSTANTS\n  Workers = {w1, w2}\n  Items = {i1, i2}\n  MaxShared = 2\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  Safety\nCONSTRAINT StateCon\nPROPERTIES\n  InitProp\n  MonotoneShared\nCHECK_DEADLOCK FALSE\n";

#[test]
fn constrained_composite_phase_set_measure_certifies_and_matches_across_tiers() {
    let dir = tlx_testkit::TempDir::with_spec("conf-constrained-drain", CONSTRAINED_DRAIN_SPEC, CONSTRAINED_DRAIN_CFG);

    let base =
        tlx_testkit::tlx_default!().check("ConstrainedDrain.tla").args(["-interp", "-workers", "1", "-noautosymmetry"]).dir(&dir).run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (base_gen, base_dist) = extract_counts(&base.stdout);

    let interp_opt = tlx_testkit::tlx_default!()
        .check("ConstrainedDrain.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir.join("proofs-interp"))
        .dir(&dir)
        .run();
    assert_eq!(interp_opt.code, 0, "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("tau-confluence-prioritization"), "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("Advance (x2)"), "expected Tier-0 Advance certified: {}", interp_opt.text());
    assert!(interp_opt.stdout.contains("Drain (x2)"), "expected Tier-1 Drain certified: {}", interp_opt.text());
    let (opt_gen, opt_dist) = extract_counts(&interp_opt.stdout);
    assert!(opt_dist < base_dist, "expected fewer distinct states: {opt_dist} vs {base_dist}");
    assert!(opt_gen < base_gen, "expected fewer generated states: {opt_gen} vs {base_gen}");

    let lean = read_single_lean(&dir.join("proofs-interp"));
    assert!(lean.contains("abbrev TierCount : Nat := 2"), "expected 2-tier composite measure");
    assert!(lean.contains("theorem constrained_certificate :"));
    assert!(lean.contains("theorem constrained_optimization_correct :"));
    assert!(lean.contains("theorem constrained_init_counterexample_lifts"));
    assert!(lean.contains("theorem constrained_step_counterexample_lifts"));
    assert!(lean.contains("theorem admitted_deadlock_preserved"));
    assert!(!lean.contains("sorry"));

    for workers in ["1", "4"] {
        let comp = tlx_testkit::tlx_default!()
            .check("ConstrainedDrain.tla")
            .args(["-compile", "-workers", workers, "-noautosymmetry", "-optimize"])
            .env("TLX_PARANOID", "1")
            .env("TLX_PROOF_DIR", dir.join(format!("proofs-c-{workers}")))
            .dir(&dir)
            .run();
        assert_eq!(comp.code, 0, "workers={workers}: {}", comp.text());
        assert!(comp.stdout.contains("tau-confluence-prioritization"), "workers={workers}: {}", comp.text());
        assert_eq!(extract_counts(&comp.stdout), (opt_gen, opt_dist), "workers={workers}");
    }
}

#[test]
fn constrained_counterexamples_and_admitted_deadlock_replay_cleanly() {
    // 1. Invariant violation under CONSTRAINT + [][A]_sub.
    let bad_inv = CONSTRAINED_DRAIN_SPEC.replace("Safety == shared <= Limit", "Safety == shared < Limit");
    let dir_inv = tlx_testkit::TempDir::with_spec("conf-c-bad-inv", &bad_inv, CONSTRAINED_DRAIN_CFG);
    for tier in ["-interp", "-compile"] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("ConstrainedDrain.tla").args([tier, "-workers", "1", "-noautosymmetry", "-optimize"]).dir(&dir_inv);
        if tier == "-compile" {
            cmd.env("TLX_PARANOID", "1");
        }
        let r = cmd.run();
        assert_eq!(r.code, 12, "tier={tier}: {}", r.text());
        assert!(r.stdout.contains("tau-confluence-prioritization"), "tier={tier}: {}", r.text());
        assert!(r.stdout.contains("Invariant Safety is violated"), "tier={tier}: {}", r.text());
    }

    // 2. Diamond-invariant `[][A]_sub` action-property violation counterexample replay.
    let bad_act =
        CONSTRAINED_DRAIN_SPEC.replace("MonotoneShared == [][shared' >= shared]_shared", "MonotoneShared == [][shared' <= 1]_shared");
    let dir_act = tlx_testkit::TempDir::with_spec("conf-c-bad-act", &bad_act, CONSTRAINED_DRAIN_CFG);
    for tier in ["-interp", "-compile"] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("ConstrainedDrain.tla").args([tier, "-workers", "1", "-noautosymmetry", "-optimize"]).dir(&dir_act);
        if tier == "-compile" {
            cmd.env("TLX_PARANOID", "1");
        }
        let r = cmd.run();
        assert_eq!(r.code, 13, "tier={tier}: {}", r.text());
        assert!(r.stdout.contains("tau-confluence-prioritization"), "tier={tier}: {}", r.text());
        assert!(r.stdout.contains("Action property MonotoneShared is violated"), "tier={tier}: {}", r.text());
    }

    // 3. INIT-scoped PROPERTY violation.
    let bad_init = CONSTRAINED_DRAIN_SPEC.replace("InitProp == shared = 0", "InitProp == shared = 1");
    let dir_init = tlx_testkit::TempDir::with_spec("conf-c-bad-init", &bad_init, CONSTRAINED_DRAIN_CFG);
    let r_init = tlx_testkit::tlx_default!()
        .check("ConstrainedDrain.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .dir(&dir_init)
        .run();
    assert_eq!(r_init.code, 13, "{}", r_init.text());
    assert!(r_init.stdout.contains("tau-confluence-prioritization"), "{}", r_init.text());
    assert!(r_init.stdout.contains("Property InitProp is violated"), "{}", r_init.text());

    // 4. Admitted deadlock preservation under CONSTRAINT + [][A]_sub (`CHECK_DEADLOCK TRUE`).
    let dl_cfg = CONSTRAINED_DRAIN_CFG.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE");
    let dir_dl = tlx_testkit::TempDir::with_spec("conf-c-dl", CONSTRAINED_DRAIN_SPEC, &dl_cfg);
    let base_dl =
        tlx_testkit::tlx_default!().check("ConstrainedDrain.tla").args(["-interp", "-workers", "1", "-noautosymmetry"]).dir(&dir_dl).run();
    assert_eq!(base_dl.code, 11, "{}", base_dl.text());
    for tier in ["-interp", "-compile"] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("ConstrainedDrain.tla").args([tier, "-workers", "1", "-noautosymmetry", "-optimize"]).dir(&dir_dl);
        if tier == "-compile" {
            cmd.env("TLX_PARANOID", "1");
        }
        let r = cmd.run();
        assert_eq!(r.code, 11, "tier={tier}: {}", r.text());
        assert!(r.stdout.contains("tau-confluence-prioritization"), "tier={tier}: {}", r.text());
        assert!(r.stdout.contains("Deadlock reached"), "tier={tier}: {}", r.text());
    }
}

#[test]
fn constrained_syntactic_perturbations_and_cfg_overrides_certify() {
    // 1. Perturbed Drain (`Cardinality(pending[w]) > 0` instead of `pending[w] /= {}`),
    //    `0..1` vs `1..2` worker indices, reordered conjuncts/disjuncts, and `Op <- MCOp` override.
    let perturbed = r#"---- MODULE PerturbedDrain ----
EXTENDS Naturals, FiniteSets

CONSTANTS MaxShared

VARIABLES pc, pending, shared

Workers == 0..1
Items == 1..2
Limit == MaxShared
MCLimit == MaxShared

Init ==
  /\ shared = 0
  /\ pending = [w \in Workers |-> Items]
  /\ pc = [w \in Workers |-> "prep"]

Commit(w) ==
  /\ 0 = Cardinality(pending[w])
  /\ "drain" = pc[w]
  /\ Limit > shared
  /\ UNCHANGED pending
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ shared' = shared + 1

Drain(w) ==
  /\ 0 < Cardinality(pending[w])
  /\ "drain" = pc[w]
  /\ UNCHANGED <<shared, pc>>
  /\ LET x == CHOOSE y \in pending[w] : TRUE
     IN pending' = [pending EXCEPT ![w] = pending[w] \ {x}]

Advance(w) ==
  /\ "prep" = pc[w]
  /\ pending' = [pending EXCEPT ![w] = Items]
  /\ UNCHANGED shared
  /\ pc' = [pc EXCEPT ![w] = "drain"]

Next == \E w \in Workers : Commit(w) \/ Drain(w) \/ Advance(w)

TypeOK ==
  /\ shared \in 0..Limit
  /\ pc \in [Workers -> {"prep", "drain"}]
  /\ pending \in [Workers -> SUBSET Items]

StateCon ==
  /\ (\A w \in Workers : Cardinality(Items) >= Cardinality(pending[w]))
  /\ Limit >= shared

MonotoneShared == [][shared <= shared']_shared
====
"#;
    let cfg = "CONSTANTS\n  MaxShared = 2\n  Limit <- MCLimit\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT StateCon\nPROPERTY MonotoneShared\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("conf-perturbed-drain", perturbed, cfg);
    let r = tlx_testkit::tlx_default!()
        .check("PerturbedDrain.tla")
        .args(["-compile", "-workers", "4", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("tau-confluence-prioritization"), "{}", r.text());
    assert!(r.stdout.contains("Advance (x2)"), "{}", r.text());
    assert!(r.stdout.contains("Drain (x2)"), "{}", r.text());
    let lean = read_single_lean(&dir.join("proofs"));
    assert!(lean.contains("theorem def_subst_constrained_sound"), "expected constrained def-subst lifting theorem");
    assert!(lean.contains("theorem certificate_with_overrides"), "expected override bundle theorem");

    // 2. Composite `(phase, nat_counter)` measure with `SetConst` refill and `NatRange` mutex.
    let nat_comp = r#"---- MODULE CompositeNat ----
EXTENDS Naturals
CONSTANTS Workers
VARIABLES pc, rem, shared
Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ rem = [w \in Workers |-> 2]
  /\ shared = 0
Advance(w) ==
  /\ pc[w] = "prep"
  /\ pc' = [pc EXCEPT ![w] = "work"]
  /\ rem' = [rem EXCEPT ![w] = 2]
  /\ UNCHANGED shared
Step(w) ==
  /\ pc[w] = "work"
  /\ rem[w] > 0
  /\ rem' = [rem EXCEPT ![w] = rem[w] - 1]
  /\ UNCHANGED <<pc, shared>>
Commit(w) ==
  /\ pc[w] = "work"
  /\ rem[w] = 0
  /\ shared < 2
  /\ shared' = shared + 1
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ UNCHANGED rem
Next == \E w \in Workers : Advance(w) \/ Step(w) \/ Commit(w)
Inv == shared <= 2
StateCon == shared <= 2 /\ (\A w \in Workers : rem[w] <= 2)
Monotone == [][shared' >= shared]_shared
====
"#;
    let nat_cfg =
        "CONSTANTS Workers = {w1, w2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT StateCon\nPROPERTY Monotone\nCHECK_DEADLOCK FALSE\n";
    let dir_nat = tlx_testkit::TempDir::with_spec("conf-comp-nat", nat_comp, nat_cfg);
    let base_nat =
        tlx_testkit::tlx_default!().check("CompositeNat.tla").args(["-interp", "-workers", "1", "-noautosymmetry"]).dir(&dir_nat).run();
    let opt_nat = tlx_testkit::tlx_default!()
        .check("CompositeNat.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", dir_nat.join("proofs"))
        .dir(&dir_nat)
        .run();
    assert_eq!(opt_nat.code, 0, "{}", opt_nat.text());
    assert!(opt_nat.stdout.contains("Advance (x2)"), "{}", opt_nat.text());
    assert!(opt_nat.stdout.contains("Step (x2)"), "{}", opt_nat.text());
    assert!(extract_counts(&opt_nat.stdout).1 < extract_counts(&base_nat.stdout).1);
    let lean_nat = read_single_lean(&dir_nat.join("proofs"));
    assert!(lean_nat.contains(".setConst 2"));
    assert!(lean_nat.contains("abbrev TierCount : Nat := 2"));
}

#[test]
fn constrained_fail_closed_on_constraint_dropping_tau_and_sensitive_action_props() {
    // 1. Constraint-dropping tau refill: `Cardinality(pending[w]) <= 1` rejects `Advance(w)`
    //    which refills `pending[w] = Items` (`|Items| = 2`), and lower-bound constraint
    //    `Cardinality(pending[w]) >= 1` rejects `Drain(w)` (which shrinks `pending[w]`).
    let drop_refill = CONSTRAINED_DRAIN_SPEC.replace(
        "StateCon == shared <= Limit /\\ (\\A w \\in Workers : Cardinality(pending[w]) <= Cardinality(Items))",
        "StateCon == shared <= Limit /\\ (\\A w \\in Workers : Cardinality(pending[w]) <= 1)",
    );
    let dir1 = tlx_testkit::TempDir::with_spec("conf-drop-refill", &drop_refill, CONSTRAINED_DRAIN_CFG);
    let r1 = tlx_testkit::tlx_default!()
        .check("ConstrainedDrain.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .dir(&dir1)
        .run();
    assert_eq!(r1.code, 0, "{}", r1.text());
    assert!(!r1.stdout.contains("Advance"), "Advance drops Cardinality(pending[w]) <= 1 and must NOT certify: {}", r1.text());

    let lower_bound = CONSTRAINED_DRAIN_SPEC.replace(
        "StateCon == shared <= Limit /\\ (\\A w \\in Workers : Cardinality(pending[w]) <= Cardinality(Items))",
        "StateCon == shared <= Limit /\\ (\\A w \\in Workers : Cardinality(pending[w]) >= 1)",
    );
    let dir2 = tlx_testkit::TempDir::with_spec("conf-lower-bound", &lower_bound, CONSTRAINED_DRAIN_CFG);
    let r2 = tlx_testkit::tlx_default!()
        .check("ConstrainedDrain.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .dir(&dir2)
        .run();
    assert_eq!(r2.code, 0, "{}", r2.text());
    assert!(!r2.stdout.contains("Drain"), "Drain drops Cardinality(pending[w]) >= 1 and must NOT certify: {}", r2.text());

    // 2. Diamond-sensitive `[][A]_sub` whose `A` references `pending` (even with
    //    `sub = shared` untouched by tau) rejects `Drain` and `Advance`.
    let sensitive_a = CONSTRAINED_DRAIN_SPEC.replace(
        "MonotoneShared == [][shared' >= shared]_shared",
        "MonotoneShared == [][shared' >= shared /\\ (\\A w \\in Workers : pending[w] = pending'[w] \\/ shared' > shared)]_shared",
    );
    let dir3 = tlx_testkit::TempDir::with_spec("conf-sens-a", &sensitive_a, CONSTRAINED_DRAIN_CFG);
    let r3 = tlx_testkit::tlx_default!()
        .check("ConstrainedDrain.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .dir(&dir3)
        .run();
    assert_eq!(r3.code, 0, "{}", r3.text());
    assert!(!r3.stdout.contains("tau-confluence-prioritization"), "{}", r3.text());

    // 3. Non-total CONSTRAINT (`1 \div 0`) fails closed via `sym_totality`.
    let bad_total = CONSTRAINED_DRAIN_SPEC.replace(
        "StateCon == shared <= Limit /\\ (\\A w \\in Workers : Cardinality(pending[w]) <= Cardinality(Items))",
        "StateCon == shared <= Limit /\\ (shared = 99 => 1 \\div 0 = 0)",
    );
    let dir4 = tlx_testkit::TempDir::with_spec("conf-nontotal-con", &bad_total, CONSTRAINED_DRAIN_CFG);
    let r4 = tlx_testkit::tlx_default!()
        .check("ConstrainedDrain.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .dir(&dir4)
        .run();
    assert_eq!(r4.code, 0, "{}", r4.text());
    assert!(!r4.stdout.contains("tau-confluence-prioritization"), "{}", r4.text());
}

fn witness_sem_lean(tau_set_elem: &str) -> String {
    format!(
        "private def witnessSem : Semantics Nat Unit where\n\
         \x20 defaultVal := 0\n\
         \x20 initial _ := True\n\
         \x20 tauGuard _ _ _ _ _ := True\n\
         \x20 tauCond _ _ _ _ _ _ := True\n\
         \x20 tauData _ _ _ _ _ _ := 0\n\
         \x20 tauNatOther _ _ _ _ _ _ := 0\n\
         \x20 tauSetElem _ _ _ _ _ _ := {tau_set_elem}\n\
         \x20 tauSetConst _ _ _ _ _ _ _ _ := 0\n\
         \x20 tauSetOther _ _ _ _ _ _ := FinSet.empty\n\
         \x20 actGuard _ _ _ _ _ _ := False\n\
         \x20 actPhase _ _ _ _ _ _ _ := defaultPhase\n\
         \x20 actData _ _ _ _ _ _ _ := 0\n\
         \x20 actNat _ _ _ _ _ _ _ := 0\n\
         \x20 actSet _ _ _ _ _ _ _ := FinSet.empty\n\
         \x20 observe _ := True\n\
         \x20 initObserve _ := True\n\
         \x20 constraintPred _ := True\n\
         \x20 actionObserve _ _ _ := True\n\
         \x20 actionSub _ _ := 0\n"
    )
}

#[test]
fn multi_tier_nat_inc_keeps_first_runtime_edge_representable() {
    // Regression: Tier-0 `Load(w)` advances `pc[w]` and increments `n[w]` under `n[w] < 4`
    // starting from `n[w] = 2`, while Tier-1 `Step(w)` sets `natMeasureKind` to `.toBound 2`
    // (because `Drop(w)` writes `n'[w] = 0` at Tier 0). `tauNatGuard` must be scoped to
    // `natTier k = tauStrictTier t` so the initial `Load` edge (`2 -> 3`) stays enabled in
    // the emitted Lean `SlotModel`.
    let spec = r#"---- MODULE MultiNat ----
EXTENDS Naturals
CONSTANTS Workers
VARIABLES pc, n, shared
Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ n = [w \in Workers |-> 2]
  /\ shared = 0
Load(w) ==
  /\ pc[w] = "prep"
  /\ n[w] < 4
  /\ pc' = [pc EXCEPT ![w] = "work"]
  /\ n' = [n EXCEPT ![w] = n[w] + 1]
  /\ UNCHANGED shared
Drop(w) ==
  /\ pc[w] = "reset"
  /\ n[w] >= 2
  /\ pc' = [pc EXCEPT ![w] = "work"]
  /\ n' = [n EXCEPT ![w] = 0]
  /\ UNCHANGED shared
Step(w) ==
  /\ pc[w] = "work"
  /\ n[w] < 2
  /\ n' = [n EXCEPT ![w] = n[w] + 1]
  /\ UNCHANGED <<pc, shared>>
Commit(w) ==
  /\ pc[w] = "work"
  /\ n[w] >= 2
  /\ shared < 2
  /\ shared' = shared + 1
  /\ pc' = [pc EXCEPT ![w] = "reset"]
  /\ UNCHANGED n
Next == \E w \in Workers : Load(w) \/ Drop(w) \/ Step(w) \/ Commit(w)
Inv == shared <= 2
====
"#;
    let cfg = "CONSTANTS Workers = {w1, w2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("conf-multi-nat", spec, cfg);

    let base = tlx_testkit::tlx_default!().check("MultiNat.tla").args(["-interp", "-workers", "1", "-noautosymmetry"]).dir(&dir).run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (_, base_dist) = extract_counts(&base.stdout);

    let interp_opt = tlx_testkit::tlx_default!()
        .check("MultiNat.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir.join("proofs-i"))
        .dir(&dir)
        .run();
    assert_eq!(interp_opt.code, 0, "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("Load (x2)"), "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("Step (x2)"), "{}", interp_opt.text());
    let opt_counts = extract_counts(&interp_opt.stdout);
    assert!(opt_counts.1 < base_dist, "expected reduction: {} vs {base_dist}", opt_counts.1);

    let comp_opt = tlx_testkit::tlx_default!()
        .check("MultiNat.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .dir(&dir)
        .run();
    assert_eq!(comp_opt.code, 0, "{}", comp_opt.text());
    assert_eq!(extract_counts(&comp_opt.stdout), opt_counts);

    let lean = read_single_lean(&dir.join("proofs-i"));
    assert!(lean.contains("abbrev TierCount : Nat := 2"), "expected 2-tier measure:\n{lean}");
    assert!(lean.contains(".toBound 2"), "expected Tier-1 .toBound 2:\n{lean}");
    assert!(lean.contains(".inc 1"), "expected Load/Step .inc 1:\n{lean}");

    // Verify in Lean that the initial runtime edge (`n = 2 -> 3` via tau 0 = `Load(w1)`)
    // is enabled and representable by the emitted `GeneratedConfluence.model`.
    let witness = format!(
        "{lean}\nnamespace MultiNatWitness\nopen TlxOptimization ConfluenceRule GeneratedConfluence\n\n{}\n{}",
        witness_sem_lean("0"),
        r#"private def initState : State Nat PCount PhaseCount DCount NCount SCount :=
  (fun _ => ⟨0, by decide⟩, fun _ => 0, fun k => if k.val < 2 then 2 else 0, fun _ => FinSet.empty)

theorem first_runtime_edge_representable :
    ∃ u, (model witnessSem).tauPrio initState u ∧ u.2.2.1 ⟨0, by decide⟩ = 3 := by
  refine ⟨(model witnessSem).tauApply ⟨0, by decide⟩ initState, ⟨⟨0, by decide⟩, ⟨?_, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · intro i ph h
      match i with
      | ⟨0, _⟩ => exact Option.some.inj h
      | ⟨1, _⟩ => cases h
    · intro k
      match k with
      | ⟨0, _⟩ => change 0 ≤ 2 ∧ 2 < 4; decide
      | ⟨1, _⟩ => exact ⟨Nat.zero_le _, trivial⟩
      | ⟨2, _⟩ => exact ⟨Nat.zero_le _, trivial⟩
    · intro c; exact c.elim0
    · intro k htier
      match k with
      | ⟨0, _⟩ => cases htier
      | ⟨1, _⟩ => cases htier
      | ⟨2, _⟩ => trivial
    · intro c; exact c.elim0
  · intro t' hlt; exact False.elim (Nat.not_lt_zero t'.val hlt)
  · rfl

#print axioms first_runtime_edge_representable
end MultiNatWitness
"#
    );
    tlx_testkit::lean::verify_standalone_if_available("multi-nat-edge", &witness, &["first_runtime_edge_representable"]);
}

#[test]
fn multi_tier_set_insert_keeps_first_runtime_edge_representable() {
    // Regression: mirror of `multi_tier_nat_inc_keeps_first_runtime_edge_representable`
    // for bounded finite-set insertion (`tauSetGuard`). Tier-0 `Load(w)` inserts into
    // `s[w]` of cardinality 2 under `Cardinality(s[w]) < 4`, while Tier-1 `Fill(w)` sets
    // `setMeasureKind` to `.toBound 2` (deferred to Tier 1 by `Drop(w)` writing `{i1}`).
    let spec = r#"---- MODULE MultiSet ----
EXTENDS Naturals, FiniteSets
CONSTANTS Workers, Items
VARIABLES pc, s, shared
Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ s = [w \in Workers |-> {1, 2}]
  /\ shared = 0
Load(w) ==
  /\ pc[w] = "prep"
  /\ 3 \notin s[w]
  /\ Cardinality(s[w]) < 4
  /\ pc' = [pc EXCEPT ![w] = "work"]
  /\ s' = [s EXCEPT ![w] = s[w] \cup {3}]
  /\ UNCHANGED shared
Drop(w) ==
  /\ pc[w] = "reset"
  /\ Cardinality(s[w]) >= 2
  /\ pc' = [pc EXCEPT ![w] = "work"]
  /\ s' = [s EXCEPT ![w] = {1}]
  /\ UNCHANGED shared
Fill(w) ==
  /\ pc[w] = "work"
  /\ 2 \notin s[w]
  /\ Cardinality(s[w]) < 2
  /\ s' = [s EXCEPT ![w] = s[w] \cup {2}]
  /\ UNCHANGED <<pc, shared>>
Commit(w) ==
  /\ pc[w] = "work"
  /\ Cardinality(s[w]) >= 2
  /\ shared < 2
  /\ shared' = shared + 1
  /\ pc' = [pc EXCEPT ![w] = "reset"]
  /\ UNCHANGED s
Next == \E w \in Workers : Load(w) \/ Drop(w) \/ Fill(w) \/ Commit(w)
Inv == shared <= 2
====
"#;
    let cfg = "CONSTANTS\n  Workers = {w1, w2}\n  Items = {1, 2, 3, 4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("conf-multi-set", spec, cfg);

    let base = tlx_testkit::tlx_default!().check("MultiSet.tla").args(["-interp", "-workers", "1", "-noautosymmetry"]).dir(&dir).run();
    assert_eq!(base.code, 0, "{}", base.text());
    let (_, base_dist) = extract_counts(&base.stdout);

    let interp_opt = tlx_testkit::tlx_default!()
        .check("MultiSet.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PROOF_DIR", dir.join("proofs-i"))
        .dir(&dir)
        .run();
    assert_eq!(interp_opt.code, 0, "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("Load (x2)"), "{}", interp_opt.text());
    assert!(interp_opt.stdout.contains("Fill (x2)"), "{}", interp_opt.text());
    let opt_counts = extract_counts(&interp_opt.stdout);
    assert!(opt_counts.1 < base_dist, "expected reduction: {} vs {base_dist}", opt_counts.1);

    let comp_opt = tlx_testkit::tlx_default!()
        .check("MultiSet.tla")
        .args(["-compile", "-workers", "1", "-noautosymmetry", "-optimize"])
        .env("TLX_PARANOID", "1")
        .dir(&dir)
        .run();
    assert_eq!(comp_opt.code, 0, "{}", comp_opt.text());
    assert_eq!(extract_counts(&comp_opt.stdout), opt_counts);

    let lean = read_single_lean(&dir.join("proofs-i"));
    assert!(lean.contains("abbrev TierCount : Nat := 2"), "expected 2-tier measure:\n{lean}");
    assert!(lean.contains(".toBound 2"), "expected Tier-1 .toBound 2:\n{lean}");
    assert!(lean.contains(".insert"), "expected Load/Fill .insert:\n{lean}");

    // Verify in Lean that the initial runtime edge (`|s| = 2 -> 3` via tau 0 = `Load(w1)`)
    // is enabled and representable by the emitted `GeneratedConfluence.model`.
    let witness = format!(
        "{lean}\nnamespace MultiSetWitness\nopen TlxOptimization ConfluenceRule GeneratedConfluence\n\n{}\n{}",
        witness_sem_lean("3"),
        r#"private def initSet : FinSet Nat := FinSet.ofList [1, 2]
private def initState : State Nat PCount PhaseCount DCount NCount SCount :=
  (fun _ => ⟨0, by decide⟩, fun _ => 0, fun _ => 0, fun _ => initSet)

private theorem card_initSet : FinSet.card initSet = 2 := by
  have h1 : (1 : Nat) ∉ FinSet.insert 2 (FinSet.empty : FinSet Nat) := by change (1 : Nat) ∉ ([2] : List Nat); decide
  have h2 : (2 : Nat) ∉ (FinSet.empty : FinSet Nat) := by change (2 : Nat) ∉ ([] : List Nat); decide
  have hs1 : FinSet.card (FinSet.insert 2 (FinSet.empty : FinSet Nat)) = 1 := by
    rw [FinSet.card_insert_eq h2, FinSet.card_empty]
  have hs2 : FinSet.card (FinSet.insert 1 (FinSet.insert 2 (FinSet.empty : FinSet Nat))) = 2 := by
    rw [FinSet.card_insert_eq h1, hs1]
  exact hs2

theorem first_runtime_edge_representable :
    ∃ u, (model witnessSem).tauPrio initState u ∧ FinSet.card (u.2.2.2 ⟨0, by decide⟩) = 3 := by
  refine ⟨(model witnessSem).tauApply ⟨0, by decide⟩ initState, ⟨⟨0, by decide⟩, ⟨?_, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
    · intro i ph h
      match i with
      | ⟨0, _⟩ => exact Option.some.inj h
      | ⟨1, _⟩ => cases h
    · intro k
      match k with
      | ⟨0, _⟩ => exact ⟨Nat.zero_le _, trivial⟩
    · intro c
      match c with
      | ⟨0, _⟩ =>
        change 0 ≤ FinSet.card initSet ∧ FinSet.card initSet < 4
        rw [card_initSet]
        decide
      | ⟨1, _⟩ => exact ⟨Nat.zero_le _, trivial⟩
    · intro k _; trivial
    · intro c htier
      match c with
      | ⟨0, _⟩ => cases htier
      | ⟨1, _⟩ => cases htier
  · intro t' hlt; exact False.elim (Nat.not_lt_zero t'.val hlt)
  · have h3 : (3 : Nat) ∉ initSet := by change (3 : Nat) ∉ ([1, 2] : List Nat); decide
    change FinSet.card (FinSet.insert 3 initSet) = 3
    rw [FinSet.card_insert_eq h3, card_initSet]

#print axioms first_runtime_edge_representable
end MultiSetWitness
"#
    );
    tlx_testkit::lean::verify_standalone_if_available("multi-set-edge", &witness, &["first_runtime_edge_representable"]);
}

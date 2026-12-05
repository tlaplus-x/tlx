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

    // 4. Constrained specs (`CONSTRAINT`, `ACTION_CONSTRAINT`, `[][A]_sub`), temporal `PROPERTY`, and `-tlc` decline.
    let con_spec = STAGED_SPEC.replace(
        "====",
        "StateCon == shared <= 2\nActCon == shared' >= 0\nActProp == [][shared' >= 0]_<<pc, shared>>\nLiveProp == <>(shared = 1)\n====",
    );
    for extra_cfg in ["CONSTRAINT StateCon\n", "ACTION_CONSTRAINT ActCon\n", "PROPERTY ActProp\n", "PROPERTY LiveProp\n"] {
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

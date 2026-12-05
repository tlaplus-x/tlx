//! Default-mode Class-A Lean-certified state projections and tau-confluence
//! prioritization: automatic activation, Lean + `#print axioms` verification,
//! composition with `autosym`, `-noproject` / `-tlc` escape hatches, 32-bit
//! overflow preservation, `-optimize`-only gating, symmetry non-displacement,
//! and syntactic-perturbation invariance.

use std::path::Path;
use std::time::Duration;

fn read_single_lean(proof_dir: &Path) -> String {
    let entries: Vec<_> = std::fs::read_dir(proof_dir)
        .expect("read proof_dir")
        .map(|e| e.unwrap().path().join("Optimization.lean"))
        .filter(|p| p.is_file())
        .collect();
    assert_eq!(entries.len(), 1, "expected 1 Optimization.lean in {}, found {entries:?}", proof_dir.display());
    std::fs::read_to_string(&entries[0]).expect("read Optimization.lean")
}

fn parse_distinct(stdout: &str) -> u64 {
    for line in stdout.lines() {
        if let Some(idx) = line.find(" distinct states found") {
            let prefix = line[..idx].trim_end();
            if let Some(num) = prefix.rsplit(|c: char| !c.is_ascii_digit()).next() {
                if let Ok(v) = num.parse::<u64>() {
                    return v;
                }
            }
        }
    }
    panic!("missing distinct state count in:\n{stdout}");
}

#[test]
fn default_mode_unobserved_projection_composes_and_honors_escape_hatches() {
    let unobserved_spec = r#"---- MODULE DefUnobserved ----
EXTENDS Naturals
CONSTANT Actors
VARIABLES pc, ghost
Init == pc = [a \in Actors |-> 0] /\ ghost = "init"
Step(a) == pc[a] < 2 /\ pc' = [pc EXCEPT ![a] = @ + 1] /\ ghost' = "step"
Idle == UNCHANGED pc /\ ghost' = "idle"
Next == (\E a \in Actors : Step(a)) \/ Idle
Inv == \A a \in Actors : pc[a] \in 0..2
====
"#;
    let unobserved_cfg = "CONSTANT Actors = {a1, a2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_u = tlx_testkit::TempDir::with_spec("def-unobserved", unobserved_spec, unobserved_cfg);
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir_u.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("DefUnobserved.tla")
            .args(*args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir_u)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "unobserved/{tier}: {}", run.text());
        assert!(run.stdout.contains("Optimizations: unobserved-state-projection (ghost;"), "unobserved/{tier}: {}", run.text());
        assert!(run.stdout.contains("composed with symmetry Permutations(Actors)"), "unobserved/{tier}: {}", run.text());
        assert_eq!(parse_distinct(&run.stdout), 6, "unobserved/{tier}: {}", run.text());
        if idx == 0 {
            let lean = read_single_lean(&proof_dir);
            tlx_testkit::lean::verify_standalone_if_available(
                "default-unobserved-composed",
                &lean,
                &["erasure_certificate", "certificate", "optimization_correct", "counterexample_lifts", "deadlock_preserved"],
            );
        }
    }
    // `-noproject` keeps automatic symmetry active while disabling automatic projection.
    let noproj_u = tlx_testkit::tlx_default!()
        .check("DefUnobserved.tla")
        .args(["-interp", "-workers", "1", "-noproject"])
        .dir(&dir_u)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(noproj_u.code, 0, "noproject: {}", noproj_u.text());
    assert!(!noproj_u.stdout.contains("unobserved-state-projection"), "noproject: {}", noproj_u.text());
    assert!(noproj_u.stdout.contains("Optimizations: symmetry Permutations(Actors)"), "noproject: {}", noproj_u.text());
    assert!(parse_distinct(&noproj_u.stdout) > 6, "noproject: {}", noproj_u.text());

    // `-tlc` disables both projection and automatic symmetry.
    let tlc_u = tlx_testkit::tlx_default!()
        .check("DefUnobserved.tla")
        .args(["-interp", "-workers", "1", "-tlc"])
        .dir(&dir_u)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc_u.code, 0, "tlc: {}", tlc_u.text());
    assert!(!tlc_u.stdout.contains("Optimizations:"), "tlc: {}", tlc_u.text());
    assert!(parse_distinct(&tlc_u.stdout) > parse_distinct(&noproj_u.stdout), "tlc: {}", tlc_u.text());
}

#[test]
fn default_mode_phase_field_projection_composes_with_symmetry_and_verifies_lean() {
    let phase_spec = r#"---- MODULE DefPhaseSym ----
EXTENDS Integers
CONSTANT Actors
VARIABLES pc, buf, done
Init == pc = [a \in Actors |-> "idle"] /\ buf = [a \in Actors |-> 0] /\ done = FALSE
Start(a) == \E v \in {0, 1, 2} :
              /\ pc[a] = "idle"
              /\ pc' = [pc EXCEPT ![a] = "busy"]
              /\ buf' = [buf EXCEPT ![a] = v]
              /\ UNCHANGED done
Finish(a) == /\ pc[a] = "busy"
             /\ buf[a] >= 0
             /\ pc' = [pc EXCEPT ![a] = "idle"]
             /\ done' = (done \/ buf[a] = 2)
             /\ UNCHANGED buf
Next == \E a \in Actors : Start(a) \/ Finish(a)
Inv == /\ pc \in [Actors -> {"idle", "busy"}]
       /\ done \in BOOLEAN
       /\ \A a \in Actors : pc[a] = "busy" => buf[a] \in {0, 1, 2}
====
"#;
    let phase_cfg = "CONSTANT Actors = {a1, a2, a3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_p = tlx_testkit::TempDir::with_spec("def-phase-sym", phase_spec, phase_cfg);
    let sym_only_p = tlx_testkit::tlx_default!()
        .check("DefPhaseSym.tla")
        .args(["-interp", "-workers", "1", "-noproject"])
        .dir(&dir_p)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(sym_only_p.code, 0, "phase sym-only: {}", sym_only_p.text());
    assert!(sym_only_p.stdout.contains("Optimizations: symmetry Permutations(Actors)"), "phase sym-only: {}", sym_only_p.text());
    let sym_only_distinct = parse_distinct(&sym_only_p.stdout);

    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir_p.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("DefPhaseSym.tla")
            .args(*args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir_p)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "phase/{tier}: {}", run.text());
        assert!(run.stdout.contains("Optimizations: phase-field-projection (buf[*]"), "phase/{tier}: {}", run.text());
        assert!(run.stdout.contains("composed with symmetry Permutations(Actors)"), "phase/{tier}: {}", run.text());
        assert!(parse_distinct(&run.stdout) < sym_only_distinct, "phase/{tier}: {}", run.text());
        if idx == 0 {
            let lean = read_single_lean(&proof_dir);
            tlx_testkit::lean::verify_standalone_if_available(
                "default-phase-sym",
                &lean,
                &["field_certificate", "symmetry_certificate", "certificate", "optimization_correct", "counterexample_lifts"],
            );
        }
    }
}

#[test]
fn default_mode_bounded_threshold_and_tau_confluence_activate_and_verify_lean() {
    // 1. `i32`-bounded `threshold-counter-projection` (`!mathematical_counter_arithmetic`).
    let thresh_spec = r#"---- MODULE DefThresh ----
EXTENDS Naturals
VARIABLES phase, count
Init == phase = "idle" /\ count = 0
Step == /\ phase = "idle" /\ count < 4 /\ count' = count + 1 /\ phase' = "idle"
Jump == /\ phase = "idle" /\ count < 4 /\ count' = count + 5 /\ phase' = IF count >= 2 THEN "ready" ELSE "idle"
Reset == /\ (phase = "ready" \/ count >= 4) /\ phase' = "idle" /\ count' = 0
Next == Step \/ Jump \/ Reset
Inv == phase \in {"idle", "ready"} /\ count \in Nat /\ ((phase = "ready") => (count >= 4))
====
"#;
    let thresh_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_t = tlx_testkit::TempDir::with_spec("def-thresh", thresh_spec, thresh_cfg);
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir_t.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("DefThresh.tla")
            .args(*args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir_t)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "thresh/{tier}: {}", run.text());
        assert!(run.stdout.contains("Optimizations: threshold-counter-projection"), "thresh/{tier}: {}", run.text());
        assert!(!run.stdout.contains("mathematical counter arithmetic"), "thresh/{tier}: {}", run.text());
        assert_eq!(parse_distinct(&run.stdout), 6, "thresh/{tier}: {}", run.text());
        if idx == 0 {
            let lean = read_single_lean(&proof_dir);
            assert!(lean.contains("Checked machine arithmetic."));
            tlx_testkit::lean::verify_standalone_if_available(
                "default-threshold",
                &lean,
                &["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"],
            );
        }
    }

    // 2. `tau-confluence-prioritization`.
    let conf_spec = r#"---- MODULE DefConfluence ----
EXTENDS Naturals
CONSTANTS Workers
VARIABLES pc, shared
Init == pc = [w \in Workers |-> "prep"] /\ shared = 0
Prep(w) == pc[w] = "prep" /\ pc' = [pc EXCEPT ![w] = "ready"] /\ UNCHANGED shared
Commit(w) == pc[w] = "ready" /\ shared' = (shared + 1) % 3 /\ pc' = [pc EXCEPT ![w] = "prep"]
Next == \E w \in Workers : Prep(w) \/ Commit(w)
Inv == pc \in [Workers -> {"prep", "ready"}] /\ shared \in 0..2
====
"#;
    let conf_cfg = "CONSTANT Workers = {w1, w2, w3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_c = tlx_testkit::TempDir::with_spec("def-confluence", conf_spec, conf_cfg);
    let tlc_c = tlx_testkit::tlx_default!()
        .check("DefConfluence.tla")
        .args(["-interp", "-workers", "1", "-tlc"])
        .dir(&dir_c)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc_c.code, 0, "conf tlc: {}", tlc_c.text());
    let tlc_c_distinct = parse_distinct(&tlc_c.stdout);

    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir_c.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("DefConfluence.tla")
            .args(*args)
            .args(["-workers", "1", "-noautosymmetry"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir_c)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "conf/{tier}: {}", run.text());
        assert!(run.stdout.contains("Optimizations: tau-confluence-prioritization"), "conf/{tier}: {}", run.text());
        assert!(parse_distinct(&run.stdout) < tlc_c_distinct, "conf/{tier}: {}", run.text());
        if idx == 0 {
            let lean = read_single_lean(&proof_dir);
            tlx_testkit::lean::verify_standalone_if_available(
                "default-confluence",
                &lean,
                &["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"],
            );
        }
    }
}

#[test]
fn default_mode_preserves_32bit_overflow_while_optimize_applies_math_counter() {
    // Counter can reach `c = 2` (saturating class `cap = 2`) and also `c = 2147483647`,
    // where the increment branch (`c' = c + 1 /\ c < 2`) evaluates `2147483647 + 1` before
    // the guard and triggers a 32-bit `Overflow` error in unreduced checking.
    // In default mode (Tier-1 contract, `docs/compat.md` §0), `threshold-counter-projection`
    // (`mathematical_counter_arithmetic == true`) MUST be rejected so the exact `Overflow`
    // verdict is reported. Under explicit `-optimize`, mathematical-integer counter saturation
    // merges `c = 2147483647` into the already-visited saturated class `c = 2` and exits 0.
    let spec = r#"---- MODULE OverflowCounter ----
EXTENDS Naturals
VARIABLE c
Init == c = 0
Next == \/ (c' = c + 1 /\ c < 2)
        \/ c' = 2
        \/ c' = 2147483647
Inv == c \in Nat
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("def-overflow-counter", spec, cfg);

    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let def = tlx_testkit::tlx_default!()
            .check("OverflowCounter.tla")
            .args(args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_ne!(def.code, 0, "default/{tier} must preserve 32-bit overflow error:\n{}", def.text());
        assert!(def.stdout.contains("Overflow"), "default/{tier} must report Overflow:\n{}", def.text());
        assert!(
            !def.stdout.contains("threshold-counter-projection"),
            "default/{tier} must reject mathematical threshold-counter-projection:\n{}",
            def.text()
        );

        let opt = tlx_testkit::tlx_default!()
            .check("OverflowCounter.tla")
            .args(args)
            .args(["-workers", "1", "-optimize"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(opt.code, 0, "optimize/{tier}: {}", opt.text());
        assert!(opt.stdout.contains("threshold-counter-projection"), "optimize/{tier}: {}", opt.text());
        assert!(opt.stdout.contains("mathematical counter arithmetic"), "optimize/{tier}: {}", opt.text());
    }
}

#[test]
fn default_mode_keeps_optimize_only_projections_disabled() {
    // Finite `sequence-length-projection` model: activates under `-optimize`, stays off in
    // default mode (unbounded `relative-age`, `history-summary`, and `ordered-allocation`
    // gating are verified directly in `tlx-eval::autosym_probes`).
    let seq_tla = r#"---- MODULE SeqLen ----
EXTENDS Naturals, Sequences
VARIABLE log
Init == log = <<>>
Grow == /\ Len(log) < 3
        /\ \E v \in {0, 1} : log' = Append(log, v)
Reset == /\ Len(log) = 3
         /\ log' = <<>>
Next == Grow \/ Reset
Inv == log \in Seq({0, 1})
====
"#;
    let seq_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("def-opt-only-seq", seq_tla, seq_cfg);

    let opt = tlx_testkit::tlx_default!()
        .check("SeqLen.tla")
        .args(["-interp", "-workers", "1", "-optimize", "-noautosymmetry"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(opt.code, 0, "opt/seq: {}", opt.text());
    assert!(opt.stdout.contains("sequence-length-projection"), "opt/seq:\n{}", opt.text());

    let def = tlx_testkit::tlx_default!()
        .check("SeqLen.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(def.code, 0, "def/seq: {}", def.text());
    assert!(!def.stdout.contains("sequence-length-projection"), "def/seq:\n{}", def.text());
}

#[test]
fn default_mode_symmetry_non_displacement_and_zero_gain_phase_decline() {
    // 1. Symmetry non-displacement in default mode: uncomposable `phase-field-projection`
    //    loses the bounded probe to `Permutations(Actors)` (`ChooseSymCertificate`), so
    //    default mode keeps the stronger symmetry group.
    let uncomposable_field = r#"---- MODULE DefRaceSym ----
EXTENDS Integers
CONSTANT Actors
VARIABLES pc, buf, picked
Init == /\ pc = [a \in Actors |-> "idle"]
        /\ buf = [a \in Actors |-> 0]
        /\ picked = [a \in Actors |-> FALSE]
Start(a) == \E v \in {0, 1} :
              /\ pc[a] = "idle"
              /\ (CHOOSE x \in Actors : x = a) = a
              /\ pc' = [pc EXCEPT ![a] = "busy"]
              /\ buf' = [buf EXCEPT ![a] = v]
              /\ picked' = [k \in Actors |-> k = a]
Finish(a) == /\ pc[a] = "busy"
             /\ buf[a] >= 0
             /\ pc' = [pc EXCEPT ![a] = "idle"]
             /\ UNCHANGED <<buf, picked>>
Next == \E a \in Actors : Start(a) \/ Finish(a)
Inv == /\ pc \in [Actors -> {"idle", "busy"}]
       /\ picked \in [Actors -> BOOLEAN]
       /\ \A a \in Actors : pc[a] = "busy" => buf[a] \in {0, 1}
====
"#;
    let race_cfg = "CONSTANT Actors = {a1, a2, a3, a4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_r = tlx_testkit::TempDir::with_spec("def-race-sym", uncomposable_field, race_cfg);
    let sym_only = tlx_testkit::tlx_default!()
        .check("DefRaceSym.tla")
        .args(["-interp", "-workers", "1", "-noproject"])
        .dir(&dir_r)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(sym_only.code, 0, "sym-only: {}", sym_only.text());
    assert!(sym_only.stdout.contains("Optimizations: symmetry Permutations(Actors)"), "sym-only: {}", sym_only.text());
    let sym_distinct = parse_distinct(&sym_only.stdout);

    let def_race = tlx_testkit::tlx_default!()
        .check("DefRaceSym.tla")
        .args(["-interp", "-workers", "1"])
        .dir(&dir_r)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(def_race.code, 0, "def-race: {}", def_race.text());
    assert!(def_race.stdout.contains("Optimizations: symmetry Permutations(Actors)"), "def-race: {}", def_race.text());
    assert!(!def_race.stdout.contains("phase-field-projection"), "def-race: {}", def_race.text());
    assert_eq!(parse_distinct(&def_race.stdout), sym_distinct);

    // 2. Certified but non-merging `phase-field-projection` must be declined in default mode
    //    (zero-gain VIEW not installed), while `-optimize` still certifies it.
    let no_merge_phase = r#"---- MODULE NoMergePhase ----
EXTENDS Integers
VARIABLES pc, buf
Init == pc = "idle" /\ buf = 0
Start == \E v \in {0, 1} : pc = "idle" /\ pc' = "busy" /\ buf' = v
Finish == pc = "busy" /\ buf = 0 /\ pc' = "idle" /\ UNCHANGED buf
Next == Start \/ Finish
Inv == pc \in {"idle", "busy"} /\ buf \in {0, 1}
====
"#;
    let nm_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_nm = tlx_testkit::TempDir::with_spec("def-no-merge-phase", no_merge_phase, nm_cfg);
    let nm_opt = tlx_testkit::tlx_default!()
        .check("NoMergePhase.tla")
        .args(["-interp", "-workers", "1", "-optimize", "-noautosymmetry"])
        .dir(&dir_nm)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(nm_opt.code, 0, "no-merge opt: {}", nm_opt.text());
    assert!(nm_opt.stdout.contains("phase-field-projection"), "no-merge opt: {}", nm_opt.text());
    let nm = tlx_testkit::tlx_default!()
        .check("NoMergePhase.tla")
        .args(["-interp", "-workers", "1", "-noautosymmetry"])
        .dir(&dir_nm)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(nm.code, 0, "no-merge: {}", nm.text());
    assert!(!nm.stdout.contains("phase-field-projection"), "no-merge: {}", nm.text());
}

#[test]
fn default_mode_syntactic_perturbation_invariance() {
    let nm_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    // (a) Renamed & reordered variables for `unobserved-state-projection`
    let unobs_a = r#"---- MODULE PertUnobsA ----
EXTENDS Integers
VARIABLES state_v, audit_v
Init == state_v = 0 /\ audit_v = "init"
Next == (state_v' = 1 - state_v /\ audit_v' = "flip") \/ (UNCHANGED state_v /\ audit_v' = "noop")
Inv == state_v \in {0, 1}
====
"#;
    let unobs_b = r#"---- MODULE PertUnobsB ----
EXTENDS Integers
VARIABLES z_ghost, a_core
Init == z_ghost = "init" /\ a_core = 0
Next == (z_ghost' = "noop" /\ UNCHANGED a_core) \/ (z_ghost' = "flip" /\ a_core' = 1 - a_core)
Inv == a_core \in {0, 1}
====
"#;
    for (name, spec) in [("PertUnobsA", unobs_a), ("PertUnobsB", unobs_b)] {
        let dir = tlx_testkit::TempDir::with_spec(name, spec, nm_cfg);
        let run = tlx_testkit::tlx_default!()
            .check(format!("{name}.tla"))
            .args(["-compile", "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{name}: {}", run.text());
        assert!(run.stdout.contains("unobserved-state-projection"), "{name}: {}", run.text());
        assert_eq!(parse_distinct(&run.stdout), 2, "{name}: {}", run.text());
    }

    // (b) `record.field` vs `[p \in Proc |-> ...]` parallel function arrays for `phase-field-projection`
    let phase_rec = r#"---- MODULE PertPhaseRec ----
EXTENDS Integers
CONSTANT Proc
VARIABLES r, done
Init == r = [p \in Proc |-> [mode |-> "idle", data |-> 0]] /\ done = FALSE
Start(p) == \E v \in {0, 1} : r[p].mode = "idle" /\ r' = [r EXCEPT ![p].mode = "busy", ![p].data = v] /\ UNCHANGED done
Finish(p) == r[p].mode = "busy" /\ r[p].data >= 0 /\ r' = [r EXCEPT ![p].mode = "idle"] /\ done' = (done \/ r[p].data = 1)
Next == \E p \in Proc : Start(p) \/ Finish(p)
Inv == done \in BOOLEAN /\ \A p \in Proc : r[p].mode \in {"idle", "busy"} /\ (r[p].mode = "busy" => r[p].data \in {0, 1})
====
"#;
    let phase_par = r#"---- MODULE PertPhasePar ----
EXTENDS Integers
CONSTANT Proc
VARIABLES data, mode, done
Init == mode = [p \in Proc |-> "idle"] /\ data = [p \in Proc |-> 0] /\ done = FALSE
Start(p) == \E v \in {0, 1} : mode[p] = "idle" /\ mode' = [mode EXCEPT ![p] = "busy"] /\ data' = [data EXCEPT ![p] = v] /\ UNCHANGED done
Finish(p) == mode[p] = "busy" /\ data[p] >= 0 /\ mode' = [mode EXCEPT ![p] = "idle"] /\ done' = (done \/ data[p] = 1) /\ UNCHANGED data
Next == \E p \in Proc : Start(p) \/ Finish(p)
Inv == done \in BOOLEAN /\ \A p \in Proc : mode[p] \in {"idle", "busy"} /\ (mode[p] = "busy" => data[p] \in {0, 1})
====
"#;
    let proc_cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mut phase_counts = Vec::new();
    for (name, spec) in [("PertPhaseRec", phase_rec), ("PertPhasePar", phase_par)] {
        let dir = tlx_testkit::TempDir::with_spec(name, spec, proc_cfg);
        let run = tlx_testkit::tlx_default!()
            .check(format!("{name}.tla"))
            .args(["-compile", "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{name}: {}", run.text());
        assert!(run.stdout.contains("phase-field-projection"), "{name}: {}", run.text());
        assert!(run.stdout.contains("composed with symmetry Permutations(Proc)"), "{name}: {}", run.text());
        phase_counts.push(parse_distinct(&run.stdout));
    }
    assert_eq!(phase_counts[0], phase_counts[1], "record vs parallel-array phase counts must match");

    // (c) Swapped inequality orientations (`c >= 4`, `4 <= c`, `c > 3`) for bounded `threshold-counter-projection`.
    let thresh_forms = [
        ("ge", "c >= 4", "c >= 2", "c < 4"),
        ("le-swapped", "4 <= c", "2 <= c", "4 > c"),
        ("strict-minus-one", "c > 3", "c > 1", "c <= 3"),
    ];
    let mut thresh_counts = Vec::new();
    for (label, g_hi, g_mid, g_lt) in thresh_forms {
        let spec = format!(
            r#"---- MODULE PertThresh ----
EXTENDS Naturals
VARIABLES phase, c
Init == phase = "idle" /\ c = 0
Step == /\ phase = "idle" /\ {g_lt} /\ c' = c + 1 /\ phase' = "idle"
Jump == /\ phase = "idle" /\ {g_lt} /\ c' = c + 5 /\ phase' = IF {g_mid} THEN "ready" ELSE "idle"
Reset == /\ (phase = "ready" \/ {g_hi}) /\ phase' = "idle" /\ c' = 0
Next == Step \/ Jump \/ Reset
Inv == phase \in {{"idle", "ready"}} /\ c \in Nat /\ ((phase = "ready") => ({g_hi}))
====
"#
        );
        let dir = tlx_testkit::TempDir::with_spec(&format!("pert-thresh-{label}"), &spec, nm_cfg);
        let run = tlx_testkit::tlx_default!()
            .check("PertThresh.tla")
            .args(["-compile", "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{label}: {}", run.text());
        assert!(run.stdout.contains("threshold-counter-projection"), "{label}: {}", run.text());
        assert!(!run.stdout.contains("mathematical counter arithmetic"), "{label}: {}", run.text());
        thresh_counts.push(parse_distinct(&run.stdout));
    }
    assert_eq!(thresh_counts, vec![6, 6, 6], "inequality orientation perturbations must yield identical reduced counts");
}

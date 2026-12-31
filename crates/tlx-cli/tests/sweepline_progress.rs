//! End-to-end integration tests for Lean-certified zero-regress sweep-line
//! progress measures (`SweepLineCertificate.lean`) across `-interp` and
//! `-compile` (`TLX_PARANOID=1`), single- and multi-worker runs, composition
//! with symmetry and state projections, syntactic perturbations, and refusals.

use std::path::Path;
use std::time::Duration;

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
    panic!("missing state counts in output:\n{stdout}");
}

fn collect_lean_files(proof_dir: &Path) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for slot in std::fs::read_dir(proof_dir).unwrap() {
        let slot_path = slot.unwrap().path();
        for entry in std::fs::read_dir(&slot_path).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().and_then(|e| e.to_str()) == Some("lean") {
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                let body = std::fs::read_to_string(&path).unwrap();
                out.push((name, body));
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

#[test]
fn monotone_consensus_matches_tlc_counts_and_cex_across_tiers_and_workers() {
    let spec = include_str!("../../../proofs/sweepline/MonotoneConsensus.tla");
    let cfg = include_str!("../../../proofs/sweepline/MonotoneConsensus.cfg");
    let dir = tlx_testkit::TempDir::with_spec("sweepline-consensus", spec, cfg);

    let tlc = tlx_testkit::tlx_default!()
        .check("MonotoneConsensus.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc: {}", tlc.text());
    let (tlc_gen, tlc_dist) = extract_counts(&tlc.stdout);
    assert!(tlc_dist > 20, "expected non-trivial state graph, got {tlc_dist}");

    for (label, tier_args, workers) in [
        ("interp-1w", &["-interp"][..], "1"),
        ("interp-4w", &["-interp"][..], "4"),
        ("compile-1w", &["-compile"][..], "1"),
        ("compile-4w", &["-compile"][..], "4"),
    ] {
        let proof_dir = dir.join(format!("proofs-{label}"));
        let cache_dir = dir.join(format!("cache-{label}"));
        let run = tlx_testkit::tlx_default!()
            .check("MonotoneConsensus.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", workers])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_CACHE", &cache_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress ("), "{label}: {}", run.text());
        assert!(!run.stdout.contains("volatileTerm"), "{label}: regressing volatileTerm must be excluded:\n{}", run.text());
        assert!(run.stdout.contains("sum(durableState[*].currentTerm)"), "{label}: {}", run.text());
        assert!(run.stdout.contains("|msgs|"), "{label}: {}", run.text());
        assert!(run.stdout.contains("reconfigCount"), "{label}: {}", run.text());
        let (gen, dist) = extract_counts(&run.stdout);
        assert_eq!((gen, dist), (tlc_gen, tlc_dist), "{label}: sweep-line must preserve exact counts");

        let files = collect_lean_files(&proof_dir);
        assert_eq!(files.len(), 1, "{label}: expected 1 Lean file");
        assert_eq!(files[0].0, "Optimization.lean");
        for needle in [
            "namespace TlxOptimization.GeneratedSweepLine",
            "theorem progress_monotone",
            "theorem no_regress_reachable",
            "theorem stratum_closed_unreachable",
            "theorem progress_orbit_invariant",
        ] {
            assert!(files[0].1.contains(needle), "{label}: missing `{needle}`");
        }
        assert!(!files[0].1.contains("sorry"), "{label}: unexpected sorry");
    }

    // Violated invariant produces a genuine concrete CEX trace across both tiers.
    let bad_spec = format!("{spec}\nNoReconfig == reconfigCount = 0\n").replace("====\n\nNoReconfig", "NoReconfig");
    let bad_spec = format!("{bad_spec}\n====\n");
    let bad_cfg = format!("{cfg}INVARIANT NoReconfig\n");
    let bad_dir = tlx_testkit::TempDir::with_spec("sweepline-consensus-cex", &bad_spec, &bad_cfg);
    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let run = tlx_testkit::tlx_default!()
            .check("MonotoneConsensus.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&bad_dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 12, "cex/{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress ("), "cex/{label}: {}", run.text());
        assert!(run.stdout.contains("Invariant NoReconfig is violated."), "cex/{label}: {}", run.text());
        assert!(run.stdout.contains("State 1:") && run.stdout.contains("reconfigCount = 1"), "cex/{label}: {}", run.text());
    }

    // Deadlock detection preserves verdict and concrete trace (remove Restart so terminal state deadlocks).
    let dl_spec = spec.replace(" \\/ Restart(i)", "");
    let dl_cfg = cfg.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE");
    let dl_dir = tlx_testkit::TempDir::with_spec("sweepline-consensus-dl", &dl_spec, &dl_cfg);
    let dl_run = tlx_testkit::tlx_default!()
        .check("MonotoneConsensus.tla")
        .args(["-optimize", "-noautosymmetry", "-compile", "-workers", "1"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PRERUN_REUSE", "0")
        .dir(&dl_dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(dl_run.code, 11, "deadlock: {}", dl_run.text());
    assert!(dl_run.stdout.contains("sweep-line-progress ("), "deadlock: {}", dl_run.text());
    assert!(dl_run.stdout.contains("Deadlock reached."), "deadlock: {}", dl_run.text());
}

#[test]
fn composes_orthogonally_with_field_projection_and_symmetry() {
    let spec = r#"---- MODULE FieldSymSweep ----
EXTENDS Naturals

CONSTANTS Actors, MaxTerm
VARIABLES r, term, done

Init ==
  /\ r = [a \in Actors |-> [mode |-> "idle", buf |-> 0]]
  /\ term = [a \in Actors |-> 0]
  /\ done = FALSE

Start(a) ==
  \E v \in {0, 1} :
    /\ r[a].mode = "idle"
    /\ term[a] < MaxTerm
    /\ r' = [r EXCEPT ![a].mode = "busy", ![a].buf = v]
    /\ term' = [term EXCEPT ![a] = @ + 1]
    /\ UNCHANGED done

Finish(a) ==
  /\ r[a].mode = "busy"
  /\ r[a].buf >= 0
  /\ r' = [r EXCEPT ![a].mode = "idle"]
  /\ done' = (done \/ r[a].buf = 1)
  /\ UNCHANGED term

Next == \E a \in Actors : Start(a) \/ Finish(a)

TypeOK ==
  /\ \A a \in Actors : r[a].mode \in {"idle", "busy"} /\ term[a] \in 0..MaxTerm
  /\ \A a \in Actors : r[a].mode = "busy" => r[a].buf \in {0, 1}
  /\ done \in BOOLEAN
====
"#;
    let cfg = "CONSTANTS Actors = {a1, a2, a3}\n  MaxTerm = 1\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("sweepline-compose", spec, cfg);

    // Reference: default mode (field projection + symmetry, no sweep-line).
    let base = tlx_testkit::tlx_default!()
        .check("FieldSymSweep.tla")
        .args(["-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(base.code, 0, "base: {}", base.text());
    let (base_gen, base_dist) = extract_counts(&base.stdout);

    for (label, tier_args, workers) in
        [("interp-1w", &["-interp"][..], "1"), ("compile-1w", &["-compile"][..], "1"), ("compile-4w", &["-compile"][..], "4")]
    {
        let proof_dir = dir.join(format!("proofs-{label}"));
        let cache_dir = dir.join(format!("cache-{label}"));
        let run = tlx_testkit::tlx_default!()
            .check("FieldSymSweep.tla")
            .args(["-optimize", "-stats", "json", "-workers", workers])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_CACHE", &cache_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "{label}: {}", run.text());
        assert!(run.stdout.contains("phase-field-projection"), "{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress"), "{label}: {}", run.text());
        assert!(run.stdout.contains("Permutations(Actors)"), "{label}: {}", run.text());
        let (gen, dist) = extract_counts(&run.stdout);
        assert_eq!((gen, dist), (base_gen, base_dist), "{label}: composed sweep-line must preserve quotient counts");

        let files = collect_lean_files(&proof_dir);
        assert_eq!(files.len(), 2, "{label}: expected 2 stage certificates in one bundle, got {files:?}");
        assert_eq!(files[0].0, "1_sweep-line-progress.lean");
        assert_eq!(files[1].0, "Optimization.lean");
        assert!(files[1].1.contains("namespace TlxOptimization.GeneratedFieldSymmetry"), "{label}");
        assert!(files[0].1.contains("namespace TlxOptimization.GeneratedSweepLine"), "{label}");
        assert!(files[0].1.contains("def natPerm"), "{label}");
        assert!(!files[0].1.contains("sorry"), "{label}");
        assert!(!files[1].1.contains("sorry"), "{label}");
    }
}

#[test]
fn composes_with_scalar_record_phase_field_projection() {
    let spec = r#"---- MODULE ScalarRecordPhaseSweep ----
EXTENDS Naturals
VARIABLES r

Init == r = [phase |-> "idle", scratch |-> 0, epoch |-> 0]

Start ==
  /\ r.phase = "idle"
  /\ r.epoch < 3
  /\ \E v \in 1..3 :
       r' = [r EXCEPT !.phase = "busy", !.scratch = v, !.epoch = @ + 1]

Finish ==
  /\ r.phase = "busy"
  /\ r.scratch > 0
  /\ r' = [r EXCEPT !.phase = "idle"]

Next == Start \/ Finish
TypeOK == r.phase \in {"idle", "busy"} /\ r.epoch \in 0..3 /\ (r.phase = "busy" => r.scratch \in 1..3)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("sweepline-scalar-record-phase", spec, cfg);

    // Default mode: phase-field projection masks `r.scratch` in idle phase without sweep-line.
    let base = tlx_testkit::tlx_default!()
        .check("ScalarRecordPhaseSweep.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(base.code, 0, "base: {}", base.text());
    assert!(base.stdout.contains("phase-field-projection"), "base: {}", base.text());
    let base_counts = extract_counts(&base.stdout);

    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let proof_dir = dir.join(format!("proofs-{label}"));
        let cache_dir = dir.join(format!("cache-{label}"));
        let run = tlx_testkit::tlx_default!()
            .check("ScalarRecordPhaseSweep.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_CACHE", &cache_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "{label}: {}", run.text());
        assert!(run.stdout.contains("phase-field-projection"), "{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress (r.epoch;"), "{label}: {}", run.text());
        assert_eq!(extract_counts(&run.stdout), base_counts, "{label}: composed counts must match phase-field projection");

        let files = collect_lean_files(&proof_dir);
        assert_eq!(files.len(), 2, "{label}: expected 2 stage certificates in one bundle, got {files:?}");
        assert_eq!(files[0].0, "1_sweep-line-progress.lean");
        assert_eq!(files[1].0, "Optimization.lean");
        assert!(files[0].1.contains("namespace TlxOptimization.GeneratedSweepLine"), "{label}");
        assert!(!files[0].1.contains("sorry"), "{label}");
        assert!(!files[1].1.contains("sorry"), "{label}");
    }
}

#[test]
fn func_dom_card_and_value_store_eval_match_tlc() {
    let spec = include_str!("../../../proofs/sweepline/MonotoneBag.tla");
    let cfg = include_str!("../../../proofs/sweepline/MonotoneBag.cfg");
    let dir = tlx_testkit::TempDir::with_spec("sweepline-bag", spec, cfg);

    let tlc = tlx_testkit::tlx_default!()
        .check("MonotoneBag.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc: {}", tlc.text());
    let (tlc_gen, tlc_dist) = extract_counts(&tlc.stdout);

    for (label, tier_args, env_extra) in [
        ("interp", &["-interp"][..], &[][..]),
        ("compile", &["-compile"][..], &[("TLX_PRERUN_REUSE", "0")][..]),
        ("compile-store", &["-compile"][..], &[("TLX_PRERUN_REUSE", "0"), ("TLX_VALUE_STORE", "1")][..]),
    ] {
        let run = tlx_testkit::tlx_default!()
            .check("MonotoneBag.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .args(tier_args)
            .envs(env_extra.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress (|DOMAIN ledger|, epoch;"), "{label}: {}", run.text());
        assert_eq!(extract_counts(&run.stdout), (tlc_gen, tlc_dist), "{label}");
    }
}

#[test]
fn syntactic_perturbations_end_to_end_match_tlc() {
    let variants = [
        ("left_union_right_add", "0", "3", "x' = x + 1", "s' = s \\cup {x}"),
        ("right_union_left_add", "1", "4", "x' = 1 + x", "s' = {x} \\cup s"),
    ];
    for (tag, lo, hi, x_upd, s_upd) in variants {
        let spec = format!(
            r#"---- MODULE PerturbE2E ----
EXTENDS Naturals, FiniteSets
VARIABLES x, s
Init == x = {lo} /\ s = {{}}
Next == x < {hi} /\ {x_upd} /\ {s_upd}
Inv == x \in {lo}..{hi} /\ Cardinality(s) <= 3
====
"#
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("sweepline-{tag}"), &spec, cfg);
        let tlc = tlx_testkit::tlx_default!()
            .check("PerturbE2E.tla")
            .args(["-tlc", "-interp", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(tlc.code, 0, "{tag}/tlc: {}", tlc.text());
        let opt = tlx_testkit::tlx_default!()
            .check("PerturbE2E.tla")
            .args(["-optimize", "-noautosymmetry", "-compile", "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(opt.code, 0, "{tag}/opt: {}", opt.text());
        assert!(opt.stdout.contains("sweep-line-progress (x, |s|;"), "{tag}/opt: {}", opt.text());
        assert_eq!(extract_counts(&opt.stdout), extract_counts(&tlc.stdout), "{tag}");
    }
}

#[test]
fn refuses_decrementing_asymmetric_uncertified_view_constant_and_temporal_specs() {
    // 1. Decrementing counter only -> refused.
    let dec_spec = r#"---- MODULE DecOnly ----
EXTENDS Naturals
VARIABLE x
Init == x = 3
Next == x > 0 /\ x' = x - 1
Inv == x \in 0..3
====
"#;
    let dec_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dec_dir = tlx_testkit::TempDir::with_spec("sweepline-refuse-dec", dec_spec, dec_cfg);
    let dec_run = tlx_testkit::tlx_default!().check("DecOnly.tla").args(["-optimize", "-noautosymmetry", "-interp"]).dir(&dec_dir).run();
    assert_eq!(dec_run.code, 0, "{}", dec_run.text());
    assert!(!dec_run.stdout.contains("sweep-line-progress"), "{}", dec_run.text());

    // 2. Unreachable increment (constant reachable Psi) -> refused by bounded BFS witness.
    let const_spec = r#"---- MODULE ConstOnly ----
EXTENDS Naturals
VARIABLES x, flip
Init == x = 0 /\ flip = FALSE
Next ==
  \/ (flip' = ~flip /\ UNCHANGED x)
  \/ (FALSE /\ x' = x + 1 /\ UNCHANGED flip)
Inv == x = 0
====
"#;
    let const_dir = tlx_testkit::TempDir::with_spec("sweepline-refuse-const", const_spec, dec_cfg);
    let const_run =
        tlx_testkit::tlx_default!().check("ConstOnly.tla").args(["-optimize", "-noautosymmetry", "-interp"]).dir(&const_dir).run();
    assert_eq!(const_run.code, 0, "{}", const_run.text());
    assert!(!const_run.stdout.contains("sweep-line-progress"), "{}", const_run.text());

    // 3. Custom computed VIEW (`needs_representative_order() == true`) -> refused.
    let view_spec = r#"---- MODULE CustomView ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
View == x % 2
Inv == x \in 0..3
====
"#;
    let view_cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let view_dir = tlx_testkit::TempDir::with_spec("sweepline-refuse-view", view_spec, view_cfg);
    let view_run =
        tlx_testkit::tlx_default!().check("CustomView.tla").args(["-optimize", "-noautosymmetry", "-interp"]).dir(&view_dir).run();
    assert_eq!(view_run.code, 0, "{}", view_run.text());
    assert!(!view_run.stdout.contains("sweep-line-progress"), "{}", view_run.text());

    // 4. Temporal/liveness property -> refused.
    let live_spec = r#"---- MODULE LiveSpec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
EventuallyDone == <>(x = 2)
====
"#;
    let live_cfg = "SPECIFICATION Spec\nPROPERTY EventuallyDone\nCHECK_DEADLOCK FALSE\n";
    let live_dir = tlx_testkit::TempDir::with_spec("sweepline-refuse-live", live_spec, live_cfg);
    let live_run = tlx_testkit::tlx_default!().check("LiveSpec.tla").args(["-optimize", "-noautosymmetry", "-interp"]).dir(&live_dir).run();
    assert_eq!(live_run.code, 0, "{}", live_run.text());
    assert!(!live_run.stdout.contains("sweep-line-progress"), "{}", live_run.text());

    // 5. Uncertified `.cfg` SYMMETRY (`needs_representative_order() == true`) -> refused.
    let sym_spec = r#"---- MODULE UncertSym ----
EXTENDS Naturals
CONSTANTS Nodes, n1, n2, n3
VARIABLES x, owner
Init == x = 0 /\ owner \in Nodes
Next == x < 2 /\ x' = x + 1 /\ owner' = owner
CyclicSym == {
  [n \in Nodes |-> n],
  [n \in Nodes |-> IF n = n1 THEN n2 ELSE IF n = n2 THEN n3 ELSE n1],
  [n \in Nodes |-> IF n = n1 THEN n3 ELSE IF n = n3 THEN n2 ELSE n1]
}
Inv == x \in 0..2
====
"#;
    let sym_cfg = "CONSTANTS Nodes = {n1, n2, n3}\n  n1 = n1\n  n2 = n2\n  n3 = n3\nINIT Init\nNEXT Next\nSYMMETRY CyclicSym\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let sym_dir = tlx_testkit::TempDir::with_spec("sweepline-refuse-uncert-sym", sym_spec, sym_cfg);
    let sym_run = tlx_testkit::tlx_default!().check("UncertSym.tla").args(["-optimize", "-noautosymmetry", "-interp"]).dir(&sym_dir).run();
    assert_eq!(sym_run.code, 0, "{}", sym_run.text());
    assert!(!sym_run.stdout.contains("sweep-line-progress"), "{}", sym_run.text());
}

#[test]
fn level_order_depth_bound_refuses_sweepline_and_finds_violation_across_tiers() {
    // Ordinary BFS discovers `0 -> 4 -> 5 -> 6 -> 7` (depth 5) and violates `Inv`.
    // Stratum-ordered sweep-line would reach `5` via `0 -> 1 -> 2 -> 3 -> 5` first
    // and prune `6` under `TLCGet("level") <= 5`, so `sweep-line-progress` MUST refuse.
    let spec = r#"---- MODULE LevelOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next ==
  \/ (x = 0 /\ x' = x + 1)
  \/ (x = 0 /\ x' = x + 4)
  \/ (x \in {1, 2, 4, 5, 6} /\ x' = x + 1)
  \/ (x = 3 /\ x' = x + 2)
Bound == TLCGet("level") <= 5
Inv == x < 7
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("sweepline-level-order", spec, cfg);

    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let run = tlx_testkit::tlx_default!()
            .check("LevelOrder.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 12, "{label}: must find Inv violation:\n{}", run.text());
        assert!(!run.stdout.contains("sweep-line-progress"), "{label}: must refuse sweep-line:\n{}", run.text());
        assert!(run.stdout.contains("Invariant Inv is violated."), "{label}: {}", run.text());
    }

    // Pure specs extending `TLC` (`:>`, `@@`) remain eligible for sweep-line.
    let pure_spec = r#"---- MODULE PureTlcE2E ----
EXTENDS Naturals, TLC
CONSTANTS Keys
VARIABLE f
Init == f = [k \in {} |-> 0]
Next == \E k \in Keys : f' = f @@ (k :> 1)
Inv == \A k \in DOMAIN f : f[k] = 1
====
"#;
    let pure_cfg = "CONSTANTS Keys = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let pure_dir = tlx_testkit::TempDir::with_spec("sweepline-pure-tlc", pure_spec, pure_cfg);
    let tlc = tlx_testkit::tlx_default!()
        .check("PureTlcE2E.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&pure_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc: {}", tlc.text());
    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let run = tlx_testkit::tlx_default!()
            .check("PureTlcE2E.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&pure_dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "pure/{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress (|DOMAIN f|;"), "pure/{label}: {}", run.text());
        assert_eq!(extract_counts(&run.stdout), extract_counts(&tlc.stdout), "pure/{label}");
    }
}

#[test]
fn pending_residual_state_distinguishes_equal_progress_observations() {
    let spec = r#"---- MODULE Pending ----
EXTENDS Naturals
VARIABLES epoch, pending
Init == epoch = 0 /\ pending = {1}
Next ==
  \/ (epoch < 2 /\ epoch' = epoch + 1 /\ pending' = pending)
  \/ (epoch = 2 /\ pending = {1} /\ epoch' = epoch /\ pending' = {})
Inv == epoch = 2 => pending /= {}
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("sweepline-pending", spec, cfg);

    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let proof_dir = dir.join(format!("proofs-{label}"));
        let run = tlx_testkit::tlx_default!()
            .check("Pending.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 12, "{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress (epoch;"), "{label}: {}", run.text());
        assert!(run.stdout.contains("Invariant Inv is violated."), "{label}: {}", run.text());

        let files = collect_lean_files(&proof_dir);
        assert_eq!(files.len(), 1, "{label}");
        assert!(files[0].1.contains("abbrev NCount : Nat := 1\n"), "{label}: {}", files[0].1);
        assert!(files[0].1.contains("abbrev DCount : Nat := 1\n"), "{label}: omitted `pending` slot must be retained in DCount");
    }
}

#[test]
fn action_property_box_action_certifies_and_catches_violations_across_tiers() {
    let ok_spec = r#"---- MODULE SweepActPropOk ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = y
Inv == x \in 0..3 /\ y = 0
Stable == [][ y' = y ]_y
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Stable\nCHECK_DEADLOCK FALSE\n";
    let ok_dir = tlx_testkit::TempDir::with_spec("sweepline-actprop-ok", ok_spec, cfg);
    let ok_tlc = tlx_testkit::tlx_default!()
        .check("SweepActPropOk.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&ok_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(ok_tlc.code, 0, "tlc: {}", ok_tlc.text());

    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let proof_dir = ok_dir.join(format!("proofs-{label}"));
        let run = tlx_testkit::tlx_default!()
            .check("SweepActPropOk.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&ok_dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "ok/{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress (x;"), "ok/{label}: {}", run.text());
        assert_eq!(extract_counts(&run.stdout), extract_counts(&ok_tlc.stdout), "ok/{label}");
        let files = collect_lean_files(&proof_dir);
        assert_eq!(files.len(), 1, "ok/{label}");
        assert!(files[0].1.contains("theorem constrained_certificate :"), "ok/{label}");
    }

    let bad_spec = r#"---- MODULE SweepActPropBad ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next ==
  \/ (x < 3 /\ x' = x + 1 /\ y' = y)
  \/ (x = 2 /\ x' = x + 1 /\ y' = 1)
Inv == x \in 0..3 /\ y \in 0..1
Stable == [][ y' = y ]_y
====
"#;
    let bad_dir = tlx_testkit::TempDir::with_spec("sweepline-actprop-bad", bad_spec, cfg);
    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let run = tlx_testkit::tlx_default!()
            .check("SweepActPropBad.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&bad_dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 13, "bad/{label}: {}", run.text());
        assert!(run.stdout.contains("sweep-line-progress (x;"), "bad/{label}: {}", run.text());
        assert!(run.stdout.contains("Action property Stable is violated."), "bad/{label}: {}", run.text());
    }
}

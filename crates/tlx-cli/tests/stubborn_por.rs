//! End-to-end integration tests for Lean-certified guard-based stubborn sets
//! and multi-arrival BFS sleep-set partial-order reduction
//! (`StubbornPorCertificate.lean`) across `-interp` and `-compile`
//! (`TLX_PARANOID=1`), single- and multi-worker runs, fine-grained guarded
//! action splitting, symmetry composition (`Model`/`Str`/`Int`), syntactic
//! perturbations, constrained specs, and refusals.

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
fn disk_diamond_reduces_states_and_preserves_safety_and_deadlock_across_tiers() {
    let spec = include_str!("../../../proofs/por/DiskDiamond.tla");
    let cfg = include_str!("../../../proofs/por/DiskDiamond.cfg");
    let dir = tlx_testkit::TempDir::with_spec("por-disk-diamond", spec, cfg);

    let tlc = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc: {}", tlc.text());
    let (tlc_gen, tlc_dist) = extract_counts(&tlc.stdout);
    assert!(tlc_dist > 50, "expected non-trivial diamond state graph, got {tlc_dist}");

    for (label, tier_args, workers) in [
        ("interp-1w", &["-interp"][..], "1"),
        ("interp-4w", &["-interp"][..], "4"),
        ("compile-1w", &["-compile"][..], "1"),
        ("compile-4w", &["-compile"][..], "4"),
    ] {
        let proof_dir = dir.join(format!("proofs-{label}"));
        let cache_dir = dir.join(format!("cache-{label}"));
        let run = tlx_testkit::tlx_default!()
            .check("DiskDiamond.tla")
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
        assert!(run.stdout.contains("stubborn-por ("), "{label}: {}", run.text());
        let (gen, dist) = extract_counts(&run.stdout);
        assert!(gen < tlc_gen, "{label}: expected reduced generated states ({gen} vs {tlc_gen})");
        assert!(dist < tlc_dist, "{label}: expected reduced distinct states ({dist} vs {tlc_dist})");

        let files = collect_lean_files(&proof_dir);
        assert_eq!(files.len(), 1, "{label}: expected 1 Lean file");
        assert_eq!(files[0].0, "Optimization.lean");
        for needle in [
            "namespace TlxOptimization.GeneratedStubbornPor",
            "theorem independent_diamond",
            "theorem nes_sound",
            "theorem orbit_equivariant",
            "theorem sleep_sets_preserve_reachable_and_deadlock",
            "theorem stubborn_gsea_preserves_safety_and_deadlock",
        ] {
            assert!(files[0].1.contains(needle), "{label}: missing `{needle}`");
        }
        assert!(!files[0].1.contains("sorry"), "{label}: unexpected sorry");
    }

    // Injected safety violation must be caught with a concrete counterexample trace.
    let bug_spec = spec.replace("output' = [output EXCEPT ![p] = 1]", "output' = [output EXCEPT ![p] = IF p = p1 THEN 1 ELSE 2]");
    let bug_cfg =
        "CONSTANTS\n  Proc = {p1, p2}\n  Disk = {d1, d2}\n  p1 = p1\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n";
    let bug_tla = bug_spec.replace("CONSTANTS Proc, Disk", "CONSTANTS Proc, Disk, p1");
    let bug_dir = tlx_testkit::TempDir::with_spec("por-disk-diamond-bug", &bug_tla, bug_cfg);
    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let run = tlx_testkit::tlx_default!()
            .check("DiskDiamond.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "2"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&bug_dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 12, "bug/{label}: {}", run.text());
        assert!(run.stdout.contains("stubborn-por ("), "bug/{label}: {}", run.text());
        assert!(run.stdout.contains("Invariant Agreement is violated."), "bug/{label}: {}", run.text());
        assert!(run.stdout.contains("State 1:"), "bug/{label}: {}", run.text());
    }

    // Deadlock detection must match `-tlc` (terminal all-done state deadlocks when CHECK_DEADLOCK TRUE).
    let dl_cfg = cfg.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE");
    let dl_dir = tlx_testkit::TempDir::with_spec("por-disk-diamond-dl", spec, &dl_cfg);
    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let run = tlx_testkit::tlx_default!()
            .check("DiskDiamond.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "2"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&dl_dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 11, "deadlock/{label}: {}", run.text());
        assert!(run.stdout.contains("stubborn-por ("), "deadlock/{label}: {}", run.text());
        assert!(run.stdout.contains("Deadlock reached."), "deadlock/{label}: {}", run.text());
    }
}

#[test]
fn msg_diamond_set_union_and_symmetry_composition_across_tiers() {
    let spec = include_str!("../../../proofs/por/MsgDiamond.tla");
    let cfg = include_str!("../../../proofs/por/MsgDiamond.cfg");
    let dir = tlx_testkit::TempDir::with_spec("por-msg-diamond", spec, cfg);

    let tlc = tlx_testkit::tlx_default!()
        .check("MsgDiamond.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc: {}", tlc.text());
    let (tlc_gen, tlc_dist) = extract_counts(&tlc.stdout);

    // Standalone POR without symmetry.
    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let run = tlx_testkit::tlx_default!()
            .check("MsgDiamond.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "2"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "nosym/{label}: {}", run.text());
        assert!(run.stdout.contains("stubborn-por ("), "nosym/{label}: {}", run.text());
        let (gen, dist) = extract_counts(&run.stdout);
        assert!(gen < tlc_gen, "nosym/{label}: expected reduced generated ({gen} vs {tlc_gen})");
        assert!(dist < tlc_dist, "nosym/{label}: expected reduced distinct ({dist} vs {tlc_dist})");
    }

    // Orthogonal composition with automatic `Permutations(Proc)` symmetry.
    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let proof_dir = dir.join(format!("proofs-sym-{label}"));
        let cache_dir = dir.join(format!("cache-sym-{label}"));
        let run = tlx_testkit::tlx_default!()
            .check("MsgDiamond.tla")
            .args(["-optimize", "-workers", "2"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .env("TLX_PROOF_DIR", &proof_dir)
            .env("TLX_CACHE", &cache_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "sym/{label}: {}", run.text());
        assert!(run.stdout.contains("stubborn-por"), "sym/{label}: {}", run.text());
        let files = collect_lean_files(&proof_dir);
        assert_eq!(files.len(), 2, "sym/{label}: expected symmetry + stubborn-por certificates");
        assert_eq!(files[0].0, "1_stubborn-por.lean");
        assert_eq!(files[1].0, "Optimization.lean");
        assert!(files[0].1.contains("namespace TlxOptimization.GeneratedStubbornPor"), "sym/{label}");
        assert!(files[0].1.contains("indepEquiv := by decide"), "sym/{label}");
    }
}

#[test]
fn guarded_prefix_and_if_action_splitting_enables_por() {
    let spec = r#"---- MODULE GuardedSplitPor ----
EXTENDS Naturals
CONSTANTS Proc
VARIABLES halted, pc, out

Init ==
  /\ halted = FALSE
  /\ pc = [p \in Proc |-> "a"]
  /\ out = [p \in Proc |-> 0]

StepA1(p) == pc' = [pc EXCEPT ![p] = "b"] /\ UNCHANGED <<halted, out>>
StepA2(p) == pc' = [pc EXCEPT ![p] = "c"] /\ UNCHANGED <<halted, out>>
Finish(p) == pc[p] \in {"b", "c"} /\ pc' = [pc EXCEPT ![p] = "done"] /\ out' = [out EXCEPT ![p] = 1] /\ UNCHANGED halted

Next ==
  /\ ~halted
  /\ \E p \in Proc :
       IF pc[p] = "a" THEN (StepA1(p) \/ StepA2(p)) ELSE Finish(p)

Safe == \A p \in Proc : out[p] \in {0, 1}
====
"#;
    let cfg = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("guarded-split-por", spec, cfg);

    let tlc = tlx_testkit::tlx_default!()
        .check("GuardedSplitPor.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc: {}", tlc.text());
    let (tlc_gen, tlc_dist) = extract_counts(&tlc.stdout);

    for (label, tier_args) in [("interp", &["-interp"][..]), ("compile", &["-compile"][..])] {
        let run = tlx_testkit::tlx_default!()
            .check("GuardedSplitPor.tla")
            .args(["-optimize", "-noautosymmetry", "-workers", "2"])
            .args(tier_args)
            .env("TLX_PARANOID", "1")
            .env("TLX_PRERUN_REUSE", "0")
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(run.code, 0, "{label}: {}", run.text());
        assert!(run.stdout.contains("stubborn-por ("), "{label}: {}", run.text());
        let (gen, dist) = extract_counts(&run.stdout);
        assert!(gen < tlc_gen && dist < tlc_dist, "{label}: expected reduction ({gen}/{dist} vs {tlc_gen}/{tlc_dist})");
    }
}

#[test]
fn symmetry_composition_across_model_str_int_and_syntactic_perturbations() {
    let base = include_str!("../../../proofs/por/DiskDiamond.tla");
    // Perturbed variant: reversed Next disjunct order and reversed guard comparison `0 < disk[d][p]`.
    let perturbed = base.replace("disk[d][p] = 1", "0 < disk[d][p]").replace(
        "(\\E d \\in Disk : WriteDisk(p, d) \\/ ReadDisk(p, d)) \\/ Decide(p)",
        "Decide(p) \\/ (\\E d \\in Disk : ReadDisk(p, d) \\/ WriteDisk(p, d))",
    );

    let cases = [
        ("model", base, "CONSTANTS\n  Proc = {p1, p2, p3}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n"),
        ("str", base, "CONSTANTS\n  Proc = {\"a\", \"b\", \"c\"}\n  Disk = {\"x\", \"y\"}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n"),
        ("int-1n", base, "CONSTANTS\n  Proc = {1, 2, 3}\n  Disk = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n"),
        ("int-0n-perturbed", &perturbed, "CONSTANTS\n  Proc = {0, 1, 2}\n  Disk = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n"),
    ];
    for (tag, tla, cfg) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("por-sym-{tag}"), tla, cfg);
        let run = tlx_testkit::tlx_default!()
            .check("DiskDiamond.tla")
            .args(["-optimize", "-interp", "-workers", "2"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{tag}: {}", run.text());
        assert!(run.stdout.contains("stubborn-por"), "{tag}: expected stubborn-por with symmetry:\n{}", run.text());
    }
}

#[test]
fn constrained_specs_certify_and_lossy_view_liveness_tlc_noproject_refuse() {
    let base = include_str!("../../../proofs/por/DiskDiamond.tla");
    let base_cfg = "CONSTANTS\n  Proc = {p1, p2}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n";

    // 1. Constrained spec (`CONSTRAINT Agreement`) certifies constrained POR theorems.
    let cons_cfg = format!("{base_cfg}CONSTRAINT Agreement\n");
    let cons_dir = tlx_testkit::TempDir::with_spec("por-constrained", base, &cons_cfg);
    let cons_proof = cons_dir.join("proofs");
    let cons_run = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-optimize", "-noautosymmetry", "-interp"])
        .env("TLX_PROOF_DIR", &cons_proof)
        .dir(&cons_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(cons_run.code, 0, "constrained: {}", cons_run.text());
    assert!(cons_run.stdout.contains("stubborn-por ("), "constrained: {}", cons_run.text());
    let files = collect_lean_files(&cons_proof);
    assert!(files[0].1.contains("theorem constrained_sleep_sets_preserve_reachable_and_deadlock"));
    assert!(files[0].1.contains("theorem constrained_stubborn_gsea_preserves_safety_and_deadlock"));
    assert!(files[0].1.contains("theorem constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock"));

    // 2. Lossy omitting user VIEW (`CODE-09`) must refuse stubborn-por.
    let lossy_tla = base.replace(
        "====\n",
        "LossyView == <<pc, output>>\nIdView == <<pc, disk, output>>\nLive == <>(\\E p \\in Proc : output[p] = 1)\n====\n",
    );
    let lossy_cfg = format!("{base_cfg}VIEW LossyView\n");
    let lossy_dir = tlx_testkit::TempDir::with_spec("por-lossy-view", &lossy_tla, &lossy_cfg);
    let lossy_run = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-optimize", "-noautosymmetry", "-interp"])
        .dir(&lossy_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(lossy_run.code, 0, "lossy: {}", lossy_run.text());
    assert!(!lossy_run.stdout.contains("stubborn-por"), "lossy VIEW must refuse stubborn-por:\n{}", lossy_run.text());

    // 3. Bijective IdentityTuple VIEW allows stubborn-por.
    let id_cfg = format!("{base_cfg}VIEW IdView\n");
    let id_dir = tlx_testkit::TempDir::with_spec("por-id-view", &lossy_tla, &id_cfg);
    let id_run = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-optimize", "-noautosymmetry", "-interp"])
        .dir(&id_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(id_run.code, 0, "id-view: {}", id_run.text());
    assert!(id_run.stdout.contains("stubborn-por ("), "IdentityTuple VIEW must allow stubborn-por:\n{}", id_run.text());

    // 4. Liveness/temporal property refuses stubborn-por.
    let live_cfg = format!("{base_cfg}PROPERTY Live\n");
    let live_dir = tlx_testkit::TempDir::with_spec("por-live", &lossy_tla, &live_cfg);
    let live_run = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-optimize", "-noautosymmetry", "-interp"])
        .dir(&live_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert!(!live_run.stdout.contains("stubborn-por"), "liveness must refuse stubborn-por:\n{}", live_run.text());

    // 5. `-tlc` and `-optimize -noproject` refuse stubborn-por.
    let plain_dir = tlx_testkit::TempDir::with_spec("por-flags", base, base_cfg);
    for args in [&["-tlc", "-interp"][..], &["-optimize", "-noproject", "-noautosymmetry", "-interp"][..]] {
        let run = tlx_testkit::tlx_default!().check("DiskDiamond.tla").args(args).dir(&plain_dir).timeout(Duration::from_secs(60)).run();
        assert_eq!(run.code, 0, "{args:?}: {}", run.text());
        assert!(!run.stdout.contains("stubborn-por"), "{args:?} must refuse stubborn-por:\n{}", run.text());
    }
}

#[test]
fn set_union_frame_conflict_and_shared_body_if_cases_catch_violations() {
    for (tag, frame_clause) in [("rev_eq", "msgs = msgs'"), ("fwd_eq", "msgs' = msgs"), ("unchanged", "UNCHANGED msgs")] {
        let tla = format!(
            r#"---- MODULE Frame ----
EXTENDS Naturals
VARIABLES msgs, bad
Init == msgs = {{}} /\ bad = FALSE
Receive == msgs' = msgs \cup {{1}} /\ {frame_clause} /\ bad' = TRUE
Send == msgs' = msgs \cup {{1}} /\ UNCHANGED bad
Reset == msgs /= {{}} /\ msgs' = {{}} /\ UNCHANGED bad
Next == Receive \/ Send \/ Reset
Safe == ~bad /\ msgs \subseteq {{1}}
====
"#
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("por-frame-{tag}"), &tla, cfg);
        for (tier, workers) in [("-interp", "1"), ("-compile", "4")] {
            let run = tlx_testkit::tlx_default!()
                .check("Frame.tla")
                .args([tier, "-optimize", "-noautosymmetry", "-workers", workers])
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(run.code, 12, "Frame ({tag}, {tier}, {workers}w) must catch Safe violation:\n{}", run.text());
        }
    }

    // Shared-body `IF` branches must never reuse a stale `and_cache` key across
    // distinct temporary `IF` guards; verify both violation detection and exact successors.
    let cases_tla = r#"---- MODULE Cases ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Bad == x' = 2 /\ UNCHANGED y
Idle == x' = 0 /\ UNCHANGED y
Tick == y' = 1 /\ UNCHANGED x
Reset == y' = 0 /\ UNCHANGED x
Next == (IF x = 1 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 2 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 3 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 4 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 5 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 6 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 7 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 8 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 9 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 10 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 11 THEN (Bad \/ Idle) ELSE FALSE)
     \/ (IF x = 0 THEN (Bad \/ Idle) ELSE FALSE)
     \/ Tick \/ Reset
Safe == x < 2 /\ y < 2
====
"#;
    let cases_cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("por-cases-if-cache", cases_tla, cases_cfg);
    for (tier, workers) in [("-interp", "1"), ("-compile", "4")] {
        let run = tlx_testkit::tlx_default!()
            .check("Cases.tla")
            .args([tier, "-optimize", "-noautosymmetry", "-workers", workers])
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 12, "Cases ({tier}, {workers}w) must catch Safe violation:\n{}", run.text());
    }
}

#[test]
fn stutter_accepting_box_action_property_activates_por_and_catches_violation() {
    let base = include_str!("../../../proofs/por/DiskDiamond.tla");
    let tla = base.replace(
        "====\n",
        "Stable == [][output' = output]_output\nMonotone == [][output' = output \\/ (\\E p \\in Proc : output'[p] = 1)]_output\n====\n",
    );
    let fail_cfg =
        "CONSTANTS\n  Proc = {p1, p2, p3}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nPROPERTY Stable\nCHECK_DEADLOCK FALSE\n";
    let pass_cfg =
        "CONSTANTS\n  Proc = {p1, p2, p3}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nPROPERTY Monotone\nCHECK_DEADLOCK FALSE\n";

    let fail_dir = tlx_testkit::TempDir::with_spec("por-box-fail", &tla, fail_cfg);
    for (tier, workers) in [("-interp", "1"), ("-compile", "4")] {
        let run = tlx_testkit::tlx_default!()
            .check("DiskDiamond.tla")
            .args([tier, "-optimize", "-noautosymmetry", "-workers", workers])
            .env("TLX_PARANOID", "1")
            .dir(&fail_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 13, "violated BoxAction ({tier}): {}", run.text());
        assert!(run.stdout.contains("stubborn-por ("), "BoxAction must activate stubborn-por ({tier}): {}", run.text());
    }

    let pass_dir = tlx_testkit::TempDir::with_spec("por-box-pass", &tla, pass_cfg);
    for (tier, workers) in [("-interp", "1"), ("-compile", "4")] {
        let run = tlx_testkit::tlx_default!()
            .check("DiskDiamond.tla")
            .args([tier, "-optimize", "-noautosymmetry", "-workers", workers])
            .env("TLX_PARANOID", "1")
            .dir(&pass_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "passing BoxAction ({tier}): {}", run.text());
        assert!(run.stdout.contains("stubborn-por ("), "passing BoxAction must activate stubborn-por ({tier}): {}", run.text());
    }
}

#[test]
fn stutter_only_stubborn_does_not_displace_sweepline_and_mode_labels_match_gating() {
    let progress_tla = r#"---- MODULE Progress ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Tick == x < 100 /\ x' = x + 1
Idle == UNCHANGED x
Next == Tick \/ Idle
Safe == x <= 100
====
"#;
    let progress_cfg = "INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
    let p_dir = tlx_testkit::TempDir::with_spec("por-progress-sweepline", progress_tla, progress_cfg);
    let p_run = tlx_testkit::tlx_default!()
        .check("Progress.tla")
        .args(["-interp", "-optimize", "-noautosymmetry", "-workers", "1", "-stats"])
        .dir(&p_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(p_run.code, 0, "Progress: {}", p_run.text());
    assert!(
        p_run.stdout.contains("sweep-line-progress"),
        "stutter-only stubborn seed must not displace sweep-line-progress:\n{}",
        p_run.text()
    );
    assert!(!p_run.stdout.contains("stubborn-por"), "Progress must not install POR over sweep-line:\n{}", p_run.text());

    // When symmetry permutes action indices, raw sleep masks are disabled and
    // the reported banner mode must say `(stubborn-only)`.
    let disk_tla = include_str!("../../../proofs/por/DiskDiamond.tla");
    let disk_cfg = "CONSTANTS\n  Proc = {p1, p2, p3}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n";
    let sym_dir = tlx_testkit::TempDir::with_spec("por-sym-mode-label", disk_tla, disk_cfg);
    let sym_run = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-interp", "-optimize", "-workers", "1"])
        .dir(&sym_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(sym_run.code, 0, "DiskDiamond sym: {}", sym_run.text());
    assert!(sym_run.stdout.contains("(stubborn-only)"), "action-permuting symmetry must report (stubborn-only):\n{}", sym_run.text());
}

#[test]
fn dump_bypasses_por_with_aligned_reporting_and_headers_and_wake_preserves_reachability() {
    let disk_tla = include_str!("../../../proofs/por/DiskDiamond.tla");
    let disk_cfg = "CONSTANTS\n  Proc = {p1, p2, p3}\n  Disk = {d1, d2}\nINIT Init\nNEXT Next\nINVARIANT Agreement\nCHECK_DEADLOCK FALSE\n";

    // 1. `-interp -optimize -noautosymmetry -dump`: observer disables POR on the
    //    only traversal, so banner, JSON, and dump header must not claim POR.
    let interp_dir = tlx_testkit::TempDir::with_spec("por-dump-interp", disk_tla, disk_cfg);
    let interp_run = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-interp", "-optimize", "-noautosymmetry", "-workers", "1", "-dump", "states", "-stats", "json=stats.json"])
        .dir(&interp_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(interp_run.code, 0, "interp dump: {}", interp_run.text());
    assert!(interp_run.stdout.contains("Optimizations: none applicable."), "interp dump banner:\n{}", interp_run.text());
    assert!(!interp_run.stdout.contains("stubborn-por"), "interp dump must not report bypassed POR:\n{}", interp_run.text());
    assert_eq!(extract_counts(&interp_run.stdout), (883, 343));
    let interp_json = std::fs::read_to_string(interp_dir.join("stats.json")).expect("read stats.json");
    assert!(interp_json.contains(r#""optimizations":[]"#), "interp dump JSON must be empty:\n{interp_json}");
    let interp_dump = std::fs::read_to_string(interp_dir.join("states.dump")).expect("read states.dump");
    assert!(!interp_dump.starts_with("\\*"), "unreduced interp dump must not emit reduced header:\n{interp_dump}");
    assert_eq!(interp_dump.matches("\nState ").count() + usize::from(interp_dump.starts_with("State ")), 343);

    // 2. `-compile -optimize -noautosymmetry -dump`: main search uses POR (85/85),
    //    while the separate dump replay bypasses POR (343 states, no reduced header).
    let comp_dir = tlx_testkit::TempDir::with_spec("por-dump-compile", disk_tla, disk_cfg);
    let comp_run = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-compile", "-optimize", "-noautosymmetry", "-workers", "1", "-dump", "states"])
        .dir(&comp_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(comp_run.code, 0, "compile dump: {}", comp_run.text());
    assert!(comp_run.stdout.contains("stubborn-por ("), "compiled main search must report POR:\n{}", comp_run.text());
    assert_eq!(extract_counts(&comp_run.stdout), (85, 85));
    let comp_dump = std::fs::read_to_string(comp_dir.join("states.dump")).expect("read compile states.dump");
    assert!(
        !comp_dump.starts_with("\\*"),
        "unreduced compile dump replay must not emit reduced header:\n{}",
        &comp_dump[..comp_dump.len().min(200)]
    );
    assert_eq!(comp_dump.matches("\nState ").count() + usize::from(comp_dump.starts_with("State ")), 343);

    // 3. `-compile -optimize -dump` (with autosymmetry): main search uses symmetry + POR,
    //    while dump replay uses symmetry only -> header must label `symmetry`, not `optimization`.
    let comp_sym_dir = tlx_testkit::TempDir::with_spec("por-dump-compile-sym", disk_tla, disk_cfg);
    let comp_sym_run = tlx_testkit::tlx_default!()
        .check("DiskDiamond.tla")
        .args(["-compile", "-optimize", "-workers", "1", "-dump", "states"])
        .dir(&comp_sym_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(comp_sym_run.code, 0, "compile sym dump: {}", comp_sym_run.text());
    assert_eq!(extract_counts(&comp_sym_run.stdout), (30, 20));
    let comp_sym_dump = std::fs::read_to_string(comp_sym_dir.join("states.dump")).expect("read compile sym states.dump");
    let first_line = comp_sym_dump.lines().next().unwrap_or("");
    assert!(
        first_line.contains("symmetry") && !first_line.contains("optimization"),
        "compile+sym dump header must label symmetry only, got: {first_line}"
    );

    // 4. Multi-arrival delta wakeup (`Wake` shape): sleep-only POR preserves all 10
    //    reachable states across -interp 1w and -compile 4w under TLX_PARANOID=1.
    let wake_tla = r#"---- MODULE Wake ----
EXTENDS Naturals
VARIABLES pc, flag
Init == pc = 0 /\ flag = FALSE
Finish == pc = 1 /\ pc' = 2 /\ UNCHANGED flag
SetFlag == flag = FALSE /\ flag' = TRUE /\ UNCHANGED pc
Direct == pc = 0 /\ pc' = 1 /\ UNCHANGED flag
Wait == pc = 0 /\ pc' = 3 /\ UNCHANGED flag
Advance == pc = 3 /\ pc' = 4 /\ UNCHANGED flag
Resume == pc = 4 /\ flag = FALSE /\ pc' = 1 /\ UNCHANGED flag
Next == Finish \/ SetFlag \/ Direct \/ Wait \/ Advance \/ Resume
TypeOK == (pc = 2 => flag \/ ~flag) /\ (flag => pc <= 4)
====
"#;
    let wake_cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let wake_dir = tlx_testkit::TempDir::with_spec("por-wake-reach", wake_tla, wake_cfg);
    for (tier, workers) in [("-interp", "1"), ("-compile", "4")] {
        let run = tlx_testkit::tlx_default!()
            .check("Wake.tla")
            .args([tier, "-optimize", "-noautosymmetry", "-workers", workers])
            .env("TLX_PARANOID", "1")
            .dir(&wake_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "Wake ({tier}): {}", run.text());
        assert!(run.stdout.contains("sleep-sets"), "Wake must activate sleep-sets ({tier}): {}", run.text());
        let (_gen, dist) = extract_counts(&run.stdout);
        assert_eq!(dist, 10, "Wake must visit all 10 reachable states ({tier}): {}", run.text());
    }
}

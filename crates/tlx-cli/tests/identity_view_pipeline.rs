//! End-to-end tests for `ViewKind::IdentityTuple` unblocking across
//! `phase-field-projection`, `unobserved-state-projection`, and
//! `tau-confluence-prioritization`, plus `-tlc` verbatim parity and
//! `OmittingTuple` fail-closed refusal.

use std::time::Duration;

fn run_tlx(name: &str, tla: &str, cfg: &str, extra_args: &[&str]) -> (tlx_testkit::cli::Run, String) {
    let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg);
    let proof_dir = dir.join("proofs");
    let spec_file = format!("{name}.tla");
    let mut args = vec!["check", &spec_file, "-stats", "json=stats.json"];
    args.extend_from_slice(extra_args);
    let run = tlx_testkit::tlx_default!().args(&args).env("TLX_PROOF_DIR", &proof_dir).dir(&dir).timeout(Duration::from_secs(60)).run();
    let stats = std::fs::read_to_string(dir.join("stats.json")).unwrap_or_default();
    (run, stats)
}

#[test]
fn identity_tuple_view_unblocks_phase_field_projection_while_tlc_and_omitting_view_stay_safe() {
    let tla = r#"---- MODULE PhaseIdView ----
EXTENDS Naturals
VARIABLES pc, buf, tag
ctrlVars == <<pc>>
dataVars == <<buf, tag>>
vars == <<ctrlVars, dataVars>>
View == <<vars>>
ReorderedView == <<tag, pc, buf>>
OmitGuardView == <<buf, tag>>

Init == pc = "idle" /\ buf = 0 /\ tag = 0
Start == \E v \in {1, 2, 3} : pc = "idle" /\ pc' = "busy" /\ buf' = v /\ tag' = (tag + 1) % 2
Finish == pc = "busy" /\ buf > 0 /\ pc' = "idle" /\ UNCHANGED <<buf, tag>>
Next == Start \/ Finish
Inv == pc \in {"idle", "busy"} /\ buf \in 0..3 /\ tag \in 0..1
====
"#;

    let base_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let id_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW View\nCHECK_DEADLOCK FALSE\n";
    let reordered_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW ReorderedView\nCHECK_DEADLOCK FALSE\n";
    let omit_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW OmitGuardView\nCHECK_DEADLOCK FALSE\n";

    // Unreduced TLC baseline for both no-VIEW and IdentityTuple VIEW must match identically.
    let (tlc_plain, _) = run_tlx("PhaseIdView", tla, base_cfg, &["-tlc", "-interp"]);
    let (tlc_id, _) = run_tlx("PhaseIdView", tla, id_cfg, &["-tlc", "-interp"]);
    assert_eq!(tlc_plain.code, 0, "{}", tlc_plain.text());
    assert_eq!(tlc_id.code, 0, "{}", tlc_id.text());
    assert_eq!(tlx_testkit::cli::counts(&tlc_plain.stdout), tlx_testkit::cli::counts(&tlc_id.stdout));
    assert!(!tlc_id.stdout.contains("Optimizations: phase-field-projection"), "{}", tlc_id.text());

    // Default mode across `-interp` and `-compile`: nested `View == <<vars>>` and
    // reordered `ReorderedView` unblock `phase-field-projection` identically to no-VIEW.
    for tier in ["-interp", "-compile"] {
        let (no_view, no_view_stats) = run_tlx("PhaseIdView", tla, base_cfg, &[tier]);
        assert_eq!(no_view.code, 0, "{tier}:\n{}", no_view.text());
        assert!(no_view.stdout.contains("Optimizations: phase-field-projection"), "{tier}:\n{}", no_view.text());
        assert!(no_view_stats.contains(r#""name":"phase-field-projection""#), "{no_view_stats}");

        for (label, cfg) in [("nested-identity", id_cfg), ("reordered-identity", reordered_cfg)] {
            let (id_run, id_stats) = run_tlx("PhaseIdView", tla, cfg, &[tier]);
            assert_eq!(id_run.code, 0, "{label} {tier}:\n{}", id_run.text());
            assert!(
                id_run.stdout.contains("Optimizations: phase-field-projection"),
                "{label} {tier}: expected phase-field-projection over IdentityTuple:\n{}",
                id_run.text()
            );
            assert!(id_stats.contains(r#""name":"phase-field-projection""#), "{label} {tier}: {id_stats}");
            assert!(id_stats.contains(r#""scope":"safety""#), "{label} {tier}: {id_stats}");
            assert_eq!(
                tlx_testkit::cli::counts(&id_run.stdout),
                tlx_testkit::cli::counts(&no_view.stdout),
                "{label} {tier}: reduced counts must match no-VIEW"
            );
            assert_ne!(
                tlx_testkit::cli::counts(&id_run.stdout),
                tlx_testkit::cli::counts(&tlc_id.stdout),
                "{label} {tier}: expected genuine state reduction vs -tlc"
            );
        }

        // OmittingTuple that drops guard-live `pc` MUST remain refused!
        let (omit_run, omit_stats) = run_tlx("PhaseIdView", tla, omit_cfg, &[tier]);
        assert_eq!(omit_run.code, 0, "omit {tier}:\n{}", omit_run.text());
        assert!(omit_run.stdout.contains("Optimizations: none applicable."), "omit {tier} must refuse projection:\n{}", omit_run.text());
        assert!(omit_stats.contains(r#""optimizations":[]"#), "omit {tier}: {omit_stats}");
    }
}

#[test]
fn identity_tuple_view_unblocks_unobserved_state_projection() {
    let tla = r#"---- MODULE UnobsIdView ----
EXTENDS Naturals
VARIABLES live, ghost
g1 == <<live>>
g2 == <<ghost>>
vars == <<g1, g2>>
View == <<vars>>
OmitLiveView == <<ghost>>

Init == live = 0 /\ ghost = 0
Next == live' = (live + 1) % 3 /\ ghost' = (ghost + 1) % 4
Inv == live \in 0..2
====
"#;
    let base_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let id_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW View\nCHECK_DEADLOCK FALSE\n";
    let omit_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW OmitLiveView\nCHECK_DEADLOCK FALSE\n";

    let (tlc_id, _) = run_tlx("UnobsIdView", tla, id_cfg, &["-tlc", "-interp"]);
    assert_eq!(tlc_id.code, 0, "{}", tlc_id.text());
    assert!(tlc_id.stdout.contains("12 distinct states found"), "{}", tlc_id.text());

    for tier in ["-interp", "-compile"] {
        let (no_view, _) = run_tlx("UnobsIdView", tla, base_cfg, &[tier]);
        let (id_run, id_stats) = run_tlx("UnobsIdView", tla, id_cfg, &[tier]);
        assert_eq!(no_view.code, 0, "{tier}:\n{}", no_view.text());
        assert_eq!(id_run.code, 0, "{tier}:\n{}", id_run.text());
        assert!(id_run.stdout.contains("Optimizations: unobserved-state-projection"), "{tier}:\n{}", id_run.text());
        assert!(id_run.stdout.contains("3 distinct states found"), "{tier}:\n{}", id_run.text());
        assert_eq!(tlx_testkit::cli::counts(&id_run.stdout), tlx_testkit::cli::counts(&no_view.stdout));
        assert!(id_stats.contains(r#""name":"unobserved-state-projection""#), "{id_stats}");

        // OmittingTuple omitting guard-live `live` must remain refused.
        let (omit_run, _) = run_tlx("UnobsIdView", tla, omit_cfg, &[tier]);
        assert_eq!(omit_run.code, 0, "omit {tier}:\n{}", omit_run.text());
        assert!(omit_run.stdout.contains("Optimizations: none applicable."), "omit {tier}:\n{}", omit_run.text());
    }
}

#[test]
fn identity_tuple_view_unblocks_tau_confluence_prioritization() {
    let tla = r#"---- MODULE ConfIdView ----
EXTENDS Naturals
VARIABLES pc1, pc2, shared
procVars == <<pc1, pc2>>
vars == <<procVars, shared>>
View == <<vars>>
OmitGuardView == <<pc2, shared>>

Init == pc1 = "prep" /\ pc2 = "prep" /\ shared = 0
Prep1 == pc1 = "prep" /\ pc1' = "ready" /\ UNCHANGED <<pc2, shared>>
Prep2 == pc2 = "prep" /\ pc2' = "ready" /\ UNCHANGED <<pc1, shared>>
Commit1 == pc1 = "ready" /\ shared' = (shared + 1) % 2 /\ pc1' = "prep" /\ UNCHANGED pc2
Commit2 == pc2 = "ready" /\ shared' = (shared + 1) % 2 /\ pc2' = "prep" /\ UNCHANGED pc1
Next == Prep1 \/ Prep2 \/ Commit1 \/ Commit2
Inv == shared \in 0..1 /\ pc1 \in {"prep", "ready"} /\ pc2 \in {"prep", "ready"}
====
"#;
    let base_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let id_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW View\nCHECK_DEADLOCK FALSE\n";
    let omit_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW OmitGuardView\nCHECK_DEADLOCK FALSE\n";

    let (tlc_id, _) = run_tlx("ConfIdView", tla, id_cfg, &["-tlc", "-interp"]);
    assert_eq!(tlc_id.code, 0, "{}", tlc_id.text());
    assert!(tlc_id.stdout.contains("8 distinct states found"), "{}", tlc_id.text());

    for tier in ["-interp", "-compile"] {
        let (no_view, _) = run_tlx("ConfIdView", tla, base_cfg, &[tier]);
        let (id_run, id_stats) = run_tlx("ConfIdView", tla, id_cfg, &[tier]);
        assert_eq!(no_view.code, 0, "{tier}:\n{}", no_view.text());
        assert_eq!(id_run.code, 0, "{tier}:\n{}", id_run.text());
        assert!(
            id_run.stdout.contains("Optimizations: tau-confluence-prioritization"),
            "{tier}: expected tau-confluence over IdentityTuple:\n{}",
            id_run.text()
        );
        assert_eq!(tlx_testkit::cli::counts(&id_run.stdout), tlx_testkit::cli::counts(&no_view.stdout));
        assert_ne!(tlx_testkit::cli::counts(&id_run.stdout), tlx_testkit::cli::counts(&tlc_id.stdout));
        assert!(id_stats.contains(r#""name":"tau-confluence-prioritization""#), "{id_stats}");

        // OmittingTuple omitting guard-live `pc1` must refuse tau-confluence.
        let (omit_run, _) = run_tlx("ConfIdView", tla, omit_cfg, &[tier]);
        assert_eq!(omit_run.code, 0, "omit {tier}:\n{}", omit_run.text());
        assert!(omit_run.stdout.contains("Optimizations: none applicable."), "omit {tier}:\n{}", omit_run.text());
    }
}

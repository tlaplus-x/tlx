//! Certified keyed symmetry and refusal of unsupported automatic applications.

use std::time::Duration;

/// Write a spec with constant `Proc = {p1, p2, p3}` into a new directory.
fn spec(body: &str, cfg: &str) -> tlx_testkit::TempDir {
    let dir = tlx_testkit::TempDir::new("autosym");
    std::fs::write(
        dir.join("Spec.tla"),
        format!("---- MODULE Spec ----\nEXTENDS TLC, Naturals, FiniteSets\nCONSTANT Proc\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(dir.join("Spec.cfg"), format!("CONSTANT Proc = {{p1, p2, p3}}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"))
        .unwrap();
    dir
}

/// Run `tlx check Spec.tla` in the default mode (and tier) on `spec(body,
/// cfg)`; `-tlc` and tier flags come with `args`.
fn run(body: &str, cfg: &str, args: &[&str], env: &[(&str, &str)]) -> tlx_testkit::cli::Run {
    let dir = spec(body, cfg);
    tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla"])
        .args(args)
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .envs(env.iter().copied())
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run()
}

const SYMMETRIC: &str =
    "VARIABLE pc\nInit == pc = [p \\in Proc |-> 0]\nNext == \\E p \\in Proc : pc[p] < 2 /\\ pc' = [pc EXCEPT ![p] = @ + 1]\n\
                         Inv == \\A p \\in Proc : pc[p] <= 2";

/// Symmetric for 15 steps (beyond the bounded check's depth 10); then a
/// CHOOSE picks a process.
const DEEP: &str = "VARIABLES n, pc\nInit == n = 0 /\\ pc = [p \\in Proc |-> 0]\n\
                    Next == \\/ n < 15 /\\ n' = n + 1 /\\ UNCHANGED pc\n\
                    \x20       \\/ n = 15 /\\ \\E q \\in Proc : pc[q] = 0 /\\ pc' = [pc EXCEPT ![CHOOSE p \\in Proc : pc[p] = 0] = 1] /\\ UNCHANGED n";

#[test]
fn a_provable_symmetry_is_suggested_under_tlc() {
    let r = run(SYMMETRIC, "INVARIANT Inv", &["-tlc"], &[]);
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(
        r.stdout.contains("Symmetry: Permutations(Proc) is provable for safety checking and not declared; to use it, run without -tlc, or define Perms == Permutations(Proc) and add \"SYMMETRY Perms\" to the cfg."),
        "{}",
        r.text()
    );
    // Nothing is applied: TLC's counts, no Optimizations line.
    assert!(r.stdout.contains("27 distinct states found, 0 states left on queue."), "{}", r.text());
    assert!(!r.stdout.contains("Optimizations"), "{}", r.text());
}

#[test]
fn the_default_mode_applies_connected_keyed_symmetry() {
    for tier in ["-interp", "-compile"] {
        let r = run(SYMMETRIC, "INVARIANT Inv", &[tier], &[]);
        assert_eq!(r.code, 0, "{}", r.text());
        assert!(r.stdout.contains("certificate generated"), "{}", r.text());
        assert!(r.stdout.contains("10 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", r.text());
        assert!(r.stdout.contains("Lean output:"), "{}", r.text());
        assert!(!r.stdout.contains("Symmetry: "), "no suggestion in the default mode: {}", r.text());
    }
    let r = run(SYMMETRIC, "INVARIANT Inv", &["-noautosymmetry"], &[]);
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("Optimizations: none applicable."), "{}", r.text());
    assert!(r.stdout.contains("27 distinct states found, 0 states left on queue."), "{}", r.text());
}

#[test]
fn refused_symmetry_keeps_tlc_trace_length() {
    let inv = "INVARIANT Small\n";
    let body = format!("{SYMMETRIC}\nSmall == Cardinality({{p \\in Proc : pc[p] = 2}}) < 2");
    let tlc = run(&body, inv, &["-tlc"], &[]);
    let reduced = run(&body, inv, &[], &[]);
    assert_eq!(tlc.code, 12, "{}", tlc.text());
    assert_eq!(reduced.code, 12, "{}", reduced.text());
    let states = |t: &str| t.lines().filter(|l| l.starts_with("State ")).count();
    assert_eq!(states(&reduced.stdout), states(&tlc.stdout), "{}\n{}", tlc.text(), reduced.text());
    assert!(reduced.stdout.contains("Error: Invariant Small is violated."), "{}", reduced.text());
}

#[test]
fn temporal_properties_and_output_keep_the_full_search() {
    // Symmetric temporal properties are now certified (`GeneratedTemporalSymmetry`)
    // and reduced in default mode; asymmetric temporal properties and side-effecting
    // output (`PrintT`) remain unreduced.
    let live = "PROPERTY Live\n";
    let sym_body = format!("{SYMMETRIC}\nLive == <>(\\A p \\in Proc : pc[p] >= 0)");
    let sym_dir = spec(&sym_body, live);
    let r = tlx_testkit::tlx_default!().args(["check", "Spec.tla", "-stats"]).dir(&sym_dir).timeout(Duration::from_secs(60)).run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("safety and liveness checks"), "{}", r.text());
    assert!(r.stdout.contains("10 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", r.text());

    let asym_body = format!("{SYMMETRIC}\nLive == <>(pc[CHOOSE p \\in Proc : TRUE] >= 0)");
    let asym_dir = spec(&asym_body, live);
    let r = tlx_testkit::tlx_default!().args(["check", "Spec.tla", "-stats"]).dir(&asym_dir).timeout(Duration::from_secs(60)).run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("Optimizations: none applicable."), "{}", r.text());
    assert!(r.stdout.contains("27 distinct states found, 0 states left on queue."), "{}", r.text());

    let printing = SYMMETRIC.replace("Next == ", "Next == PrintT(1) /\\ ");
    let r = run(&printing, "", &["-stats"], &[]);
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("Optimizations: none applicable."), "{}", r.text());
    assert!(r.text().contains("not applied: the output or results depend on the states explored (PrintT at Spec.tla:"), "{}", r.text());
}

#[test]
fn suggest_checks_every_candidate() {
    let r = run(SYMMETRIC, "INVARIANT Inv", &["-checksymmetry", "-suggest"], &[]);
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("Symmetry: Proc = {p1, p2, p3}: proven: Permutations(Proc); bounded check: no violation"), "{}", r.text());
    assert!(r.stdout.contains("define Perms == Permutations(Proc)"), "{}", r.text());
    let r = run(DEEP, "", &["-checksymmetry", "-suggest", "-symmetrydepth", "20"], &[]);
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("not provable (CHOOSE at Spec.tla:"), "{}", r.text());
    assert!(r.stdout.contains("bounded check: violated"), "{}", r.text());
}

#[test]
fn force_cannot_bypass_the_certificate_gate() {
    let r = run(SYMMETRIC, "INVARIANT Inv", &[], &[("TLX_AUTOSYM_FORCE", "Proc"), ("TLX_SYMMETRY_PARANOID", "1")]);
    assert_eq!(r.code, 0, "{}", r.text());
    // Force changes candidate selection only; the connected proof is still required.
    assert!(r.stdout.contains("10 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", r.text());
    assert!(r.stdout.contains("certificate generated"), "{}", r.text());
}

#[test]
fn certified_symmetry_labels_dumps_and_statistics() {
    let dir = tlx_testkit::TempDir::new("autosym-label");
    std::fs::write(
        dir.join("Spec.tla"),
        format!("---- MODULE Spec ----\nEXTENDS TLC, Naturals, FiniteSets\nCONSTANT Proc\n{SYMMETRIC}\n====\n"),
    )
    .unwrap();
    std::fs::write(dir.join("Spec.cfg"), "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
    let r = tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla", "-noproject", "-dump", "states", "-stats", "json=stats.json", "-tool"])
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .timeout(Duration::from_secs(30))
        .run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("@!@!@STARTMSG 9100:0 @!@!@\nOptimizations: symmetry"), "{}", r.text());
    let dump = std::fs::read_to_string(dir.join("states.dump")).unwrap();
    assert!(dump.starts_with("\\* reduced by symmetry; use -tlc for the full graph\n"), "{dump}");
    let stats = std::fs::read_to_string(dir.join("stats.json")).unwrap();
    assert!(stats.contains(r#""proof":"generated-lean""#), "{stats}");
}

#[test]
fn forcing_a_wrong_candidate_keeps_the_full_search() {
    for tier in ["-interp", "-compile"] {
        let reference = run(DEEP, "", &[tier, "-noautosymmetry"], &[]);
        let forced = run(DEEP, "", &[tier, "-stats"], &[("TLX_AUTOSYM_FORCE", "Proc"), ("TLX_SYMMETRY_PARANOID", "1")]);
        assert_eq!(forced.code, reference.code, "{}", forced.text());
        assert_eq!(tlx_testkit::cli::counts(&forced.stdout), tlx_testkit::cli::counts(&reference.stdout));
        assert!(forced.text().contains("no connected Lean certificate for automatic symmetry"), "{}", forced.text());
    }
}

#[test]
fn refused_symmetry_keeps_counts_across_workers() {
    // A proven group is equivariant: the orbits, and the successors of each,
    // do not depend on which representative a worker schedule picks.
    let counts = |args: &[&str]| {
        let r = run(SYMMETRIC, "INVARIANT Inv", args, &[]);
        assert_eq!(r.code, 0, "{}", r.text());
        tlx_testkit::cli::counts(&r.stdout).iter().map(|s| s.to_string()).collect::<Vec<_>>()
    };
    let one = counts(&["-workers", "1", "-interp"]);
    assert_eq!(one.len(), 2, "{one:?}");
    assert_eq!(counts(&["-workers", "4", "-interp"]), one);
    assert_eq!(counts(&["-workers", "1", "-compile"]), one);
    assert_eq!(counts(&["-workers", "4", "-compile"]), one);
}

#[test]
fn unproved_choice_symmetry_is_refused_in_every_tier() {
    for choose in ["(CHOOSE m \\in msgs : TRUE).val", "LET m == CHOOSE m \\in msgs : TRUE IN m.val"] {
        let body = format!(
            "VARIABLES pc, msgs\nInit == pc = [p \\in Proc |-> 0] /\\ msgs = {{[from |-> p, val |-> v] : p \\in Proc, v \\in {{7, 8}}}}\n\
             Next == \\E p \\in Proc : pc[p] < 2 /\\ pc' = [pc EXCEPT ![p] = @ + 1] /\\ UNCHANGED msgs\n\
             Inv == ({choose}) \\in {{7, 8}}"
        );
        for (tier, env) in [
            ("-interp", vec![]),
            ("-compile", vec![("TLX_PARANOID", "1")]),
            ("-compile", vec![("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
            ("-compile", vec![("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")]),
        ] {
            let r = run(&body, "INVARIANT Inv", &[tier, "-noproject"], &env);
            assert_eq!(r.code, 0, "{}", r.text());
            assert!(!r.stdout.contains("(runtime guard; safety"), "{}", r.text());
            assert!(!r.stdout.contains("(symmetry-reduced)"), "{}", r.text());
            assert!(r.stdout.contains("27 distinct states found"), "{}", r.text());
        }
    }
}

#[test]
fn certified_choice_symmetry_reduces_in_every_tier() {
    for choose in ["(CHOOSE m \\in msgs : TRUE).val", "LET m == CHOOSE m \\in msgs : TRUE IN m.val"] {
        let body = format!(
            "VARIABLES pc, msgs\nInit == pc = [p \\in Proc |-> 0] /\\ msgs = {{[from |-> p, val |-> 7] : p \\in Proc}}\n\
             Next == \\E p \\in Proc : pc[p] < 2 /\\ pc' = [pc EXCEPT ![p] = @ + 1] /\\ UNCHANGED msgs\n\
             Inv == ({choose}) = 7"
        );
        for (tier, env) in [
            ("-interp", vec![("TLX_SYMMETRY_PARANOID", "1")]),
            ("-compile", vec![("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")]),
            ("-compile", vec![("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
            ("-compile", vec![("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")]),
        ] {
            let r = run(&body, "INVARIANT Inv", &[tier, "-noproject"], &env);
            assert_eq!(r.code, 0, "{}", r.text());
            assert!(!r.stdout.contains("(runtime guard; safety"), "{}", r.text());
            assert!(r.stdout.contains("certificate generated"), "{}", r.text());
            assert!(r.stdout.contains("parametric choice-symmetry rule-IR certificate"), "{}", r.text());
            assert!(r.stdout.contains("10 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", r.text());
        }
    }

    // Showcase ChooseSym specification: concrete vs reduced across -interp and -compile, plus counterexample lifting.
    let tla = include_str!("../../../proofs/symmetry/ChooseSym.tla");
    let cfg = include_str!("../../../proofs/symmetry/ChooseSym.cfg");
    let dir = tlx_testkit::TempDir::with_spec("ChooseSym", tla, cfg);
    let tlc =
        tlx_testkit::tlx_default!().args(["check", "ChooseSym.tla", "-tlc", "-interp"]).dir(&dir).timeout(Duration::from_secs(60)).run();
    assert_eq!(tlc.code, 0, "ChooseSym -tlc: {}", tlc.text());
    assert!(tlc.stdout.contains("to use it, run without -tlc"), "ChooseSym -tlc: {}", tlc.text());
    let distinct_of = |stdout: &str| -> u64 {
        stdout
            .lines()
            .find_map(|l| l.split_once(" distinct states found"))
            .and_then(|(prefix, _)| prefix.split_whitespace().last())
            .unwrap()
            .replace(',', "")
            .parse()
            .unwrap()
    };
    let tlc_distinct = distinct_of(&tlc.stdout);
    assert!(tlc_distinct > 20, "expected nontrivial concrete state space, got {tlc_distinct}");

    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "ChooseSym.tla", tier])
            .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
            .env("TLX_PROOF_DIR", dir.join("proofs"))
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(r.code, 0, "ChooseSym {tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: symmetry Permutations(Proc) (certificate generated"), "{}", r.text());
        assert!(r.stdout.contains("parametric choice-symmetry rule-IR certificate"), "{}", r.text());
        let red_distinct = distinct_of(&r.stdout);
        assert!(red_distinct < tlc_distinct, "expected reduction: {red_distinct} < {tlc_distinct}");
    }

    // Counterexample lifting on ChooseSym when TotalVotes <= 5 is checked:
    let bad_tla = tla.replace("TotalVotes <= 6", "TotalVotes <= 5");
    let bad_dir = tlx_testkit::TempDir::with_spec("ChooseSym", &bad_tla, cfg);
    let bad_tlc = tlx_testkit::tlx_default!().args(["check", "ChooseSym.tla", "-tlc", "-interp"]).dir(&bad_dir).run();
    assert_eq!(bad_tlc.code, 12, "{}", bad_tlc.text());
    let bad_len = bad_tlc.stdout.lines().filter(|l| l.starts_with("State ")).count();
    for tier in ["-interp", "-compile"] {
        let bad_red = tlx_testkit::tlx_default!()
            .args(["check", "ChooseSym.tla", tier])
            .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
            .env("TLX_PROOF_DIR", bad_dir.join("proofs"))
            .dir(&bad_dir)
            .run();
        assert_eq!(bad_red.code, 12, "{tier}: {}", bad_red.text());
        assert!(bad_red.stdout.contains("certificate generated"), "{tier}: {}", bad_red.text());
        assert_eq!(bad_red.stdout.lines().filter(|l| l.starts_with("State ")).count(), bad_len, "{tier}: {}", bad_red.text());
    }
}

#[test]
fn unproved_late_choice_keeps_the_original_search() {
    // Projected field value depends on state-dependent process pc values, so
    // ChooseSymCertificate refuses it and the full unreduced search runs.
    let body = "VARIABLES pc, n\nInit == pc = [p \\in Proc |-> 0] /\\ n = 0\n\
        Next == (n < 15 /\\ n' = n + 1 /\\ UNCHANGED pc) \\/ (n = 15 /\\ \\E p \\in Proc : pc[p] = 0 /\\ pc' = [pc EXCEPT ![p] = 1] /\\ UNCHANGED n)\n\
        Inv == (CHOOSE m \\in {[from |-> p, val |-> pc[p]] : p \\in Proc} : TRUE).val = 0";
    for tier in ["-interp", "-compile"] {
        let reference = run(body, "INVARIANT Inv", &[tier, "-noautosymmetry"], &[]);
        let default_run = run(body, "INVARIANT Inv", &[tier], &[("TLX_PARANOID", "1"), ("TLX_PRERUN", "1")]);
        assert_eq!(reference.code, 12, "{}", reference.text());
        assert_eq!(default_run.code, reference.code, "{}", default_run.text());
        let counts = |s: &str| s.lines().find(|s| s.contains("states generated,")).unwrap().to_string();
        assert_eq!(counts(&default_run.stdout), counts(&reference.stdout));
        assert!(!default_run.stdout.contains("(symmetry-reduced)"), "{}", default_run.text());
    }
}

#[test]
fn unproved_choice_does_not_evaluate_extra_candidates() {
    let body = "VARIABLES n, msgs\n\
        Init == n = 0 /\\ msgs = {[flag |-> f, from |-> p, val |-> 7] : f \\in {0, 1}, p \\in Proc}\n\
        Next == n < 16 /\\ n' = n + 1 /\\ UNCHANGED msgs\n\
        Inv == (CHOOSE m \\in msgs : m.flag = 0 \\/ n < 15 \\/ 1 \\div 0 = 0).val = 7";
    for env in [vec![], vec![("TLX_NO_NATIVE", "1")], vec![("TLX_PARANOID", "1")], vec![("TLX_JIT", "only")]] {
        let mut env = env;
        env.extend([("TLX_PRERUN", "1"), ("TLX_PRERUN_REUSE", "0")]);
        let default_run = run(body, "INVARIANT Inv", &["-compile"], &env);
        assert_eq!(default_run.code, 0, "{}", default_run.text());
        assert!(default_run.stdout.contains("17 distinct states found, 0 states left on queue."), "{}", default_run.text());
    }
}

#[test]
fn generated_symmetry_proofs_are_mandatory_and_never_overwritten() {
    let dir = spec(SYMMETRIC, "INVARIANT Inv");
    let proof_dir = dir.join("proofs");
    let run = || tlx_testkit::tlx_default!().args(["check", "Spec.tla", "-interp", "-proofdir"]).arg(&proof_dir).dir(&dir).run();
    let mut printed_paths = Vec::new();
    for _ in 0..2 {
        let r = run();
        assert_eq!(r.code, 0, "{}", r.text());
        assert!(r.stdout.contains("not verified; parametric keyed-symmetry"), "{}", r.text());
        let line = r.stdout.lines().find(|l| l.starts_with("Lean output: ")).unwrap().to_string();
        printed_paths.push(line);
    }
    assert_eq!(printed_paths[0], printed_paths[1], "identical certificates should deduplicate");
    assert!(!dir.join(".tlx-proofs").exists(), "cwd must not be polluted with .tlx-proofs");
    let proofs: Vec<_> = std::fs::read_dir(&proof_dir).unwrap().collect();
    assert_eq!(proofs.len(), 1);
    let text = std::fs::read_to_string(proofs[0].as_ref().unwrap().path().join("Optimization.lean")).unwrap();
    assert!(text.contains("namespace TlxOptimization.GeneratedSymmetry"));
    assert!(text.contains("theorem counterexample_lifts"));

    let blocked = spec(SYMMETRIC, "INVARIANT Inv");
    let blocked_file = blocked.join("blocked-proofs");
    std::fs::write(&blocked_file, "occupied").unwrap();
    let r = tlx_testkit::tlx_default!().args(["check", "Spec.tla", "-interp", "-proofdir"]).arg(&blocked_file).dir(&blocked).run();
    assert_eq!(r.code, 2, "{}", r.text());
    assert!(r.stdout.contains("Cannot write mandatory optimization Lean output"), "{}", r.text());
    assert!(!r.stdout.contains("Computing initial states"), "{}", r.text());
    assert_eq!(std::fs::read_to_string(&blocked_file).unwrap(), "occupied");

    let r = tlx_testkit::tlx_default!().args(["check", "Spec.tla", "-interp"]).env("TLX_PROOF_DIR", &blocked_file).dir(&blocked).run();
    assert_eq!(r.code, 2, "{}", r.text());
    assert!(r.stdout.contains("Cannot write mandatory optimization Lean output"), "{}", r.text());

    let override_dir = blocked.join("override-proofs");
    let r = tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla", "-interp", "-proofdir"])
        .arg(&override_dir)
        .env("TLX_PROOF_DIR", &blocked_file)
        .dir(&blocked)
        .run();
    assert_eq!(r.code, 0, "CLI -proofdir must win over TLX_PROOF_DIR: {}", r.text());
    assert_eq!(std::fs::read_dir(&override_dir).unwrap().count(), 1);
}

#[cfg(unix)]
#[test]
fn read_only_cwd_succeeds_without_polluting_working_directory() {
    use std::os::unix::fs::PermissionsExt;

    let dir = spec(SYMMETRIC, "INVARIANT Inv");
    let cache = tlx_testkit::TempDir::new("autosym-cache");
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o555)).unwrap();
    let r = tlx_testkit::tlx_default!().args(["check", "Spec.tla", "-interp"]).env("TLX_CACHE", cache.path()).dir(&dir).run();
    // Always restore permissions before asserting so TempDir cleanup succeeds.
    std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o755)).unwrap();

    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("10 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", r.text());
    assert!(!dir.join(".tlx-proofs").exists());
    let entries: Vec<_> = std::fs::read_dir(cache.join("proofs")).unwrap().collect();
    assert_eq!(entries.len(), 1);
    let lean = std::fs::read_to_string(entries[0].as_ref().unwrap().path().join("Optimization.lean")).unwrap();
    assert!(lean.contains("namespace TlxOptimization.GeneratedSymmetry"));

    // Without -proofdir, TLX_PROOF_DIR, or TLX_CACHE, an unwritable HOME cache
    // falls back to a private 0700 per-user directory `$TMPDIR/tlx-proofs-<uid>`.
    // Explicitly remove TLX_CACHE because tlx_testkit::cli::scrub preserves it.
    let fake_home = tlx_testkit::TempDir::new("autosym-bad-home");
    std::fs::write(fake_home.join(".cache"), "not a directory").unwrap();
    let fake_tmp = tlx_testkit::TempDir::new("autosym-tmp");
    let r = tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla", "-interp"])
        .env_remove("TLX_CACHE")
        .env("HOME", fake_home.path())
        .env("TMPDIR", fake_tmp.path())
        .dir(&dir)
        .run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(!fake_tmp.join("tlx-proofs").exists(), "must not use shared $TMPDIR/tlx-proofs");
    let fallback_dirs: Vec<_> = std::fs::read_dir(fake_tmp.path())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("tlx-proofs-")))
        .collect();
    assert_eq!(fallback_dirs.len(), 1, "expected one private tlx-proofs-<uid> dir, got {fallback_dirs:?}");
    let fallback_dir = &fallback_dirs[0];
    let meta = std::fs::symlink_metadata(fallback_dir).unwrap();
    assert!(meta.file_type().is_dir());
    assert_eq!(meta.permissions().mode() & 0o777, 0o700, "fallback dir must be private 0700");
    assert_eq!(std::fs::read_dir(fallback_dir).unwrap().count(), 1);

    // A pre-existing fallback directory with loose permissions (0755) must fail closed.
    std::fs::set_permissions(fallback_dir, std::fs::Permissions::from_mode(0o755)).unwrap();
    let loose = tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla", "-interp"])
        .env_remove("TLX_CACHE")
        .env("HOME", fake_home.path())
        .env("TMPDIR", fake_tmp.path())
        .dir(&dir)
        .run();
    std::fs::set_permissions(fallback_dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(loose.code, 2, "loose fallback dir must be refused: {}", loose.text());
    assert!(loose.stdout.contains("Cannot write mandatory optimization Lean output"), "{}", loose.text());

    // A symlink at the fallback path must fail closed.
    std::fs::remove_dir_all(fallback_dir).unwrap();
    let decoy = fake_tmp.join("decoy");
    std::fs::create_dir(&decoy).unwrap();
    std::fs::set_permissions(&decoy, std::fs::Permissions::from_mode(0o700)).unwrap();
    std::os::unix::fs::symlink(&decoy, fallback_dir).unwrap();
    let linked = tlx_testkit::tlx_default!()
        .args(["check", "Spec.tla", "-interp"])
        .env_remove("TLX_CACHE")
        .env("HOME", fake_home.path())
        .env("TMPDIR", fake_tmp.path())
        .dir(&dir)
        .run();
    assert_eq!(linked.code, 2, "symlink fallback dir must be refused: {}", linked.text());
    assert!(linked.stdout.contains("Cannot write mandatory optimization Lean output"), "{}", linked.text());
}

#[test]
fn certified_symmetry_preserves_deadlocks_and_concrete_violations() {
    let body = format!("{SYMMETRIC}\nSmall == \\A p \\in Proc : pc[p] < 2");
    for tier in ["-interp", "-compile"] {
        let bad = run(&body, "INVARIANT Small", &[tier], &[("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")]);
        assert_eq!(bad.code, 12, "{}", bad.text());
        assert!(bad.stdout.contains("certificate generated"), "{}", bad.text());
        assert_eq!(bad.stdout.lines().filter(|l| l.starts_with("State ")).count(), 3, "{}", bad.text());
        let d = spec(SYMMETRIC, "INVARIANT Inv");
        let cfg = std::fs::read_to_string(d.join("Spec.cfg")).unwrap().replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE");
        std::fs::write(d.join("Spec.cfg"), cfg).unwrap();
        let dead = tlx_testkit::tlx_default!().args(["check", "Spec.tla", tier]).env("TLX_PROOF_DIR", d.join("proofs")).dir(&d).run();
        assert_eq!(dead.code, 11, "{}", dead.text());
        assert!(dead.stdout.contains("certificate generated"), "{}", dead.text());
        assert!(dead.stdout.contains("Deadlock reached"), "{}", dead.text());
    }
}

#[test]
fn certified_scalar_slot_and_product_sets_preserve_verdicts_across_tiers() {
    for (name, tla, cfg, group_label, concrete, reduced) in [
        (
            "ScalarSlot",
            include_str!("../../../proofs/symmetry/ScalarSlot.tla"),
            include_str!("../../../proofs/symmetry/ScalarSlot.cfg"),
            "Permutations(Proc)",
            "108 distinct states found",
            "28 distinct states found",
        ),
        (
            "ProductSets",
            include_str!("../../../proofs/symmetry/ProductSets.tla"),
            include_str!("../../../proofs/symmetry/ProductSets.cfg"),
            "Permutations(Client) x Permutations(Server)",
            "39 distinct states found",
            "17 distinct states found",
        ),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg);
        let tlc = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-tlc", "-interp"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(tlc.code, 0, "{name} -tlc: {}", tlc.text());
        assert!(tlc.stdout.contains(concrete), "{name} -tlc: {}", tlc.text());
        assert!(tlc.stdout.contains("to use it, run without -tlc"), "{name} -tlc: {}", tlc.text());

        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{name}.tla"), tier])
                .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
                .env("TLX_PROOF_DIR", dir.join("proofs"))
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(r.code, 0, "{name} {tier}: {}", r.text());
            assert!(
                r.stdout.contains(&format!("Optimizations: symmetry {group_label} (certificate generated")),
                "{name} {tier}: {}",
                r.text()
            );
            assert!(r.stdout.contains(&format!("{reduced}, 0 states left on queue (symmetry-reduced).")), "{name} {tier}: {}", r.text());
            assert!(r.stdout.contains("Lean output:"), "{name} {tier}: {}", r.text());
        }
    }

    // Product group counterexample lifting: violate Cardinality(acked) < 4.
    let bad_tla = include_str!("../../../proofs/symmetry/ProductSets.tla").replace("Cardinality(acked) <= 4", "Cardinality(acked) < 4");
    let bad_cfg = include_str!("../../../proofs/symmetry/ProductSets.cfg");
    let dir = tlx_testkit::TempDir::with_spec("ProductSets", &bad_tla, bad_cfg);
    let tlc = tlx_testkit::tlx_default!().args(["check", "ProductSets.tla", "-tlc", "-interp"]).dir(&dir).run();
    assert_eq!(tlc.code, 12, "{}", tlc.text());
    let tlc_len = tlc.stdout.lines().filter(|l| l.starts_with("State ")).count();
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "ProductSets.tla", tier])
            .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
            .env("TLX_PROOF_DIR", dir.join("proofs"))
            .dir(&dir)
            .run();
        assert_eq!(r.code, 12, "{tier}: {}", r.text());
        assert!(r.stdout.contains("Permutations(Client) x Permutations(Server) (certificate generated"), "{tier}: {}", r.text());
        assert_eq!(r.stdout.lines().filter(|l| l.starts_with("State ")).count(), tlc_len, "{tier}: {}", r.text());
    }
}

const KEYED_SEVEN: &str = include_str!("../../../proofs/symmetry/KeyedSeven.tla");
const KEYED_SEVEN_CFG: &str = include_str!("../../../proofs/symmetry/KeyedSeven.cfg");
const PRODUCT_LARGE: &str = include_str!("../../../proofs/symmetry/ProductLarge.tla");
const PRODUCT_LARGE_CFG: &str = include_str!("../../../proofs/symmetry/ProductLarge.cfg");

#[test]
fn inert_larger_group_does_not_displace_a_productive_smaller_one() {
    // Six workers advance independently (0..=4 each: 15,625 concrete states),
    // while `epoch` stays the all-zero map over seven shards. Every permutation
    // of `Shards` fixes every reachable state, so the larger `7! = 5,040` group
    // reduces nothing; it must not displace the productive `6! = 720` `Workers`
    // group. The reduced search visits one multiset of worker values per orbit:
    // C(10, 4) = 210 states.
    let tla = "---- MODULE Workers ----\nEXTENDS Naturals\nCONSTANTS Workers, Shards\nVARIABLES worker, epoch\n\
        Init == worker = [w \\in Workers |-> 0] /\\ epoch = [s \\in Shards |-> 0]\n\
        Next == \\E w \\in Workers : worker[w] < 4 /\\ worker' = [worker EXCEPT ![w] = @ + 1] /\\ UNCHANGED epoch\n\
        Inv == (\\A w \\in Workers : worker[w] <= 4) /\\ (\\A s \\in Shards : epoch[s] = 0)\n====\n";
    let cfg = "CONSTANTS Workers = {w1, w2, w3, w4, w5, w6}\n          Shards = {s1, s2, s3, s4, s5, s6, s7}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("Workers", tla, cfg);
    let reference = tlx_testkit::tlx_default!()
        .args(["check", "Workers.tla", "-interp", "-noautosymmetry"])
        .dir(&dir)
        .timeout(Duration::from_secs(120))
        .run();
    assert_eq!(reference.code, 0, "{}", reference.text());
    assert!(reference.stdout.contains("15625 distinct states found"), "{}", reference.text());
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "Workers.tla", tier, "-stats"])
            .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
            .env("TLX_PROOF_DIR", dir.join("proofs"))
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(r.code, 0, "{tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: symmetry Permutations(Workers) (certificate generated"), "{tier}: {}", r.text());
        assert!(r.stdout.contains("210 distinct states found, 0 states left on queue (symmetry-reduced)."), "{tier}: {}", r.text());
        assert!(r.text().contains("Shards: not applied"), "{tier}: the inert Shards group must be reported in -stats: {}", r.text());
    }
}

#[test]
fn rejected_states_and_edges_do_not_make_an_inert_group_displace_a_productive_one() {
    // Rejected transitions (by state CONSTRAINT or ACTION_CONSTRAINT) and rejected initial
    // states must not count as movement for group selection: in every variant below, every
    // admitted state has `epochs = [s \in Shards |-> 0]`, so `Shards` (7! = 5,040) is inert
    // on the admitted graph and must not displace `Workers` (6! = 720, 210 distinct states).
    let state_constrained_tla = "---- MODULE Workers ----\nEXTENDS Naturals\nCONSTANTS Workers, Shards\nVARIABLES pc, epochs\n\
        Init == pc = [p \\in Workers |-> 0] /\\ epochs = [s \\in Shards |-> 0]\n\
        Tick == \\E p \\in Workers : pc[p] < 4 /\\ pc' = [pc EXCEPT ![p] = @ + 1] /\\ UNCHANGED epochs\n\
        Rotate == \\E s \\in Shards : epochs[s] = 0 /\\ epochs' = [epochs EXCEPT ![s] = 1] /\\ UNCHANGED pc\n\
        Next == Rotate \\/ Tick\n\
        Bound == \\A s \\in Shards : epochs[s] = 0\n\
        NoRotate == \\A s \\in Shards : epochs'[s] = epochs[s]\n\
        Inv == (\\A p \\in Workers : pc[p] <= 4) /\\ (\\A s \\in Shards : epochs[s] <= 1)\n====\n";
    let init_constrained_tla = "---- MODULE Workers ----\nEXTENDS Naturals\nCONSTANTS Workers, Shards\nVARIABLES pc, epochs\n\
        Init == pc = [p \\in Workers |-> 0]\n\
             /\\ (epochs = [s \\in Shards |-> 0] \\/ (\\E s \\in Shards : epochs = [x \\in Shards |-> IF x = s THEN 1 ELSE 0]))\n\
        Tick == \\E p \\in Workers : pc[p] < 4 /\\ pc' = [pc EXCEPT ![p] = @ + 1] /\\ UNCHANGED epochs\n\
        Next == Tick\n\
        Bound == \\A s \\in Shards : epochs[s] = 0\n\
        Inv == (\\A p \\in Workers : pc[p] <= 4) /\\ (\\A s \\in Shards : epochs[s] <= 1)\n====\n";
    let base_cfg = "CONSTANTS Workers = {w1, w2, w3, w4, w5, w6}\n          Shards = {s1, s2, s3, s4, s5, s6, s7}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (case, tla, extra_cfg) in [
        ("state-constraint", state_constrained_tla, "CONSTRAINT Bound\n"),
        ("action-constraint", state_constrained_tla, "ACTION_CONSTRAINT NoRotate\n"),
        ("init-constraint", init_constrained_tla, "CONSTRAINT Bound\n"),
    ] {
        let cfg = format!("{base_cfg}{extra_cfg}");
        let dir = tlx_testkit::TempDir::with_spec("Workers", tla, &cfg);
        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!()
                .args(["check", "Workers.tla", tier, "-workers", "1", "-stats"])
                .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
                .env("TLX_PROOF_DIR", dir.join("proofs"))
                .dir(&dir)
                .timeout(Duration::from_secs(120))
                .run();
            assert_eq!(r.code, 0, "{case} {tier}: {}", r.text());
            assert!(
                r.stdout.contains("Optimizations: symmetry Permutations(Workers) (certificate generated"),
                "{case} {tier}: {}",
                r.text()
            );
            assert!(
                r.stdout.contains("210 distinct states found, 0 states left on queue (symmetry-reduced)."),
                "{case} {tier}: {}",
                r.text()
            );
            assert!(
                r.text().contains("Shards: not applied"),
                "{case} {tier}: the inert Shards group must be reported in -stats: {}",
                r.text()
            );
        }
    }
}

#[test]
fn large_disjoint_products_certify_and_reduce_across_tiers() {
    // `S_7` (order 5,040) and a `4! x 4! x 3! = 3,456` product are above the
    // old 720-element application bound; both must certify and reduce in the
    // interpreter and in the compiled tier (which fingerprints the encoded
    // state by value for groups above its plan cache and must agree).
    for (name, tla, cfg, group, concrete, reduced) in [
        ("KeyedSeven", KEYED_SEVEN, KEYED_SEVEN_CFG, "Permutations(Proc)", "2187 distinct states found", "36 distinct states found"),
        (
            "ProductLarge",
            PRODUCT_LARGE,
            PRODUCT_LARGE_CFG,
            "Permutations(K) x Permutations(V) x Permutations(T)",
            "2048 distinct states found",
            "100 distinct states found",
        ),
    ] {
        let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg);
        let tlc = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-tlc", "-interp"])
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(tlc.code, 0, "{name} -tlc: {}", tlc.text());
        assert!(tlc.stdout.contains(concrete), "{name} -tlc: {}", tlc.text());
        assert!(tlc.stdout.contains("to use it, run without -tlc"), "{name} -tlc: {}", tlc.text());

        let reference = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-interp", "-noautosymmetry"])
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(reference.code, 0, "{name} reference: {}", reference.text());
        assert!(reference.stdout.contains(concrete), "{name} reference: {}", reference.text());

        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{name}.tla"), tier])
                .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
                .env("TLX_PROOF_DIR", dir.join("proofs"))
                .dir(&dir)
                .timeout(Duration::from_secs(120))
                .run();
            assert_eq!(r.code, 0, "{name} {tier}: {}", r.text());
            assert!(r.stdout.contains(&format!("Optimizations: symmetry {group} (certificate generated")), "{name} {tier}: {}", r.text());
            assert!(r.stdout.contains(&format!("{reduced}, 0 states left on queue (symmetry-reduced).")), "{name} {tier}: {}", r.text());
            assert!(r.stdout.contains("Lean output:"), "{name} {tier}: {}", r.text());
        }
    }
}

#[test]
fn groups_above_the_certificate_bound_are_not_applied() {
    // `S_8` has order 40,320, above both the seven-model-value factor bound and
    // the 5,040 product bound; it must stay unreduced (with the reason in
    // `-stats`) and must not be silently truncated to a smaller permutation.
    let tla = "---- MODULE Eight ----\nEXTENDS Naturals\nCONSTANT Proc\nVARIABLE pc\n\
        Init == pc = [p \\in Proc |-> 0]\n\
        Next == \\E p \\in Proc : pc[p] < 1 /\\ pc' = [pc EXCEPT ![p] = 1]\n\
        Inv == \\A p \\in Proc : pc[p] <= 1\n====\n";
    let cfg = "CONSTANT Proc = {p1, p2, p3, p4, p5, p6, p7, p8}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("Eight", tla, cfg);
    let r = tlx_testkit::tlx_default!()
        .args(["check", "Eight.tla", "-interp", "-stats"])
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(r.stdout.contains("Optimizations: none applicable."), "{}", r.text());
    assert!(!r.stdout.contains("(symmetry-reduced)"), "{}", r.text());
    assert!(r.stdout.contains("256 distinct states found"), "{}", r.text());
    assert!(r.text().contains("Proc: not applied (the group would have more than 5040 elements)"), "{}", r.text());
}

#[test]
fn large_group_counterexamples_and_deadlocks_are_preserved() {
    // A violation reachable in the first step must lift a concrete trace of the
    // same length through the reduced S_7 search in both tiers.
    let bad = KEYED_SEVEN.replace(r"Inv == \A p \in Proc : pc[p].n <= Limit", r"Inv == \A p \in Proc : pc[p].n < Limit");
    let dir = tlx_testkit::TempDir::with_spec("KeyedSeven-ceed", &bad, KEYED_SEVEN_CFG);
    let tlc = tlx_testkit::tlx_default!().args(["check", "KeyedSeven.tla", "-tlc", "-interp"]).dir(&dir).run();
    assert_eq!(tlc.code, 12, "{}", tlc.text());
    let tlc_len = tlc.stdout.lines().filter(|l| l.starts_with("State ")).count();
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "KeyedSeven.tla", tier])
            .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
            .env("TLX_PROOF_DIR", dir.join("proofs"))
            .dir(&dir)
            .run();
        assert_eq!(r.code, 12, "{tier}: {}", r.text());
        assert!(r.stdout.contains("Permutations(Proc) (certificate generated"), "{tier}: {}", r.text());
        assert_eq!(r.stdout.lines().filter(|l| l.starts_with("State ")).count(), tlc_len, "{tier}: {}", r.text());
    }

    // Removing `Finish` leaves the all-done state without successors; the
    // reduced search must still report its deadlock.
    let dead = KEYED_SEVEN.replace(r"Next == \E p \in Proc : Advance(p) \/ Finish(p)", r"Next == \E p \in Proc : Advance(p)");
    let dead_cfg = KEYED_SEVEN_CFG.replace("CHECK_DEADLOCK FALSE", "CHECK_DEADLOCK TRUE");
    let dir = tlx_testkit::TempDir::with_spec("KeyedSeven-deadlock", &dead, &dead_cfg);
    let tlc = tlx_testkit::tlx_default!().args(["check", "KeyedSeven.tla", "-tlc", "-interp"]).dir(&dir).run();
    assert_eq!(tlc.code, 11, "{}", tlc.text());
    assert!(tlc.stdout.contains("Deadlock reached"), "{}", tlc.text());
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "KeyedSeven.tla", tier])
            .envs([("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])
            .env("TLX_PROOF_DIR", dir.join("proofs"))
            .dir(&dir)
            .run();
        assert_eq!(r.code, 11, "{tier}: {}", r.text());
        assert!(r.stdout.contains("Permutations(Proc) (certificate generated"), "{tier}: {}", r.text());
        assert!(r.stdout.contains("Deadlock reached"), "{tier}: {}", r.text());
    }
}

#[test]
fn ambiguous_membership_and_mixed_map_nested_except_refuse_autosym_and_find_violations() {
    // 1. ScalarSlot membership combined with extra primed equalities (`x' \in Proc /\ x' = x /\ x' = Pick`)
    //    must refuse automatic symmetry and report the exact same violation as `-noautosymmetry`.
    let membership_body = "VARIABLES x, flag\n\
        Pick == CHOOSE q \\in Proc : flag \\/ q /= (CHOOSE r \\in Proc : TRUE)\n\
        Init == x \\in Proc /\\ flag = FALSE\n\
        Next == (x' \\in Proc /\\ x' = x /\\ x' = Pick /\\ flag' = TRUE) \\/ UNCHANGED <<x, flag>>\n\
        Inv == ~flag";
    let states = |t: &str| t.lines().filter(|l| l.starts_with("State ")).count();
    for tier in ["-interp", "-compile"] {
        let reference = run(membership_body, "INVARIANT Inv", &[tier, "-noautosymmetry"], &[]);
        let default_run = run(membership_body, "INVARIANT Inv", &[tier], &[]);
        assert_eq!(reference.code, 12, "membership {tier} ref: {}", reference.text());
        assert_eq!(default_run.code, 12, "membership {tier} default: {}", default_run.text());
        assert!(!default_run.stdout.contains("(symmetry-reduced)"), "membership {tier} must refuse symmetry: {}", default_run.text());
        assert!(default_run.stdout.contains("Error: Invariant Inv is violated."), "{}", default_run.text());
        assert_eq!(states(&default_run.stdout), states(&reference.stdout));
        assert_eq!(tlx_testkit::cli::counts(&default_run.stdout), tlx_testkit::cli::counts(&reference.stdout));
    }

    // 2. MixedMap fixed-entry nested EXCEPT whose inner index depends on a process vs CHOOSE
    //    must refuse automatic symmetry and report the violation of `m["fixed"][2] = 0`.
    //    (Homogeneous `<<0, 0>>` payload ensures `m` classifies as `VarShape::MixedMap`.)
    let mixed_body = "VARIABLE m\n\
        Pick == CHOOSE q \\in Proc : TRUE\n\
        Init == m = [x \\in Proc \\cup {\"fixed\"} |-> <<0, 0>>]\n\
        Next == \\E p \\in Proc :\n\
                  \\/ m[p][1] = 0 /\\ m' = [m EXCEPT ![p] = <<1, 0>>]\n\
                  \\/ m[p][1] = 1 /\\ m' = [m EXCEPT ![\"fixed\"][IF p = Pick THEN 1 ELSE 2] = 1]\n\
        Inv == m[\"fixed\"][2] = 0";
    for tier in ["-interp", "-compile"] {
        let reference = run(mixed_body, "INVARIANT Inv", &[tier, "-noautosymmetry"], &[]);
        let default_run = run(mixed_body, "INVARIANT Inv", &[tier], &[]);
        assert_eq!(reference.code, 12, "mixed {tier} ref: {}", reference.text());
        assert_eq!(default_run.code, 12, "mixed {tier} default: {}", default_run.text());
        assert!(!default_run.stdout.contains("(symmetry-reduced)"), "mixed {tier} must refuse symmetry: {}", default_run.text());
        assert!(default_run.stdout.contains("Error: Invariant Inv is violated."), "{}", default_run.text());
        assert_eq!(states(&default_run.stdout), states(&reference.stdout));
        assert_eq!(tlx_testkit::cli::counts(&default_run.stdout), tlx_testkit::cli::counts(&reference.stdout));
    }
}

#[test]
fn multi_group_subset_search_picks_largest_order_despite_many_small_sets() {
    // 12 disjoint 2-element sets (whose subsets exceed the 1,024-subset budget if enumerated
    // before sorting) followed by two 4-element sets `Big1` and `Big2`: the largest product
    // `2^3 * 24 * 24 = 4,608` stays `<= 5,040`, while a fourth order-2 factor would exceed it.
    let dir = tlx_testkit::TempDir::new("autosym-many-groups");
    let mut const_names = Vec::new();
    let mut cfg_lines = Vec::new();
    let mut init_parts = Vec::new();
    let mut var_names = Vec::new();
    for i in 1..=12 {
        let cname = format!("S{i}");
        let vname = format!("x{i}");
        const_names.push(cname.clone());
        var_names.push(vname.clone());
        cfg_lines.push(format!("CONSTANT {cname} = {{s{i}a, s{i}b}}"));
        init_parts.push(format!("{vname} = [p \\in {cname} |-> 0]"));
    }
    for (j, cname) in [(1, "Big1"), (2, "Big2")] {
        let vname = format!("b{j}");
        const_names.push(cname.into());
        var_names.push(vname.clone());
        cfg_lines.push(format!("CONSTANT {cname} = {{g{j}a, g{j}b, g{j}c, g{j}d}}"));
        init_parts.push(format!("{vname} = [p \\in {cname} |-> 0]"));
    }
    let tla = format!(
        "---- MODULE ManyGroups ----\nEXTENDS Naturals\nCONSTANTS {}\nVARIABLES {}\n\
         Init == {}\n\
         Next == (\\E p \\in Big1 : b1[p] < 1 /\\ b1' = [b1 EXCEPT ![p] = 1] /\\ UNCHANGED <<{}, b2>>)\n\
                 \\/ (\\E q \\in Big2 : b2[q] < 1 /\\ b2' = [b2 EXCEPT ![q] = 1] /\\ UNCHANGED <<{}, b1>>)\n\
         Inv == (\\A p \\in Big1 : b1[p] <= 1) /\\ (\\A q \\in Big2 : b2[q] <= 1)\n====\n",
        const_names.join(", "),
        var_names.join(", "),
        init_parts.join(" /\\ "),
        (1..=12).map(|i| format!("x{i}")).collect::<Vec<_>>().join(", "),
        (1..=12).map(|i| format!("x{i}")).collect::<Vec<_>>().join(", "),
    );
    let cfg = format!("{}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n", cfg_lines.join("\n"));
    std::fs::write(dir.join("ManyGroups.tla"), tla).unwrap();
    std::fs::write(dir.join("ManyGroups.cfg"), cfg).unwrap();

    let r = tlx_testkit::tlx_default!()
        .args(["check", "ManyGroups.tla", "-interp", "-noproject"])
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(
        r.stdout.contains(
            "Optimizations: symmetry Permutations(S1) x Permutations(S2) x Permutations(S3) x Permutations(Big1) x Permutations(Big2) (certificate generated"
        ),
        "expected order-4,608 product S1 x S2 x S3 x Big1 x Big2, got:\n{}",
        r.text()
    );
    assert!(r.stdout.contains("25 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", r.text());
}

#[test]
fn multi_group_attainable_order_beats_greedy_prefix_truncation() {
    // 20 disjoint 3-element sets (`C(20,3) = 1,140` order-216 prefixes) and 4 disjoint
    // 2-element sets (`2^4 = 16`): `6^3 * 2^4 = 3,456` fits `<= 5,040` and beats the greedy
    // prefix `6^4 * 2 = 2,592`.
    let dir = tlx_testkit::TempDir::new("autosym-attainable-order");
    let mut const_names = Vec::new();
    let mut cfg_lines = Vec::new();
    let mut init_parts = Vec::new();
    let mut var_names = Vec::new();
    for i in 1..=20 {
        let cname = format!("T{i}");
        let vname = format!("t{i}");
        const_names.push(cname.clone());
        var_names.push(vname.clone());
        cfg_lines.push(format!("CONSTANT {cname} = {{t{i}a, t{i}b, t{i}c}}"));
        init_parts.push(format!("{vname} = [p \\in {cname} |-> 0]"));
    }
    for j in 1..=4 {
        let cname = format!("P{j}");
        let vname = format!("p{j}");
        const_names.push(cname.clone());
        var_names.push(vname.clone());
        cfg_lines.push(format!("CONSTANT {cname} = {{p{j}a, p{j}b}}"));
        init_parts.push(format!("{vname} = [p \\in {cname} |-> 0]"));
    }
    let tla = format!(
        "---- MODULE AttainableOrder ----\nEXTENDS Naturals\nCONSTANTS {}\nVARIABLES {}\n\
         Init == {}\n\
         Next == UNCHANGED <<{}>>\n\
         Inv == TRUE\n====\n",
        const_names.join(", "),
        var_names.join(", "),
        init_parts.join(" /\\ "),
        var_names.join(", "),
    );
    let cfg = format!("{}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n", cfg_lines.join("\n"));
    std::fs::write(dir.join("AttainableOrder.tla"), tla).unwrap();
    std::fs::write(dir.join("AttainableOrder.cfg"), cfg).unwrap();

    let r = tlx_testkit::tlx_default!()
        .args(["check", "AttainableOrder.tla", "-interp"])
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(r.code, 0, "{}", r.text());
    assert!(
        r.stdout.contains(
            "Optimizations: symmetry Permutations(T1) x Permutations(T2) x Permutations(T3) x Permutations(P1) x Permutations(P2) x Permutations(P3) x Permutations(P4) (certificate generated"
        ),
        "expected order-3,456 product T1 x T2 x T3 x P1 x P2 x P3 x P4 (not the greedy 2,592), got:\n{}",
        r.text()
    );
}

#[test]
fn choose_record_payload_preserves_integer_field_alongside_key_comparison() {
    // End-to-end verification: `[n |-> 7, same |-> (p = owner)]` must preserve `n = 7`
    // under certified CHOOSE symmetry in both `-interp` and `-compile`.
    let body = "\
        VARIABLE owner, info\n\
        Init == owner \\in Proc /\\ info = [p \\in Proc |-> [n |-> 7, same |-> FALSE]]\n\
        Next == owner' = (CHOOSE x \\in Proc : x = owner) /\\ info' = [p \\in Proc |-> [n |-> 7, same |-> (p = owner)]]\n\
        Inv == \\A p \\in Proc : info[p].n = 7 /\\ (info[p].same => (p = owner))";
    for tier in ["-interp", "-compile"] {
        let r = run(body, "INVARIANT Inv", &[tier], &[]);
        assert_eq!(r.code, 0, "{tier}: {}", r.text());
        assert!(r.stdout.contains("(symmetry-reduced)"), "{tier} should certify CHOOSE symmetry: {}", r.text());
    }
}

#[test]
fn budget_fallback_recovers_certifiable_product_behind_uncertifiable_proven_sets() {
    // 15 disjoint order-2 proven candidate sets (`S1..S15`, `C(15, 9) = 5,005 > 1,024`
    // order-512 products). `S1..S13` occur in state through symmetric tuple-set constants
    // `T{i} = {<<u{i}a, u{i}b>>, <<u{i}b, u{i}a>>}` so `autosym::analyze` proves all 15 full order-2
    // groups, while every product containing any `S1..S13` fails certificate lowering. After the 1,024
    // primary attempts expire on order-512 products, the fallback must still recover the full
    // order-4 product `Permutations(S14) x Permutations(S15)` (not `None` and not order-2 `S14` alone).
    let dir = tlx_testkit::TempDir::new("autosym-budget-product-fallback");
    let mut const_names = Vec::new();
    let mut cfg_lines = Vec::new();
    let mut tuple_refs = Vec::new();
    for i in 1..=13 {
        let sname = format!("S{i}");
        let tname = format!("T{i}");
        const_names.push(sname.clone());
        const_names.push(tname.clone());
        cfg_lines.push(format!("CONSTANT {sname} = {{u{i}a, u{i}b}}"));
        cfg_lines.push(format!("CONSTANT {tname} = {{<<u{i}a, u{i}b>>, <<u{i}b, u{i}a>>}}"));
        tuple_refs.push(tname);
    }
    for i in 14..=15 {
        let sname = format!("S{i}");
        const_names.push(sname.clone());
        cfg_lines.push(format!("CONSTANT {sname} = {{u{i}a, u{i}b}}"));
    }
    let tla = format!(
        "---- MODULE BudgetProductFallback ----\nEXTENDS Naturals\nCONSTANTS {}\nVARIABLES aux, m14, m15\n\
         Init == aux = <<{}>> /\\ m14 = [p \\in S14 |-> 0] /\\ m15 = [q \\in S15 |-> 0]\n\
         Next ==\n\
           \\/ \\E p \\in S14 : m14[p] = 0 /\\ m14' = [m14 EXCEPT ![p] = 1] /\\ UNCHANGED <<aux, m15>>\n\
           \\/ \\E q \\in S15 : m15[q] = 0 /\\ m15' = [m15 EXCEPT ![q] = 1] /\\ UNCHANGED <<aux, m14>>\n\
         Inv == (\\A p \\in S14 : m14[p] <= 1) /\\ (\\A q \\in S15 : m15[q] <= 1)\n====\n",
        const_names.join(", "),
        tuple_refs.join(", "),
    );
    let cfg = format!("{}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n", cfg_lines.join("\n"));
    std::fs::write(dir.join("BudgetProductFallback.tla"), tla).unwrap();
    std::fs::write(dir.join("BudgetProductFallback.cfg"), cfg).unwrap();

    let r = tlx_testkit::tlx_default!()
        .args(["check", "BudgetProductFallback.tla", "-interp", "-noproject", "-stats"])
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(r.code, 0, "{}", r.text());
    for i in 1..=15 {
        assert!(r.text().contains(&format!("S{i}: proven Permutations(S{i})")), "S{i} must be proven eligible:\n{}", r.text());
    }
    assert!(
        r.stdout.contains("Optimizations: symmetry Permutations(S14) x Permutations(S15) (certificate generated"),
        "expected order-4 fallback product Permutations(S14) x Permutations(S15), got:\n{}",
        r.text()
    );
    assert!(r.stdout.contains("9 distinct states found, 0 states left on queue (symmetry-reduced)."), "{}", r.text());
}

#[test]
fn tlc_advice_finds_certifiable_group_behind_pinned_order_720_candidate() {
    // `Big` has 6 movable elements (`6! = 720`) plus 1 pinned element (`b7`), so `!Big.full()`
    // even though `an.select(720)` greedily consumes the entire 720 budget on `Big` alone.
    // Both `-tlc` advice and default-mode `apply` must still find and certify `Permutations(Small)`.
    let dir = tlx_testkit::TempDir::new("autosym-tlc-advice-pinned-big");
    let tla = "\
---- MODULE PinnedBigAdvice ----
EXTENDS Naturals
CONSTANTS Big, Pin, Small
VARIABLES bset, smap
Init == bset = Big \\ {Pin} /\\ smap = [p \\in Small |-> 0]
Next == \\E p \\in Small : smap[p] = 0 /\\ smap' = [smap EXCEPT ![p] = 1] /\\ UNCHANGED bset
Inv == \\A p \\in Small : smap[p] <= 1
====
";
    let cfg = "\
CONSTANT Big = {b1, b2, b3, b4, b5, b6, b7}
CONSTANT Pin = b7
CONSTANT Small = {s1, s2}
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANT Inv
";
    std::fs::write(dir.join("PinnedBigAdvice.tla"), tla).unwrap();
    std::fs::write(dir.join("PinnedBigAdvice.cfg"), cfg).unwrap();

    let tlc = tlx_testkit::tlx_default!()
        .args(["check", "PinnedBigAdvice.tla", "-tlc", "-interp"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "{}", tlc.text());
    assert!(
        tlc.stdout.contains("run without -tlc to use Permutations(Small)."),
        "expected -tlc advice to name certified subset Permutations(Small):\n{}",
        tlc.text()
    );

    let def = tlx_testkit::tlx_default!()
        .args(["check", "PinnedBigAdvice.tla", "-interp", "-noproject"])
        .env("TLX_PROOF_DIR", dir.join("proofs"))
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(def.code, 0, "{}", def.text());
    assert!(
        def.stdout.contains("Optimizations: symmetry Permutations(Small) (certificate generated"),
        "expected default mode to apply Permutations(Small):\n{}",
        def.text()
    );
}

#[test]
fn absent_non_model_except_key_on_untyped_model_map_reduces_in_both_tiers() {
    // `[m EXCEPT ![0] = 0]` on `m = [p \in Proc |-> p]` leaves `m`
    // unchanged at runtime without error and certifies automatic symmetry in `-interp` and `-compile`.
    let body = "\
        VARIABLES m, c\n\
        Init == m = [p \\in Proc |-> p] /\\ c \\in Proc\n\
        Next == m' = [m EXCEPT ![0] = 0] /\\ \\E p \\in Proc : c' = p\n\
        Inv == \\A p \\in Proc : m[p] = p";
    for (tier, env) in [("-interp", vec![]), ("-compile", vec![("TLX_PARANOID", "1")])] {
        let r = run(body, "INVARIANT Inv", &[tier], &env);
        assert_eq!(r.code, 0, "{tier}: {}", r.text());
        assert!(r.stdout.contains("1 distinct states found, 0 states left on queue (symmetry-reduced)."), "{tier}: {}", r.text());
    }
}

#[test]
fn subseteq_assign_and_empty_map_except_guard_behave_soundly_in_both_tiers() {
    // 1. `s \subseteq Proc /\ m = [p \in s |-> p]` with unguarded `\E p \in Proc : m' = [m EXCEPT ![p] = p]`
    //    must refuse automatic symmetry in both tiers and match `-noautosymmetry`.
    let unsafe_body = "\
        VARIABLES s, m\n\
        Init == s \\subseteq Proc /\\ m = [p \\in s |-> p]\n\
        Next == \\E p \\in Proc : s' = s /\\ m' = [m EXCEPT ![p] = p]\n\
        Inv == m = [p \\in s |-> p]";
    for tier in ["-interp", "-compile"] {
        let r = run(unsafe_body, "INVARIANT Inv", &[tier], &[]);
        let base = run(unsafe_body, "INVARIANT Inv", &[tier, "-noautosymmetry"], &[]);
        assert!(!r.stdout.contains("(symmetry-reduced)"), "{tier} must refuse symmetry: {}", r.text());
        assert!(r.stdout.contains("Optimizations: none applicable."), "{tier}: {}", r.text());
        assert_eq!(r.code, base.code, "{tier} exit code mismatch vs -noautosymmetry");
    }

    // 2. Guarding `EXCEPT` with `\E p \in DOMAIN m` proves `m` non-empty and `s' \subseteq Proc`
    //    certifies and reduces cleanly across `-interp` and `-compile` (`TLX_PARANOID=1`).
    let safe_body = "\
        VARIABLES s, m\n\
        Init == s \\subseteq Proc /\\ m = [p \\in s |-> p]\n\
        Next == (\\E p \\in DOMAIN m : s' = s /\\ m' = [m EXCEPT ![p] = p]) \\/ (s' \\subseteq Proc /\\ m' = [p \\in s' |-> p])\n\
        Inv == m = [p \\in s |-> p]";
    for (tier, env) in [("-interp", vec![]), ("-compile", vec![("TLX_PARANOID", "1"), ("TLX_SYMMETRY_PARANOID", "1")])] {
        let r = run(safe_body, "INVARIANT Inv", &[tier], &env);
        assert_eq!(r.code, 0, "{tier}: {}", r.text());
        assert!(r.stdout.contains("4 distinct states found, 0 states left on queue (symmetry-reduced)."), "{tier}: {}", r.text());
    }
}

#[test]
fn pinned_choose_and_asymmetric_init_do_not_crash_or_suggest_invalid_symmetry() {
    // S-3 (`Bug2`): `Leader = p1` breaks `Proc = {p1, p2}` in `Init`, while `Next`
    // has an unused `CHOOSE`. Must neither crash with exit 101 in default mode nor
    // print a false `SYMMETRY` suggestion under `-tlc`.
    let bug2_dir = tlx_testkit::TempDir::with_spec(
        "Bug2",
        "---- MODULE Bug2 ----\n\
         CONSTANT Proc, Leader\n\
         VARIABLE owner\n\
         Ignore(x) == TRUE\n\
         Init == owner = Leader\n\
         Next == Ignore(CHOOSE p \\in Proc : TRUE) /\\ (\\E q \\in Proc : owner' = q)\n\
         Inv == owner \\in Proc\n\
         ====\n",
        "CONSTANT Proc = {p1, p2}\nCONSTANT Leader = p1\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let tlc = tlx_testkit::tlx_default!().args(["check", "Bug2.tla", "-tlc", "-interp"]).dir(&bug2_dir).run();
    assert_eq!(tlc.code, 0, "Bug2 -tlc: {}", tlc.text());
    assert!(!tlc.stdout.contains("Symmetry: "), "Bug2 -tlc must not suggest invalid SYMMETRY:\n{}", tlc.text());
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "Bug2.tla", tier])
            .env("TLX_PROOF_DIR", bug2_dir.join("proofs"))
            .dir(&bug2_dir)
            .run();
        assert_eq!(r.code, 0, "Bug2 {tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: none applicable."), "Bug2 {tier}: {}", r.text());
        assert!(!r.stdout.contains("(symmetry-reduced)"), "Bug2 {tier}: {}", r.text());
        assert!(r.stdout.contains("2 distinct states found, 0 states left on queue."), "Bug2 {tier}: {}", r.text());
    }

    // Asymmetric `Init` via `CHOOSE` (with no pinning `CONSTANT`): `promote_certified_choices`
    // must require `ChooseSymCertificate` (which rejects asymmetric `Init`), never falling
    // back to `KeyedCertificate` (which omits `Init` equivariance).
    let asym_init = "VARIABLE owner\n\
        Ignore(x) == TRUE\n\
        Init == owner = (CHOOSE p \\in Proc : TRUE)\n\
        Next == Ignore(CHOOSE p \\in Proc : TRUE) /\\ (\\E q \\in Proc : owner' = q)\n\
        Inv == owner \\in Proc";
    let tlc = run(asym_init, "INVARIANT Inv", &["-tlc", "-interp"], &[]);
    assert_eq!(tlc.code, 0, "asym_init -tlc: {}", tlc.text());
    assert!(!tlc.stdout.contains("Symmetry: "), "asym_init -tlc must not suggest invalid SYMMETRY:\n{}", tlc.text());
    for tier in ["-interp", "-compile"] {
        let r = run(asym_init, "INVARIANT Inv", &[tier], &[]);
        assert_eq!(r.code, 0, "asym_init {tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: none applicable."), "asym_init {tier}: {}", r.text());
        assert!(!r.stdout.contains("(symmetry-reduced)"), "asym_init {tier}: {}", r.text());
    }
}

#[test]
fn choose_does_not_mask_non_choose_breakers() {
    // A certifiable `CHOOSE` earlier in `Next` must not mask a later `Max(Proc)` breaker.
    let dir = tlx_testkit::TempDir::with_spec(
        "MultiBreaker",
        "---- MODULE MultiBreaker ----\n\
         EXTENDS Naturals, FiniteSetsExt\n\
         CONSTANT Proc\n\
         VARIABLES pc, msgs\n\
         Ignore(x) == TRUE\n\
         Init == pc = [p \\in Proc |-> 0] /\\ msgs = {[from |-> p, val |-> 7] : p \\in Proc}\n\
         Next == (CHOOSE m \\in msgs : TRUE).val = 7\n\
                 /\\ Ignore(Max(Proc))\n\
                 /\\ \\E p \\in Proc : pc[p] < 1 /\\ pc' = [pc EXCEPT ![p] = 1] /\\ UNCHANGED msgs\n\
         Inv == (CHOOSE m \\in msgs : TRUE).val = 7\n\
         ====\n",
        "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let tlc = tlx_testkit::tlx_default!().args(["check", "MultiBreaker.tla", "-tlc", "-interp"]).dir(&dir).run();
    assert_eq!(tlc.code, 0, "MultiBreaker -tlc: {}", tlc.text());
    assert!(!tlc.stdout.contains("Symmetry: "), "MultiBreaker -tlc must not suggest SYMMETRY:\n{}", tlc.text());
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "MultiBreaker.tla", tier, "-stats"])
            .env("TLX_PROOF_DIR", dir.join("proofs"))
            .dir(&dir)
            .run();
        assert_eq!(r.code, 0, "MultiBreaker {tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: none applicable."), "MultiBreaker {tier}: {}", r.text());
        assert!(!r.stdout.contains("(symmetry-reduced)"), "MultiBreaker {tier}: {}", r.text());
        assert!(r.text().contains("Proc: not provable (Max at "), "expected Max breaker in stats:\n{}", r.text());
    }
}

#[test]
fn symcheck_error_refuses_automatic_symmetry_and_runs_unreduced() {
    // 1. S-1 (`SVG!NodeOfRingNetwork` bundled strict override): evaluation error in an unused
    //    argument on a permuted initial state must never be erased or swallowed by `autosym`,
    //    and must exit 75 in default mode.
    let strict_dir = tlx_testkit::TempDir::with_spec(
        "StrictSymErr",
        "---- MODULE StrictSymErr ----\n\
         EXTENDS Naturals, SVG\n\
         CONSTANT Proc\n\
         VARIABLE owner\n\
         Init == owner \\in Proc\n\
         Next == owner' \\in Proc\n\
         Inv == \\E p \\in Proc : p = owner \\/ NodeOfRingNetwork(0, 0, 0, 0, 1 \\div 0).x = 0\n\
         ====\n",
        "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "StrictSymErr.tla", tier])
            .env("TLX_PROOF_DIR", strict_dir.join("proofs"))
            .dir(&strict_dir)
            .run();
        assert_eq!(r.code, 75, "StrictSymErr {tier} must report division by zero:\n{}", r.text());
        assert!(!r.stdout.contains("(symmetry-reduced)"), "StrictSymErr {tier}: {}", r.text());
    }

    // 2. When `symcheck::check_perms` returns `Err` (here exceeding the 10,000-edge cross-check
    //    cap on a certified symmetric model), `autosym::apply` must refuse automatic symmetry,
    //    record the reason in `-stats`, and run the unreduced search.
    let big_branch = "VARIABLES x, n\n\
        Init == x \\in Proc /\\ n = 0\n\
        Next == n = 0 /\\ x' = x /\\ n' \\in 0..10005\n\
        Inv == n = 0";
    let r = run(big_branch, "INVARIANT Inv", &["-interp", "-stats"], &[]);
    assert_eq!(r.code, 12, "big_branch: {}", r.text());
    assert!(r.stdout.contains("Optimizations: none applicable."), "big_branch: {}", r.text());
    assert!(!r.stdout.contains("(symmetry-reduced)"), "big_branch: {}", r.text());
    assert!(r.text().contains("not applied: cross-check failed"), "big_branch stats:\n{}", r.text());
    assert!(r.stdout.contains("Error: Invariant Inv is violated."), "big_branch: {}", r.text());
}

fn distinct_count(stdout: &str) -> u64 {
    stdout
        .lines()
        .find_map(|l| l.split_once(" distinct states found"))
        .and_then(|(prefix, _)| prefix.split_whitespace().last())
        .expect("a distinct-state statistics line")
        .replace(',', "")
        .parse()
        .unwrap()
}

#[test]
fn opaque_string_scalarsets_certify_and_reduce_in_both_tiers() {
    let tla = "---- MODULE StrSym ----\n\
        EXTENDS Naturals, Sequences, FiniteSets\n\
        CONSTANT Key\n\
        VARIABLES slot, log\n\
        Init == slot = [k \\in Key |-> 0] /\\ log = <<>>\n\
        Next == \\E k \\in Key :\n\
        \x20   /\\ slot[k] < 1\n\
        \x20   /\\ Len(log) < 2\n\
        \x20   /\\ slot' = [slot EXCEPT ![k] = 1]\n\
        \x20   /\\ log' = Append(log, k)\n\
        Inv == (\\A k \\in Key : slot[k] <= 1) /\\ (Len(log) > 0 => Head(log) \\in Key)\n\
        BadInv == Cardinality({k \\in Key : slot[k] = 1}) < 2\n\
        ====\n";

    // Test both |S| = 2 and |S| = 3 with -interp and -compile under paranoid checks.
    for (keys_cfg, expected_unreduced) in [("{\"k1\", \"k2\"}", 5u64), ("{\"k1\", \"k2\", \"k3\"}", 10u64)] {
        let cfg = format!("CONSTANT Key = {keys_cfg}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
        let dir = tlx_testkit::TempDir::with_spec("StrSym", tla, &cfg);

        // `-tlc`: exact unreduced count, prints `run without -tlc` without invalid `.cfg` SYMMETRY advice.
        let tlc = tlx_testkit::tlx_default!().args(["check", "StrSym.tla", "-tlc", "-interp"]).dir(&dir).run();
        assert_eq!(tlc.code, 0, "StrSym {keys_cfg} -tlc: {}", tlc.text());
        assert_eq!(distinct_count(&tlc.stdout), expected_unreduced, "{}", tlc.text());
        assert!(
            tlc.stdout
                .contains("Symmetry: Permutations(Key) is provable for safety checking and not declared; to use it, run without -tlc."),
            "expected run-without-tlc suggestion:\n{}",
            tlc.text()
        );
        assert!(!tlc.stdout.contains("SYMMETRY Perms"), "Str set must not suggest invalid .cfg SYMMETRY:\n{}", tlc.text());

        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!()
                .args(["check", "StrSym.tla", tier])
                .env("TLX_PROOF_DIR", dir.join("proofs"))
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .dir(&dir)
                .run();
            assert_eq!(r.code, 0, "StrSym {keys_cfg} {tier}: {}", r.text());
            assert!(
                r.stdout.contains("Optimizations: symmetry Permutations(Key) (certificate generated; safety checks only)."),
                "StrSym {keys_cfg} {tier}: {}",
                r.text()
            );
            assert!(r.stdout.contains("(symmetry-reduced)"), "StrSym {keys_cfg} {tier}: {}", r.text());
            assert!(distinct_count(&r.stdout) < expected_unreduced, "expected reduction for {keys_cfg} {tier}: {}", r.text());
        }

        // Verify generated certificate is EquivSymCertificate with no sorry.
        let proof = std::fs::read_dir(dir.join("proofs"))
            .unwrap()
            .map(|e| e.unwrap().path().join("Optimization.lean"))
            .find(|p| p.exists())
            .expect("generated EquivSym certificate");
        let lean = std::fs::read_to_string(proof).unwrap();
        assert!(lean.contains("namespace TlxOptimization.GeneratedEquivSymmetry"), "{lean}");
        assert!(lean.contains("theorem counterexample_lifts"), "{lean}");
        assert!(!lean.contains("sorry"), "{lean}");

        // Exact safety violation verdict and counterexample length preserved.
        let bad_cfg = format!("CONSTANT Key = {keys_cfg}\nINIT Init\nNEXT Next\nINVARIANT BadInv\nCHECK_DEADLOCK FALSE\n");
        let bad_dir = tlx_testkit::TempDir::with_spec("StrSym", tla, &bad_cfg);
        let bad_tlc = tlx_testkit::tlx_default!().args(["check", "StrSym.tla", "-tlc", "-interp"]).dir(&bad_dir).run();
        assert_eq!(bad_tlc.code, 12, "{}", bad_tlc.text());
        let states = |s: &str| s.lines().filter(|l| l.starts_with("State ")).count();
        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!()
                .args(["check", "StrSym.tla", tier])
                .env("TLX_PROOF_DIR", bad_dir.join("proofs"))
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .dir(&bad_dir)
                .run();
            assert_eq!(r.code, 12, "BadInv {keys_cfg} {tier}: {}", r.text());
            assert!(r.stdout.contains("Error: Invariant BadInv is violated."), "{}", r.text());
            assert_eq!(states(&r.stdout), states(&bad_tlc.stdout), "trace length mismatch for {keys_cfg} {tier}");
        }
    }
}

#[test]
fn opaque_string_scalarsets_fail_closed_on_breakers() {
    let cases: &[(&str, &str)] = &[
        (
            "StrLit",
            "---- MODULE StrLit ----\n\
             EXTENDS Naturals\n\
             CONSTANT Key\n\
             VARIABLE x\n\
             Init == x \\in Key\n\
             Next == x' = IF x = \"k1\" THEN x ELSE x\n\
             Inv == x \\in Key\n\
             ====\n",
        ),
        (
            "StrLen",
            "---- MODULE StrLen ----\n\
             EXTENDS Naturals, Sequences\n\
             CONSTANT Key\n\
             VARIABLE x\n\
             Init == x \\in Key\n\
             Next == Len(x) = 2 /\\ x' \\in Key\n\
             Inv == x \\in Key\n\
             ====\n",
        ),
        (
            "StrConcatKey",
            "---- MODULE StrConcatKey ----\n\
             EXTENDS Naturals, Sequences\n\
             CONSTANT Key\n\
             VARIABLES x, y\n\
             Init == x \\in Key /\\ y = \"\"\n\
             Next == x' \\in Key /\\ y' = x \\o \"x\"\n\
             Inv == x \\in Key\n\
             ====\n",
        ),
        (
            "StrConcatLit",
            "---- MODULE StrConcatLit ----\n\
             EXTENDS Naturals, Sequences\n\
             CONSTANT Key\n\
             VARIABLES x, y\n\
             Init == x \\in Key /\\ y = \"\"\n\
             Next == x' \\in Key /\\ y' = \"k\" \\o \"1\"\n\
             Inv == x \\in Key\n\
             ====\n",
        ),
        (
            "StrToString",
            "---- MODULE StrToString ----\n\
             EXTENDS Naturals, TLC\n\
             CONSTANT Key\n\
             VARIABLES x, y\n\
             Init == x \\in Key /\\ y = \"\"\n\
             Next == x' \\in Key /\\ y' = ToString(1)\n\
             Inv == x \\in Key\n\
             ====\n",
        ),
        (
            "StrRecField",
            "---- MODULE StrRecField ----\n\
             EXTENDS Naturals\n\
             CONSTANT Key\n\
             VARIABLES x, r\n\
             Init == x \\in Key /\\ r = [k1 |-> 0]\n\
             Next == x' \\in Key /\\ r' = r\n\
             Inv == x \\in Key\n\
             ====\n",
        ),
        (
            "StrAnyWiden",
            "---- MODULE StrAnyWiden ----\n\
             EXTENDS Naturals, Sequences\n\
             CONSTANT Key\n\
             VARIABLES x, y\n\
             RECURSIVE Deep(_, _)\n\
             Deep(n, v) == IF n = 0 THEN v ELSE Deep(n - 1, <<v>>)[1]\n\
             Init == x \\in Key /\\ y = <<>>\n\
             Next == x' \\in Key /\\ y' = Deep(10, y) \\o <<>>\n\
             Inv == x \\in Key\n\
             ====\n",
        ),
        (
            "StrUnbounded",
            "---- MODULE StrUnbounded ----\n\
             EXTENDS Naturals, Sequences\n\
             CONSTANT Key\n\
             VARIABLES x, s\n\
             Init == x \\in Key /\\ s = \"a\"\n\
             Next == x' \\in Key /\\ s' = IF Len(s) < 2 THEN s \\o \"b\" ELSE s\n\
             Inv == x \\in Key /\\ s \\in STRING\n\
             ====\n",
        ),
    ];
    let cfg = "CONSTANT Key = {\"k1\", \"k2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (name, src) in cases {
        let dir = tlx_testkit::TempDir::with_spec(name, src, cfg);
        let tlc = tlx_testkit::tlx_default!().args(["check", &format!("{name}.tla"), "-tlc", "-interp"]).dir(&dir).run();
        assert_eq!(tlc.code, 0, "{name} -tlc: {}", tlc.text());
        let expected = distinct_count(&tlc.stdout);
        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{name}.tla"), tier, "-noproject"])
                .env("TLX_PROOF_DIR", dir.join("proofs"))
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .dir(&dir)
                .run();
            assert_eq!(r.code, 0, "{name} {tier}: {}", r.text());
            assert!(r.stdout.contains("Optimizations: none applicable."), "{name} {tier} must fail closed:\n{}", r.text());
            assert!(!r.stdout.contains("(symmetry-reduced)"), "{name} {tier}: {}", r.text());
            assert_eq!(distinct_count(&r.stdout), expected, "{name} {tier}: {}", r.text());
        }
    }
}

#[test]
fn same_name_model_value_and_str_isolation_end_to_end() {
    // 1. Coexisting K1 = {a, b} (ModelValue) and K2 = {"a", "b"} (Str) certify and reduce together!
    let coexist_tla = "---- MODULE Coexist ----\n\
        EXTENDS Naturals, TLC\n\
        CONSTANTS K1, K2\n\
        VARIABLES m, s\n\
        Init == m = [x \\in K1 |-> 0] /\\ s = [y \\in K2 |-> 0]\n\
        Next == \\/ \\E x \\in K1 : m[x] < 1 /\\ m' = [m EXCEPT ![x] = 1] /\\ UNCHANGED s\n\
        \x20       \\/ \\E y \\in K2 : s[y] < 1 /\\ s' = [s EXCEPT ![y] = 1] /\\ UNCHANGED m\n\
        Inv == (\\A x \\in K1 : m[x] <= 1) /\\ (\\A y \\in K2 : s[y] <= 1)\n\
        ====\n";
    let coexist_cfg = "CONSTANTS\n  K1 = {a, b}\n  K2 = {\"a\", \"b\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("Coexist", coexist_tla, coexist_cfg);
    // 2^2 * 2^2 = 16 concrete states; quotiented by S_2 x S_2 -> 3 * 3 = 9 distinct states.
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "Coexist.tla", tier])
            .env("TLX_PROOF_DIR", dir.join("proofs"))
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&dir)
            .run();
        assert_eq!(r.code, 0, "Coexist {tier}: {}", r.text());
        assert!(
            r.stdout.contains("Optimizations: symmetry Permutations(K1) x Permutations(K2) (certificate generated"),
            "Coexist {tier}: {}",
            r.text()
        );
        assert_eq!(distinct_count(&r.stdout), 9, "Coexist {tier}: {}", r.text());
    }

    // 2. ModelValue K = {a, b} with string literal "a" stays fully reduced (3 vs 4 distinct states).
    let mv_lit_tla = "---- MODULE MvLit ----\n\
        EXTENDS Naturals\n\
        CONSTANT K\n\
        VARIABLES m, tag\n\
        Init == m = [x \\in K |-> 0] /\\ tag = \"a\"\n\
        Next == \\E x \\in K : m[x] < 1 /\\ m' = [m EXCEPT ![x] = 1] /\\ tag' = \"a\"\n\
        Inv == (\\A x \\in K : m[x] <= 1) /\\ tag = \"a\"\n\
        ====\n";
    let mv_lit_cfg = "CONSTANT K = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir2 = tlx_testkit::TempDir::with_spec("MvLit", mv_lit_tla, mv_lit_cfg);
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "MvLit.tla", tier])
            .env("TLX_PROOF_DIR", dir2.join("proofs"))
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&dir2)
            .run();
        assert_eq!(r.code, 0, "MvLit {tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: symmetry Permutations(K) (certificate generated"), "MvLit {tier}: {}", r.text());
        assert_eq!(distinct_count(&r.stdout), 3, "MvLit {tier}: {}", r.text());
    }

    // 3. Mixed constant C = {"a", "b", a} pins ModelValue K = {a, b} while keeping Str K2 = {"a", "b"} reduced.
    let mixed_tla = "---- MODULE MixedConst ----\n\
        EXTENDS Naturals\n\
        CONSTANTS K, K2, C\n\
        VARIABLES m, s\n\
        Init == m = [x \\in K |-> 0] /\\ s = [y \\in K2 |-> 0] /\\ (\\A x \\in K : x \\in C \\/ x \\notin C) /\\ (\\A y \\in K2 : y \\in C)\n\
        Next == \\/ \\E x \\in K : m[x] < 1 /\\ m' = [m EXCEPT ![x] = 1] /\\ UNCHANGED s\n\
        \x20       \\/ \\E y \\in K2 : s[y] < 1 /\\ s' = [s EXCEPT ![y] = 1] /\\ UNCHANGED m\n\
        Inv == (\\A x \\in K : m[x] <= 1) /\\ (\\A y \\in K2 : s[y] <= 1)\n\
        ====\n";
    let mixed_cfg =
        "CONSTANTS\n  K = {a, b}\n  K2 = {\"a\", \"b\"}\n  C = {\"a\", \"b\", a}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir_mixed = tlx_testkit::TempDir::with_spec("MixedConst", mixed_tla, mixed_cfg);
    // K is pinned (4 states), K2 is reduced (3 states): 4 * 3 = 12 distinct states (vs 16 unreduced).
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "MixedConst.tla", tier])
            .env("TLX_PROOF_DIR", dir_mixed.join("proofs"))
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&dir_mixed)
            .run();
        assert_eq!(r.code, 0, "MixedConst {tier}: {}", r.text());
        assert!(r.stdout.contains("Optimizations: symmetry Permutations(K2) (certificate generated"), "MixedConst {tier}: {}", r.text());
        assert_eq!(distinct_count(&r.stdout), 12, "MixedConst {tier}: {}", r.text());
    }

    // 4. Declared SYMMETRY over ModelValue K1 = {a, b} augmented with Str K2 = {"a", "b"}.
    let aug_tla = format!("{}\nSym == Permutations(K1)\n====\n", coexist_tla.trim_end_matches("====\n"));
    let aug_cfg = format!("{coexist_cfg}SYMMETRY Sym\n");
    let dir3 = tlx_testkit::TempDir::with_spec("Coexist", &aug_tla, &aug_cfg);
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "Coexist.tla", tier])
            .env("TLX_PROOF_DIR", dir3.join("proofs"))
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&dir3)
            .run();
        assert_eq!(r.code, 0, "Coexist augment {tier}: {}", r.text());
        assert!(
            r.stdout.contains("Optimizations: symmetry Permutations(K1) x Permutations(K2) (certificate generated"),
            "Coexist augment {tier}: {}",
            r.text()
        );
        assert_eq!(distinct_count(&r.stdout), 9, "Coexist augment {tier}: {}", r.text());
    }
}

#[test]
fn opaque_string_scalarsets_certify_keyed_choose_and_composed_families_end_to_end() {
    let read_single_lean = |proof_dir: &std::path::Path| -> String {
        let mut files: Vec<_> = std::fs::read_dir(proof_dir)
            .unwrap()
            .filter_map(|e| {
                let p = e.ok()?.path().join("Optimization.lean");
                p.exists().then_some(p)
            })
            .collect();
        assert_eq!(files.len(), 1, "expected 1 Optimization.lean in {proof_dir:?}, found {files:?}");
        std::fs::read_to_string(files.pop().unwrap()).unwrap()
    };

    // 1. KeyedCertificate (`GeneratedSymmetry`), 2. ChooseSymCertificate (`GeneratedChooseSymmetry`),
    // 3. ErasedKeyedCertificate (`GeneratedErasedSymmetry`), 4. ErasedEquivCertificate (`GeneratedErasedEquivSymmetry`),
    // 5. FieldSymCertificate (`GeneratedFieldSymmetry`), 6. ThresholdSymCertificate (`GeneratedThresholdSymmetry`).
    let cases: &[(&str, &str, &str, &[&str], &str)] = &[
        (
            "Keyed",
            include_str!("../../../proofs/symmetry/Keyed.tla"),
            "CONSTANTS Proc = {\"p1\", \"p2\", \"p3\"}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            &[],
            "namespace TlxOptimization.GeneratedSymmetry",
        ),
        (
            "ChooseSym",
            include_str!("../../../proofs/symmetry/ChooseSym.tla"),
            "CONSTANT Proc = {\"p1\", \"p2\", \"p3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            &[],
            "namespace TlxOptimization.GeneratedChooseSymmetry",
        ),
        (
            "Erased",
            include_str!("../../../proofs/symmetry/Erased.tla"),
            "CONSTANTS Proc = {\"p1\", \"p2\", \"p3\"}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            &["-optimize"],
            "namespace TlxOptimization.GeneratedErasedSymmetry",
        ),
        (
            "ErasedMultiKey",
            include_str!("../../../proofs/symmetry/ErasedMultiKey.tla"),
            "CONSTANT Node = {\"n1\", \"n2\", \"n3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            &["-optimize"],
            "namespace TlxOptimization.GeneratedErasedEquivSymmetry",
        ),
        (
            "ActionChecks",
            include_str!("../../../proofs/field/ActionChecks.tla"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Actors = {\"a1\", \"a2\", \"a3\"}\nCONSTANT Rounds = 2\nCONSTANT Values = {0, 1}\nCHECK_DEADLOCK FALSE\n",
            &["-optimize"],
            "namespace TlxOptimization.GeneratedFieldSymmetry",
        ),
        (
            "ThresholdProtocol",
            include_str!("../../../proofs/counter/ThresholdProtocol.tla"),
            "INIT Init\nNEXT Next\nCONSTANT Actor = {\"a1\", \"a2\", \"a3\"}\nINVARIANTS\n  TypeOK\n  EscalatedImpliesRetries\n  DegradedImpliesFailure\nCHECK_DEADLOCK TRUE\n",
            &["-optimize"],
            "namespace TlxOptimization.GeneratedThresholdSymmetry",
        ),
    ];

    for (name, spec, cfg, extra_args, expected_ns) in cases {
        let dir = tlx_testkit::TempDir::with_spec(name, spec, cfg);
        let tlc = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-tlc", "-interp", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(tlc.code, 0, "{name} -tlc: {}", tlc.text());
        let unreduced = distinct_count(&tlc.stdout);

        for (idx, tier) in ["-interp", "-compile"].iter().enumerate() {
            let proof_dir = dir.join(format!("proofs-{idx}"));
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{name}.tla"), tier, "-workers", "1"])
                .args(*extra_args)
                .env("TLX_PROOF_DIR", &proof_dir)
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(120))
                .run();
            assert_eq!(r.code, 0, "{name} {tier}: {}", r.text());
            let reduced = distinct_count(&r.stdout);
            assert!(reduced < unreduced, "{name} {tier}: expected {reduced} < {unreduced}:\n{}", r.text());
            let lean = read_single_lean(&proof_dir);
            assert!(lean.contains(expected_ns), "{name} {tier}: missing `{expected_ns}`");
            assert!(lean.contains("theorem counterexample_lifts"), "{name} {tier}");
            assert!(!lean.contains("sorry"), "{name} {tier}");
        }
    }

    // String literal capture inside CHOOSE must fail closed end-to-end across both tiers!
    let bad_choose_spec = include_str!("../../../proofs/symmetry/ChooseSym.tla")
        .replace("CHOOSE p \\in Proc : p \\in leaders", "CHOOSE p \\in Proc : p = \"p1\"");
    let bad_choose_cfg = "CONSTANT Proc = {\"p1\", \"p2\", \"p3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let bad_dir = tlx_testkit::TempDir::with_spec("ChooseSym", &bad_choose_spec, bad_choose_cfg);
    let bad_tlc = tlx_testkit::tlx_default!().args(["check", "ChooseSym.tla", "-tlc", "-interp", "-workers", "1"]).dir(&bad_dir).run();
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "ChooseSym.tla", tier, "-workers", "1"])
            .env("TLX_PROOF_DIR", bad_dir.join("proofs"))
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&bad_dir)
            .run();
        assert_eq!(r.code, bad_tlc.code, "bad ChooseSym {tier}: {}", r.text());
        assert!(!r.stdout.contains("(symmetry-reduced)"), "bad ChooseSym {tier} must fail closed:\n{}", r.text());
    }
}

#[test]
fn subgroup_automorphisms_certify_and_reduce_across_both_tiers() {
    let read_single_lean = |proof_dir: &std::path::Path| -> String {
        let mut files: Vec<_> = std::fs::read_dir(proof_dir)
            .unwrap()
            .filter_map(|e| {
                let p = e.ok()?.path().join("Optimization.lean");
                p.exists().then_some(p)
            })
            .collect();
        assert_eq!(files.len(), 1, "expected 1 Optimization.lean in {proof_dir:?}, found {files:?}");
        std::fs::read_to_string(files.pop().unwrap()).unwrap()
    };
    let cases: &[(&str, &str, &str, &str)] = &[
        (
            "CoupledClientKey",
            include_str!("../../../proofs/symmetry/CoupledClientKey.tla"),
            include_str!("../../../proofs/symmetry/CoupledClientKey.cfg"),
            "Aut(Client, Key; order 6)",
        ),
        (
            "CoupledClientKeyStr",
            include_str!("../../../proofs/symmetry/CoupledClientKey.tla"),
            "CONSTANTS\n  Client = {\"c1\", \"c2\", \"c3\"}\n  Key = {\"k1\", \"k2\", \"k3\"}\n\
             c1 = \"c1\"\n  c2 = \"c2\"\n  c3 = \"c3\"\n  k1 = \"k1\"\n  k2 = \"k2\"\n  k3 = \"k3\"\n\
             INIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  PrimaryOwnership\n  MutualExclusion\nCHECK_DEADLOCK FALSE\n",
            "Aut(Client, Key; order 6)",
        ),
        (
            "RingAut",
            include_str!("../../../proofs/symmetry/RingAut.tla"),
            include_str!("../../../proofs/symmetry/RingAut.cfg"),
            "Aut(Node; order 4)",
        ),
        (
            "UndirRingD4",
            r#"---- MODULE UndirRingD4 ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2, n3, n4
VARIABLES token, active
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == token \in Node /\ active = [n \in Node |-> n = token]
Step == \E m \in Node : {token, m} \in Edges /\ token' = m /\ active' = [active EXCEPT ![token] = FALSE, ![m] = TRUE]
Toggle == \E n \in Node : n # token /\ active' = [active EXCEPT ![n] = ~@] /\ UNCHANGED token
Next == Step \/ Toggle
Inv == active[token] = TRUE
====
"#,
            "CONSTANTS Node = {n1, n2, n3, n4}\n n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "Aut(Node; order 8)",
        ),
        (
            "CoupledPlusFull",
            r#"---- MODULE CoupledPlusFull ----
EXTENDS TLC, Naturals
CONSTANTS Client, Key, Val, c1, c2, k1, k2
VARIABLES owned, tag
ClientPrimary == c1 :> k1 @@ c2 :> k2
Init == owned = [c \in Client |-> {}] /\ tag \in Val
Next == \/ \E c \in Client : owned' = [owned EXCEPT ![c] = {ClientPrimary[c]}] /\ UNCHANGED tag
        \/ \E v \in Val : tag' = v /\ UNCHANGED owned
Inv == \A c \in Client : owned[c] \subseteq Key
====
"#,
            "CONSTANTS Client = {c1, c2}\n Key = {k1, k2}\n Val = {v1, v2, v3}\n c1 = c1\n c2 = c2\n k1 = k1\n k2 = k2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "Permutations(Val)",
        ),
    ];

    for (name, spec, cfg, expected_group) in cases {
        let mod_name = spec.lines().next().unwrap().split_whitespace().nth(2).unwrap();
        let dir = tlx_testkit::TempDir::with_spec(mod_name, spec, cfg);
        let tlc = tlx_testkit::tlx_default!()
            .args(["check", &format!("{mod_name}.tla"), "-tlc", "-interp", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(tlc.code, 0, "{name} -tlc: {}", tlc.text());
        let unreduced = distinct_count(&tlc.stdout);

        let mut reduced_counts = Vec::new();
        for (idx, tier) in ["-interp", "-compile"].iter().enumerate() {
            let proof_dir = dir.join(format!("proofs-{idx}"));
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{mod_name}.tla"), tier, "-workers", "1"])
                .env("TLX_PROOF_DIR", &proof_dir)
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(120))
                .run();
            assert_eq!(r.code, 0, "{name} {tier}: {}", r.text());
            assert!(r.stdout.contains(expected_group), "{name} {tier} missing `{expected_group}`:\n{}", r.text());
            let reduced = distinct_count(&r.stdout);
            assert!(reduced < unreduced, "{name} {tier}: expected {reduced} < {unreduced}:\n{}", r.text());
            reduced_counts.push(reduced);
            let lean = read_single_lean(&proof_dir);
            assert!(lean.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"), "{name} {tier}");
            assert!(lean.contains("theorem generators_valid"), "{name} {tier}");
            assert!(lean.contains("theorem generated_subgroup_sound"), "{name} {tier}");
            assert!(lean.contains("theorem orbit_key_equivalent"), "{name} {tier}");
            assert!(!lean.contains("sorry"), "{name} {tier}");
        }
        assert_eq!(reduced_counts[0], reduced_counts[1], "{name}: -interp and -compile reduced counts must match");
    }

    // Counterexample lifting under a certified coupled subgroup.
    let bad_spec = include_str!("../../../proofs/symmetry/CoupledClientKey.tla").replace(
        "PrimaryOwnership ==\n  \\A c \\in Client : held[c] \\subseteq {ClientPrimary[c]}",
        "PrimaryOwnership ==\n  \\A c \\in Client : held[c] = {}",
    );
    let bad_cfg = include_str!("../../../proofs/symmetry/CoupledClientKey.cfg");
    let bad_dir = tlx_testkit::TempDir::with_spec("CoupledClientKey", &bad_spec, bad_cfg);
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "CoupledClientKey.tla", tier, "-workers", "1"])
            .env("TLX_PROOF_DIR", bad_dir.join("proofs"))
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&bad_dir)
            .run();
        assert_eq!(r.code, 12, "coupled counterexample {tier}: {}", r.text());
        assert!(r.stdout.contains("Invariant PrimaryOwnership is violated."), "coupled counterexample {tier}:\n{}", r.text());
        assert!(r.stdout.contains("Aut(Client, Key; order 6)"), "coupled counterexample {tier}:\n{}", r.text());
    }
}

#[test]
fn int_scalarsets_and_coupled_int_subgroups_certify_and_reduce() {
    let read_single_lean = |proof_dir: &std::path::Path| -> String {
        let mut files: Vec<_> = std::fs::read_dir(proof_dir)
            .unwrap()
            .filter_map(|e| {
                let p = e.ok()?.path().join("Optimization.lean");
                p.exists().then_some(p)
            })
            .collect();
        assert_eq!(files.len(), 1, "expected 1 Optimization.lean in {proof_dir:?}, found {files:?}");
        std::fs::read_to_string(files.pop().unwrap()).unwrap()
    };
    let cases: &[(&str, &str, &str, &str, &str)] = &[
        (
            "IntScalarset",
            include_str!("../../../proofs/symmetry/IntScalarset.tla"),
            include_str!("../../../proofs/symmetry/IntScalarset.cfg"),
            "Permutations(Key)",
            "namespace TlxOptimization.GeneratedEquivSymmetry",
        ),
        (
            "CoupledIntKey",
            include_str!("../../../proofs/symmetry/CoupledIntKey.tla"),
            include_str!("../../../proofs/symmetry/CoupledIntKey.cfg"),
            "Aut(Client, Key; order 2)",
            "namespace TlxOptimization.GeneratedSubgroupSymmetry",
        ),
        (
            "IntRingZ4",
            r#"---- MODULE IntRingZ4 ----
EXTENDS TLC, Naturals
CONSTANTS Node, Limit
VARIABLES token, steps
NextNode == 1 :> 2 @@ 2 :> 3 @@ 3 :> 4 @@ 4 :> 1
Init == token \in Node /\ steps = 0
Next == steps < Limit /\ token' = NextNode[token] /\ steps' = steps + 1
Inv == token \in Node /\ steps <= Limit
====
"#,
            "CONSTANTS Node = {1, 2, 3, 4}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "Aut(Node; order 4)",
            "namespace TlxOptimization.GeneratedSubgroupSymmetry",
        ),
        (
            "TupleIntKey",
            r#"---- MODULE TupleIntKey ----
EXTENDS Naturals
CONSTANTS Key, Limit
VARIABLES pair, ts
Init == \E k \in Key : pair = <<k, 0>> /\ ts = 0
Next == ts < Limit /\ ts' = ts + 1 /\ pair' = <<pair[1], ts'>>
Inv == pair[1] \in Key /\ pair[2] <= Limit
====
"#,
            "CONSTANTS Key = {1, 2}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "Permutations(Key)",
            "namespace TlxOptimization.GeneratedEquivSymmetry",
        ),
        (
            "NestedTupleViewIntKey",
            r#"---- MODULE NestedTupleViewIntKey ----
EXTENDS Naturals
CONSTANTS Key, Limit
VARIABLES owner, count, ts
View == << <<owner, count>>, ts >>
Init == owner = [k \in Key |-> k] /\ count = [k \in Key |-> 0] /\ ts = 0
Next ==
  \/ (ts < Limit /\ \E k \in Key : count[k] < Limit /\ ts' = ts + 1 /\ count' = [count EXCEPT ![k] = @ + 1] /\ UNCHANGED owner)
  \/ (\E k1, k2 \in Key : k1 # k2 /\ owner[k1] = k1 /\ owner' = [owner EXCEPT ![k1] = k2] /\ UNCHANGED <<count, ts>>)
Inv == \A k \in Key : count[k] <= ts
====
"#,
            "CONSTANTS Key = {1, 2}\n  Limit = 2\nINIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "Permutations(Key)",
            "namespace TlxOptimization.GeneratedEquivSymmetry",
        ),
        (
            "SingleVarTupleViewIntKey",
            r#"---- MODULE SingleVarTupleViewIntKey ----
EXTENDS Naturals
CONSTANTS Key
VARIABLES pair
View == pair
Init == \E k \in Key : pair = <<k, k>>
Next == \E k \in Key : pair' = <<pair[1], k>>
Inv == pair[1] \in Key /\ pair[2] \in Key
====
"#,
            "CONSTANTS Key = {1, 2}\nINIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "Permutations(Key)",
            "namespace TlxOptimization.GeneratedEquivSymmetry",
        ),
        (
            "SubgroupConstFn",
            r#"---- MODULE SubgroupConstFn ----
EXTENDS TLC, Naturals
CONSTANTS Client, Key, c1, c2
VARIABLES t, flag, cur
Primary == c1 :> 1 @@ c2 :> 2
Table == TRUE :> Primary @@ FALSE :> Primary
Init == t = [b \in BOOLEAN |-> Primary] /\ flag = FALSE /\ cur \in Client
Next == flag' = ~flag /\ t' = (IF flag THEN Table ELSE t) /\ cur' \in Client
Inv == \A c \in Client : t[flag][c] \in Key /\ t[flag][cur] \in Key
====
"#,
            "CONSTANTS Client = {c1, c2}\n  Key = {1, 2}\n  c1 = c1\n  c2 = c2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "Aut(Client, Key; order 2)",
            "namespace TlxOptimization.GeneratedSubgroupSymmetry",
        ),
        (
            "ConcatHetero",
            r#"---- MODULE ConcatHetero ----
EXTENDS Naturals, Sequences
CONSTANTS Key, Limit
VARIABLES k, ts
Init == k \in Key /\ ts = 0
Next == ts < Limit /\ ts' = ts + 1 /\ k' \in Key
Inv == Len(<<k>> \o <<ts>>) = 2
====
"#,
            "CONSTANTS Key = {1, 2}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "Permutations(Key)",
            "namespace TlxOptimization.GeneratedEquivSymmetry",
        ),
    ];

    for (name, spec, cfg, expected_group, expected_ns) in cases {
        let mod_name = spec.lines().next().unwrap().split_whitespace().nth(2).unwrap();
        let dir = tlx_testkit::TempDir::with_spec(mod_name, spec, cfg);
        let tlc = tlx_testkit::tlx_default!()
            .args(["check", &format!("{mod_name}.tla"), "-tlc", "-interp", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(120))
            .run();
        assert_eq!(tlc.code, 0, "{name} -tlc: {}", tlc.text());
        let unreduced = distinct_count(&tlc.stdout);

        let mut reduced_counts = Vec::new();
        for (idx, tier) in ["-interp", "-compile"].iter().enumerate() {
            let proof_dir = dir.join(format!("proofs-{idx}"));
            let r = tlx_testkit::tlx_default!()
                .args(["check", &format!("{mod_name}.tla"), tier, "-workers", "1"])
                .env("TLX_PROOF_DIR", &proof_dir)
                .env("TLX_PARANOID", "1")
                .env("TLX_SYMMETRY_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(120))
                .run();
            assert_eq!(r.code, 0, "{name} {tier}: {}", r.text());
            assert!(r.stdout.contains(expected_group), "{name} {tier} missing `{expected_group}`:\n{}", r.text());
            let reduced = distinct_count(&r.stdout);
            assert!(reduced < unreduced, "{name} {tier}: expected {reduced} < {unreduced}:\n{}", r.text());
            reduced_counts.push(reduced);
            let lean = read_single_lean(&proof_dir);
            assert!(lean.contains(expected_ns), "{name} {tier}");
            assert!(lean.contains("def groupIsInt (g : Fin GroupCount) : Bool :="), "{name} {tier}");
            assert!(lean.contains("theorem sorts_valid"), "{name} {tier}");
            assert!(!lean.contains("sorry"), "{name} {tier}");
        }
        assert_eq!(reduced_counts[0], reduced_counts[1], "{name}: -interp and -compile reduced counts must match");
    }

    // Counterexample lifting under a certified coupled Int-key subgroup.
    let bad_spec = include_str!("../../../proofs/symmetry/CoupledIntKey.tla").replace(
        "LockBound ==\n  \\A k \\in Key : \\A l \\in locks[k] : l.ts <= next_ts",
        "LockBound ==\n  \\A k \\in Key : locks[k] = {}",
    );
    let bad_cfg = include_str!("../../../proofs/symmetry/CoupledIntKey.cfg");
    let bad_dir = tlx_testkit::TempDir::with_spec("CoupledIntKey", &bad_spec, bad_cfg);
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!()
            .args(["check", "CoupledIntKey.tla", tier, "-workers", "1"])
            .env("TLX_PROOF_DIR", bad_dir.join("proofs"))
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&bad_dir)
            .run();
        assert_eq!(r.code, 12, "coupled Int counterexample {tier}: {}", r.text());
        assert!(r.stdout.contains("Invariant LockBound is violated."), "coupled Int counterexample {tier}:\n{}", r.text());
        assert!(r.stdout.contains("Aut(Client, Key; order 2)"), "coupled Int counterexample {tier}:\n{}", r.text());
    }
}

#[test]
fn int_scalarset_cross_sort_leaks_fail_closed() {
    let base_cfg = "CONSTANTS\n  Key = {1, 2}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let bad_specs: &[(&str, &str, &str)] = &[
        (
            "CrossEq",
            "---- MODULE CrossEq ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
             Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = ts + 1 /\\ k' = k\nInv == k = ts \\/ k # ts\n====\n",
            base_cfg,
        ),
        (
            "CrossArith",
            "---- MODULE CrossArith ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
             Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = k + 1 /\\ k' = k\nInv == ts <= Limit + 2\n====\n",
            base_cfg,
        ),
        (
            "CrossOrder",
            "---- MODULE CrossOrder ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
             Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = ts + 1 /\\ k' = k\nInv == k < ts \\/ ts <= k\n====\n",
            base_cfg,
        ),
        (
            "CrossInNat",
            "---- MODULE CrossInNat ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
             Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = ts + 1 /\\ k' = k\nInv == k \\in Nat\n====\n",
            base_cfg,
        ),
        (
            "CrossPlainInKey",
            "---- MODULE CrossPlainInKey ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
             Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = ts + 1 /\\ k' = k\nInv == ts \\in Key \\/ ts \\notin Key\n====\n",
            base_cfg,
        ),
        (
            "CrossSeqIndex",
            "---- MODULE CrossSeqIndex ----\nEXTENDS Naturals, Sequences\nCONSTANTS Key, Limit\nVARIABLES k, s\n\
             Init == k \\in Key /\\ s = <<10, 20>>\nNext == k' \\in Key /\\ s' = s\nInv == s[k] > 0\n====\n",
            base_cfg,
        ),
        (
            "MixTwoIntSorts",
            "---- MODULE MixTwoIntSorts ----\nCONSTANTS Key1, Key2\nVARIABLES a, b\n\
             Init == a \\in Key1 /\\ b \\in Key2\nNext == a' \\in Key1 /\\ b' \\in Key2\nInv == a # b\n====\n",
            "CONSTANTS\n  Key1 = {1, 2}\n  Key2 = {3, 4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "UnionIntKey",
            "---- MODULE UnionIntKey ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES st, step\n\
             Init == st = [tag |-> \"idle\"] /\\ step = 0\n\
             Next == step < Limit /\\ step' = step + 1 /\\ \\E k \\in Key : st' = [tag |-> \"busy\", key |-> k]\n\
             Inv == st.tag \\in {\"idle\", \"busy\"}\n====\n",
            base_cfg,
        ),
    ];

    // Bags!IsABag on a function with an IntKey range ({0, 1}) must fail closed and still catch the violation!
    let is_a_bag_dir = tlx_testkit::TempDir::with_spec(
        "IsABagFalseSafe",
        "---- MODULE IsABagFalseSafe ----\nEXTENDS Bags, Naturals\nCONSTANT Key\nVARIABLES m, n, bad\n\
         Init == \\E k \\in Key : m = [a |-> k] /\\ n = 0 /\\ bad = FALSE\n\
         Next == (n < 5 /\\ n' = n + 1 /\\ UNCHANGED <<m, bad>>) \\/ (n = 5 /\\ IsABag(m) /\\ bad' = TRUE /\\ UNCHANGED <<m, n>>)\n\
         Inv == ~bad\n====\n",
        "CONSTANT Key = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for tier in ["-interp", "-compile"] {
        let r = tlx_testkit::tlx_default!().args(["check", "IsABagFalseSafe.tla", tier, "-workers", "1"]).dir(&is_a_bag_dir).run();
        assert_eq!(r.code, 12, "IsABagFalseSafe {tier} must catch invariant violation:\n{}", r.text());
        assert!(r.stdout.contains("Optimizations: none applicable."), "IsABagFalseSafe {tier}:\n{}", r.text());
        assert!(r.stdout.contains("Invariant Inv is violated."), "IsABagFalseSafe {tier}:\n{}", r.text());
    }

    for (name, spec, cfg) in bad_specs {
        let dir = tlx_testkit::TempDir::with_spec(name, spec, cfg);
        let base = tlx_testkit::tlx_default!()
            .args(["check", &format!("{name}.tla"), "-interp", "-noautosymmetry", "-workers", "1"])
            .dir(&dir)
            .run();
        assert_eq!(base.code, 0, "{name} baseline: {}", base.text());
        let unreduced = distinct_count(&base.stdout);

        for tier in ["-interp", "-compile"] {
            let r = tlx_testkit::tlx_default!().args(["check", &format!("{name}.tla"), tier, "-workers", "1"]).dir(&dir).run();
            assert_eq!(r.code, 0, "{name} {tier}: {}", r.text());
            assert!(r.stdout.contains("Optimizations: none applicable."), "{name} {tier} must refuse Int scalarset:\n{}", r.text());
            assert!(!r.stdout.contains("(symmetry-reduced)"), "{name} {tier}:\n{}", r.text());
            assert_eq!(distinct_count(&r.stdout), unreduced, "{name} {tier} count mismatch");
        }
    }
}

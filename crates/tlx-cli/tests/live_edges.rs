//! The liveness behavior graph recorded during the search (design.md §7.4)
//! is the only graph liveness checks: its verdicts and counts are TLC's
//! (tests/specs/expected.json), in both tiers and with several workers, and
//! the violated property is that of one interpreter worker.

use crate::common::{liveness_lines, liveness_specs, run_spec};
use tlx_testkit::cli::tests_specs as specs;

/// What TLC reports for spec `name` (tests/specs/expected.json): exit code,
/// distinct states and depth (None: not reported).
fn tlc(name: &str) -> Option<(i32, Option<u64>, Option<u64>)> {
    let text = std::fs::read_to_string(specs().join("expected.json")).expect("expected.json");
    let mut lines = text.lines().skip_while(|l| l.trim() != format!("\"{name}\": {{"));
    lines.next()?;
    let (mut exit, mut distinct, mut depth) = (None, None, None);
    for l in lines.take_while(|l| !l.trim_start().starts_with('}')) {
        let Some((key, value)) = l.trim().trim_end_matches(',').split_once(": ") else { continue };
        let number = value.parse::<u64>().ok();
        match key {
            "\"exit\"" => exit = number.map(|n| n as i32),
            "\"distinct\"" => distinct = number,
            "\"depth\"" => depth = number,
            _ => {}
        }
    }
    Some((exit?, distinct, depth))
}

/// Check spec `name` with `args`: exit code, the result lines of the output
/// and its distinct state count and depth.
fn run(name: &str, args: &[&str]) -> (i32, Vec<String>, Option<u64>, Option<u64>) {
    let out = run_spec(name, args);
    let text = out.text();
    let distinct = text
        .lines()
        .find(|l| l.contains(" distinct states found, ") && !l.starts_with("Progress"))
        .and_then(|l| l.split(" distinct states found").next()?.rsplit(' ').next()?.parse().ok());
    let depth =
        text.lines().find_map(|l| l.strip_prefix("The depth of the complete state graph search is ")?.trim_end_matches('.').parse().ok());
    (out.code, liveness_lines(&text), distinct, depth)
}

#[test]
fn recorded_graph_gives_tlcs_verdicts() {
    let names = liveness_specs(&["L", "LC", "LE", "LF"]);
    assert!(names.len() >= 20, "{names:?}");
    let mut violations = 0;
    for name in &names {
        let (exit, distinct, depth) = tlc(name).unwrap_or_else(|| panic!("{name} is not in expected.json"));
        // One interpreter worker: the baseline, which the first entry reuses
        // (it is checked like the other runs).
        let one = run(name, &["-workers", "1"]);
        for args in [&["-workers", "1"][..], &["-workers", "3"], &["-compile", "-workers", "2"]] {
            let other;
            let r = if args == ["-workers", "1"] {
                &one
            } else {
                other = run(name, args);
                &other
            };
            // `LF8` fails in `Next` on `log[3]` at `x = 2` with `WF(Next)`:
            // TLC exits 255 only because `doNextCheckLiveness` runs after `Next`
            // fails and clears `keepCallStack` (docs/compat.md D-14). tlx keeps
            // `Next`'s exit 75 while matching TLC's distinct states, depth, and
            // diagnostic.
            let expected_exit = if name == "LF8" { 75 } else { exit };
            assert_eq!(r.0, expected_exit, "{name} {args:?}: exit code (TLC)");
            if distinct.is_some() {
                assert_eq!((r.2, r.3), (distinct, depth), "{name} {args:?}: distinct states and depth (TLC)");
            }
            // (Which of several shortest counterexamples several workers
            // find is not determined; the violated property is.)
            let first_error = |lines: &[String]| lines.iter().find(|l| l.starts_with("Error:")).cloned();
            assert_eq!(first_error(&r.1), first_error(&one.1), "{name} {args:?}: vs one worker");
        }
        violations += usize::from(exit == 13);
    }
    assert!(violations >= 10, "{violations} violations");
}

/// After `TLCSet("exit", TRUE)`, liveness checks the graph of the states the
/// search expanded, not the whole state space (LX*: TLC's verdicts
/// are in tests/specs/expected.json). One worker: with more, where the
/// search stops is a race.
#[test]
fn liveness_after_exit_checks_the_expanded_states() {
    let names = liveness_specs(&["LX"]);
    assert!(names.len() >= 5, "{names:?}");
    for name in &names {
        let (exit, ..) = tlc(name).unwrap_or_else(|| panic!("{name} is not in expected.json"));
        let interpreted = run(name, &["-workers", "1"]);
        assert_eq!(interpreted.0, exit, "{name}: exit code (TLC)");
        let compiled = run(name, &["-compile", "-workers", "1"]);
        assert_eq!(compiled, interpreted, "{name}: compiled vs interpreted");
    }
}

/// An atom that fails during the search is reported from the search's own
/// record (`Report::live_error`), and TLC's search for the error follows.
#[test]
fn atom_errors_come_from_the_search() {
    for name in ["LE1", "LE2", "LE3"] {
        for args in [&["-workers", "1"][..], &["-workers", "3"], &["-compile", "-workers", "2"]] {
            let out = run_spec(name, &[&["-stats"][..], args].concat());
            let text = out.text();
            assert_eq!(out.code, 255, "{name} {args:?}: {text}");
            assert!(text.contains("liveness: search again"), "{name} {args:?}: {text}");
        }
    }
}

const PROGRESS: &str = r#"---- MODULE Progress ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == x < 80 /\ x' = x + 1
Spec == Init /\ [][Step]_x
Fair == Spec /\ WF_x(Step)
Goal == <>(x = 80)
====
"#;

#[test]
fn periodic_checks_stop_at_a_closed_lasso_and_allow_frontier_progress() {
    for (behavior, expected) in [("Fair", 0), ("Spec", 13)] {
        let cfg = format!("SPECIFICATION {behavior}\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n");
        let dir = tlx_testkit::TempDir::with_spec("periodic", PROGRESS, &cfg);
        for tier in ["-interp", "-compile"] {
            for workers in ["1", "4"] {
                let out = tlx_testkit::tlx!()
                    .dir(&dir)
                    .args(["check", "Progress.tla", tier, "-workers", workers, "-stats"])
                    .env("TLX_LIVE_CHECK_FIRST", "4")
                    .env("TLX_PARANOID", "1")
                    .timeout(std::time::Duration::from_secs(30))
                    .run();
                let text = out.text();
                assert_eq!(out.code, expected, "{tier} {workers}: {text}");
                assert!(text.contains("liveness: periodic checks"), "{text}");
                if expected == 0 {
                    assert!(text.contains("81 distinct states found"), "{text}");
                } else {
                    assert!(text.contains("5 distinct states found") && text.contains("Temporal property Goal was violated."), "{text}");
                    assert!(text.contains("Stuttering") && !text.contains("absence of a fairness constraint"), "{text}");
                }
            }
        }
    }
}

#[test]
fn tight_budget_defers_periodic_lasso_to_final_check() {
    let dir = tlx_testkit::TempDir::with_spec("periodic-budget", PROGRESS, "SPECIFICATION Spec\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n");
    let out = tlx_testkit::tlx!()
        .dir(&dir)
        .args(["check", "Progress.tla", "-interp", "-workers", "1", "-stats", "-maxmem", "1M"])
        .env("TLX_LIVE_CHECK_FIRST", "4")
        .timeout(std::time::Duration::from_secs(30))
        .run();
    let text = out.text();
    assert_eq!(out.code, 13, "{text}");
    assert!(!text.contains("liveness: periodic checks"), "{text}");
    assert!(text.contains("81 distinct states found") && text.contains("Temporal property Goal was violated."), "{text}");
    assert!(text.contains("Stuttering"), "{text}");
}

/// Spec whose compiled pre-run (`TLX_PRERUN=3`) bounds `x` via `TypeOK` and
/// observes only `y = 0`, causing a single layout miss at `x = 5`
/// (`y' = {<<i, i>> : i \in 1..70}`, widening `y` to `Dyn`/`Ref` under
/// `TLX_VALUE_STORE=1`) and resuming via `Start::Resume` with 5 states in
/// `shared.live_pre` before `Periodic::check` fires.
const RESUMED_PROGRESS: &str = r#"---- MODULE ResumedProgress ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
TypeOK == x \in 0..80
Init == x = 0 /\ y = 0
Step == x < 80 /\ x' = x + 1 /\ y' = IF x = 5 THEN {<<i, i>> : i \in 1..70} ELSE y
Spec == Init /\ [][Step]_vars
Fair == Spec /\ WF_vars(Step)
Goal == <>(x = 80)
====
"#;

#[test]
fn periodic_checks_run_after_compiled_prerun_resume() {
    for (behavior, expected) in [("Fair", 0), ("Spec", 13)] {
        let cfg = format!("SPECIFICATION {behavior}\nINVARIANT TypeOK\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n");
        let dir = tlx_testkit::TempDir::with_spec("periodic-resumed", RESUMED_PROGRESS, &cfg);
        for (label, use_default, tier_args, extra_env) in [
            ("default-1w", true, &["-workers", "1"][..], &[][..]),
            ("compile-1w", false, &["-compile", "-workers", "1"][..], &[][..]),
            ("compile-4w", false, &["-compile", "-workers", "4"][..], &[][..]),
            ("compile-store-gc", false, &["-compile", "-workers", "2"][..], &[("TLX_VALUE_STORE", "1")][..]),
        ] {
            let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
            cmd.dir(&dir)
                .args(["check", "ResumedProgress.tla", "-stats"])
                .args(tier_args)
                .env("TLX_PRERUN", "3")
                .env("TLX_LIVE_CHECK_FIRST", "8")
                .env("TLX_PARANOID", "1")
                .timeout(std::time::Duration::from_secs(30));
            for &(k, v) in extra_env {
                cmd.env(k, v);
            }
            let out = cmd.run();
            let text = out.text();
            assert_eq!(out.code, expected, "{behavior} {label}: {text}");
            assert!(text.contains("resumed searches"), "{behavior} {label} must exercise Start::Resume (live_pre): {text}");
            assert!(text.contains("liveness: periodic checks"), "{behavior} {label} must run Periodic::check after resume: {text}");
            let stat_num = |prefix: &str| -> Option<u64> {
                text.lines().find_map(|l| l.trim().strip_prefix(prefix)?.trim().replace(',', "").parse().ok())
            };
            assert_eq!(stat_num("resumed searches"), Some(1), "{behavior} {label} expected single resume: {text}");
            // Pre-resume states (depths 1..5 = 5 states) must be reconstructed
            // once in Periodic::check and reused without re-expanding at finalize.
            assert_eq!(
                stat_num("liveness: states expanded again for their edges"),
                Some(5),
                "{behavior} {label} should expand pre-resume levels exactly once: {text}"
            );
            if expected == 0 {
                assert!(text.contains("81 distinct states found"), "{behavior} {label}: {text}");
            } else {
                assert!(
                    !text.contains("81 distinct states found") && text.contains("Temporal property Goal was violated."),
                    "{behavior} {label} must stop early on closed cycle: {text}"
                );
                assert!(text.contains("/\\ x = 0") && text.contains("Stuttering"), "{behavior} {label}: {text}");
            }
        }
    }
}

#[test]
fn periodic_and_final_checks_match_under_spill_always_mapped_csr() {
    for (behavior, expected) in [("Fair", 0), ("Spec", 13)] {
        let cfg = format!("SPECIFICATION {behavior}\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n");
        let dir = tlx_testkit::TempDir::with_spec("periodic-mapped", PROGRESS, &cfg);
        let meta = dir.child_path("meta");
        for tier in ["-interp", "-compile"] {
            for workers in ["1", "3"] {
                let out = tlx_testkit::tlx!()
                    .dir(&dir)
                    .args([
                        "check",
                        "Progress.tla",
                        tier,
                        "-workers",
                        workers,
                        "-spill",
                        "always",
                        "-metadir",
                        meta.to_str().unwrap(),
                        "-stats",
                    ])
                    .env("TLX_LIVE_CHECK_FIRST", "4")
                    .env("TLX_PARANOID", "1")
                    .timeout(std::time::Duration::from_secs(30))
                    .run();
                let text = out.text();
                assert_eq!(out.code, expected, "{behavior} {tier} {workers}: {text}");
                assert!(text.contains("liveness: periodic checks"), "{text}");
                assert!(text.contains("liveness: behavior graph mapped (file-backed)"), "{text}");
                assert!(!meta.exists(), "{behavior} {tier} {workers}: spill directory was left behind");
                if expected == 0 {
                    assert!(text.contains("81 distinct states found"), "{text}");
                } else {
                    assert!(text.contains("5 distinct states found") && text.contains("Temporal property Goal was violated."), "{text}");
                    assert!(text.contains("Stuttering"), "{text}");
                }
            }
        }
    }
}

/// Run a temporary TLA+ module across interpreter, compiled (default and
/// `-tlc`, single-worker and multi-worker), and `TLX_VALUE_STORE=1` with
/// `TLX_PARANOID=1`.
fn run_precedence_matrix(tag: &str, module: &str, tla: &str, cfg: &str, extra_args: &[&str], check: impl Fn(&str, i32, &str)) {
    let dir = tlx_testkit::TempDir::with_spec(tag, tla, cfg);
    let tla_file = format!("{module}.tla");
    let cases: &[(&str, bool, &[&str], &[(&str, &str)])] = &[
        ("interp-tlc-1w", false, &["-interp", "-workers", "1"], &[]),
        ("interp-tlc-2w", false, &["-interp", "-workers", "2"], &[]),
        ("compile-tlc-1w", false, &["-compile", "-workers", "1"], &[]),
        ("compile-tlc-2w", false, &["-compile", "-workers", "2"], &[]),
        ("default-1w", true, &["-workers", "1"], &[]),
        ("default-2w", true, &["-workers", "2"], &[]),
        ("compile-store-gc-1w", false, &["-compile", "-workers", "1"], &[("TLX_VALUE_STORE", "1")]),
        ("compile-store-gc-2w", false, &["-compile", "-workers", "2"], &[("TLX_VALUE_STORE", "1")]),
    ];
    for &(label, use_default, mode_args, extra_env) in cases {
        let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        cmd.dir(&dir)
            .args(["check", &tla_file])
            .args(extra_args)
            .args(mode_args)
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30));
        for &(k, v) in extra_env {
            cmd.env(k, v);
        }
        let out = cmd.run();
        check(label, out.code, &out.text());
    }
}

#[test]
fn next_error_precedes_same_state_fairness_error() {
    let cases: &[(&str, &str, &str, &str, i32, &str, &str)] = &[
        ("wf-tuple-oob-true", "x' = CASE x > 5 -> 1", "WF_x(<<{1}, {2}>>[x] = {})", "<>TRUE", 75, "CASE", "index 0"),
        ("wf-false-subscript", "x' = CASE x > 5 -> 1", "WF_FALSE(<<{1}, {2}>>[x] = {})", "<>TRUE", 75, "CASE", "index 0"),
        ("sf-tuple-oob-true", "x' = CASE x > 5 -> 1", "SF_x(<<{1}, {2}>>[x] = {})", "<>TRUE", 75, "CASE", "index 0"),
        ("wf-head-empty", "x' = CASE x > 5 -> 1", "WF_x(Head(<<>>) = 1)", "<>TRUE", 75, "CASE", "Head"),
        ("wf-tuple-oob-goal", "x' = CASE x > 5 -> 1", "WF_x(<<{1}, {2}>>[x] = {})", "<>(x = 1)", 75, "CASE", "index 0"),
        ("next-tuple-vs-wf-assert", "x' = <<1>>[0]", "WF_x(Assert(FALSE, \"wf\"))", "<>TRUE", 75, "index 0", "\"wf\""),
        ("next-head-vs-wf-assert", "x' = Head(<<>>)", "WF_x(Assert(FALSE, \"wf\"))", "<>TRUE", 255, "Head", "\"wf\""),
    ];
    for &(tag, next, fair, prop, expected_code, must_contain, must_not_contain) in cases {
        let tla = format!(
            "---- MODULE FairFirst ----\n\
             EXTENDS Integers, Sequences, TLC\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == {next}\n\
             Spec == Init /\\ [][Next]_x /\\ {fair}\n\
             Prop == {prop}\n\
             ====\n"
        );
        let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
        run_precedence_matrix(tag, "FairFirst", &tla, cfg, &["-deadlock"], |label, code, text| {
            assert_eq!(code, expected_code, "{tag} {label}: {text}");
            assert!(text.contains(must_contain), "{tag} {label} expected {must_contain:?} in: {text}");
            assert!(!text.contains(must_not_contain), "{tag} {label} unexpected {must_not_contain:?} in: {text}");
        });
    }
}

#[test]
fn same_state_safety_violation_and_deadlock_precede_fairness_error() {
    // 1. Invariant violation on successor x = 1 of x = 0 precedes WF error on x = 0.
    let inv_tla = r#"---- MODULE SameStateInv ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
Spec == Init /\ [][Next]_x /\ WF_x(Head(<<>>) = 1)
Prop == <>(x = 2)
====
"#;
    let inv_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    run_precedence_matrix("same-state-inv", "SameStateInv", inv_tla, inv_cfg, &["-deadlock"], |label, code, text| {
        assert_eq!(code, 12, "inv {label}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "inv {label}: {text}");
    });

    // 2. Action property violation on x = 0 -> x' = 1 precedes WF error on x = 0.
    let ap_tla = r#"---- MODULE SameStateAP ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1
ActProp == [][x' # 1]_x
Spec == Init /\ [][Next]_x /\ WF_x(Head(<<>>) = 1)
Prop == <>(x = 2)
====
"#;
    let ap_cfg = "SPECIFICATION Spec\nPROPERTY ActProp\nPROPERTY Prop\n";
    run_precedence_matrix("same-state-ap", "SameStateAP", ap_tla, ap_cfg, &["-deadlock"], |label, code, text| {
        assert_eq!(code, 13, "ap {label}: {text}");
        assert!(text.contains("Action property ActProp is violated."), "ap {label}: {text}");
    });

    // 3. Deadlock at x = 0 precedes WF error on x = 0 when deadlock checking is on.
    let dl_tla = r#"---- MODULE SameStateDL ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == FALSE
Spec == Init /\ [][Next]_x /\ WF_x(Head(<<>>) = 1)
Prop == <>(x = 1)
====
"#;
    let dl_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    run_precedence_matrix("same-state-dl", "SameStateDL", dl_tla, dl_cfg, &[], |label, code, text| {
        assert_eq!(code, 11, "dl {label}: {text}");
        assert!(text.contains("Deadlock reached."), "dl {label}: {text}");
    });

    // 4. Per-successor invariant check runs strictly before WF_x on the same
    // state (observed via TLCGet/TLCSet register ordering).
    let order_tla = r#"---- MODULE SameStateOrder ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x' = 1
Inv == x = 0 \/ TLCGet(1) = 0
Spec == Init /\ [][Next]_x /\ WF_x(TLCSet(1, 1) /\ Head(<<>>) = 1)
Prop == <>(x = 2)
====
"#;
    let order_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    run_precedence_matrix("same-state-order", "SameStateOrder", order_tla, order_cfg, &["-deadlock"], |label, code, text| {
        assert_eq!(code, 255, "order {label}: {text}");
        assert!(text.contains("Head"), "order {label}: {text}");
        assert!(!text.contains("Invariant Inv is violated."), "order {label}: {text}");
    });

    // 5. Multi-successor deferral: effectful fairness or tableau state atoms on
    // the first successor must not mutate registers before the second
    // successor's invariant check (both disjunct orders must report Inv).
    for (tag, disjuncts) in [("first-then-second", "x' = 1 \\/ x' = 2"), ("second-then-first", "x' = 2 \\/ x' = 1")] {
        let fair_multi_tla = format!(
            "---- MODULE MultiSuccFair ----\n\
             EXTENDS Integers, TLC\n\
             VARIABLE x\n\
             Init == x = 0 /\\ TLCSet(1, 0)\n\
             Next == IF x = 0 THEN ({disjuncts}) ELSE UNCHANGED x\n\
             Inv == x # 2 \\/ TLCGet(1) = 1\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(TLCSet(1, 1) /\\ x' = 1)\n\
             Prop == <>(x # 0)\n\
             ====\n"
        );
        let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
        run_precedence_matrix(&format!("multi-fair-{tag}"), "MultiSuccFair", &fair_multi_tla, cfg, &["-deadlock"], |label, code, text| {
            assert_eq!(code, 12, "multi-fair {tag} {label}: {text}");
            assert!(text.contains("Invariant Inv is violated."), "multi-fair {tag} {label}: {text}");
            assert!(text.contains("x = 2"), "multi-fair {tag} {label}: {text}");
        });

        let tab_multi_tla = format!(
            "---- MODULE MultiSuccTab ----\n\
             EXTENDS Integers, TLC\n\
             VARIABLE x\n\
             Init == x = 0 /\\ TLCSet(1, 0)\n\
             Next == IF x = 0 THEN ({disjuncts}) ELSE UNCHANGED x\n\
             Inv == x # 2 \\/ TLCGet(1) = 1\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == <>(TLCSet(1, 1) /\\ x = 1)\n\
             ====\n"
        );
        run_precedence_matrix(&format!("multi-tab-{tag}"), "MultiSuccTab", &tab_multi_tla, cfg, &["-deadlock"], |label, code, text| {
            assert_eq!(code, 12, "multi-tab {tag} {label}: {text}");
            assert!(text.contains("Invariant Inv is violated."), "multi-tab {tag} {label}: {text}");
            assert!(text.contains("x = 2"), "multi-tab {tag} {label}: {text}");
        });
    }

    // 6. Pure Next/Inv with effectful fairness (PrintT only in WF_x):
    // `atoms.has_effects()` alone must defer edge evaluation until all
    // successors pass Inv, so PrintT on the first successor never prints.
    let print_tla = r#"---- MODULE PureStepEffectFair ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 \/ x' = 2
Inv == x # 2
Spec == Init /\ [][Next]_x /\ WF_x(PrintT("wf-should-not-print") /\ x' = 1)
Prop == <>(x # 0)
====
"#;
    let print_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    run_precedence_matrix("pure-step-effect-fair", "PureStepEffectFair", print_tla, print_cfg, &["-deadlock"], |label, code, text| {
        assert_eq!(code, 12, "pure-step-effect-fair {label}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "pure-step-effect-fair {label}: {text}");
        assert!(!text.contains("wf-should-not-print"), "pure-step-effect-fair {label} printed WF prematurely: {text}");
    });
}

#[test]
fn earlier_state_fairness_error_precedes_later_state_next_error() {
    let tla = r#"---- MODULE CrossStateLive ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN x' = 1 ELSE x' = CASE FALSE -> 1
Spec == Init /\ [][Next]_x /\ WF_x(<<{1}>>[x + 2] = {})
Prop == <>(x = 1)
====
"#;
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    run_precedence_matrix("cross-state-live", "CrossStateLive", tla, cfg, &["-deadlock"], |label, code, text| {
        assert_eq!(code, 255, "{label}: {text}");
        assert!(text.contains("index 2"), "{label}: {text}");
        assert!(!text.contains("CASE"), "{label}: {text}");
        if label.ends_with("-1w") {
            assert!(text.contains("2 states generated, 2 distinct states found, 1 states left on queue"), "{label}: {text}");
        }
    });
}

/// Constrained fan-out under a tight `TLX_VALUE_STORE` budget (`-maxmem 4M`):
/// 1,499 of 1,500 wide-bag branches are rejected by `CONSTRAINT`. Neither a
/// pure liveness property with an effectful `INVARIANT` (`TLCSet`) nor
/// effectful liveness atoms (tableau-only or fairness action atoms) may pin
/// rejected value-store handles across GC.
#[test]
fn constrained_fanout_releases_rejected_store_handles_with_liveness() {
    let cases: &[(&str, &str, &str, &str)] = &[
        ("pure-live-effectful-inv", "Init /\\ [][Next]_vars", "<>TRUE", "INVARIANT Inv\n"),
        ("effectful-tableau-no-actions", "Init /\\ [][Next]_vars", "<>(TLCSet(1, branch) /\\ n = 0)", ""),
        ("effectful-fairness-staged", "Init /\\ [][Next]_vars /\\ WF_branch(TLCSet(1, branch) /\\ branch' = 1)", "<>(n = 0)", ""),
    ];
    for &(tag, spec_def, prop_def, extra_cfg) in cases {
        let tla = format!(
            "---- MODULE WideStore ----\n\
             EXTENDS Naturals, Sequences, TLC\n\
             VARIABLES bag, n, branch\n\
             vars == <<bag, n, branch>>\n\
             K(i) == [id |-> i, log |-> <<i, {{0..0, {{1}}}}>>]\n\
             Init == bag = (K(0) :> 0) /\\ n = 0 /\\ branch = 0\n\
             Next == \\/ n < 250 /\\ bag' = bag @@ (K(n + 1) :> n) /\\ n' = n + 1 /\\ branch' = 0\n\
             \x20       \\/ n = 250 /\\ branch = 0 /\\ \\E b \\in 1..1500 :\n\
             \x20            bag' = bag @@ (K(1000 + b) :> b) /\\ n' = 251 /\\ branch' = b\n\
             Bound == branch <= 1\n\
             Inv == TLCSet(1, branch)\n\
             Spec == {spec_def}\n\
             Prop == {prop_def}\n\
             ====\n"
        );
        let cfg = format!("SPECIFICATION Spec\nCONSTRAINT Bound\n{extra_cfg}PROPERTY Prop\nCHECK_DEADLOCK FALSE\n");
        let dir = tlx_testkit::TempDir::with_spec(tag, &tla, &cfg);
        let out = tlx_testkit::tlx!()
            .dir(&dir)
            .args(["check", "WideStore.tla", "-compile", "-workers", "1", "-maxmem", "4M"])
            .env("TLX_VALUE_STORE", "1")
            .env("TLX_PRERUN", "10")
            .env("TLX_PRERUN_REUSE", "0")
            .env("TLX_NO_NATIVE", "1")
            .env("TLX_ARCHIVE", "0")
            .timeout(std::time::Duration::from_secs(60))
            .run();
        let text = out.text();
        assert_eq!(out.code, 0, "{tag}: {text}");
        assert!(text.contains("1751 states generated, 252 distinct states found, 0 states left on queue."), "{tag}: {text}");
    }
}

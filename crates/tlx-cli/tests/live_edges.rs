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
            assert!(
                !text.contains("Checking temporal properties for the "),
                "{name} {args:?} printed spurious post-search temporal banner: {text}"
            );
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
             Prop == <>(x = 1 /\\ TLCSet(1, 1))\n\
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

/// Unbounded variants of LE1 (state tableau), LE2 (action PEM), and LE3
/// (fairness ENABLED) have no state-space cap and must halt immediately when
/// the liveness atom fails, matching TLC's exact 1-worker counts and exit 255
/// without emitting the post-search `TLC_CHECKING_TEMPORAL_PROPS` banner.
#[test]
fn unbounded_live_atom_errors_halt_early_across_modes() {
    let cases: &[(&str, &str, &str, &str)] = &[
        (
            "unbounded-le1-tableau",
            "---- MODULE UnboundedLE1 ----\n\
             EXTENDS Naturals\n\
             VARIABLES n\n\
             Init == n = 0\n\
             Next == n' = n + 1\n\
             Spec == Init /\\ [][Next]_n /\\ WF_n(Next)\n\
             Prop == <>(10 \\div (n - 2) = 99)\n\
             ====\n",
            "3 states generated, 3 distinct states found, 1 states left on queue.",
            "The depth of the complete state graph search is 3.",
        ),
        (
            "unbounded-le2-action",
            "---- MODULE UnboundedLE2 ----\n\
             EXTENDS Naturals\n\
             VARIABLES n\n\
             Init == n = 0\n\
             Next == n' = n + 1\n\
             Spec == Init /\\ [][Next]_n /\\ WF_n(Next)\n\
             Prop == []<><<n' = 10 \\div (n - 2)>>_n\n\
             ====\n",
            "4 states generated, 4 distinct states found, 1 states left on queue.",
            "The depth of the complete state graph search is 4.",
        ),
        (
            "unbounded-le3-fairness",
            "---- MODULE UnboundedLE3 ----\n\
             EXTENDS Naturals\n\
             VARIABLES x\n\
             Init == x = 0\n\
             Next == x' = x + 1\n\
             Bad == x' = 10 \\div (x - 2)\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(Bad)\n\
             Prop == <>(x = 4)\n\
             ====\n",
            "4 states generated, 4 distinct states found, 1 states left on queue.",
            "The depth of the complete state graph search is 4.",
        ),
    ];
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let modes: &[(&str, bool, &[&str])] = &[
        ("interp-tlc-1w", false, &["-interp", "-workers", "1"]),
        ("interp-tlc-4w", false, &["-interp", "-workers", "4"]),
        ("compile-tlc-1w", false, &["-compile", "-workers", "1"]),
        ("compile-tlc-4w", false, &["-compile", "-workers", "4"]),
        ("default-1w", true, &["-workers", "1"]),
        ("default-4w", true, &["-workers", "4"]),
    ];
    for &(tag, tla, want_counts, want_depth) in cases {
        let module = tla.lines().next().unwrap().split_whitespace().nth(2).unwrap();
        let file = format!("{module}.tla");
        let dir = tlx_testkit::TempDir::with_spec(tag, tla, cfg);
        for &(label, use_default, mode_args) in modes {
            let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
            let out = cmd
                .dir(&dir)
                .args(["check", &file])
                .args(mode_args)
                .env("TLX_PARANOID", "1")
                .timeout(std::time::Duration::from_secs(30))
                .run();
            let text = out.text();
            assert_eq!(out.code, 255, "{tag} {label}: {text}");
            assert!(text.contains("The second argument of \\div is 0."), "{tag} {label}: {text}");
            assert!(text.contains(want_counts), "{tag} {label}: expected {want_counts:?} in:\n{text}");
            assert!(text.contains(want_depth), "{tag} {label}: expected {want_depth:?} in:\n{text}");
            assert!(
                !text.contains("Checking temporal properties for the "),
                "{tag} {label} printed spurious post-search temporal banner:\n{text}"
            );
        }
    }
}

/// A tableau error on the first initial state of a large `Init` must stop
/// immediately (matching TLC's `DoInitFunctor.addElement` -> `addInitState`),
/// without enumerating the remaining 99,999 initial states or reporting an
/// invariant violation on `x = 2`.
#[test]
fn large_init_tableau_error_halts_before_remaining_inits_and_invariants() {
    let tla = r#"---- MODULE LargeInitLiveErr ----
EXTENDS Naturals
VARIABLE x
Init == x \in 1..100000
Next == UNCHANGED x
Inv == x = 1
Spec == Init /\ [][Next]_x
Prop == <>(10 \div (x - 1) = 0)
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("large-init-live-err", tla, cfg);
    let modes: &[(&str, bool, &[&str], &[(&str, &str)])] = &[
        ("interp-tlc-1w", false, &["-interp", "-workers", "1"], &[]),
        ("interp-tlc-4w", false, &["-interp", "-workers", "4"], &[]),
        ("compile-tlc-1w", false, &["-compile", "-workers", "1"], &[]),
        ("compile-tlc-4w", false, &["-compile", "-workers", "4"], &[]),
        ("default-1w", true, &["-workers", "1"], &[]),
        ("default-4w", true, &["-workers", "4"], &[]),
        ("compile-store-gc-1w", false, &["-compile", "-workers", "1"], &[("TLX_VALUE_STORE", "1")]),
    ];
    for &(label, use_default, mode_args, extra_env) in modes {
        let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        cmd.dir(&dir)
            .args(["check", "LargeInitLiveErr.tla", "-deadlock"])
            .args(mode_args)
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30));
        for &(k, v) in extra_env {
            cmd.env(k, v);
        }
        let out = cmd.run();
        let text = out.text();
        assert_eq!(out.code, 255, "{label}: {text}");
        assert!(text.contains("The second argument of \\div is 0."), "{label}: {text}");
        assert!(text.contains("1 states generated, 1 distinct states found"), "{label}: {text}");
        assert!(!text.contains("Invariant Inv is violated."), "{label} checked later initial states:\n{text}");
        assert!(!text.contains("Finished computing initial states:"), "{label} printed init_done after init live error:\n{text}");
        assert!(!text.contains("Checking temporal properties for the "), "{label} printed spurious post-search temporal banner:\n{text}");
    }
}

/// Halting primary BFS on a liveness atom error prevents executing unreachable
/// deeper-level `PrintT` side effects, while still preserving safety-before-
/// liveness precedence on the same state and across parallel workers on the
/// same BFS level.
#[test]
fn live_error_suppresses_deeper_prints_and_preserves_safety_precedence() {
    // 1. Deeper-level `PrintT` is never executed after a depth-1 liveness error
    //    (both `-workers 1` and `-workers 4`).
    let print_tla = r#"---- MODULE NoDeeperPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == IF x >= 2 THEN PrintT("UNREACHABLE_DEPTH_3") /\ x' = x + 1 ELSE x' = x + 1
Spec == Init /\ [][Next]_x
Prop == <>(10 \div (x - 1) = 0)
====
"#;
    let print_cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("no-deeper-print", print_tla, print_cfg);
    for (label, use_default, mode_args) in [
        ("interp-1w", false, &["-interp", "-workers", "1"][..]),
        ("interp-4w", false, &["-interp", "-workers", "4"][..]),
        ("compile-1w", false, &["-compile", "-workers", "1"][..]),
        ("compile-4w", false, &["-compile", "-workers", "4"][..]),
        ("default-1w", true, &["-workers", "1"][..]),
        ("default-4w", true, &["-workers", "4"][..]),
    ] {
        let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        let out = cmd
            .dir(&dir)
            .args(["check", "NoDeeperPrint.tla"])
            .args(mode_args)
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30))
            .run();
        let text = out.text();
        assert_eq!(out.code, 255, "{label}: {text}");
        assert!(text.contains("The second argument of \\div is 0."), "{label}: {text}");
        assert!(!text.contains("UNREACHABLE_DEPTH_3"), "{label} executed unreachable deeper-level PrintT:\n{text}");
        assert!(text.contains("2 states generated, 2 distinct states found, 1 states left on queue."), "{label}: {text}");
    }

    // 2. Same-state safety violation (`x = 2`) still precedes a failing liveness
    //    atom on another successor (`x = 1`) in both disjunct orders.
    for (tag, disjuncts) in [("live-then-inv", "x' = 1 \\/ x' = 2"), ("inv-then-live", "x' = 2 \\/ x' = 1")] {
        let tla = format!(
            "---- MODULE SameStateLiveVsInv ----\n\
             EXTENDS Naturals\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == IF x = 0 THEN ({disjuncts}) ELSE UNCHANGED x\n\
             Inv == x # 2\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == <>(10 \\div (x - 1) = 0)\n\
             ====\n"
        );
        let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
        run_precedence_matrix(
            &format!("same-state-live-inv-{tag}"),
            "SameStateLiveVsInv",
            &tla,
            cfg,
            &["-deadlock"],
            |label, code, text| {
                assert_eq!(code, 12, "{tag} {label}: {text}");
                assert!(text.contains("Invariant Inv is violated."), "{tag} {label}: {text}");
                assert!(!text.contains("\\div is 0"), "{tag} {label}: {text}");
            },
        );
    }

    // 3. Multi-worker same-level safety precedence: at depth 2, state `x = 1`
    //    (earlier in 1-worker BFS order) generates an invariant violation `x = 10`,
    //    while sibling state `x = 2` hits a liveness action error. Multi-worker
    //    BFS must finish the level so `x = 1`'s safety violation is not lost.
    let sibling_tla = r#"---- MODULE SameLevelSafety ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == CASE x = 0 -> (x' = 1 \/ x' = 2)
          [] x = 1 -> x' = 10
          [] x = 2 -> x' = 20
          [] OTHER -> UNCHANGED x
Inv == x # 10
Spec == Init /\ [][Next]_x
Prop == []<><<x' = 10 \div (x - 2)>>_x
====
"#;
    let sibling_cfg = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("same-level-safety", sibling_tla, sibling_cfg);
    for (label, use_default, mode_args) in [
        ("interp-1w", false, &["-interp", "-workers", "1"][..]),
        ("interp-4w", false, &["-interp", "-workers", "4"][..]),
        ("compile-1w", false, &["-compile", "-workers", "1"][..]),
        ("compile-4w", false, &["-compile", "-workers", "4"][..]),
        ("default-4w", true, &["-workers", "4"][..]),
    ] {
        let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        let out = cmd
            .dir(&dir)
            .args(["check", "SameLevelSafety.tla", "-deadlock"])
            .args(mode_args)
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30))
            .run();
        let text = out.text();
        assert_eq!(out.code, 12, "{label}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "{label}: {text}");
        assert!(!text.contains("\\div is 0"), "{label}: {text}");
    }
}

/// Initial-state liveness probing must evaluate only initial tableau nodes
/// (`tableau_initial_checks`), matching `LiveCheck.addInitState`, so a
/// non-initial tableau node cannot mask a failing initial-state invariant.
#[test]
fn init_probe_uses_initial_tableau_nodes_only() {
    let tla = r#"---- MODULE InitTableauNodesOnly ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 1
Next == x' = 1
Inv == x = 0
IdView == x
Prop == [](x = 0 => [](x = 1 => Head(<<>>) = x))
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\n";
    run_precedence_matrix("init-tab-noninit", "InitTableauNodesOnly", tla, cfg, &[], |label, code, text| {
        assert_eq!(code, 12, "{label}: {text}");
        assert!(text.contains("Invariant Inv is violated by the initial state:"), "{label}: {text}");
        assert!(!text.contains("Head"), "{label} evaluated non-initial tableau node:\n{text}");
    });
    // Identity VIEW control must agree on `Inv` violated (exit 12).
    let view_cfg = format!("{cfg}VIEW IdView\n");
    let dir = tlx_testkit::TempDir::with_spec("init-tab-noninit-view", tla, &view_cfg);
    for tier in ["-interp", "-compile"] {
        let out = tlx_testkit::tlx!()
            .dir(&dir)
            .args(["check", "InitTableauNodesOnly.tla", tier, "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30))
            .run();
        let text = out.text();
        assert_eq!(out.code, 12, "view {tier}: {text}");
        assert!(text.contains("Invariant Inv is violated by the initial state:"), "view {tier}: {text}");
    }

    // Companion control: when an initial tableau node DOES reach `Head(<<>>)` on
    // `x = 0`, the initial probe halts before checking `Inv`.
    let init_fail_tla = r#"---- MODULE InitTableauFailsOnInit ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 0
Inv == x = 1
Prop == [](x = 0 => [](x = 0 => <>(Head(<<>>) = x)))
====
"#;
    run_precedence_matrix("init-tab-fails-init", "InitTableauFailsOnInit", init_fail_tla, cfg, &[], |label, code, text| {
        assert_eq!(code, 255, "{label}: {text}");
        assert!(text.contains("Head"), "{label}: {text}");
        assert!(!text.contains("Invariant Inv is violated."), "{label}: {text}");
    });
}

/// Constraint-rejected transitions must evaluate only `ENABLED`-required
/// (`StateAtom::EnabledVia`) action atoms — never non-`ENABLED` temporal action
/// predicates — while still witnessing `ENABLED` for covered fairness actions.
#[test]
fn rejected_transitions_only_evaluate_enabled_required_action_atoms() {
    // 1. No fairness: non-ENABLED action predicate fails only on rejected 0 -> 99.
    //    Must NOT halt BFS and must reach `Inv` violation at 0 -> 1 -> 2.
    let plain_tla = r#"---- MODULE RejectedPlain ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN (x' = 1 \/ x' = 99) ELSE x' = 2
Limit == x < 99
Inv == x # 2
IdView == x
Prop == []<><<10 \div (x' - 99) = x>>_x
====
"#;
    let plain_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Limit\nINVARIANT Inv\nPROPERTY Prop\n";
    run_precedence_matrix("rejected-plain", "RejectedPlain", plain_tla, plain_cfg, &[], |label, code, text| {
        assert_eq!(code, 12, "{label}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "{label}: {text}");
        assert!(!text.contains("\\div is 0"), "{label} evaluated non-ENABLED atom on rejected edge:\n{text}");
    });

    // 2. Covered `WF_x(Next)` (`has_enabled_via() == true`) + effectful `Prop`
    //    (exercising both direct `rejected_action_in` and staged `action_staged_in`
    //    under `TLX_VALUE_STORE=1` + `defer_edges`): rejected 0 -> 99 evaluates
    //    only `WF_x(Next)`'s `EnabledVia` atom, NOT `Prop`'s failing action atom.
    let fair_tla = r#"---- MODULE RejectedWithFair ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN (x' = 1 \/ x' = 99) ELSE x' = 2
Limit == x < 99
Inv == x # 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == []<><<PrintT("admitted-step") /\ 10 \div (x' - 99) = x>>_x
====
"#;
    let fair_cfg = "SPECIFICATION Spec\nCONSTRAINT Limit\nINVARIANT Inv\nPROPERTY Prop\n";
    run_precedence_matrix("rejected-with-fair", "RejectedWithFair", fair_tla, fair_cfg, &[], |label, code, text| {
        assert_eq!(code, 12, "{label}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "{label}: {text}");
        assert!(!text.contains("\\div is 0"), "{label} evaluated non-ENABLED atom on rejected edge:\n{text}");
    });

    // 3. Positive ENABLED control: `0 -> 1` is rejected by `CONSTRAINT Limit`,
    //    but MUST still witness `ENABLED <<Next>>_x` for `WF_x(Next)` so the
    //    stuttering path `0 -> 0 -> ...` is unfair and `Prop == <>(x = 1)` holds.
    let enabled_tla = r#"---- MODULE RejectedWitnessesEnabled ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Limit == x = 0
IdView == x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>(x = 1)
====
"#;
    let enabled_cfg = "SPECIFICATION Spec\nCONSTRAINT Limit\nPROPERTY Prop\n";
    run_precedence_matrix(
        "rejected-enabled-ctrl",
        "RejectedWitnessesEnabled",
        enabled_tla,
        enabled_cfg,
        &["-deadlock"],
        |label, code, text| {
            assert_eq!(code, 0, "{label}: {text}");
            assert!(text.contains("No error has been found."), "{label}: {text}");
        },
    );
    let view_cfg = format!("{enabled_cfg}VIEW IdView\n");
    let dir = tlx_testkit::TempDir::with_spec("rejected-enabled-view", enabled_tla, &view_cfg);
    for tier in ["-interp", "-compile"] {
        let out = tlx_testkit::tlx!()
            .dir(&dir)
            .args(["check", "RejectedWitnessesEnabled.tla", tier, "-workers", "1", "-deadlock"])
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30))
            .run();
        let text = out.text();
        assert_eq!(out.code, 0, "view {tier}: {text}");
        assert!(text.contains("No error has been found."), "view {tier}: {text}");
    }
}

/// `ENABLED` existential short-circuiting on rejected fairness steps: once an
/// earlier step witnesses `ENABLED <<A>>_Sub`, later rejected steps must not
/// evaluate `Sub` (direct or staged); when a rejected step fails before any
/// witness is seen, `state_in` consults `ENABLED` in true source order.
#[test]
fn rejected_fairness_short_circuits_and_falls_back_in_source_order() {
    // 1. Admitted `1 -> 2` witnesses `ENABLED <<Next>>_Sub` before rejected
    //    `1 -> 3`; `Sub == <<10, 20>>[x]` must NOT fail on `x' = 3`.
    let short_tla = r#"---- MODULE RejectedEnabledShortCircuit ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == IF x = 1 THEN (x' = 2 \/ x' = 3) ELSE x' = 0
Limit == x <= 2
Sub == <<10, 20>>[x]
Spec == Init /\ [][Next]_x /\ WF_Sub(Next)
Prop == <>(x = 2)
Inv == x # 0
IdView == x
====
"#;
    let cfg = "SPECIFICATION Spec\nCONSTRAINT Limit\nPROPERTY Prop\nINVARIANT Inv\n";
    run_precedence_matrix("rejected-enabled-short", "RejectedEnabledShortCircuit", short_tla, cfg, &[], |label, code, text| {
        assert_eq!(code, 12, "{label}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "{label}: {text}");
        assert!(!text.contains("index 3"), "{label} evaluated Sub on rejected step after witness:\n{text}");
    });
    let view_cfg = format!("{cfg}VIEW IdView\n");
    let dir = tlx_testkit::TempDir::with_spec("rejected-enabled-short-view", short_tla, &view_cfg);
    for tier in ["-interp", "-compile"] {
        let out = tlx_testkit::tlx!()
            .dir(&dir)
            .args(["check", "RejectedEnabledShortCircuit.tla", tier, "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30))
            .run();
        let text = out.text();
        assert_eq!(out.code, 12, "view {tier}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "view {tier}: {text}");
    }

    // 2. Same scenario with effectful `Prop` so `defer_edges` stages rejected
    //    `1 -> 3` under `TLX_VALUE_STORE=1` (`action_staged_in`).
    let staged_tla = r#"---- MODULE RejectedEnabledStaged ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 1
Next == IF x = 1 THEN (x' = 2 \/ x' = 3) ELSE x' = 0
Limit == x <= 2
Sub == <<10, 20>>[x]
Spec == Init /\ [][Next]_x /\ WF_Sub(Next)
Prop == <>(PrintT("ok") /\ x = 2)
Inv == x # 0
====
"#;
    run_precedence_matrix("rejected-enabled-staged", "RejectedEnabledStaged", staged_tla, cfg, &[], |label, code, text| {
        assert_eq!(code, 12, "{label}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "{label}: {text}");
        assert!(!text.contains("index 3"), "{label} evaluated Sub on staged rejected step after witness:\n{text}");
    });

    // 3. Reverse disjunct order (`x' = 3 \/ x' = 2`): in true TLC source order,
    //    `ENABLED <<Next>>_Sub` evaluates `x' = 3` first and fails on `Sub(3)`.
    let rev_tla = r#"---- MODULE RejectedEnabledReverse ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == IF x = 1 THEN (x' = 3 \/ x' = 2) ELSE x' = 0
Limit == x <= 2
Sub == <<10, 20>>[x]
Spec == Init /\ [][Next]_x /\ WF_Sub(Next)
Prop == <>(x = 2)
Inv == x # 0
====
"#;
    run_precedence_matrix("rejected-enabled-rev", "RejectedEnabledReverse", rev_tla, cfg, &[], |label, code, text| {
        assert_eq!(code, 255, "{label}: {text}");
        assert!(text.contains("index 3"), "{label} expected source-order Sub(3) error:\n{text}");
        assert!(!text.contains("Invariant Inv is violated."), "{label}: {text}");
    });

    // 4. Multi-action `Next == B \/ A` under `VIEW IdView` (no `ActionMasks`):
    //    `B` generates rejected `1 -> 3` BEFORE `A` generates `1 -> 2`, while
    //    `WF_Sub(A)` only quantifies over `A` (which never visits `x' = 3`).
    //    Speculative error on `1 -> 3` must defer to `ENABLED <<A>>_Sub` and
    //    reach `Inv` violated (exit 12).
    let multi_act_tla = r#"---- MODULE RejectedEnabledMultiAct ----
EXTENDS Integers
VARIABLE x
Init == x = 1
A == x = 1 /\ x' = 2
B == x = 1 /\ x' = 3
C == x # 1 /\ x' = 0
Next == B \/ A \/ C
Limit == x <= 2
Sub == <<10, 20>>[x]
Spec == Init /\ [][Next]_x /\ WF_Sub(A)
Prop == <>(x = 2)
Inv == x # 0
IdView == x
====
"#;
    let dir = tlx_testkit::TempDir::with_spec("rejected-enabled-multiact", multi_act_tla, &view_cfg);
    for tier in ["-interp", "-compile"] {
        let out = tlx_testkit::tlx!()
            .dir(&dir)
            .args(["check", "RejectedEnabledMultiAct.tla", tier, "-workers", "1"])
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30))
            .run();
        let text = out.text();
        assert_eq!(out.code, 12, "multi-act {tier}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "multi-act {tier}: {text}");
        assert!(!text.contains("index 3"), "multi-act {tier} failed on unrelated rejected action:\n{text}");
    }
}

/// When `init_phase` stops on an initial-state liveness error under `-dump`,
/// `DumpObserver::stop` must not clear the stop flag: only the first initial
/// state is dumped and `Next` is never expanded.
#[test]
fn dump_observer_preserves_init_live_error_stop() {
    let tla = r#"---- MODULE DumpInitLiveErr ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 1..100
Next == x < 200 /\ PrintT("EXPANDED") /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == <>(10 \div (x - 1) = 0)
====
"#;
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = tlx_testkit::TempDir::with_spec("dump-init-live-err", tla, cfg);
    for (label, use_default, mode_args) in [
        ("interp-1w", false, &["-interp", "-workers", "1"][..]),
        ("compile-1w", false, &["-compile", "-workers", "1"][..]),
        ("compile-4w", false, &["-compile", "-workers", "4"][..]),
        ("default-1w", true, &["-workers", "1"][..]),
    ] {
        let dump_path = dir.child_path(&format!("{label}.dump"));
        let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        let out = cmd
            .dir(&dir)
            .args(["check", "DumpInitLiveErr.tla", "-dump", dump_path.to_str().unwrap()])
            .args(mode_args)
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30))
            .run();
        let text = out.text();
        assert_eq!(out.code, 255, "{label}: {text}");
        assert!(text.contains("The second argument of \\div is 0."), "{label}: {text}");
        assert!(text.contains("1 states generated, 1 distinct states found"), "{label}: {text}");
        assert!(!text.contains("EXPANDED"), "{label} expanded Next after init live error:\n{text}");
        let dumped = std::fs::read_to_string(&dump_path).unwrap_or_else(|e| panic!("{label}: read dump: {e}"));
        assert!(dumped.contains("x = 1"), "{label} dump missing initial state 1:\n{dumped}");
        assert!(!dumped.contains("State 2:") && !dumped.contains("x = 2"), "{label} dump enumerated beyond state 1:\n{dumped}");
    }
}

/// Strong-fairness `StateAtom::EnabledVia` must preserve `ENABLED <<Fair>>_Sub`
/// source order regardless of `Next` disjunct order or admitted/rejected
/// partitioning (e.g., `concrete.rs` under `VIEW` + `TLX_VALUE_STORE=1`).
#[test]
fn strong_fairness_preserves_source_order_across_next_and_partitioning() {
    let make_tla = |name: &str, next_order: &str, fair_order: &str| {
        format!(
            r#"---- MODULE {name} ----
EXTENDS Integers
VARIABLE x
Init == x = 1
A == x = 1 /\ x' = 2
B == x = 1 /\ x' = 3
Next == {next_order} \/ (x = 2 /\ x' = 1)
Limit == x <= 2
Sub == <<10, 20>>[x]
Fair == {fair_order}
Spec == Init /\ [][Next]_x /\ SF_Sub(Fair)
Prop == <>(x = 2)
IdView == x
====
"#
        )
    };
    let base_cfg = "SPECIFICATION Spec\nCONSTRAINT Limit\nPROPERTY Prop\n";
    let view_cfg = format!("{base_cfg}VIEW IdView\n");

    for (slug, name, next_order, fair_order, expect_err) in [
        ("sf-ab-ba", "SfNextABFairBA", "A \\/ B", "B \\/ A", true),
        ("sf-ba-ba", "SfNextBAFairBA", "B \\/ A", "B \\/ A", true),
        ("sf-ab-ab", "SfNextABFairAB", "A \\/ B", "A \\/ B", false),
        ("sf-ba-ab", "SfNextBAFairAB", "B \\/ A", "A \\/ B", false),
    ] {
        let tla = make_tla(name, next_order, fair_order);
        let check = |label: &str, code: i32, text: &str| {
            if expect_err {
                assert_eq!(code, 255, "{slug}/{label}: {text}");
                assert!(text.contains("index 3"), "{slug}/{label} expected index 3 error:\n{text}");
            } else {
                assert_eq!(code, 0, "{slug}/{label}: {text}");
                assert!(text.contains("No error has been found."), "{slug}/{label}: {text}");
            }
        };
        run_precedence_matrix(slug, name, &tla, base_cfg, &[], check);
        // Also exercise concrete liveness (`VIEW`) with `TLX_VALUE_STORE=1`,
        // which partitions admitted and rejected steps in `expand_concrete_gc`.
        let vdir = tlx_testkit::TempDir::with_spec(&format!("{slug}-view"), &tla, &view_cfg);
        for tier in ["-interp", "-compile"] {
            let out = tlx_testkit::tlx!()
                .dir(&vdir)
                .args(["check", &format!("{name}.tla"), tier, "-workers", "1"])
                .env("TLX_PARANOID", "1")
                .env("TLX_VALUE_STORE", "1")
                .timeout(std::time::Duration::from_secs(30))
                .run();
            check(&format!("view-store{tier}"), out.code, &out.text());
        }
    }
}

const VIEW_SYM_MODES: &[(&str, bool, &[&str])] = &[
    ("interp-tlc-1w", false, &["-interp", "-workers", "1"]),
    ("interp-tlc-4w", false, &["-interp", "-workers", "4"]),
    ("compile-tlc-1w", false, &["-compile", "-workers", "1"]),
    ("compile-tlc-4w", false, &["-compile", "-workers", "4"]),
    ("default-1w", true, &["-workers", "1"]),
    ("default-4w", true, &["-workers", "4"]),
    ("compile-cov-2w", false, &["-compile", "-coverage", "1", "-workers", "2"]),
];

fn run_view_sym_mode_matrix(tag: &str, tla: &str, cfg: &str, modes: &[(&str, bool, &[&str])], check: impl Fn(&str, i32, &str)) {
    let module = tla.lines().next().unwrap().split_whitespace().nth(2).unwrap();
    let file = format!("{module}.tla");
    let dir = tlx_testkit::TempDir::with_spec(tag, tla, cfg);
    for &(label, use_default, mode_args) in modes {
        let mut cmd = if use_default { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
        let out = cmd
            .dir(&dir)
            .args(["check", &file, "-deadlock"])
            .args(mode_args)
            .env("TLX_PARANOID", "1")
            .timeout(std::time::Duration::from_secs(30))
            .run();
        check(label, out.code, &out.text());
    }
}

/// Unbounded state spaces with `VIEW`, `SYMMETRY` (`-tlc` and default), and
/// multi-worker `-coverage` must still probe liveness atoms online and halt
/// immediately at depth 0/1 on `DivisionByZero` (exit 255) and `Assert`
/// (exit 14) without emitting the post-search temporal-checking banner.
#[test]
fn unbounded_view_live_errors_halt_early() {
    let cases: &[(&str, &str, &str, i32, &str)] = &[
        (
            "view-init-div0",
            "---- MODULE ViewInitDiv0 ----\n\
             EXTENDS Naturals\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = x + 1\n\
             IdView == x\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == <>(1 \\div x = 0)\n\
             ====\n",
            "SPECIFICATION Spec\nVIEW IdView\nPROPERTY Prop\n",
            255,
            "The second argument of \\div is 0.",
        ),
        (
            "view-init-assert",
            "---- MODULE ViewInitAssert ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = x + 1\n\
             IdView == x\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == <>(Assert(x # 0, \"view-init-assert\"))\n\
             ====\n",
            "SPECIFICATION Spec\nVIEW IdView\nPROPERTY Prop\n",
            14,
            "view-init-assert",
        ),
        (
            "view-depth1-tableau-div0",
            "---- MODULE ViewDepth1TabDiv0 ----\n\
             EXTENDS Naturals\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = x + 1\n\
             IdView == x\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == []<>(x = 1 => 1 \\div (x - 1) = 0)\n\
             ====\n",
            "SPECIFICATION Spec\nVIEW IdView\nPROPERTY Prop\n",
            255,
            "The second argument of \\div is 0.",
        ),
        (
            "view-depth1-action-div0",
            "---- MODULE ViewDepth1ActDiv0 ----\n\
             EXTENDS Naturals\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = x + 1\n\
             IdView == x\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == []<><<x = 1 /\\ x' = 1 \\div (x - 1)>>_x\n\
             ====\n",
            "SPECIFICATION Spec\nVIEW IdView\nPROPERTY Prop\n",
            255,
            "The second argument of \\div is 0.",
        ),
        (
            "view-depth1-wf-assert",
            "---- MODULE ViewDepth1WfAssert ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = x + 1\n\
             IdView == x\n\
             Bad == x = 1 /\\ Assert(FALSE, \"view-wf-assert\") /\\ x' = 2\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(Bad)\n\
             Prop == <>(x = 2)\n\
             ====\n",
            "SPECIFICATION Spec\nVIEW IdView\nPROPERTY Prop\n",
            14,
            "view-wf-assert",
        ),
        (
            "view-coarse-dup-tableau",
            "---- MODULE ViewCoarseDupTab ----\n\
             EXTENDS Naturals\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\n\
             Next == x' = x + 1 /\\ y' \\in {0, 1}\n\
             CoarseView == x\n\
             Spec == Init /\\ [][Next]_<<x, y>>\n\
             Prop == <>(x = 1 /\\ y = 1 => 1 \\div (y - 1) = 0)\n\
             ====\n",
            "SPECIFICATION Spec\nVIEW CoarseView\nPROPERTY Prop\n",
            255,
            "The second argument of \\div is 0.",
        ),
        (
            "view-coarse-dup-tableau-effectful",
            "---- MODULE ViewCoarseDupTabEff ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\n\
             Next == x' = x + 1 /\\ y' \\in {0, 1}\n\
             CoarseView == x\n\
             Spec == Init /\\ [][Next]_<<x, y>>\n\
             Prop == <>(x = 1 /\\ y = 1 => PrintT(x) /\\ 1 \\div (y - 1) = 0)\n\
             ====\n",
            "SPECIFICATION Spec\nVIEW CoarseView\nPROPERTY Prop\n",
            255,
            "The second argument of \\div is 0.",
        ),
        (
            "view-coarse-high-fanout-effectful",
            "---- MODULE ViewCoarseFanoutEff ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLES x, y\n\
             Init == x \\in 1..400 /\\ y = 0\n\
             Next == x' = x /\\ y' \\in 1..400\n\
             V == x\n\
             Spec == Init /\\ [][Next]_<<x, y>>\n\
             Prop == <>(y = 1 /\\ PrintT(y) /\\ 1 \\div (y - 1) = 0)\n\
             ====\n",
            "SPECIFICATION Spec\nVIEW V\nPROPERTY Prop\n",
            255,
            "The second argument of \\div is 0.",
        ),
    ];
    for &(tag, tla, cfg, expected_exit, want_msg) in cases {
        run_view_sym_mode_matrix(tag, tla, cfg, VIEW_SYM_MODES, |label, code, text| {
            assert_eq!(code, expected_exit, "{tag} {label}: {text}");
            assert!(text.contains(want_msg), "{tag} {label} missing {want_msg:?}:\n{text}");
            assert!(
                !text.contains("Checking temporal properties for the "),
                "{tag} {label} printed spurious post-search temporal banner:\n{text}"
            );
        });
    }
}

#[test]
fn unbounded_symmetry_live_errors_halt_early() {
    let cases: &[(&str, &str, &str, i32, &str)] = &[
        (
            "sym-depth1-div0",
            "---- MODULE SymDepth1Div0 ----\n\
             EXTENDS Naturals, TLC\n\
             CONSTANT S\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y \\in S\n\
             Next == x' = x + 1 /\\ y' \\in S\n\
             Sym == Permutations(S)\n\
             Spec == Init /\\ [][Next]_<<x, y>>\n\
             Prop == []<>(x = 1 => 1 \\div (x - 1) = 0)\n\
             ====\n",
            "SPECIFICATION Spec\nCONSTANT S = {a, b}\nSYMMETRY Sym\nPROPERTY Prop\n",
            255,
            "The second argument of \\div is 0.",
        ),
        (
            "sym-depth1-assert",
            "---- MODULE SymDepth1Assert ----\n\
             EXTENDS Naturals, TLC\n\
             CONSTANT S\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y \\in S\n\
             Next == x' = x + 1 /\\ y' \\in S\n\
             Sym == Permutations(S)\n\
             Spec == Init /\\ [][Next]_<<x, y>>\n\
             Prop == []<>(x = 1 => Assert(x # 1, \"sym-depth1-assert\"))\n\
             ====\n",
            "SPECIFICATION Spec\nCONSTANT S = {a, b}\nSYMMETRY Sym\nPROPERTY Prop\n",
            14,
            "sym-depth1-assert",
        ),
    ];
    for &(tag, tla, cfg, expected_exit, want_msg) in cases {
        run_view_sym_mode_matrix(tag, tla, cfg, VIEW_SYM_MODES, |label, code, text| {
            assert_eq!(code, expected_exit, "{tag} {label}: {text}");
            assert!(text.contains(want_msg), "{tag} {label} missing {want_msg:?}:\n{text}");
            assert!(
                !text.contains("Checking temporal properties for the "),
                "{tag} {label} printed spurious post-search temporal banner:\n{text}"
            );
        });
    }
}

/// Safety-before-liveness precedence under `VIEW` and `-tlc` + `SYMMETRY`:
/// same-state `INVARIANT` violations (exit 12), same-state `Next` evaluation
/// errors (exit 75), and same-level multi-worker `INVARIANT` violations must
/// still take precedence over liveness atom evaluation errors.
#[test]
fn view_and_symmetry_preserve_safety_before_liveness_precedence() {
    let modes = VIEW_SYM_MODES;
    fn assert_inv(ctx: &str, label: &str, code: i32, text: &str) {
        assert_eq!(code, 12, "{ctx} {label}: {text}");
        assert!(text.contains("Invariant Inv is violated."), "{ctx} {label}: {text}");
        assert!(!text.contains("\\div is 0"), "{ctx} {label}: {text}");
    }

    // 1. Same-state INVARIANT violation precedes liveness atom error in both
    //    disjunct orders under VIEW and under -tlc + SYMMETRY.
    for (order_tag, disjuncts) in [("live-then-inv", "x' = 1 \\/ x' = 2"), ("inv-then-live", "x' = 2 \\/ x' = 1")] {
        let view_tla = format!(
            "---- MODULE ViewSafetyFirst ----\n\
             EXTENDS Naturals\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == IF x = 0 THEN ({disjuncts}) ELSE UNCHANGED x\n\
             IdView == x\n\
             Inv == x # 2\n\
             Spec == Init /\\ [][Next]_x\n\
             Prop == <>(10 \\div (x - 1) = 0)\n\
             ====\n"
        );
        run_view_sym_mode_matrix(
            &format!("view-inv-{order_tag}"),
            &view_tla,
            "SPECIFICATION Spec\nVIEW IdView\nINVARIANT Inv\nPROPERTY Prop\n",
            modes,
            |label, code, text| assert_inv(&format!("view-inv {order_tag}"), label, code, text),
        );

        let sym_tla = format!(
            "---- MODULE SymSafetyFirst ----\n\
             EXTENDS Naturals, TLC\n\
             CONSTANT S\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y \\in S\n\
             Next == IF x = 0 THEN (({disjuncts}) /\\ y' = y) ELSE UNCHANGED <<x, y>>\n\
             Sym == Permutations(S)\n\
             Inv == x # 2\n\
             Spec == Init /\\ [][Next]_<<x, y>>\n\
             Prop == <>(10 \\div (x - 1) = 0)\n\
             ====\n"
        );
        run_view_sym_mode_matrix(
            &format!("sym-inv-{order_tag}"),
            &sym_tla,
            "SPECIFICATION Spec\nCONSTANT S = {a, b}\nSYMMETRY Sym\nINVARIANT Inv\nPROPERTY Prop\n",
            modes,
            |label, code, text| assert_inv(&format!("sym-inv {order_tag}"), label, code, text),
        );
    }

    // 2. Same-state Next error (exit 75) precedes liveness atom error under VIEW.
    let next_tla = r#"---- MODULE ViewNextErrFirst ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = CASE x > 5 -> 1
IdView == x
Spec == Init /\ [][Next]_x /\ WF_x(<<{1}, {2}>>[x] = {})
Prop == <>(x = 1)
====
"#;
    run_view_sym_mode_matrix("view-next-err", next_tla, "SPECIFICATION Spec\nVIEW IdView\nPROPERTY Prop\n", modes, |label, code, text| {
        assert_eq!(code, 75, "view-next-err {label}: {text}");
        assert!(text.contains("CASE"), "view-next-err {label}: {text}");
        assert!(!text.contains("index 0"), "view-next-err {label}: {text}");
    });

    // 3. Multi-worker same-level INVARIANT violation under VIEW precedes a
    //    sibling state's liveness action error.
    let sibling_tla = r#"---- MODULE ViewSameLevelSafety ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == CASE x = 0 -> (x' = 1 \/ x' = 2)
          [] x = 1 -> x' = 10
          [] x = 2 -> x' = 20
          [] OTHER -> UNCHANGED x
IdView == x
Inv == x # 10
Spec == Init /\ [][Next]_x
Prop == []<><<x' = 10 \div (x - 2)>>_x
====
"#;
    run_view_sym_mode_matrix(
        "view-same-level-safety",
        sibling_tla,
        "SPECIFICATION Spec\nVIEW IdView\nINVARIANT Inv\nPROPERTY Prop\n",
        modes,
        |label, code, text| assert_inv("view-same-level", label, code, text),
    );

    // 4. Effectful tableau and fairness atoms under VIEW must not mutate
    //    TLCSet before Inv checks on sibling successors (1w, 4w, -coverage),
    //    including during `find_error` replay on an unbounded growing Next.
    for (tag, module, spec_tail, prop) in [
        ("view-eff-tab-inv", "ViewEffectTabPrecedence", "", "<>(x = 1 /\\ TLCSet(1, 1))"),
        ("view-eff-fair-inv", "ViewEffectFairPrecedence", " /\\ WF_x(TLCSet(1, 1) /\\ x' = 1)", "<>(x # 0)"),
    ] {
        let tla = format!(
            "---- MODULE {module} ----\n\
             EXTENDS Integers, TLC\n\
             VARIABLE x\n\
             Init == x = 0 /\\ TLCSet(1, 0)\n\
             Next == IF x = 0 THEN (x' = 1 \\/ x' = 2) ELSE x' = x + 1\n\
             IdView == x\n\
             Inv == x # 2 \\/ TLCGet(1) = 1\n\
             Spec == Init /\\ [][Next]_x{spec_tail}\n\
             Prop == {prop}\n\
             ====\n"
        );
        run_view_sym_mode_matrix(
            tag,
            &tla,
            "SPECIFICATION Spec\nVIEW IdView\nINVARIANT Inv\nPROPERTY Prop\n",
            modes,
            |label, code, text| {
                assert_inv(tag, label, code, text);
            },
        );
    }
}

mod back_edge_tableau;

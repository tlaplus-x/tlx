//! Simulation liveness regressions for non-tableau temporal properties
//! (`LiveCheck1.constructBEGraph`; docs/compat.md D-37).
//!
//! Each new behavior-graph node in simulation without a tableau must evaluate
//! its state predicates on its own state rather than the predecessor state, so:
//! - a behavior that settles stuttering in a state where `<>[]P` holds passes,
//! - a behavior that settles stuttering in a `~P` state reports `<>[]P`
//!   violated by name, and
//! - without fairness, `<>[]P` is violated by stuttering at the initial `~P`
//!   state (named), not spuriously at a terminal `P` state.

use std::path::Path;

use tlx_testkit::TempDir;

fn write_spec(name: &str, tla: &str, cfg: &str) -> TempDir {
    let dir = TempDir::new("sim_liveness");
    std::fs::write(dir.join(format!("{name}.tla")), tla).unwrap();
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
    dir
}

fn run(dir: &Path, name: &str, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let out = tlx_testkit::tlx_default!().check(format!("{name}.tla")).args(args).dir(dir).envs(env.iter().copied()).run();
    (out.code, out.text())
}

const MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("default", &[], &[]),
    ("-tlc -interp", &["-tlc", "-interp"], &[]),
    ("-tlc -compile", &["-tlc", "-compile"], &[]),
    ("-tlc -compile paranoid", &["-tlc", "-compile"], &[("TLX_PARANOID", "1")]),
];

const TINY_TLA: &str = "\
---- MODULE Tiny ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == x < 2 /\\ x' = x + 1
Done == x = 2 /\\ UNCHANGED x
Next == Step \\/ Done
Spec == Init /\\ [][Next]_x /\\ WF_x(Step)
Settles == <>[](x = 2)
====
";

const TINY_CFG: &str = "\
SPECIFICATION Spec
PROPERTY Settles
";

#[test]
fn sim_stuttering_in_satisfying_state_passes() {
    let dir = write_spec("Tiny", TINY_TLA, TINY_CFG);
    let sim_variants: &[&[&str]] = &[
        &["-workers", "1", "-simulate", "num=10", "-depth", "20", "-seed", "1"],
        &["-workers", "2", "-simulate", "num=10", "-depth", "20", "-seed", "1"],
        &["-workers", "1", "-generate", "num=10", "-depth", "20", "-seed", "1"],
        &["-workers", "1"],
    ];
    for (mode_name, mode_args, env) in MODES {
        for variant in sim_variants {
            let mut args: Vec<&str> = mode_args.to_vec();
            args.extend_from_slice(variant);
            let (code, out) = run(&dir, "Tiny", &args, env);
            assert_eq!(code, 0, "Tiny [{mode_name}] {variant:?} failed:\n{out}");
        }
    }
}

#[test]
fn sim_settling_variants_pass_with_sf_deadlock_and_disjunction() {
    // Perturbation: strong fairness, no explicit Done self-loop (-deadlock),
    // two variables, and a disjunction of `<>[]` obligations (multiple ae_state
    // predicates in the negated PEM).
    let tla = "\
---- MODULE SettleVar ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\\ b = 0
IncA == a < 3 /\\ a' = a + 1 /\\ UNCHANGED b
FlipB == a = 3 /\\ b = 0 /\\ b' = 1 /\\ UNCHANGED a
Next == IncA \\/ FlipB
Spec == Init /\\ [][Next]_<<a, b>> /\\ SF_<<a, b>>(IncA) /\\ WF_<<a, b>>(FlipB)
Done == b = 1 /\\ a = 3
Prop == <>[]Done \\/ <>[](a = 99)
====
";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = write_spec("SettleVar", tla, cfg);
    for (mode_name, mode_args, env) in MODES {
        let mut args: Vec<&str> = mode_args.to_vec();
        args.extend_from_slice(&["-workers", "1", "-deadlock", "-simulate", "num=5", "-depth", "20", "-seed", "1"]);
        let (code, out) = run(&dir, "SettleVar", &args, env);
        assert_eq!(code, 0, "SettleVar [{mode_name}] failed:\n{out}");
    }
}

#[test]
fn sim_stuttering_in_violating_state_reports_named_violation() {
    // Behavior 0 -> 1 -> 2 then stutters fairly at x = 2 where x < 2 is false.
    let tla = "\
---- MODULE LeaveGood ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step == x < 2 /\\ x' = x + 1
Next == Step
Spec == Init /\\ [][Next]_x /\\ WF_x(Step)
StayLow == <>[](x < 2)
====
";
    let cfg = "SPECIFICATION Spec\nPROPERTY StayLow\n";
    let dir = write_spec("LeaveGood", tla, cfg);
    for (mode_name, mode_args, env) in MODES {
        let mut args: Vec<&str> = mode_args.to_vec();
        args.extend_from_slice(&["-workers", "1", "-deadlock", "-simulate", "num=5", "-depth", "10", "-seed", "1"]);
        let (code, out) = run(&dir, "LeaveGood", &args, env);
        assert_eq!(code, 13, "LeaveGood [{mode_name}] expected exit 13:\n{out}");
        assert!(out.contains("Error: Temporal property StayLow was violated."), "LeaveGood [{mode_name}] missing name:\n{out}");
        assert!(out.contains("x = 2") && out.contains("State 4: Stuttering"), "LeaveGood [{mode_name}] unexpected trace:\n{out}");
    }
}

#[test]
fn sim_without_fairness_violates_at_initial_stuttering_state() {
    // Matches tests/specs/LZS2: without fairness, <>[](x = 1) is violated by
    // stuttering at x = 0 (State 1), NOT by stuttering at x = 1.
    let specs = tlx_testkit::cli::tests_specs();
    for (mode_name, mode_args, env) in MODES {
        let mut args: Vec<&str> = mode_args.to_vec();
        args.extend_from_slice(&["-workers", "1", "-deadlock", "-simulate", "num=3", "-seed", "1"]);
        let (code, out) = run(&specs, "LZS2", &args, env);
        assert_eq!(code, 13, "LZS2 [{mode_name}] expected exit 13:\n{out}");
        assert!(out.contains("Error: Temporal property Prop was violated."), "LZS2 [{mode_name}] missing Prop:\n{out}");
        assert!(out.contains("State 1: <Init") && out.contains("x = 0"), "LZS2 [{mode_name}] missing initial state:\n{out}");
        assert!(out.contains("State 2: Stuttering"), "LZS2 [{mode_name}] should stutter at State 1:\n{out}");
        assert!(!out.contains("x = 1"), "LZS2 [{mode_name}] must not report terminal x = 1:\n{out}");
    }
}

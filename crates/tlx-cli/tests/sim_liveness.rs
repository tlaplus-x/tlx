//! Simulation liveness regressions (`LiveCheck1.constructBEGraph`;
//! docs/compat.md D-37).
//!
//! Covers both non-tableau and tableau product construction in simulation:
//! - each new behavior-graph node evaluates its state predicates on its own
//!   state rather than the predecessor state (`<>[]P` settling and fairness),
//! - state revisits preserve subsequent trace transitions and attach earlier
//!   outgoing edges to newly spawned cyclic product nodes,
//! - tableau action literals are enforced in both violating and satisfying
//!   directions, and
//! - transitions to existing product nodes under `VIEW` still check tableau
//!   consistency (`tests/specs/VL6`).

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

#[test]
fn sim_revisit_then_violate_reports_named_violation() {
    // Revisit state x = 0 via 0 -> k -> 0 (k \in 1..5) before transitioning
    // 0 -> 6. Check `~<>(x = 6)` plus syntactic perturbations `(x = 6) ~> (x = 7)`
    // and reversed inequality `[](6 <= x => <>(x > 6))` across -simulate,
    // -generate, and BFS.
    let tla = "\
---- MODULE RevisitViolate ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
FromZero == x = 0 /\\ x' \\in 1..6
Return == x \\in 1..5 /\\ x' = 0
Stay == x = 6 /\\ UNCHANGED x
Next == FromZero \\/ Return \\/ Stay
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
NeverSix == ~<>(x = 6)
LeadsBad == (x = 6) ~> (x = 7)
RevIneq == [](6 <= x => <>(x > 6))
====
";
    let variants: &[&[&str]] = &[
        &["-workers", "1", "-simulate", "num=20", "-depth", "30", "-seed", "1"],
        &["-workers", "1", "-generate", "num=20", "-depth", "30", "-seed", "1"],
        &["-workers", "1"],
    ];
    for prop in ["NeverSix", "LeadsBad", "RevIneq"] {
        let cfg = format!("SPECIFICATION Spec\nPROPERTY {prop}\n");
        let dir = write_spec("RevisitViolate", tla, &cfg);
        for (mode_name, mode_args, env) in MODES {
            for variant in variants {
                let mut args: Vec<&str> = mode_args.to_vec();
                args.extend_from_slice(variant);
                let (code, out) = run(&dir, "RevisitViolate", &args, env);
                assert_eq!(code, 13, "RevisitViolate {prop} [{mode_name}] {variant:?} expected exit 13:\n{out}");
                assert!(
                    out.contains(&format!("Error: Temporal property {prop} was violated.")),
                    "RevisitViolate {prop} [{mode_name}] {variant:?} missing property name:\n{out}"
                );
            }
        }
    }
}

#[test]
fn sim_cyclic_revisit_with_new_particle_reports_named_violation() {
    // At -depth 2, the trace is 0 -> 1 -> 0. The tableau spawns the stay
    // particle at x = 1 and advances it to (x = 0, q_stay) at the final state;
    // the product must still attach the earlier 0 -> 1 step to find the fair
    // violating cycle 0 <-> 1.
    let tla = "\
---- MODULE PingPong ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == [](x = 1 => <>(x = 3))
====
";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = write_spec("PingPong", tla, cfg);
    for (mode_name, mode_args, env) in MODES {
        let mut args: Vec<&str> = mode_args.to_vec();
        args.extend_from_slice(&["-workers", "1", "-simulate", "num=3", "-depth", "2", "-seed", "1"]);
        let (code, out) = run(&dir, "PingPong", &args, env);
        assert_eq!(code, 13, "PingPong [{mode_name}] expected exit 13:\n{out}");
        assert!(out.contains("Error: Temporal property Prop was violated."), "PingPong [{mode_name}] missing Prop:\n{out}");
        assert!(out.contains("Back to state"), "PingPong [{mode_name}] expected cyclic trace:\n{out}");
    }
}

#[test]
fn sim_action_pem_checked_in_both_directions() {
    // Violating case: `Step` fires only once (`0 -> 1`), then `Bump` / `Done`
    // loop without taking `Step`, violating `[]<><<Step>>_x`.
    let bad_tla = "\
---- MODULE ActionBad ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
Step == x = 0 /\\ x' = 1 /\\ UNCHANGED y
Bump == x = 1 /\\ y < 2 /\\ y' = y + 1 /\\ UNCHANGED x
Done == x = 1 /\\ y = 2 /\\ UNCHANGED vars
Next == Step \\/ Bump \\/ Done
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)
Prop == []<><<Step>>_x
====
";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let bad_dir = write_spec("ActionBad", bad_tla, cfg);
    // Satisfying control: `Back` occurs infinitely often and `Never` never
    // fires under valid PEM action forms `[]<><<Back>>_x /\ ~[]<><<Never>>_x`.
    let ok_tla = "\
---- MODULE ActionOk ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Go == x = 0 /\\ x' = 1
Back == x = 1 /\\ x' = 0
Never == x = 2 /\\ x' = 3
Next == Go \\/ Back
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == []<><<Back>>_x /\\ ~[]<><<Never>>_x
====
";
    let ok_dir = write_spec("ActionOk", ok_tla, cfg);
    let variants: &[&[&str]] = &[&["-workers", "1", "-simulate", "num=3", "-depth", "10", "-seed", "1"], &["-workers", "1"]];
    for (mode_name, mode_args, env) in MODES {
        for variant in variants {
            let mut args: Vec<&str> = mode_args.to_vec();
            args.extend_from_slice(variant);
            let (code, out) = run(&bad_dir, "ActionBad", &args, env);
            assert_eq!(code, 13, "ActionBad [{mode_name}] {variant:?} expected exit 13:\n{out}");
            assert!(
                out.contains("Error: Temporal property Prop was violated."),
                "ActionBad [{mode_name}] {variant:?} missing Prop:\n{out}"
            );
            let (code, out) = run(&ok_dir, "ActionOk", &args, env);
            assert_eq!(code, 0, "ActionOk [{mode_name}] {variant:?} expected exit 0:\n{out}");
        }
    }
}

#[test]
fn sim_view_tableau_consistency_vl6_passes() {
    // Under VIEW V == x, (1,0) -> (0,1) maps to existing node V = 0 while
    // satisfying y = 1; checking tableau state_lits on the destination state
    // prevents pinned TLC's false violation of <>(y = 1) (docs/compat.md D-37).
    let specs = tlx_testkit::cli::tests_specs();
    for (mode_name, mode_args, env) in MODES {
        let mut args: Vec<&str> = mode_args.to_vec();
        args.extend_from_slice(&["-workers", "1", "-simulate", "num=3", "-depth", "10", "-seed", "1"]);
        let (code, out) = run(&specs, "VL6", &args, env);
        assert_eq!(code, 0, "VL6 [{mode_name}] expected exit 0:\n{out}");
    }
}

/// A constraint observing `TLCGet("action")` on a successor must see the
/// incoming action that generated it, not the predecessor's action. Both
/// CONSTRAINT and ACTION_CONSTRAINT are checked with the incoming action in
/// scope; `A` is the only action leaving x = 0, so restoring the predecessor
/// early rejects the sole successor and falsely reports a deadlock.
#[test]
fn sim_constraint_sees_incoming_action() {
    let tla = "\
---- MODULE SimConstraintAction ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == x = 0 /\\ x' = 1
Next == A
Spec == Init /\\ [][Next]_x
Allowed == x = 0 \\/ TLCGet(\"action\").name = \"A\"
====
";
    let cfg = "SPECIFICATION Spec\nCONSTRAINT Allowed\nACTION_CONSTRAINT Allowed\n";
    let dir = write_spec("SimConstraintAction", tla, cfg);
    for tier in ["-interp", "-compile"] {
        let args = [tier, "-simulate", "num=1", "-depth", "1", "-workers", "1", "-seed", "1"];
        let (code, out) = run(&dir, "SimConstraintAction", &args, &[]);
        assert_eq!(code, 0, "constraint must admit the incoming-action successor ({tier}):\n{out}");
        assert!(!out.contains("Deadlock"), "{tier} must not report deadlock:\n{out}");
        assert!(out.contains("The number of states generated: 2"), "{tier} simulation must take the A step:\n{out}");
    }
}

#[test]
fn sim_constraint_excluded_successor_does_not_eval_non_enabled_action_atoms() {
    // `x' = 0` is excluded by CONSTRAINT / ACTION_CONSTRAINT; simulation trace
    // liveness must only evaluate `<<1 \div x' >= 0>>_x` on stuttering and
    // taken trace transitions, not on constraint-excluded successors.
    let tla_wf = "\
---- MODULE SimConstraintActionAtom ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == (x = 1 /\\ x' = 2) \\/ (x = 1 /\\ x' = 0) \\/ (x = 2 /\\ x' = 1)
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == []<><<1 \\div x' >= 0>>_x
StateCon == x > 0
ActCon == x' > 0
View == x
====
";
    // Syntactic perturbation without fairness (`has_rejected_action_atoms == false`):
    // `~[]<><<1 \div x' < 0>>_x` holds on stuttering and on 1 <-> 2, while
    // evaluating it on the excluded 1 -> 0 branch would crash with DivisionByZero.
    let tla_nofair = "\
---- MODULE SimConstraintNoFair ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == (x = 1 /\\ x' = 2) \\/ (x = 1 /\\ x' = 0) \\/ (x = 2 /\\ x' = 1)
Spec == Init /\\ [][Next]_x
Prop == ~[]<><<1 \\div x' < 0>>_x
StateCon == x > 0
ActCon == x' > 0
View == x
====
";
    let sim_variants: &[&[&str]] = &[
        &["-workers", "1", "-simulate", "num=10", "-depth", "10", "-seed", "1"],
        &["-workers", "1", "-generate", "num=10", "-depth", "10", "-seed", "1"],
        &["-workers", "1"],
    ];
    let cases = [
        ("SimConstraintActionAtom", tla_wf, "SPECIFICATION Spec\nCONSTRAINT StateCon\nPROPERTY Prop\n"),
        ("SimConstraintActionAtom", tla_wf, "SPECIFICATION Spec\nACTION_CONSTRAINT ActCon\nPROPERTY Prop\n"),
        ("SimConstraintActionAtom", tla_wf, "SPECIFICATION Spec\nCONSTRAINT StateCon\nVIEW View\nPROPERTY Prop\n"),
        ("SimConstraintNoFair", tla_nofair, "SPECIFICATION Spec\nCONSTRAINT StateCon\nPROPERTY Prop\n"),
        ("SimConstraintNoFair", tla_nofair, "SPECIFICATION Spec\nACTION_CONSTRAINT ActCon\nPROPERTY Prop\n"),
        ("SimConstraintNoFair", tla_nofair, "SPECIFICATION Spec\nCONSTRAINT StateCon\nVIEW View\nPROPERTY Prop\n"),
    ];
    for (name, tla, cfg) in cases {
        let dir = write_spec(name, tla, cfg);
        for (mode_name, mode_args, env) in MODES {
            for variant in sim_variants {
                let mut args: Vec<&str> = mode_args.to_vec();
                args.extend_from_slice(variant);
                let (code, out) = run(&dir, name, &args, env);
                assert_eq!(code, 0, "{name} ({cfg}) [{mode_name}] {variant:?} expected exit 0:\n{out}");
            }
        }
    }
}

#[test]
fn sim_untaken_branch_skips_action_atom_while_taken_branch_reports_error() {
    // Without CONSTRAINT, `ToTwo` (1 -> 2 -> 3 <-> 2) avoids `x' = 0`, whereas
    // `ToZero` (1 -> 0) takes the failing transition. The untaken `1 -> 0`
    // branch must not fail; taking `1 -> 0` must report division by zero.
    let tla = "\
---- MODULE SimUntakenBranch ----
EXTENDS Integers
VARIABLE x
Init == x = 1
ToTwo == x = 1 /\\ x' = 2
ToZero == x = 1 /\\ x' = 0
Ping == x = 2 /\\ x' = 3
Pong == x = 3 /\\ x' = 2
ZeroLoop == x = 0 /\\ x' = 0
Next == ToTwo \\/ ToZero \\/ Ping \\/ Pong \\/ ZeroLoop
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == []<><<1 \\div x' >= 0>>_x
====
";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = write_spec("SimUntakenBranch", tla, cfg);

    // Find one deterministic seed that takes ToTwo (exit 0) and one that takes
    // ToZero (exit 255) under the reference interpreter, then verify all modes
    // agree identically on both seeds in both `-simulate` and `-generate`.
    let mut pass_seed = None;
    let mut fail_seed = None;
    for seed in 1u32..=50 {
        let s = seed.to_string();
        let (code, out) =
            run(&dir, "SimUntakenBranch", &["-interp", "-workers", "1", "-simulate", "num=1", "-depth", "10", "-seed", &s], &[]);
        if code == 0 && pass_seed.is_none() {
            pass_seed = Some(s);
        } else if code == 255 && out.contains("The second argument of \\div is 0") && fail_seed.is_none() {
            fail_seed = Some(s);
        }
        if pass_seed.is_some() && fail_seed.is_some() {
            break;
        }
    }
    let pass_seed = pass_seed.expect("expected a deterministic seed taking 1 -> 2 -> 3 <-> 2");
    let fail_seed = fail_seed.expect("expected a deterministic seed taking 1 -> 0");

    for sim_flag in ["-simulate", "-generate"] {
        for (mode_name, mode_args, env) in MODES {
            let mut pass_args: Vec<&str> = mode_args.to_vec();
            pass_args.extend_from_slice(&["-workers", "1", sim_flag, "num=1", "-depth", "10", "-seed", &pass_seed]);
            let (code, out) = run(&dir, "SimUntakenBranch", &pass_args, env);
            assert_eq!(code, 0, "untaken branch seed={pass_seed} {sim_flag} [{mode_name}] expected exit 0:\n{out}");

            let mut fail_args: Vec<&str> = mode_args.to_vec();
            fail_args.extend_from_slice(&["-workers", "1", sim_flag, "num=1", "-depth", "10", "-seed", &fail_seed]);
            let (code, out) = run(&dir, "SimUntakenBranch", &fail_args, env);
            assert_eq!(code, 255, "taken branch seed={fail_seed} {sim_flag} [{mode_name}] expected exit 255:\n{out}");
            assert!(
                out.contains("The second argument of \\div is 0"),
                "taken branch seed={fail_seed} {sim_flag} [{mode_name}] missing div-by-zero:\n{out}"
            );
        }
    }
}

#[test]
fn sim_fairness_under_constraint_witnesses_rejected_enabled_and_preserves_enabled_errors() {
    // 1. Both WF_x(A) and SF_x(A) must still witness ENABLED <<A>>_x via a
    //    CONSTRAINT-rejected `A`-step (making stuttering at x = 1 unfair so
    //    <>(x = 2) holds vacuously), while a disabled fairness action still
    //    violates <>(x = 2).
    let witness_tla = "\
---- MODULE SimFairnessWitness ----
EXTENDS Integers
VARIABLE x
Init == x = 1
A == x = 1 /\\ x' = 0
Disabled == x = 2 /\\ x' = 0
Stay == x = 1 /\\ x' = 1
Next == A \\/ Disabled \\/ Stay
SpecWF == Init /\\ [][Next]_x /\\ WF_x(A)
SpecSF == Init /\\ [][Next]_x /\\ SF_x(A)
SpecDisabledWF == Init /\\ [][Next]_x /\\ WF_x(Disabled)
SpecDisabledSF == Init /\\ [][Next]_x /\\ SF_x(Disabled)
Prop == <>(x = 2)
Con == x > 0
====
";
    let sim_variants: &[&[&str]] = &[
        &["-workers", "1", "-simulate", "num=5", "-depth", "6", "-seed", "1"],
        &["-workers", "1", "-generate", "num=5", "-depth", "6", "-seed", "1"],
        &["-workers", "1"],
    ];
    for (spec, expect_code) in [("SpecWF", 0), ("SpecSF", 0), ("SpecDisabledWF", 13), ("SpecDisabledSF", 13)] {
        let cfg = format!("SPECIFICATION {spec}\nCONSTRAINT Con\nPROPERTY Prop\n");
        let dir = write_spec("SimFairnessWitness", witness_tla, &cfg);
        for (mode_name, mode_args, env) in MODES {
            for variant in sim_variants {
                let mut args: Vec<&str> = mode_args.to_vec();
                args.extend_from_slice(variant);
                let (code, out) = run(&dir, "SimFairnessWitness", &args, env);
                assert_eq!(code, expect_code, "{spec} [{mode_name}] {variant:?} expected exit {expect_code}:\n{out}");
            }
        }
    }

    // 2. Covered EnabledVia fairness with a subscript error on rejected `Bad`:
    //    - `WF_(1 \div x)(Bad)` / `SF_(1 \div x)(Bad)` has no earlier valid
    //      witness and must surface DivisionByZero (exit 255).
    //    - `WF_(1 \div x)(Good \/ Bad)` / `SF_(1 \div x)(Good \/ Bad)` has an
    //      earlier valid witness `Good` in TLA+ source order (even though `Bad`
    //      comes before `Good` in `Next`!) and must short-circuit via
    //      SourceMemo direct-ENABLED fallback and exit 0.
    let err_tla = "\
---- MODULE SimFairnessEnabledErr ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Bad == x = 1 /\\ x' = 0
Good == x = 1 /\\ x' = 2
Stay == x = 1 /\\ x' = 1
Next == Bad \\/ Good \\/ Stay
SpecBadWF == Init /\\ [][Next]_x /\\ WF_(1 \\div x)(Bad)
SpecBadSF == Init /\\ [][Next]_x /\\ SF_(1 \\div x)(Bad)
SpecShortWF == Init /\\ [][Next]_x /\\ WF_(1 \\div x)(Good \\/ Bad)
SpecShortSF == Init /\\ [][Next]_x /\\ SF_(1 \\div x)(Good \\/ Bad)
Prop == <>(x = 9)
Con == x = 1
====
";
    for (spec, expect_code) in [("SpecBadWF", 255), ("SpecBadSF", 255), ("SpecShortWF", 0), ("SpecShortSF", 0)] {
        let cfg = format!("SPECIFICATION {spec}\nCONSTRAINT Con\nPROPERTY Prop\n");
        let dir = write_spec("SimFairnessEnabledErr", err_tla, &cfg);
        for (mode_name, mode_args, env) in MODES {
            for variant in sim_variants {
                let mut args: Vec<&str> = mode_args.to_vec();
                args.extend_from_slice(variant);
                let (code, out) = run(&dir, "SimFairnessEnabledErr", &args, env);
                assert_eq!(code, expect_code, "{spec} [{mode_name}] {variant:?} expected exit {expect_code}:\n{out}");
                if expect_code == 255 {
                    assert!(
                        out.contains("The second argument of \\div is 0"),
                        "{spec} [{mode_name}] {variant:?} missing div-by-zero:\n{out}"
                    );
                }
            }
        }
    }
}

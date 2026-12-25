//! Falsification probes for the temporal and refinement property shapes of
//! the >100x speedup cohort (docs/research/speedup-audit.md F5).
//!
//! Each `tests/specs/TP*.tla` is a reduced model whose configured property is
//! false: the probe reproduces the shape of a corpus property (a conjunction
//! of leads-to obligations under WF/SF, an explicit `[]<>` obligation, the
//! `[]`-wrapped ordered-pair leads-to of RaftMongo, MisraReachability's
//! `Termination`, and the initial, action and fairness conjuncts of a
//! refinement `R!Spec`) and changes one consequent or fairness conjunct at a
//! time. Every execution tier in both modes must report the violation by name
//! together with a counterexample, and the name must equal the cached TLC
//! oracle's (tests/specs/expected.json); `scripts/spectest.py` validates the
//! lassos against TLC.

use serde_json::Value;
use tlx_testkit::cli::{result_lines, tests_specs, Run};

/// A reduced probe and the counterexample it must produce.
struct Probe {
    /// The spec name in `tests/specs`.
    name: &'static str,
    /// The `Error:` line that names the violated property (TP6's action
    /// property is named by a source range, so the two halves pin the form).
    error: (&'static str, &'static str),
    /// The lasso close marker of a liveness counterexample (None: the
    /// property fails in the initial state or on a step).
    lasso: Option<&'static str>,
    /// The tableau line, for the quantified shapes.
    branches: Option<&'static str>,
}

const PROBES: &[Probe] = &[
    // MultiCarElevator TemporalInvariant: a conjunction of leads-to
    // obligations under WF and SF (the corpus config prints 6 branches with
    // two people and two elevators; this reduces it to four with three
    // people and one mutated consequent).
    Probe {
        name: "TP1",
        error: ("Error: Temporal property TemporalInvariantProbe", " was violated."),
        lasso: Some("Stuttering"),
        branches: Some("Checking 4 branches of temporal properties"),
    },
    // MultiCarElevator's liveness obligation as an explicit []<> under the
    // same fairness, with strong fairness of Serve dropped.
    Probe {
        name: "TP2",
        error: ("Error: Temporal property TemporalInvariant", " was violated."),
        lasso: Some("Stuttering"),
        branches: None,
    },
    // RaftMongo CommitPointEventuallyPropagates: the ordered-pair leads-to
    // obligations inside [] under SF (two servers reduce the corpus's nine
    // branches to four), with a mutated inner <> consequent.
    Probe {
        name: "TP3",
        error: ("Error: Temporal property CommitPointEventuallyPropagatesProbe", " was violated."),
        lasso: Some("Stuttering"),
        branches: Some("Checking 4 branches of temporal properties"),
    },
    // MisraReachability Termination: <>(pc = "Done") under weak fairness,
    // with the finishing action removed from Next.
    Probe { name: "TP4", error: ("Error: Temporal property Termination", " was violated."), lasso: Some("Stuttering"), branches: None },
    // Refines == R!RSpec: the initial conjunct R!RInit is false.
    Probe { name: "TP5", error: ("Error: Property RInit", " is violated by the initial state:"), lasso: None, branches: None },
    // Refines == R!RSpec: the [][R!RNext]_R!vars conjunct is false on the
    // concrete step.
    Probe { name: "TP6", error: ("Error: Action property ", " of module TPRefAbs is violated."), lasso: None, branches: None },
    // Refines == R!RSpec: WF_R!vars(R!RNext) is false on a stuttering
    // behavior of the concrete specification without its fairness.
    Probe { name: "TP7", error: ("Error: Temporal property Refines", " was violated."), lasso: Some("Stuttering"), branches: None },
];

/// The three modes the probes must check: default, TLC compatibility with the
/// interpreter, and TLC compatibility with compiled execution.
const MODES: &[(&str, &[&str])] = &[("default", &[]), ("-interp -tlc", &["-tlc", "-interp"]), ("-compile -tlc", &["-tlc", "-compile"])];

/// Check spec `name` in `mode` with one worker.
fn run(name: &str, args: &[&str]) -> Run {
    tlx_testkit::tlx_default!()
        .check(format!("{name}.tla"))
        .cfg(format!("{name}.cfg"))
        .args(["-workers", "1"])
        .args(args)
        .dir(tests_specs())
        .run()
}

/// The violated property name of a `tlx` error line (the temporal, initial
/// and action property messages all end in `violated`).
fn violated(text: &str) -> Option<&str> {
    let line = text.lines().find(|l| {
        l.starts_with("Error: Temporal property ") || l.starts_with("Error: Property ") || l.starts_with("Error: Action property ")
    })?;
    let rest = line
        .strip_prefix("Error: Temporal property ")
        .or_else(|| line.strip_prefix("Error: Property "))
        .or_else(|| line.strip_prefix("Error: Action property "))?;
    rest.split(" was violated.").next().and_then(|r| r.split(" is violated").next())
}

/// TLC's cached verdicts (tests/specs/expected.json), written by
/// `python3 scripts/spectest.py --refresh`.
fn tlc_oracles() -> Value {
    let path = tests_specs().join("expected.json");
    serde_json::from_str(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))).expect("expected.json")
}

/// Check `probe` in every mode and against TLC's cached verdict.
fn check_probe(probe: &Probe) {
    let oracles = tlc_oracles();
    let (prefix, suffix) = probe.error;
    let want = oracles[probe.name]["violated"].as_str().unwrap_or_else(|| panic!("{}: expected.json has no violated name", probe.name));
    assert_eq!(oracles[probe.name]["exit"], 13, "{}: TLC's cached exit code", probe.name);
    let mut baseline: Option<Vec<String>> = None;
    for (mode_name, args) in MODES {
        let out = run(probe.name, args);
        let text = out.text();
        let at = format!("{} [{mode_name}]", probe.name);
        assert_eq!(out.code, 13, "{at}: exit code\n{text}");
        assert!(text.contains(prefix), "{at}: missing `{prefix}`\n{text}");
        assert!(text.contains(suffix), "{at}: missing `{suffix}`\n{text}");
        assert_eq!(violated(&text), Some(want), "{at}: violated name\n{text}");
        if let Some(marker) = probe.lasso {
            assert!(
                text.contains("Error: The following behavior constitutes a counter-example:"),
                "{at}: no liveness counterexample\n{text}"
            );
            assert!(text.contains(marker), "{at}: no lasso close `{marker}`\n{text}");
            assert!(text.contains("State 1:"), "{at}: no first state\n{text}");
        }
        if let Some(branches) = probe.branches {
            assert!(text.contains(branches), "{at}: missing `{branches}`\n{text}");
        }
        // The three modes must agree on the error, the counterexample and the
        // state counts; only compilation and timing lines may differ.
        let lines = result_lines(&text).into_iter().map(String::from).collect::<Vec<_>>();
        match &baseline {
            None => baseline = Some(lines),
            Some(want) => assert_eq!(&lines, want, "{at}: differs from the previous mode\n{text}"),
        }
    }
}

/// The probe named `name` (the spec name in `tests/specs`).
fn probe(name: &str) -> &'static Probe {
    PROBES.iter().find(|p| p.name == name).unwrap_or_else(|| panic!("no probe {name}"))
}

macro_rules! probe_test {
    ($test:ident, $name:literal) => {
        #[test]
        fn $test() {
            check_probe(probe($name));
        }
    };
}

probe_test!(elevator_leads_to_conjunction, "TP1");
probe_test!(elevator_always_eventually, "TP2");
probe_test!(raft_commit_point_propagates, "TP3");
probe_test!(misra_termination, "TP4");
probe_test!(refines_initial_conjunct, "TP5");
probe_test!(refines_action_conjunct, "TP6");
probe_test!(refines_fairness_conjunct, "TP7");

/// Run a temporary spec in `dir` across default, `-tlc -interp`, and
/// `TLX_PARANOID=1 -tlc -compile` modes and verify all three agree on exit
/// code and result lines.
fn run_temp_modes(dir: &tlx_testkit::TempDir, name: &str, cfg: &str) -> (i32, Vec<String>, String) {
    let mut baseline: Option<(i32, Vec<String>, String)> = None;
    for (mode_name, args, paranoid) in [
        ("default", &[][..], false),
        ("-tlc -interp", &["-tlc", "-interp"][..], false),
        ("TLX_PARANOID=1 -tlc -compile", &["-tlc", "-compile"][..], true),
    ] {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check(format!("{name}.tla")).cfg(cfg).args(["-workers", "1", "-deadlock"]).args(args).dir(dir);
        if paranoid {
            cmd.env("TLX_PARANOID", "1");
        }
        let out = cmd.run();
        let text = out.text();
        let lines = result_lines(&text).into_iter().map(String::from).collect::<Vec<_>>();
        match &baseline {
            None => baseline = Some((out.code, lines, text)),
            Some((want_code, want_lines, _)) => {
                assert_eq!(out.code, *want_code, "{name} [{mode_name}]: exit code differs\n{text}");
                assert_eq!(&lines, want_lines, "{name} [{mode_name}]: result lines differ\n{text}");
            }
        }
    }
    baseline.unwrap()
}

#[test]
fn bool_action_subscripts_match_parenthesized_across_modes() {
    let bare_dir = tlx_testkit::TempDir::new("bool-action-subscripts-bare");
    let paren_dir = tlx_testkit::TempDir::new("bool-action-subscripts-paren");

    // 1. Passing spec: WF_FALSE, SF_TRUE, WF_<<x, FALSE>>, [][...]_TRUE, [][...]_FALSE.
    let pass_bare = "\
---- MODULE PassSub ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Spec == Init /\\ [][Next]_x /\\ WF_FALSE(x' = x) /\\ SF_TRUE(x' = x) /\\ WF_<<x, FALSE>>(Next)
Prop == [][x' = x + 1]_TRUE /\\ [][x' = x]_FALSE /\\ <>(x = 2)
====
";
    let pass_paren = "\
---- MODULE PassSub ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Spec == Init /\\ [][Next]_x /\\ WF_(FALSE)(x' = x) /\\ SF_(TRUE)(x' = x) /\\ WF_<<x, (FALSE)>>(Next)
Prop == [][x' = x + 1]_(TRUE) /\\ [][x' = x]_(FALSE) /\\ <>(x = 2)
====
";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    std::fs::write(bare_dir.join("PassSub.tla"), pass_bare).unwrap();
    std::fs::write(bare_dir.join("Pass.cfg"), cfg).unwrap();
    std::fs::write(paren_dir.join("PassSub.tla"), pass_paren).unwrap();
    std::fs::write(paren_dir.join("Pass.cfg"), cfg).unwrap();

    let (bare_code, bare_lines, bare_text) = run_temp_modes(&bare_dir, "PassSub", "Pass.cfg");
    let (paren_code, paren_lines, _) = run_temp_modes(&paren_dir, "PassSub", "Pass.cfg");
    assert_eq!(bare_code, 0, "PassSub (bare) should succeed:\n{bare_text}");
    assert!(bare_text.contains("3 states generated, 3 distinct states found"), "{bare_text}");
    assert_eq!(bare_code, paren_code);
    assert_eq!(bare_lines, paren_lines);

    // 2. Violated temporal property: []<><<x' = x + 1>>_TRUE is always FALSE
    //    because TRUE' = TRUE, matching []<><<x' = x + 1>>_(TRUE) (exit 13).
    let fail_bare = "\
---- MODULE FailSub ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == []<><<x' = x + 1>>_TRUE
====
";
    let fail_paren = "\
---- MODULE FailSub ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == []<><<x' = x + 1>>_(TRUE)
====
";
    std::fs::write(bare_dir.join("FailSub.tla"), fail_bare).unwrap();
    std::fs::write(paren_dir.join("FailSub.tla"), fail_paren).unwrap();

    let (bare_code, bare_lines, bare_text) = run_temp_modes(&bare_dir, "FailSub", "Pass.cfg");
    let (paren_code, paren_lines, _) = run_temp_modes(&paren_dir, "FailSub", "Pass.cfg");
    assert_eq!(bare_code, 13, "FailSub (bare) should violate temporal property:\n{bare_text}");
    assert_eq!(violated(&bare_text), Some("Prop"), "{bare_text}");
    assert_eq!(bare_code, paren_code);
    assert_eq!(bare_lines, paren_lines);
}

#[test]
fn bool_action_subscripts_preserve_identifiers_and_reject_qualified_bool() {
    let dir = tlx_testkit::TempDir::new("bool-action-subscripts-neg");

    // Identifier with FALSE prefix resolves as a normal identifier, not FALSE.
    let id_spec = "\
---- MODULE IdSub ----
EXTENDS Naturals
VARIABLE x
FALSE_ID == x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Spec == Init /\\ [][Next]_x /\\ WF_FALSE_ID(Next)
Prop == <>(x = 2)
====
";
    std::fs::write(dir.join("IdSub.tla"), id_spec).unwrap();
    std::fs::write(dir.join("IdSub.cfg"), "SPECIFICATION Spec\nPROPERTY Prop\n").unwrap();
    let (code, _, text) = run_temp_modes(&dir, "IdSub", "IdSub.cfg");
    assert_eq!(code, 0, "WF_FALSE_ID should resolve FALSE_ID as x:\n{text}");

    // Instance-qualified WF_M!FALSE(...) must still fail semantic analysis with exit 150.
    let sub_mod = "---- MODULE Sub ----\nV == 1\n====\n";
    let qual_spec = "\
---- MODULE QualBool ----
VARIABLE x
M == INSTANCE Sub
Init == x = 0
Next == x' = x
Spec == Init /\\ [][Next]_x /\\ WF_M!FALSE(Next)
====
";
    std::fs::write(dir.join("Sub.tla"), sub_mod).unwrap();
    std::fs::write(dir.join("QualBool.tla"), qual_spec).unwrap();
    std::fs::write(dir.join("QualBool.cfg"), "SPECIFICATION Spec\n").unwrap();

    let out = tlx_testkit::tlx!().check("QualBool.tla").cfg("QualBool.cfg").args(["-workers", "1"]).dir(&dir).run();
    let text = out.text();
    assert_eq!(out.code, 150, "WF_M!FALSE should fail semantic analysis with exit 150:\n{text}");
    assert!(text.contains("unknown identifier `FALSE` in instance"), "{text}");
}

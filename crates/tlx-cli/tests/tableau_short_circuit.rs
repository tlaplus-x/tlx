//! Tableau state predicates short-circuit left-to-right per `TBGraph` particle
//! (`TBGraphNode.isConsistent`) and only PEM/fairness `checkState` atoms are
//! evaluated unconditionally on expanded states, matching TLC across `-interp`,
//! `-compile`, `-tlc`, default mode, `TLX_PARANOID=1`, and `VIEW`.

use std::path::Path;
use std::time::Duration;

use tlx_testkit::cli::Run;

const MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("tlc-interp", &["-tlc", "-interp"], &[]),
    ("tlc-compile", &["-tlc", "-compile"], &[]),
    ("default-interp", &["-interp"], &[]),
    ("default-compile", &["-compile"], &[]),
    ("paranoid-compile", &["-compile"], &[("TLX_PARANOID", "1")]),
];

fn check(dir: &Path, module: &str, args: &[&str], envs: &[(&str, &str)]) -> Run {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.check(format!("{module}.tla")).args(args).envs(envs.iter().copied()).dir(dir).timeout(Duration::from_secs(60));
    cmd.run()
}

fn assert_modes(label: &str, dir: &Path, module: &str, expected_code: i32, expected_text: &[&str]) {
    for &(mode, args, envs) in MODES {
        let out = check(dir, module, args, envs);
        let text = out.text();
        assert_eq!(out.code, expected_code, "{label} ({mode}): unexpected exit code\n{text}");
        for expected in expected_text {
            assert!(text.contains(expected), "{label} ({mode}): missing {expected:?}\n{text}");
        }
    }
}

fn repro_spec(prop: &str, extra_defs: &str, cfg_extra: &str) -> (String, String) {
    let tla = format!(
        "---- MODULE M ----\n\
         EXTENDS Integers, Sequences\n\
         VARIABLES x, b\n\
         Init == x = 0 /\\ b = FALSE\n\
         Next == x' = (x + 1) % 3 /\\ b' = b\n\
         {extra_defs}\
         Prop == {prop}\n\
         ====\n"
    );
    let cfg = format!("INIT Init\nNEXT Next\nPROPERTY Prop\n{cfg_extra}");
    (tla, cfg)
}

#[test]
fn guarded_box_leads_to_short_circuits_and_unguarded_variants_fail() {
    let head_err = &["Attempted to apply Head to the empty sequence"][..];
    let ok = &["Model checking completed. No error has been found."][..];

    let cases: &[(&str, &str, i32, &[&str])] = &[
        // `~([]b ~> Q) = <>([]b /\ []~Q)`: every particle with `~Q` checks `(b, true)` first.
        ("box_leads_to_head", "[]b ~> (Head(<<>>) = x)", 0, ok),
        ("box_leads_to_oob", "[]b ~> (<<TRUE>>[x + 2] = TRUE)", 0, ok),
        ("box_implies_eventually_head", "[]b => <>(Head(<<>>) = x)", 0, ok),
        // `~(<>[]b ~> Q) = <>(<>[]b /\ []~Q)`: beta expansion creates a particle `[(Q, false)]`
        // without `(b, true)`, so `Q` MUST be evaluated.
        ("eventually_box_leads_to_head", "<>[]b ~> (Head(<<>>) = x)", 255, head_err),
        // Guard `x >= 0` holds, so the consequent is reached and fails.
        ("true_guard_leads_to_head", "[](x >= 0) ~> (Head(<<>>) = x)", 255, head_err),
    ];

    for &(label, prop, expected_code, expected_text) in cases {
        let (tla, cfg) = repro_spec(prop, "", "");
        let dir = tlx_testkit::TempDir::with_spec(&format!("tsc-{label}"), &tla, &cfg);
        assert_modes(label, &dir, "M", expected_code, expected_text);
    }
}

#[test]
fn successor_guard_activation_pem_and_view_paths() {
    let head_err = &["Attempted to apply Head to the empty sequence"][..];
    let ok = &["Model checking completed. No error has been found."][..];

    // `b` is FALSE at initial state `x = 0` and intermediate state `x = 1`, becoming TRUE
    // only in successor `x = 2`, where `Head(<<>>)` MUST be evaluated and fail with exit 255.
    let succ_tla = "\
---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLES x, b
Init == x = 0 /\\ b = FALSE
Next == IF x < 2 THEN x' = x + 1 /\\ b' = (x = 1) ELSE UNCHANGED <<x, b>>
View == x
Prop == []b ~> (Head(<<>>) = x)
====
";
    let succ_cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    let dir_succ = tlx_testkit::TempDir::with_spec("tsc-succ-guard", succ_tla, succ_cfg);
    assert_modes("succ_guard_activates", &dir_succ, "M", 255, head_err);

    // Same successor activation under VIEW (ConcreteChecker / tableau_bits path).
    let succ_view_cfg = "INIT Init\nNEXT Next\nVIEW View\nPROPERTY Prop\n";
    let dir_succ_view = tlx_testkit::TempDir::with_spec("tsc-succ-view", succ_tla, succ_view_cfg);
    assert_modes("succ_guard_activates_view", &dir_succ_view, "M", 255, head_err);

    // Passing `[]b ~> Q` and failing `<>[]b ~> Q` under VIEW (ConcreteChecker / tableau_bits).
    let (view_ok_tla, view_ok_cfg) = repro_spec("[]b ~> (Head(<<>>) = x)", "View == x\n", "VIEW View\n");
    let dir_view_ok = tlx_testkit::TempDir::with_spec("tsc-view-ok", &view_ok_tla, &view_ok_cfg);
    assert_modes("view_short_circuit_ok", &dir_view_ok, "M", 0, ok);

    let (view_bad_tla, view_bad_cfg) = repro_spec("<>[]b ~> (Head(<<>>) = x)", "View == x\n", "VIEW View\n");
    let dir_view_bad = tlx_testkit::TempDir::with_spec("tsc-view-bad", &view_bad_tla, &view_bad_cfg);
    assert_modes("view_beta_fails", &dir_view_bad, "M", 255, head_err);

    // Pure PEM property `[]<>b => []<>(Head(<<>>) = x)`: negation `[]<>b /\ <>[]~(Head(<<>>) = x)`
    // places `Head(<<>>) = x` in `checkState`, evaluated unconditionally on expanded states.
    let (pem_tla, pem_cfg) = repro_spec("[]<>b => []<>(Head(<<>>) = x)", "", "");
    let dir_pem = tlx_testkit::TempDir::with_spec("tsc-pem", &pem_tla, &pem_cfg);
    assert_modes("pem_check_state_fails", &dir_pem, "M", 255, head_err);

    // Multi-property spec where `Prop1` short-circuits and `Prop2` is violated: witness
    // validation under `TLX_PARANOID=1` must also short-circuit `Prop1`.
    let multi_tla = "\
---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLES x, b
Init == x = 0 /\\ b = FALSE
Next == x' = (x + 1) % 3 /\\ b' = b
Prop1 == []b ~> (Head(<<>>) = x)
Prop2 == <>(x = 99)
====
";
    let multi_cfg = "INIT Init\nNEXT Next\nPROPERTY Prop1\nPROPERTY Prop2\n";
    let dir_multi = tlx_testkit::TempDir::with_spec("tsc-multi", multi_tla, multi_cfg);
    assert_modes("multi_prop_witness", &dir_multi, "M", 13, &["Error: Temporal property Prop2 was violated."]);
}

#[test]
fn syntactic_perturbations_short_circuit_uniformly() {
    let ok = &["Model checking completed. No error has been found."][..];

    // Multi-conjunct antecedent `([]b1 /\ []b2) ~> Q` and `[](b1 /\ b2) ~> Q`,
    // helper operator `ImpliesEventually(P, R) == []P ~> R`, and quantified leads-to.
    let multi_conj_tla = "\
---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLES x, b1, b2
Init == x = 0 /\\ b1 = FALSE /\\ b2 = TRUE
Next == x' = (x + 1) % 3 /\\ UNCHANGED <<b1, b2>>
ImpliesEventually(P, R) == []P ~> R
PropSplit == ([]b1 /\\ []b2) ~> (Head(<<>>) = x)
PropSingle == [](b1 /\\ b2) ~> (Head(<<>>) = x)
PropHelper == ImpliesEventually(b1, Head(<<>>) = x)
PropQuant == \\A k \\in 1..2 : [](x < 0) ~> (<<1>>[x + k + 5] = 1)
====
";
    for prop in ["PropSplit", "PropSingle", "PropHelper", "PropQuant"] {
        let cfg = format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n");
        let dir = tlx_testkit::TempDir::with_spec(&format!("tsc-pert-{prop}"), multi_conj_tla, &cfg);
        assert_modes(prop, &dir, "M", 0, ok);
    }
}

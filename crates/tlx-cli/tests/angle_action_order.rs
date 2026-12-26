//! Regression tests for `<<A>>_v` vs `[A]_v` short-circuit evaluation order.
//!
//! Matches TLC (`tla2tools.jar`):
//! - Liveness action atoms (`LNAction.eval`, constructed for `<<A>>_v`, `WF_v(A)`,
//!   and `SF_v(A)`) evaluate `v' # v` first and short-circuit `A` on stuttering
//!   steps (`v' = v`), while surfacing errors in `v` even when `A` has no steps.
//! - Regular action expressions (`Tool.evalApplImpl`, used for `ACTION_CONSTRAINT`,
//!   `[][A]_v` action properties, and `[A]_v` in liveness where `LNAction.subscript`
//!   is null) evaluate `A` before `v' = v`.
//! - `ENABLED <<A>>_v` (`Tool.enabledAppl`) enumerates `A` before checking `v' # v`.

use std::path::Path;

use tlx_testkit::TempDir;

const EXIT_OK: i32 = 0;
const EXIT_TEMPORAL: i32 = 13;
const EXIT_ASSERT: i32 = 14;
const EXIT_ACTION_ERR: i32 = 75;
const EXIT_EVAL: i32 = 255;

/// Modes spanning interpreter, compiled C, compiled JIT, compiled closure,
/// paranoid cross-check, `-tlc`, and default mode (`CODE-19`).
const MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("-tlc -interp", &["-tlc", "-interp", "-workers", "1", "-deadlock"], &[]),
    (
        "-tlc -compile (c)",
        &["-tlc", "-compile", "-workers", "1", "-deadlock"],
        &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")],
    ),
    ("-tlc -compile (jit)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")]),
    ("-tlc -compile (closure)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("-tlc -compile (paranoid)", &["-tlc", "-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
    ("default", &["-workers", "1", "-deadlock"], &[]),
    ("default (paranoid)", &["-compile", "-workers", "1", "-deadlock"], &[("TLX_PARANOID", "1")]),
];

fn write_spec(tag: &str, name: &str, tla: &str, cfg: &str) -> TempDir {
    let dir = TempDir::new(tag);
    dir.write(&format!("{name}.tla"), tla);
    dir.write(&format!("{name}.cfg"), cfg);
    dir
}

fn run(dir: &Path, name: &str, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let out = tlx_testkit::tlx_default!().check(format!("{name}.tla")).args(args).dir(dir).envs(env.iter().copied()).run();
    (out.code, out.text())
}

fn check_cases(tag: &str, cases: &[(&str, &str, &str, i32, &str)]) {
    for &(name, tla, cfg, expected_exit, needle) in cases {
        let dir = write_spec(&format!("{tag}-{name}"), "M", tla, cfg);
        for &(mode, args, env) in MODES {
            let (code, text) = run(dir.path(), "M", args, env);
            assert_eq!(code, expected_exit, "{name} [{mode}]: expected exit {expected_exit}, got {code}\n{text}");
            assert!(text.contains(needle), "{name} [{mode}]: expected output containing {needle:?}\n{text}");
        }
    }
}

#[test]
fn liveness_angle_action_reproducer_and_variants() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let cases: &[(&str, &str, &str, i32, &str)] = &[
        // Upstream finding reproducer and all 5 variants:
        (
            "stutter_short_circuits_case",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == <>~<>(<<CASE b -> FALSE>>_b)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "stutter_short_circuits_singleton_tuple_sub",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == <>~<>(<<CASE b -> FALSE>>_<<b>>)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "always_eventually_violated_without_eval_error",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == []<>(<<CASE b -> FALSE>>_b)\n====\n",
            cfg,
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        (
            "changed_step_still_evaluates_action",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = ~b\nSpec == Init /\\ [][Next]_b\nProp == <>~<>(<<CASE b -> FALSE>>_b)\n====\n",
            cfg,
            EXIT_EVAL,
            "CASE",
        ),
        (
            "explicit_guard_variant",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == []<>(<<b' # b /\\ CASE b -> FALSE>>_b)\n====\n",
            cfg,
            EXIT_TEMPORAL,
            "Temporal property Prop was violated",
        ),
        // Additional liveness short-circuiting & broken-subscript guards:
        (
            "changed_step_evaluates_head_error",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == <>~<>(<<Head(<<>>) = b>>_b)\n====\n",
            cfg,
            EXIT_EVAL,
            "Head",
        ),
        (
            "changed_step_short_circuits_second_conjunct_and_stutter_short_circuits_action",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == <>~<>(<<~b /\\ (Head(<<>>) = b)>>_b)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "broken_subscript_on_src_not_swallowed_when_action_has_zero_steps",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == []<>(<<FALSE>>_(Head(<<>>)))\n====\n",
            cfg,
            EXIT_EVAL,
            "Head",
        ),
        (
            "broken_subscript_on_dst_not_swallowed_when_action_has_zero_steps",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == []<>(<<FALSE>>_(IF b THEN 1 ELSE Head(<<>>)))\n====\n",
            cfg,
            EXIT_EVAL,
            "Head",
        ),
        // Fairness: `WF`/`SF` taken atom (`<<A>>_v`) short-circuits on `v' = v`,
        // while `ENABLED <<A>>_v` still enumerates `A` first (matching TLC).
        (
            "wf_taken_short_circuits_on_stuttering_step",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nA == (b' = ~b) \\/ (b' = b /\\ CASE b -> FALSE)\nSpec == Init /\\ [][Next]_b /\\ WF_b(A)\nProp == <>~b\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "sf_taken_short_circuits_on_stuttering_step",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nA == (b' = ~b) \\/ (b' = b /\\ CASE b -> FALSE)\nSpec == Init /\\ [][Next]_b /\\ SF_b(A)\nProp == <>~b\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "wf_enabled_still_enumerates_action_first",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b /\\ WF_b(CASE b -> FALSE)\nProp == <>~b\n====\n",
            cfg,
            EXIT_EVAL,
            "CASE",
        ),
    ];
    check_cases("angle-live", cases);
}

#[test]
fn non_liveness_and_box_action_preserve_tlc_eval_appl_order() {
    let cases: &[(&str, &str, &str, i32, &str)] = &[
        // `[A]_v` action property evaluates `A` before `v' = v`:
        (
            "box_action_property_evaluates_a_first",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == [][CASE b -> FALSE]_b\n====\n",
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_ACTION_ERR,
            "CASE",
        ),
        // `[A]_v` inside a liveness property (`LNAction.subscript == null`) also
        // delegates to `Tool.evalApplImpl` (`A` before `v' = v`):
        (
            "box_action_in_liveness_evaluates_a_first",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == <>([][CASE b -> FALSE]_b)\n====\n",
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_EVAL,
            "CASE",
        ),
        (
            "box_action_in_liveness_true_short_circuits_broken_sub",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == <>([][TRUE]_(Head(<<>>)))\n====\n",
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_OK,
            "No error has been found",
        ),
        // `ACTION_CONSTRAINT` and `[][...]_v` action properties evaluate via
        // `Tool.evalApplImpl`, where `<<A>>_v` evaluates `A` before `v' # v`:
        (
            "action_constraint_false_short_circuits_broken_sub",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nAC == <<FALSE>>_(Head(<<>>))\n====\n",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n",
            EXIT_OK,
            "No error has been found",
        ),
        (
            "action_constraint_evaluates_a_before_sub",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nAC == <<CASE b -> FALSE>>_b\n====\n",
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\n",
            EXIT_ACTION_ERR,
            "CASE",
        ),
        (
            "action_property_angle_false_short_circuits_broken_sub",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == [][<<FALSE>>_(Head(<<>>)) \\/ TRUE]_b\n====\n",
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_OK,
            "No error has been found",
        ),
        (
            "action_property_angle_evaluates_a_before_sub",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == [][<<CASE b -> FALSE>>_b \\/ UNCHANGED b]_b\n====\n",
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            EXIT_ACTION_ERR,
            "CASE",
        ),
    ];
    check_cases("angle-asymmetry", cases);
}

#[test]
fn liveness_angle_action_syntactic_perturbations() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let cases: &[(&str, &str, &str, i32, &str)] = &[
        (
            "tuple_sub_both_unchanged_short_circuits",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE b, y\nInit == b \\in {TRUE, FALSE} /\\ y = 0\nNext == b' = FALSE /\\ y' = 0\nSpec == Init /\\ [][Next]_<<b, y>>\nProp == <>~<>(<<CASE b -> FALSE>>_<<b, y>>)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "tuple_sub_second_changed_evaluates_action",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE b, y\nInit == b \\in {TRUE, FALSE} /\\ y = 0\nNext == b' = FALSE /\\ y' = 1 - y\nSpec == Init /\\ [][Next]_<<b, y>>\nProp == <>~<>(<<CASE b -> FALSE>>_<<b, y>>)\n====\n",
            cfg,
            EXIT_EVAL,
            "CASE",
        ),
        (
            "let_bound_subscript_and_action",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == <>~<>(LET x == b IN <<CASE x -> FALSE>>_x)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "labelled_angle_action",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == <>~<>(L :: <<CASE b -> FALSE>>_b)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "helper_temporal_operator",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nStep(s) == <>~<>(<<CASE s -> FALSE>>_s)\nSpec == Init /\\ [][Next]_b\nProp == Step(b)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "quantified_liveness_angle_action",
            "---- MODULE M ----\nVARIABLE b\nInit == b \\in {TRUE, FALSE}\nNext == b' = FALSE\nSpec == Init /\\ [][Next]_b\nProp == \\A k \\in {1, 2} : <>~<>(<<CASE b -> FALSE>>_b)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        // Dynamic `Shape::Dyn` (`Ty::Val`) variable (empty sequence vs record —
        // comparable in `eq_tlc`, unequal, forcing dynamic equality in `-compile`):
        (
            "dynamic_val_subscript_short_circuits",
            "---- MODULE M ----\nVARIABLE v\nInit == v = <<>> \\/ v = [a |-> 1]\nNext == v' = [a |-> 1]\nSpec == Init /\\ [][Next]_v\nProp == <>~<>(<<CASE v = <<>> -> FALSE>>_v)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        (
            "dynamic_val_subscript_type_error_on_changed_step",
            "---- MODULE M ----\nVARIABLE v\nInit == v = {1} \\/ v = \"a\"\nNext == v' = \"a\"\nSpec == Init /\\ [][Next]_v\nProp == <>~<>(<<FALSE>>_v)\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        // `action_masks`-decided disjunct (`label_actions`) vs inlined action:
        // on the edge generated by `B`, `<<A>>_x` is masked out for `A`, yet
        // `LNAction.eval` must still evaluate and compare the subscript `x`!
        (
            "action_mask_named_disjunct_preserves_sub_type_error",
            "---- MODULE M ----\nVARIABLE x\nInit == x = {1}\nA == x' = x\nB == x' = \"a\"\nNext == A \\/ B\nSpec == Init /\\ [][Next]_x\nProp == <>~<>(<<A>>_x)\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        (
            "action_mask_inlined_disjunct_preserves_sub_type_error",
            "---- MODULE M ----\nVARIABLE x\nInit == x = {1}\nA == x' = x\nB == x' = \"a\"\nNext == A \\/ B\nSpec == Init /\\ [][Next]_x\nProp == <>~<>(<<x' = x>>_x)\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        (
            "action_mask_named_disjunct_preserves_broken_sub_error",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE x\nInit == x = 0\nA == x' = x\nB == x' = 1\nNext == A \\/ B\nSpec == Init /\\ [][Next]_x\nProp == <>~<>(<<A>>_(IF x = 0 THEN 1 ELSE Head(<<>>)))\n====\n",
            cfg,
            EXIT_EVAL,
            "Head",
        ),
        (
            "action_mask_named_disjunct_with_safe_sub_succeeds",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 1\nB == x' = 2\nNext == A \\/ B\nSpec == Init /\\ [][Next]_x\nProp == <>~<>(<<A>>_x)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
    ];
    check_cases("angle-perturb", cases);
}

#[test]
fn action_mask_escaped_late_outlier_preserves_subscript_error() {
    let tla = "---- MODULE Late ----\n\
        EXTENDS Naturals\n\
        VARIABLES n, x\n\
        Init == n = 0 /\\ x = TRUE\n\
        A == UNCHANGED <<n, x>>\n\
        B == n < 10 /\\ n' = n + 1 /\\ x' = IF n = 9 THEN \"a\" ELSE x\n\
        Next == A \\/ B\n\
        Spec == Init /\\ [][Next]_<<n, x>>\n\
        Prop == <>~<>(<<A>>_x)\n\
        ====\n";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = write_spec("angle-escape-late", "Late", tla, cfg);

    // Pre-run (`TLX_PRERUN=3`) proves `x` is Boolean (`live_action_sub_total[0] == true`),
    // then `n = 9 -> 10` stores `"a"` in the escape table on a `B`-masked edge.
    let escape_modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("-tlc -interp", &["-tlc", "-interp", "-workers", "1"], &[]),
        (
            "-tlc -compile escape",
            &["-tlc", "-compile", "-workers", "1"],
            &[("TLX_ESCAPE", "1"), ("TLX_PRERUN", "3"), ("TLX_PRERUN_REUSE", "0")],
        ),
        (
            "-tlc -compile escape paranoid",
            &["-tlc", "-compile", "-workers", "1"],
            &[("TLX_ESCAPE", "1"), ("TLX_PRERUN", "3"), ("TLX_PARANOID", "1")],
        ),
        (
            "-tlc -compile escape (c)",
            &["-tlc", "-compile", "-workers", "1"],
            &[("TLX_ESCAPE", "1"), ("TLX_PRERUN", "3"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")],
        ),
        (
            "-tlc -compile escape (jit)",
            &["-tlc", "-compile", "-workers", "1"],
            &[("TLX_ESCAPE", "1"), ("TLX_PRERUN", "3"), ("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")],
        ),
        (
            "-tlc -compile no-escape",
            &["-tlc", "-compile", "-workers", "1"],
            &[("TLX_ESCAPE", "0"), ("TLX_PRERUN", "3"), ("TLX_PRERUN_REUSE", "0")],
        ),
    ];

    for &(mode, args, env) in escape_modes {
        let (code, text) = run(dir.path(), "Late", args, env);
        assert_eq!(code, EXIT_EVAL, "late_outlier [{mode}]: expected exit {EXIT_EVAL}, got {code}\n{text}");
        assert!(text.contains("compare") || text.contains("equality"), "late_outlier [{mode}]: unexpected diagnostic\n{text}");
    }

    // Conversely, under `WF_x(A)` where `A` is disabled (`n > 20`) when `x` escapes
    // to `"a"`, `ENABLED <<A>>_x` is false and short-circuits `<<A>>_x` (including
    // `check_masked_action_sub`), so escaped states do not raise a spurious
    // subscript type error.
    let wf_tla = "---- MODULE LateWf ----\n\
        EXTENDS Naturals\n\
        VARIABLES n, x\n\
        Init == n = 0 /\\ x = TRUE\n\
        A == n > 20 /\\ n' = 0 /\\ x' = x\n\
        B == n < 10 /\\ n' = n + 1 /\\ x' = IF n = 9 THEN \"a\" ELSE x\n\
        Next == A \\/ B\n\
        Spec == Init /\\ [][Next]_<<n, x>> /\\ WF_x(A)\n\
        Prop == <>(n = 0)\n\
        ====\n";
    let dir_wf = write_spec("angle-escape-late-wf", "LateWf", wf_tla, cfg);
    for &(mode, args, env) in escape_modes {
        let mut full_args = args.to_vec();
        full_args.push("-deadlock");
        let (code, text) = run(dir_wf.path(), "LateWf", &full_args, env);
        assert_eq!(code, EXIT_OK, "late_outlier_wf [{mode}]: expected exit {EXIT_OK}, got {code}\n{text}");
        assert!(text.contains("No error has been found"), "late_outlier_wf [{mode}]:\n{text}");
    }
}

#[test]
fn covers_next_soundness_regressions() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let cases: &[(&str, &str, &str, i32, &str)] = &[
        // Dropped guard in `<<Act>>_v` must not be skipped by `covers_next`:
        (
            "dropped_guard_single_clause",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == (x # 0 /\\ 1 \\div x = 1 /\\ x' = 1) \\/ (x = 0 /\\ x' = 1)\nAct == (1 \\div x = 1 /\\ x' = 1) \\/ (x = 0 /\\ x' = 1)\nSpec == Init /\\ [][Next]_x\nProp == []<><<Act>>_x\n====\n",
            cfg,
            EXIT_EVAL,
            "\\div",
        ),
        // Extra failing disjunct before matching `Step` (2- and 3-disjunct perturbations):
        (
            "extra_failing_disjunct_two",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nStep == x' = 1 - x\nNext == Step\nSpec == Init /\\ [][Next]_x\nProp == []<><<(1 \\div x = 0) \\/ Step>>_x\n====\n",
            cfg,
            EXIT_EVAL,
            "\\div",
        ),
        (
            "extra_failing_disjunct_three",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 1\nB == x = 1 /\\ x' = 0\nNext == A \\/ B\nSpec == Init /\\ [][Next]_x\nProp == []<><<(1 \\div x = 0) \\/ A \\/ B>>_x\n====\n",
            cfg,
            EXIT_EVAL,
            "\\div",
        ),
        // Reordered conjuncts moving partial division ahead of its guard:
        (
            "reordered_conjuncts",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == (x # 0 /\\ 1 \\div x = 1 /\\ x' = 1) \\/ (x = 0 /\\ x' = 1)\nAct == (1 \\div x = 1 /\\ x # 0 /\\ x' = 1) \\/ (x = 0 /\\ x' = 1)\nSpec == Init /\\ [][Next]_x\nProp == []<><<Act>>_x\n====\n",
            cfg,
            EXIT_EVAL,
            "\\div",
        ),
        // Reordered disjuncts putting an incompatible primed comparison first:
        (
            "reordered_disjuncts",
            "---- MODULE M ----\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nA == x' = 1 /\\ y' = 1\nB == x' = \"a\" /\\ y' = 2\nNext == A \\/ B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<B \\/ A>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        // Exact syntactic `Next == A \/ B` with incompatible primed types across disjuncts
        // must not skip evaluating `A` on `B`'s edge via `covers_next` / `step_atom`:
        (
            "heterogeneous_identical_next_preserves_error",
            "---- MODULE M ----\nVARIABLES x, y\nInit == x = \"a\" /\\ y = 0\nA == x' = 1 /\\ y' = 1\nB == x' = \"a\" /\\ y' = 1\nNext == A \\/ B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<Next>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        // Excluded action `B` producing incompatible `x = "a"` must not let `action_masks`
        // skip evaluating `<<A>>_y` on `B`'s edge:
        (
            "heterogeneous_action_mask_preserves_body_error",
            "---- MODULE M ----\nVARIABLES x, y\nInit == x = \"a\" /\\ y = 0\nA == x' = 1 /\\ y' = 1\nB == x' = \"a\" /\\ y' = 1\nNext == A \\/ B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<A>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        // Effectful `TLCSet` inside `<<Next>>_x` must execute rather than being skipped:
        (
            "tlcset_effect_not_skipped",
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == TLCSet(1, 0) /\\ x = 0\nNext == x = 0 /\\ x' = 1 /\\ TLCSet(1, TLCGet(1) + 1)\nSpec == Init /\\ [][Next]_x\nProp == <>~<>(<<Next>>_x)\nPost == TLCGet(1) >= 2\n====\n",
            "SPECIFICATION Spec\nPROPERTY Prop\nPOSTCONDITION Post\n",
            EXIT_OK,
            "No error has been found",
        ),
        // Positive control: pure `[]<><<Next>>_vars` succeeds across all modes:
        (
            "valid_next_covers_next",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nvars == <<x, y>>\nInit == x = 0 /\\ y = 0\nNext == (x = 0 /\\ x' = 1 /\\ y' = 1) \\/ (x = 1 /\\ x' = 0 /\\ y' = 0)\nSpec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\nProp == []<><<Next>>_vars\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
    ];
    check_cases("covers-next", cases);
}

#[test]
fn covered_enabled_via_soundness_regressions() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let cases: &[(&str, &str, &str, i32, &str)] = &[
        // Strengthened `SF_vars` with partial conjunct when outgoing step keeps `v' = v`:
        (
            "sf_strengthened_partial_conjunct",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nvars == <<x, y>>\nInit == x = 0 /\\ y = 0\nStep == x = 1 /\\ x' = 2\nStutter == x = 0 /\\ x' = 0\nG1 == y' = y\nNext == (Step \\/ Stutter) /\\ G1\nSpec == Init /\\ [][Next]_vars /\\ SF_vars((1 \\div x = 1 /\\ Step) /\\ G1)\nProp == <>(x = 2)\n====\n",
            cfg,
            EXIT_EVAL,
            "\\div",
        ),
        // Strengthened `WF_vars` with partial conjunct when outgoing step keeps `v' = v`:
        (
            "wf_strengthened_partial_conjunct",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nvars == <<x, y>>\nInit == x = 0 /\\ y = 0\nStep == x = 1 /\\ x' = 2\nStutter == x = 0 /\\ x' = 0\nG1 == y' = y\nNext == (Step \\/ Stutter) /\\ G1\nSpec == Init /\\ [][Next]_vars /\\ WF_vars((1 \\div x = 1 /\\ Step) /\\ G1)\nProp == <>(x = 2)\n====\n",
            cfg,
            EXIT_EVAL,
            "\\div",
        ),
        // Reordered conjuncts in `SF_vars` and `WF_vars`:
        (
            "sf_reordered_conjuncts",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nvars == <<x, y>>\nInit == x = 0 /\\ y = 0\nA1 == x # 0 /\\ 1 \\div x = 1 /\\ x' = 1\nA2 == x = 0 /\\ x' = 0\nG1 == y' = y\nNext == (A1 \\/ A2) /\\ G1\nSpec == Init /\\ [][Next]_vars /\\ SF_vars((1 \\div x = 1 /\\ x # 0 /\\ x' = 1) /\\ G1)\nProp == <>(x = 1)\n====\n",
            cfg,
            EXIT_EVAL,
            "\\div",
        ),
        (
            "wf_reordered_conjuncts",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nvars == <<x, y>>\nInit == x = 0 /\\ y = 0\nA1 == x # 0 /\\ 1 \\div x = 1 /\\ x' = 1\nA2 == x = 0 /\\ x' = 0\nG1 == y' = y\nNext == (A1 \\/ A2) /\\ G1\nSpec == Init /\\ [][Next]_vars /\\ WF_vars((1 \\div x = 1 /\\ x # 0 /\\ x' = 1) /\\ G1)\nProp == <>(x = 1)\n====\n",
            cfg,
            EXIT_EVAL,
            "\\div",
        ),
        // Positive control: exact ordered clause match `WF_vars(A1 /\ G1)` under `Next == (A1 \/ A2) /\ G1`:
        (
            "exact_ordered_wf_enabled_via",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\nvars == <<x, y>>\nInit == x = 0 /\\ y = 0\nA1 == x = 0 /\\ x' = 1\nA2 == x = 1 /\\ x' = 0\nG1 == y' = y\nNext == (A1 \\/ A2) /\\ G1\nSpec == Init /\\ [][Next]_vars /\\ WF_vars(A1 /\\ G1)\nProp == <>(x = 1)\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
    ];
    check_cases("covered-enabled-via", cases);
}

#[test]
fn steps_cache_lazy_values_and_eq_tlc_regressions() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let cases: &[(&str, &str, &str, i32, &str)] = &[
        // Non-enumerable / unhashable partial successors must not panic in `StepSet::new`:
        (
            "subset_nat_no_panic",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES f, x\nInit == f = 0 /\\ x = 0\nNext == f' = 0 /\\ x' = 1 - x\nSpec == Init /\\ [][Next]_<<f, x>>\nProp == []<><<f' = SUBSET Nat /\\ x' = 1>>_x\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        (
            "lazy_fcn_nat_no_panic",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES f, x\nInit == f = 0 /\\ x = 0\nNext == f' = 0 /\\ x' = 1 - x\nSpec == Init /\\ [][Next]_<<f, x>>\nProp == []<><<f' = [n \\in Nat |-> n] /\\ x' = 1>>_x\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        (
            "big_subset_no_panic",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES f, x\nInit == f = 0 /\\ x = 0\nNext == f' = 0 /\\ x' = 1 - x\nSpec == Init /\\ [][Next]_<<f, x>>\nProp == []<><<f' = SUBSET (1..31) /\\ x' = 1>>_x\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        // `StepSet::contains` must raise TLC's string-vs-int comparison error on `x' = 1` vs `x = "a"`:
        (
            "incomparable_str_vs_int",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"a\" /\\ y = 0\nNext == x' = \"a\" /\\ y' = 1 - y\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<x' = 1>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        // Enumeration-order comparability: `(x' = 1) \/ (x' = "a")` fails on `1 = "a"` before `"a" = "a"`:
        (
            "enum_order_int_before_str_errors",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"a\" /\\ y = 0\nNext == x' = \"a\" /\\ y' = 1 - y\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<(x' = 1) \\/ (x' = \"a\")>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        // Converse order: `(x' = "a") \/ (x' = 1)` matches `"a" = "a"` first and short-circuits:
        (
            "enum_order_str_before_int_succeeds",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"a\" /\\ y = 0\nNext == x' = \"a\" /\\ y' = 1 - y\nSpec == Init /\\ [][Next]_<<x, y>> /\\ WF_<<x, y>>(Next)\nProp == []<><<(x' = \"a\") \\/ (x' = 1)>>_y\n====\n",
            cfg,
            EXIT_OK,
            "No error has been found",
        ),
        // `STEPS` discarded branches: trailing filter `y = 1` drops `x' = 1` during enumeration,
        // yet direct evaluation still reaches `x' = 1` on `x = "a"` (both with `\/ B` and empty):
        (
            "steps_discarded_branch_with_surviving_disjunct",
            "---- MODULE M ----\nVARIABLES x, y\nInit == x = \"a\" /\\ y = 0\nB == x' = \"a\" /\\ y' = 1\nNext == B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<(x' = 1 /\\ y = 1) \\/ B>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        (
            "steps_discarded_branch_empty_enumeration",
            "---- MODULE M ----\nVARIABLES x, y\nInit == x = \"a\" /\\ y = 0\nB == x' = \"a\" /\\ y' = 1\nNext == B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<(x' = 1 /\\ y = 1)>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        (
            "steps_discarded_branch_non_scalar_empty_enumeration",
            "---- MODULE M ----\nVARIABLES x, y\nInit == x = \"a\" /\\ y = 0\nB == x' = \"a\" /\\ y' = 1\nNext == B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<(x' = {1} /\\ y = 1)>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "equality",
        ),
        // Empty structured/interval membership domains still validate target shape in TLC
        // (both standalone and when followed by a surviving disjunct):
        (
            "steps_empty_record_set_membership",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"idle\" /\\ y = 0\nNext == x' = \"idle\" /\\ y' = 1\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<x' \\in [a : 1..y]>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "record",
        ),
        (
            "steps_empty_product_set_membership",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"idle\" /\\ y = 0\nNext == x' = \"idle\" /\\ y' = 1\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<x' \\in (1..y) \\X {0}>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "tuple",
        ),
        (
            "steps_empty_fcn_set_membership",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"idle\" /\\ y = 0\nNext == x' = \"idle\" /\\ y' = 1\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<x' \\in [1..2 -> {}]>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "function",
        ),
        (
            "steps_empty_record_set_membership_with_surviving_disjunct",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"idle\" /\\ y = 0\nB == x' = \"idle\" /\\ y' = 1\nNext == B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<(x' \\in [a : 1..y]) \\/ B>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "record",
        ),
        (
            "steps_empty_product_set_membership_with_surviving_disjunct",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"idle\" /\\ y = 0\nB == x' = \"idle\" /\\ y' = 1\nNext == B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<(x' \\in (1..y) \\X {0}) \\/ B>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "tuple",
        ),
        (
            "steps_empty_fcn_set_membership_with_surviving_disjunct",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = \"idle\" /\\ y = 0\nB == x' = \"idle\" /\\ y' = 1\nNext == B\nSpec == Init /\\ [][Next]_<<x, y>>\nProp == []<><<(x' \\in [1..2 -> {}]) \\/ B>>_y\n====\n",
            cfg,
            EXIT_EVAL,
            "function",
        ),
    ];
    check_cases("steps-lazy-eq", cases);
}

#[test]
fn simulate_and_bfs_liveness_assert_exits_14() {
    let tla = "---- MODULE SimAssert ----\n\
        EXTENDS TLC\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = 1\n\
        Spec == Init /\\ [][Next]_x\n\
        Prop == <>(Assert(x # 0, \"boom\"))\n\
        ====\n";
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
    let dir = write_spec("sim-live-assert", "SimAssert", tla, cfg);

    // Model checking across all tiers exits 14 (`EXIT_ASSERT`).
    for &(mode, args, env) in MODES {
        let (code, text) = run(dir.path(), "SimAssert", args, env);
        assert_eq!(code, EXIT_ASSERT, "bfs_assert [{mode}]: expected exit {EXIT_ASSERT}, got {code}\n{text}");
        assert!(text.contains("\"boom\""), "bfs_assert [{mode}]: missing assert payload\n{text}");
    }

    // `-simulate` liveness checking also exits 14 (`EXIT_ASSERT`), not 75 or 255.
    let sim_modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("sim -tlc -interp", &["-tlc", "-interp", "-simulate", "num=2", "-depth", "5", "-seed", "1", "-workers", "1", "-deadlock"], &[]),
        ("sim -tlc -compile", &["-tlc", "-compile", "-simulate", "num=2", "-depth", "5", "-seed", "1", "-workers", "1", "-deadlock"], &[]),
        ("sim default", &["-simulate", "num=2", "-depth", "5", "-seed", "1", "-workers", "1", "-deadlock"], &[]),
        (
            "sim paranoid",
            &["-compile", "-simulate", "num=2", "-depth", "5", "-seed", "1", "-workers", "1", "-deadlock"],
            &[("TLX_PARANOID", "1")],
        ),
    ];
    for &(mode, args, env) in sim_modes {
        let (code, text) = run(dir.path(), "SimAssert", args, env);
        assert_eq!(code, EXIT_ASSERT, "sim_assert [{mode}]: expected exit {EXIT_ASSERT}, got {code}\n{text}");
        assert!(text.contains("\"boom\""), "sim_assert [{mode}]: missing assert payload\n{text}");
    }
}

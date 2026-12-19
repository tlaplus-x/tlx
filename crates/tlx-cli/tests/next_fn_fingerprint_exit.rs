//! Regression tests for eager function-constructor and function-definition
//! body errors reported as TLC's `FingerprintException` (`EXIT_EVAL_ERROR` =
//! 75), while direct, point-application, domain, non-reducible-domain,
//! set-comprehension/map and non-Next-context errors keep their status.
//!
//! TLC `Tool.evalAppl` (`OPCODE_fc` / `OPCODE_rfs`) builds a plain-domain
//! function eagerly via `FcnLambdaValue.toFcnRcd()`, which wraps a body
//! failure in `FingerprintException` and maps to exit 75. A non-plain domain
//! (`SUBSET S`) and a `KeepLazy` point application keep the raw evaluation
//! error (exit 255). A plain-domain function materialized during state
//! fingerprinting also carries the fingerprint provenance.

use std::path::Path;
use std::time::Duration;

use tlx_testkit::TempDir;

const EXIT_OK: i32 = 0;
const EXIT_ASSUMPTION: i32 = 10;
const EXIT_EVAL: i32 = 75;
const EXIT_INVARIANT: i32 = 76;
const EXIT_GENERAL: i32 = 255;

/// Modes spanning the interpreter, compiled closure/JIT/C backends, the
/// no-pre-run compiled tier, `-tlc`, and `TLX_PARANOID=1` (`CODE-19`).
const MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("interp", &["-interp", "-workers", "1"], &[]),
    ("compile-c", &["-compile", "-workers", "1"], &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("compile-jit", &["-compile", "-workers", "1"], &[("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")]),
    ("compile-closure", &["-compile", "-workers", "1"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("compile-prerun0", &["-compile", "-workers", "1"], &[("TLX_PRERUN", "0"), ("TLX_PRERUN_REUSE", "0")]),
    ("tlc-interp", &["-tlc", "-interp", "-workers", "1"], &[]),
    ("tlc-compile", &["-tlc", "-compile", "-workers", "1"], &[("TLX_PRERUN_REUSE", "0")]),
    ("paranoid", &["-compile", "-workers", "1"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
];

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

fn write_spec(tag: &str, name: &str, tla: &str, cfg: &str) -> TempDir {
    let dir = TempDir::new(&format!("next-fn-fp-{tag}"));
    dir.write(&format!("{name}.tla"), tla);
    dir.write(&format!("{name}.cfg"), cfg);
    dir
}

fn run(dir: &Path, name: &str, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.check(format!("{name}.tla")).args(args).envs(env.iter().copied()).dir(dir).timeout(Duration::from_secs(60));
    let out = cmd.run();
    (out.code, out.text())
}

fn module(init: &str, next: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\n\
         EXTENDS Naturals, Sequences\n\
         VARIABLE x\n\
         Init == {init}\n\
         Next == {next}\n\
         Inv == {inv}\n\
         ====\n"
    )
}

fn next_module(next: &str) -> String {
    module("x = 0", next, "TRUE")
}

fn assert_case(tag: &str, tla: &str, cfg: &str, expected: i32, needle: &str, wrapped: Option<bool>) {
    let dir = write_spec(tag, "M", tla, cfg);
    for &(mode, args, env) in MODES {
        let (code, out) = run(&dir, "M", args, env);
        assert_eq!(code, expected, "{tag} [{mode}]: expected exit {expected}, got {code}:\n{out}");
        if !needle.is_empty() {
            assert!(out.contains(needle), "{tag} [{mode}]: missing {needle:?}:\n{out}");
        }
        if let Some(wrapped) = wrapped {
            let got = out.contains("TLC threw an unexpected exception.");
            assert_eq!(got, wrapped, "{tag} [{mode}]: expected unexpected-exception wrapper={wrapped}, got {got}:\n{out}");
        }
    }
}

#[test]
fn eager_function_body_errors_exit_75_and_direct_errors_stay_255() {
    let cases: &[(&str, &str, i32, &str, Option<bool>)] = &[
        // Finding reproducer and all 7 upstream variants.
        ("eager_head", "x' = [r \\in {1} |-> Head(<<>>)]", EXIT_EVAL, "Attempted to apply Head", Some(true)),
        ("eager_tail", "x' = [r \\in {1} |-> Tail(<<>>)]", EXIT_EVAL, "Attempted to apply Tail", Some(true)),
        ("eager_div", "x' = [r \\in {1} |-> 1 \\div 0]", EXIT_EVAL, "\\div is 0", Some(true)),
        ("eager_choose", "x' = [r \\in {1} |-> CHOOSE v \\in {1} : FALSE]", EXIT_EVAL, "CHOOSE", Some(true)),
        ("eager_oob", "x' = [r \\in {1} |-> <<1>>[2]]", EXIT_EVAL, "index 2", Some(true)),
        ("direct_head", "x' = Head(<<>>)", EXIT_GENERAL, "Attempted to apply Head", Some(false)),
        // State-dependent (not constant-folded) perturbations.
        (
            "multi_binder_interval",
            "x' = [a \\in 0..1, b \\in 1..2 |-> Head(SubSeq(<<1>>, 2, x + a))]",
            EXIT_EVAL,
            "TLC threw an unexpected exception.",
            Some(true),
        ),
        ("tuple_binder_plain", "x' = [<<a, b>> \\in {<<1, 2>>} |-> 1 \\div (a - 1)]", EXIT_EVAL, "\\div is 0", Some(true)),
        ("tuple_binder_product", "x' = [<<a, b>> \\in {1} \\X {2} |-> 1 \\div (a - 1)]", EXIT_EVAL, "\\div is 0", Some(true)),
    ];
    for &(tag, next, expected, needle, wrapped) in cases {
        assert_case(tag, &next_module(next), CFG, expected, needle, wrapped);
    }

    // Init: the eager function body error still exits 75.
    assert_case(
        "init_eager_tail",
        &module("x = [r \\in {1} |-> Tail(<<>>)]", "x' = x", "TRUE"),
        CFG,
        EXIT_EVAL,
        "Attempted to apply Tail",
        None,
    );

    // Guard position in Next.
    assert_case(
        "guard_position",
        &next_module("([r \\in {1} |-> Head(<<>>)] = <<>>) /\\ x' = 1"),
        CFG,
        EXIT_EVAL,
        "Attempted to apply Head",
        Some(true),
    );

    // LET function definition over a plain domain.
    assert_case(
        "let_plain_fcn",
        &next_module("x' = LET f[r \\in {1}] == Head(<<>>) IN f"),
        CFG,
        EXIT_EVAL,
        "Attempted to apply Head",
        Some(true),
    );

    // A plain-domain function kept lazy by a receiver tuple selection escapes
    // to state materialization; its body error keeps fingerprint provenance.
    assert_case(
        "escaped_kept_plain",
        &next_module("x' = (<< [r \\in {1} |-> Head(<<>>)], 1 >>)[1]"),
        CFG,
        EXIT_EVAL,
        "Attempted to apply Head",
        Some(true),
    );
}

#[test]
fn negative_and_boundary_controls_keep_255() {
    let cases: &[(&str, &str, &str)] = &[
        // KeepLazy point application evaluates only the applied point.
        ("point_apply", "x' = [r \\in {1} |-> Head(<<>>)][1]", "Attempted to apply Head"),
        // A domain error happens before the function is constructed.
        ("domain_error", "x' = [r \\in Head(<<>>) |-> 1]", "Attempted to apply Head"),
        // Non-reducible lazy-set domain.
        ("non_reducible_domain", "x' = [s \\in SUBSET {1} |-> Head(<<>>)]", "Attempted to apply Head"),
        // Set comprehension / set-mapping errors are not function constructors.
        ("set_filter_error", "x' = {r \\in {1} : Head(<<>>) = 1}", "Attempted to apply Head"),
        ("set_map_error", "x' = {Head(<<>>) : r \\in {1}}", "Attempted to apply Head"),
    ];
    for &(tag, next, needle) in cases {
        assert_case(tag, &next_module(next), CFG, EXIT_GENERAL, needle, Some(false));
    }
}

#[test]
fn enclosing_context_keeps_its_exit_code() {
    // Invariant evaluation failure: exit 76 (TLC_EXIT_SAFETY_EVAL).
    let inv = module("x = 0", "x' = 1", "x = 0 \\/ ([r \\in {1} |-> Head(<<>>)] = <<>>)");
    assert_case("invariant", &inv, CFG, EXIT_INVARIANT, "Evaluating invariant Inv failed.", Some(false));

    // ASSUME evaluation failure: exit 10 (EXIT_ASSUMPTION).
    let assume = "---- MODULE M ----\n\
                  EXTENDS Naturals, Sequences\n\
                  VARIABLE x\n\
                  Init == x = 0\n\
                  Next == x' = x\n\
                  ASSUME ([r \\in {1} |-> Head(<<>>)] = <<>>)\n\
                  ====\n";
    let dir = write_spec("assume", "M", assume, "INIT Init\nNEXT Next\n");
    for &(mode, args, env) in MODES {
        let (code, out) = run(&dir, "M", args, env);
        assert_eq!(code, EXIT_ASSUMPTION, "assume [{mode}]: expected exit {EXIT_ASSUMPTION}, got {code}:\n{out}");
        assert!(out.contains("Attempted to apply Head"), "assume [{mode}]: missing Head error:\n{out}");
    }

    // A clean repair passes in every mode (control for the status above).
    assert_case("clean_control", &next_module("x' = [r \\in {1} |-> r]"), CFG, EXIT_OK, "No error has been found.", Some(false));
}

#[test]
fn simulation_keeps_255() {
    let dir = write_spec("simulate", "M", &next_module("x' = [r \\in {1} |-> Head(<<>>)]"), "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let sim = ["-simulate", "num=1", "-depth", "2", "-seed", "1", "-workers", "1"];
    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("simulate", &sim, &[]),
        ("simulate-interp", &["-interp"], &[]),
        ("simulate-compile-prerun0", &["-compile"], &[("TLX_PRERUN", "0"), ("TLX_PRERUN_REUSE", "0")]),
    ];
    for &(mode, extra, env) in modes {
        let mut args = sim.to_vec();
        args.extend_from_slice(extra);
        let (code, out) = run(&dir, "M", &args, env);
        assert_eq!(code, EXIT_GENERAL, "{mode}: expected exit {EXIT_GENERAL}, got {code}:\n{out}");
        assert!(out.contains("Attempted to apply Head"), "{mode}: missing Head error:\n{out}");
    }
}

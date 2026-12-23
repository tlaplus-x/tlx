//! Parse and semantic errors name the file they are in, also when the error
//! is in a module the spec EXTENDS (FE-7). The path is the one the user would
//! recognize: relative to the working directory when the module is under it.

use std::path::Path;

const A: &str = "---- MODULE A ----\nEXTENDS B\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
const CFG: &str = "INIT Init\nNEXT Next\n";

/// A fresh directory with A.tla, A.cfg and the given B.tla.
fn setup(b: &str) -> tlx_testkit::TempDir {
    let dir = tlx_testkit::TempDir::new("diagnostics");
    std::fs::write(dir.join("A.tla"), A).unwrap();
    std::fs::write(dir.join("A.cfg"), CFG).unwrap();
    std::fs::write(dir.join("B.tla"), b).unwrap();
    dir
}

/// Run `tlx check <spec>` in `dir`; (exit code, stdout, stderr). The
/// diagnostics go to stderr, TLC's `Error: ...` summary to stdout.
fn check(dir: &Path, spec: &str) -> (i32, String, String) {
    let out = tlx_testkit::tlx!().args(["check", spec]).dir(dir).run();
    (out.code, out.stdout, out.stderr)
}

#[test]
fn semantic_error_in_extended_module_names_its_file() {
    let dir = setup("---- MODULE B ----\nFoo == Undefined + 1\n====\n");
    let (code, out, err) = check(&dir, "A.tla");
    assert_eq!(code, 150, "{out}{err}");
    assert!(err.contains("B.tla:2:8: Unknown operator: `Undefined'.\n"), "{err}");
    assert!(err.contains("B.tla:2:18: Unknown operator: `+'.\n"), "{err}");
    assert!(out.ends_with("Error: Parsing or semantic analysis failed.\n"), "{out}");
    // No bare `line:col` diagnostics left.
    assert!(!err.lines().any(|l| l.starts_with("2:")), "{err}");
}

#[test]
fn syntax_error_in_extended_module_names_its_file() {
    let dir = setup("---- MODULE B ----\nFoo == (1\n====\n");
    let (code, out, err) = check(&dir, "A.tla");
    assert_eq!(code, 150, "{out}{err}");
    assert!(err.lines().any(|l| l.starts_with("B.tla:2:1: syntax error at or after")), "{err}");
}

#[test]
fn error_in_root_module_names_its_file() {
    let dir = setup("---- MODULE B ----\nFoo == 1\n====\n");
    std::fs::write(dir.join("A.tla"), "---- MODULE A ----\nEXTENDS B\nBar == Undefined\n====\n").unwrap();
    let (code, out, err) = check(&dir, "A.tla");
    assert_eq!(code, 150, "{out}{err}");
    assert!(err.contains("A.tla:3:8: Unknown operator: `Undefined'.\n"), "{err}");
}

#[test]
fn absolute_spec_path_is_printed_relative_to_the_working_directory() {
    let dir = setup("---- MODULE B ----\nFoo == Undefined + 1\n====\n");
    let (code, out, err) = check(&dir, dir.join("A.tla").to_str().unwrap());
    assert_eq!(code, 150, "{out}{err}");
    assert!(err.contains("B.tla:2:8: Unknown operator: `Undefined'.\n"), "{err}");
    assert!(!err.contains(dir.to_str().unwrap()), "{err}");
}

#[test]
fn module_outside_the_working_directory_keeps_its_path() {
    let dir = setup("---- MODULE B ----\nFoo == Undefined + 1\n====\n");
    // `..` from the spec's directory: the module is not under the working
    // directory, so its path stays as it was found.
    let sub = dir.join("sub");
    std::fs::create_dir(&sub).unwrap();
    let (code, out, err) = check(&sub, "../A.tla");
    assert_eq!(code, 150, "{out}{err}");
    assert!(err.contains("../B.tla:2:8: Unknown operator: `Undefined'.\n"), "{err}");
}

fn check_with_args(dir: &Path, spec: &str, extra: &[&str]) -> (i32, String, String) {
    let mut cmd = tlx_testkit::tlx!();
    cmd.arg("check").arg(spec);
    for a in extra {
        cmd.arg(a);
    }
    let out = cmd.dir(dir).run();
    (out.code, out.stdout, out.stderr)
}

#[test]
fn constant_false_top_level_property_exits_151_with_code_2230() {
    let cases = [
        ("literal_false", "Prop == FALSE"),
        ("conjunct_false", "Prop == TRUE /\\ FALSE"),
        ("nonempty_forall_false", "Prop == \\A y \\in {1, 2} : FALSE"),
    ];
    for (label, prop_def) in cases {
        let tla = format!("---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\n{prop_def}\n====\n");
        let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("prop-false-{label}"), &tla, cfg);
        for tier in ["-interp", "-compile"] {
            let (code, out, err) = check_with_args(&dir, "P.tla", &[tier, "-deadlock"]);
            assert_eq!(code, 151, "{label} {tier}: {out}{err}");
            assert!(out.contains("Error: The property of Prop is equal to FALSE\n"), "{label} {tier}: {out}{err}");

            let (tcode, tout, terr) = check_with_args(&dir, "P.tla", &[tier, "-deadlock", "-tool"]);
            assert_eq!(tcode, 151, "{label} {tier} -tool: {tout}{terr}");
            assert!(
                tout.contains("@!@!@STARTMSG 2230:1 @!@!@\nThe property of Prop is equal to FALSE\n@!@!@ENDMSG 2230 @!@!@"),
                "{label} {tier} -tool: {tout}{terr}"
            );
        }
    }
}

#[test]
fn constant_false_property_conjunct_exits_151_with_code_2237() {
    let cases: &[(&str, &str, &str, &str)] = &[
        (
            "always_and_false",
            "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == [](x >= 0) /\\ FALSE\n====\n",
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            "FALSE",
        ),
        (
            "init_and_false",
            "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == (x = 0) /\\ FALSE\n====\n",
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            "FALSE",
        ),
        (
            "eventually_and_false",
            "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == <>(x = 1) /\\ FALSE\n====\n",
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            "FALSE",
        ),
        (
            "let_always_and_false",
            "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == LET a == 1 IN [](x >= 0) /\\ FALSE\n====\n",
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            "FALSE",
        ),
        (
            "const_def_false",
            "---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nF == FALSE\nProp == [](x >= 0) /\\ F\n====\n",
            "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            "F",
        ),
        (
            "cfg_const_false",
            "---- MODULE P ----\nEXTENDS Integers\nCONSTANT K\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == [](x >= 0) /\\ K\n====\n",
            "CONSTANT K = FALSE\nINIT Init\nNEXT Next\nPROPERTY Prop\n",
            "K",
        ),
    ];
    for (label, tla, cfg, expected_name) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("prop-conj-{label}"), tla, cfg);
        let msg = format!("The spec is trivially false because {expected_name} is false.");
        for tier in ["-interp", "-compile"] {
            let (code, out, err) = check_with_args(&dir, "P.tla", &[tier, "-deadlock"]);
            assert_eq!(code, 151, "{label} {tier}: {out}{err}");
            assert!(out.contains(&format!("Error: {msg}\n")), "{label} {tier}: {out}{err}");

            let (tcode, tout, terr) = check_with_args(&dir, "P.tla", &[tier, "-deadlock", "-tool"]);
            assert_eq!(tcode, 151, "{label} {tier} -tool: {tout}{terr}");
            assert!(
                tout.contains(&format!("@!@!@STARTMSG 2237:1 @!@!@\n{msg}\n@!@!@ENDMSG 2237 @!@!@")),
                "{label} {tier} -tool: {tout}{terr}"
            );
        }
    }
}

#[test]
fn constant_false_specification_conjunct_exits_151_with_code_2237() {
    let cases = [
        (
            "literal_false",
            "---- MODULE S ----\nVARIABLE x\nNext == x' = x\nSpec == x = 0 /\\ FALSE /\\ [][Next]_x\n====\n",
            "SPECIFICATION Spec\n",
            "FALSE",
        ),
        (
            "cfg_const_false",
            "---- MODULE S ----\nCONSTANT K\nVARIABLE x\nNext == x' = x\nSpec == x = 0 /\\ K /\\ [][Next]_x\n====\n",
            "CONSTANT K = FALSE\nSPECIFICATION Spec\n",
            "K",
        ),
    ];
    for (label, tla, cfg, expected_name) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("spec-conj-{label}"), tla, cfg);
        let msg = format!("The spec is trivially false because {expected_name} is false.");
        for tier in ["-interp", "-compile"] {
            let (code, out, err) = check_with_args(&dir, "S.tla", &[tier, "-deadlock"]);
            assert_eq!(code, 151, "{label} {tier}: {out}{err}");
            assert!(out.contains(&format!("Error: {msg}\n")), "{label} {tier}: {out}{err}");

            let (tcode, tout, terr) = check_with_args(&dir, "S.tla", &[tier, "-deadlock", "-tool"]);
            assert_eq!(tcode, 151, "{label} {tier} -tool: {tout}{terr}");
            assert!(
                tout.contains(&format!("@!@!@STARTMSG 2237:1 @!@!@\n{msg}\n@!@!@ENDMSG 2237 @!@!@")),
                "{label} {tier} -tool: {tout}{terr}"
            );
        }
    }

    // Literal TRUE as the only init conjunct in SPECIFICATION is dropped like a
    // TRUE-valued constant definition, reporting TLC_CONFIG_MISSING_INIT (2231).
    let dir = tlx_testkit::TempDir::with_spec(
        "spec-true-only-init",
        "---- MODULE S ----\nVARIABLE x\nNext == x' = x\nSpec == TRUE /\\ [][Next]_x\n====\n",
        "SPECIFICATION Spec\n",
    );
    let (code, out, err) = check_with_args(&dir, "S.tla", &["-interp", "-deadlock", "-tool"]);
    assert_eq!(code, 151, "{out}{err}");
    assert!(out.contains("@!@!@STARTMSG 2231:1 @!@!@"), "{out}{err}");
}

#[test]
fn property_constant_and_temporal_negative_controls() {
    let cases: &[(&str, &str, i32)] = &[
        ("prop_true", "Prop == TRUE", 0),
        ("prop_always_and_true", "Prop == [](x >= 0) /\\ TRUE", 0),
        ("prop_empty_forall_false", "Prop == \\A y \\in {} : FALSE", 0),
        ("prop_always_and_compound_false", "Prop == [](x >= 0) /\\ (1 = 2)", 13),
        ("prop_always_false", "Prop == []FALSE", 12),
        ("prop_eventually_false", "Prop == <>FALSE", 13),
        ("prop_non_boolean_int", "Prop == 42", 75),
    ];
    for (label, prop_def, expected_exit) in cases {
        let tla = format!("---- MODULE P ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\n{prop_def}\n====\n");
        let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
        let dir = tlx_testkit::TempDir::with_spec(&format!("prop-neg-{label}"), &tla, cfg);
        for tier in ["-interp", "-compile"] {
            let (code, out, err) = check_with_args(&dir, "P.tla", &[tier, "-deadlock"]);
            assert_eq!(code, *expected_exit, "{label} {tier}: {out}{err}");
        }
    }
}

// Documentation modules must be parsed without requiring imports or a cfg.
#[test]
fn parse_only_does_not_resolve_imports_or_load_a_model() {
    let dir = tlx_testkit::TempDir::new("parse-only");
    std::fs::write(dir.join("Example.tla"), "---- MODULE Example ----\nEXTENDS NotInstalled\nValue == Unknown\n====\n").unwrap();
    let out = tlx_testkit::tlx!().args(["parse", "Example.tla"]).dir(&dir).run();
    assert_eq!(out.code, 0, "{}{}", out.stdout, out.stderr);
    assert!(out.stdout.is_empty());
}

#[test]
fn parse_only_rejects_malformed_source_with_a_location() {
    let dir = tlx_testkit::TempDir::new("parse-only-bad");
    std::fs::write(dir.join("Example.tla"), "---- MODULE Example ----\nValue == (1\n====\n").unwrap();
    let out = tlx_testkit::tlx!().args(["parse", "Example.tla"]).dir(&dir).run();
    assert_eq!(out.code, 1, "{}{}", out.stdout, out.stderr);
    assert!(out.stderr.contains("Example.tla:2:"), "{}", out.stderr);
}

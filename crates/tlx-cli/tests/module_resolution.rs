//! The CommunityModules are bundled with tlx, as TLC finds them in its jars:
//! a spec extends them without `-I`, and modules in the spec's directory or
//! in `-I` directories take precedence over the bundled ones (standard
//! modules included), in TLC's lookup order (`SimpleFilenameToStream`).
//! `TLX_CLASSPATH` mirrors TLC's Java classpath: its directories are searched
//! after the built-in standard and community modules, so a module there does
//! not shadow a built-in one, while `-I` (TLC's `-DTLA-Library`) does.

use std::path::Path;

fn temp_dir(tag: &str) -> tlx_testkit::TempDir {
    tlx_testkit::TempDir::new(&format!("module-resolution-{tag}"))
}

/// Run `tlx check Spec.tla` in `dir` with `args` and `env`; (exit code, output).
fn check(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let mut cmd = tlx_testkit::tlx!();
    cmd.args(["check", "Spec.tla", "-config", "Spec.cfg", "-workers", "1"]).args(args).dir(dir);
    cmd.envs(env.iter().copied());
    let out = cmd.run();
    (out.code, out.text())
}

/// Like `check`, but in default mode and tier (no `-tlc -interp` injected).
fn check_default(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.args(["check", "Spec.tla", "-config", "Spec.cfg", "-workers", "1"]).args(args).dir(dir);
    cmd.envs(env.iter().copied());
    let out = cmd.run();
    (out.code, out.text())
}

fn write_spec(dir: &Path, body: &str) {
    std::fs::write(dir.join("Spec.tla"), format!("---- MODULE Spec ----\n{body}\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n"))
        .unwrap();
    std::fs::write(dir.join("Spec.cfg"), "INIT Init\nNEXT Next\n").unwrap();
}

#[test]
fn community_modules_need_no_search_path() {
    let dir = temp_dir("plain");
    write_spec(
        &dir,
        "EXTENDS SequencesExt, FiniteSetsExt, Functions, Folds, Relation, Bitwise, TLC, Integers\n\
         LOCAL G == INSTANCE Graphs\n\
         ASSUME Reverse(<<1, 2, 3>>) = <<3, 2, 1>>\n\
         ASSUME SumSet(1..10) = 55\n\
         ASSUME Range([i \\in 1..3 |-> i * i]) = {1, 4, 9}\n\
         ASSUME IsReflexive([p \\in {1} \\X {1} |-> TRUE], {1})\n\
         ASSUME 5 & 3 = 1\n\
         ASSUME G!SimplePath([node |-> {1, 2}, edge |-> {<<1, 2>>}]) = {<<1>>, <<2>>, <<1, 2>>}",
    );
    let (code, out) = check(&dir, &[], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("No error has been found"), "{out}");
}

#[test]
fn search_paths_take_precedence() {
    let dir = temp_dir("override");
    let lib = dir.join("lib");
    std::fs::create_dir_all(&lib).unwrap();
    // A community module and a standard module of the same names: both are
    // read from the -I directory (TLC's -DTLA-Library precedes its jar);
    // the Java-overridden operators stay native (Cardinality).
    std::fs::write(lib.join("Folds.tla"), "---- MODULE Folds ----\nMarkerFolds == 7\n====\n").unwrap();
    std::fs::write(
        lib.join("FiniteSets.tla"),
        "---- MODULE FiniteSets ----\nLOCAL INSTANCE Naturals\nIsFiniteSet(S) == TRUE\nCardinality(S) == 42\nMarkerFS == 1\n====\n",
    )
    .unwrap();
    write_spec(&dir, "EXTENDS Folds, FiniteSets, TLC\nASSUME MarkerFolds = 7 /\\ MarkerFS = 1 /\\ Cardinality({1, 2}) = 2");
    let (code, out) = check(&dir, &["-I", "lib"], &[]);
    assert_eq!(code, 0, "{out}");
    // Without -I the bundled modules have no markers.
    let (code, out) = check(&dir, &[], &[]);
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("MarkerFolds"), "{out}");
    // The spec's directory comes first.
    std::fs::rename(lib.join("Folds.tla"), dir.join("Folds.tla")).unwrap();
    std::fs::write(lib.join("Folds.tla"), "---- MODULE Folds ----\nMarkerFolds == 8\n====\n").unwrap();
    let (code, out) = check(&dir, &["-I", "lib"], &[]);
    assert_eq!(code, 0, "{out}");
}

/// A `lib/` directory with the given modules, and a spec that needs CopiesIn
/// from the built-in Bags.
fn setup(tag: &str, lib: &[(&str, &str)]) -> tlx_testkit::TempDir {
    let dir = temp_dir(tag);
    let lib_dir = dir.join("lib");
    std::fs::create_dir_all(&lib_dir).unwrap();
    for (name, src) in lib {
        std::fs::write(lib_dir.join(format!("{name}.tla")), src).unwrap();
    }
    // The bag `[e \in {1, 2} |-> 3]` has 3 copies of 1.
    std::fs::write(
        dir.join("Spec.tla"),
        "---- MODULE Spec ----\nEXTENDS Bags\nVARIABLE x\nInit == x = CopiesIn(1, [e \\in {1, 2} |-> 3])\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(dir.join("Spec.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    dir
}

#[test]
fn classpath_is_searched_after_the_builtin_modules() {
    // A lib/Bags.tla without CopiesIn: on the classpath it must lose to the
    // built-in Bags, with -I it must win (as TLC's -DTLA-Library).
    let dir = setup("bags", &[("Bags", "---- MODULE Bags ----\nFoo == 1\n====\n")]);
    let clspath = dir.join("lib");
    let (code, out) = check(&dir, &[], &[("TLX_CLASSPATH", clspath.to_str().unwrap())]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("No error has been found"), "{out}");
    let (code, out) = check(&dir, &["-I", "lib"], &[]);
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("CopiesIn"), "{out}");
}

#[test]
fn classpath_finds_modules_that_are_not_built_in() {
    let dir = temp_dir("only-here");
    std::fs::create_dir_all(dir.join("lib")).unwrap();
    std::fs::write(dir.join("lib/OnlyHere.tla"), "---- MODULE OnlyHere ----\nBar == 5\n====\n").unwrap();
    std::fs::write(
        dir.join("Spec.tla"),
        "---- MODULE Spec ----\nEXTENDS OnlyHere\nVARIABLE x\nInit == x = Bar\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(dir.join("Spec.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let clspath = dir.join("lib");
    let (code, out) = check(&dir, &[], &[("TLX_CLASSPATH", clspath.to_str().unwrap())]);
    assert_eq!(code, 0, "{out}");
    let (code, out) = check(&dir, &[], &[]);
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("OnlyHere"), "{out}");
}

const DECL_DUPLICATE: &str = "---- MODULE Spec ----\nVARIABLE x\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
const SIMPLE_CFG: &str = "INIT Init\nNEXT Next\n";

#[track_caller]
fn assert_decl_duplicate_run(out: &str, symbol: &str) {
    assert!(out.contains("Warning:"), "{out}");
    assert!(out.contains(&format!("Multiple declarations or definitions for symbol {symbol}.")), "{out}");
    assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
    assert!(out.contains("The depth of the complete state graph search is 1."), "{out}");
}

#[test]
fn decl_duplicate_warns_and_deduplicates_in_every_tier() {
    let dir = tlx_testkit::TempDir::with_spec("decl-duplicate", DECL_DUPLICATE, SIMPLE_CFG);
    let (code, out) = check(&dir, &[], &[]);
    assert_eq!(code, 0, "{out}");
    assert_decl_duplicate_run(&out, "x");

    let (code, out) = check(&dir, &["-compile"], &[]);
    assert_eq!(code, 0, "{out}");
    assert_decl_duplicate_run(&out, "x");
    assert!(out.contains("compile: layout: 1 words"), "{out}");

    let (code, out) = check(&dir, &["-compile"], &[("TLX_PARANOID", "1")]);
    assert_eq!(code, 0, "{out}");
    assert_decl_duplicate_run(&out, "x");
    assert!(out.contains("compile: layout: 1 words"), "{out}");

    let (code, out) = check_default(&dir, &[], &[]);
    assert_eq!(code, 0, "{out}");
    assert_decl_duplicate_run(&out, "x");
    assert!(out.contains("compile: layout: 1 words"), "{out}");

    let (code, out) = check(&dir, &["-nowarning"], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(!out.contains("Warning:"), "{out}");
    assert!(!out.contains("Multiple declarations or definitions for symbol x."), "{out}");
    let (code, out) = check_default(&dir, &["-nowarning"], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(!out.contains("Warning:"), "{out}");
    assert!(!out.contains("Multiple declarations or definitions for symbol x."), "{out}");
}

#[test]
fn duplicate_declarations_accept_cfg_bindings_and_preserve_assumptions() {
    let spec = "---- MODULE Spec ----\nCONSTANT c\nCONSTANT c\nVARIABLE x\nInit == x = c\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-const", spec, "INIT Init\nNEXT Next\nCONSTANT c = 7\n");
    let (code, out) = check(&dir, &[], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("Multiple declarations or definitions for symbol c."), "{out}");

    let spec = "---- MODULE Spec ----\nCONSTANT F(_)\nCONSTANT F(_)\nId(v) == v\nVARIABLE x\nInit == x = F(3)\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-const-op", spec, "INIT Init\nNEXT Next\nCONSTANT F <- Id\n");
    let (code, out) = check(&dir, &[], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("Multiple declarations or definitions for symbol F."), "{out}");

    // The first `A` (TRUE) stays bound in `Init`, while the second ASSUME
    // body is still checked and fails with TLC's assumption exit code 10.
    let spec = "---- MODULE Spec ----\nASSUME A == TRUE\nASSUME A == FALSE\nVARIABLE x\nInit == x = 0 /\\ A\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-assume", spec, SIMPLE_CFG);
    let (code, out) = check(&dir, &[], &[]);
    assert_eq!(code, 10, "{out}");
    assert!(out.contains("Multiple declarations or definitions for symbol A."), "{out}");
    assert!(out.contains("is false."), "{out}");
}

#[test]
fn duplicate_named_instance_keeps_the_first() {
    let spec = "---- MODULE Spec ----\nEXTENDS Naturals\nVARIABLE x\nI == INSTANCE Sub1 WITH k <- 1\nI == INSTANCE Sub2 WITH k <- 3\nV == I!V\nInit == x = V\nNext == x' = x\nInv == V = 1 /\\ x = 1\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance", spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    dir.write("Sub1.tla", "---- MODULE Sub1 ----\nCONSTANT k\nV == k\n====\n");
    dir.write("Sub2.tla", "---- MODULE Sub2 ----\nEXTENDS Naturals\nCONSTANT k\nV == k + 10\n====\n");
    let (code, out) = check(&dir, &[], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("Multiple declarations or definitions for symbol I."), "{out}");
    assert_decl_duplicate_run(&out, "I");
}

#[test]
fn duplicate_named_instance_still_checks_later_substitutions() {
    let spec = "---- MODULE Spec ----\nVARIABLE x\nJ == INSTANCE I WITH c <- 1, v <- x\nJ == INSTANCE I WITH c <- x, v <- x\nInit == x = 0\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-level", spec, SIMPLE_CFG);
    dir.write("I.tla", "---- MODULE I ----\nCONSTANT c\nVARIABLE v\nA == v' = c\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 150, "{out}");
        assert!(out.contains("substituted for 'c'"), "{out}");
        assert!(out.contains("must be at most 0"), "{out}");
    }
}

#[test]
fn duplicate_named_instance_qualified_names_fall_through() {
    let spec = "---- MODULE Spec ----\nVARIABLE x\nJ == INSTANCE I WITH c <- 1, v <- x\nJ == INSTANCE K WITH c <- 2, v <- x\nInit == x = J!B\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-qualified", spec, SIMPLE_CFG);
    dir.write("I.tla", "---- MODULE I ----\nCONSTANT c\nVARIABLE v\nA == v' = c\n====\n");
    dir.write("K.tla", "---- MODULE K ----\nCONSTANT c\nVARIABLE v\nB == c\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("Multiple declarations or definitions for symbol J."), "{out}");
        assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
        assert!(out.contains("The depth of the complete state graph search is 1."), "{out}");
    }
}

#[test]
fn duplicate_named_instance_qualified_names_use_exported_bindings() {
    let spec = "---- MODULE Spec ----\nVARIABLE x\nJ == INSTANCE First\nJ == INSTANCE Public\nInit == x = J!B\nNext == x' = x\nInv == x = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-private", spec, cfg);
    dir.write("First.tla", "---- MODULE First ----\nLOCAL B == 1\nA == B\n====\n");
    dir.write("Public.tla", "---- MODULE Public ----\nB == 2\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("Multiple declarations or definitions for symbol J."), "{out}");
        assert!(out.contains("Model checking completed. No error has been found."), "{out}");
        assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
        assert!(out.contains("The depth of the complete state graph search is 1."), "{out}");
        assert!(!out.contains("Invariant Inv is violated."), "{out}");
    }
}

#[test]
fn duplicate_named_instance_qualified_arity_conflict_is_error() {
    let spec = "---- MODULE Spec ----\nVARIABLE x\nJ == INSTANCE First\nJ == INSTANCE Public\nInit == x = J!B\nNext == x' = x\nInv == x = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-arity", spec, cfg);
    dir.write("First.tla", "---- MODULE First ----\nLOCAL B == 1\nA == B\n====\n");
    dir.write("Public.tla", "---- MODULE Public ----\nB == 2\nA(y) == y\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 150, "{out}");
        assert!(out.contains("Multiply-defined symbol 'J!A'"), "{out}");
    }
}

#[test]
fn duplicate_named_instance_nested_qualified_arity_conflict_is_error() {
    let spec = "---- MODULE Spec ----\nVARIABLE x\nJ == INSTANCE Left\nJ == INSTANCE Right\nInit == x = J!K!A\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-nested-arity", spec, SIMPLE_CFG);
    dir.write("Read.tla", "---- MODULE Read ----\nA == 1\n====\n");
    dir.write("Write.tla", "---- MODULE Write ----\nA(y) == y\n====\n");
    dir.write("Left.tla", "---- MODULE Left ----\nK == INSTANCE Read\n====\n");
    dir.write("Right.tla", "---- MODULE Right ----\nK == INSTANCE Write\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 150, "{out}");
        assert!(out.contains("Multiply-defined symbol 'J!K!A'"), "{out}");
    }
}

#[test]
fn exported_named_instance_survives_earlier_local_duplicate() {
    let spec = "---- MODULE Spec ----\nEXTENDS Facade\nVARIABLE x\nInit == x = J!B\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-local-public", spec, SIMPLE_CFG);
    dir.write("Read.tla", "---- MODULE Read ----\nA == 1\n====\n");
    dir.write("Public.tla", "---- MODULE Public ----\nB == 2\n====\n");
    dir.write("Facade.tla", "---- MODULE Facade ----\nLOCAL J == INSTANCE Read\nJ == INSTANCE Public\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("Multiple declarations or definitions for symbol J."), "{out}");
        assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
        assert!(out.contains("The depth of the complete state graph search is 1."), "{out}");
    }
}

#[test]
fn local_instance_qualified_binding_shadows_later_public_duplicate() {
    let spec = "---- MODULE Spec ----\nEXTENDS Facade\nVARIABLE x\nInit == x = J!B\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-local-shadow", spec, SIMPLE_CFG);
    dir.write("Read.tla", "---- MODULE Read ----\nB == 1\n====\n");
    dir.write("Public.tla", "---- MODULE Public ----\nB == 2\n====\n");
    dir.write("Facade.tla", "---- MODULE Facade ----\nLOCAL J == INSTANCE Read\nJ == INSTANCE Public\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 150, "{out}");
        assert!(out.contains("unknown identifier `B` in instance"), "{out}");
    }
}

#[test]
fn reexported_named_instance_keeps_qualified_shapes() {
    let spec = "---- MODULE Spec ----\nEXTENDS Both\nVARIABLE x\nJ == INSTANCE Other\nInit == x = 0\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-reexport", spec, SIMPLE_CFG);
    dir.write("Alpha.tla", "---- MODULE Alpha ----\nA == 0\n====\n");
    dir.write("Public.tla", "---- MODULE Public ----\nB == 2\n====\n");
    dir.write("Left.tla", "---- MODULE Left ----\nJ == INSTANCE Alpha\n====\n");
    dir.write("Right.tla", "---- MODULE Right ----\nJ == INSTANCE Public\n====\n");
    dir.write("Both.tla", "---- MODULE Both ----\nEXTENDS Left, Right\n====\n");
    dir.write("Other.tla", "---- MODULE Other ----\nB(y) == y\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 150, "{out}");
        assert!(out.contains("Multiply-defined symbol 'J!B'"), "{out}");
    }
}

#[test]
fn sibling_public_qualified_binding_survives_shadowed_local_export() {
    let spec = "---- MODULE Spec ----\nEXTENDS Wrapper, Right\nVARIABLE x\nInit == x = J!B\nNext == x' = x\nInv == x = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-boundary-valid", spec, cfg);
    dir.write("Private.tla", "---- MODULE Private ----\nB == 1\n====\n");
    dir.write("Public.tla", "---- MODULE Public ----\nB == 2\n====\n");
    dir.write("Alpha.tla", "---- MODULE Alpha ----\nA == 0\n====\n");
    dir.write("Wrapper.tla", "---- MODULE Wrapper ----\nLOCAL J == INSTANCE Private\nJ == INSTANCE Alpha\n====\n");
    dir.write("Right.tla", "---- MODULE Right ----\nJ == INSTANCE Public\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("Model checking completed. No error has been found."), "{out}");
        assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
        assert!(out.contains("The depth of the complete state graph search is 1."), "{out}");
    }
}

#[test]
fn local_anonymous_instance_shadows_public_named_instance_export() {
    let spec = "---- MODULE Spec ----\nEXTENDS Facade\nVARIABLE x\nInit == x = J!B\nNext == x' = x\nInv == x = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-boundary-invalid", spec, cfg);
    dir.write("Private.tla", "---- MODULE Private ----\nB == 1\n====\n");
    dir.write("Public.tla", "---- MODULE Public ----\nB == 2\n====\n");
    dir.write("Helpers.tla", "---- MODULE Helpers ----\nJ == INSTANCE Private\n====\n");
    dir.write("Facade.tla", "---- MODULE Facade ----\nLOCAL INSTANCE Helpers\nJ == INSTANCE Public\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 150, "{out}");
        assert!(out.contains("unknown identifier `B` in instance"), "{out}");
    }
}

#[test]
fn substituted_declaration_does_not_block_later_qualified_definition() {
    let spec = "---- MODULE Spec ----\nVARIABLE x\nJ == INSTANCE Base WITH Limit <- 2\nJ == INSTANCE Defaults\nInit == x = J!Limit\nNext == x' = x\nInv == J!Allowed(x)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-decl-qualified", spec, cfg);
    dir.write("Base.tla", "---- MODULE Base ----\nCONSTANT Limit\nAllowed(n) == n = Limit\n====\n");
    dir.write("Defaults.tla", "---- MODULE Defaults ----\nLimit == 2\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("Multiple declarations or definitions for symbol J."), "{out}");
        assert!(out.contains("Model checking completed. No error has been found."), "{out}");
        assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
        assert!(out.contains("The depth of the complete state graph search is 1."), "{out}");
    }
}

#[test]
fn shadowed_qualified_path_does_not_leak_shape_to_importers() {
    let spec =
        "---- MODULE Spec ----\nEXTENDS Facade\nVARIABLE x\nJ == INSTANCE Other\nInit == x = 0\nNext == x' = x\nInv == J!B(0) = 0\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-instance-shape-leak", spec, cfg);
    dir.write("Private.tla", "---- MODULE Private ----\nB == 1\n====\n");
    dir.write("Public.tla", "---- MODULE Public ----\nB == 2\n====\n");
    dir.write("Facade.tla", "---- MODULE Facade ----\nLOCAL J == INSTANCE Private\nJ == INSTANCE Public\n====\n");
    dir.write("Other.tla", "---- MODULE Other ----\nB(y) == y\n====\n");
    for (code, out) in [check(&dir, &[], &[]), check_default(&dir, &[], &[])] {
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("Multiple declarations or definitions for symbol J."), "{out}");
        assert!(out.contains("Model checking completed. No error has been found."), "{out}");
        assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
    }
}

#[test]
fn duplicate_declarations_inside_an_instantiated_module_run() {
    let spec =
        "---- MODULE Spec ----\nVARIABLE x\nI == INSTANCE SubDup WITH v <- x, k <- 0\nInv == I!Val\nInit == x = 0\nNext == x' = x\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-inst-sub", spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let sub = "---- MODULE SubDup ----\nCONSTANT k\nVARIABLE v\nCONSTANT k\nVARIABLE v\nVal == v = k\n====\n";
    dir.write("SubDup.tla", sub);
    let (code, out) = check(&dir, &[], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("Multiple declarations or definitions for symbol v."), "{out}");
    assert!(out.contains("Multiple declarations or definitions for symbol k."), "{out}");
    assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
}

#[test]
fn diamond_extends_distinct_origins_warns_once_and_runs() {
    let spec = "---- MODULE Spec ----\nEXTENDS Left, Right\nInit == v = 0\nNext == v' = v\n====\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-diamond", spec, SIMPLE_CFG);
    dir.write("Left.tla", "---- MODULE Left ----\nVARIABLE v\n====\n");
    dir.write("Right.tla", "---- MODULE Right ----\nVARIABLE v\n====\n");
    let (code, out) = check_default(&dir, &[], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("Multiple declarations or definitions for symbol v."), "{out}");
    assert!(out.contains("compile: layout: 1 words"), "{out}");
    assert!(out.contains("2 states generated, 1 distinct states found"), "{out}");
}

#[test]
fn duplicate_variable_runs_actions_across_closure_jit_and_c() {
    let spec = "---- MODULE DeclDuplicateActions ----\nVARIABLE x, y\nVARIABLE x\nInit == x = FALSE /\\ y = TRUE\nA1 == ~x /\\ x' = TRUE /\\ UNCHANGED y\nA2 == x /\\ x' = FALSE /\\ UNCHANGED y\nNext == A1 \\/ A2\nInv == y\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    crate::common::check_backends(
        &crate::common::BACKENDS,
        "DeclDuplicateActions",
        spec,
        cfg,
        &[],
        0,
        "3 states generated, 2 distinct states found",
    );
}

#[test]
fn axiom_self_loop_passes_and_assume_spellings_exit_10() {
    // AXIOM FALSE and AXIOM L == FALSE pass across -tlc and default modes and
    // every backend (ordinary and TLX_PRERUN_REUSE=0, closure, JIT, sync C, paranoid).
    for (tag, decl) in [("axiom-anon", "AXIOM FALSE"), ("axiom-named", "AXIOM L == FALSE")] {
        let dir = temp_dir(tag);
        write_spec(&dir, decl);
        for &(label, args, envs) in &crate::common::BACKENDS_WITH_PARANOID {
            for (mode, run_fn) in [
                ("tlc", check as fn(&Path, &[&str], &[(&str, &str)]) -> (i32, String)),
                ("default", check_default as fn(&Path, &[&str], &[(&str, &str)]) -> (i32, String)),
            ] {
                let (code, out) = run_fn(&dir, args, envs);
                assert_eq!(code, 0, "{tag} [{mode}/{label}]:\n{out}");
                assert!(out.contains("Model checking completed. No error has been found."), "{tag} [{mode}/{label}]:\n{out}");
                assert!(out.contains("2 states generated, 1 distinct states found"), "{tag} [{mode}/{label}]:\n{out}");
            }
        }
        // Ordinary default-mode and -tlc -compile runs (without TLX_PRERUN_REUSE=0).
        for (mode, (code, out)) in
            [("tlc-compile", check(&dir, &["-compile"], &[])), ("default-compile", check_default(&dir, &["-compile"], &[]))]
        {
            assert_eq!(code, 0, "{tag} [{mode}]:\n{out}");
            assert!(out.contains("Model checking completed. No error has been found."), "{tag} [{mode}]:\n{out}");
        }
    }

    // Both ASSUME and ASSUMPTION (named and anonymous) still exit 10.
    for (tag, decl) in [
        ("assume-anon", "ASSUME FALSE"),
        ("assume-named", "ASSUME L == FALSE"),
        ("assumption-anon", "ASSUMPTION FALSE"),
        ("assumption-named", "ASSUMPTION L == FALSE"),
    ] {
        let dir = temp_dir(tag);
        write_spec(&dir, decl);
        for (mode, (code, out)) in [
            ("tlc-interp", check(&dir, &["-interp"], &[])),
            ("tlc-compile", check(&dir, &["-compile"], &[])),
            ("default-interp", check_default(&dir, &["-interp"], &[])),
            ("default-compile", check_default(&dir, &["-compile"], &[])),
        ] {
            assert_eq!(code, 10, "{tag} [{mode}]: expected exit 10\n{out}");
            assert!(out.contains("is false."), "{tag} [{mode}]:\n{out}");
        }
    }

    // Non-constant AXIOM remains a SANY level error (exit 150).
    let dir = temp_dir("axiom-level-err");
    std::fs::write(dir.join("Spec.tla"), "---- MODULE Spec ----\nVARIABLE x\nAXIOM A == x = 0\nInit == x = 0\nNext == x' = x\n====\n")
        .unwrap();
    std::fs::write(dir.join("Spec.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for (mode, (code, out)) in [("tlc", check(&dir, &[], &[])), ("default", check_default(&dir, &[], &[]))] {
        assert_eq!(code, 150, "axiom level error [{mode}]: expected exit 150\n{out}");
        assert!(out.contains("Level error: assumptions must be level 0 (Constant)"), "axiom level error [{mode}]:\n{out}");
    }
}

#[test]
fn axiom_skips_failing_and_effectful_bodies_while_following_assumes_run() {
    // Failing and effectful AXIOMs (unbounded quantifier, div-by-zero, PrintT,
    // JsonSerialize) are skipped with zero effects while named AXIOM labels and
    // ASSUME/PROVE theorems remain intact.
    let dir = temp_dir("axiom-no-effects");
    std::fs::write(
        dir.join("Spec.tla"),
        "---- MODULE Spec ----\n\
         EXTENDS Naturals, TLC, Json\n\
         AXIOM Unbounded == \\A S : S = S\n\
         AXIOM 1 \\div 0 = 0\n\
         AXIOM PrintT(\"NO_AXIOM_PRINT\") /\\ FALSE\n\
         AXIOM JsonSerialize(\"never.json\", <<1>>)\n\
         AXIOM NamedFx == PrintT(\"NO_NAMED_AXIOM_PRINT\") /\\ JsonSerialize(\"never_named.json\", <<2>>)\n\
         AXIOM Lab == p :: TRUE\n\
         THEOREM Thm == ASSUME NEW y PROVE y = y\n\
         VARIABLE x\n\
         Init == Lab!p /\\ x = 0\n\
         Next == x' = x\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(dir.join("Spec.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for (mode, (code, out)) in [
        ("tlc-interp", check(&dir, &["-interp"], &[])),
        ("tlc-compile", check(&dir, &["-compile"], &[("TLX_PRERUN_REUSE", "0")])),
        ("default-compile", check_default(&dir, &["-compile"], &[("TLX_PRERUN_REUSE", "0")])),
    ] {
        assert_eq!(code, 0, "[{mode}]:\n{out}");
        assert!(!out.contains("NO_AXIOM_PRINT"), "[{mode}]:\n{out}");
        assert!(!out.contains("NO_NAMED_AXIOM_PRINT"), "[{mode}]:\n{out}");
        assert!(!dir.join("never.json").exists(), "[{mode}]: anonymous AXIOM wrote file");
        assert!(!dir.join("never_named.json").exists(), "[{mode}]: named AXIOM wrote file");
    }

    // An ignored failing AXIOM followed by a real failing ASSUME exits 10 on the ASSUME.
    let dir_follow = temp_dir("axiom-then-failing-assume");
    write_spec(
        &dir_follow,
        "EXTENDS Naturals, TLC\n\
         AXIOM 1 \\div 0 = 0\n\
         AXIOM PrintT(\"NO_AXIOM_BEFORE_FAIL\") /\\ FALSE\n\
         ASSUME FALSE",
    );
    let (code, out) = check(&dir_follow, &[], &[]);
    assert_eq!(code, 10, "{out}");
    assert!(out.contains("line 5") && out.contains("is false."), "{out}");
    assert!(!out.contains("NO_AXIOM_BEFORE_FAIL"), "{out}");

    // Referencing a named AXIOM from an executable ASSUME still evaluates it.
    let dir_ref = temp_dir("assume-refs-named-axiom");
    write_spec(&dir_ref, "AXIOM Bad == FALSE\nASSUME Bad");
    let (code, out) = check(&dir_ref, &[], &[]);
    assert_eq!(code, 10, "{out}");
    assert!(out.contains("line 3") && out.contains("is false."), "{out}");
}

#[test]
fn diamond_extends_skips_axioms_and_runs_assumes_once_in_order() {
    let dir = temp_dir("axiom-diamond-extends");
    dir.write(
        "Base.tla",
        "---- MODULE Base ----\n\
         EXTENDS TLC\n\
         AXIOM BaseUnb == \\A S : S = S\n\
         AXIOM PrintT(\"NO_BASE_AXIOM\") /\\ FALSE\n\
         ASSUME PrintT(\"ORDER:BASE\") /\\ TRUE\n\
         ====\n",
    );
    dir.write(
        "Left.tla",
        "---- MODULE Left ----\n\
         EXTENDS Base\n\
         ASSUMPTION LeftCheck == PrintT(\"ORDER:LEFT\") /\\ TRUE\n\
         ====\n",
    );
    dir.write(
        "Right.tla",
        "---- MODULE Right ----\n\
         EXTENDS Base\n\
         AXIOM RightAx == PrintT(\"NO_RIGHT_AXIOM\") /\\ FALSE\n\
         ASSUME PrintT(\"ORDER:RIGHT\") /\\ TRUE\n\
         ====\n",
    );
    write_spec(&dir, "EXTENDS Left, Right\nAXIOM FALSE\nASSUME PrintT(\"ORDER:ROOT\") /\\ TRUE");
    for (mode, (code, out)) in [
        ("tlc-interp", check(&dir, &["-interp"], &[])),
        ("tlc-compile", check(&dir, &["-compile"], &[("TLX_PRERUN_REUSE", "0")])),
        ("default-interp", check_default(&dir, &["-interp"], &[])),
        ("default-compile", check_default(&dir, &["-compile"], &[])),
    ] {
        assert_eq!(code, 0, "[{mode}]:\n{out}");
        assert!(!out.contains("NO_BASE_AXIOM"), "[{mode}]:\n{out}");
        assert!(!out.contains("NO_RIGHT_AXIOM"), "[{mode}]:\n{out}");
        let order_lines: Vec<&str> = out.lines().filter(|l| l.contains("ORDER:")).collect();
        assert_eq!(
            order_lines,
            ["\"ORDER:BASE\"", "\"ORDER:LEFT\"", "\"ORDER:RIGHT\"", "\"ORDER:ROOT\""],
            "[{mode}] expected each executable assumption to run once in EXTENDS traversal order:\n{out}"
        );
    }
}

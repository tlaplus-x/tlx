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

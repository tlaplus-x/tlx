//! `TLX_PARANOID` reports a wrong compiled result at once, with a clear
//! message and a failing exit code, also with several workers: wrong
//! results are injected with `TLX_INJECT_MISMATCH`.

use std::path::Path;
use std::time::{Duration, Instant};

const SPEC: &str = r#"---- MODULE Paranoid ----
EXTENDS Naturals
VARIABLES x, y, z
Init == x = 0 /\ y \in 0..2 /\ z = 0
IncX == x' = (x + 1) % 30 /\ UNCHANGED <<y, z>>
IncY == y' = (y + 1) % 30 /\ UNCHANGED <<x, z>>
IncZ == z' \in {(z + 1) % 30, (z + 2) % 30} /\ UNCHANGED <<x, y>>
Next == IncX \/ IncY \/ IncZ
Inv == x + y + z < 100
====
"#;

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// A directory holding the spec (one per test: tests run in parallel).
fn spec_dir(_name: &str) -> tlx_testkit::TempDir {
    tlx_testkit::TempDir::with_spec("paranoid", SPEC, CFG)
}

/// Run `tlx check -compile` on the spec with `env` and `args`: exit code and
/// output (stdout and stderr). Fails if it does not end within a minute.
fn run(dir: &Path, env: &[(&str, &str)], args: &[&str]) -> (i32, String) {
    let mut cmd = tlx_testkit::tlx!();
    cmd.args(["check", "Paranoid.tla", "-config", "Paranoid.cfg", "-compile"]).args(args).dir(dir);
    cmd.command().env_remove("RUST_BACKTRACE");
    let run = cmd.envs(env.iter().copied()).timeout(Duration::from_secs(60)).run();
    (run.code, run.text())
}

const MISMATCH: &str = "TLX_PARANOID: compiled code differs from the interpreter";

#[test]
fn paranoid_passes_correct_code() {
    let dir = spec_dir("ok");
    for workers in ["1", "4"] {
        let (code, out) = run(&dir, &[("TLX_PARANOID", "1")], &["-workers", workers]);
        assert_eq!(code, 0, "{out}");
        assert!(out.contains("27000 distinct states found"), "{out}");
        assert!(!out.contains(MISMATCH), "{out}");
    }
}

/// Without TLX_PARANOID an injected wrong result goes unnoticed (the counts
/// are wrong): the injection works.
#[test]
fn injected_mismatch_changes_counts() {
    let dir = spec_dir("unchecked");
    let (code, out) = run(&dir, &[("TLX_INJECT_MISMATCH", "dup:10")], &[]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("27000 distinct states found"), "{out}");
    let (_, want) = run(&dir, &[], &[]);
    let generated = |o: &str| o.lines().find(|l| l.contains("states generated,")).map(str::to_string);
    assert_ne!(generated(&out), generated(&want), "{out}");
}

#[test]
fn paranoid_reports_wrong_successors() {
    let dir = spec_dir("succ");
    // Early (in a narrow level) and late (in a wide one), with one worker
    // and with several (whose search is level-synchronous).
    for inject in ["drop:0", "drop:20000", "dup:5000", "stale:15000"] {
        for workers in ["1", "4", "8"] {
            let t0 = Instant::now();
            let (code, out) = run(&dir, &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", inject)], &["-workers", workers]);
            let what = format!("{inject}, {workers} workers:\n{out}");
            assert_eq!(code, 101, "{what}");
            assert!(out.contains(&format!("{MISMATCH}: action Inc")), "{what}");
            assert!(out.contains("interpreter (") && out.contains("compiled (") && out.contains("missing in compiled ("), "{what}");
            assert!(!out.contains("Model checking completed"), "{what}");
            assert!(t0.elapsed() < Duration::from_secs(30), "{what}");
        }
    }
}

#[test]
fn paranoid_reports_wrong_init_and_invariant() {
    let dir = spec_dir("init");
    for workers in ["1", "4"] {
        let (code, out) = run(&dir, &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", "init")], &["-workers", workers]);
        assert_eq!(code, 101, "{out}");
        assert!(out.contains(&format!("{MISMATCH}: Init")), "{out}");
        let (code, out) = run(&dir, &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", "inv:5000")], &["-workers", workers]);
        assert_eq!(code, 101, "{out}");
        assert!(out.contains(&format!("{MISMATCH}: invariant Inv on state")), "{out}");
    }
}

#[test]
fn paranoid_reports_wrong_successors_in_simulation() {
    let dir = spec_dir("sim");
    for workers in ["1", "4"] {
        let (code, out) =
            run(&dir, &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", "drop:500")], &["-workers", workers, "-simulate", "-depth", "50"]);
        assert_eq!(code, 101, "{out}");
        assert!(out.contains(&format!("{MISMATCH}: action Inc")), "{out}");
    }
}

/// The IR executor's results are cross-checked as well (no native code).
#[test]
fn paranoid_reports_wrong_ir_successors() {
    let dir = spec_dir("ir");
    let (code, out) = run(&dir, &[("TLX_PARANOID", "1"), ("TLX_NO_NATIVE", "1"), ("TLX_INJECT_MISMATCH", "drop:3000")], &["-workers", "4"]);
    assert_eq!(code, 101, "{out}");
    assert!(out.contains(&format!("{MISMATCH}: action Inc")), "{out}");
}

/// A panic is reported as one clean line: no Rust panic-location header and
/// no "run with RUST_BACKTRACE=1" hint (an internal error is a tlx bug).
#[test]
fn internal_error_message_is_clean() {
    let dir = spec_dir("panicmsg");
    let (code, out) = run(&dir, &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", "drop:0")], &["-workers", "2"]);
    assert_eq!(code, 101, "{out}");
    assert!(out.contains(&format!("tlx: internal error: {MISMATCH}")), "{out}");
    assert!(!out.contains("RUST_BACKTRACE"), "{out}");
    assert!(!out.contains("panicked at"), "{out}");
    assert!(!out.contains("note: run with"), "{out}");
    assert!(!out.contains("Model checking completed"), "{out}");
    // A developer can still ask for the backtrace.
    let (code, out) = run(&dir, &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", "drop:0"), ("RUST_BACKTRACE", "1")], &["-workers", "2"]);
    assert_eq!(code, 101, "{out}");
    assert!(out.contains(&format!("tlx: internal error: {MISMATCH}")), "{out}");
}

/// A tied minimum under VIEW + SYMMETRY: two permutations of the declared
/// (overlapping-union) group map `x = b` to the same least state, so the
/// interpreter and the compiled word-level walk can select different
/// permutation indices. The cross-check compares the selected states, not the
/// indices, and both tiers still report the same counts.
#[test]
fn paranoid_accepts_tied_symmetry_representatives() {
    const TIE: &str = r#"---- MODULE TiedMinimum ----
EXTENDS TLC
CONSTANTS a,b,c
VARIABLE x
Sym == Permutations({a,c}) \cup Permutations({b,c})
V == x
Init == x \in {a,b,c}
Next == UNCHANGED x
====
"#;
    const TIE_CFG: &str = "CONSTANTS a = a b = b c = c\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\n";
    let dir = tlx_testkit::TempDir::with_spec("paranoid-tied-symmetry", TIE, TIE_CFG);
    let run = |args: &[&str], paranoid: bool| {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check("TiedMinimum.tla").cfg("TiedMinimum.cfg").args(["-tlc", "-workers", "1"]).args(args).dir(dir.path());
        if paranoid {
            cmd.env("TLX_PARANOID", "1");
        }
        cmd.run()
    };
    let interp = run(&["-interp"], false);
    assert_eq!(interp.code, 0, "interp:\n{}", interp.text());
    let compiled = run(&["-compile"], true);
    assert_eq!(compiled.code, 0, "paranoid -compile:\n{}", compiled.text());
    assert!(!compiled.text().contains(MISMATCH), "{}", compiled.text());
    assert_eq!(
        tlx_testkit::cli::result_lines(&compiled.text()),
        tlx_testkit::cli::result_lines(&interp.text()),
        "paranoid -compile:\n{}\ninterp:\n{}",
        compiled.text(),
        interp.text()
    );
}

/// After layout misses (a tiny pre-run), in a search resumed in a widened
/// layout.
#[test]
fn paranoid_reports_wrong_successors_after_resume() {
    let dir = spec_dir("resume");
    for workers in ["1", "4"] {
        let env = [("TLX_PARANOID", "1"), ("TLX_PRERUN", "3"), ("TLX_INJECT_MISMATCH", "drop:2000")];
        let (code, out) = run(&dir, &env, &["-workers", workers]);
        assert_eq!(code, 101, "{out}");
        assert!(out.contains("compile: resuming the search"), "{out}");
        assert!(out.contains(&format!("{MISMATCH}: action Inc")), "{out}");
    }
}

const INVALID_WITNESS: &str = "tlx: internal error: TLX_PARANOID: invalid counterexample witness:";

fn run_spec(dir: &Path, spec: &str, cfg: &str, args: &[&str], env: &[(&str, &str)], default_mode: bool) -> (i32, String) {
    let mut cmd = if default_mode { tlx_testkit::tlx_default!() } else { tlx_testkit::tlx!() };
    cmd.args(["check", spec, "-config", cfg]).args(args).dir(dir);
    cmd.command().env_remove("RUST_BACKTRACE");
    let run = cmd.envs(env.iter().copied()).timeout(Duration::from_secs(60)).run();
    (run.code, run.text())
}

#[test]
fn paranoid_witness_validates_safety_and_catches_injected_corruption() {
    const SAFE_TLA: &str = r#"---- MODULE SafeWitnessCli ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
ActionProp == [][x' = x]_x
====
"#;
    const INV_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    const DEADLOCK_CFG: &str = "INIT Init\nNEXT Next\n";
    const APROP_CFG: &str = "INIT Init\nNEXT Next\nPROPERTY ActionProp\n";

    let dir = tlx_testkit::TempDir::with_spec("paranoid-witness-safe", SAFE_TLA, INV_CFG);
    dir.write("Deadlock.cfg", DEADLOCK_CFG);
    dir.write("ActionProp.cfg", APROP_CFG);

    let cases: &[(&str, i32, &[&str])] = &[
        ("SafeWitnessCli.cfg", 12, &[]),
        ("SafeWitnessCli.cfg", 12, &["-simulate", "num=5", "-depth", "10", "-seed", "1"]),
        ("Deadlock.cfg", 11, &[]),
        ("Deadlock.cfg", 11, &["-simulate", "num=5", "-depth", "10", "-seed", "1"]),
        ("ActionProp.cfg", 13, &[]),
    ];

    for &(cfg, expected_code, extra_args) in cases {
        for tier in ["-interp", "-compile"] {
            let mut args = vec![tier];
            args.extend_from_slice(extra_args);
            let (code, out) = run_spec(&dir, "SafeWitnessCli.tla", cfg, &args, &[("TLX_PARANOID", "1")], false);
            assert_eq!(code, expected_code, "{cfg} {tier} {extra_args:?}:\n{out}");
            assert!(!out.contains(INVALID_WITNESS), "{out}");

            let (code, out) =
                run_spec(&dir, "SafeWitnessCli.tla", cfg, &args, &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", "witness")], false);
            assert_eq!(code, 101, "injected {cfg} {tier} {extra_args:?}:\n{out}");
            assert!(out.contains(INVALID_WITNESS), "{out}");
        }
    }
}

#[test]
fn paranoid_witness_validates_liveness_and_catches_injected_corruption() {
    const LIVE_TLA: &str = r#"---- MODULE LiveWitnessCli ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Flip == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = 0)
Next == Flip
Spec == Init /\ [][Next]_x /\ WF_x(Flip)
ReachTwo == <>(x = 2)
====
"#;
    const LIVE_CFG: &str = "SPECIFICATION Spec\nPROPERTY ReachTwo\n";
    let dir = tlx_testkit::TempDir::with_spec("paranoid-witness-live", LIVE_TLA, LIVE_CFG);

    for extra_args in [&[][..], &["-simulate", "num=5", "-depth", "10", "-seed", "1"][..]] {
        for tier in ["-interp", "-compile"] {
            let mut args = vec![tier];
            args.extend_from_slice(extra_args);
            let (code, out) = run_spec(&dir, "LiveWitnessCli.tla", "LiveWitnessCli.cfg", &args, &[("TLX_PARANOID", "1")], false);
            assert_eq!(code, 13, "{tier} {extra_args:?}:\n{out}");
            assert!(!out.contains(INVALID_WITNESS), "{out}");

            let (code, out) = run_spec(
                &dir,
                "LiveWitnessCli.tla",
                "LiveWitnessCli.cfg",
                &args,
                &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", "witness")],
                false,
            );
            assert_eq!(code, 101, "injected {tier} {extra_args:?}:\n{out}");
            assert!(out.contains(INVALID_WITNESS), "{out}");
        }
    }
}

#[test]
fn paranoid_witness_handles_view_symmetry_default_reductions_and_continue() {
    // VIEW + SYMMETRY safety and liveness, plus default-mode automatic symmetry.
    const SYM_TLA: &str = r#"---- MODULE SymWitnessCli ----
EXTENDS Naturals, TLC
CONSTANTS S
VARIABLES x, y
Sym == Permutations(S)
V == y
Init == x \in S /\ y = 0
Next == (y < 2 /\ y' = y + 1 /\ UNCHANGED x) \/ (y = 2 /\ y' = 0 /\ UNCHANGED x)
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Inv == y < 2
NeverThree == <>(y = 3)
====
"#;
    let dir = tlx_testkit::TempDir::with_spec(
        "paranoid-witness-sym",
        SYM_TLA,
        "CONSTANTS S = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n",
    );
    dir.write("SymInv.cfg", "CONSTANTS S = {a, b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\n");
    dir.write("ViewLive.cfg", "CONSTANTS S = {a, b}\nSPECIFICATION Spec\nPROPERTY NeverThree\nVIEW V\n");
    dir.write("SymLive.cfg", "CONSTANTS S = {a, b}\nSPECIFICATION Spec\nPROPERTY NeverThree\nSYMMETRY Sym\n");
    dir.write("DefaultSafe.cfg", "CONSTANTS S = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\n");
    dir.write("DefaultLive.cfg", "CONSTANTS S = {a, b, c}\nSPECIFICATION Spec\nPROPERTY NeverThree\n");

    let cases: &[(&str, i32, bool)] = &[
        ("SymWitnessCli.cfg", 12, false),
        ("SymInv.cfg", 12, false),
        ("ViewLive.cfg", 13, false),
        ("SymLive.cfg", 13, false),
        ("DefaultSafe.cfg", 12, true),
        ("DefaultLive.cfg", 13, true),
    ];
    for &(cfg, want, default_mode) in cases {
        for tier in ["-interp", "-compile"] {
            let (code, out) = run_spec(&dir, "SymWitnessCli.tla", cfg, &[tier], &[("TLX_PARANOID", "1")], default_mode);
            assert_eq!(code, want, "{cfg} {tier} default={default_mode}:\n{out}");
            assert!(!out.contains(INVALID_WITNESS), "{out}");
        }
    }

    // `-continue` with multiple violations: clean pass without injection, exit 101 when injecting on the 2nd violation (`witness:1`).
    const CONT_TLA: &str = r#"---- MODULE ContWitnessCli ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x < 2
Post == TLCGet("stats").generated = 4
====
"#;
    const CONT_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    let cont_dir = tlx_testkit::TempDir::with_spec("paranoid-witness-cont", CONT_TLA, CONT_CFG);
    for tier in ["-interp", "-compile"] {
        let (code, out) =
            run_spec(&cont_dir, "ContWitnessCli.tla", "ContWitnessCli.cfg", &[tier, "-continue"], &[("TLX_PARANOID", "1")], false);
        assert_eq!(code, 12, "continue {tier}:\n{out}");
        assert!(!out.contains(INVALID_WITNESS), "{out}");

        let (code, out) = run_spec(
            &cont_dir,
            "ContWitnessCli.tla",
            "ContWitnessCli.cfg",
            &[tier, "-continue"],
            &[("TLX_PARANOID", "1"), ("TLX_INJECT_MISMATCH", "witness:1")],
            false,
        );
        assert_eq!(code, 101, "continue injected {tier}:\n{out}");
        assert!(out.contains(INVALID_WITNESS), "{out}");
    }

    // Verify POSTCONDITION observes identical `generated` counts with and without TLX_PARANOID=1 (CODE-12).
    const DEAD_POST_TLA: &str = r#"---- MODULE DeadPostCli ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Post == TLCGet("stats").generated = 3
====
"#;
    const DEAD_POST_CFG: &str = "INIT Init\nNEXT Next\nPOSTCONDITION Post\n";
    let dead_dir = tlx_testkit::TempDir::with_spec("paranoid-witness-post", DEAD_POST_TLA, DEAD_POST_CFG);
    for tier in ["-interp", "-compile"] {
        let (code_off, out_off) = run_spec(&dead_dir, "DeadPostCli.tla", "DeadPostCli.cfg", &[tier], &[], false);
        let (code_on, out_on) = run_spec(&dead_dir, "DeadPostCli.tla", "DeadPostCli.cfg", &[tier], &[("TLX_PARANOID", "1")], false);
        assert_eq!(code_off, 11, "off {tier}:\n{out_off}");
        assert_eq!(code_on, 11, "on {tier}:\n{out_on}");
        assert!(!out_on.contains("Postcondition"), "POSTCONDITION must pass under TLX_PARANOID=1:\n{out_on}");
    }
}

#[test]
fn seqfilter_quant_order_and_interval_bounds_match_across_modes() {
    let modes: &[(&str, &[&str], &[(&str, &str)], bool)] = &[
        ("default", &[], &[], true),
        ("interp", &["-interp"], &[], false),
        ("compile", &["-compile"], &[], false),
        ("tlc-interp", &["-tlc", "-interp", "-workers", "1"], &[], false),
        ("tlc-compile", &["-tlc", "-compile", "-workers", "1"], &[], false),
        ("paranoid-interp", &["-interp"], &[("TLX_PARANOID", "1")], false),
        ("paranoid-compile", &["-compile"], &[("TLX_PARANOID", "1")], false),
    ];

    let err_cases: &[(&str, &str, &str)] = &[
        (
            "SeqFilterQuantOrder",
            r#"EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {s \in [1..2 -> {1, 2}] :
    \E i, j \in 1..Len(s) :
        IF i = 1 /\ j = 2 THEN TRUE
        ELSE IF i = 2 /\ j = 1 THEN s[1] = "boom"
        ELSE FALSE}
Next == UNCHANGED x
"#,
            "boom",
        ),
        (
            "SeqFilterForallOrder",
            r#"EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {s \in [1..2 -> {1, 2}] :
    \A i, j \in 1..Len(s) :
        IF i = 1 /\ j = 2 THEN FALSE
        ELSE IF i = 2 /\ j = 1 THEN s[1] = "boom"
        ELSE TRUE}
Next == UNCHANGED x
"#,
            "boom",
        ),
        (
            "SeqFilterZeroBased",
            r#"EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {s \in [1..2 -> {1, 2}] :
    \E i, j \in 0..(Len(s) - 1) :
        IF i = 0 /\ j = 1 THEN TRUE
        ELSE IF i = 1 /\ j = 0 THEN s[1] = "boom"
        ELSE FALSE}
Next == UNCHANGED x
"#,
            "boom",
        ),
        (
            "SeqFilterThreeBinders",
            r#"EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {s \in [1..2 -> {1, 2}] :
    \E i \in 1..Len(s), j \in {1, 2}, k \in 0..1 :
        IF i = 1 /\ j = 1 /\ k = 1 THEN TRUE
        ELSE IF i = 2 /\ j = 1 /\ k = 0 THEN s[1] = "boom"
        ELSE FALSE}
Next == UNCHANGED x
"#,
            "boom",
        ),
        (
            "SeqFilterIntervalOverflow",
            r#"EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {s \in [1..2 -> {1, 2}] :
    \E i \in (-1500000000..1500000000) : i = -1500000000 \/ s[1] = 1}
Next == UNCHANGED x
"#,
            "Size of interval value exceeds the maximum representable size (32bits)",
        ),
        (
            "SeqFilterEmptyThenOverflow",
            r#"EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {s \in [1..2 -> {1, 2}] :
    \E i \in {}, j \in (-1500000000..1500000000) : s[1] = 1}
Next == UNCHANGED x
"#,
            "Size of interval value exceeds the maximum representable size (32bits)",
        ),
    ];

    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for &(name, body, needle) in err_cases {
        let src = tlx_testkit::module(name, body);
        let dir = tlx_testkit::TempDir::with_spec(name, &src, cfg);
        let tla = format!("{name}.tla");
        let cfg_name = format!("{name}.cfg");
        for &(label, args, env, default_mode) in modes {
            let (code, out) = run_spec(&dir, &tla, &cfg_name, args, env, default_mode);
            assert_ne!(code, 0, "{name} {label} must fail:\n{out}");
            assert_ne!(code, 101, "{name} {label} must not panic:\n{out}");
            assert!(out.contains(needle), "{name} {label} missing {needle:?}:\n{out}");
        }
    }

    // Nested separate quantifiers genuinely iterate inner `j` fastest per outer `i`,
    // so `(i=1, j=2)` precedes `(i=2, j=1)` and must succeed cleanly across all modes.
    let nested_body = r#"EXTENDS Integers, Sequences
VARIABLE x
Init == x \in {s \in [1..2 -> {1, 2}] :
    \E i \in 1..Len(s) : (\E j \in 1..Len(s) :
        IF i = 1 /\ j = 2 THEN TRUE
        ELSE IF i = 2 /\ j = 1 THEN s[1] = "boom"
        ELSE FALSE)}
Next == UNCHANGED x
"#;
    let nested_src = tlx_testkit::module("SeqFilterNestedOrder", nested_body);
    let nested_dir = tlx_testkit::TempDir::with_spec("SeqFilterNestedOrder", &nested_src, cfg);
    for &(label, args, env, default_mode) in modes {
        let (code, out) = run_spec(&nested_dir, "SeqFilterNestedOrder.tla", "SeqFilterNestedOrder.cfg", args, env, default_mode);
        assert_eq!(code, 0, "SeqFilterNestedOrder {label}:\n{out}");
        assert!(out.contains("4 distinct states found"), "SeqFilterNestedOrder {label}:\n{out}");
        assert!(!out.contains(MISMATCH), "SeqFilterNestedOrder {label}:\n{out}");
    }
}

#[test]
fn paranoid_agrees_with_normal_mode_on_subset_assign_and_unused_leading_binder() {
    // 1. Constrained powerset assignment (`try_assign_constrained_subsets`).
    let subset_tla = r#"---- MODULE ParanoidSubsetAssign ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = {}
Next == x' \in SUBSET (1..8) /\ 1 \in x' /\ Cardinality(x') = 1
====
"#;
    let subset_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let subset_dir = tlx_testkit::TempDir::with_spec("paranoid-subset-assign", subset_tla, subset_cfg);
    for &(label, args, env, default_mode) in &[
        ("default", &[][..], &[][..], true),
        ("interp", &["-interp"][..], &[][..], false),
        ("compile", &["-compile"][..], &[][..], false),
        ("paranoid-interp", &["-interp"][..], &[("TLX_PARANOID", "1")][..], true),
        ("paranoid-compile", &["-compile"][..], &[("TLX_PARANOID", "1")][..], true),
    ] {
        let (code, out) = run_spec(&subset_dir, "ParanoidSubsetAssign.tla", "ParanoidSubsetAssign.cfg", args, env, default_mode);
        assert_eq!(code, 0, "subset assign {label}:\n{out}");
        assert!(out.contains("2 distinct states found"), "subset assign {label}:\n{out}");
        assert!(!out.contains(MISMATCH), "subset assign {label}:\n{out}");
    }

    // 2. Guarded unused leading binder (`Enumerator::exists` & `Lowerer::narrow_exists`).
    let elide_tla = r#"---- MODULE ParanoidUnusedBinder ----
EXTENDS Integers, FiniteSets
CONSTANT Proc, Msg
VARIABLES pc, bcastMsg, rcvdMsg
Init == pc = "RUN" /\ bcastMsg = {1, 3, 5} /\ rcvdMsg = {}
Receive ==
  pc # "STOP"
  /\ \E sndr \in Proc, msg \in Msg :
    /\ msg \in bcastMsg
    /\ msg \notin rcvdMsg
    /\ rcvdMsg' = rcvdMsg \cup {msg}
    /\ bcastMsg' = bcastMsg
    /\ pc' = pc
Next == Receive
====
"#;
    let elide_cfg = "CONSTANT Proc = {1, 2, 3, 4}\nCONSTANT Msg = {1, 2, 3, 4, 5, 6}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let elide_dir = tlx_testkit::TempDir::with_spec("paranoid-unused-binder", elide_tla, elide_cfg);

    let (c_norm, out_norm) = run_spec(&elide_dir, "ParanoidUnusedBinder.tla", "ParanoidUnusedBinder.cfg", &["-interp"], &[], true);
    assert_eq!(c_norm, 0, "normal default interp:\n{out_norm}");
    assert!(out_norm.contains("8 distinct states found"), "normal default interp:\n{out_norm}");
    assert!(out_norm.contains("13 states generated,"), "normal default mode elides sndr (1 + 12 = 13 generated):\n{out_norm}");

    for &(label, args, env, default_mode) in &[
        ("default-compile", &["-compile"][..], &[][..], true),
        ("paranoid-interp", &["-interp"][..], &[("TLX_PARANOID", "1")][..], true),
        ("paranoid-compile", &["-compile"][..], &[("TLX_PARANOID", "1")][..], true),
        ("paranoid-compile-ir", &["-compile"][..], &[("TLX_PARANOID", "1"), ("TLX_NO_NATIVE", "1")][..], true),
    ] {
        let (code, out) = run_spec(&elide_dir, "ParanoidUnusedBinder.tla", "ParanoidUnusedBinder.cfg", args, env, default_mode);
        assert_eq!(code, 0, "unused binder {label}:\n{out}");
        assert!(out.contains("8 distinct states found"), "unused binder {label}:\n{out}");
        assert!(!out.contains(MISMATCH), "unused binder {label}:\n{out}");
        if label.starts_with("paranoid-") {
            assert!(out.contains("49 states generated,"), "paranoid mode must not elide sndr (1 + 4*12 = 49 generated):\n{out}");
        }
    }
}

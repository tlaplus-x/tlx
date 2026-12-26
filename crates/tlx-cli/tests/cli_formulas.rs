//! Command-line formula options: `-inv`, `-invlevel`, and `-postCondition`
//! across the interpreter, compiled tier (`TLX_PARANOID=1`), simulation,
//! `-optimize`, automatic symmetry, and checkpoint recovery.

use std::time::Duration;

use tlx_testkit::cli::TIERS;
use tlx_testkit::TempDir;

const BASE_SPEC: &str = "\
---- MODULE Base ----
VARIABLE x
Init == x = 0
Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2)
OkInv == x \\in {0, 1, 2}
BadInv == x /= 2
FirstBad == x /= 1
ConstFalse == FALSE
ActInv == x' = x
TempInv == [](x = 0)
ArgInv(a) == a = 0
====
";

const BASE_CFG: &str = "INIT Init\nNEXT Next\n";

fn run_tlx(dir: &TempDir, spec: &str, args: &[&str], env: &[(&str, &str)]) -> tlx_testkit::cli::Run {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.args(["check", spec, "-tlc", "-workers", "1"]).args(args).dir(dir);
    cmd.envs(env.iter().copied());
    cmd.timeout(Duration::from_secs(60)).run()
}

fn run_all_tiers(dir: &TempDir, spec: &str, args: &[&str]) -> Vec<(&'static str, tlx_testkit::cli::Run)> {
    TIERS
        .iter()
        .copied()
        .map(|(name, tier_args, tier_env)| {
            let mut full_args: Vec<&str> = Vec::new();
            full_args.extend_from_slice(tier_args);
            full_args.extend_from_slice(args);
            let mut full_env: Vec<(&str, &str)> = vec![("TLX_PARANOID", "1")];
            full_env.extend_from_slice(tier_env);
            (name, run_tlx(dir, spec, &full_args, &full_env))
        })
        .collect()
}

#[test]
fn inv_existing_operator_vs_expressions_and_order() {
    let dir = TempDir::with_spec("cli-inv-basic", BASE_SPEC, BASE_CFG);
    dir.write(
        "Helper.tla",
        "\
---- MODULE Helper ----
EXTENDS Naturals
LtTwo(v) == v < 2
====
",
    );

    // Existing 0-ary operator: reports its exact name.
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-deadlock", "-inv", "BadInv"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant BadInv is violated."), "{tier}: {}", out.text());
        assert!(out.text().contains("The depth of the complete state graph search is 3."), "{tier}: {}", out.text());
    }

    // Arbitrary state expression: reports deterministic synthetic name.
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-deadlock", "-inv", "x /= 2"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__1 is violated."), "{tier}: {}", out.text());
        assert!(out.text().contains("The depth of the complete state graph search is 3."), "{tier}: {}", out.text());
    }

    // LET + INSTANCE loading an external module not extended by the root module.
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-deadlock", "-inv", "LET H == INSTANCE Helper IN H!LtTwo(x)"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__1 is violated."), "{tier}: {}", out.text());
    }

    // Multi-line junction-list expression.
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-deadlock", "-inv", "/\\ x \\in {0, 1, 2}\n/\\ x /= 2"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__1 is violated."), "{tier}: {}", out.text());
    }

    // Multiple -inv flags evaluated in CLI order after .cfg invariants.
    dir.write("Order.cfg", "INIT Init\nNEXT Next\nINVARIANT OkInv\n");
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-config", "Order.cfg", "-deadlock", "-inv", "x /= 1", "-inv", "FirstBad"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__1 is violated."), "{tier}: {}", out.text());
    }
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-config", "Order.cfg", "-deadlock", "-inv", "FirstBad", "-inv", "x /= 1"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant FirstBad is violated."), "{tier}: {}", out.text());
    }

    // Works under -simulate too.
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-deadlock", "-simulate", "num=5", "-seed", "1", "-inv", "x /= 2"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__1 is violated."), "{tier}: {}", out.text());
    }
}

#[test]
fn inv_validation_errors_match_cfg_invariants() {
    let dir = TempDir::with_spec("cli-inv-errors", BASE_SPEC, BASE_CFG);

    // Action-level and temporal-level -inv rejected with exit 76.
    for expr in ["x' = x", "ActInv", "[](x = 0)", "TempInv"] {
        let out = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-inv", expr], &[]);
        assert_eq!(out.code, 76, "expr={expr}: {}", out.text());
        assert!(out.text().contains("is not a state predicate"), "expr={expr}: {}", out.text());
    }

    // Non-0-ary existing operator rejected with exit 151.
    let out = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-inv", "ArgInv"], &[]);
    assert_eq!(out.code, 151, "{}", out.text());
    assert!(out.text().contains("requires arguments"), "{}", out.text());

    // Constant FALSE -inv rejected at startup as a constant value (exit 151).
    for expr in ["ConstFalse", "FALSE", "1 = 2"] {
        let out = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-inv", expr], &[]);
        assert_eq!(out.code, 151, "expr={expr}: {}", out.text());
        assert!(out.text().contains("is equal to FALSE."), "expr={expr}: {}", out.text());
    }

    // Real and oversized integer literals inside -inv rejected at startup.
    let real = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-inv", "x = 1.5"], &[]);
    assert_eq!(real.code, 151, "{}", real.text());
    assert!(real.text().contains("real numbers"), "{}", real.text());

    let big = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-inv", "x = 9999999999999999"], &[]);
    assert_eq!(big.code, 255, "{}", big.text());
    assert!(big.text().contains("number this big"), "{}", big.text());

    // Syntax error and multi-unit injection rejected with exit 150.
    for bad in ["x = ", "UnknownId = 0", "x = 0\nInjected == 1"] {
        let out = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-inv", bad], &[]);
        assert_eq!(out.code, 150, "bad={bad}: {}", out.text());
    }

    // Blank -inv value or missing value rejected with exit 2.
    for args in [vec!["-inv"], vec!["-inv", ""], vec!["-inv", "   "]] {
        let out = run_tlx(&dir, "Base.tla", &args, &[]);
        assert_eq!(out.code, 2, "args={args:?}: {}", out.text());
    }
}

#[test]
fn inv_accepts_boolean_variable_and_constant_expressions() {
    let dir = TempDir::with_spec(
        "cli-inv-var-const",
        "\
---- MODULE VarConst ----
CONSTANT Flag
VARIABLE b
Init == b = TRUE
Next == b' = ~b
====
",
        "CONSTANT Flag = TRUE\nINIT Init\nNEXT Next\n",
    );
    // Boolean state variable `b` is wrapped as an expression and catches b = FALSE.
    for (tier, out) in run_all_tiers(&dir, "VarConst.tla", &["-deadlock", "-inv", "b"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__1 is violated."), "{tier}: {}", out.text());
    }
    // Boolean constant `Flag = TRUE` passes.
    for (tier, out) in run_all_tiers(&dir, "VarConst.tla", &["-deadlock", "-inv", "Flag"]) {
        assert_eq!(out.code, 0, "{tier}: {}", out.text());
    }
}

#[test]
fn inv_and_invlevel_preserve_user_string_intern_order() {
    let dir = TempDir::with_spec(
        "cli-intern-order",
        "\
---- MODULE InternOrder ----
VARIABLE picked
\\* String literals appear in a specific order; synthetic identifiers (_T, _N,
\\* __DebuggerExpr__1) and newly loaded TLC/Naturals tokens (level)
\\* must not be interned before the user's string literals.
Init == picked = CHOOSE s \\in {\"zzz\", \"_T\", \"_N\", \"__DebuggerExpr__1\", \"level\", \"aaa\"} : TRUE
Next == picked' = picked
====
",
        "INIT Init\nNEXT Next\n",
    );
    let baseline = run_tlx(&dir, "InternOrder.tla", &["-interp", "-deadlock", "-inv", "FALSE"], &[]);
    assert_eq!(baseline.code, 151);

    // Dump the single state with no CLI flags, with -inv, and with -invlevel:
    // the chosen string must be identical in all three runs.
    let dump_plain = dir.join("plain.dump");
    let dump_inv = dir.join("inv.dump");
    let dump_lvl = dir.join("lvl.dump");
    for (dump, extra) in
        [(&dump_plain, vec![]), (&dump_inv, vec!["-inv", "LET _T == 1 IN picked = picked"]), (&dump_lvl, vec!["-invlevel", "5"])]
    {
        let mut args = vec!["-interp", "-deadlock", "-dump", dump.to_str().unwrap()];
        args.extend(extra);
        let out = run_tlx(&dir, "InternOrder.tla", &args, &[]);
        assert_eq!(out.code, 0, "{}", out.text());
    }
    let plain = std::fs::read_to_string(&dump_plain).unwrap();
    let with_inv = std::fs::read_to_string(&dump_inv).unwrap();
    let with_lvl = std::fs::read_to_string(&dump_lvl).unwrap();
    assert_eq!(with_inv, plain, "string intern order perturbed by -inv");
    assert_eq!(with_lvl, plain, "string intern order perturbed by -invlevel");
    assert!(plain.contains("picked = \"zzz\""), "expected first literal \"zzz\", got:\n{plain}");
}

#[test]
fn invlevel_stops_at_exact_bfs_depth_without_tlc_or_naturals() {
    // Spec extends neither TLC nor Naturals, and even defines _T and _N to test
    // collision-free fresh local names.
    let dir = TempDir::with_spec(
        "cli-invlevel",
        "\
---- MODULE NoExt ----
VARIABLE x
_T == 1
_N == 2
Init == x = 0
Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 2) \\/ (x = 2 /\\ x' = 3)
====
",
        "INIT Init\nNEXT Next\n",
    );

    // -invlevel 2 stops at BFS level 2 (depth 2, 2 distinct states).
    for (tier, out) in run_all_tiers(&dir, "NoExt.tla", &["-deadlock", "-invlevel", "2"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__1 is violated."), "{tier}: {}", out.text());
        assert!(out.text().contains("The depth of the complete state graph search is 2."), "{tier}: {}", out.text());
        assert!(out.text().contains("2 states generated, 2 distinct states found"), "{tier}: {}", out.text());
    }

    // -invlevel 1 fails on the initial state (level 1 is not < 1).
    for (tier, out) in run_all_tiers(&dir, "NoExt.tla", &["-deadlock", "-invlevel", "1"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("is violated by the initial state:"), "{tier}: {}", out.text());
    }

    // -invlevel 5 succeeds (max depth is 4 < 5).
    for (tier, out) in run_all_tiers(&dir, "NoExt.tla", &["-deadlock", "-invlevel", "5"]) {
        assert_eq!(out.code, 0, "{tier}: {}", out.text());
        assert!(out.text().contains("4 states generated, 4 distinct states found"), "{tier}: {}", out.text());
    }

    // Repeatable -invlevel: tighter bound triggers.
    for (tier, out) in run_all_tiers(&dir, "NoExt.tla", &["-deadlock", "-invlevel", "10", "-invlevel", "3"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__2 is violated."), "{tier}: {}", out.text());
        assert!(out.text().contains("The depth of the complete state graph search is 3."), "{tier}: {}", out.text());
    }

    // Simulation respects -invlevel.
    for (tier, out) in run_all_tiers(&dir, "NoExt.tla", &["-deadlock", "-simulate", "num=5", "-seed", "1", "-invlevel", "2"]) {
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(out.text().contains("Error: Invariant __DebuggerExpr__1 is violated."), "{tier}: {}", out.text());
    }

    // Invalid -invlevel values exit with 2.
    for args in [vec!["-invlevel"], vec!["-invlevel", "abc"], vec!["-invlevel", "999999999999"]] {
        let out = run_tlx(&dir, "NoExt.tla", &args, &[]);
        assert_eq!(out.code, 2, "args={args:?}: {}", out.text());
    }
}

#[test]
fn postcondition_passes_fails_and_validates() {
    let dir = TempDir::with_spec("cli-postcond", BASE_SPEC, BASE_CFG);
    let extra_dir = dir.join("mods");
    std::fs::create_dir_all(&extra_dir).unwrap();
    std::fs::write(
        extra_dir.join("PostMod.tla"),
        "\
---- MODULE PostMod ----
EXTENDS TLC
PostOk == TLCGet(\"stats\").distinct = 3
PostFail == TLCGet(\"stats\").distinct = 99
PostConst == FALSE
PostArg(n) == TLCGet(\"stats\").distinct = n
LOCAL LocalOk == TLCGet(\"stats\").distinct = 3
LOCAL OkInv == FALSE
====
",
    )
    .unwrap();
    let inc = extra_dir.to_str().unwrap();

    // Passing -postCondition (and lowercase -postcondition alias, and LOCAL op) across all tiers.
    // Also verify PostMod's `LOCAL OkInv == FALSE` does not shadow root's `OkInv`.
    for flag in ["-postCondition", "-postcondition"] {
        for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-deadlock", "-I", inc, "-inv", "OkInv", flag, "PostMod!PostOk"]) {
            assert_eq!(out.code, 0, "{flag} {tier}: {}", out.text());
        }
    }
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-deadlock", "-I", inc, "-postCondition", "PostMod!LocalOk"]) {
        assert_eq!(out.code, 0, "{tier}: {}", out.text());
    }

    // Failing -postCondition prints TLC's exact location label and exits 10.
    for (tier, out) in run_all_tiers(&dir, "Base.tla", &["-deadlock", "-I", inc, "-postCondition", "PostMod!PostFail"]) {
        assert_eq!(out.code, 10, "{tier}: {}", out.text());
        assert!(
            out.text().contains("Error: Postcondition PostFail at line 4, col 13 to line 4, col 41 of module PostMod is false."),
            "{tier}: {}",
            out.text()
        );
    }

    // Repeatable -postCondition: first passes, second fails.
    let out = run_tlx(
        &dir,
        "Base.tla",
        &["-interp", "-deadlock", "-I", inc, "-postCondition", "PostMod!PostOk", "-postCondition", "PostMod!PostFail"],
        &[],
    );
    assert_eq!(out.code, 10, "{}", out.text());
    assert!(out.text().contains("Postcondition PostFail at line 4"), "{}", out.text());

    // Constant postcondition rejected.
    let out = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-I", inc, "-postCondition", "PostMod!PostConst"], &[]);
    assert_eq!(out.code, 10, "{}", out.text());
    assert!(out.text().contains("The post condition PostConst cannot be a constant."), "{}", out.text());

    // Non-0-ary and missing operator fail as configuration errors (151).
    let out = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-I", inc, "-postCondition", "PostMod!PostArg"], &[]);
    assert_eq!(out.code, 151, "{}", out.text());
    assert!(out.text().contains("requires arguments"), "{}", out.text());

    let out = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-I", inc, "-postCondition", "PostMod!NoSuchOp"], &[]);
    assert_eq!(out.code, 151, "{}", out.text());
    assert!(out.text().contains("is not defined"), "{}", out.text());

    // Self-import RootMod!Oper fails with circular dependency setup error (exit 150).
    let out = run_tlx(&dir, "Base.tla", &["-interp", "-deadlock", "-postCondition", "Base!OkInv"], &[]);
    assert_eq!(out.code, 150, "{}", out.text());
    assert!(out.text().contains("Circular dependency among .tla files"), "{}", out.text());

    // Invalid Mod!Oper CLI syntax fails with exit 2.
    for args in [
        vec!["-postCondition"],
        vec!["-postCondition", "PostMod"],
        vec!["-postCondition", "!PostOk"],
        vec!["-postCondition", "PostMod!"],
        vec!["-postCondition", "A!B!C"],
        vec!["-postCondition", "PostMod.tla!PostOk"],
        vec!["-postCondition", "PostMod!Post.Ok"],
    ] {
        let out = run_tlx(&dir, "Base.tla", &args, &[]);
        assert_eq!(out.code, 2, "args={args:?}: {}", out.text());
    }
}

#[test]
fn cli_invariants_are_observed_by_optimize_and_autosym() {
    // 1. -optimize unobserved-state-projection: `dead` is unobserved by .cfg,
    // so -optimize erases it unless -inv references `dead`.
    let opt_dir = TempDir::with_spec(
        "cli-inv-optimize",
        "\
---- MODULE OptDead ----
EXTENDS Naturals
VARIABLES x, dead
Init == x = 0 /\\ dead = 0
Next == x < 3 /\\ x' = x + 1 /\\ dead' = x
Ok == x \\in 0..3
====
",
        "INIT Init\nNEXT Next\nINVARIANT Ok\nCHECK_DEADLOCK FALSE\n",
    );

    // -inv observing only `x`: unobserved-state-projection still applies.
    let reduced = tlx_testkit::tlx_default!()
        .args(["check", "OptDead.tla", "-optimize", "-proofdir", "proofs", "-inv", "x <= 3"])
        .dir(&opt_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(reduced.code, 0, "{}", reduced.text());
    assert!(reduced.text().contains("Optimizations: unobserved-state-projection"), "{}", reduced.text());

    // -inv observing `dead`: must NOT erase `dead` and must catch the violation!
    for (tier, tier_args, tier_env) in TIERS.iter().copied() {
        let out = tlx_testkit::tlx_default!()
            .args(["check", "OptDead.tla", "-optimize", "-proofdir", "proofs", "-inv", "dead < 2"])
            .args(tier_args)
            .envs(tier_env.iter().copied())
            .dir(&opt_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(out.code, 12, "{tier}: {}", out.text());
        assert!(!out.text().contains("Optimizations: unobserved-state-projection"), "{tier}: {}", out.text());
    }

    // 2. autosym (default mode): symmetric -inv keeps automatic symmetry;
    // symmetry-breaking -inv disables symmetry and catches the violation.
    let sym_dir = TempDir::with_spec(
        "cli-inv-autosym",
        "\
---- MODULE SymCli ----
CONSTANTS Procs, Special
VARIABLE cur
Init == cur \\in Procs
Next == cur' \\in Procs
TypeOK == cur \\in Procs
====
",
        "CONSTANT Procs = {p1, p2, p3}\nCONSTANT Special = p2\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n",
    );

    let sym_ok = tlx_testkit::tlx_default!()
        .args(["check", "SymCli.tla", "-deadlock", "-proofdir", "proofs", "-inv", "cur \\in Procs"])
        .dir(&sym_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(sym_ok.code, 0, "{}", sym_ok.text());
    assert!(sym_ok.text().contains("Optimizations: symmetry"), "{}", sym_ok.text());

    // Breaking symmetry with `-inv "cur /= Special"` must not collapse orbits past p2.
    for (tier, tier_args, tier_env) in TIERS.iter().copied() {
        let sym_bad = tlx_testkit::tlx_default!()
            .args(["check", "SymCli.tla", "-deadlock", "-proofdir", "proofs", "-inv", "cur /= Special"])
            .args(tier_args)
            .envs(tier_env.iter().copied())
            .dir(&sym_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(sym_bad.code, 12, "{tier}: {}", sym_bad.text());
        assert!(sym_bad.text().contains("cur = p2"), "{tier}: {}", sym_bad.text());
    }
}

#[cfg(unix)]
#[test]
fn recover_rejects_mismatched_cli_invariants_and_postconditions() {
    let dir = TempDir::with_spec(
        "cli-recover-id",
        "\
---- MODULE Rec ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\\ x' = x + 1
====
",
        "INIT Init\nNEXT Next\n",
    );
    dir.write(
        "PostRec.tla",
        "\
---- MODULE PostRec ----
EXTENDS Naturals, TLC
P1 == TLCGet(\"stats\").distinct = 5
P2 == TLCGet(\"stats\").distinct >= 1
====
",
    );
    let meta = dir.join("meta");

    // Take a checkpoint and abort after 1 checkpoint.
    let ck = tlx_testkit::tlx_default!()
        .args([
            "check",
            "Rec.tla",
            "-interp",
            "-tlc",
            "-deadlock",
            "-metadir",
            meta.to_str().unwrap(),
            "-checkpoint",
            "1",
            "-inv",
            "x <= 4",
            "-postCondition",
            "PostRec!P1",
        ])
        .envs([("TLX_CHECKPOINT_STATES", "1"), ("TLX_CHECKPOINT_ABORT", "1")])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(ck.code, 134, "expected checkpoint abort: {}", ck.text());
    assert!(meta.join("checkpoint/MANIFEST").is_file(), "{}", ck.text());

    // Recovering with a different -inv must be refused (exit 255).
    let bad_inv = tlx_testkit::tlx_default!()
        .args([
            "check",
            "Rec.tla",
            "-interp",
            "-tlc",
            "-deadlock",
            "-recover",
            meta.to_str().unwrap(),
            "-inv",
            "x <= 5",
            "-postCondition",
            "PostRec!P1",
        ])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(bad_inv.code, 255, "{}", bad_inv.text());
    assert!(bad_inv.text().contains("command-line invariants"), "{}", bad_inv.text());

    // Recovering with a different -postCondition must be refused (exit 255).
    let bad_post = tlx_testkit::tlx_default!()
        .args([
            "check",
            "Rec.tla",
            "-interp",
            "-tlc",
            "-deadlock",
            "-recover",
            meta.to_str().unwrap(),
            "-inv",
            "x <= 4",
            "-postCondition",
            "PostRec!P2",
        ])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(bad_post.code, 255, "{}", bad_post.text());
    assert!(bad_post.text().contains("command-line postconditions"), "{}", bad_post.text());

    // Recovering with matching CLI flags succeeds.
    let ok = tlx_testkit::tlx_default!()
        .args([
            "check",
            "Rec.tla",
            "-interp",
            "-tlc",
            "-deadlock",
            "-recover",
            meta.to_str().unwrap(),
            "-inv",
            "x <= 4",
            "-postCondition",
            "PostRec!P1",
        ])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(ok.code, 0, "{}", ok.text());
}

//! Deterministic evaluation-step fuel bounds for startup action splitting,
//! static analysis (`autosym`, `const_oracle`), and compile-time constant
//! folding / layout speculation across `-tlc`, default `-interp`/`-compile`,
//! and `TLX_PARANOID=1`.

use std::path::Path;
use std::time::Duration;

use tlx_testkit::cli::Run;

const POW_DEF: &str = "\
RECURSIVE Pow(_)
Pow(S) == IF S = {} THEN {{}}
          ELSE LET e == CHOOSE y \\in S : TRUE
                   P == Pow(S \\ {e})
               IN P \\cup {T \\cup {e} : T \\in P}
";

const MODES: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("tlc-interp", &["-tlc", "-interp"], &[]),
    ("tlc-compile", &["-tlc", "-compile"], &[]),
    ("default-interp", &["-interp"], &[]),
    ("default-compile", &["-compile"], &[]),
    ("paranoid-compile", &["-compile"], &[("TLX_PARANOID", "1")]),
];

fn run_check(dir: &Path, extra_args: &[&str], args: &[&str], envs: &[(&str, &str)]) -> Run {
    let mut cmd = tlx_testkit::tlx_default!();
    cmd.check("M.tla").args(extra_args).args(args).envs(envs.iter().copied()).dir(dir).timeout(Duration::from_secs(15));
    cmd.run()
}

fn assert_all_modes(label: &str, tla: &str, cfg: &str, extra_args: &[&str], expected_code: i32, required_substrs: &[&str]) {
    let dir = tlx_testkit::TempDir::with_spec(&format!("fuel-{label}"), tla, cfg);
    for &(mode, args, envs) in MODES {
        let out = run_check(&dir, extra_args, args, envs);
        assert_eq!(out.code, expected_code, "{label} ({mode}): unexpected exit code\n{}", out.text());
        for &sub in required_substrs {
            assert!(out.text().contains(sub), "{label} ({mode}): missing {sub:?}\n{}", out.text());
        }
        assert!(!out.text().contains("step budget exhausted"), "{label} ({mode}): internal fuel error leaked to output\n{}", out.text());
    }
}

fn spec_init_next(extra: &str, init: &str, next: &str) -> (String, &'static str) {
    let tla = format!(
        "\
---- MODULE M ----
EXTENDS Integers, FiniteSets
VARIABLE x
{POW_DEF}
{extra}
Init == {init}
Next == {next}
====
"
    );
    (tla, "INIT Init\nNEXT Next\n")
}

/// All 8 matrix rows: expensive unreached closed expressions in `Next` must
/// never hang startup action splitting or compile-time constant folding.
#[test]
fn unreached_expensive_constant_expressions_complete_quickly() {
    let cases: &[(&str, &str, &str, i32, &[&str])] = &[
        ("row1_empty_init", r"x \in {}", r"\E p \in Pow(1..22) : x' = Cardinality(p)", 0, &["0 distinct states found"]),
        ("row2_failing_init", r"x = CHOOSE y \in {1} : FALSE", r"\E p \in Pow(1..22) : x' = 1", 75, &["CHOOSE"]),
        ("row3_guarded_exists_pow", "x = 0", r"x > 5 /\ \E p \in Pow(1..22) : x' = 1", 0, &["1 distinct states found"]),
        ("row4_guarded_in_pow", "x = 0", r"x > 5 /\ x' \in Pow(1..22)", 0, &["1 distinct states found"]),
        ("row5_guarded_card_pow", "x = 0", r"x > 5 /\ x' = Cardinality(Pow(1..22))", 0, &["1 distinct states found"]),
        ("row6_small_pow", "x = 0", r"x > 5 /\ \E p \in Pow(1..4) : x' = 1", 0, &["1 distinct states found"]),
        ("row7_state_dep_pow", "x = 0", r"x > 5 /\ \E p \in Pow(1..x + 17) : x' = 1", 0, &["1 distinct states found"]),
        ("row8_guarded_subset", "x = 0", r"x > 5 /\ \E p \in SUBSET (1..22) : x' = 1", 0, &["1 distinct states found"]),
    ];
    for &(label, init, next, code, substrs) in cases {
        let (tla, cfg) = spec_init_next("", init, next);
        assert_all_modes(label, &tla, cfg, &["-deadlock"], code, substrs);
    }
}

/// Reached runtime branches still execute with unlimited fuel without poisoned
/// caches: hitting `-maxSetSize` surfaces the real set-size error (not a fuel
/// error), and small reachable branches transition normally alongside an
/// unreached expensive branch.
#[test]
fn reached_runtime_branches_preserve_semantics_without_poison() {
    let (tla_fail, cfg_fail) = spec_init_next("", "x = 0", r"(x = 0 /\ x' = 6) \/ (x > 5 /\ \E p \in Pow(1..12) : x' = 1)");
    assert_all_modes("reached_max_set_size", &tla_fail, cfg_fail, &["-deadlock", "-maxSetSize", "1000"], 75, &["too many elements"]);

    let (tla_ok, cfg_ok) = spec_init_next(
        "Helper(k) == Pow(1..k)\nInv == x \\in {0, 16}",
        "x = 0",
        r"(x > 99 /\ x' = Cardinality(Helper(22))) \/ (x = 0 /\ x' = Cardinality(Helper(4)))",
    );
    let cfg_inv = format!("{cfg_ok}INVARIANT Inv\n");
    assert_all_modes("reached_small_helper", &tla_ok, &cfg_inv, &["-deadlock"], 0, &["2 distinct states found"]);

    // Reached -maxSetSize 10 via normalized enumeration in action splitting must
    // fail with TLC's set-size error rather than succeeding via split_actions.
    let tla_maxset = "\
---- MODULE M ----
EXTENDS Integers, Sequences, SequencesExt
VARIABLE x
Size == Len(SetToSeq((1..4) \\X (1..4)))
Init == x = 0
Next == \\E i \\in 1..Size : x' = i
====
";
    assert_all_modes(
        "reached_split_max_set_size_10",
        tla_maxset,
        "INIT Init\nNEXT Next\n",
        &["-deadlock", "-maxSetSize", "10"],
        75,
        &["too many elements (>10)"],
    );

    // SUBSET remains exempt from -maxSetSize 10 during fueled normalized enumeration.
    let tla_maxset_exempt = "\
---- MODULE M ----
EXTENDS Integers, Sequences, SequencesExt
VARIABLE x
Size == Len(SetToSeq(SUBSET (1..4)))
Init == x = 0
Next == \\E i \\in 1..Size : x' = i
====
";
    assert_all_modes(
        "reached_split_max_set_size_10_subset_exempt",
        tla_maxset_exempt,
        "INIT Init\nNEXT Next\n",
        &["-deadlock", "-maxSetSize", "10"],
        0,
        &["17 distinct states found"],
    );
}

/// Syntactic perturbations: operator-parameterized action (`expand_for_split`),
/// guarded `IF`/`CASE`, liveness `SPECIFICATION` (`liveness::leaves`), and
/// autosym/const-oracle 0-ary constant references in dead branches.
#[test]
fn syntactic_perturbations_stay_bounded() {
    // 1. Operator-parameterized action (exercises `expand_for_split`).
    let (tla_param, cfg_param) = spec_init_next(r"Step(S) == \E p \in S : x' = 1", r"x \in {}", "Step(Pow(1..22))");
    assert_all_modes("param_action", &tla_param, cfg_param, &["-deadlock"], 0, &["0 distinct states found"]);

    // 2. Guarded IF branch.
    let (tla_if, cfg_if) = spec_init_next("", "x = 0", r"IF x > 5 THEN x' \in Pow(1..22) ELSE UNCHANGED x");
    assert_all_modes("guarded_if", &tla_if, cfg_if, &[], 0, &["1 distinct states found"]);

    // 3. Guarded CASE branch.
    let (tla_case, cfg_case) = spec_init_next("", "x = 0", r"CASE x > 5 -> x' = Cardinality(Pow(1..22)) [] OTHER -> UNCHANGED x");
    assert_all_modes("guarded_case", &tla_case, cfg_case, &[], 0, &["1 distinct states found"]);

    // 4. Liveness SPECIFICATION + temporal PROPERTY (exercises `liveness::leaves`).
    let tla_live = format!(
        "\
---- MODULE M ----
EXTENDS Integers, FiniteSets
VARIABLE x
{POW_DEF}
Init == x = 0
Next == (x > 5 /\\ \\E p \\in Pow(1..22) : x' = 1) \\/ UNCHANGED x
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Live == <>(x = 0)
====
"
    );
    assert_all_modes("liveness_spec", &tla_live, "SPECIFICATION Spec\nPROPERTY Live\n", &[], 0, &["1 distinct states found"]);

    // 5. Default-mode autosym / const_oracle probe with a 0-ary expensive const def.
    let tla_sym = format!(
        "\
---- MODULE M ----
EXTENDS Integers, FiniteSets
CONSTANT Nodes
VARIABLE x
{POW_DEF}
Big == Pow(1..22)
Init == x \\in Nodes
Next == (x = 999 /\\ x' \\in Big) \\/ UNCHANGED x
====
"
    );
    let cfg_sym = "CONSTANT Nodes = {n1, n2}\nINIT Init\nNEXT Next\n";
    assert_all_modes("autosym_big_const", &tla_sym, cfg_sym, &[], 0, &["Model checking completed. No error has been found."]);

    // 6. Factorial materialization in unreached action split (`Permutations(1..11)`).
    let tla_perm = "\
---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \\in {}
Next == \\E p \\in Permutations(1..11) : x' = p[1]
====
";
    assert_all_modes("permutations_empty_init", tla_perm, "INIT Init\nNEXT Next\n", &["-deadlock"], 0, &["0 distinct states found"]);

    // 7. Function set with exponential domain and singleton range (cardinality 1).
    let tla_fcn_dom = "\
---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x \\in {}
Next == \\E f \\in [SUBSET (1..22) -> {FALSE}] : x' = f[{}]
====
";
    assert_all_modes(
        "fcn_set_exp_domain_empty_init",
        tla_fcn_dom,
        "INIT Init\nNEXT Next\n",
        &["-deadlock"],
        0,
        &["0 distinct states found"],
    );

    // 8. Recursive function memoizing a lazy product key during startup split
    // must not panic in `Value::hash` when remaining fuel is tight.
    let tla_lazy_memo_key = "\
---- MODULE M ----
EXTENDS Integers, FiniteSets
VARIABLE x
Grid == (1..260) \\X (1..260)
F[t \\in SUBSET Grid] == IF Cardinality(t) = 0 THEN 0 ELSE 1 + F[{}]
Init == x \\in {}
Next == \\E i \\in 1..(F[Grid] + 1) : x' = i
====
";
    assert_all_modes(
        "lazy_memo_product_key_no_panic",
        tla_lazy_memo_key,
        "INIT Init\nNEXT Next\n",
        &["-deadlock"],
        0,
        &["0 distinct states found"],
    );

    // 9. Graph `AreConnectedIn` with lazy query keys must not panic during startup.
    let tla_graph_conn = "\
---- MODULE M ----
EXTENDS Graphs
VARIABLE x
Grid == (1..100) \\X (1..100)
G == [node |-> {Grid}, edge |-> {}]
A == AreConnectedIn(Grid, Grid, G)
Init == x \\in {}
Next == \\E i \\in (IF A THEN {1, 2} ELSE {}) : x' = i
====
";
    assert_all_modes(
        "graph_are_connected_in_lazy_query",
        tla_graph_conn,
        "INIT Init\nNEXT Next\n",
        &["-deadlock"],
        0,
        &["0 distinct states found"],
    );

    // 10. Graph `SimplePath` factorial path generation must abort on fuel.
    let tla_graph_paths = "\
---- MODULE M ----
EXTENDS Integers, Graphs
VARIABLE x
Init == x \\in {}
Next == \\E p \\in SimplePath([node |-> 1..12, edge |-> (1..12) \\X (1..12)]) : x' = Len(p)
====
";
    assert_all_modes(
        "graph_simple_path_factorial_empty_init",
        tla_graph_paths,
        "INIT Init\nNEXT Next\n",
        &["-deadlock"],
        0,
        &["0 distinct states found"],
    );

    // 11. Unreachable assigning `\A` with large product domain (1000^3) must
    // fall back to the interpreter cleanly without allocating 10^9 envs.
    let tla_huge_forall = "\
---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == IF x = 0 THEN UNCHANGED x
        ELSE \\A i, j, k \\in 1..1000 : x' = i + j + k
====
";
    assert_all_modes(
        "unreachable_huge_forall_assigning_branch",
        tla_huge_forall,
        "INIT Init\nNEXT Next\n",
        &[],
        0,
        &["1 distinct states found"],
    );
}

/// Table-driven native dispatch above `INLINE_MAX_FNS = 32`: a 500-action
/// constant existential split completes quickly and agrees across `-interp`,
/// Cranelift JIT (`TLX_JIT=only`), generated C (`TLX_JIT=0 TLX_NATIVE_SYNC=1`),
/// `-tlc`, `-coverage`, and `TLX_PARANOID=1`.
#[test]
fn table_driven_split_actions_500_all_backends_parity() {
    let tla = "\
---- MODULE M ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\E p \\in 1..500 : x < 2 /\\ y' = p /\\ x' = x + 1
InvBad == y = 0
InvOk == y <= 500
====
";
    let backend_modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-interp"], &[]),
        ("tlc-interp", &["-tlc", "-interp"], &[]),
        ("jit-compile", &["-compile"], &[("TLX_JIT", "only")]),
        ("tlc-jit-compile", &["-tlc", "-compile"], &[("TLX_JIT", "only")]),
        ("paranoid-jit-compile", &["-compile"], &[("TLX_JIT", "only"), ("TLX_PARANOID", "1")]),
        ("c-compile", &["-compile"], &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
        ("tlc-c-compile", &["-tlc", "-compile"], &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
        ("paranoid-c-compile", &["-compile"], &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PARANOID", "1")]),
    ];

    let dir_bad = tlx_testkit::TempDir::with_spec("table-split-500-bad", tla, "INIT Init\nNEXT Next\nINVARIANT InvBad\n");
    for &(mode, args, envs) in backend_modes {
        let out = run_check(&dir_bad, &["-deadlock"], args, envs);
        assert_eq!(out.code, 12, "split-500 bad ({mode}): expected exit 12\n{}", out.text());
        assert!(out.text().contains("Invariant InvBad is violated."), "split-500 bad ({mode}): missing violation\n{}", out.text());
    }

    let dir_ok = tlx_testkit::TempDir::with_spec("table-split-500-ok", tla, "INIT Init\nNEXT Next\nINVARIANT InvOk\n");
    for &(mode, args, envs) in backend_modes {
        let out = run_check(&dir_ok, &["-deadlock", "-coverage", "1"], args, envs);
        assert_eq!(out.code, 0, "split-500 ok ({mode}): expected exit 0\n{}", out.text());
        assert!(out.text().contains("1001 distinct states found"), "split-500 ok ({mode}): missing distinct count\n{}", out.text());
        assert!(out.text().contains("The coverage statistics at"), "split-500 ok ({mode}): missing coverage section\n{}", out.text());
    }
}

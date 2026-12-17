//! Regression tests for dead constant-condition branch pruning after lowering
//! and deterministic expression-lowering work budgets on recursive folds
//! (Apalache `ApaFoldSet` + nested recursive functions, dynamic domains,
//! error-order soundness, and syntactic perturbations).

use std::time::Duration;

const APALACHE_TLA: &str = r#"---- MODULE Apalache ----
LOCAL INSTANCE FiniteSets

RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(__Op(_, _), __v, __S) ==
    IF __S = {} THEN __v
    ELSE LET __w == CHOOSE __x \in __S : TRUE
         IN LET __T == __S \ {__w}
            IN ApaFoldSet(__Op, __Op(__v, __w), __T)
====
"#;

fn run_spec(tag: &str, name: &str, spec: &str, cfg: &str, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let dir = tlx_testkit::TempDir::new(&format!("fold-budget-{tag}"));
    std::fs::write(dir.join("Apalache.tla"), APALACHE_TLA).unwrap();
    std::fs::write(dir.join(format!("{name}.tla")), spec).unwrap();
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
    let mut cmd = tlx_testkit::tlx!();
    cmd.args(["check", &format!("{name}.tla"), "-config", &format!("{name}.cfg"), "-workers", "1"]).args(args).dir(&dir);
    cmd.command().env_remove("RUST_BACKTRACE");
    let out = cmd.envs(env.iter().copied()).timeout(Duration::from_secs(30)).run();
    (out.code, out.text())
}

fn mode_matrix() -> [(&'static str, &'static [&'static str], &'static [(&'static str, &'static str)]); 5] {
    [
        ("tlc-compile", &["-tlc", "-compile"], &[]),
        ("tlc-interp", &["-tlc", "-interp"], &[]),
        ("default-compile", &["-compile"], &[]),
        ("default-interp", &["-interp"], &[]),
        ("paranoid-compile", &["-compile", "-tlc"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ]
}

fn extract_state_line(out: &str) -> String {
    out.lines().find(|l| l.contains("states generated,")).unwrap_or("").trim().to_string()
}

#[test]
fn apa_fold_set_with_recursive_closure_const_dynamic_and_double_closure() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Constant set {1, 2, 3} with Closure tc[3].
    let const_spec = r#"---- MODULE FoldLowerConst ----
EXTENDS Naturals, FiniteSets, Apalache
VARIABLE x

Closure(R) ==
    LET tc[n \in Nat] ==
        IF n = 0 THEN R
        ELSE LET prev == tc[n - 1]
             IN prev \cup {<<a[1], b[2]>> : a \in prev, b \in R}
    IN tc[3]

Step(acc, e) == Closure(acc \cup {<<e, e>>})

Init == x = {}
Next == x' = ApaFoldSet(Step, {<<1, 2>>}, {1, 2, 3})
Inv == x = {}
====
"#;

    // 2. Dynamic state-variable domain y = {1, 2, 3} with Closure tc[3].
    let dyn_spec = r#"---- MODULE FoldLowerDyn ----
EXTENDS Naturals, FiniteSets, Apalache
VARIABLES x, y

Closure(R) ==
    LET tc[n \in Nat] ==
        IF n = 0 THEN R
        ELSE LET prev == tc[n - 1]
             IN prev \cup {<<a[1], b[2]>> : a \in prev, b \in R}
    IN tc[3]

Step(acc, e) == Closure(acc \cup {<<e, e>>})

Init == x = {} /\ y = {1, 2, 3}
Next == x' = ApaFoldSet(Step, {<<1, 2>>}, y) /\ y' = y
Inv == x = {}
====
"#;

    // 3. Double-Closure over constant {1, 2, 3} and over dynamic y.
    let double_const = r#"---- MODULE FoldLowerDoubleConst ----
EXTENDS Naturals, FiniteSets, Apalache
VARIABLE x

Closure(R) ==
    LET tc[n \in Nat] ==
        IF n = 0 THEN R
        ELSE LET prev == tc[n - 1]
             IN prev \cup {<<a[1], b[2]>> : a \in prev, b \in R}
    IN tc[3]

Step(acc, e) == Closure(Closure(acc \cup {<<e, e>>}))

Init == x = {}
Next == x' = ApaFoldSet(Step, {<<1, 2>>}, {1, 2, 3})
Inv == x = {}
====
"#;

    let double_dyn = r#"---- MODULE FoldLowerDoubleDyn ----
EXTENDS Naturals, FiniteSets, Apalache
VARIABLES x, y

Closure(R) ==
    LET tc[n \in Nat] ==
        IF n = 0 THEN R
        ELSE LET prev == tc[n - 1]
             IN prev \cup {<<a[1], b[2]>> : a \in prev, b \in R}
    IN tc[3]

Step(acc, e) == Closure(Closure(acc \cup {<<e, e>>}))

Init == x = {} /\ y = {1, 2, 3}
Next == x' = ApaFoldSet(Step, {<<1, 2>>}, y) /\ y' = y
Inv == x = {}
====
"#;

    for (name, spec) in [
        ("FoldLowerConst", const_spec),
        ("FoldLowerDyn", dyn_spec),
        ("FoldLowerDoubleConst", double_const),
        ("FoldLowerDoubleDyn", double_dyn),
    ] {
        let mut baseline_states: Option<String> = None;
        for (mode, args, env) in mode_matrix() {
            let (code, out) = run_spec(&format!("{name}-{mode}"), name, spec, cfg, args, env);
            assert_eq!(code, 12, "{name}/{mode} failed:\n{out}");
            assert!(out.contains("Invariant Inv is violated."), "{name}/{mode}:\n{out}");
            let states = extract_state_line(&out);
            if let Some(ref base) = baseline_states {
                assert_eq!(&states, base, "{name}/{mode} state count mismatch vs baseline");
            } else {
                baseline_states = Some(states);
            }
        }
    }
}

#[test]
fn dead_branch_error_suppression_and_taken_branch_error_preservation() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // Untaken branches after multi-LET constant folding must NOT error.
    let untaken_ok = r#"---- MODULE UntakenBranchOk ----
EXTENDS Naturals, FiniteSets
VARIABLE x

Eval(S0) ==
    LET w1 == CHOOSE e \in S0 : TRUE
    IN LET S1 == S0 \ {w1}
       IN LET w2 == CHOOSE e \in S1 : TRUE
          IN LET S2 == S1 \ {w2}
             IN (IF S2 = {} THEN 0 ELSE 1 \div 0)
                + (IF S2 # {} THEN 1 \div 0 ELSE 0)
                + (CASE S2 = {} -> 0
                     [] 1 \div 0 = 0 -> 1
                     [] OTHER -> 1 \div 0)

Init == x = 0
Next == x' = Eval({1, 2})
Inv == x = 0
====
"#;

    for (mode, args, env) in mode_matrix() {
        let (code, out) = run_spec(&format!("untaken-ok-{mode}"), "UntakenBranchOk", untaken_ok, cfg, args, env);
        assert_eq!(code, 0, "UntakenBranchOk/{mode}:\n{out}");
    }

    // Taken failing branches in invariants MUST fire with exit 75, and in Next
    // MUST match `-tlc -interp` with the exact division-by-zero diagnostic.
    let taken_eq_err_inv = r#"---- MODULE TakenEqErrInv ----
EXTENDS Naturals, FiniteSets
VARIABLE x

Eval(S0) ==
    LET w1 == CHOOSE e \in S0 : TRUE
    IN LET S1 == S0 \ {w1}
       IN IF S1 = {} THEN 0 ELSE 1 \div 0

Init == x = 0
Next == x' = x
Inv == Eval({1, 2}) = 0
====
"#;

    let taken_neq_err_inv = r#"---- MODULE TakenNeqErrInv ----
EXTENDS Naturals, FiniteSets
VARIABLE x

Eval(S0) ==
    LET w1 == CHOOSE e \in S0 : TRUE
    IN LET S1 == S0 \ {w1}
       IN IF S1 # {} THEN 1 \div 0 ELSE 0

Init == x = 0
Next == x' = x
Inv == Eval({1, 2}) = 0
====
"#;

    let taken_case_err_inv = r#"---- MODULE TakenCaseErrInv ----
EXTENDS Naturals, FiniteSets
VARIABLE x

Eval(S0) ==
    LET w1 == CHOOSE e \in S0 : TRUE
    IN LET S1 == S0 \ {w1}
       IN CASE S1 = {} -> 0
            [] OTHER -> 1 \div 0

Init == x = 0
Next == x' = x
Inv == Eval({1, 2}) = 0
====
"#;

    // Error inside a fallible call-by-name argument of a recursive fold (const and dynamic,
    // including dynamic domain larger than RECURSION_UNROLL = 6), in both Inv (exit 75) and Next (exit 255).
    let fold_arg_err_const_inv = r#"---- MODULE FoldArgErrConstInv ----
EXTENDS Naturals, FiniteSets, Apalache
VARIABLE x

Step(acc, e) == IF e = 2 THEN 1 \div 0 ELSE acc \cup {<<e, e>>}
Init == x = {}
Next == x' = x
Inv == ApaFoldSet(Step, {}, {1, 2, 3}) = {}
====
"#;

    let fold_arg_err_dyn_inv = r#"---- MODULE FoldArgErrDynInv ----
EXTENDS Naturals, FiniteSets, Apalache
VARIABLES x, y

Step(acc, e) == IF e = 2 THEN 1 \div 0 ELSE acc \cup {<<e, e>>}
Init == x = {} /\ y = 1..7
Next == x' = x /\ y' = y
Inv == ApaFoldSet(Step, {}, y) = {}
====
"#;

    let fold_arg_err_dyn_next = r#"---- MODULE FoldArgErrDynNext ----
EXTENDS Naturals, FiniteSets, Apalache
VARIABLES x, y

Step(acc, e) == IF e = 2 THEN 1 \div 0 ELSE acc \cup {<<e, e>>}
Init == x = {} /\ y = 1..7
Next == x' = ApaFoldSet(Step, {}, y) /\ y' = y
Inv == TRUE
====
"#;

    for (name, spec, expected_code) in [
        ("TakenEqErrInv", taken_eq_err_inv, 75),
        ("TakenNeqErrInv", taken_neq_err_inv, 75),
        ("TakenCaseErrInv", taken_case_err_inv, 75),
        ("FoldArgErrConstInv", fold_arg_err_const_inv, 75),
        ("FoldArgErrDynInv", fold_arg_err_dyn_inv, 75),
        ("FoldArgErrDynNext", fold_arg_err_dyn_next, 255),
    ] {
        for (mode, args, env) in mode_matrix() {
            let (code, out) = run_spec(&format!("{name}-{mode}"), name, spec, cfg, args, env);
            assert_eq!(code, expected_code, "{name}/{mode} expected exit {expected_code}:\n{out}");
            assert!(out.contains("\\div is 0"), "{name}/{mode} missing div-by-zero diagnostic:\n{out}");
        }
    }
}

#[test]
fn syntactic_perturbations_and_except_at_fallback_match_interp() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. User-written RECURSIVE MyFold with 3 nested LETs, 1..n indexing, and reversed IF {} # S.
    let my_fold_rev_neq = r#"---- MODULE MyFoldRevNeq ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y

RECURSIVE MyFold(_, _, _)
MyFold(Op(_, _), acc, S) ==
    IF {} # S
    THEN LET a == CHOOSE e \in S : TRUE
         IN LET b == {a}
            IN LET rest == S \ b
               IN MyFold(Op, Op(acc, a), rest)
    ELSE acc

Closure(R) ==
    LET tc[n \in 1..4] ==
        IF n = 1 THEN R
        ELSE LET prev == tc[n - 1]
             IN prev \cup {<<p[1], q[2]>> : p \in prev, q \in R}
    IN tc[4]

Step(acc, e) == Closure(acc \cup {<<e, e>>})

Init == x = {} /\ y = {1, 2, 3}
Next == x' = MyFold(Step, {<<1, 2>>}, y) /\ y' = y
Inv == x = {}
====
"#;

    // 1b. Constant-set variant of MyFold with 3 nested LETs and reversed IF {} # S.
    let my_fold_rev_neq_const = my_fold_rev_neq
        .replace("MODULE MyFoldRevNeq", "MODULE MyFoldRevNeqConst")
        .replace("MyFold(Step, {<<1, 2>>}, y)", "MyFold(Step, {<<1, 2>>}, {1, 2, 3})");

    // 2. CASE-based recursion termination and LET RECURSIVE fold over constant and dynamic sets.
    let case_let_fold = r#"---- MODULE CaseLetFold ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y

Closure(R) ==
    LET tc[n \in 0..3] ==
        CASE n = 0 -> R
          [] OTHER -> LET prev == tc[n - 1]
                      IN prev \cup {<<p[1], q[2]>> : p \in prev, q \in R}
    IN tc[3]

Step(acc, e) == Closure(acc \cup {<<e, e>>})

RunFold(S0) ==
    LET RECURSIVE LocalFold(_, _)
        LocalFold(acc, S) ==
            CASE S = {} -> acc
              [] OTHER -> LET w == CHOOSE e \in S : TRUE
                          IN LET T == S \ {w}
                             IN LocalFold(Step(acc, w), T)
    IN LocalFold({<<1, 2>>}, S0)

Init == x = {} /\ y = {1, 2, 3}
Next == x' = RunFold(y) /\ y' = y
Inv == x = {}
====
"#;

    let case_let_fold_const =
        case_let_fold.replace("MODULE CaseLetFold", "MODULE CaseLetFoldConst").replace("RunFold(y)", "RunFold({1, 2, 3})");

    // 3. Budget fallback inside EXCEPT RHS referencing `@`.
    let except_at_fold = r#"---- MODULE ExceptAtFold ----
EXTENDS Naturals, FiniteSets, Apalache
VARIABLES f, y

Closure(R) ==
    LET tc[n \in Nat] ==
        IF n = 0 THEN R
        ELSE LET prev == tc[n - 1]
             IN prev \cup {<<a[1], b[2]>> : a \in prev, b \in R}
    IN tc[3]

Step(acc, e) == Closure(Closure(acc \cup {<<e, e>>}))

Init == f = [i \in {1} |-> {<<1, 2>>}] /\ y = {1, 2, 3}
Next == f' = [f EXCEPT ![1] = ApaFoldSet(Step, @, y)] /\ y' = y
Inv == f[1] = {<<1, 2>>}
====
"#;

    for (name, spec) in [
        ("MyFoldRevNeq", my_fold_rev_neq),
        ("MyFoldRevNeqConst", my_fold_rev_neq_const.as_str()),
        ("CaseLetFold", case_let_fold),
        ("CaseLetFoldConst", case_let_fold_const.as_str()),
        ("ExceptAtFold", except_at_fold),
    ] {
        let mut baseline_states: Option<String> = None;
        for (mode, args, env) in mode_matrix() {
            let (code, out) = run_spec(&format!("{name}-{mode}"), name, spec, cfg, args, env);
            assert_eq!(code, 12, "{name}/{mode} failed:\n{out}");
            assert!(out.contains("Invariant Inv is violated."), "{name}/{mode}:\n{out}");
            let states = extract_state_line(&out);
            if let Some(ref base) = baseline_states {
                assert_eq!(&states, base, "{name}/{mode} state count mismatch vs baseline");
            } else {
                baseline_states = Some(states);
            }
        }
    }
}

#[test]
fn shared_and_nested_let_diamonds_compile_within_budget() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let mut flat_defs = String::from("    LET A0 == TRUE\n");
    for i in 1..=15 {
        let p = format!("A{}", i - 1);
        flat_defs.push_str(&format!("        A{i} == ({p} /\\ {p} /\\ {p} /\\ {p})\n"));
    }
    flat_defs.push_str("    IN A15\n");
    let flat_spec =
        format!("---- MODULE SharedLetDiamondCli ----\nVARIABLE x\nInit == x = TRUE\nNext == x' = x\nInv == x = (\n{flat_defs})\n====\n");

    let mut nested_defs = String::from("    LET A0 == TRUE\n");
    for i in 1..=15 {
        let p = format!("A{}", i - 1);
        nested_defs.push_str(&format!("        A{i} == LET B{i} == {p} IN (B{i} /\\ B{i} /\\ B{i} /\\ B{i})\n"));
    }
    nested_defs.push_str("    IN A15\n");
    let nested_spec =
        format!("---- MODULE NestedLetDiamondCli ----\nVARIABLE x\nInit == x = TRUE\nNext == x' = x\nInv == x = (\n{nested_defs})\n====\n");

    for (name, spec) in [("SharedLetDiamondCli", flat_spec.as_str()), ("NestedLetDiamondCli", nested_spec.as_str())] {
        let mut baseline_states: Option<String> = None;
        for (mode, args, env) in mode_matrix() {
            let (code, out) = run_spec(&format!("{name}-{mode}"), name, spec, cfg, args, env);
            assert_eq!(code, 0, "{name}/{mode} failed:\n{out}");
            let states = extract_state_line(&out);
            if let Some(ref base) = baseline_states {
                assert_eq!(&states, base, "{name}/{mode} state count mismatch vs baseline");
            } else {
                baseline_states = Some(states);
            }
        }
    }
}

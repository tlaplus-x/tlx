//! Nested LET chains must not cause exponential analysis before checking starts.

use std::fmt::Write as _;
use std::time::Duration;

use crate::common::BACKENDS_WITH_PARANOID;
use tlx_testkit::TempDir;

fn build_let_chain(depth: usize, use_case: bool, swap_eq: bool) -> String {
    let mut out = String::from("  LET a0 == x IN\n");
    for i in 1..=depth {
        let prev = format!("a{}", i - 1);
        let cond = if swap_eq { format!("5 = {prev}") } else { format!("{prev} = 5") };
        if use_case {
            let _ = writeln!(out, "  LET a{i} == CASE {cond} -> 0 [] OTHER -> {prev} + 1 IN");
        } else {
            let _ = writeln!(out, "  LET a{i} == IF {cond} THEN 0 ELSE {prev} + 1 IN");
        }
    }
    out
}

fn run_modes_and_backends(name: &str, spec: &str, cfg: &str, mode_expectations: &[(&str, &[&str], &[&str])]) {
    let dir = TempDir::with_spec(name, spec, cfg);
    for (mode, flags, expected_fragments) in mode_expectations {
        for (backend, args, env) in BACKENDS_WITH_PARANOID {
            // `tlx!()` would inject `-tlc` even into default-mode cases.
            let out = tlx_testkit::tlx_default!()
                .check(format!("{name}.tla"))
                .cfg(format!("{name}.cfg"))
                .dir(&dir)
                .args(["-workers", "1"])
                .args(*flags)
                .args(args)
                .envs(env.iter().copied())
                .timeout(Duration::from_secs(30))
                .run();
            let text = out.text();
            assert_eq!(out.code, 0, "{name} ({mode}, {backend}):\n{text}");
            for expected in *expected_fragments {
                assert!(text.contains(expected), "{name} ({mode}, {backend}): missing {expected:?}\n{text}");
            }
        }
    }
}

#[test]
fn shared_let_chains_finish_in_default_and_compatibility_modes() {
    // Quint emits chains of LET values referenced several times by the next
    // definition. Equality conditions additionally exercise totality inference's
    // mutually recursive branch refinement in default-mode reduction discovery.
    for (name, condition, clamp, expected) in [
        ("LetClampChain", "> 5", true, "3 states generated, 2 distinct states found"),
        ("LetEqualChain", "= 5", false, "4 states generated, 3 distinct states found"),
    ] {
        let mut spec = format!("---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext ==\n  LET a0 == x IN\n");
        for i in 1..=12 {
            let prev = format!("a{}", i - 1);
            let value = if clamp { &prev } else { "0" };
            spec += &format!("  LET a{i} == IF {prev} {condition} THEN {value} ELSE {prev} + 1 IN\n");
        }
        spec += "  x' = (a12 + 1) % 3\nInv == x \\in 0..2\n====\n";
        run_modes_and_backends(
            name,
            &spec,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            &[("default", &[], &[expected]), ("compatibility", &["-tlc"], &[expected])],
        );
    }
}

#[test]
fn shared_let_chain_guards_and_invariants_do_not_stall_totality_checking() {
    let sym_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT P = {p1, p2}\nCHECK_DEADLOCK FALSE\n";
    let if_chain = build_let_chain(12, false, false);
    let case_swapped_chain = build_let_chain(12, true, true);

    // 1. Symmetry candidate + 12-level LET equality chain in Next guard.
    let sym_next_guard = format!(
        "---- MODULE SymNextGuardLetChain ----\nEXTENDS Integers\nCONSTANT P\nVARIABLE x, p\n\
         Init == x = 0 /\\ p \\in P\n\
         Next ==\n{if_chain}  /\\ a12 >= 0\n  /\\ x' = (x + 1) % 3\n  /\\ p' = p\n\
         Inv == x \\in 0..2\n====\n"
    );
    run_modes_and_backends(
        "SymNextGuardLetChain",
        &sym_next_guard,
        sym_cfg,
        &[
            ("default", &[], &["8 states generated, 6 distinct states found"]),
            ("compatibility", &["-tlc"], &["8 states generated, 6 distinct states found"]),
        ],
    );

    // 2. Symmetry candidate + 12-level LET equality chain in INVARIANT.
    let sym_inv = format!(
        "---- MODULE SymInvLetChain ----\nEXTENDS Integers\nCONSTANT P\nVARIABLE x, p\n\
         Init == x = 0 /\\ p \\in P\n\
         Next == x' = (x + 1) % 3 /\\ p' = p\n\
         Inv ==\n{if_chain}  a12 >= 0 /\\ x \\in 0..2\n====\n"
    );
    run_modes_and_backends(
        "SymInvLetChain",
        &sym_inv,
        sym_cfg,
        &[
            ("default", &[], &["8 states generated, 6 distinct states found"]),
            ("compatibility", &["-tlc"], &["8 states generated, 6 distinct states found"]),
        ],
    );

    // 3. Unobserved variable + 12-level LET equality chain in Next guard.
    let dead_next_guard = format!(
        "---- MODULE DeadVarNextGuardLetChain ----\nEXTENDS Integers\nVARIABLE x, dead\n\
         Init == x = 0 /\\ dead = 0\n\
         Next ==\n{if_chain}  /\\ a12 >= 0\n  /\\ x' = (x + 1) % 3\n  /\\ dead' = (dead + 1) % 2\n\
         Inv == x \\in 0..2\n====\n"
    );
    run_modes_and_backends(
        "DeadVarNextGuardLetChain",
        &dead_next_guard,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &[
            ("default", &[], &["7 states generated, 6 distinct states found"]),
            ("optimize", &["-optimize"], &["7 states generated, 6 distinct states found"]),
            ("compatibility", &["-tlc"], &["7 states generated, 6 distinct states found"]),
        ],
    );

    // 4. Syntactic perturbation: CASE chain with swapped equality (5 = a_i) and negated guard ~(a12 = 5).
    let case_negated = format!(
        "---- MODULE SymCaseNegGuardLetChain ----\nEXTENDS Integers\nCONSTANT P\nVARIABLE x, p\n\
         Init == x = 0 /\\ p \\in P\n\
         Next ==\n{case_swapped_chain}  /\\ ~(a12 = 5)\n  /\\ x' = (x + 1) % 3\n  /\\ p' = p\n\
         Inv == x \\in 0..2\n====\n"
    );
    run_modes_and_backends(
        "SymCaseNegGuardLetChain",
        &case_negated,
        sym_cfg,
        &[
            ("default", &[], &["8 states generated, 6 distinct states found"]),
            ("compatibility", &["-tlc"], &["8 states generated, 6 distinct states found"]),
        ],
    );
}

#[test]
fn small_bounded_let_chain_still_certifies_automatic_symmetry() {
    let small_chain = build_let_chain(3, false, false);
    let spec = format!(
        "---- MODULE SymSmallLetChain ----\nEXTENDS Integers\nCONSTANT P\nVARIABLE x, p\n\
         Init == x = 0 /\\ p \\in P\n\
         Next ==\n{small_chain}  /\\ a3 >= 0\n  /\\ x' = (x + 1) % 3\n  /\\ p' = p\n\
         Inv == x \\in 0..2\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT P = {p1, p2}\nCHECK_DEADLOCK FALSE\n";
    run_modes_and_backends(
        "SymSmallLetChain",
        &spec,
        cfg,
        &[("default", &[], &["3 distinct states found"]), ("compatibility", &["-tlc"], &["8 states generated, 6 distinct states found"])],
    );
}

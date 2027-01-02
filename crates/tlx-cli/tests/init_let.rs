//! End-to-end regression tests for zero-argument `LET` definitions over
//! mutable partial `Init` bindings across modes, tiers, and backends:
//! - Outer `LET` spanning choices in `Init` observes each assignment and
//!   backtracks independently (minimal `x`, arithmetic `x + 1`, singleton
//!   membership, three choices, set filter used by `Cardinality` and function
//!   domains, and `KeepLazy` partial function application).
//! - Syntactic controls: moving `LET` after `x` is assigned and inlining the
//!   `LET` body agree on verdict, counts, depth, and exact dumped states.
//! - Later branch errors (division by zero) are demanded, unused bindings stay
//!   lazy, and genuinely false invariants still fail on the true state.
//! - Recursive `LET` functions in `Init`, compiler-delegated `LetCell::Owned`
//!   bindings in `Init`, and primed/shifted `Next` controls remain sound.

use std::collections::BTreeSet;

use tlx_testkit::cli::{Tlx, TIERS};
use tlx_testkit::TempDir;

type Backend = (&'static str, &'static [&'static str], &'static [(&'static str, &'static str)]);

/// Explicit execution matrix covering interpreter, ordinary compiled
/// (pre-execution / prerun reuse), forced compiled closure IR, JIT, sync C,
/// and paranoid cross-checking.
const BACKENDS: [Backend; 7] = [
    ("interp", &["-interp"], &[]),
    ("compile-prerun", &["-compile"], &[]),
    ("compile-closure", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")]),
    ("compile-jit", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")]),
    ("compile-c", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
    ("paranoid-prerun", &["-compile"], &[("TLX_PARANOID", "1")]),
    ("paranoid-exec", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")]),
];

const MODES: [(&str, &[&str]); 2] = [("tlc", &["-tlc"]), ("default", &[])];

struct Expect<'a> {
    code: i32,
    tlc_contains: &'a [&'a str],
    default_contains: &'a [&'a str],
}

fn run_one(
    dir: &TempDir,
    name: &str,
    mode_args: &[&str],
    tier_args: &[&str],
    envs: &[(&str, &str)],
    dump: Option<&str>,
) -> tlx_testkit::cli::Run {
    let tla = format!("{name}.tla");
    let cfg = format!("{name}.cfg");
    let mut cmd = Tlx::with_default_tier(env!("CARGO_BIN_EXE_tlx"));
    cmd.args(["check", &tla, "-config", &cfg, "-workers", "1"]).args(mode_args).args(tier_args);
    if let Some(d) = dump {
        cmd.args(["-dump", d]);
    }
    cmd.dir(dir).envs(envs.iter().copied()).run()
}

/// Parse a `-dump` file into a canonical sorted set of state assignment blocks
/// (`/\ v = val` lines joined with `; `).
fn parse_dump_states(path: &std::path::Path) -> BTreeSet<String> {
    let text = std::fs::read_to_string(path).expect("read dump file");
    let mut states = BTreeSet::new();
    let mut cur: Vec<String> = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("State ") {
            if !cur.is_empty() {
                cur.sort();
                states.insert(cur.join("; "));
                cur.clear();
            }
        } else if let Some(rest) = trimmed.strip_prefix("/\\ ") {
            cur.push(rest.to_string());
        }
    }
    if !cur.is_empty() {
        cur.sort();
        states.insert(cur.join("; "));
    }
    states
}

/// Run `name` across both `-tlc` and default modes on every backend in
/// `BACKENDS`, plus all `tlx_testkit::cli::TIERS` in `-tlc` mode, asserting
/// exit code, expected output lines, and exact dumped states when requested.
fn check_matrix(name: &str, src: &str, cfg: &str, expect: &Expect<'_>, expected_states: Option<&[&str]>) -> BTreeSet<String> {
    let dir = TempDir::new(&format!("init_let_{name}"));
    dir.write(&format!("{name}.tla"), src);
    dir.write(&format!("{name}.cfg"), cfg);

    let mut canonical_dump: Option<BTreeSet<String>> = None;
    let mut idx = 0usize;

    for (mode_name, mode_args) in MODES {
        let needles = if mode_name == "tlc" { expect.tlc_contains } else { expect.default_contains };
        for (backend, tier_args, envs) in BACKENDS {
            idx += 1;
            let dump_name = (expect.code == 0 && mode_name == "tlc").then(|| format!("dump_{idx}.dump"));
            let out = run_one(&dir, name, mode_args, tier_args, envs, dump_name.as_deref());
            let text = out.text();
            assert_eq!(out.code, expect.code, "{name} ({mode_name}/{backend}): unexpected exit code\n{text}");
            assert!(!text.contains("TLX_PARANOID"), "{name} ({mode_name}/{backend}): paranoid mismatch\n{text}");
            for needle in needles {
                assert!(text.contains(needle), "{name} ({mode_name}/{backend}): missing {needle:?} in:\n{text}");
            }
            if let Some(d) = dump_name {
                let states = parse_dump_states(&dir.path().join(d));
                if let Some(want) = expected_states {
                    let want_set: BTreeSet<String> = want.iter().map(|s| (*s).to_string()).collect();
                    assert_eq!(states, want_set, "{name} ({mode_name}/{backend}): dumped states mismatch");
                }
                if let Some(prev) = &canonical_dump {
                    assert_eq!(&states, prev, "{name} ({mode_name}/{backend}): dumped states drifted across backends");
                } else {
                    canonical_dump = Some(states);
                }
            }
        }
    }

    // Exercise the shared `tlx_testkit::cli::TIERS` tuple as well.
    for (tier_name, tier_args, envs) in TIERS {
        let out = run_one(&dir, name, &["-tlc"], tier_args, envs, None);
        let text = out.text();
        assert_eq!(out.code, expect.code, "{name} (TIERS/{tier_name}): unexpected exit code\n{text}");
        for needle in expect.tlc_contains {
            assert!(text.contains(needle), "{name} (TIERS/{tier_name}): missing {needle:?} in:\n{text}");
        }
    }

    canonical_dump.unwrap_or_default()
}

#[test]
fn minimal_and_arithmetic_init_let_match_controls() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let pass_two = Expect {
        code: 0,
        tlc_contains: &[
            "Model checking completed. No error has been found.",
            "4 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 1.",
        ],
        default_contains: &["Model checking completed. No error has been found."],
    };
    let expected_pairs = ["x = 0; y = 0", "x = 1; y = 1"];

    // 1. Minimal reproduction from the specification.
    let minimal = r#"---- MODULE MinimalInitLet ----
VARIABLES x, y
Init == LET C == x IN /\ x \in {0, 1} /\ y = C
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    check_matrix("MinimalInitLet", minimal, cfg, &pass_two, Some(&expected_pairs));

    // 2. Arithmetic LET `C == x + 1` with `y = C - 1`, compared against
    //    moving LET after `x` is assigned and inlining `C`.
    let arith_outer = r#"---- MODULE ArithOuter ----
EXTENDS Integers
VARIABLES x, y
Init == LET C == x + 1 IN /\ x \in {0, 1} /\ y = C - 1
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    let arith_after = r#"---- MODULE ArithAfter ----
EXTENDS Integers
VARIABLES x, y
Init == /\ x \in {0, 1} /\ LET C == x + 1 IN y = C - 1
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    let arith_inline = r#"---- MODULE ArithInline ----
EXTENDS Integers
VARIABLES x, y
Init == /\ x \in {0, 1} /\ y = (x + 1) - 1
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    let outer_states = check_matrix("ArithOuter", arith_outer, cfg, &pass_two, Some(&expected_pairs));
    let after_states = check_matrix("ArithAfter", arith_after, cfg, &pass_two, Some(&expected_pairs));
    let inline_states = check_matrix("ArithInline", arith_inline, cfg, &pass_two, Some(&expected_pairs));
    assert_eq!(outer_states, after_states);
    assert_eq!(outer_states, inline_states);
}

#[test]
fn singleton_membership_and_three_choices() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Singleton membership assignment `y \in {C}` over two choices of `x`,
    // plus single-choice `x \in {0}` control.
    let singleton_rhs = r#"---- MODULE SingletonRhs ----
EXTENDS Integers
VARIABLES x, y
Init == LET C == x + 1 IN /\ x \in {0, 1} /\ y \in {C - 1}
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    check_matrix(
        "SingletonRhs",
        singleton_rhs,
        cfg,
        &Expect {
            code: 0,
            tlc_contains: &[
                "Model checking completed. No error has been found.",
                "4 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            ],
            default_contains: &["Model checking completed. No error has been found."],
        },
        Some(&["x = 0; y = 0", "x = 1; y = 1"]),
    );

    let singleton_lhs = r#"---- MODULE SingletonLhs ----
EXTENDS Integers
VARIABLES x, y
Init == LET C == x + 1 IN /\ x \in {0} /\ y \in {C - 1}
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    check_matrix(
        "SingletonLhs",
        singleton_lhs,
        cfg,
        &Expect {
            code: 0,
            tlc_contains: &[
                "Model checking completed. No error has been found.",
                "2 states generated, 1 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            ],
            default_contains: &["Model checking completed. No error has been found."],
        },
        Some(&["x = 0; y = 0"]),
    );

    // Three choices of `x`.
    let three_choices = r#"---- MODULE ThreeChoices ----
EXTENDS Integers
VARIABLES x, y
Init == LET C == x + 1 IN /\ x \in {0, 1, 2} /\ y = C - 1
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    check_matrix(
        "ThreeChoices",
        three_choices,
        cfg,
        &Expect {
            code: 0,
            tlc_contains: &[
                "Model checking completed. No error has been found.",
                "6 states generated, 3 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            ],
            default_contains: &["Model checking completed. No error has been found."],
        },
        Some(&["x = 0; y = 0", "x = 1; y = 1", "x = 2; y = 2"]),
    );
}

#[test]
fn set_filter_cardinality_and_function_domains_match_controls() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let expect = Expect {
        code: 0,
        tlc_contains: &[
            "Model checking completed. No error has been found.",
            "18 states generated, 9 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 1.",
        ],
        default_contains: &["Model checking completed. No error has been found."],
    };

    // Mirrors the outer `LET CTs` filter pattern used by `Cardinality` and
    // function-set domains (`[C -> {0, 1}]`).
    let outer = r#"---- MODULE FilterOuter ----
EXTENDS Integers, FiniteSets
VARIABLES f, card, m
S == {1, 2}
Init ==
  LET C == {t \in S : f[t] = 1}
  IN /\ f \in [S -> {0, 1}]
     /\ card = Cardinality(C)
     /\ m \in [C -> {0, 1}]
Next == UNCHANGED <<f, card, m>>
Inv ==
  /\ card = Cardinality({t \in S : f[t] = 1})
  /\ DOMAIN m = {t \in S : f[t] = 1}
====
"#;
    let moved_after = r#"---- MODULE FilterAfter ----
EXTENDS Integers, FiniteSets
VARIABLES f, card, m
S == {1, 2}
Init ==
  /\ f \in [S -> {0, 1}]
  /\ LET C == {t \in S : f[t] = 1}
     IN /\ card = Cardinality(C)
        /\ m \in [C -> {0, 1}]
Next == UNCHANGED <<f, card, m>>
Inv ==
  /\ card = Cardinality({t \in S : f[t] = 1})
  /\ DOMAIN m = {t \in S : f[t] = 1}
====
"#;
    let inlined = r#"---- MODULE FilterInline ----
EXTENDS Integers, FiniteSets
VARIABLES f, card, m
S == {1, 2}
Init ==
  /\ f \in [S -> {0, 1}]
  /\ card = Cardinality({t \in S : f[t] = 1})
  /\ m \in [{t \in S : f[t] = 1} -> {0, 1}]
Next == UNCHANGED <<f, card, m>>
Inv ==
  /\ card = Cardinality({t \in S : f[t] = 1})
  /\ DOMAIN m = {t \in S : f[t] = 1}
====
"#;

    let s_outer = check_matrix("FilterOuter", outer, cfg, &expect, None);
    let s_after = check_matrix("FilterAfter", moved_after, cfg, &expect, None);
    let s_inline = check_matrix("FilterInline", inlined, cfg, &expect, None);
    assert_eq!(s_outer.len(), 9);
    assert_eq!(s_outer, s_after);
    assert_eq!(s_outer, s_inline);
}

#[test]
fn demanded_error_unused_laziness_and_false_invariant_controls() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // 1. Later branch demands division by zero: must fail instead of reusing `0`.
    let div_zero = r#"---- MODULE LaterDivZero ----
EXTENDS Integers
VARIABLES x, y
Init == LET C == IF x = 0 THEN 0 ELSE 1 \div 0 IN /\ x \in {0, 1} /\ y = C
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    check_matrix("LaterDivZero", div_zero, cfg, &Expect { code: 75, tlc_contains: &["Error:"], default_contains: &["Error:"] }, None);

    // 2. Unused failing LET binding stays lazy, and partial KeepLazy function
    //    only evaluates the applied point without reusing `x = 0` for `x = 1`.
    let lazy_unused = r#"---- MODULE LazyUnused ----
EXTENDS Integers
VARIABLES x, y
Init ==
  LET Bad == 1 \div 0
      F == [k \in {1, 2} |-> IF k = 1 THEN x ELSE 1 \div 0]
  IN /\ x \in {0, 1}
     /\ y = F[1]
Next == UNCHANGED <<x, y>>
Inv == x = y
====
"#;
    check_matrix(
        "LazyUnused",
        lazy_unused,
        cfg,
        &Expect {
            code: 0,
            tlc_contains: &[
                "Model checking completed. No error has been found.",
                "4 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            ],
            default_contains: &["Model checking completed. No error has been found."],
        },
        Some(&["x = 0; y = 0", "x = 1; y = 1"]),
    );

    // 3. A genuinely false invariant must still fail on the true state `(1, 1)`,
    //    not on the stale `(1, 0)` pair.
    let false_inv = r#"---- MODULE GenuineFalseInv ----
VARIABLES x, y
Init == LET C == x IN /\ x \in {0, 1} /\ y = C
Next == UNCHANGED <<x, y>>
Inv == x = 0
====
"#;
    check_matrix(
        "GenuineFalseInv",
        false_inv,
        cfg,
        &Expect {
            code: 12,
            tlc_contains: &["Error: Invariant Inv is violated by the initial state:", "/\\ x = 1", "/\\ y = 1"],
            default_contains: &["Error: Invariant Inv is violated by the initial state:", "/\\ x = 1", "/\\ y = 1"],
        },
        None,
    );
}

#[test]
fn recursive_let_and_primed_shifted_controls() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // 1. Recursive LET function spanning Init choices: observes both `x = 1`
    //    and `x = 2` cleanly while keeping O(N) memoization (`g[20]`).
    let rec_init = r#"---- MODULE RecInitLet ----
EXTENDS Integers
VARIABLES x, y
Init ==
  LET g[n \in 0..20] == IF n = 0 THEN x ELSE g[n - 1] + g[n - 1]
  IN /\ x \in {1, 2}
     /\ y = g[20]
Next == UNCHANGED <<x, y>>
Inv == y = x * 1048576
====
"#;
    check_matrix(
        "RecInitLet",
        rec_init,
        cfg,
        &Expect {
            code: 0,
            tlc_contains: &[
                "Model checking completed. No error has been found.",
                "4 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            ],
            default_contains: &["Model checking completed. No error has been found."],
        },
        Some(&["x = 1; y = 1048576", "x = 2; y = 2097152"]),
    );

    // 2. Recursive operator with expression-local LET in Init (32-element
    //    linear fold reading two fields of `prev` stays O(N) within one
    //    `state_frame_id` while remaining isolated across Init choices).
    let linear_fold = r#"---- MODULE LinearFoldInitLet ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE Stats(_)
Stats(i) ==
  IF i = 0 THEN [total |-> 0, squares |-> 0]
  ELSE LET prev == Stats(i - 1)
       IN [total |-> prev.total + x[i], squares |-> prev.squares + x[i] * x[i]]
Init == x = [j \in 1..32 |-> j] /\ y = Stats(32)
Next == UNCHANGED <<x, y>>
Inv == y = [total |-> 528, squares |-> 11440]
====
"#;
    check_matrix(
        "LinearFoldInitLet",
        linear_fold,
        cfg,
        &Expect {
            code: 0,
            tlc_contains: &[
                "Model checking completed. No error has been found.",
                "2 states generated, 1 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            ],
            default_contains: &["Model checking completed. No error has been found."],
        },
        None,
    );

    // 3. Primed and shifted (`ENABLED` under prime) controls in `Next`:
    //    `C` reads `s0` unprimed, `C'` reads `s1`, and `(ENABLED ...)'` shifts
    //    to `s1` without reusing `s0`'s `LetCell::Frame`.
    let primed_shifted = r#"---- MODULE PrimedShiftedControl ----
EXTENDS Integers
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next ==
  LET C == x
  IN /\ x' = 1 - x
     /\ y' = IF (ENABLED (C = 1 /\ x' = 0 /\ y' = 0 /\ z' = 0))' THEN 1 ELSE 0
     /\ z' = C'
Inv == x = y /\ x = z
====
"#;
    check_matrix(
        "PrimedShiftedControl",
        primed_shifted,
        cfg,
        &Expect {
            code: 0,
            tlc_contains: &[
                "Model checking completed. No error has been found.",
                "3 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 2.",
            ],
            default_contains: &["Model checking completed. No error has been found."],
        },
        Some(&["x = 0; y = 0; z = 0", "x = 1; y = 1; z = 1"]),
    );
}

#[test]
fn delegated_owned_let_and_backend_provenance() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Delegated `LetCell::with_value` (`LetCell::Owned`) in compiled Init:
    // (a) `\E` loop runs in closure IR (`run_init_words`), hoisting `C == a + 1`
    //     and passing `LetCell::with_value` to `InterpNode(ToString(C))`
    //     without capturing `a` as a fallback free local.
    // (b) Disjunction `x = 10 \/ x = 20` compiles `Init` to mixed-mode
    //     native JIT/C (`native code: ..., Init; mixed:`) delegating host
    //     regions with `LetCell::with_value`.
    let delegated_loop = r#"---- MODULE DelegatedInitLet ----
EXTENDS Integers, TLC
VARIABLES x, y, z
Init ==
  \E a \in {10, 20} :
    LET C == a + 1
    IN /\ x = a
       /\ y = C
       /\ z = ToString(C)
Next == UNCHANGED <<x, y, z>>
Inv == y = x + 1 /\ z = ToString(x + 1)
====
"#;
    let delegated_pairs = ["x = 10; y = 11; z = \"11\"", "x = 20; y = 21; z = \"21\""];
    let delegated_expect = Expect {
        code: 0,
        tlc_contains: &[
            "Model checking completed. No error has been found.",
            "4 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 1.",
        ],
        default_contains: &["Model checking completed. No error has been found."],
    };
    check_matrix("DelegatedInitLet", delegated_loop, cfg, &delegated_expect, Some(&delegated_pairs));

    let delegated_mixed = r#"---- MODULE DelegatedMixedInit ----
EXTENDS Integers, TLC
VARIABLES x, y, z
Init ==
  /\ (x = 10 \/ x = 20)
  /\ LET C == x + 1
     IN /\ y = C
        /\ z = ToString(C)
Next == UNCHANGED <<x, y, z>>
Inv == y = x + 1 /\ z = ToString(x + 1)
====
"#;
    check_matrix("DelegatedMixedInit", delegated_mixed, cfg, &delegated_expect, Some(&delegated_pairs));

    // Explicitly verify pre-execution vs. closure IR vs. executed native vs.
    // mixed-mode delegated Init provenance (`CODE-19`).
    let prov_dir = TempDir::new("init_let_provenance");
    prov_dir.write(
        "MinimalInitLet.tla",
        "---- MODULE MinimalInitLet ----\nVARIABLES x, y\nInit == LET C == x IN /\\ x \\in {0, 1} /\\ y = C\nNext == UNCHANGED <<x, y>>\nInv == x = y\n====\n",
    );
    prov_dir.write("MinimalInitLet.cfg", cfg);
    prov_dir.write("DelegatedMixedInit.tla", delegated_mixed);
    prov_dir.write("DelegatedMixedInit.cfg", cfg);

    let cold_cache = prov_dir.child_path("cold_cache");
    let cold_cache_str = cold_cache.to_str().expect("utf8 cache path");
    let prerun =
        run_one(&prov_dir, "MinimalInitLet", &["-tlc"], &["-compile"], &[("TLX_CACHE", cold_cache_str), ("TLX_PROBE_MS", "5000")], None);
    assert_eq!(prerun.code, 0, "{}", prerun.text());
    assert!(prerun.text().contains("(the search: its result is the run's)"), "cold probe should reuse pre-run:\n{}", prerun.text());

    let closure_exec =
        run_one(&prov_dir, "MinimalInitLet", &["-tlc"], &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")], None);
    assert_eq!(closure_exec.code, 0, "{}", closure_exec.text());
    assert!(closure_exec.text().contains("compile: pre-run:"), "{}", closure_exec.text());
    assert!(!closure_exec.text().contains("its result is the run's"), "{}", closure_exec.text());
    assert!(!closure_exec.text().contains("native code:"), "{}", closure_exec.text());

    let jit_exec = run_one(
        &prov_dir,
        "MinimalInitLet",
        &["-tlc"],
        &["-compile"],
        &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")],
        None,
    );
    assert_eq!(jit_exec.code, 0, "{}", jit_exec.text());
    assert!(jit_exec.text().contains("native code: 1/1 actions, 1/1 invariants, Init"), "{}", jit_exec.text());
    assert!(jit_exec.text().contains("native code (JIT) ready"), "{}", jit_exec.text());

    let c_exec = run_one(
        &prov_dir,
        "MinimalInitLet",
        &["-tlc"],
        &["-compile"],
        &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")],
        None,
    );
    assert_eq!(c_exec.code, 0, "{}", c_exec.text());
    assert!(c_exec.text().contains("native code: 1/1 actions, 1/1 invariants, Init"), "{}", c_exec.text());
    assert!(c_exec.text().contains("native code (-O2) ready"), "{}", c_exec.text());

    let mixed_jit = run_one(
        &prov_dir,
        "DelegatedMixedInit",
        &["-tlc"],
        &["-compile"],
        &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")],
        None,
    );
    assert_eq!(mixed_jit.code, 0, "{}", mixed_jit.text());
    assert!(mixed_jit.text().contains("native code: 1/1 actions, 1/1 invariants, Init; mixed:"), "{}", mixed_jit.text());
}

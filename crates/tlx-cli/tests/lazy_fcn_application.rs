//! Regression tests for `KeepLazy` propagation into recursive function domains
//! and caller strictness propagation into `LazyFcn` application across
//! `-interp`, `-compile` (closure, JIT, C), `-tlc`, default mode, and
//! `TLX_PARANOID=1`.

use std::time::Duration;

fn run_spec(tag: &str, name: &str, spec: &str, cfg: &str, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let dir = tlx_testkit::TempDir::new(&format!("lazy-fcn-{tag}"));
    std::fs::write(dir.join(format!("{name}.tla")), spec).unwrap();
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
    let mut cmd = tlx_testkit::tlx!();
    cmd.args(["check", &format!("{name}.tla"), "-config", &format!("{name}.cfg"), "-workers", "1"]).args(args).dir(&dir);
    cmd.command().env_remove("RUST_BACKTRACE");
    let out = cmd.envs(env.iter().copied()).timeout(Duration::from_secs(60)).run();
    (out.code, out.text())
}

const MATRIX: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("tlc", &["-tlc"], &[("TLX_PRERUN_REUSE", "0")]),
    ("tlc-interp", &["-tlc", "-interp"], &[]),
    ("compile", &["-compile"], &[("TLX_PRERUN_REUSE", "0")]),
    ("interp", &["-interp"], &[]),
    ("paranoid-compile", &["-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
];

const BACKEND_MATRIX: &[(&str, &[&str], &[(&str, &str)])] = &[
    ("interp", &["-interp"], &[]),
    ("closure", &["-compile"], &[("TLX_NO_NATIVE", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("jit", &["-compile"], &[("TLX_JIT", "only"), ("TLX_PRERUN_REUSE", "0")]),
    ("c", &["-compile"], &[("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ("paranoid", &["-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN", "1"), ("TLX_PRERUN_REUSE", "0")]),
];

fn assert_matrix(case: &str, spec: &str, cfg: &str, expected_code: i32) {
    for (mode, args, env) in MATRIX {
        let (code, out) = run_spec(&format!("{case}-{mode}"), "M", spec, cfg, args, env);
        assert_eq!(code, expected_code, "{case} [{mode}] expected exit {expected_code}, got {code}:\n{out}");
    }
}

fn assert_backends(case: &str, spec: &str, cfg: &str, expected_code: i32) {
    for (mode, args, env) in BACKEND_MATRIX {
        let (code, out) = run_spec(&format!("{case}-{mode}"), "M", spec, cfg, args, env);
        assert_eq!(code, expected_code, "{case} [{mode}] expected exit {expected_code}, got {code}:\n{out}");
    }
}

/// All 9 upstream constant-level variant rows (plus recursive LET, unshared-arg
/// Row 4 controls, and multi-binder / `0..0` / `LAMBDA` / forwarded-thunk
/// perturbations) across `-tlc`, `-tlc -interp`, `-compile`, `-interp`, and
/// `TLX_PARANOID=1`.
#[test]
fn upstream_constant_keep_lazy_matrix_matches_tlc() {
    let header = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE x
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetUnsafe(tag, v) == v[tag]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V == VariantGetOrElse("A", Variant("B", CASE FALSE -> <<1>>), <<1, 2, 3>>)
VOk == VariantGetOrElse("A", Variant("B", <<1>>), <<1, 2, 3>>)
LenOf(s) == LET r[t \in {s}] == Len(t) IN r[s]
LenOfRec(s) == LET r[t \in {s}] == IF FALSE THEN r[t] ELSE Len(t) IN r[s]
LenAt(s) == LET r[t \in {1}] == Len(s) IN r[1]
LenAtRec(s) == LET r[t \in {1}] == IF FALSE THEN r[t] ELSE Len(s) IN r[1]
LenOfLambda(s) == [t \in {s} |-> Len(t)][s]
Mk(i, v) == [t \in {i} |-> v]
Mk3(a, b, v) == [p \in {a}, q \in {b} |-> v]
MkZero(v) == [t \in 0..0 |-> v]
ApplyMk(Op(_, _), i, v) == Op(i, v)
Id(z) == z
MkShared(s) == [t \in {Id(s)} |-> Len(s)]
OuterShared(s) == MkShared(s)[<<1, 2, 3>>]
MkUnused(a, s) == [t \in {a} |-> Len(s)]
PartialF == [k \in {1, 2} |-> CASE k = 1 -> 10]
GetDom(g) == [u \in {g[1]} |-> 0]
OuterDetach(s, f) == << f[1], GetDom([t \in {1} |-> s])[<<1, 2, 3>>], Len(s) >>[3]
"#;
    let footer = "\nNext == UNCHANGED x\nInv == x = 3\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let cases: &[(&str, &str, i32)] = &[
        // Row 1: recursive & non-recursive LET fn domain receives KeepLazy = true.
        ("row1-lenof", "Init == x = LenOf(V)", 0),
        ("row1-lenof-rec", "Init == x = LenOfRec(V)", 0),
        // Row 2: applied body receives caller strictness (KeepLazy = false).
        ("row2-lenat", "Init == x = LenAt(V)", 75),
        ("row2-lenat-rec", "Init == x = LenAtRec(V)", 75),
        // Row 3: LambdaFcn::apply receives caller strictness (KeepLazy = false).
        ("row3-lambda-body", "Init == x = [t \\in {1} |-> Len(V)][1]", 75),
        // Row 4: LambdaFcn domain receives KeepLazy = true (shared LazyValue param
        // or literal arg succeeds; unshared strict second V in arg position fails
        // per TLC's OPCODE_fa).
        ("row4-lambda-param", "Init == x = LenOfLambda(V)", 0),
        ("row4-lambda-dom-lit-arg", "Init == x = ([t \\in {V} |-> Len(t)])[<<1, 2, 3>>]", 0),
        ("row4-lambda-unshared-arg", "Init == x = [t \\in {V} |-> Len(t)][V]", 75),
        // Row 5: direct strict evaluation fails.
        ("row5-direct", "Init == x = Len(V)", 75),
        // Row 6: LET-bound function constructor applied strictly fails.
        ("row6-let-lambda", "Init == x = (LET f == [t \\in {1} |-> Len(V)] IN f[1])", 75),
        // Row 7: nested operator call returning a function constructor applied strictly.
        ("row7-variant-get-unsafe", "Init == x = Len(VariantGetUnsafe(\"A\", Variant(\"A\", V)))", 75),
        // Row 8: operator wrapper returning a function constructor applied strictly.
        ("row8-mk-applied", "Init == x = Len(Mk(1, V)[1])", 75),
        // Row 9: strict (unapplied) operator wrapper fails.
        ("row9-mk-strict", "Init == x = Mk(1, V)", 75),
        // Syntactic perturbations: multi-binder, 0..0 domain, LAMBDA wrapper,
        // unused-in-domain parameter vs. shared domain-and-body forwarding.
        ("pert-mk3-multi-binder", "Init == x = Len(Mk3(1, 2, V)[1, 2])", 75),
        ("pert-mk-zero-domain", "Init == x = Len(MkZero(V)[0])", 75),
        ("pert-lambda-wrapper", "Init == x = Len(ApplyMk(LAMBDA i, v : [t \\in {i} |-> v], 1, V)[1])", 75),
        ("pert-mk-unused-param", "Init == x = MkUnused(1, V)[1]", 75),
        ("pert-mk-shared-forward", "Init == x = MkShared(V)[<<1, 2, 3>>]", 0),
        ("pert-outer-shared-forward", "Init == x = OuterShared(V)", 0),
        ("pert-detach-shared-probe", "Init == x = OuterDetach(V, PartialF)", 0),
        ("pert-detach-shared-control", "Init == x = OuterDetach(V, <<10>>)", 0),
        // Non-failing Variant control cases succeed.
        ("ctrl-lenof-ok", "Init == x = LenOf(VOk)", 0),
        ("ctrl-lambda-ok", "Init == x = [t \\in {1} |-> Len(VOk)][1]", 0),
        ("ctrl-variant-get-unsafe-ok", "Init == x = Len(VariantGetUnsafe(\"A\", Variant(\"A\", VOk)))", 0),
        ("ctrl-mk-ok", "Init == x = Len(Mk(1, VOk)[1])", 0),
    ];

    for (name, init, expected) in cases {
        let spec = format!("{header}{init}{footer}");
        assert_matrix(name, &spec, cfg, *expected);
    }
}

/// State-dependent (`Next` / `Inv`) compiled-tier tests exercising `tlx-compile`
/// lowering directly (not constant-folded) across interpreter, closure, JIT, C,
/// and `TLX_PARANOID=1`.
#[test]
fn state_dependent_next_and_inv_keep_lazy_across_backends() {
    let header = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLES x, y
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetUnsafe(tag, v) == v[tag]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V(z) == VariantGetOrElse("A", Variant("B", CASE z = 99 -> <<1>>), <<1, 2, 3>>)
LenOf(s) == LET r[t \in {s}] == Len(t) IN r[s]
LenOfRec(s) == LET r[t \in {s}] == IF FALSE THEN r[t] ELSE Len(t) IN r[s]
LenAt(s) == LET r[t \in {1}] == Len(s) IN r[1]
LenAtRec(s) == LET r[t \in {1}] == IF FALSE THEN r[t] ELSE Len(s) IN r[1]
LenOfLambda(s) == [t \in {s} |-> Len(t)][s]
Mk(i, v) == [t \in {i} |-> v]
Mk3(a, b, v) == [p \in {a}, q \in {b} |-> v]
MkZero(v) == [t \in 0..0 |-> v]
ApplyMk(Op(_, _), i, v) == Op(i, v)
Id(z) == z
MkShared(s) == [t \in {Id(s)} |-> Len(s)]
MkUnused(a, s) == [t \in {a} |-> Len(s)]
Init == x = 0 /\ y = 0
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let next_cases: &[(&str, &str, &str, i32)] = &[
        ("next-row1", "Next == x' = LenOf(V(y)) /\\ y' = y", "Inv == x \\in {0, 3}", 0),
        ("next-row1-rec", "Next == x' = LenOfRec(V(y)) /\\ y' = y", "Inv == x \\in {0, 3}", 0),
        ("next-row2", "Next == x' = LenAt(V(y)) /\\ y' = y", "Inv == TRUE", 75),
        ("next-row2-rec", "Next == x' = LenAtRec(V(y)) /\\ y' = y", "Inv == TRUE", 75),
        ("next-row3", "Next == x' = [t \\in {1} |-> Len(V(y))][1] /\\ y' = y", "Inv == TRUE", 75),
        ("next-row4-param", "Next == x' = LenOfLambda(V(y)) /\\ y' = y", "Inv == x \\in {0, 3}", 0),
        ("next-row4-lit-arg", "Next == x' = ([t \\in {V(y)} |-> Len(t)])[<<1, 2, 3>>] /\\ y' = y", "Inv == x \\in {0, 3}", 0),
        ("next-row4-unshared", "Next == x' = [t \\in {V(y)} |-> Len(t)][V(y)] /\\ y' = y", "Inv == TRUE", 75),
        ("next-row6", "Next == x' = (LET f == [t \\in {1} |-> Len(V(y))] IN f[1]) /\\ y' = y", "Inv == TRUE", 75),
        ("next-row7", "Next == x' = Len(VariantGetUnsafe(\"A\", Variant(\"A\", V(y)))) /\\ y' = y", "Inv == TRUE", 75),
        ("next-row8", "Next == x' = Len(Mk(1, V(y))[1]) /\\ y' = y", "Inv == TRUE", 75),
        ("next-row9", "Next == (Mk(1, V(y)) = Mk(1, V(y))) /\\ x' = 1 /\\ y' = y", "Inv == TRUE", 75),
        ("next-mk3", "Next == x' = Len(Mk3(1, 2, V(y))[1, 2]) /\\ y' = y", "Inv == TRUE", 75),
        ("next-mk-zero", "Next == x' = Len(MkZero(V(y))[0]) /\\ y' = y", "Inv == TRUE", 75),
        ("next-lambda-mk", "Next == x' = Len(ApplyMk(LAMBDA i, v : [t \\in {i} |-> v], 1, V(y))[1]) /\\ y' = y", "Inv == TRUE", 75),
        ("next-mk-unused", "Next == x' = MkUnused(1, V(y))[1] /\\ y' = y", "Inv == TRUE", 75),
        ("next-mk-shared", "Next == x' = MkShared(V(y))[<<1, 2, 3>>] /\\ y' = y", "Inv == x \\in {0, 3}", 0),
        // Partial function constructor: applied point succeeds, whole equality fails.
        ("next-partial-app", "Next == x' = [t \\in {1, 2} |-> CASE t = 1 -> y + 10][1] /\\ y' = y", "Inv == x \\in {0, 10}", 0),
        (
            "next-partial-let-multi-app",
            "Next == x' = (LET f == [t \\in {1, 2} |-> CASE t = 1 -> y + 10] IN IF f[1] = 10 THEN f[1] ELSE 0) /\\ y' = y",
            "Inv == x \\in {0, 10}",
            0,
        ),
        (
            "next-partial-eq-fails",
            "Next == x' = (IF (LET f == [t \\in {1, 2} |-> CASE t = 1 -> y + 10] IN f = f) THEN 1 ELSE 0) /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        // Invariant-position check (not constant-folded).
        ("inv-row1", "Next == UNCHANGED <<x, y>>", "Inv == LenOf(V(y)) = 3", 0),
        ("inv-row2", "Next == UNCHANGED <<x, y>>", "Inv == LenAt(V(y)) = 3", 75),
        ("inv-row7", "Next == UNCHANGED <<x, y>>", "Inv == Len(VariantGetUnsafe(\"A\", Variant(\"A\", V(y)))) = 3", 75),
        ("inv-row8", "Next == UNCHANGED <<x, y>>", "Inv == Len(Mk(1, V(y))[1]) = 3", 75),
        ("inv-mk-shared", "Next == UNCHANGED <<x, y>>", "Inv == MkShared(V(y))[<<1, 2, 3>>] = 3", 0),
    ];

    for (name, next, inv, expected) in next_cases {
        let spec = format!("{header}{next}\n{inv}\n====\n");
        assert_backends(name, &spec, cfg, *expected);
    }
}

/// Chained `KeepLazy`, per-key memo isolation, module-level/LET recursive
/// functions, and syntactic-perturbation invariance (multi-binder, tuple-binder,
/// conditional receiver, non-set domain, and EXCEPT on lazy functions).
#[test]
fn chained_keep_lazy_memo_isolation_and_perturbations() {
    let header = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLES x, y
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V(z) == VariantGetOrElse("A", Variant("B", CASE z = 99 -> <<1>>), <<1, 2, 3>>)
TupleLen(s) == LET r[<<a, b>> \in {<<s, 1>>}] == IF FALSE THEN r[<<a, b>>] ELSE Len(a) IN r[<<s, 1>>]
ModRec[t \in {VariantGetOrElse("A", Variant("B", CASE FALSE -> <<1>>), <<1, 2, 3>>)}] == IF FALSE THEN ModRec[t] ELSE Len(t)
Init == x = 0 /\ y = 0
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let cases: &[(&str, &str, &str, i32)] = &[
        // Nested chained application propagates outer KeepLazy = true through `[...][1]`.
        (
            "chained-nested-app",
            "Next == x' = (([t \\in {1} |-> [u \\in {\"A\", \"B\"} |-> CASE u = \"A\" -> y + 10]])[1])[\"A\"] /\\ y' = y",
            "Inv == x \\in {0, 10}",
            0,
        ),
        (
            "chained-variant-under-outer-app",
            "Next == x' = (([t \\in {1} |-> VariantGetOrElse(\"A\", ([u \\in {1} |-> Variant(\"B\", CASE y = 99 -> <<1>>)])[1], <<1, 2, 3>>)])[1])[1] /\\ y' = y",
            "Inv == x \\in {0, 1}",
            0,
        ),
        // Memo reuse across keep_lazy = true then keep_lazy = false MUST fail on the strict read.
        (
            "memo-rec-lazy-then-strict-fcn",
            "Next == (LET r[t \\in {1}] == IF FALSE THEN r[t] ELSE [u \\in {\"A\", \"B\"} |-> CASE u = \"A\" -> y + 1] IN (r[1])[\"A\"] = 1 /\\ r[1] = r[1]) /\\ x' = 1 /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "memo-lambda-lazy-then-strict-fcn",
            "Next == (LET f == [t \\in {1} |-> [u \\in {\"A\", \"B\"} |-> CASE u = \"A\" -> y + 1]] IN (f[1])[\"A\"] = 1 /\\ f[1] = f[1]) /\\ x' = 1 /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "memo-rec-lazy-then-strict-concrete",
            "Next == (LET r[t \\in {1}] == IF FALSE THEN r[t] ELSE Len(V(y)) IN ([u \\in {r[1]} |-> 99])[3] = 99 /\\ r[1] = 3) /\\ x' = 1 /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        // Module-level and LET recursive function lazy-domain vs strict-domain.
        ("mod-rec-app-ok", "Next == x' = ModRec[<<1, 2, 3>>] /\\ y' = y", "Inv == x \\in {0, 3}", 0),
        ("mod-rec-eq-fail", "Next == (ModRec = ModRec) /\\ x' = 1 /\\ y' = y", "Inv == TRUE", 75),
        (
            "let-rec-app-then-eq-fail",
            "Next == (LET r[t \\in {V(y)}] == IF FALSE THEN r[t] ELSE Len(t) IN r[<<1, 2, 3>>] = 3 /\\ r = r) /\\ x' = 1 /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        // Multi-binder, tuple-binder, conditional receiver, non-set domain, and EXCEPT.
        (
            "multi-binder-strict-fail",
            "Next == x' = [a \\in {1}, b \\in {2} |-> Len(V(y))][1, 2] /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "multi-binder-partial-ok",
            "Next == x' = [a \\in {1, 2}, b \\in {1, 2} |-> CASE a = 1 /\\ b = 2 -> y + 7][1, 2] /\\ y' = y",
            "Inv == x \\in {0, 7}",
            0,
        ),
        ("tuple-binder-rec-ok", "Next == x' = TupleLen(V(y)) /\\ y' = y", "Inv == x \\in {0, 3}", 0),
        (
            "tuple-binder-lambda-partial-ok",
            "Next == x' = [<<a, b>> \\in {<<1, 2>>, <<3, 4>>} |-> CASE a = 1 -> y + b][<<1, 2>>] /\\ y' = y",
            "Inv == x \\in {0, 2}",
            0,
        ),
        (
            "conditional-receiver-partial-ok",
            "Next == x' = (IF y = 0 THEN [t \\in {1, 2} |-> CASE t = 1 -> y + 10] ELSE [t \\in {1, 2} |-> 0])[1] /\\ y' = y",
            "Inv == x \\in {0, 10}",
            0,
        ),
        ("non-set-domain-fail", "Next == x' = [t \\in y + 42 |-> 1][1] /\\ y' = y", "Inv == TRUE", 75),
        (
            "except-lazy-fcn-strict-fail",
            "Next == x' = (LET r[t \\in {1, 2}] == IF FALSE THEN r[t] ELSE Len(V(y)) IN ([r EXCEPT ![2] = 99])[1]) /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "except-lazy-fcn-chained-ok",
            "Next == x' = (LET r[t \\in {1, 2}] == IF FALSE THEN r[t] ELSE [u \\in {\"A\", \"B\"} |-> CASE u = \"A\" -> y + 5] IN (([r EXCEPT ![2] = 99])[1])[\"A\"]) /\\ y' = y",
            "Inv == x \\in {0, 5}",
            0,
        ),
        (
            "except-lambda-chained-ok",
            "Next == x' = (LET f == [t \\in {1, 2} |-> [u \\in {\"A\", \"B\"} |-> CASE u = \"A\" -> y + 5]] IN (([f EXCEPT ![2] = 99])[1])[\"A\"]) /\\ y' = y",
            "Inv == x \\in {0, 5}",
            0,
        ),
    ];

    for (name, next, inv, expected) in cases {
        let spec = format!("{header}{next}\n{inv}\n====\n");
        assert_matrix(name, &spec, cfg, *expected);
    }
}

/// Action-level `FnApp` (`[t \in S |-> y' = ...][arg]` and `ENABLED`) must
/// evaluate binder domains under `KeepLazy = true` while preserving caller
/// strictness for arguments and action bodies across both `-interp` and
/// `-compile` (including `-tlc` and `TLX_PARANOID=1`).
#[test]
fn action_level_fn_app_propagates_keep_lazy_to_domains() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // Invariant violation at y = 5 (exit 12, 6 distinct states): domain is
    // `DOMAIN [k \in {1, 2} |-> CASE k = 1 -> y]`, which must stay lazy so
    // `k = 2` is not evaluated.
    let violation_spec = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Next == y < 20 /\ [t \in DOMAIN [k \in {1, 2} |-> CASE k = 1 -> y] |-> y' = y + 1][1]
Inv == y < 5
====
"#;
    for (mode, args, env) in MATRIX {
        let (code, out) = run_spec(&format!("action-viol-{mode}"), "M", violation_spec, cfg, args, env);
        assert_eq!(code, 12, "action-viol [{mode}] expected exit 12, got {code}:\n{out}");
        assert!(out.contains("6 distinct states found"), "action-viol [{mode}] expected 6 distinct states:\n{out}");
    }

    // Safe version (`Inv == y <= 20`): exit 0, 21 distinct states across all backends.
    let safe_spec = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Next == y < 20 /\ [t \in DOMAIN [k \in {1, 2} |-> CASE k = 1 -> y] |-> y' = y + 1][1]
Inv == y <= 20
====
"#;
    for (mode, args, env) in BACKEND_MATRIX {
        let (code, out) = run_spec(&format!("action-safe-{mode}"), "M", safe_spec, cfg, args, env);
        assert_eq!(code, 0, "action-safe [{mode}] expected exit 0, got {code}:\n{out}");
        assert!(out.contains("21 distinct states found"), "action-safe [{mode}] expected 21 distinct states:\n{out}");
    }

    // Variant domain `{V(y)}` in action `FnApp`, shared `LazyValue` param in
    // action `FnApp`, guard-only and branching action `FnApp`, `ENABLED`, and
    // strict arg / body failure controls.
    let header = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE y
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V(z) == VariantGetOrElse("A", Variant("B", CASE z = 99 -> <<1>>), <<1, 2, 3>>)
StepShared(s) == [t \in {s} |-> y' = y + Len(t)][s]
GuardShared(s) == [t \in {s} |-> Len(t) = 3][s]
Init == y = 0
"#;
    let action_cases: &[(&str, &str, &str, i32)] = &[
        ("action-variant-lit-arg", "Next == y < 6 /\\ [t \\in {V(y)} |-> y' = y + Len(t)][<<1, 2, 3>>]", "Inv == y <= 6", 0),
        ("action-variant-shared-param", "Next == y < 6 /\\ StepShared(V(y))", "Inv == y <= 6", 0),
        ("action-guard-shared-param", "Next == y < 6 /\\ GuardShared(V(y)) /\\ y' = y + 3", "Inv == y <= 6", 0),
        (
            "action-guard-only-keep-lazy",
            "Next == y < 5 /\\ ([t \\in DOMAIN [k \\in {1, 2} |-> CASE k = 1 -> y] |-> t = 1])[1] /\\ y' = y + 1",
            "Inv == y <= 5",
            0,
        ),
        (
            "action-branching-guard-keep-lazy",
            "Next == y < 5 /\\ ([t \\in DOMAIN [k \\in {1, 2} |-> CASE k = 1 -> y] |-> (t = 1 \\/ t = 2)])[1] /\\ y' = y + 1",
            "Inv == y <= 5",
            0,
        ),
        (
            "action-enabled-keep-lazy",
            "Next == y < 5 /\\ y' = y + 1",
            "Inv == ENABLED ([t \\in DOMAIN [k \\in {1, 2} |-> CASE k = 1 -> y] |-> y' = y + 1][1])",
            0,
        ),
        ("member-hir-fn-app-keep-lazy", "Next == y < 5 /\\ y' = y + 1", "Inv == 1 \\in [t \\in {V(y)} |-> {1}][<<1, 2, 3>>]", 0),
        (
            "action-guard-already-assigned-primed",
            "Next == y < 5 /\\ y' = y + 1 /\\ [t \\in {V(y)} |-> y' = y + 1][<<1, 2, 3>>]",
            "Inv == y <= 5",
            0,
        ),
        // Caller strictness preserved for action `FnApp` arguments and bodies.
        ("action-strict-arg-fail", "Next == y < 6 /\\ [t \\in {V(y)} |-> y' = y + Len(t)][V(y)]", "Inv == TRUE", 75),
        ("action-strict-body-fail", "Next == y < 6 /\\ [t \\in {1} |-> y' = y + Len(V(y))][1]", "Inv == TRUE", 75),
    ];

    for (name, next, inv, expected) in action_cases {
        let spec = format!("{header}{next}\n{inv}\n====\n");
        assert_matrix(name, &spec, cfg, *expected);
    }

    // Active-frame sharing across prior assignments (both conjunct orders),
    // forwarded parameters, compiled guard-only sharing, branch isolation,
    // two-branch active-frame sharing, and primed-read isolation.
    let two_var_header = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLES x, y
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V(z) == VariantGetOrElse("A", Variant("B", CASE z = 99 -> <<1>>), <<1, 2, 3>>)
Init == x = 0 /\ y = 0
"#;

    // Both conjunct orders: `x' = x + 1` before AND after `[t \in {s} |-> ...][s]`
    // must reach `x = 3 /\ y = 9` (exit 12, 4 distinct states) across all modes.
    for (name, step_def) in [
        ("assign-before-shared", "StepShared(s) == x' = x + 1 /\\ [t \\in {s} |-> y' = y + Len(t)][s]"),
        ("assign-after-shared", "StepShared(s) == [t \\in {s} |-> y' = y + Len(t)][s] /\\ x' = x + 1"),
        ("forwarded-assign-before-shared", "Inner(u) == [t \\in {u} |-> y' = y + Len(t)][u]\nStepShared(s) == x' = x + 1 /\\ Inner(s)"),
    ] {
        let spec = format!("{two_var_header}{step_def}\nNext == x < 5 /\\ StepShared(V(y))\nInv == y < 9\n====\n");
        for (mode, args, env) in MATRIX {
            let (code, out) = run_spec(&format!("{name}-{mode}"), "M", &spec, cfg, args, env);
            assert_eq!(code, 12, "{name} [{mode}] expected exit 12, got {code}:\n{out}");
            assert!(out.contains("4 distinct states found"), "{name} [{mode}] expected 4 distinct states:\n{out}");
        }
    }

    // Compiled guard-only shared param after prior assignment across all backends.
    let guard_before_spec = format!(
        "{two_var_header}GuardShared(s) == x' = x + 1 /\\ [t \\in {{s}} |-> Len(t) = 3][s] /\\ y' = y + 3\nNext == x < 5 /\\ GuardShared(V(y))\nInv == y < 9\n====\n"
    );
    for (mode, args, env) in BACKEND_MATRIX {
        let (code, out) = run_spec(&format!("guard-before-shared-{mode}"), "M", &guard_before_spec, cfg, args, env);
        assert_eq!(code, 12, "guard-before-shared [{mode}] expected exit 12, got {code}:\n{out}");
        assert!(out.contains("4 distinct states found"), "guard-before-shared [{mode}] expected 4 distinct states:\n{out}");
    }

    // Independent branches stay isolated: Branch 1 caches `s` in its frame after
    // `x' = 1`, while Branch 2 (`x' = 2`) must not inherit Branch 1's cached value
    // on a strict `Len(s)` read (exit 75, matching TLC).
    let branch_iso_spec = format!(
        "{two_var_header}StepBranch(s) ==\n  \\/ (x' = 1 /\\ [t \\in {{s}} |-> y' = y + Len(t)][s])\n  \\/ (x' = 2 /\\ y' = Len(s))\nNext == x = 0 /\\ StepBranch(V(y))\nInv == y <= 10\n====\n"
    );
    assert_matrix("branch-isolation-strict-fail", &branch_iso_spec, cfg, 75);

    // Two independent branches that each evaluate `{s}` then `[s]` both share
    // within their own active frame (exit 0, 3 distinct states, matching TLC).
    let two_branch_ok_spec = format!(
        "{two_var_header}StepTwo(s) ==\n  \\/ (x' = 1 /\\ [t \\in {{s}} |-> y' = y + Len(t)][s])\n  \\/ (x' = 2 /\\ [t \\in {{s}} |-> y' = y + Len(t) + 1][s])\nNext == x = 0 /\\ StepTwo(V(y))\nInv == y <= 10\n====\n"
    );
    for (mode, args, env) in MATRIX {
        let (code, out) = run_spec(&format!("two-branches-both-shared-{mode}"), "M", &two_branch_ok_spec, cfg, args, env);
        assert_eq!(code, 0, "two-branches-both-shared [{mode}] expected exit 0, got {code}:\n{out}");
        assert!(out.contains("3 distinct states found"), "two-branches-both-shared [{mode}] expected 3 distinct states:\n{out}");
    }

    // Primed reads stay isolated from active-frame unprimed sharing.
    let primed_mix_spec = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLES x, y, z
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V(w) == VariantGetOrElse("A", Variant("B", CASE w = 99 -> <<1>>), <<1, 2, 3>>)
StepMix(a, s) == x' = x + 1 /\ y' = a' /\ [t \in {s} |-> z' = z + Len(t)][s]
Init == x = 0 /\ y = 0 /\ z = 0
Next == x < 3 /\ StepMix(x, V(z))
Inv == y = x /\ z <= 9
====
"#;
    for (mode, args, env) in MATRIX {
        let (code, out) = run_spec(&format!("primed-unprimed-mix-{mode}"), "M", primed_mix_spec, cfg, args, env);
        assert_eq!(code, 0, "primed-unprimed-mix [{mode}] expected exit 0, got {code}:\n{out}");
        assert!(out.contains("4 distinct states found"), "primed-unprimed-mix [{mode}] expected 4 distinct states:\n{out}");
    }

    // Branching recursive function crossing `MAX_LAZY_MEMO_ENTRIES` (301*301 =
    // 90,601 > 65,536 points) must complete via FIFO eviction without
    // exponential blowup (`Paths[300, 300] = 257`).
    let grid_spec = r#"---- MODULE Grid ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Paths[i, j \in 0..N] == IF i = 0 \/ j = 0 THEN 1
                        ELSE (Paths[i - 1, j] + Paths[i, j - 1]) % 1009
Init == x = Paths[N, N]
Next == UNCHANGED x
Inv == x = 257
====
"#;
    let grid_cfg = "CONSTANT N = 300\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (code, out) = run_spec("grid-fifo-tlc-interp", "Grid", grid_spec, grid_cfg, &["-tlc", "-interp"], &[]);
    assert_eq!(code, 0, "grid-fifo-tlc-interp expected exit 0, got {code}:\n{out}");
    assert!(out.contains("1 distinct states found"), "grid-fifo-tlc-interp expected 1 distinct state:\n{out}");

    // Interval `FnConstruct` inside a `KeepLazy` receiver: `(<<9>> \o V)[1]`
    // keeps `V` lazy (exit 0), `(<<1>> \o [p \in 1..n |-> CASE p = 1 -> 10])[1]`
    // forces the concatenated sequence strictly (exit 75), and applying a
    // partial interval `FnConstruct` directly stays lazy on unused points (exit 0).
    let concat_lazy_spec = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE y
Variant(tag, val) == [k \in {tag} |-> val]
VariantGetOrElse(tag, v, default) == IF tag \in DOMAIN v THEN v[tag] ELSE default
V(z) == VariantGetOrElse("A", Variant("B", CASE z = 99 -> <<1>>), <<1, 2, 3>>)
Init == y = 1
Next == y < 3 /\ y' = y + (<<9>> \o V(y))[2]
Inv == y <= 3
====
"#;
    assert_matrix("concat-keep-lazy-variant-ok", concat_lazy_spec, cfg, 0);

    let concat_partial_fail_spec = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE y
Init == y = 2
Next == y < 4 /\ y' = (<<1>> \o [p \in 1..y |-> CASE p = 1 -> 10])[1]
Inv == TRUE
====
"#;
    assert_matrix("concat-partial-interval-fn-fail", concat_partial_fail_spec, cfg, 75);

    let partial_interval_app_spec = r#"---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE y
Init == y = 2
Next == y < 4 /\ y' = ([p \in 1..y |-> CASE p = 1 -> <<y + 1>>])[1][1]
Inv == y <= 4
====
"#;
    assert_matrix("partial-interval-fn-app-keep-lazy-ok", partial_interval_app_spec, cfg, 0);
}

/// Reflexive `Arc::ptr_eq` value-comparison shortcuts must still force nested
/// lazy functions/sets when a container is cloned into both operands (e.g. by
/// `CHOOSE` removal in a recursive operator or a `LET` equality). Covers all
/// nine upstream variant rows, container-family and syntactic perturbations,
/// plus passing controls across both mode and backend matrices.
#[test]
fn reflexive_container_self_comparison_forces_nested_lazy_values() {
    let header = r#"---- MODULE M ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
RECURSIVE R(_, _)
R(v, S) == IF S = {} THEN v ELSE R(v, S \ {CHOOSE y \in S : TRUE})
RECURSIVE R3(_, _, _)
R3(v, k, S) == IF S = {} THEN v[k] ELSE R3(v, k, S \ {CHOOSE y \in S : TRUE})
F == [i \in {1} |-> <<1>>[2]]
F_ok == [i \in {1} |-> <<1, 2>>[2]]
Init == x = 0
Next == x < 2 /\ x' = x + 1
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cases: &[(&str, &str, i32)] = &[
        // Upstream nine variant rows.
        ("row1-tuple-tuple", "Inv == R(<<TRUE>>, {{<<F>>}})[1]", 75),
        ("row2-fcn-tuple", "Inv == R(<<TRUE>>, {{F}})[1]", 75),
        ("row3-fcn", "Inv == R(<<TRUE>>, {F})[1]", 75),
        ("row4-tuple", "Inv == R(<<TRUE>>, {<<F>>})[1]", 75),
        ("row5-state-dependent", "Inv == R(<<x = x>>, {{<<F>>}})[1]", 75),
        ("row6-record-result", "Inv == R([a |-> TRUE], {{<<F>>}}).a", 75),
        ("row7-head", "Inv == Head(R(<<TRUE>>, {{<<F>>}}))", 75),
        ("row8-equality", "Inv == R(<<TRUE>>, {{<<F>>}}) = <<TRUE>>", 75),
        ("row9-boolean-receiver", "Inv == R(TRUE, {{<<F>>}})", 75),
        // Container-family and syntactic perturbations.
        ("pert-record", "Inv == R(<<TRUE>>, {{[a |-> F]}})[1]", 75),
        ("pert-fcn-enumerated", "Inv == R(<<TRUE>>, {{(1 :> F)}})[1]", 75),
        ("pert-fcn-zero", "Inv == R(<<TRUE>>, {{(0 :> F)}})[1]", 75),
        ("pert-nested-3-tuple", "Inv == R(<<TRUE>>, {{<<1, <<F>>, TRUE>>}})[1]", 75),
        ("pert-let-tuple-eq", "Inv == (LET t == <<F>> IN IF t = t THEN <<TRUE>> ELSE <<FALSE>>)[1]", 75),
        ("pert-let-record-eq", "Inv == (LET r == [a |-> F] IN IF r = r THEN <<TRUE>> ELSE <<FALSE>>)[1]", 75),
        ("pert-let-fcn-eq", "Inv == (LET f == (1 :> F) IN IF f = f THEN <<TRUE>> ELSE <<FALSE>>)[1]", 75),
        ("pert-r3", "Inv == R3(<<TRUE>>, 1, {{<<F>>}})", 75),
        ("pert-zero-zero-indexed", "Inv == [j \\in 0..0 |-> R(TRUE, {{<<F>>}})][0]", 75),
        // Passing controls with a non-failing body.
        ("ctrl-tuple", "Inv == R(<<TRUE>>, {{<<F_ok>>}})[1]", 0),
        ("ctrl-record", "Inv == R(<<TRUE>>, {{[a |-> F_ok]}})[1]", 0),
        ("ctrl-fcn", "Inv == R(<<TRUE>>, {{(1 :> F_ok)}})[1]", 0),
        ("ctrl-let-tuple-eq", "Inv == (LET t == <<F_ok>> IN IF t = t THEN <<TRUE>> ELSE <<FALSE>>)[1]", 0),
    ];

    for (name, inv, expected) in cases {
        let spec = format!("{header}{inv}\n====\n");
        assert_matrix(name, &spec, cfg, *expected);
        assert_backends(name, &spec, cfg, *expected);
    }
}

/// `ops::subseteq` must match TLC's lazy `IntervalValue.isSubsetEq` (no 32-bit
/// `size()` check) and `SubsetValue.isSubsetEq` (direct delegation to
/// `A \subseteq B` on `(SUBSET A) \subseteq (SUBSET B)`, while non-`SUBSET` RHS
/// still materializes `A` via `SubsetValue.elements()`) across `-tlc`, default
/// mode, `-interp`, `-compile`, and `TLX_PARANOID=1`.
#[test]
fn subseteq_interval_and_subset_parity_across_modes() {
    let header = r#"---- MODULE M ----
EXTENDS Integers
VARIABLE y
Init == y = 0
Next == y < 2 /\ y' = y + 1
FailFilter == {k \in SUBSET {1} : IF k = {} THEN TRUE ELSE 1 \div 0 = 0}
UnnormA == {{2}} \cup SUBSET {1}
FailOnEmptyB == {s \in SUBSET {1, 2} : IF s = {} THEN 1 \div 0 = 0 ELSE FALSE}
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let const_cases: &[(&str, &str, i32)] = &[
        ("interval-huge-self", "Inv == (-2000000000..2000000000) \\subseteq (-2000000000..2000000000)", 0),
        ("interval-max-plus-one", "Inv == (0..2147483647) \\subseteq (-1..2147483647)", 0),
        ("interval-huge-false", "Inv == ~((0..2147483647) \\subseteq (0..0))", 0),
        ("interval-empty-in-huge", "Inv == (1..0) \\subseteq (-2000000000..2000000000)", 0),
        ("interval-small-in-huge", "Inv == (1..5) \\subseteq (-2000000000..2000000000)", 0),
        ("subset-fail-filter", "Inv == ~((SUBSET FailFilter) \\subseteq (SUBSET {}))", 0),
        ("subset-fail-filter-non-subset-rhs", "Inv == (SUBSET FailFilter) \\subseteq { {} }", 75),
        ("subset-max-set-size", "Inv == ~((SUBSET ((1..1001) \\X (1..1001))) \\subseteq (SUBSET {}))", 0),
        ("subset-incomparable-eager", "Inv == (SUBSET ({x \\in {1} : TRUE} \\cup {\"a\"})) \\subseteq (SUBSET {})", 75),
        ("subset-incomparable-lazy", "Inv == ~((SUBSET (SUBSET {1} \\cup {\"a\"})) \\subseteq (SUBSET {}))", 0),
        ("subset-norm-order", "Inv == ~((SUBSET UnnormA) \\subseteq (SUBSET FailOnEmptyB))", 0),
        ("subset-nested-30-ok", "Inv == (SUBSET (SUBSET (1..30))) \\subseteq (SUBSET (SUBSET (1..31)))", 0),
        ("subset-nested-30-false", "Inv == ~((SUBSET (SUBSET (1..30))) \\subseteq (SUBSET {}))", 0),
        ("subset-nested-prod-30-false", "Inv == ~((SUBSET (SUBSET ((1..5) \\X (1..6)))) \\subseteq (SUBSET {}))", 0),
        ("subset-nested-31-ok", "Inv == (SUBSET (SUBSET (1..31))) \\subseteq (SUBSET (SUBSET (1..31)))", 0),
        ("subset-nested-31-non-subset-rhs", "Inv == (SUBSET (SUBSET (1..31))) \\subseteq { {} }", 75),
        ("subset-non-enumerable", "Inv == (SUBSET Int) \\subseteq (SUBSET Int)", 75),
        ("subset-fast-large", "Inv == (SUBSET (1..25)) \\subseteq (SUBSET (1..30))", 0),
    ];
    for (name, inv, expected) in const_cases {
        let spec = format!("{header}{inv}\n====\n");
        assert_matrix(name, &spec, cfg, *expected);
    }

    // State-dependent variants exercise compiled lowering (not constant-folded).
    let dyn_cases: &[(&str, &str, i32)] = &[
        ("dyn-interval-huge", "Inv == ((-2000000000 + y)..2000000000) \\subseteq (-2000000000..2000000000)", 0),
        ("dyn-interval-huge-false", "Inv == ~(((0 + y)..2147483647) \\subseteq (0..0))", 0),
        ("dyn-interval-small-in-huge", "Inv == ((1 + y)..(5 + y)) \\subseteq (-2000000000..2000000000)", 0),
        (
            "dyn-subset-fail-filter",
            "Inv == ~((SUBSET {k \\in SUBSET {y} : IF k = {} THEN TRUE ELSE 1 \\div 0 = 0}) \\subseteq (SUBSET {}))",
            0,
        ),
        (
            "dyn-subset-fail-filter-non-subset-rhs",
            "Inv == (SUBSET {k \\in SUBSET {y} : IF k = {} THEN TRUE ELSE 1 \\div 0 = 0}) \\subseteq { {} }",
            75,
        ),
        (
            "dyn-subset-norm-order",
            "Inv == ~((SUBSET ({{y + 2}} \\cup SUBSET {y + 1})) \\subseteq (SUBSET {s \\in SUBSET {y + 1, y + 2} : IF s = {} THEN 1 \\div 0 = 0 ELSE FALSE}))",
            0,
        ),
        ("dyn-subset-fast-large", "Inv == (SUBSET ((1 + y)..(25 + y))) \\subseteq (SUBSET (1..30))", 0),
    ];
    for (name, inv, expected) in dyn_cases {
        let spec = format!("{header}{inv}\n====\n");
        assert_backends(name, &spec, cfg, *expected);
    }
}

/// `r.field` (`ops::field`) must materialize `LazyFcn` receivers across their
/// entire domain (TLC `OPCODE_rs` `toFcnRcd()`) even under an enclosing
/// `KeepLazy` subscript, while `Value::Record` receivers still leave unselected
/// lazy fields unforced.
#[test]
fn field_materializes_lazy_fcn_receivers_across_modes() {
    let header = r#"---- MODULE M ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let const_cases: &[(&str, &str, &str, i32)] = &[
        ("field-lazy-string-dom", "Next == x' = ([k \\in STRING |-> 42]).b /\\ y' = y", "Inv == TRUE", 75),
        (
            "field-lazy-cup-partial",
            "Next == x' = ([k \\in ({\"a\"} \\cup {\"b\"}) |-> IF k = \"b\" THEN 42 ELSE 1 \\div 0]).b /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "field-lazy-filter-cup-partial",
            "Next == x' = ([k \\in ({\"a\"} \\cup {s \\in {\"b\"} : TRUE}) |-> IF k = \"b\" THEN 42 ELSE 1 \\div 0]).b /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "field-lazy-under-keeplazy-sub",
            "Next == x' = (([k \\in {\"a\", \"b\"} |-> IF k = \"b\" THEN <<42>> ELSE 1 \\div 0]).b)[1] /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "field-lazy-later-key-fails",
            "Next == x' = (([k \\in {\"b\", \"c\"} |-> IF k = \"b\" THEN <<42>> ELSE 1 \\div 0]).b)[1] /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "field-rec-fcn-partial",
            "Next == x' = (LET f[k \\in {\"a\", \"b\"}] == IF k = \"b\" THEN <<42>> ELSE 1 \\div 0 IN f.b)[1] /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "field-except-lazy-still-fails",
            "Next == x' = (([[k \\in {\"a\", \"b\"} |-> IF k = \"b\" THEN <<42>> ELSE 1 \\div 0] EXCEPT ![\"b\"] = <<99>>]).b)[1] /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "field-except-total-ok",
            "Next == x' = (([[k \\in {\"a\", \"b\"} |-> IF k = \"b\" THEN <<1>> ELSE <<0>>] EXCEPT ![\"b\"] = <<42>>]).b)[1] /\\ y' = y",
            "Inv == x \\in {0, 42}",
            0,
        ),
        (
            "field-record-literal-keeplazy-ok",
            "Next == x' = (([a |-> [k \\in {1} |-> 1 \\div 0], b |-> <<42>>]).b)[1] /\\ y' = y",
            "Inv == x \\in {0, 42}",
            0,
        ),
        (
            "field-record-literal-lazy-selected-ok",
            "Next == x' = (([a |-> [k \\in {1} |-> 1 \\div 0], b |-> [t \\in {1, 2} |-> IF t = 1 THEN 42 ELSE 1 \\div 0]]).b)[1] /\\ y' = y",
            "Inv == x \\in {0, 42}",
            0,
        ),
    ];
    for (name, next, inv, expected) in const_cases {
        let spec = format!("{header}{next}\n{inv}\n====\n");
        assert_matrix(name, &spec, cfg, *expected);
    }

    // State-dependent variants across interp, closure, JIT, C, and paranoid.
    let dyn_cases: &[(&str, &str, &str, i32)] = &[
        ("dyn-field-lazy-string", "Next == x' = ([k \\in STRING |-> y + 42]).b /\\ y' = y", "Inv == TRUE", 75),
        (
            "dyn-field-lazy-keeplazy",
            "Next == x' = (([k \\in {\"a\", \"b\"} |-> IF k = \"b\" THEN <<y + 42>> ELSE 1 \\div y]).b)[1] /\\ y' = y",
            "Inv == TRUE",
            75,
        ),
        (
            "dyn-field-record-keeplazy-ok",
            "Next == x' = (([a |-> [k \\in {1} |-> 1 \\div y], b |-> <<y + 42>>]).b)[1] /\\ y' = y",
            "Inv == x \\in {0, 42}",
            0,
        ),
    ];
    for (name, next, inv, expected) in dyn_cases {
        let spec = format!("{header}{next}\n{inv}\n====\n");
        assert_backends(name, &spec, cfg, *expected);
    }
}

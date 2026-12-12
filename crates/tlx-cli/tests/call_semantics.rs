//! Regression tests for Structural Issue #2:
//! - S-1: User modules named after bundled modules (`Bitwise.tla`) vs. real
//!   strict bundled overrides (`EXTENDS Bitwise` with `shiftR(1 \div 0, 0)`).
//! - C-1: Preserving `Scope::Single` across `LET` definitions in mixed-mode
//!   host-region memoization (`MixedLetScopeMemoBug`).
//! - C-2: Preserving lexical closures for parameterized `LET` operator
//!   arguments (`LetHigherOrderClosureBug`).
//! - E-5: Unwrapping call-by-name `Local` parameters and `LET` in `UNCHANGED`
//!   (`UnchangedParamTuple`).

use std::time::Duration;

fn run_spec(tag: &str, name: &str, spec: &str, cfg: &str, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let dir = tlx_testkit::TempDir::new(&format!("call-sem-{tag}"));
    std::fs::write(dir.join(format!("{name}.tla")), spec).unwrap();
    std::fs::write(dir.join(format!("{name}.cfg")), cfg).unwrap();
    let mut cmd = tlx_testkit::tlx!();
    cmd.args(["check", &format!("{name}.tla"), "-config", &format!("{name}.cfg"), "-workers", "1"]).args(args).dir(&dir);
    cmd.command().env_remove("RUST_BACKTRACE");
    let out = cmd.envs(env.iter().copied()).timeout(Duration::from_secs(60)).run();
    (out.code, out.text())
}

#[test]
fn bitwise_module_and_bundled_strict_errors_are_preserved() {
    // As in TLC (`CG1`, `CG2`), Java `@TLAPlusOperator` overrides match by
    // `(module, operator)` regardless of load path: `Bitwise!Xor(1 \div 0, 0)`
    // evaluates `1 \div 0` strictly, and `SymNormalizer` must refuse erasing
    // it so default mode, `-tlc`, and `TLX_PARANOID=1` all report exit 75.
    let user_spec = r#"---- MODULE Bitwise ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE owner
Xor(a, b) == TRUE
Init == owner \in Proc
Next == owner' \in Proc
Inv  == \E p \in Proc : p = owner \/ Xor(1 \div 0, 0)
====
"#;
    let cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (tag, args, env) in [
        ("user-bitwise-default", &[][..], &[][..]),
        ("user-bitwise-tlc", &["-tlc"][..], &[][..]),
        ("user-bitwise-paranoid", &["-compile", "-tlc"][..], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")][..]),
    ] {
        let (code, out) = run_spec(tag, "Bitwise", user_spec, cfg, args, env);
        assert_eq!(code, 75, "{tag}:\n{out}");
        assert!(!out.contains("(symmetry-reduced)"), "{tag}:\n{out}");
    }

    // Conversely, when extending the bundled CommunityModule `Bitwise`,
    // `shiftR` is a strict override: `shiftR(1 \div 0, 0)` must raise a
    // division-by-zero error even in default mode (must NOT be erased by
    // certified symmetry).
    let bundled_spec = r#"---- MODULE BundledBitwiseStrict ----
EXTENDS Naturals, Bitwise
CONSTANT Proc
VARIABLE owner
Init == owner \in Proc
Next == owner' \in Proc
Inv  == \E p \in Proc : p = owner \/ shiftR(1 \div 0, 0) = 0
====
"#;
    for (tag, args) in [("bundled-bitwise-default", &[][..]), ("bundled-bitwise-tlc", &["-tlc"][..])] {
        let (code, out) = run_spec(tag, "BundledBitwiseStrict", bundled_spec, cfg, args, &[]);
        assert_eq!(code, 75, "{tag}:\n{out}");
        assert!(out.contains("\\div is 0"), "{tag}:\n{out}");
    }
}

#[test]
fn mixed_let_scope_memo_bug_passes_under_compile_and_paranoid() {
    let spec = r#"---- MODULE MixedLetScopeMemoBug ----
EXTENDS Naturals, Bags
VARIABLE x
Step(Op(_)) ==
  /\ BagOfAll(LAMBDA u : LET y == Op(u) IN y, SetToBag({1})) = SetToBag({2})
  /\ x' = IF x = 2 THEN 0 ELSE 1
Init == x \in {1, 2}
Next == Step(LAMBDA z : z + x)
Inv  == x /= 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (code, out) =
        run_spec("mixed-let-scope", "MixedLetScopeMemoBug", spec, cfg, &["-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("No error has been found"), "{out}");
}

#[test]
fn let_higher_order_closure_bug_passes_under_compile_and_paranoid() {
    let spec = r#"---- MODULE LetHigherOrderClosureBug ----
EXTENDS Naturals
VARIABLES s, x
Id(z) == z
RECURSIVE Walk(_, _)
Walk(Op(_), n) ==
  LET AddN(z) == z + n
  IN IF n = 2 THEN Walk(AddN, 1) ELSE Op(100)
Init == s = 2 /\ x = 102
Next == s' = s /\ x' = Walk(Id, s)
Inv  == x = 102
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (code, out) =
        run_spec("let-closure", "LetHigherOrderClosureBug", spec, cfg, &["-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("No error has been found"), "{out}");
}

#[test]
fn unchanged_param_tuple_and_let_work_across_tiers() {
    let spec = r#"---- MODULE UnchangedParamTuple ----
EXTENDS Naturals
VARIABLES x, y
Keep(v) == UNCHANGED v
KeepBox(v) == [x' = 1 /\ y' = 0]_v
Init == x = 0 /\ y = 0
Next ==
  \/ Keep(<<x, y>>)
  \/ UNCHANGED (LET pair == <<x, y>> IN pair)
  \/ KeepBox(<<x, y>>)
Inv == ENABLED Keep(<<x, y>>) /\ x \in {0, 1} /\ y = 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (tag, args, env) in [
        ("unchanged-interp", &["-interp"][..], &[][..]),
        ("unchanged-tlc", &["-tlc"][..], &[][..]),
        ("unchanged-paranoid", &["-compile"][..], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")][..]),
    ] {
        let (code, out) = run_spec(tag, "UnchangedParamTuple", spec, cfg, args, env);
        assert_eq!(code, 0, "{tag}:\n{out}");
        assert!(out.contains("No error has been found"), "{tag}:\n{out}");
    }
}

#[test]
fn nested_failing_folds_report_exit_75_fast_across_tiers() {
    let set_spec = r#"---- MODULE NestedFoldSet ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
Inner(a, b) == <<>>[1]
Middle(a, b) == ApaFoldSet(Inner, a, {1})
Outer(a, b) == ApaFoldSet(Middle, a, 1..3)
Init == x = ApaFoldSet(Outer, 0, 1..4)
Next == x' = x
====
"#;
    let seq_spec = r#"---- MODULE NestedFoldSeq ----
EXTENDS Naturals, Sequences
VARIABLE x
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))
Inner(a, b) == CHOOSE e \in {1, 2} : FALSE
Middle(a, b) == ApaFoldSeqLeft(Inner, a, <<1>>)
Outer(a, b) == ApaFoldSeqLeft(Middle, a, <<1, 2, 3>>)
Init == x = ApaFoldSeqLeft(Outer, 0, <<1, 2, 3, 4>>)
Next == x' = x
====
"#;
    let deep_choose_spec = r#"---- MODULE NestedFoldDeep12 ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
RECURSIVE Deep(_, _, _)
Deep(d, acc, S) ==
    IF d = 0 THEN CHOOSE e \in {1, 2} : FALSE
    ELSE ApaFoldSet(LAMBDA a, e : Deep(d - 1, a, 1..3), acc, S)
Init == x = Deep(12, 0, 1..3)
Next == x' = x
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-tlc", "-interp"], &[]),
        ("paranoid-interp", &["-tlc", "-interp"], &[("TLX_PARANOID", "1")]),
        ("paranoid-compile", &["-tlc", "-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ];
    for (spec_name, spec, expected) in [
        ("NestedFoldSet", set_spec, "out of bounds"),
        ("NestedFoldSeq", seq_spec, "CHOOSE"),
        ("NestedFoldDeep12", deep_choose_spec, "CHOOSE"),
    ] {
        for &(mode, args, env) in modes {
            let tag = format!("{spec_name}-{mode}");
            let (code, out) = run_spec(&tag, spec_name, spec, cfg, args, env);
            assert_eq!(code, 75, "{tag}:\n{out}");
            assert!(out.contains(expected), "{tag}: expected `{expected}` in:\n{out}");
        }
    }
}

#[test]
fn deferred_error_lazy_and_keep_lazy_invariants_hold_across_tiers() {
    let spec = r#"---- MODULE DeferredLazyInvariants ----
EXTENDS Naturals, Sequences
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
F(f) == f[1]
G(g) == F(g)
Partial == [k \in {1, 2} |-> IF k = 1 THEN 10 ELSE <<>>[1]]
Init ==
    /\ x = ApaFoldSet(LAMBDA acc, e : 42, <<>>[1], {1, 2})
    /\ F(Partial) = 10
    /\ G(Partial) = 10
Next == x' = x
Inv ==
    /\ x = 42
    /\ F(Partial) = 10
    /\ G(Partial) = 10
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (tag, args, env) in [
        ("lazy-interp", &["-tlc", "-interp"][..], &[][..]),
        ("lazy-paranoid-interp", &["-tlc", "-interp"][..], &[("TLX_PARANOID", "1")][..]),
        ("lazy-paranoid-compile", &["-tlc", "-compile"][..], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")][..]),
    ] {
        let (code, out) = run_spec(tag, "DeferredLazyInvariants", spec, cfg, args, env);
        assert_eq!(code, 0, "{tag}:\n{out}");
        assert!(out.contains("No error has been found"), "{tag}:\n{out}");
    }
}

#[test]
fn keep_lazy_nested_folds_pure_accumulators_and_deep_lets_fail_fast_across_tiers() {
    let fn_app_spec = r#"---- MODULE KeepLazyFnAppFold ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))
VariantGetOrElse(tag, variant, default) ==
    IF variant.tag = tag THEN variant.value ELSE default
Init ==
    LET L0(acc, e) == (VariantGetOrElse("Tag", CHOOSE b \in {1} : acc, <<1>>))[1]
        L1(acc, e) == ApaFoldSet(L0, acc, 1..2)
        L2(acc, e) == ApaFoldSeqLeft(L1, acc, <<1, 2>>)
        L3(acc, e) == ApaFoldSet(L2, acc, 1..2)
        L4(acc, e) == ApaFoldSeqLeft(L3, acc, <<1, 2>>)
        L5(acc, e) == ApaFoldSet(L4, acc, 1..2)
    IN x = (ApaFoldSet(L5, 0, 1..2))[1]
Next == x' = x
====
"#;
    let pure_acc_spec = r#"---- MODULE KeepLazyPureAcc ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
F0(acc, e) == <<>>[1]
F1(acc, e) == ApaFoldSet(F0, acc, 1..4)
F2(acc, e) == ApaFoldSet(F1, acc, 1..4)
F3(acc, e) == ApaFoldSet(F2, acc, 1..4)
F4(acc, e) == ApaFoldSet(F3, acc, 1..4)
Init ==
    /\ x = (ApaFoldSet(F4, [k \in 1..20 |-> k], 1..4))[1]
    /\ x = (ApaFoldSet(F4, {k \in 1..20 : k > 0}, 1..4))[1]
    /\ x = ApaFoldSet(F4, <<<<<<<<<<0>>>>>>>>>>, 1..4)
Next == x' = x
====
"#;
    let deep_let_spec = r#"---- MODULE KeepLazyDeepLet ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
DeepLetBody(acc) ==
    LET dead1 == [k \in 1..50 |-> k]
        a1 == acc
        dead2 == {k \in 1..50 : k > 1}
        a2 == a1
        a3 == IF TRUE THEN a2 ELSE a2
        a4 == IF TRUE THEN a3 ELSE a3
        a5 == IF TRUE THEN a4 ELSE a4
        a6 == IF TRUE THEN a5 ELSE a5
        a7 == IF TRUE THEN a6 ELSE a6
        a8 == IF TRUE THEN a7 ELSE a7
        a9 == IF TRUE THEN a8 ELSE a8
        a10 == IF TRUE THEN a9 ELSE a9
        a11 == IF TRUE THEN a10 ELSE a10
        a12 == IF TRUE THEN a11 ELSE a11
        a13 == IF TRUE THEN a12 ELSE a12
    IN a13
S0(acc, e) == DeepLetBody(<<>>[1])
S1(acc, e) == ApaFoldSet(S0, DeepLetBody(acc), 1..4)
S2(acc, e) == ApaFoldSet(S1, DeepLetBody(acc), 1..4)
S3(acc, e) == ApaFoldSet(S2, DeepLetBody(acc), 1..4)
Init == x = (ApaFoldSet(S3, 0, 1..4))[1]
Next == x' = x
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-tlc", "-interp"], &[]),
        ("paranoid-interp", &["-tlc", "-interp"], &[("TLX_PARANOID", "1")]),
        ("compile", &["-tlc", "-compile"], &[]),
        ("paranoid-compile", &["-tlc", "-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ];
    for (spec_name, spec, expected) in [
        ("KeepLazyFnAppFold", fn_app_spec, "boolean"),
        ("KeepLazyPureAcc", pure_acc_spec, "out of bounds"),
        ("KeepLazyDeepLet", deep_let_spec, "out of bounds"),
    ] {
        for &(mode, args, env) in modes {
            let tag = format!("{spec_name}-{mode}");
            let (code, out) = run_spec(&tag, spec_name, spec, cfg, args, env);
            assert_eq!(code, 75, "{tag}:\n{out}");
            assert!(out.to_lowercase().contains(expected), "{tag}: expected `{expected}` in:\n{out}");
        }
    }
}

#[test]
fn keep_lazy_cross_mode_and_tlcset_effects_hold_across_tiers() {
    let cross_mode_fail = r#"---- MODULE CrossModeFail ----
EXTENDS Naturals, Sequences
VARIABLE x
LazyThenStrict(f) == IF f[1] = 10 THEN (LET Strict(z) == z IN Strict(f)) ELSE 1
Partial == [k \in {1, 2} |-> IF k = 1 THEN 10 ELSE <<>>[1]]
Init == x = LazyThenStrict(Partial)
Next == x' = x
====
"#;
    let keep_lazy_effect = r#"---- MODULE KeepLazyTlcSet ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
BumpAndFail(k) == IF TLCSet(1, TLCGet(1) + 1) /\ PrintT("bump") THEN <<>>[1] ELSE k
IndexArg(a) == a[1]
Init ==
    /\ TLCSet(1, 0)
    /\ x = IndexArg(BumpAndFail(<<10>>))
Next == x' = x
====
"#;
    let cfg_fail = "INIT Init\nNEXT Next\n";
    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-tlc", "-interp"], &[]),
        ("paranoid-interp", &["-tlc", "-interp"], &[("TLX_PARANOID", "1")]),
        ("compile", &["-tlc", "-compile"], &[]),
        ("paranoid-compile", &["-tlc", "-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ];
    for &(mode, args, env) in modes {
        let (code, out) = run_spec(&format!("cross-mode-{mode}"), "CrossModeFail", cross_mode_fail, cfg_fail, args, env);
        assert_eq!(code, 75, "CrossModeFail-{mode}:\n{out}");
        assert!(out.contains("out of bounds"), "CrossModeFail-{mode}:\n{out}");

        let (code, out) = run_spec(&format!("keep-lazy-eff-{mode}"), "KeepLazyTlcSet", keep_lazy_effect, cfg_fail, args, env);
        assert_eq!(code, 75, "KeepLazyTlcSet-{mode}:\n{out}");
        assert!(out.contains("out of bounds"), "KeepLazyTlcSet-{mode}:\n{out}");
        assert_eq!(out.matches("\"bump\"").count(), 2, "KeepLazyTlcSet-{mode} must run effectful failing arg twice:\n{out}");
    }

    let env_scope_spec = r#"---- MODULE EnvScopeLetEffects ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
Use(z) == z
BumpTwiceThenOk ==
    IF TLCSet(1, TLCGet(1) + 1) THEN
        IF TLCGet(1) < 3 THEN <<>>[1] ELSE 7
    ELSE 0
BumpThreeThenOk ==
    IF TLCSet(1, TLCGet(1) + 1) THEN
        IF TLCGet(1) < 4 THEN <<>>[1] ELSE 9
    ELSE 0
CleanLetsShadow ==
    LET RECURSIVE Outer(_)
        Outer(v) ==
            LET a == v
            IN Use(<< IF FALSE THEN Outer(0) ELSE 0, a >>)
    IN /\ TLCSet(1, 0)
       /\ Outer(BumpTwiceThenOk) = << 0, 7 >>
       /\ TLCGet(1) = 3
SeenDefsCrossEnv ==
    LET RECURSIVE Outer(_, _, _)
        Outer(flag, v, w) ==
            LET a == IF flag = 0 THEN << v, w >> ELSE v
            IN IF flag = 0 THEN Use(a)
               ELSE Outer(0, 0, a)
    IN /\ TLCSet(1, 0)
       /\ Outer(1, BumpThreeThenOk, 0) = << 0, 9 >>
       /\ TLCGet(1) = 4
Init ==
    /\ CleanLetsShadow
    /\ SeenDefsCrossEnv
    /\ x = 1
Next == x' = x
Inv == x = 1
====
"#;
    let cfg_ok = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for &(mode, args, env) in modes {
        let (code, out) = run_spec(&format!("env-scope-{mode}"), "EnvScopeLetEffects", env_scope_spec, cfg_ok, args, env);
        assert_eq!(code, 0, "EnvScopeLetEffects-{mode}:\n{out}");
        assert!(out.contains("No error has been found"), "EnvScopeLetEffects-{mode}:\n{out}");
    }
}

#[test]
fn ho_recursive_fold_cbn_24_deep_and_linear_scaling_hold_across_tiers() {
    let mut set_spec = String::from(
        r#"---- MODULE Deep24FoldSet ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
F0(a, b) == <<>>[1]
"#,
    );
    for k in 1..=24 {
        set_spec.push_str(&format!("F{k}(a, b) == IF ApaFoldSet(F{}, 0, 1..3) = 0 THEN a ELSE 0\n", k - 1));
    }
    set_spec.push_str("Init == x = (ApaFoldSet(F24, 0, 1..3))[1]\nNext == x' = x\n====\n");

    let mut seq_spec = String::from(
        r#"---- MODULE Deep24FoldSeq ----
EXTENDS Naturals, Sequences
VARIABLE x
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))
G0(a, b) == CHOOSE e \in {1, 2} : FALSE
"#,
    );
    for k in 1..=24 {
        seq_spec.push_str(&format!("G{k}(a, b) == IF ApaFoldSeqLeft(G{}, 0, <<1, 2, 3>>) = 0 THEN 1 ELSE 0\n", k - 1));
    }
    seq_spec.push_str("Init == x = ApaFoldSeqLeft(G24, 0, <<1, 2, 3>>)\nNext == x' = x\n====\n");

    let ok_spec = r#"---- MODULE HoFoldOkAndEffects ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
Init ==
    /\ x = ApaFoldSet(LAMBDA acc, e : acc + e, 0, 1..1000)
    /\ ApaFoldSet(LAMBDA acc, e : IF e = 3 THEN 99 ELSE acc + <<>>[1], 0, 1..3) = 99
    /\ TLCSet(1, 0)
    /\ ApaFoldSet(LAMBDA acc, e : IF TLCSet(1, TLCGet(1) + 1) THEN acc + e ELSE 0, 0, 1..5) = 15
    /\ TLCGet(1) = 5
Next == x' = x
Inv == x = 500500
====
"#;

    let cfg_fail = "INIT Init\nNEXT Next\n";
    let cfg_ok = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-tlc", "-interp"], &[]),
        ("paranoid-interp", &["-tlc", "-interp"], &[("TLX_PARANOID", "1")]),
        ("compile", &["-tlc", "-compile"], &[]),
        ("paranoid-compile", &["-tlc", "-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ];

    for (spec_name, spec, expected) in [("Deep24FoldSet", &set_spec, "out of bounds"), ("Deep24FoldSeq", &seq_spec, "choose")] {
        for &(mode, args, env) in modes {
            let tag = format!("{spec_name}-{mode}");
            let (code, out) = run_spec(&tag, spec_name, spec, cfg_fail, args, env);
            assert_eq!(code, 75, "{tag}:\n{out}");
            assert!(out.to_lowercase().contains(expected), "{tag}: expected `{expected}` in:\n{out}");
        }
    }

    for &(mode, args, env) in modes {
        let tag = format!("ho-fold-ok-{mode}");
        let (code, out) = run_spec(&tag, "HoFoldOkAndEffects", ok_spec, cfg_ok, args, env);
        assert_eq!(code, 0, "{tag}:\n{out}");
        assert!(out.contains("No error has been found"), "{tag}:\n{out}");
    }
}

#[test]
fn enabled_state_level_folds_fail_fast_across_tiers() {
    let mut deep_body_spec = String::from(
        r#"---- MODULE Deep24EnabledFold ----
EXTENDS Naturals, Sequences, FiniteSets
VARIABLES x, y
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))
LetRecFold(Op(_, _), base, S) ==
    LET RECURSIVE Loop(_, _)
        Loop(acc, rem) ==
            IF rem = {} THEN acc
            ELSE LET w == CHOOSE e \in rem : TRUE
                 IN Loop(Op(acc, w), rem \ {w})
    IN Loop(base, S)
Step == x' = x + 1 /\ UNCHANGED y
CanStep == ENABLED Step
Deep24WithOp(Op(_)) ==
    LET F0(a, b) == IF ENABLED FALSE THEN a ELSE <<>>[1]
"#,
    );
    let probes = [
        "ENABLED FALSE",
        "ENABLED (x' = x + 1 /\\ UNCHANGED y)",
        "ENABLED [x' = x]_x",
        "ENABLED <<x' = x + 1>>_x",
        "CanStep",
        "LET A == x' = 1 IN ENABLED A",
        "ENABLED Op(x)",
    ];
    for k in 1..=24 {
        let probe = probes[k % probes.len()];
        let call = match k % 3 {
            0 => format!("ApaFoldSet(F{}, 0, 1..3)", k - 1),
            1 => format!("ApaFoldSeqLeft(F{}, 0, <<1, 2, 3>>)", k - 1),
            _ => format!("LetRecFold(F{}, 0, 1..3)", k - 1),
        };
        deep_body_spec.push_str(&format!("        F{k}(a, b) == IF ({probe} \\/ TRUE) /\\ {call} = 0 THEN a ELSE 0\n"));
    }
    deep_body_spec
        .push_str("    IN ApaFoldSet(F24, 0, 1..3)\nInit == x = 0 /\\ y = 0 /\\ Deep24WithOp(LAMBDA p : x' = p) = 0\nNext == Step\n====\n");

    let fail_init_strict_spec = r#"---- MODULE EnabledFailInitStrict ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
BadAcc == ENABLED (~(([k \in {"present"} |-> k]["missing"] = "a") /\ {1}' = {1}' /\ UNCHANGED {1, 2}))
Init ==
    /\ x = 0
    /\ y = ApaFoldSet(LAMBDA acc, e : ApaFoldSet(LAMBDA a2, e2 : a2 \/ acc, acc, 1..10), BadAcc, 1..6)
Next == x' = x /\ y' = y
====
"#;

    let fail_init_lazy_spec = r#"---- MODULE EnabledFailInitLazy ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
BadAcc == ENABLED (~(([k \in {"present"} |-> k]["missing"] = "a") /\ {1}' = {1}' /\ UNCHANGED {1, 2}))
Init ==
    /\ x = 0
    /\ y = (ApaFoldSet(LAMBDA acc, e : ApaFoldSet(LAMBDA a2, e2 : a2 \/ acc, acc, 1..10), BadAcc, 1..6))[1]
Next == x' = x /\ y' = y
====
"#;

    let cfg_fail = "INIT Init\nNEXT Next\n";
    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-tlc", "-interp"], &[]),
        ("paranoid-interp", &["-tlc", "-interp"], &[("TLX_PARANOID", "1")]),
        ("compile", &["-tlc", "-compile"], &[]),
        ("paranoid-compile", &["-tlc", "-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ];

    for (spec_name, spec, expected) in [
        ("Deep24EnabledFold", deep_body_spec.as_str(), "out of bounds"),
        ("EnabledFailInitStrict", fail_init_strict_spec, "domain"),
        ("EnabledFailInitLazy", fail_init_lazy_spec, "domain"),
        (
            "EnabledUnprimedComposeFold",
            r#"---- MODULE EnabledUnprimedComposeFold ----
EXTENDS Naturals, FiniteSets
VARIABLE x
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
Comp == (x = 1) \cdot (x = 1)
Init == x = 1 /\ (ApaFoldSet(LAMBDA acc, e : (ENABLED (x' = 1 /\ (acc = TRUE))) /\ acc, Comp, {1}))[1]
Next == x' = x
====
"#,
            "action composition",
        ),
    ] {
        for &(mode, args, env) in modes {
            let tag = format!("{spec_name}-{mode}");
            let (code, out) = run_spec(&tag, spec_name, spec, cfg_fail, args, env);
            assert_eq!(code, 75, "{tag}:\n{out}");
            assert!(out.to_lowercase().contains(expected), "{tag}: expected `{expected}` in:\n{out}");
        }
    }
}

#[test]
fn enabled_defer_mode_isolation_and_effects_hold_across_tiers() {
    let mode_isolation_and_effects_spec = r#"---- MODULE EnabledModeIsolation ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, y
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)
Act2 == x' = 2
CheckSharedLam(F(_)) ==
    \E v \in {1, 2} : x' = v /\ (IF ENABLED F(1) THEN F(2) ELSE FALSE)
UseWrap(p) == p /\ p
Init ==
    /\ x = 0
    /\ y = 0
    /\ TLCSet(1, 0)
    /\ ApaFoldSet(LAMBDA acc, e : IF ENABLED (TLCSet(1, TLCGet(1) + 1) /\ x' = e) THEN acc + e ELSE 0, 0, 1..5) = 15
    /\ TLCGet(1) = 5
Next ==
    \/ (x = 0 /\ CheckSharedLam(LAMBDA p : x' = p) /\ y' = 1)
    \/ (x = 2 /\ y = 1 /\ (LET A == x' = 1 IN ENABLED A /\ UseWrap(A)) /\ y' = 2)
    \/ (x = 1 /\ y = 2 /\ (ENABLED Act2 /\ UseWrap(Act2)) /\ y' = 3)
    \/ (x = 2 /\ y = 3 /\ (((x' = 3 /\ y' = 3) \cdot (x' = 4 /\ y' = 4))))
    \/ (x = 4 /\ y = 4 /\ UNCHANGED <<x, y>>)
Inv ==
    /\ x \in {0, 1, 2, 4}
    /\ ENABLED (x' = x + 1 /\ UNCHANGED y)
====
"#;

    let cfg_ok = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-tlc", "-interp"], &[]),
        ("paranoid-interp", &["-tlc", "-interp"], &[("TLX_PARANOID", "1")]),
        ("compile", &["-tlc", "-compile"], &[]),
        ("paranoid-compile", &["-tlc", "-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ];

    for &(mode, args, env) in modes {
        let tag = format!("enabled-isolation-{mode}");
        let (code, out) = run_spec(&tag, "EnabledModeIsolation", mode_isolation_and_effects_spec, cfg_ok, args, env);
        assert_eq!(code, 0, "{tag}:\n{out}");
        assert!(out.contains("No error has been found"), "{tag}:\n{out}");
        assert!(out.contains("5 distinct states found"), "{tag}:\n{out}");
    }
}

#[test]
fn reduced_huang_compat_temporal_reordered_and_false_property() {
    let base_body = r#"EXTENDS Naturals, DyadicRationals, Sequences, SequencesExt, Functions
CONSTANTS Procs, Leader
ASSUME Leader \in Procs
VARIABLES active, weight, msgs
vars == <<active, weight, msgs>>
{SUM_AND_ADD}
TypeOK ==
    /\ active \in [Procs -> BOOLEAN]
    /\ \A p \in Procs : \A i \in 1..Len(msgs[p]) : IsDyadicRational(msgs[p][i])
    /\ \A p \in Procs : IsDyadicRational(weight[p])
    /\ LET M == Sum(msgs, Procs)
       IN {TYPEOK_ADD} = One
Init ==
    /\ active = [p \in Procs |-> IF p = Leader THEN TRUE ELSE FALSE]
    /\ weight = [p \in Procs |-> IF p = Leader THEN One ELSE Zero]
    /\ msgs \in [Procs -> {<<>>}]
SendMsg(p) ==
    /\ active[p]
    /\ \E q \in Procs :
           /\ weight' = [weight EXCEPT ![p] = Half(weight[p])]
           /\ msgs' = [msgs EXCEPT ![q] = Append(@, weight[p]')]
    /\ UNCHANGED <<active>>
RcvMsg(p) ==
    \E i \in 1..Len(msgs[p]) :
        /\ active' = [active EXCEPT ![p] = TRUE]
        /\ weight' = [weight EXCEPT ![p] = Add(@, msgs[p][i])]
        /\ msgs' = [msgs EXCEPT ![p] = RemoveAt(@, i)]
Idle(p) ==
    /\ active[p]
    /\ active' = [active EXCEPT ![p] = FALSE]
    /\ msgs' = [msgs EXCEPT ![Leader] = Append(@, weight[p])]
    /\ weight' = [weight EXCEPT ![p] = Zero]
IdleLdr ==
    /\ active[Leader]
    /\ active' = [active EXCEPT ![Leader] = FALSE]
    /\ UNCHANGED <<weight, msgs>>
RcvLdr ==
    \E i \in 1..Len(msgs[Leader]) :
        /\ weight' = [weight EXCEPT ![Leader] = Add(@, msgs[Leader][i])]
        /\ msgs' = [msgs EXCEPT ![Leader] = RemoveAt(@, i)]
        /\ UNCHANGED active
Next ==
    \/ \E p \in Procs : SendMsg(p)
    \/ \E p \in Procs \ {Leader} : RcvMsg(p) \/ Idle(p)
    \/ RcvLdr \/ IdleLdr
Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ WF_vars(RcvLdr)
    /\ WF_vars(IdleLdr)
    /\ \A p \in Procs \ {Leader} : WF_vars(RcvMsg(p))
    /\ \A p \in Procs \ {Leader} : WF_vars(Idle(p))
TerminationDetected == ~active[Leader] /\ weight[Leader] = One
Terminated == \A p \in Procs : ~active[p] /\ msgs[p] = <<>>
Safe == [](TerminationDetected => []Terminated)
Live == Terminated ~> TerminationDetected
FalseLive == <>(\A p \in Procs : active[p])
StateConstraint == \A p \in Procs : weight[p].den <= 4
Alias == [
    active |-> {p \in Procs : active[p]},
    weights |-> [p \in {q \in Procs : weight[q] # Zero} |-> PrettyPrint(weight[p])],
    msgs |-> [p \in {q \in Procs : msgs[q] # <<>>} |-> [i \in 1..Len(msgs[p]) |-> PrettyPrint(msgs[p][i])]]
]
"#;

    let original_spec = format!(
        "---- MODULE HuangReduced ----\n{}\n====\n",
        base_body
            .replace(
                "{SUM_AND_ADD}",
                "RECURSIVE Sum(_, _)\n\
                 Sum(fun, set) ==\n\
                     IF set = {} THEN Zero\n\
                     ELSE LET p == CHOOSE p \\in set : TRUE\n\
                          IN Add(FoldFunction(Add, Zero, fun[p]), Sum(fun, set \\ {p}))",
            )
            .replace("{TYPEOK_ADD}", "Add(FoldFunction(Add, Zero, weight), M)")
    );
    let reordered_spec = format!(
        "---- MODULE HuangReducedReordered ----\n{}\n====\n",
        base_body
            .replace(
                "{SUM_AND_ADD}",
                "AddSwapped(q, p) == CASE p = Zero -> q [] OTHER -> Add(p, q)\n\
                 RECURSIVE Sum(_, _)\n\
                 Sum(fun, set) ==\n\
                     IF set = {} THEN Zero\n\
                     ELSE LET p == CHOOSE p \\in set : TRUE\n\
                          IN AddSwapped(Sum(fun, set \\ {p}), FoldFunction(Add, Zero, fun[p]))",
            )
            .replace("{TYPEOK_ADD}", "AddSwapped(M, FoldFunction(Add, Zero, weight))")
    );

    let cfg_pass = "\
SPECIFICATION Spec
INVARIANTS TypeOK
PROPERTY Safe Live
CONSTANT L = L P1 = P1 P2 = P2 Leader = L Procs = {P1, P2, L}
CONSTRAINT StateConstraint
ALIAS Alias
CHECK_DEADLOCK FALSE
";
    let cfg_false = "\
SPECIFICATION Spec
INVARIANTS TypeOK
PROPERTY FalseLive
CONSTANT L = L P1 = P1 P2 = P2 Leader = L Procs = {P1, P2, L}
CONSTRAINT StateConstraint
ALIAS Alias
CHECK_DEADLOCK FALSE
";

    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-tlc", "-workers", "1", "-interp"], &[]),
        ("compile", &["-tlc", "-workers", "1", "-compile"], &[]),
        ("paranoid-compile", &["-tlc", "-workers", "1", "-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ];

    for (name, spec) in [("HuangReduced", &original_spec), ("HuangReducedReordered", &reordered_spec)] {
        for &(mode, args, env) in modes {
            let tag = format!("{name}-{mode}");
            let (code, out) = run_spec(&tag, name, spec, cfg_pass, args, env);
            assert_eq!(code, 0, "{tag}:\n{out}");
            assert!(out.contains("Model checking completed. No error has been found."), "{tag}:\n{out}");
            assert!(out.contains("917 states generated, 152 distinct states found, 0 states left on queue."), "{tag}:\n{out}");
            assert!(out.contains("The depth of the complete state graph search is 9."), "{tag}:\n{out}");
        }
    }

    for &(mode, args, env) in modes {
        let tag = format!("HuangReducedFalse-{mode}");
        let (code, out) = run_spec(&tag, "HuangReduced", &original_spec, cfg_false, args, env);
        assert_eq!(code, 13, "{tag}:\n{out}");
        assert!(
            out.contains("Temporal property FalseLive was violated.") || out.contains("Temporal properties were violated."),
            "{tag}:\n{out}"
        );
        assert!(out.contains("The following behavior constitutes a counter-example:"), "{tag}:\n{out}");
    }
}

#[test]
fn if_thunk_shifted_state_preserves_invariant_violation_and_counts() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let specs = [
        (
            "Shift",
            r#"---- MODULE Shift ----
EXTENDS Naturals
VARIABLE x
StepOK(p) == IF x % 2 = 0 THEN p < p' ELSE p <= p'
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (StepOK(x + 1) = TRUE)
Inv == x < 2
====
"#,
        ),
        (
            "ShiftBranchLocal",
            r#"---- MODULE ShiftBranchLocal ----
EXTENDS Naturals
VARIABLE x
Inc(u) == u + 1
StepOK(p) == IF x % 2 = 1 THEN TRUE ELSE (p = p /\ p < p')
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (StepOK(Inc(x)) = TRUE)
Inv == x < 2
====
"#,
        ),
        (
            "ShiftEnclosingLet",
            r#"---- MODULE ShiftEnclosingLet ----
EXTENDS Naturals
VARIABLE x
StepOK(p) ==
    LET P == p
    IN IF x % 2 = 0 THEN p < P' ELSE p <= P'
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (StepOK(x + 1) = TRUE)
Inv == x < 2
====
"#,
        ),
    ];

    let modes: &[(&str, &[&str], &[(&str, &str)])] = &[
        ("interp", &["-tlc", "-workers", "1", "-interp"], &[]),
        ("compile", &["-tlc", "-workers", "1", "-compile"], &[]),
        ("paranoid-compile", &["-tlc", "-workers", "1", "-compile"], &[("TLX_PARANOID", "1"), ("TLX_PRERUN_REUSE", "0")]),
    ];

    for (name, spec) in specs {
        for &(mode, args, env) in modes {
            let tag = format!("{name}-{mode}");
            let (code, out) = run_spec(&tag, name, spec, cfg, args, env);
            assert_eq!(code, 12, "{tag}:\n{out}");
            assert!(out.contains("Invariant Inv is violated."), "{tag}:\n{out}");
            assert!(out.contains("3 distinct states found"), "{tag}:\n{out}");
        }
    }
}

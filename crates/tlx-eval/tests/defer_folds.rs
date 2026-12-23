//! Deferred-error folds, `keep_lazy` memoization, `state_frame_id` isolation,
//! and `const_lazy_cache` weak-handle lifecycle tests (split from `tests/eval.rs`).

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::Interp;
use tlx_sema::hir::{ExprKind, OpRef, RootSymbol};
use tlx_sema::Program;

fn write_spec(name: &str, body: &str) -> (tlx_testkit::TempDir, std::path::PathBuf) {
    let dir = tlx_testkit::TempDir::new("defer-folds");
    let path = dir.write(&format!("{name}.tla"), &tlx_testkit::module(name, body));
    (dir, path)
}

/// Nested failing folds (ApaFoldSet-style, ApaFoldSeqLeft-style, user RECURSIVE
/// folds, and LAMBDA folds around `CHOOSE`) must complete quickly without
/// exponential re-evaluation in both `code.rs` and `eval_tree` (paranoid),
/// across constant (`Ctx::NONE`) and `Init` (`Ctx::init`) contexts.
#[test]
fn nested_failing_folds_do_not_blow_up_exponentially() {
    use std::time::{Duration, Instant};

    let body = r#"EXTENDS Naturals, Sequences, FiniteSets

RECURSIVE FoldSet(_, _, _)
FoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE
         IN LET T == S \ {w}
            IN FoldSet(Op, Op(v, w), T)

RECURSIVE FoldSeq(_, _, _)
FoldSeq(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE FoldSeq(Op, Op(v, Head(s)), Tail(s))

InnerEmpty(a, b) == <<>>[1]
InnerStrict(a, b) == a + <<>>[1]
InnerChoose(a, b) == CHOOSE x \in {1, 2} : FALSE

MiddleEmpty(a, b) == FoldSet(InnerEmpty, a, {1})
OuterEmpty(a, b) == FoldSet(MiddleEmpty, a, 1..3)
NestedSet4x3x1Empty == FoldSet(OuterEmpty, 0, 1..4)

MiddleStrict(a, b) == FoldSet(InnerStrict, a, {1})
OuterStrict(a, b) == FoldSet(MiddleStrict, a, 1..3)
NestedSet4x3x1Strict == FoldSet(OuterStrict, 0, 1..4)

SeqMiddle(a, b) == FoldSeq(InnerEmpty, a, <<1>>)
SeqOuter(a, b) == FoldSeq(SeqMiddle, a, <<1, 2, 3>>)
NestedSeq4x3x1 == FoldSeq(SeqOuter, 0, <<1, 2, 3, 4>>)

\* 12-level nested RECURSIVE fold over {1, 2, 3} with <<>>[1].
RECURSIVE DeepFold(_, _, _)
DeepFold(d, acc, S) ==
    IF d = 0 THEN <<>>[1]
    ELSE IF S = {} THEN acc
    ELSE LET w == CHOOSE x \in S : TRUE
         IN DeepFold(d, DeepFold(d - 1, acc, 1..3), S \ {w})
Deep12Empty == DeepFold(12, 0, 1..3)

\* 12-level chained fold over {1, 2, 3} with `a + <<>>[1]`.
RECURSIVE ChainStrict(_, _)
ChainStrict(d, acc) ==
    IF d = 0 THEN acc
    ELSE FoldSet(LAMBDA a, x : a + <<>>[1], ChainStrict(d - 1, acc), 1..3)
Deep12Strict == ChainStrict(12, 0)

\* Poisoned local captured inside LET definitions (inline & enclosing) and
\* LAMBDA fold around `CHOOSE x \in S : FALSE`.
WrapLet(a) ==
    LET t == a + 1
        f[k \in {a}] == k
    IN FoldSet(LAMBDA acc, x : LET u == t + acc IN u + f[a], a, 1..3)
NestedLetPoison == FoldSet(LAMBDA acc, x : WrapLet(acc), <<>>[1], 1..4)
NestedChoose == FoldSet(LAMBDA acc, x : FoldSet(InnerChoose, acc, 1..3), 0, 1..4)
"#;
    let (_dir, path) = write_spec("NestedFold", body);
    let cases = [
        ("NestedSet4x3x1Empty", "out of bounds"),
        ("NestedSet4x3x1Strict", "out of bounds"),
        ("NestedSeq4x3x1", "out of bounds"),
        ("Deep12Empty", "out of bounds"),
        ("Deep12Strict", "out of bounds"),
        ("NestedLetPoison", "out of bounds"),
        ("NestedChoose", "CHOOSE"),
    ];

    for (name, expected_substr) in cases {
        let empty_s1: [Option<tlx_value::Value>; 0] = [];
        for (ctx_name, cx) in [("const", Ctx::NONE), ("init", Ctx::init(&empty_s1))] {
            let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
            let Some(RootSymbol::Def(d)) = prog.lookup_root(name) else { panic!("missing {name}") };
            let ip = Interp::new(prog, Default::default()).unwrap();
            let call = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Default::default());
            let start = Instant::now();
            let err = ip.eval(&call, &Env::default(), &cx).expect_err(&format!("{name} ({ctx_name}) must fail")).to_string();
            let elapsed = start.elapsed();
            assert!(err.contains(expected_substr), "{name} ({ctx_name}): expected `{expected_substr}` in `{err}`");
            assert!(elapsed < Duration::from_secs(2), "{name} ({ctx_name}) took {elapsed:?} (expected fast non-exponential failure)");
        }
    }
}

/// Deferred-error memoization and poisoned-arg pre-deferral must preserve
/// TLC's lazy semantics for unused arguments, `KeepLazy` partial `LazyFcn`
/// applications, `depth::Guard` stack-overflow propagation, and `TLCSet`
/// side effects.
#[test]
fn deferred_error_memo_preserves_lazy_semantics_keep_lazy_depth_and_effects() {
    let body = r#"EXTENDS Naturals, Sequences, TLC

RECURSIVE FoldSet(_, _, _)
FoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE
         IN LET T == S \ {w}
            IN FoldSet(Op, Op(v, w), T)

\* 1. Unused failing accumulator and conditional recovery from poisoned thunk.
UnusedAcc == FoldSet(LAMBDA acc, x : 42, <<>>[1], {1, 2})
UnusedAccElem == FoldSet(LAMBDA acc, x : x, <<>>[1], {1, 2})
RecoverAtEnd == FoldSet(LAMBDA acc, x : IF x = 3 THEN 99 ELSE acc + <<>>[1], 0, {1, 2, 3})

\* 2. KeepLazy partial LazyFcn: fails strictly, succeeds under f[1] directly
\*    and through nested helper / poisoned-thunk wrappers.
F(f) == f[1]
G(g) == F(g)
H(g) == F([x \in {1, 2} |-> IF x = 1 THEN 10 ELSE g[2]])
PartialDirect == F([x \in {1, 2} |-> IF x = 1 THEN 10 ELSE <<>>[1]])
PartialNested == G([x \in {1, 2} |-> IF x = 1 THEN 10 ELSE <<>>[1]])
PartialThroughPoison == H(<<>>[1])
StrictFails == (LET Strict(f) == f IN Strict([x \in {1, 2} |-> IF x = 1 THEN 10 ELSE <<>>[1]]))

\* 3. depth::Guard stack overflow must NOT be deferred even when arg is unused.
RECURSIVE Inf(_)
Inf(n) == Inf(n + 1)
Ignore(a) == 42
DepthNotDeferred == Ignore(Inf(0))

\* 4. Effectful failing arguments (`TLCSet`) must NOT be cached or skipped.
BumpAndFail(k) == IF TLCSet(1, TLCGet(1) + 1) THEN <<>>[1] ELSE k
UseOnce(a) == a
UseEffectOnPoison(p) == UseOnce(IF TLCSet(1, TLCGet(1) + 1) THEN p ELSE 0)
EffectArgDirect ==
    /\ TLCSet(1, 0)
    /\ UseOnce(BumpAndFail(0)) = 0
EffectArgOnPoison ==
    /\ TLCSet(1, 0)
    /\ (LET Trigger(p) == UseEffectOnPoison(p) IN Trigger(<<>>[1])) = 0
"#;
    let (_dir, path) = write_spec("LazyInvariants", body);
    let empty_s1: [Option<tlx_value::Value>; 0] = [];

    for (ctx_name, cx) in [("const", Ctx::NONE), ("init", Ctx::init(&empty_s1))] {
        let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let lookup = |prog: &mut Program, name: &str| match prog.lookup_root(name) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("missing {name}"),
        };
        let ok_defs = [
            ("UnusedAcc", "42"),
            ("UnusedAccElem", "2"),
            ("RecoverAtEnd", "99"),
            ("PartialDirect", "10"),
            ("PartialNested", "10"),
            ("PartialThroughPoison", "10"),
        ]
        .map(|(n, want)| (n, lookup(&mut prog, n), want));
        let strict_fails = lookup(&mut prog, "StrictFails");
        let depth_not_deferred = lookup(&mut prog, "DepthNotDeferred");
        let eff_direct = lookup(&mut prog, "EffectArgDirect");
        let eff_poison = lookup(&mut prog, "EffectArgOnPoison");

        let ip = Interp::new(prog, Default::default()).unwrap();

        for (name, d, want) in &ok_defs {
            let call = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(*d), args: vec![] }, Default::default());
            let got = ip.eval(&call, &Env::default(), &cx).unwrap_or_else(|e| panic!("{name} ({ctx_name}): {e}"));
            assert_eq!(got.to_string(), *want, "{name} ({ctx_name})");
        }

        let strict_call = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(strict_fails), args: vec![] }, Default::default());
        let err = ip.eval(&strict_call, &Env::default(), &cx).expect_err("StrictFails must error").to_string();
        assert!(err.contains("out of bounds"), "StrictFails ({ctx_name}): {err}");

        let depth_call = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(depth_not_deferred), args: vec![] }, Default::default());
        let derr = ip.eval(&depth_call, &Env::default(), &cx).expect_err("DepthNotDeferred must error");
        assert!(
            derr.to_string().contains("recursion") || derr.to_string().contains("depth") || derr.to_string().contains("stack"),
            "DepthNotDeferred ({ctx_name}): unexpected error {derr}"
        );

        // Effectful failing args: `TLCSet(1, ...)` must run both eagerly
        // and when the deferred unmemoized thunk is forced in `UseOnce`,
        // leaving register 1 at 2 (never cached at 1 or skipped at 0).
        for (ename, d) in [("EffectArgDirect", eff_direct), ("EffectArgOnPoison", eff_poison)] {
            let ecall = tlx_sema::hir::Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: vec![] }, Default::default());
            let eerr = ip.eval(&ecall, &Env::default(), &cx).expect_err(&format!("{ename} must error")).to_string();
            assert!(eerr.contains("out of bounds"), "{ename} ({ctx_name}): {eerr}");
            let reg = tlx_sema::hir::Expr::new(
                ExprKind::Builtin {
                    op: tlx_sema::builtins::Builtin::TLCGet,
                    args: vec![tlx_sema::hir::Expr::new(ExprKind::Num(1), Default::default())],
                },
                Default::default(),
            );
            let count = ip.eval(&reg, &Env::default(), &Ctx::NONE).unwrap();
            assert_eq!(count, tlx_value::Value::Int(2), "{ename} ({ctx_name}): effectful failing arg must not be cached or skipped");
        }
    }
}

/// `KeepLazy` (`FnApp`-indexed) nested failing folds, pure `LazyFcn` /
/// `FilterSet` / deep-nested accumulators (even with `EXTENDS TLC`), and
/// 12+ nested `LET` definitions (including dead siblings and diamond refs)
/// must complete quickly without exponential blowup across `Ctx::NONE` and
/// `Ctx::init`, in both `code.rs` and `TLX_PARANOID=1` (`eval_tree`).
#[test]
fn keep_lazy_pure_lazy_accumulators_and_deep_lets_fail_fast() {
    use std::time::{Duration, Instant};

    let body = r#"EXTENDS Naturals, Sequences, FiniteSets, TLC

RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)

RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))

VariantGetOrElse(tag, variant, default) ==
    IF variant.tag = tag THEN variant.value ELSE default

\* 1. Reduced 17397a54 shapes: FnApp-indexed nested LET ApaFoldSet /
\*    ApaFoldSeqLeft folds with `(VariantGetOrElse("Tag", CHOOSE b \in {1} : ..., <<1>>))[1]`.
FnAppNestedFold ==
    LET L0(acc, x) == (VariantGetOrElse("Tag", CHOOSE b \in {1} : acc, <<1>>))[1]
        L1(acc, x) == ApaFoldSet(L0, acc, 1..2)
        L2(acc, x) == ApaFoldSeqLeft(L1, acc, <<1, 2>>)
        L3(acc, x) == ApaFoldSet(L2, acc, 1..2)
        L4(acc, x) == ApaFoldSeqLeft(L3, acc, <<1, 2>>)
        L5(acc, x) == ApaFoldSet(L4, acc, 1..2)
    IN (ApaFoldSet(L5, 0, 1..2))[1]

FnAppNestedFoldDeep6 ==
    LET L0(acc, x) == (VariantGetOrElse("Tag", CHOOSE b \in {1} : FALSE, <<1>>))[1]
        L1(acc, x) == ApaFoldSet(L0, acc, 1..4)
        L2(acc, x) == ApaFoldSeqLeft(L1, acc, <<1, 2, 3, 4>>)
        L3(acc, x) == ApaFoldSet(L2, acc, 1..4)
        L4(acc, x) == ApaFoldSeqLeft(L3, acc, <<1, 2, 3, 4>>)
        L5(acc, x) == ApaFoldSet(L4, acc, 1..4)
    IN (ApaFoldSet(L5, 0, 1..4))[1]

\* Syntactic perturbation: FnApp-indexed ApaFoldSeqLeft with swapped helper wrapper.
WrapIdx(x) == x[1]
FnAppSeqPerturbed ==
    LET Inner(acc, e) == <<>>[1]
        Mid(acc, e) == ApaFoldSeqLeft(Inner, acc, <<1, 2, 3, 4>>)
        Out(acc, e) == ApaFoldSet(Mid, acc, 1..4)
        Top(acc, e) == ApaFoldSeqLeft(Out, acc, <<1, 2, 3, 4>>)
    IN WrapIdx(ApaFoldSeqLeft(Top, 0, <<1, 2, 3, 4>>))

\* 2. Pure LazyFcn, FilterSet, and 10-deep nested tuple/record accumulators
\*    (in a module that EXTENDS TLC and uses :> / @@, with zero volatile calls).
F0(acc, x) == <<>>[1]
F1(acc, x) == ApaFoldSet(F0, acc, 1..4)
F2(acc, x) == ApaFoldSet(F1, acc, 1..4)
F3(acc, x) == ApaFoldSet(F2, acc, 1..4)
F4(acc, x) == ApaFoldSet(F3, acc, 1..4)

PureLazyFcnAcc == (ApaFoldSet(F4, [k \in 1..20 |-> k], 1..4))[1]
PureFilterSetAcc == (ApaFoldSet(F4, {k \in 1..20 : k > 0}, 1..4))[1]
Deep10TupleAcc == ApaFoldSet(F4, <<<<<<<<<<0>>>>>>>>>>, 1..4)
Deep10RecAcc ==
    LET r1 == [a |-> 0]
        r2 == [a |-> r1]
        r3 == [a |-> r2]
        r4 == [a |-> r3]
        r5 == [a |-> r4]
        r6 == [a |-> r5]
        r7 == [a |-> r6]
        r8 == [a |-> r7]
        r9 == [a |-> r8]
        r10 == [a |-> r9]
        map == (1 :> r10) @@ (2 :> r10)
    IN (ApaFoldSet(F4, map, 1..4))[1]

\* 3. 14-deep nested LETs with dead unreferenced LET siblings and diamond refs
\*    inside nested fold bodies (both strict and KeepLazy).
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
        a14 == IF TRUE THEN a13 ELSE a13
    IN a14
DeepLetStep(acc, x) == DeepLetBody(<<>>[1])
DeepLetMid(acc, x) == ApaFoldSet(DeepLetStep, DeepLetBody(acc), 1..4)
DeepLetOut(acc, x) == ApaFoldSet(DeepLetMid, DeepLetBody(acc), 1..4)
DeepLetTop(acc, x) == ApaFoldSet(DeepLetOut, DeepLetBody(acc), 1..4)
Deep14LetFold == (ApaFoldSet(DeepLetTop, 0, 1..4))[1]
\* 4. Direct (non-HO) KeepLazy recursive fold with LazyFcn, FilterSet,
\*    10-deep tuple, and 14-deep LETs (uses `bind_eager_arg` in both `const`
\*    and `init` contexts).
RECURSIVE DeepKeepLazy(_, _, _)
DeepKeepLazy(d, acc, S) ==
    IF d = 0 THEN (VariantGetOrElse("Tag", CHOOSE b \in {1} : FALSE, <<1>>))[1]
    ELSE IF S = {} THEN acc
    ELSE LET w == CHOOSE x \in S : TRUE
         IN DeepKeepLazy(d, DeepKeepLazy(d - 1, DeepLetBody(acc), 1..4), S \ {w})
DeepKeepLazyConst == (DeepKeepLazy(6, [k \in 1..20 |-> k], 1..4))[1]
DeepKeepLazyFilterConst == (DeepKeepLazy(6, {k \in 1..20 : k > 0}, 1..4))[1]
DeepKeepLazyTupleConst == (DeepKeepLazy(6, <<<<<<<<<<0>>>>>>>>>>, 1..4))[1]
"#;
    let (_dir, path) = write_spec("KeepLazyFast", body);
    let empty_s1: [Option<tlx_value::Value>; 0] = [];
    // Cases tested in both `const` (`Ctx::NONE`) and `init` (`Ctx::init`).
    let both_ctx_cases = [
        ("FnAppNestedFold", "boolean"),
        ("DeepKeepLazyConst", "choose"),
        ("DeepKeepLazyFilterConst", "choose"),
        ("DeepKeepLazyTupleConst", "choose"),
    ];
    // Deep higher-order `ApaFoldSet`/`ApaFoldSeqLeft` cases (`4^5`..`4^6`
    // leaves): in `Init` (`by_name == false`), `ApaFoldSet` uses
    // `bind_eager_arg` and pre-defers poisoned accumulators in O(1).
    let init_only_cases = [
        ("FnAppNestedFoldDeep6", "choose"),
        ("FnAppSeqPerturbed", "out of bounds"),
        ("PureLazyFcnAcc", "out of bounds"),
        ("PureFilterSetAcc", "out of bounds"),
        ("Deep10TupleAcc", "out of bounds"),
        ("Deep10RecAcc", "out of bounds"),
        ("Deep14LetFold", "out of bounds"),
    ];
    let run_case = |name: &str, expected_substr: &str, ctx_name: &str, cx: &Ctx<'_>| {
        let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let Some(RootSymbol::Def(d)) = prog.lookup_root(name) else { panic!("missing {name}") };
        let ip = Interp::new(prog, Default::default()).unwrap();
        let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("expected Op for {name}") };
        let start = Instant::now();
        let err = ip.eval(body, &Env::default(), cx).expect_err(&format!("{name} ({ctx_name}) must fail")).to_string();
        let elapsed = start.elapsed();
        assert!(err.to_lowercase().contains(expected_substr), "{name} ({ctx_name}): expected `{expected_substr}` in `{err}`");
        assert!(elapsed < Duration::from_secs(2), "{name} ({ctx_name}) took {elapsed:?} (expected fast non-exponential failure)");
    };
    for (name, expected_substr) in both_ctx_cases {
        run_case(name, expected_substr, "const", &Ctx::NONE);
        run_case(name, expected_substr, "init", &Ctx::init(&empty_s1));
    }
    for (name, expected_substr) in init_only_cases {
        run_case(name, expected_substr, "init", &Ctx::init(&empty_s1));
    }
}

/// Cross-mode `KeepLazy` isolation and `TLCSet` effect preservation under
/// `KeepLazy` (`FnApp` receiver) evaluation.
#[test]
fn keep_lazy_cross_mode_and_effects_are_preserved() {
    let body = r#"EXTENDS Naturals, Sequences, TLC

\* Cross-mode: reading a deferred partial LazyFcn under keep_lazy (f[1]) must
\* NOT satisfy a later strict read of the same thunk (f) in mode 0.
LazyThenStrict(f) ==
    IF f[1] = 10 THEN (LET Strict(z) == z IN Strict(f)) ELSE 1
PartialLazy == [x \in {1, 2} |-> IF x = 1 THEN 10 ELSE <<>>[1]]
LazyThenStrictFails == LazyThenStrict(PartialLazy)

\* Cross-mode: strict poison in mode 0 does NOT block keep_lazy evaluation of
\* a partial LazyFcn wrapping it.
F(f) == f[1]
H(g) == F([x \in {1, 2} |-> IF x = 1 THEN 10 ELSE g[2]])
PartialThroughPoison == H(<<>>[1])

\* KeepLazy effect preservation: TLCSet failing arguments inside f[1] must
\* execute their side effects every time (never over-cached or skipped).
BumpAndFail(k) == IF TLCSet(1, TLCGet(1) + 1) THEN <<>>[1] ELSE k
IndexArg(a) == a[1]
KeepLazyEffectDirect ==
    /\ TLCSet(1, 0)
    /\ IndexArg(BumpAndFail(0)) = 0
KeepLazyEffectOnPoison ==
    /\ TLCSet(1, 0)
    /\ (LET Trigger(p) == IndexArg(IF TLCSet(1, TLCGet(1) + 1) THEN p ELSE <<0>>) IN Trigger(<<>>[1])) = 0
KeepLazyEffectViaLazyFcn ==
    /\ TLCSet(1, 0)
    /\ (LET Run(fn) == IndexArg(fn[1])
        IN Run([k \in {1} |-> IF TLCSet(1, TLCGet(1) + 1) THEN <<>>[1] ELSE <<k>>])) = 0

\* EnvScope::clean_lets must NOT leak across shadowed params of a recursive LET.
\* On the 3rd evaluation (inside `Use(z)`), `BumpTwiceThenOk` succeeds and
\* returns 7; falsely caching `a` in `ThunkMemo::from_err` would turn this
\* valid `Ok` into a spurious error and leave register 1 at 2 instead of 3.
Use(z) == z
BumpTwiceThenOk ==
    IF TLCSet(1, TLCGet(1) + 1) THEN
        IF TLCGet(1) < 3 THEN <<>>[1] ELSE 7
    ELSE 0
CleanLetsShadowOk ==
    LET RECURSIVE Outer(_)
        Outer(x) ==
            LET a == x
            IN Use(<< IF FALSE THEN Outer(0) ELSE 0, a >>)
    IN /\ TLCSet(1, 0)
       /\ Outer(BumpTwiceThenOk) = << 0, 7 >>
       /\ TLCGet(1) = 3

CleanLetsShadowFail ==
    LET RECURSIVE Outer(_)
        Outer(x) ==
            LET a == x
            IN Use(<< IF FALSE THEN Outer(0) ELSE 0, a >>)
    IN /\ TLCSet(1, 0)
       /\ Outer(BumpAndFail(0)) = << 0, 0 >>

\* EnvScope::seen_lets must be per-Env, not shared across Binding::Name switches.
\* Call 1 (`Outer(1, BumpThreeThenOk, 0)`) defers `BumpThreeThenOk` (1), defers
\* `a` into `y` (2), call 2 (`flag = 0`) defers `a` into `Use(a)` (3), and
\* forcing `Use(a)` forces `y` -> `a` in env1 -> `BumpThreeThenOk` (4), which
\* succeeds with 9.
BumpThreeThenOk ==
    IF TLCSet(1, TLCGet(1) + 1) THEN
        IF TLCGet(1) < 4 THEN <<>>[1] ELSE 9
    ELSE 0
SeenDefsCrossEnvOk ==
    LET RECURSIVE Outer(_, _, _)
        Outer(flag, x, y) ==
            LET a == IF flag = 0 THEN << x, y >> ELSE x
            IN IF flag = 0 THEN Use(a)
               ELSE Outer(0, 0, a)
    IN /\ TLCSet(1, 0)
       /\ Outer(1, BumpThreeThenOk, 0) = << 0, 9 >>
       /\ TLCGet(1) = 4

SeenDefsCrossEnvFail ==
    LET RECURSIVE Outer(_, _, _)
        Outer(flag, x, y) ==
            LET a == IF flag = 0 THEN << x, y >> ELSE x
            IN IF flag = 0 THEN Use(a)
               ELSE Outer(0, 0, a)
    IN /\ TLCSet(1, 0)
       /\ Outer(1, BumpAndFail(0), 0) = << 0, 0 >>
"#;
    let (_dir, path) = write_spec("KeepLazyEffects", body);
    let empty_s1: [Option<tlx_value::Value>; 0] = [];

    for (ctx_name, cx) in [("const", Ctx::NONE), ("init", Ctx::init(&empty_s1))] {
        let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let lookup = |prog: &mut Program, name: &str| match prog.lookup_root(name) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("missing {name}"),
        };
        let partial_ok = lookup(&mut prog, "PartialThroughPoison");
        let lazy_then_strict = lookup(&mut prog, "LazyThenStrictFails");
        let eff_direct = lookup(&mut prog, "KeepLazyEffectDirect");
        let eff_poison = lookup(&mut prog, "KeepLazyEffectOnPoison");
        let eff_lazy_fcn = lookup(&mut prog, "KeepLazyEffectViaLazyFcn");
        let clean_lets_ok = lookup(&mut prog, "CleanLetsShadowOk");
        let clean_lets_fail = lookup(&mut prog, "CleanLetsShadowFail");
        let seen_cross_ok = lookup(&mut prog, "SeenDefsCrossEnvOk");
        let seen_cross_fail = lookup(&mut prog, "SeenDefsCrossEnvFail");

        let ip = Interp::new(prog, Default::default()).unwrap();

        let eval_body = |d: tlx_sema::hir::DefId| {
            let tlx_sema::hir::DefKind::Op(def_body) = &ip.prog.defs[d.idx()].kind else { panic!("expected Op") };
            ip.eval(def_body, &Env::default(), &cx)
        };

        assert_eq!(eval_body(partial_ok).unwrap().to_string(), "10", "PartialThroughPoison ({ctx_name})");
        assert_eq!(eval_body(clean_lets_ok).unwrap(), tlx_value::Value::Bool(true), "CleanLetsShadowOk ({ctx_name})");
        assert_eq!(eval_body(seen_cross_ok).unwrap(), tlx_value::Value::Bool(true), "SeenDefsCrossEnvOk ({ctx_name})");

        let lts_err = eval_body(lazy_then_strict).expect_err("LazyThenStrictFails must error").to_string();
        assert!(lts_err.contains("out of bounds"), "LazyThenStrictFails ({ctx_name}): {lts_err}");

        for (ename, d, expected_count) in [
            ("KeepLazyEffectDirect", eff_direct, 2),
            ("KeepLazyEffectOnPoison", eff_poison, 2),
            // `Run(fn)` eagerly forces the LazyFcn (1), `IndexArg(fn[1])` forces
            // `fn[1]` lazily (2), and `a[1]` forces the unmemoized deferred `a` (3).
            ("KeepLazyEffectViaLazyFcn", eff_lazy_fcn, 3),
            ("CleanLetsShadowFail", clean_lets_fail, 3),
            ("SeenDefsCrossEnvFail", seen_cross_fail, 4),
        ] {
            let eerr = eval_body(d).expect_err(&format!("{ename} must error")).to_string();
            assert!(eerr.contains("out of bounds"), "{ename} ({ctx_name}): {eerr}");
            let reg = tlx_sema::hir::Expr::new(
                ExprKind::Builtin {
                    op: tlx_sema::builtins::Builtin::TLCGet,
                    args: vec![tlx_sema::hir::Expr::new(ExprKind::Num(1), Default::default())],
                },
                Default::default(),
            );
            let count = ip.eval(&reg, &Env::default(), &Ctx::NONE).unwrap();
            assert_eq!(
                count,
                tlx_value::Value::Int(expected_count),
                "{ename} ({ctx_name}): effectful failing arg must run {expected_count} times"
            );
        }
    }
}

/// Higher-order recursive fold call-by-need binding eliminates O(2^D) Step-1 +
/// Step-K re-evaluation when fold bodies fail before reading `acc` (both when
/// mentioning `acc` in an unreached branch and when omitting `acc`), scales
/// linearly on 1,000-element succeeding folds, and preserves eager side-effect
/// order for `TLCSet` fold operators.
#[test]
fn ho_recursive_folds_are_call_by_need_linear_and_preserve_effects() {
    tlx_base::stack::run_on_big_stack(tlx_base::stack::EVAL_STACK_SIZE, || {
        use std::time::{Duration, Instant};

        let mut spec = String::from(
            r#"EXTENDS Naturals, Sequences, FiniteSets, TLC

RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE
         IN LET T == S \ {w}
            IN ApaFoldSet(Op, Op(v, w), T)

RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v
    ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))

\* Syntactic perturbation 1: LET RECURSIVE helper inside a higher-order def
\* (exercises `code.rs` `Node::Call` with `ho_recursive = true`) + LET-bound step.
LetRecFold(Op(_, _), base, S) ==
    LET RECURSIVE Loop(_, _)
        Loop(acc, rem) ==
            IF rem = {} THEN acc
            ELSE LET w == CHOOSE x \in rem : TRUE
                     next == Op(acc, w)
                 IN Loop(next, rem \ {w})
    IN Loop(base, S)

\* Syntactic perturbation 2: passing Op through a helper wrapper.
ApplyPair(F(_, _), x, y) == F(x, y)
RECURSIVE HelperFold(_, _, _)
HelperFold(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE
         IN HelperFold(Op, ApplyPair(Op, v, w), S \ {w})

\* 24-level failing chain mentioning `acc` in an unreached branch (Set).
F0(a, b) == <<>>[1]
"#,
        );
        for k in 1..=24 {
            spec.push_str(&format!("F{k}(a, b) == IF ApaFoldSet(F{}, 0, 1..3) = 0 THEN a ELSE 0\n", k - 1));
        }
        spec.push_str("Deep24SetStrict == ApaFoldSet(F24, 0, 1..3)\n");
        spec.push_str("Deep24SetKeepLazy == (ApaFoldSet(F24, 0, 1..3))[1]\n");

        // 24-level failing chain omitting `acc` completely (SeqLeft).
        spec.push_str("G0(a, b) == CHOOSE x \\in {1, 2} : FALSE\n");
        for k in 1..=24 {
            spec.push_str(&format!("G{k}(a, b) == IF ApaFoldSeqLeft(G{}, 0, <<1, 2, 3>>) = 0 THEN 1 ELSE 0\n", k - 1));
        }
        spec.push_str("Deep24SeqStrict == ApaFoldSeqLeft(G24, 0, <<1, 2, 3>>)\n");
        spec.push_str("Deep24SeqKeepLazy == (ApaFoldSeqLeft(G24, 0, <<1, 2, 3>>))[1]\n");

        // 24-level failing chain through LET RECURSIVE and helper-wrapper folds.
        spec.push_str("H0(a, b) == <<>>[1]\n");
        for k in 1..=24 {
            let folder = if k % 2 == 0 { "LetRecFold" } else { "HelperFold" };
            spec.push_str(&format!("H{k}(a, b) == IF {folder}(H{}, 0, 1..3) = 0 THEN a ELSE 0\n", k - 1));
        }
        spec.push_str("Deep24Perturbed == LetRecFold(H24, 0, 1..3)\n");

        spec.push_str(
            r#"
\* 1,000-element succeeding fold (verifies O(K) scaling via proven-effect-free
\* ThunkMemo + OpVal::Lambda effect_cache).
Sum1000 == ApaFoldSet(LAMBDA acc, x : acc + x, 0, 1..1000)
Sum1000LetRec == LetRecFold(LAMBDA acc, x : acc + x, 0, 1..1000)

\* Repeated reads of `acc` inside a 25-step fold stay O(K) in both `const` and
\* `init` thanks to call-by-need ThunkMemo.
Diamond25 == ApaFoldSet(LAMBDA acc, x : IF acc < 0 THEN 0 ELSE acc + 1, 0, 1..25)

\* RecoverAtEnd: Step 1 and 2 would fail if forced, Step 3 ignores `acc`.
RecoverAtEnd == ApaFoldSet(LAMBDA acc, x : IF x = 3 THEN 99 ELSE acc + <<>>[1], 0, 1..3)

\* Effectful fold: TLCSet must run on every step when `acc` is read, and in
\* eager `init` mode must run left-to-right (1..5 -> 12345) even when `acc` is
\* ignored.
EffectSum ==
    /\ TLCSet(1, 0)
    /\ ApaFoldSet(LAMBDA acc, x : IF TLCSet(1, TLCGet(1) + 1) THEN acc + x ELSE 0, 0, 1..5) = 15
    /\ TLCGet(1) = 5
EffectOrderInit ==
    /\ TLCSet(1, 0)
    /\ ApaFoldSet(LAMBDA acc, x : IF TLCSet(1, TLCGet(1) * 10 + x) THEN x ELSE 0, 0, 1..5) = 5
    /\ TLCGet(1) = 12345
"#,
        );

        let (_dir, path) = write_spec("HoRecFoldCbn", &spec);
        let empty_s1: [Option<tlx_value::Value>; 0] = [];

        for (ctx_name, cx) in [("const", Ctx::NONE), ("init", Ctx::init(&empty_s1))] {
            let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
            let lookup = |prog: &mut Program, name: &str| match prog.lookup_root(name) {
                Some(RootSymbol::Def(d)) => d,
                _ => panic!("missing {name}"),
            };
            let fail_cases = [
                ("Deep24SetStrict", lookup(&mut prog, "Deep24SetStrict"), "out of bounds"),
                ("Deep24SetKeepLazy", lookup(&mut prog, "Deep24SetKeepLazy"), "out of bounds"),
                ("Deep24SeqStrict", lookup(&mut prog, "Deep24SeqStrict"), "choose"),
                ("Deep24SeqKeepLazy", lookup(&mut prog, "Deep24SeqKeepLazy"), "choose"),
                ("Deep24Perturbed", lookup(&mut prog, "Deep24Perturbed"), "out of bounds"),
            ];
            let sum1000 = lookup(&mut prog, "Sum1000");
            let sum1000_let = lookup(&mut prog, "Sum1000LetRec");
            let diamond25 = lookup(&mut prog, "Diamond25");
            let recover = lookup(&mut prog, "RecoverAtEnd");
            let eff_sum = lookup(&mut prog, "EffectSum");
            let eff_order = lookup(&mut prog, "EffectOrderInit");
            let ip = Interp::new(prog, Default::default()).unwrap();

            let eval_def = |d: tlx_sema::hir::DefId| {
                let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("expected Op") };
                ip.eval(body, &Env::default(), &cx)
            };

            for (name, d, expected_substr) in fail_cases {
                let start = Instant::now();
                let err = eval_def(d).expect_err(&format!("{name} ({ctx_name}) must fail")).to_string();
                let elapsed = start.elapsed();
                assert!(err.to_lowercase().contains(expected_substr), "{name} ({ctx_name}): `{err}`");
                assert!(elapsed < Duration::from_millis(200), "{name} ({ctx_name}) took {elapsed:?} (limit 200ms)");
            }

            for (name, d, expected) in [
                ("Sum1000", sum1000, tlx_value::Value::Int(500_500)),
                ("Sum1000LetRec", sum1000_let, tlx_value::Value::Int(500_500)),
                ("Diamond25", diamond25, tlx_value::Value::Int(25)),
                ("RecoverAtEnd", recover, tlx_value::Value::Int(99)),
                ("EffectSum", eff_sum, tlx_value::Value::Bool(true)),
            ] {
                let start = Instant::now();
                let val = eval_def(d).unwrap_or_else(|e| panic!("{name} ({ctx_name}): {e}"));
                let elapsed = start.elapsed();
                assert_eq!(val, expected, "{name} ({ctx_name})");
                assert!(elapsed < Duration::from_millis(200), "{name} ({ctx_name}) took {elapsed:?} (limit 200ms)");
            }
            if ctx_name == "init" {
                assert_eq!(eval_def(eff_order).unwrap(), tlx_value::Value::Bool(true), "EffectOrderInit (init)");
            }
        }
    });
}

/// Deterministic `ENABLED` in nested fold bodies and failing initial
/// accumulators fails fast (< 200ms) while sibling un-`ENABLED` primes and
/// volatile `TLCSet` effects inside `ENABLED` remain uncached.
#[test]
fn enabled_state_level_defer_fast_and_sound() {
    tlx_base::stack::run_on_big_stack(tlx_base::stack::EVAL_STACK_SIZE, || {
        use std::time::{Duration, Instant};

        let mut spec = String::from(
            "EXTENDS Naturals, Sequences, FiniteSets, TLC\nVARIABLES x, y\n\
             RECURSIVE ApaFoldSet(_, _, _)\n\
             ApaFoldSet(Op(_, _), v, S) == IF S = {} THEN v ELSE LET w == CHOOSE e \\in S : TRUE IN LET T == S \\ {w} IN ApaFoldSet(Op, Op(v, w), T)\n\
             RECURSIVE ApaFoldSeqLeft(_, _, _)\n\
             ApaFoldSeqLeft(Op(_, _), v, s) == IF s = <<>> THEN v ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))\n\
             LetRecFold(Op(_, _), base, S) == LET RECURSIVE Loop(_, _) Loop(acc, rem) == IF rem = {} THEN acc ELSE LET w == CHOOSE e \\in rem : TRUE IN Loop(Op(acc, w), rem \\ {w}) IN Loop(base, S)\n\
             Step == x' = x + 1 /\\ UNCHANGED y\nCanStep == ENABLED Step\n\
             Deep24WithOp(Op(_)) ==\n  LET F0(a, b) == IF ENABLED FALSE THEN a ELSE <<>>[1]\n",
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
            let step = match k % 3 {
                0 => format!("ApaFoldSet(F{}, 0, 1..3)", k - 1),
                1 => format!("ApaFoldSeqLeft(F{}, 0, <<1, 2, 3>>)", k - 1),
                _ => format!("LetRecFold(F{}, 0, 1..3)", k - 1),
            };
            spec.push_str(&format!("      F{k}(a, b) == IF ({} \\/ TRUE) /\\ {step} = 0 THEN a ELSE 0\n", probes[k % probes.len()]));
        }
        spec.push_str(
            "  IN ApaFoldSet(F24, 0, 1..3)\n\
             Deep24Enabled == Deep24WithOp(LAMBDA p : x' = p)\n\
             BadInitAcc == ENABLED (~(([k \\in {\"present\"} |-> k][\"missing\"] = \"a\") /\\ {1}' = {1}' /\\ UNCHANGED {1, 2}))\n\
             FailInitStrict == ApaFoldSet(LAMBDA acc, e : ApaFoldSet(LAMBDA a2, e2 : a2 \\/ acc, acc, 1..6), BadInitAcc, 1..6)\n\
             FailInitKeepLazy == (ApaFoldSet(LAMBDA acc, e : ApaFoldSet(LAMBDA a2, e2 : a2 \\/ acc, acc, 1..6), BadInitAcc, 1..6))[1]\n\
             VolFold == TLCSet(1, 0) /\\ ApaFoldSet(LAMBDA acc, e : IF ENABLED (TLCSet(1, TLCGet(1) + 1) /\\ x' = e) THEN acc + e ELSE 0, 0, 1..5) = 15 /\\ TLCGet(1) = 5\n\
             SharedLamProbe(F(_)) == ENABLED (\\E v \\in {1, 2} : x' = v /\\ (IF ENABLED F(1) THEN F(2) ELSE FALSE))\n\
             SharedLamModeCheck == SharedLamProbe(LAMBDA p : x' = p)\n\
             SiblingLetModeCheck == ENABLED (\\E v \\in {1, 2} : x' = v /\\ (LET A == x' = 2 IN ENABLED A /\\ A))\n\
             UnprimedComp == (x = 0) \\cdot (x = 0)\n\
             CompFoldMustFail == (ApaFoldSet(LAMBDA acc, e : (ENABLED (x' = 0 /\\ y' = 0 /\\ (acc = TRUE))) /\\ acc, UnprimedComp, {1}))[1]\n",
        );
        let (_dir, path) = write_spec("EnabledDefer", &spec);
        let mut prog = Program::load(&path, &[]).unwrap();
        let def = |p: &mut Program, n: &str| match p.lookup_root(n) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("missing {n}"),
        };
        let fails = [
            ("Deep24Enabled", "out of bounds"),
            ("FailInitStrict", "domain"),
            ("FailInitKeepLazy", "domain"),
            ("CompFoldMustFail", "action composition"),
        ]
        .map(|(n, sub)| (n, def(&mut prog, n), sub));
        let oks = ["VolFold", "SharedLamModeCheck", "SiblingLetModeCheck"].map(|n| (n, def(&mut prog, n)));
        let ip = Interp::new(prog, Default::default()).unwrap();
        let state = [tlx_value::Value::Int(0), tlx_value::Value::Int(0)];
        let init_s1 = [Some(tlx_value::Value::Int(0)), Some(tlx_value::Value::Int(0))];
        for (ctx_name, cx) in [("state", Ctx::state(&state, 0)), ("init", Ctx::init(&init_s1))] {
            let eval_def = |d: tlx_sema::hir::DefId| {
                let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
                ip.eval(body, &Env::default(), &cx)
            };
            for (name, d, substr) in fails {
                let start = Instant::now();
                let err = eval_def(d).expect_err(&format!("{name} ({ctx_name}) must fail")).to_string();
                assert!(err.to_lowercase().contains(substr), "{name} ({ctx_name}): {err}");
                assert!(start.elapsed() < Duration::from_millis(200), "{name} ({ctx_name}) too slow");
            }
            for (name, d) in oks {
                assert_eq!(eval_def(d).unwrap(), tlx_value::Value::Bool(true), "{name} ({ctx_name})");
            }
        }
    });
}

/// `#467` (`tlx-004`) primed, shifted (`Init` `ENABLED`, `Compose` RHS), and
/// fixed-frame `Prime`/`Unchanged` nested failing folds must complete linearly
/// (`O(M * N)`, `< 500 ms`) across `ApaFoldSet`, `ApaFoldSeqLeft`, and user
/// `RECURSIVE` / 3-binder folds, in both strict and `KeepLazy` (`FoldInFunction`)
/// shapes.
#[test]
fn primed_shifted_and_action_nested_failing_folds_stay_linear() {
    tlx_base::stack::run_on_big_stack(tlx_base::stack::EVAL_STACK_SIZE, || {
        use std::time::{Duration, Instant};

        let mut spec = String::from(
            r#"EXTENDS Naturals, Sequences, FiniteSets, TLC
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

UserRecFold3(Op(_, _, _), base, S) ==
    LET RECURSIVE Loop(_, _)
        Loop(acc, rem) ==
            IF rem = {} THEN acc
            ELSE LET w == CHOOSE e \in rem : TRUE
                 IN Loop(Op(acc, w, 1), rem \ {w})
    IN Loop(base, S)

\* 12-deep nested failing folds across ApaFoldSet, ApaFoldSeqLeft, and
\* 3-argument user RECURSIVE fold (both strict and KeepLazy function-valued).
P0(a, b) == IF x >= 0 THEN 1 \div 0 ELSE a
"#,
        );
        for k in 1..=12 {
            let call = match k % 3 {
                0 => format!("ApaFoldSet(P{}, 0, 1..3)", k - 1),
                1 => format!("ApaFoldSeqLeft(P{}, 0, <<1, 2, 3>>)", k - 1),
                _ => format!("UserRecFold3(LAMBDA acc, e, c : P{}(acc, e + c), 0, 1..3)", k - 1),
            };
            spec.push_str(&format!("P{k}(a, b) == IF {call} = 0 THEN a ELSE a\n"));
        }
        spec.push_str(
            r#"NestedFail == ApaFoldSet(P12, 0, 1..3)
NestedFailLazy == ([i \in {1, 2} |-> IF i = 1 THEN ApaFoldSet(P12, 0, 1..3) ELSE <<>>[1]])[1]

\* Primed `(NestedFold)'`, Init `ENABLED`, and `A \cdot B` Compose RHS:
PrimedFail == (NestedFail)'
PrimedFailLazy == (NestedFailLazy)'
InitEnabledFail == ENABLED (x' = 1 /\ NestedFail = 0)
InitEnabledFailLazy == ENABLED (x' = 1 /\ NestedFailLazy = 0)
ComposeRhsFail == (x' = 1 /\ y' = 0) \cdot (NestedFail = 0 /\ x' = 2)

\* Unprimed Next fold body reading `x'` and `UNCHANGED y` directly:
Q0(a, b) == IF x' = 1 /\ UNCHANGED y THEN <<>>[1] ELSE a
"#,
        );
        for k in 1..=12 {
            let call =
                if k % 2 == 0 { format!("ApaFoldSet(Q{}, 0, 1..3)", k - 1) } else { format!("ApaFoldSeqLeft(Q{}, 0, <<1, 2, 3>>)", k - 1) };
            spec.push_str(&format!("Q{k}(a, b) == IF x' = 1 /\\ UNCHANGED y /\\ {call} = 0 THEN a ELSE a\n"));
        }
        spec.push_str("ActionPrimeFoldFail == ApaFoldSet(Q12, 0, 1..3)\n");
        // Recovering variant under Prime/Unchanged: step 3 ignores poisoned `acc`
        // so the fold succeeds linearly while still reading `x'` and `UNCHANGED y`.
        spec.push_str(
            "ActionPrimeRecover == ApaFoldSet(LAMBDA acc, k : IF k = 3 THEN (IF UNCHANGED y THEN x' + 10 ELSE 0) ELSE acc + (1 \\div 0), 0, 1..3)\n",
        );

        let (_dir, path) = write_spec("PrimedShiftedFolds", &spec);
        let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let def = |p: &mut Program, n: &str| match p.lookup_root(n) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("missing {n}"),
        };
        let defs = [
            ("PrimedFail", def(&mut prog, "PrimedFail"), "\\div"),
            ("PrimedFailLazy", def(&mut prog, "PrimedFailLazy"), "\\div"),
            ("InitEnabledFail", def(&mut prog, "InitEnabledFail"), "\\div"),
            ("InitEnabledFailLazy", def(&mut prog, "InitEnabledFailLazy"), "\\div"),
            ("ComposeRhsFail", def(&mut prog, "ComposeRhsFail"), "\\div"),
            ("ActionPrimeFoldFail", def(&mut prog, "ActionPrimeFoldFail"), "out of bounds"),
        ];
        let recover_d = def(&mut prog, "ActionPrimeRecover");
        let ip = Interp::new(prog, Default::default()).unwrap();

        let s0 = [tlx_value::Value::Int(0), tlx_value::Value::Int(7)];
        let s1 = [Some(tlx_value::Value::Int(1)), Some(tlx_value::Value::Int(7))];
        let init_s1 = [Some(tlx_value::Value::Int(0)), Some(tlx_value::Value::Int(7))];

        for (name, d, expected_substr) in defs {
            let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
            let cx = if name.starts_with("InitEnabled") { Ctx::init(&init_s1) } else { Ctx::action(&s0, &s1, 0) };
            let start = Instant::now();
            let err = ip.eval(body, &Env::default(), &cx).expect_err(&format!("{name} must fail")).to_string();
            let elapsed = start.elapsed();
            assert!(err.to_lowercase().contains(expected_substr), "{name}: unexpected error `{err}`");
            assert!(elapsed < Duration::from_millis(500), "{name} took {elapsed:?} (limit 500ms)");
        }

        let tlx_sema::hir::DefKind::Op(rec_body) = &ip.prog.defs[recover_d.idx()].kind else { panic!("Op") };
        let start = Instant::now();
        let val = ip.eval(rec_body, &Env::default(), &Ctx::action(&s0, &s1, 0)).unwrap();
        assert_eq!(val, tlx_value::Value::Int(11));
        assert!(start.elapsed() < Duration::from_millis(500));
    });
}

/// Soundness / anti-aliasing frame-isolation regressions (`[P0]`):
/// 1. Nested `ENABLED` under `(Op(a))'` must never cache branch 1's `x' = 1`
///    into branch 2 (`x' = 2`).
/// 2. `A \cdot B` (`Compose`) across multiple intermediate `mid` states must
///    never alias an outer `shifted = true` thunk across `mid_1` and `mid_2`.
/// 3. Action operator thunk reading `x'` across `Enumerator` `s1` backtracking
///    (`x' \in {0, 1}`) must never let `x' = 0` poison `x' = 1`.
/// 4. Escaped `Snap` (`LambdaFcn`) evaluated on another thread must never
///    collide with the target thread's `state_frame_id` counter.
#[test]
fn state_frame_id_prevents_aliasing_across_enabled_compose_backtrack_and_threads() {
    let spec = r#"EXTENDS Naturals
VARIABLE x

\* 1. Nested ENABLED under `(Op(a))'`:
\*    In Init, `x = 0` is already assigned so outer `ENABLED` runs with
\*    `shifted = true`. Inside it, `(OuterPrimed(x))'` binds `a = x` under
\*    `(primed = true, shifted = true)` and runs an inner `ENABLED` whose
\*    primed test `(a = 2)'` ALSO has `(primed = true, shifted = true)` while
\*    mutating/backtracking `x'` across `{1, 2}`.
OuterPrimed(a) == ENABLED (x' \in {1, 2} /\ (a = 2)')
NestedEnabledPrimed == ENABLED (x' = 0 /\ (OuterPrimed(x))')

\* Variant where outer thunk is eagerly forced to a deferred error on `x = 0`
\* before entering inner `ENABLED` where `x' = 2` succeeds:
OuterPrimedDiv(a) == ENABLED (x' \in {0, 2} /\ (x' > 0 /\ (a = 1)'))
NestedEnabledPrimedDiv == ENABLED (x' = 0 /\ (OuterPrimedDiv(2 \div x))')

\* 2. `A \cdot B` (Compose) across multiple intermediate `mid` states:
\*    An outer `shifted = true` thunk reading `x` (entered via Init `ENABLED`
\*    or an outer `\cdot`) is evaluated inside `B` across `mid_1` (`x = 1`,
\*    fails) and `mid_2` (`x = 2`, succeeds).
CheckMid(a) == (x' \in {1, 2}) \cdot (a = 2 /\ x' = 3)
ComposeShiftedNoAlias == ENABLED CheckMid(x)
ComposeOuterShifted == (x' = 0) \cdot CheckMid(x)

CheckMidDiv(a) == (x' \in {1, 2}) \cdot (x > 1 /\ a = 1 /\ x' = 3)
ComposeShiftedDivNoPoison == ENABLED CheckMidDiv(1 \div (x - 1))

\* 3. Action operator thunk reading `x'` across Enumerator `s1` backtracking:
\*    `GuardDiv(e)` receives `e = 1 \div x'`, which errors before `x'` is
\*    assigned (or when `x' = 0`) and succeeds when `x' = 1`.
GuardDiv(e) == ENABLED (x' \in {0, 1} /\ x' > 0 /\ e = 1)
BacktrackNoPoison == GuardDiv(1 \div x')

\* Direct Enumerator action backtracking with `Op(e)` in `Next`:
NextGuard(e) == x' \in {0, 1} /\ (x' > 0 /\ e = 1)
NextBacktrack == NextGuard(1 \div x')

\* 4. Populated `ThunkMemo` anti-aliasing tests (forcing `ThunkMemo` to cache
\*    `Ok(0)` or `Err(\div 0)` in an outer frame before reading the same thunk
\*    inside inner `ENABLED`, `Compose`, and `s1` backtracking):
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN ApaFoldSet(Op, Op(v, w), S \ {w})

\* Evil Case A: `(... = TRUE)'` forces `ApaFoldSet` through `Interp::eval`
\* under `(primed = true, shifted = true)`: Step 1 binds `acc` with a
\* frame-stamped `ThunkMemo::effect_free`, Step 2 forces `acc = 0` (populating
\* `Ok(0)` in `acc.memo`), then inner `ENABLED` reads `(acc = 2)'` under the
\* same `(primed = true, shifted = true)` flags while mutating `x'` across `{1, 2}`.
PopulatedPrimedEnabled ==
    ENABLED (x' = 0 /\ (ApaFoldSet(
        LAMBDA acc, k : IF k = 1 THEN x ELSE (acc = 0 /\ ENABLED (x' \in {1, 2} /\ (acc = 2)')),
        0, 1..2) = TRUE)')

\* Evil Case B: `ApaFoldSet(...) = TRUE` runs through `Interp::eval` in outer
\* `shifted = true`: Step 1 binds `acc` with a frame-stamped `ThunkMemo`, Step 2
\* forces `acc = 0` (populating `Ok(0)`), then `Compose` iterates `mid_1`
\* (`x = 1`) and `mid_2` (`x = 2`) under `shifted = true`.
PopulatedComposeShifted ==
    ENABLED (x' = 3 /\ (ApaFoldSet(
        LAMBDA acc, k : IF k = 1 THEN x ELSE (acc = 0 /\ ENABLED ((x' \in {1, 2}) \cdot (acc = 2 /\ x' = 3))),
        0, 1..2) = TRUE))

\* Evil Case C: `e = 1 \div x'` eagerly fails at `x' = 0` and populates
\* `ThunkMemo::from_err` with `FrameAction`, then inner `ENABLED` backtracks
\* `x' \in {0, 1}` and succeeds at `x' = 1` without being poisoned.
GuardFold(e) == ApaFoldSet(LAMBDA acc, k : ENABLED (x' \in {0, 1} /\ x' > 0 /\ acc = 1), e, {1})
PopulatedBacktrackErr == GuardFold(1 \div x')

\* 5. Escaped LazyFcn snapshot capturing `x` and evaluating `x'` on another thread:
MakeSnap(a) == [i \in Nat |-> ENABLED (x' \in {1, 2} /\ (a = 2)')]
EscapedSnap == MakeSnap(x)
"#;

    let (_dir, path) = write_spec("FrameIsolation", spec);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let def = |p: &mut Program, n: &str| match p.lookup_root(n) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("missing {n}"),
    };
    let check_defs = [
        ("NestedEnabledPrimed", def(&mut prog, "NestedEnabledPrimed")),
        ("NestedEnabledPrimedDiv", def(&mut prog, "NestedEnabledPrimedDiv")),
        ("ComposeShiftedNoAlias", def(&mut prog, "ComposeShiftedNoAlias")),
        ("ComposeOuterShifted", def(&mut prog, "ComposeOuterShifted")),
        ("ComposeShiftedDivNoPoison", def(&mut prog, "ComposeShiftedDivNoPoison")),
        ("BacktrackNoPoison", def(&mut prog, "BacktrackNoPoison")),
        ("PopulatedPrimedEnabled", def(&mut prog, "PopulatedPrimedEnabled")),
        ("PopulatedComposeShifted", def(&mut prog, "PopulatedComposeShifted")),
        ("PopulatedBacktrackErr", def(&mut prog, "PopulatedBacktrackErr")),
    ];
    let next_bt = def(&mut prog, "NextBacktrack");
    let escaped_d = def(&mut prog, "EscapedSnap");
    let ip = Interp::new(prog, Default::default()).unwrap();

    let init_s1 = [Some(tlx_value::Value::Int(0))];
    let s0 = [tlx_value::Value::Int(0)];
    let s1 = [Some(tlx_value::Value::Int(3))];
    let s1_zero = [Some(tlx_value::Value::Int(0))];

    for (name, d) in check_defs {
        let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
        let cx = match name {
            "BacktrackNoPoison" | "ComposeOuterShifted" => Ctx::action(&s0, &s1, 0),
            "PopulatedBacktrackErr" => Ctx::action(&s0, &s1_zero, 0),
            _ => Ctx::init(&init_s1),
        };
        let val = ip.eval(body, &Env::default(), &cx).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(val, tlx_value::Value::Bool(true), "{name} must return TRUE without frame aliasing");
    }

    // Verify `NextBacktrack` through real `Interp::successors` enumeration.
    let tlx_sema::hir::DefKind::Op(next_body) = &ip.prog.defs[next_bt.idx()].kind else { panic!("Op") };
    let action = tlx_eval::enumerate::Action {
        name: "NextBacktrack".into(),
        expr: next_body.clone(),
        env: Env::default(),
        def: Some(next_bt),
        at: None,
    };
    let mut succs = Vec::new();
    ip.successors(&s0, 0, &action, &mut |st| {
        succs.push(st[0].clone().unwrap());
        Ok(true)
    })
    .unwrap();
    assert_eq!(succs, vec![tlx_value::Value::Int(1)]);

    // Cross-thread `Snap` isolation: create `EscapedSnap` on a fresh thread
    // (whose frame counter starts from its own block) and apply it on another
    // fresh thread.
    let tlx_sema::hir::DefKind::Op(esc_body) = &ip.prog.defs[escaped_d.idx()].kind else { panic!("Op") };
    let esc_body = esc_body.clone();
    let ip_a = ip.clone();
    let fcn = std::thread::spawn(move || {
        let s0 = [tlx_value::Value::Int(0)];
        ip_a.eval(&esc_body, &Env::default(), &Ctx::state(&s0, 0)).unwrap()
    })
    .join()
    .unwrap();
    let applied = std::thread::spawn(move || tlx_value::ops::apply(&fcn, &tlx_value::Value::Int(1)).unwrap()).join().unwrap();
    assert_eq!(applied, tlx_value::Value::Bool(true));
}

/// 20-deep nested 0-ary `LET`, state-level (`StateMemo`), and constant-level
/// (`const_cache` + `const_lazy_cache`) partial function chains evaluated under
/// `KeepLazy` must stay `O(D)` (`< 100 ms`), never `O(2^D)`.
#[test]
fn keep_lazy_deep_partial_def_chains_stay_linear() {
    use std::time::{Duration, Instant};

    let mut spec = String::from("EXTENDS Naturals\nVARIABLE x\n");

    // 1. 20-deep nested 0-ary LET definitions (non-constant, reading `x`):
    spec.push_str("LetChain ==\n  LET f1 == [i \\in {1, 2} |-> IF i = 1 THEN x + 42 ELSE 1 \\div 0]\n");
    for k in 2..=20 {
        spec.push_str(&format!("      f{k} == [i \\in {{1, 2}} |-> IF i = 1 THEN f{}[1] ELSE 1 \\div 0]\n", k - 1));
    }
    spec.push_str("  IN f20[1]\n");

    // 2. 20-deep nested 0-ary state-level (`def_state_cacheable`) definitions:
    spec.push_str("S1 == [i \\in {1, 2} |-> IF i = 1 THEN x + 42 ELSE 1 \\div 0]\n");
    for k in 2..=20 {
        spec.push_str(&format!("S{k} == [i \\in {{1, 2}} |-> IF i = 1 THEN S{}[1] ELSE 1 \\div 0]\n", k - 1));
    }
    spec.push_str("StateChain == S20[1]\n");

    // 3. 20-deep nested 0-ary constant (`def_const`) definitions (both
    //    succeeding at `[1]` and failing at `[1]`):
    spec.push_str("C1 == [i \\in {1, 2} |-> IF i = 1 THEN 42 ELSE 1 \\div 0]\n");
    for k in 2..=20 {
        spec.push_str(&format!("C{k} == [i \\in {{1, 2}} |-> IF i = 1 THEN C{}[1] ELSE 1 \\div 0]\n", k - 1));
    }
    spec.push_str("ConstChainOk == C20[1]\n");

    spec.push_str("E1 == [i \\in {1, 2} |-> IF i = 1 THEN 1 \\div 0 ELSE 1 \\div 0]\n");
    for k in 2..=20 {
        spec.push_str(&format!("E{k} == [i \\in {{1, 2}} |-> IF i = 1 THEN E{}[1] ELSE 1 \\div 0]\n", k - 1));
    }
    spec.push_str("ConstChainErr == E20[1]\n");

    let (_dir, path) = write_spec("KeepLazyChains", &spec);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let def = |p: &mut Program, n: &str| match p.lookup_root(n) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("missing {n}"),
    };
    let let_d = def(&mut prog, "LetChain");
    let state_d = def(&mut prog, "StateChain");
    let const_ok_d = def(&mut prog, "ConstChainOk");
    let const_err_d = def(&mut prog, "ConstChainErr");
    let ip = Interp::new(prog, Default::default()).unwrap();

    let s0 = [tlx_value::Value::Int(0)];
    let cache = tlx_eval::eval::DefCache::default();
    let cx = Ctx::state(&s0, 0).with_cache(&cache);

    for (name, d) in [("LetChain", let_d), ("StateChain", state_d), ("ConstChainOk", const_ok_d)] {
        let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
        let start = Instant::now();
        let val = ip.eval(body, &Env::default(), &cx).unwrap_or_else(|e| panic!("{name}: {e}"));
        let elapsed = start.elapsed();
        assert_eq!(val, tlx_value::Value::Int(42), "{name}");
        assert!(elapsed < Duration::from_millis(100), "{name} took {elapsed:?} (limit 100ms)");
    }

    let tlx_sema::hir::DefKind::Op(err_body) = &ip.prog.defs[const_err_d.idx()].kind else { panic!("Op") };
    let start = Instant::now();
    let err = ip.eval(err_body, &Env::default(), &cx).expect_err("ConstChainErr must fail").to_string();
    let elapsed = start.elapsed();
    assert!(err.contains("\\div"), "ConstChainErr: {err}");
    assert!(elapsed < Duration::from_millis(100), "ConstChainErr took {elapsed:?} (limit 100ms)");
}

/// Shared-dependency `KeepLazy` diamonds (`Fprev[1] + Fprev[1]`) across
/// state-level definitions, `LET` definitions, and constant definitions — for
/// both strict-safe tuples (`<<...>>`) and partial functions — must share their
/// cached `KeepLazy` results in O(D) (`< 100 ms`) without leaking `KeepLazy`
/// results into strict reads.
#[test]
fn keep_lazy_shared_dependency_diamonds_stay_linear() {
    use std::time::{Duration, Instant};

    let mut spec = String::from("EXTENDS Naturals, FiniteSets\nVARIABLE x\n");

    // 1. 20-deep state-level tuple diamond: F0 == <<x>>, Fk == <<F_{k-1}[1] + F_{k-1}[1]>>
    spec.push_str("F0 == <<x>>\n");
    for k in 1..=20 {
        spec.push_str(&format!("F{k} == <<F{}[1] + F{}[1]>>\n", k - 1, k - 1));
    }
    spec.push_str("StateTupleDiamond == F20[1]\n");

    // 2. 20-deep LET tuple diamond:
    spec.push_str("LetTupleDiamond ==\n  LET g0 == <<x>>\n");
    for k in 1..=20 {
        spec.push_str(&format!("      g{k} == <<g{}[1] + g{}[1]>>\n", k - 1, k - 1));
    }
    spec.push_str("  IN g20[1]\n");

    // 3. State-level partial-function shared read (`P0[1] + P0[1]` shares one
    //    `LambdaFcn` memo in `StateMemo::lazy_defs` without re-evaluating `P0`):
    spec.push_str(
        "P0 == [i \\in {1, 2} |-> IF i = 1 THEN x + 10 ELSE 1 \\div 0]\n\
         StatePartialShared == P0[1] + P0[1]\n",
    );

    // 4. 20-deep LET partial-function diamond:
    spec.push_str("LetPartialDiamond ==\n  LET q0 == [i \\in {1, 2} |-> IF i = 1 THEN x ELSE 1 \\div 0]\n");
    for k in 1..=20 {
        spec.push_str(&format!("      q{k} == [i \\in {{1, 2}} |-> IF i = 1 THEN q{}[1] + q{}[1] ELSE 1 \\div 0]\n", k - 1, k - 1));
    }
    spec.push_str("  IN q20[1]\n");

    // 5. 20-deep constant partial-function diamond:
    spec.push_str("C0 == [i \\in {1, 2} |-> IF i = 1 THEN 1 ELSE 1 \\div 0]\n");
    for k in 1..=20 {
        spec.push_str(&format!("C{k} == [i \\in {{1, 2}} |-> IF i = 1 THEN C{}[1] + C{}[1] ELSE 1 \\div 0]\n", k - 1, k - 1));
    }
    spec.push_str("ConstPartialDiamond == C20[1]\n");

    // 6. Strict vs KeepLazy isolation on `StateMemo` and `LetSlot`:
    //    evaluating under KeepLazy must NOT poison a subsequent strict read.
    spec.push_str(
        "KeepLazyOnly == IF IsFiniteSet({[i \\in {1, 2} |-> IF i = 1 THEN 1 ELSE 1 \\div 0]}) THEN <<x>> ELSE <<0>>\n\
         KeepLazyOnlyApp == KeepLazyOnly[1]\n\
         LetIsolation ==\n\
           LET h == IF IsFiniteSet({[i \\in {1, 2} |-> IF i = 1 THEN 1 ELSE 1 \\div 0]}) THEN <<x>> ELSE <<0>>\n\
           IN IF h[1] = 1 THEN h ELSE <<0>>\n",
    );

    let (_dir, path) = write_spec("KeepLazyDiamonds", &spec);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let def = |p: &mut Program, n: &str| match p.lookup_root(n) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("missing {n}"),
    };
    let diamonds = [
        ("StateTupleDiamond", def(&mut prog, "StateTupleDiamond"), 1 << 20),
        ("LetTupleDiamond", def(&mut prog, "LetTupleDiamond"), 1 << 20),
        ("StatePartialShared", def(&mut prog, "StatePartialShared"), 22),
        ("LetPartialDiamond", def(&mut prog, "LetPartialDiamond"), 1 << 20),
        ("ConstPartialDiamond", def(&mut prog, "ConstPartialDiamond"), 1 << 20),
    ];
    let keep_lazy_only_app = def(&mut prog, "KeepLazyOnlyApp");
    let keep_lazy_only = def(&mut prog, "KeepLazyOnly");
    let let_isolation = def(&mut prog, "LetIsolation");
    let ip = Interp::new(prog, Default::default()).unwrap();

    let s0 = [tlx_value::Value::Int(1)];
    let cache = tlx_eval::eval::DefCache::default();
    let cx = Ctx::state(&s0, 0).with_cache(&cache);

    for (name, d, expected) in diamonds {
        let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
        let start = Instant::now();
        let val = ip.eval(body, &Env::default(), &cx).unwrap_or_else(|e| panic!("{name}: {e}"));
        let elapsed = start.elapsed();
        assert_eq!(val, tlx_value::Value::Int(expected), "{name}");
        assert!(elapsed < Duration::from_millis(100), "{name} took {elapsed:?} (limit 100ms)");
    }

    // KeepLazy read succeeds via `StateMemo::lazy_defs`, while a subsequent
    // strict read of `KeepLazyOnly` in the same `DefCache` still fails.
    let tlx_sema::hir::DefKind::Op(app_body) = &ip.prog.defs[keep_lazy_only_app.idx()].kind else { panic!("Op") };
    assert_eq!(ip.eval(app_body, &Env::default(), &cx).unwrap(), tlx_value::Value::Int(1));
    let tlx_sema::hir::DefKind::Op(strict_body) = &ip.prog.defs[keep_lazy_only.idx()].kind else { panic!("Op") };
    let err = ip.eval(strict_body, &Env::default(), &cx).expect_err("strict KeepLazyOnly must still fail").to_string();
    assert!(err.contains("\\div"), "unexpected strict error: {err}");

    let tlx_sema::hir::DefKind::Op(let_iso_body) = &ip.prog.defs[let_isolation.idx()].kind else { panic!("Op") };
    let err = ip.eval(let_iso_body, &Env::default(), &cx).expect_err("strict LetIsolation read must fail").to_string();
    assert!(err.contains("\\div"), "unexpected LetIsolation error: {err}");
}

/// Caching partial constant functions in `const_lazy_cache` (direct, aliased,
/// curried, capturing an infinite-domain function, or state-level `StateMemo`)
/// must never create an `Arc<Interp>` ownership cycle: dropping the last
/// external `Arc<Interp>` must expire `Weak<Interp>` immediately.
#[test]
fn const_lazy_cache_does_not_retain_interpreter() {
    use std::sync::Arc;

    let spec = r#"EXTENDS Integers
VARIABLE x

C == [i \in {1, 2} |-> IF i = 1 THEN 42 ELSE 1 \div 0]
CAlias == C
Curried == [i \in {1, 2} |-> [j \in {1, 2} |-> IF i = 1 /\ j = 1 THEN 9 ELSE 1 \div 0]]
StatePartial == [i \in {1, 2} |-> IF i = 1 THEN x + 1 ELSE 1 \div 0]

RunC == C[1] + C[1]
RunAlias == CAlias[1]
RunCurried == Curried[1][1]
RunState == StatePartial[1] + StatePartial[1]
"#;
    let (_dir, path) = write_spec("ConstLazyTeardown", spec);
    let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
    let def = |p: &mut Program, n: &str| match p.lookup_root(n) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("missing {n}"),
    };
    let cases = [
        ("RunC", def(&mut prog, "RunC"), 84),
        ("RunAlias", def(&mut prog, "RunAlias"), 42),
        ("RunCurried", def(&mut prog, "RunCurried"), 9),
        ("RunState", def(&mut prog, "RunState"), 22),
    ];
    let ip = Interp::new(prog, Default::default()).unwrap();
    let weak = Arc::downgrade(&ip);
    {
        let s0 = [tlx_value::Value::Int(10)];
        let cache = tlx_eval::eval::DefCache::default();
        let cx = Ctx::state(&s0, 0).with_cache(&cache);
        for (name, d, expected) in cases {
            let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
            let v = ip.eval(body, &Env::default(), &cx).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert_eq!(v, tlx_value::Value::Int(expected), "{name}");
        }
    }
    drop(ip);
    assert_eq!(weak.strong_count(), 0, "const_lazy_cache must not retain strong Arc<Interp> handles");
    assert!(weak.upgrade().is_none(), "Weak<Interp> must expire immediately on drop");

    // Also verify a partial constant capturing an infinite-domain function
    // (`ConstLazyEntry::Uncacheable`) does not leak through `const_lazy_cache`
    // or `code.rs`'s `Node::Hoist` in either normal or paranoid mode.
    let inf_spec = r#"EXTENDS Integers
Helper(g) == [i \in {1, 2} |-> IF i = 1 THEN g[1] ELSE 1 \div 0]
WithInf == Helper([j \in Int |-> j + 5])
RunWithInf == WithInf[1]
"#;
    let (_dir2, path2) = write_spec("ConstLazyTeardownInf", inf_spec);
    for paranoid in [false, true] {
        let mut prog2 = Program::load(&path2, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let run_inf = def(&mut prog2, "RunWithInf");
        let mut ip2 = Interp::new(prog2, Default::default()).unwrap();
        Arc::get_mut(&mut ip2).expect("unique").set_paranoid(paranoid);
        let weak2 = Arc::downgrade(&ip2);
        {
            let tlx_sema::hir::DefKind::Op(body) = &ip2.prog.defs[run_inf.idx()].kind else { panic!("Op") };
            assert_eq!(ip2.eval(body, &Env::default(), &Ctx::NONE).unwrap(), tlx_value::Value::Int(6));
        }
        drop(ip2);
        assert_eq!(weak2.strong_count(), 0, "WithInf (paranoid={paranoid}) must not retain Arc<Interp>");
        assert!(weak2.upgrade().is_none(), "Weak<Interp> (WithInf, paranoid={paranoid}) must expire immediately on drop");
    }
}

/// Regression for ABA address reuse in `const_lazy_cache` (`CODE-11`):
/// evaluating a cycle-free partial constant `F` (which installs its template
/// in `const_lazy_cache`) and then an uncacheable partial constant `G`
/// capturing an infinite-domain function `Inf` must never alias `F`'s template
/// onto `G` even when the allocator reuses `F`'s freed `LambdaFcn` address.
#[test]
fn const_lazy_cache_does_not_alias_distinct_partial_constants_on_address_reuse() {
    let spec = r#"EXTENDS Integers
Inf == [k \in Int |-> k + 20]
Helper(g) == [i \in {1, 2} |-> IF i = 1 THEN g[1] ELSE 1 \div 0]
G == Helper(Inf)
F == [i \in {1, 2} |-> IF i = 1 THEN 7 ELSE 1 \div 0]
ReadF == F[1]
ReadG == G[1]
"#;
    let (_dir, path) = write_spec("ConstLazyNoAlias", spec);
    for paranoid in [false, true] {
        for _ in 0..16 {
            let mut prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
            let def = |p: &mut Program, n: &str| match p.lookup_root(n) {
                Some(RootSymbol::Def(d)) => d,
                _ => panic!("missing {n}"),
            };
            let g_d = def(&mut prog, "G");
            let read_f_d = def(&mut prog, "ReadF");
            let read_g_d = def(&mut prog, "ReadG");
            let mut ip = Interp::new(prog, Default::default()).unwrap();
            std::sync::Arc::get_mut(&mut ip).expect("unique").set_paranoid(paranoid);
            let eval_def = |d: tlx_sema::hir::DefId| {
                let tlx_sema::hir::DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
                ip.eval(body, &Env::default(), &Ctx::NONE)
            };
            // Strict `G` fails on point 2 (populating `const_cache[G] = Err`),
            // then `ReadF` caches `F`'s template and frees `F`'s wrapper,
            // then `ReadG` allocates `G`'s wrapper (often at `F`'s freed address).
            let err = eval_def(g_d).expect_err("strict G must fail on point 2").to_string();
            assert!(err.contains("\\div"), "unexpected G error: {err}");
            assert_eq!(eval_def(read_f_d).unwrap(), tlx_value::Value::Int(7), "ReadF (paranoid={paranoid})");
            assert_eq!(eval_def(read_g_d).unwrap(), tlx_value::Value::Int(21), "ReadG (paranoid={paranoid})");
            assert_eq!(eval_def(read_g_d).unwrap(), tlx_value::Value::Int(21), "second ReadG (paranoid={paranoid})");
        }
    }
}

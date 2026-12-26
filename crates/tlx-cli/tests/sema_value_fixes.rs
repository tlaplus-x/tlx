//! Regression tests for nested module scoping, `!: ` subexpression selector
//! memoization, lazy `FilterSet` streaming, and canonical empty-function
//! union layout.

use std::path::Path;

fn run(dir: &Path, spec: &str, args: &[&str], env: &[(&str, &str)]) -> (i32, String) {
    let mut cmd = tlx_testkit::tlx!();
    cmd.args(["check", spec]).args(args).dir(dir);
    let out = cmd.envs(env.iter().copied()).run();
    (out.code, out.text())
}

#[test]
fn nested_module_collision() {
    let spec = r#"---- MODULE NestedCollision ----
VARIABLE x
---- MODULE A ----
  ---- MODULE Sub ----
  Val == 1
  ====
  IA == INSTANCE Sub
  Get == IA!Val
====
---- MODULE B ----
  ---- MODULE Sub ----
  Val == 2
  ====
  IB == INSTANCE Sub
  Get == IB!Val
====
MB == INSTANCE B
Init == x = MB!Get
Next == UNCHANGED x
Inv  == x = 2
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("nested_collision", spec, cfg);
    for args in [&["-tlc"][..], &["-compile"][..]] {
        let (code, out) = run(&dir, "NestedCollision.tla", args, &[("TLX_PRERUN_REUSE", "0")]);
        assert_eq!(code, 0, "args={args:?}:\n{out}");
    }
}

#[test]
fn colon_selector_memoization() {
    let spec = r#"---- MODULE ColonSel ----
EXTENDS Naturals
VARIABLE x
D == LET F == 1 IN (F :: 2) + F
Init == x = <<D!F, D!:!F>>
Next == UNCHANGED x
Inv  == x = <<2, 1>>
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("colon_sel", spec, cfg);
    for args in [&["-tlc"][..], &["-compile"][..]] {
        let (code, out) = run(&dir, "ColonSel.tla", args, &[("TLX_PRERUN_REUSE", "0")]);
        assert_eq!(code, 0, "args={args:?}:\n{out}");
    }
}

#[test]
fn lazy_filter_early_stop() {
    let spec = r#"---- MODULE LazyFilterEarlyStop ----
EXTENDS Naturals, FiniteSets
VARIABLE x
S == {f \in [1..2 -> 0..1] : IF f[1] = 0 THEN TRUE ELSE (1 \div 0 = 0)}
Init == x = Cardinality([S -> {}])
Next == UNCHANGED x
Inv  == x = 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("lazy_filter_early_stop", spec, cfg);
    for args in [&["-tlc"][..], &["-compile"][..]] {
        let (code, out) = run(&dir, "LazyFilterEarlyStop.tla", args, &[("TLX_PRERUN_REUSE", "0")]);
        assert_eq!(code, 0, "args={args:?}:\n{out}");
    }
}

#[test]
fn empty_fcn_union_canonical_compiled() {
    let spec = r#"---- MODULE EmptyFcnUnionBug ----
EXTENDS Naturals, Sequences
VARIABLE x
EmptyMap == [k \in {} |-> 1]
Init == x = [k \in {"a"} |-> 1] \/ x = <<1>> \/ x = <<>>
Next ==
  \/ x' = EmptyMap
  \/ x' = <<>>
  \/ x' = <<1, 2>>
  \/ x' = [k \in {"a"} |-> 2]
Inv == (EmptyMap = <<>>)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("empty_fcn_union", spec, cfg);
    let (code_tlc, out_tlc) = run(&dir, "EmptyFcnUnionBug.tla", &["-tlc"], &[]);
    assert_eq!(code_tlc, 0, "{out_tlc}");
    let (code_cmp, out_cmp) = run(&dir, "EmptyFcnUnionBug.tla", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")]);
    assert_eq!(code_cmp, 0, "{out_cmp}");
    assert_eq!(tlx_testkit::cli::counts(&out_cmp), tlx_testkit::cli::counts(&out_tlc), "{out_cmp}");
}

#[test]
fn let_subexpr_selector_shadowing_and_fndef_eval() {
    let spec = r#"---- MODULE LetSubexprEval ----
EXTENDS Naturals
VARIABLE x

\* 1. Trailing LET definition shadowing 1-param and 2-param Helper parameters.
Op1 ==
    LET A == 1
        Helper(p) == p + A
        p == 99
    IN  Helper(p)

Op2 ==
    LET A == 1
        Helper(p, q) == p * 10 + q + A
        p(a, b) == a + b
        q == 77
    IN  Helper(p(1, 2), q)

\* 2. Nested LET inside LET with shadowing at both levels.
OpNested ==
    LET Outer(p) ==
            LET B == p + 2
                Inner(q) == q + B
                q == 88
            IN  Inner(q)
        p == 500
    IN  Outer(p)

\* 3. Mutual RECURSIVE with trailing `n == 42` AND interleaved `n == 42`.
OpMutual ==
    LET RECURSIVE Even(_), Odd(_)
        Even(n) == IF n = 0 THEN TRUE ELSE Odd(n - 1)
        Odd(n) == IF n = 0 THEN FALSE ELSE Even(n - 1)
        n == 42
    IN  Even(n)

OpMutualInterleaved ==
    LET RECURSIVE Even(_), Odd(_)
        Even(n) == IF n = 0 THEN 0 ELSE Odd(n - 1) + n
        n == 42
        Odd(m) == IF m = 0 THEN n ELSE Even(m - 1)
    IN  Even(3)

\* 4. Interleaved `x == 99` + nested LET + label parameter collision + higher-order param.
OpMutualNested ==
    LET RECURSIVE F(_), G(_)
        F(n) ==
            LET A == n + 1
                H(k) == A + k + G(0)
            IN  H(n)
        n == 42
        G(m) == IF m = 0 THEN n ELSE F(m - 1)
    IN  F(1)

OpMutualLabel ==
    LET RECURSIVE Even(_), Odd(_)
        Even(n) == \A y \in {1, 2} : LET A == y + n IN Lab(y):: A + Odd(0)
        y == 99
        Odd(m) == m + y
    IN  Even(1)

Inc(z) == z + 1
OpMutualHO ==
    LET RECURSIVE F(_,_), G(_)
        F(Op(_), k) == IF k = 0 THEN Op(10) ELSE G(k - 1)
        Op(a, b) == a + b
        G(m) == Op(m, 5)
    IN  F(Inc, 0)

\* 5. Non-recursive and recursive LET FnDef selection + chained selectors.
OpFn ==
    LET f[i \in 1..3] == i * 2
        i == 99
    IN  f[1]

OpRecFn ==
    LET fact[n \in 0..3] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
        n == 99
    IN  fact[3]

Init ==
    x = << Op1!:!Helper(10),
           Op1!:!Helper(10)!<<,
           Op2!:!Helper(2, 3),
           OpNested!:!Outer(10)!:!Inner(5),
           OpMutual!:!Even(4),
           OpMutual!:!Even(3),
           OpMutualInterleaved!:!Even(2),
           OpMutualInterleaved!:!Even(1),
           OpMutualNested!:!F(10)!:!H(5),
           OpMutualLabel!:!Even(10)!Lab(5),
           OpMutualHO!:!F(Inc, 0),
           OpMutualHO!:!F(Inc, 1),
           OpFn!:!f,
           OpFn!:!f!1,
           OpFn!:!f!(2),
           (OpRecFn!:!fact)[3],
           OpRecFn!:!fact!(3) >>
Next == UNCHANGED x
Inv ==
    x = << 11,
           10,
           24,
           17,
           TRUE,
           FALSE,
           2,
           43,
           58,
           114,
           11,
           5,
           [i \in 1..3 |-> i * 2],
           1..3,
           4,
           6,
           6 >>
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::with_spec("let_subexpr_eval", spec, cfg);
    for (args, env) in [(&["-tlc", "-interp"][..], &[][..]), (&["-compile"][..], &[("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")][..])] {
        let (code, out) = run(&dir, "LetSubexprEval.tla", args, env);
        assert_eq!(code, 0, "args={args:?} env={env:?}:\n{out}");
    }
}

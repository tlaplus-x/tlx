//! Conditional strictness refinement, out-of-order strict outlining, and
//! `IF`-level thunk sharing for deferred-error operator calls (`lower/stmt/params.rs`).
//!
//! Ensures recursive folds over multi-use conditional helpers (e.g.
//! `DyadicRationals!Add`, reordered/swapped/`CASE`/wrapped equivalents,
//! fallible-condition joint-branch thunks, and single-branch multi-use
//! compound thunks) scale linearly in IR size without breaking TLC's lazy
//! deferred-error semantics or evaluation order.

use std::sync::Arc;

use tlx_compile::ir::Expr;
use tlx_layout::Layout;
use tlx_runtime::Outcome;
use tlx_testkit::diff::{DiffReport, Harness};
use tlx_testkit::{module, spec};

use crate::support::{assert_all_tiers_agree, assert_explore_all_backends_and_paranoid, observe_shapes};

fn expr_nodes(e: &Expr) -> usize {
    let mut n = 1;
    e.for_each_child(&mut |c| n += expr_nodes(c));
    n
}

fn inv_ir_nodes(h: &Harness) -> usize {
    let body_nodes: usize = h.invariants.iter().map(|p| expr_nodes(&p.body)).sum();
    let fn_nodes: usize = h.typing.funcs.iter().map(|f| expr_nodes(&f.body)).sum();
    body_nodes + fn_nodes
}

fn dyadic_sum_spec(procs_def: &str, add_def: &str, sum_call: &str) -> String {
    format!(
        r#"EXTENDS Naturals, DyadicRationals, Sequences, SequencesExt, Functions
CONSTANTS Procs, Leader
VARIABLES active, weight, msgs
{add_def}
RECURSIVE Sum(_, _)
Sum(fun, set) ==
    IF set = {{}} THEN Zero
    ELSE LET p == CHOOSE p \in set : TRUE
         IN {sum_call}
Init ==
    /\ active = [p \in Procs |-> p = Leader]
    /\ weight = [p \in Procs |-> IF p = Leader THEN One ELSE Zero]
    /\ msgs = [p \in Procs |-> <<>>]
SendMsg(p) ==
    /\ active[p]
    /\ \E q \in Procs :
        /\ weight' = [weight EXCEPT ![p] = Half(weight[p])]
        /\ msgs' = [msgs EXCEPT ![q] = Append(@, weight[p]')]
    /\ UNCHANGED active
RcvMsg(p) ==
    \E i \in 1..Len(msgs[p]) :
        /\ active' = [active EXCEPT ![p] = TRUE]
        /\ weight' = [weight EXCEPT ![p] = Add(@, msgs[p][i])]
        /\ msgs' = [msgs EXCEPT ![p] = RemoveAt(@, i)]
Next == (\E p \in Procs : SendMsg(p)) \/ (\E p \in Procs \ {{Leader}} : RcvMsg(p))
StateConstraint == \A p \in Procs : weight[p].den <= 4
TypeOK ==
    LET M == Sum(msgs, Procs)
    IN Add(FoldFunction(Add, Zero, weight), M) = One
"#
    )
    .replace("CONSTANTS Procs, Leader", &format!("CONSTANTS Procs, Leader\n\\* {procs_def}"))
}

fn dyadic_cfg(procs: &str) -> String {
    format!(
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT StateConstraint\n\
         CONSTANT L = L P1 = P1 P2 = P2 P3 = P3 P4 = P4 Leader = L Procs = {procs}\n\
         CHECK_DEADLOCK FALSE\n"
    )
}

#[test]
fn conditional_strict_fold_scales_linearly_across_perturbations() {
    // 1. Standard DyadicRationals!Add scales linearly from 3 -> 4 -> 5 processes.
    let mut sizes = Vec::new();
    for (n, procs) in [(3, "{P1, P2, L}"), (4, "{P1, P2, P3, L}"), (5, "{P1, P2, P3, P4, L}")] {
        let src = dyadic_sum_spec(procs, "", "Add(FoldFunction(Add, Zero, fun[p]), Sum(fun, set \\ {p}))");
        let cfg = dyadic_cfg(procs);
        let h = Harness::new(&module(&format!("DyadicSum{n}"), &src), &cfg);
        assert!(h.not_native().is_empty(), "DyadicSum{n} not native: {:?}", h.not_native());
        let nodes = inv_ir_nodes(&h);
        sizes.push((n, nodes));
        if n == 3 {
            let rep: DiffReport = h.run_reachable(80);
            rep.assert_ok("DyadicSum3");
            let (exec, native) = rep.totals();
            assert!(exec.agree > 0 && native.agree > 0, "{}", rep.render());
            assert_eq!(exec.wrong + native.wrong, 0, "{}", rep.render());
        }
    }
    assert!(
        sizes[2].1 < 12_000 && sizes[2].1 < sizes[0].1 * 2,
        "expected linear IR scaling across 3/4/5 procs (not exponential 5^2 growth), got {sizes:?}"
    );

    // 2. Equivalent syntactic perturbations at 5 processes must all stay bounded,
    // native, and agree with the interpreter:
    // - reordered `pp.num + qq.num` (forces total-subexpr probing past `p.num`/`p.den`),
    // - swapped parameter order `AddSwapped(q, p)` (out-of-order strict outlining),
    // - `CASE p = Zero -> q [] OTHER -> ...`,
    // - extra helper wrapper `WrapAdd(a, b) == Add(a, b)`.
    let perturbations = [
        (
            "ReorderedAdd",
            r#"
MyRat(n, d) == [num |-> n, den |-> d]
MyAdd(p, q) ==
    IF p = Zero THEN q ELSE
    LET lcn == IF p.den >= q.den THEN p.den ELSE q.den
        pp == MyRat(p.num * (lcn \div p.den), p.den * (lcn \div p.den))
        qq == MyRat(q.num * (lcn \div q.den), q.den * (lcn \div q.den))
    IN Add(pp, qq)
"#,
            "MyAdd(FoldFunction(Add, Zero, fun[p]), Sum(fun, set \\ {p}))",
        ),
        (
            "SwappedAdd",
            r#"
AddSwapped(q, p) == Add(p, q)
"#,
            "AddSwapped(Sum(fun, set \\ {p}), FoldFunction(Add, Zero, fun[p]))",
        ),
        (
            "CaseAdd",
            r#"
CaseAdd(p, q) ==
    CASE p = Zero -> q
      [] OTHER -> Add(p, q)
"#,
            "CaseAdd(FoldFunction(Add, Zero, fun[p]), Sum(fun, set \\ {p}))",
        ),
        (
            "WrapAdd",
            r#"
WrapAdd(a, b) == Add(a, b)
"#,
            "WrapAdd(FoldFunction(Add, Zero, fun[p]), Sum(fun, set \\ {p}))",
        ),
    ];
    for (name, add_def, sum_call) in perturbations {
        let src5 = dyadic_sum_spec("{P1, P2, P3, P4, L}", add_def, sum_call);
        let h5 = Harness::new(&module(&format!("{name}5"), &src5), &dyadic_cfg("{P1, P2, P3, P4, L}"));
        let nodes = inv_ir_nodes(&h5);
        assert!(nodes < 12_000, "{name} blew up to {nodes} IR nodes");
        assert!(h5.not_native().is_empty(), "{name} not native: {:?}", h5.not_native());

        let src3 = dyadic_sum_spec("{P1, P2, L}", add_def, sum_call);
        let h3 = Harness::new(&module(&format!("{name}3"), &src3), &dyadic_cfg("{P1, P2, L}"));
        let rep = h3.run_reachable(40);
        rep.assert_ok(name);
        let (exec, native) = rep.totals();
        assert!(exec.agree > 0 && native.agree > 0, "{name}\n{}", rep.render());
        assert_eq!(exec.wrong + native.wrong, 0, "{name}\n{}", rep.render());
    }
}

#[test]
fn if_thunk_sharing_prevents_branch_and_postcond_blowup() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // Shape A: fallible condition (`10 \div p = 0`) prevents hoisting `q` before
    // `IF`, yet `q` is strict in both branches. Must share `q` once after `cond`
    // (linear IR size at depth 6, not 3^6) and preserve `cond`'s error first.
    let fallible_cond = r#"EXTENDS Integers
VARIABLES x, d
Combine(p, q) == IF (10 \div p) = 0 THEN q ELSE q + q
RECURSIVE Rec(_)
Rec(n) == IF n = 0 THEN (12 \div x) ELSE Combine(d, Rec(n - 1))
Init == x = 1 /\ d = 1
Next == x < 3 /\ x' = x + 1 /\ d' = d
Inv == Rec(6) >= 0
"#;
    let h_a = Harness::new(&module("IfJointThunkShare", fallible_cond), cfg);
    let nodes_a = inv_ir_nodes(&h_a);
    assert!(nodes_a < 1_000, "IfJointThunkShare blew up to {nodes_a} IR nodes");
    let rep_a = h_a.run_reachable(10);
    rep_a.assert_ok("IfJointThunkShare");
    let (e_a, n_a) = rep_a.totals();
    assert!(e_a.agree > 0 && n_a.agree > 0 && e_a.wrong + n_a.wrong == 0, "{}", rep_a.render());

    // Shape B: single-branch multi-use compound thunk (including through a
    // wrapper chain) must share `q` inside `ELSE` (linear at depth 6, not 4^6)
    // while never evaluating `1 \div x` when `p = 0`.
    let single_branch = r#"EXTENDS Integers
VARIABLE x
Combine(p, q) == IF p = 0 THEN 0 ELSE (q + q) + (q + q)
Wrap(p, q) == Combine(p, q)
RECURSIVE Rec(_)
Rec(n) == IF n = 0 THEN (12 \div x) ELSE Wrap(x, Rec(n - 1))
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Rec(6) >= 0
"#;
    let h_b = Harness::new(&module("IfSingleBranchThunkShare", single_branch), cfg);
    let nodes_b = inv_ir_nodes(&h_b);
    assert!(nodes_b < 1_000, "IfSingleBranchThunkShare blew up to {nodes_b} IR nodes");
    let rep_b = h_b.run_reachable(10);
    rep_b.assert_ok("IfSingleBranchThunkShare");
    let (e_b, n_b) = rep_b.totals();
    assert!(e_b.agree > 0 && n_b.agree > 0, "{}", rep_b.render());
    assert_eq!(e_b.both_fail + n_b.both_fail, 0, "x = 0 must not evaluate deferred 12 \\div x:\n{}", rep_b.render());
    assert_eq!(e_b.wrong + n_b.wrong, 0, "{}", rep_b.render());
}

#[test]
fn deferred_strict_refinement_preserves_error_order() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. `Add(1, 1 \div 0)` (mismatched type `p = 1` vs record `Zero`):
    // `p = Zero` is NOT total, so `q` is not hoisted ahead of `p = Zero`.
    let bad_type = r#"EXTENDS Integers, DyadicRationals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Inv == IF x = 0 THEN TRUE ELSE Add(1, 1 \div (x - 1)) = Zero
"#;
    let h1 = Harness::new(&module("AddTypeBeforeDiv", bad_type), cfg);
    let rep1 = h1.run_reachable(10);
    rep1.assert_ok("AddTypeBeforeDiv");
    let (e1, n1) = rep1.totals();
    assert!(e1.both_fail > 0 || n1.both_fail > 0, "expected error on x = 1:\n{}", rep1.render());
    assert_eq!(e1.wrong + n1.wrong, 0, "{}", rep1.render());

    // 2. Divergent branch strict orders (`IF flag THEN a + b ELSE b + a`):
    // common strict prefix is empty, so neither `a` nor `b` is hoisted ahead of `flag`.
    let divergent = r#"EXTENDS Integers, Sequences
VARIABLE x
Swapped(flag, a, b) == IF flag THEN a + b ELSE b + a
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == IF x = 0 THEN TRUE ELSE Swapped(x = 1, IF x = 1 THEN 1 ELSE 1 \div 0, IF x = 2 THEN 1 ELSE Head(<<>>)) >= 0
"#;
    let h2 = Harness::new(&module("DivergentBranchStrict", divergent), cfg);
    let rep2 = h2.run_reachable(10);
    rep2.assert_ok("DivergentBranchStrict");
    let (e2, n2) = rep2.totals();
    assert_eq!(e2.wrong + n2.wrong, 0, "{}", rep2.render());

    // 3. Parameterized LET closing over an unbound parameter `q` inside `IF`
    // condition must NOT treat `cond` as closed over bound params or hoist `q`.
    let param_let_cond = r#"EXTENDS Integers
VARIABLE x
F(p, q) ==
    LET EqQ(u) == u = q
    IN IF p = 0 THEN 0 ELSE IF EqQ(p) THEN q ELSE q + 1
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == F(x, 1 \div x) >= 0
"#;
    let h3 = Harness::new(&module("ParamLetCondDefer", param_let_cond), cfg);
    let rep3 = h3.run_reachable(10);
    rep3.assert_ok("ParamLetCondDefer");
    let (e3, n3) = rep3.totals();
    assert_eq!(e3.both_fail + n3.both_fail, 0, "x = 0 must not evaluate 1 \\div x:\n{}", rep3.render());
    assert_eq!(e3.wrong + n3.wrong, 0, "{}", rep3.render());

    // 4. Out-of-order strict outlining (`b` before `a`): when `b` fails and `a`
    // would not (or fails differently), exact error behavior is preserved.
    let ooo = r#"EXTENDS Integers, Sequences
VARIABLE x
F(a, b) == IF b = 0 THEN a ELSE a + b
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == IF x = 0 THEN F(1, 0) = 1 ELSE F(1 \div (x - 1), Head(<<>>)) = 0
"#;
    let h4 = Harness::new(&module("OutOfOrderStrictError", ooo), cfg);
    let rep4 = h4.run_reachable(10);
    rep4.assert_ok("OutOfOrderStrictError");
    let (e4, n4) = rep4.totals();
    assert!(e4.both_fail > 0 || n4.both_fail > 0, "{}", rep4.render());
    assert_eq!(e4.wrong + n4.wrong, 0, "{}", rep4.render());
}

#[test]
fn if_thunk_sharing_preserves_primed_and_shifted_reads() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let cases = [
        (
            "JointPrimedIfThunk",
            r#"EXTENDS Naturals
VARIABLE x
StepOK(p) == IF x % 2 = 0 THEN p < p' ELSE p <= p'
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (StepOK(x + 1) = TRUE)
Inv == x < 2
"#,
        ),
        (
            "BranchLocalCompoundPrimedIfThunk",
            r#"EXTENDS Naturals
VARIABLE x
Inc(u) == u + 1
StepOK(p) == IF x % 2 = 1 THEN TRUE ELSE (p = p /\ p < p')
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (StepOK(Inc(x)) = TRUE)
Inv == x < 2
"#,
        ),
        (
            "EnclosingLetAliasPrimedIfThunk",
            r#"EXTENDS Naturals
VARIABLE x
StepOK(p) ==
    LET P == p
    IN IF x % 2 = 0 THEN p < P' ELSE p <= P'
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (StepOK(x + 1) = TRUE)
Inv == x < 2
"#,
        ),
        (
            "EnclosingLetPrePrimedIfThunk",
            r#"EXTENDS Naturals
VARIABLE x
StepOK(p) ==
    LET Q == p'
    IN IF x % 2 = 0 THEN p < Q ELSE p <= Q
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (StepOK(x + 1) = TRUE)
Inv == x < 2
"#,
        ),
    ];

    for (name, src) in cases {
        let h = Harness::new(&module(name, src), cfg);
        let rep = h.run_reachable(10);
        rep.assert_ok(name);
        let (exec, native) = rep.totals();
        assert!(exec.agree > 0 && native.agree > 0, "{name}\n{}", rep.render());
        assert_eq!(exec.wrong + native.wrong, 0, "{name}\n{}", rep.render());
    }
}

fn check_keep_lazy_spec(
    name: &str,
    body: &str,
    cfg: &str,
    expect_error: bool,
    require_native: bool,
    require_outlined: Option<&str>,
) -> Outcome {
    let src = module(name, body);
    let base = spec::load(&src, cfg);
    let layout = Arc::new(Layout::new(observe_shapes(&base)));
    let interp = assert_explore_all_backends_and_paranoid(&src, cfg, &layout, name);
    if expect_error {
        assert!(matches!(interp.outcome, Outcome::Error(_)), "{name}: expected runtime error, got {:?}", interp.outcome);
    } else {
        assert_eq!(interp.outcome, Outcome::Ok, "{name}: expected Outcome::Ok, got {:?}", interp.outcome);
    }
    let h = Harness::with_shapes(&src, cfg, layout.vars.to_vec());
    if let Some(fn_name) = require_outlined {
        assert!(
            h.typing.funcs.iter().any(|f| &*f.name == fn_name),
            "{name}: expected `{fn_name}` to be outlined in Typing::funcs, got {:?}",
            h.typing.funcs.iter().map(|f| f.name.as_ref()).collect::<Vec<_>>()
        );
    }
    if require_native {
        assert_all_tiers_agree(&h, name, 32, expect_error);
    } else {
        let rep = h.run_reachable(32);
        rep.assert_ok(name);
        let (ir, native) = rep.totals();
        assert_eq!(ir.wrong + native.wrong + ir.bailout + native.bailout, 0, "{name}:\n{}", rep.render());
        if expect_error {
            assert!(ir.both_fail > 0, "{name}:\n{}", rep.render());
        } else {
            assert!(ir.agree > 0, "{name}:\n{}", rep.render());
        }
    }
    interp.outcome
}

#[test]
fn outlined_functions_specialize_on_keep_lazy_and_reject_unwind() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Outlined RECURSIVE R(k) (k = 7 > RECURSION_UNROLL) called both
    //    strictly (`R(k).b`, compiling `FnDef(R, keep_lazy = false)`) and under
    //    `KeepLazy` (`(R(k))["b"]`, must NOT reuse the strict `FnDef`): at
    //    `y = 0`, `(R(k))["b"]` executes 0 TLCSet mutations and 0 div-by-zero
    //    bailouts; at `y = 1`, `R(k).b` strictly forces field `a`.
    let rec_both = r#"EXTENDS Integers, TLC
VARIABLES k, y
RECURSIVE R(_)
R(n) ==
    IF n = 0 THEN [a |-> [i \in {1, 2} |-> IF TLCSet(1, TLCGet(1) + 1) THEN 1 \div y ELSE 0], b |-> 42]
    ELSE R(n - 1)
Init == k = 7 /\ y = 1
Next == (y = 1 /\ k' = k /\ y' = 0) \/ (y = 0 /\ k' = k /\ y' = 0)
Inv ==
    /\ (y = 0 \/ (TLCSet(1, 0) /\ R(k).b = 42 /\ TLCGet(1) = 2))
    /\ TLCSet(1, 0)
    /\ (R(k))["b"] = 42
    /\ TLCGet(1) = 0
"#;
    check_keep_lazy_spec("OutlinedRecKeepLazy", rec_both, cfg, false, false, Some("R"));

    // 2. Strict `R(k).b` at `y = 0` MUST force field `a` and raise div-by-zero.
    let rec_strict_err = r#"EXTENDS Integers
VARIABLES k, y
RECURSIVE R(_)
R(n) ==
    IF n = 0 THEN [a |-> [i \in {1, 2} |-> 1 \div y], b |-> 42]
    ELSE R(n - 1)
Init == k = 7 /\ y = 1
Next == y = 1 /\ k' = k /\ y' = 0
Inv == R(k).b = 42
"#;
    check_keep_lazy_spec("OutlinedRecStrictErr", rec_strict_err, cfg, true, true, Some("R"));

    // 3. >= 24-node pure non-recursive helper outlined strictly for `BigH(k).b`
    //    must not be reused under `(BigH(k))["b"]` (`keep_lazy = true`), so
    //    `y = 0` executes 0 bailouts on `(BigH(k))["b"]` while strict `BigH(k).b`
    //    still compiles into `Typing::funcs`.
    let helper_both = r#"EXTENDS Integers
VARIABLES k, y
BigH(n) ==
    LET t1 == (n + 1) + (n + 2)
        t2 == (t1 + 3) + (t1 + 4)
        t3 == (t2 + 5) + (t2 + 6)
        t4 == (t3 + 7) + (t3 + 8)
    IN [a |-> [i \in {1, 2} |-> (i + t4) \div y], b |-> IF t4 > 0 THEN 42 ELSE 0]
Init == k = 7 /\ y = 1
Next == (y = 1 /\ k' = k /\ y' = 0) \/ (y = 0 /\ k' = k /\ y' = 0)
Inv ==
    /\ (y = 0 \/ (BigH(k).b = 42 /\ BigH(k + 1).b = 42))
    /\ (BigH(k))["b"] = 42
"#;
    check_keep_lazy_spec("OutlinedHelperKeepLazy", helper_both, cfg, false, false, Some("BigH"));

    // 4. Syntactic perturbations: tuple receiver `(RTup(k))[2]` and 2-param
    //    `RECURSIVE R2(k, extra)` called under both strict and KeepLazy modes.
    let tuple_pert = r#"EXTENDS Integers, Sequences, TLC
VARIABLES k, y
RECURSIVE RTup(_)
RTup(n) ==
    IF n = 0 THEN <<[i \in {1, 2} |-> IF TLCSet(1, TLCGet(1) + 1) THEN 1 \div y ELSE 0], 42>>
    ELSE RTup(n - 1)
Init == k = 7 /\ y = 1
Next == (y = 1 /\ k' = k /\ y' = 0) \/ (y = 0 /\ k' = k /\ y' = 0)
Inv ==
    /\ (y = 0 \/ (TLCSet(1, 0) /\ Len(RTup(k)) = 2 /\ TLCGet(1) = 2))
    /\ TLCSet(1, 0)
    /\ (RTup(k))[2] = 42
    /\ TLCGet(1) = 0
"#;
    check_keep_lazy_spec("OutlinedTupleKeepLazy", tuple_pert, cfg, false, false, Some("RTup"));

    let two_param_pert = r#"EXTENDS Integers, TLC
VARIABLES k, y
RECURSIVE R2(_, _)
R2(n, extra) ==
    IF n = 0 THEN [a |-> [i \in {1, 2} |-> IF TLCSet(1, TLCGet(1) + 1) THEN 1 \div y ELSE 0], b |-> 42 + extra]
    ELSE R2(n - 1, extra)
Init == k = 7 /\ y = 1
Next == (y = 1 /\ k' = k /\ y' = 0) \/ (y = 0 /\ k' = k /\ y' = 0)
Inv ==
    /\ (y = 0 \/ (TLCSet(1, 0) /\ R2(k, 10).b = 52 /\ TLCGet(1) = 2))
    /\ TLCSet(1, 0)
    /\ (R2(k, 10))["b"] = 52
    /\ TLCGet(1) = 0
"#;
    check_keep_lazy_spec("OutlinedTwoParamKeepLazy", two_param_pert, cfg, false, false, Some("R2"));

    // 5. Total outlined recursive function under `(RTotal(k))["b"]` still
    //    compiles natively into `Typing::funcs`.
    let total_rec = r#"EXTENDS Integers
VARIABLES k, y
RECURSIVE RTotal(_)
RTotal(n) ==
    IF n = 0 THEN [a |-> [i \in {1, 2} |-> i + y], b |-> 42]
    ELSE RTotal(n - 1)
Init == k = 7 /\ y = 0
Next == y < 2 /\ k' = k /\ y' = y + 1
Inv == (RTotal(k))["b"] = 42
"#;
    check_keep_lazy_spec("OutlinedTotalKeepLazy", total_rec, cfg, false, true, Some("RTotal"));

    // 6. Unwind-boundary preservation: `EXCEPT` RHS with `KeepLazy` receiver
    //    referencing `@` (`[g EXCEPT ![1] = (F(@))[2]]`) where `try_interp`
    //    declines inside `lower_fn_receiver` must keep `expr_unwind = true`
    //    until the outer `with_root_expr_guard` boundary.
    let except_lazy_at = r#"EXTENDS Integers
VARIABLE g
F(v) == [i \in {1, 2} |-> IF i = 1 THEN 1 \div 0 ELSE v + 1]
Init == g = [i \in {1} |-> 0]
Next == g[1] < 2 /\ g' = [g EXCEPT ![1] = (F(@))[2]]
Inv == g[1] <= 2
"#;
    check_keep_lazy_spec("ExceptKeepLazyAtUnwind", except_lazy_at, cfg, false, false, None);

    // 7. Primed partial function application `PartialFn'[1]` must inline
    //    lazily (never forcing the unapplied point `2 -> 1 \div 0`) while
    //    evaluating its body in the primed state and staying native.
    let primed_partial_fn = r#"EXTENDS Integers
VARIABLE x
PartialFn == [i \in {1, 2} |-> IF i = 1 THEN x ELSE 1 \div 0]
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ PartialFn'[1] = x + 1
Inv == x <= 2
"#;
    check_keep_lazy_spec("PrimedPartialFnApp", primed_partial_fn, cfg, false, true, None);

    // 8. `SortSeq(q, Cmp)[1]` propagates `keep_lazy = true` into the insertion
    //    comparator frame (`build_sort_fns`), so `Item(a).key` does not select
    //    a strict `Item` specialization and force its unused `cost` field
    //    (both standalone with `Shape::Seq` and alongside a strict
    //    `SortSeq(q, Cmp)` call in the same spec), while the strict
    //    `SortSeq(q, Cmp)` control still compiles natively and raises
    //    div-by-zero.
    let sort_seq_lazy = r#"EXTENDS Integers, Sequences, TLC
VARIABLES q, y
Item(a) == [key |-> a, cost |-> [i \in {1, 2} |-> a \div (y - i)]]
Cmp(a, b) == Item(a).key < Item(b).key
Init == q \in {<<2, 1>>, <<1>>} /\ y = 1
Next == y = 1 /\ y' = 2 /\ q' = q
Inv == SortSeq(q, Cmp)[1] = 1
"#;
    check_keep_lazy_spec("SortSeqKeepLazy", sort_seq_lazy, cfg, false, false, None);

    let sort_seq_mixed = r#"EXTENDS Integers, Sequences, TLC
VARIABLES q, y
Item(a) == [key |-> a, cost |-> [i \in {1, 2} |-> a \div (y - i)]]
Cmp(a, b) == Item(a).key < Item(b).key
Init == q \in {<<2, 1>>, <<1>>} /\ y = 1
Next == (y = 1 /\ y' = 2 /\ q' = q) \/ (y = 2 /\ y' = 3 /\ q' = q)
Inv ==
    /\ (y < 3 \/ SortSeq(q, Cmp) = IF Len(q) = 2 THEN <<1, 2>> ELSE <<1>>)
    /\ SortSeq(q, Cmp)[1] = 1
"#;
    check_keep_lazy_spec("SortSeqKeepLazyMixed", sort_seq_mixed, cfg, false, false, Some("SortSeq.sort"));

    let sort_seq_strict_err = r#"EXTENDS Integers, Sequences, TLC
VARIABLES q, y
Item(a) == [key |-> a, cost |-> [i \in {1, 2} |-> a \div (y - i)]]
Cmp(a, b) == Item(a).key < Item(b).key
Init == q \in {<<2, 1>>, <<1>>} /\ y = 1
Next == y = 1 /\ y' = 2 /\ q' = q
Inv == Len(q) < 2 \/ SortSeq(q, Cmp) = <<1, 2>>
"#;
    check_keep_lazy_spec("SortSeqStrictErr", sort_seq_strict_err, cfg, true, true, Some("SortSeq.sort"));
}

fn count_interp_nodes_expr(e: &Expr) -> usize {
    let mut n = usize::from(matches!(&*e.kind, tlx_compile::ir::ExprKind::Interp { .. }));
    e.for_each_child(&mut |c| n += count_interp_nodes_expr(c));
    n
}

fn count_interp_nodes_stmt(s: &tlx_compile::ir::Stmt) -> usize {
    let mut n = 0;
    s.for_each_expr_deep(&mut |e| n += count_interp_nodes_expr(e));
    n
}

fn assert_zero_interp_and_outlined(h: &Harness, name: &str, required_fns: &[&str]) {
    assert!(h.not_native().is_empty(), "{name}: expected 100% native compilation, got not_native = {:?}", h.not_native());
    assert!(h.actions.iter().all(Option::is_some), "{name}: expected every action to compile");
    for fn_name in required_fns {
        assert!(
            h.typing.funcs.iter().any(|f| &*f.name == *fn_name),
            "{name}: expected `{fn_name}` to be outlined in Typing::funcs, got {:?}",
            h.typing.funcs.iter().map(|f| f.name.as_ref()).collect::<Vec<_>>()
        );
    }
    let action_interps: usize = h.actions.iter().flatten().map(|a| count_interp_nodes_stmt(&a.body)).sum();
    let inv_interps: usize = h.invariants.iter().map(|p| count_interp_nodes_expr(&p.body)).sum();
    let fn_interps: usize = h.typing.funcs.iter().map(|f| count_interp_nodes_expr(&f.body)).sum();
    assert_eq!(
        action_interps + inv_interps + fn_interps,
        0,
        "{name}: expected 0 Interp nodes (actions={action_interps}, invs={inv_interps}, funcs={fn_interps})"
    );
}

#[test]
fn fnapp_total_arg_refinement_outlines_recursive_and_helper_ledger_walkers() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Mutually recursive (`BalanceAt` <-> `ValueOfSendBlock`, the latter with
    //    no `IF`/`CASE` on its spine) + single-recursive (`PublicKeyOf`) ledger
    //    walkers receiving a total dynamic `Shape::Map` (`ledger`) and fallible
    //    `UnionField` projections (`b.previous`, `b.source`) on a 3-arm block union.
    let ledger_src = r#"EXTENDS Integers
VARIABLE ledger

OpenBlock(pk, bal) == [type |-> "open", pk |-> pk, balance |-> bal]
SendBlock(prev, bal) == [type |-> "send", previous |-> prev, balance |-> bal]
RecvBlock(prev, src) == [type |-> "receive", previous |-> prev, source |-> src]

RECURSIVE PublicKeyOf(_, _)
PublicKeyOf(l, h) ==
    LET sb == l[h]
    IN IF sb.type = "open" THEN sb.pk
       ELSE PublicKeyOf(l, sb.previous)

RECURSIVE BalanceAt(_, _)
RECURSIVE ValueOfSendBlock(_, _)
ValueOfSendBlock(l, h) ==
    LET sb == l[h]
    IN BalanceAt(l, sb.previous) - sb.balance
BalanceAt(l, h) ==
    LET sb == l[h]
    IN IF sb.type = "open" THEN sb.balance
       ELSE IF sb.type = "send" THEN sb.balance
       ELSE BalanceAt(l, sb.previous) + ValueOfSendBlock(l, sb.source)

Init ==
    ledger = [h \in {1, 2} |-> IF h = 1 THEN OpenBlock(1, 10) ELSE OpenBlock(2, 5)]

AppendSend ==
    /\ 3 \notin DOMAIN ledger
    /\ LET b == SendBlock(1, 6)
       IN /\ PublicKeyOf(ledger, b.previous) = 1
          /\ BalanceAt(ledger, b.previous) >= b.balance
          /\ ledger' = [h \in (DOMAIN ledger) \cup {3} |-> IF h = 3 THEN b ELSE ledger[h]]

AppendRecv ==
    /\ 3 \in DOMAIN ledger
    /\ 4 \notin DOMAIN ledger
    /\ LET b == RecvBlock(2, 3)
       IN /\ PublicKeyOf(ledger, b.previous) = 2
          /\ ValueOfSendBlock(ledger, b.source) > 0
          /\ ledger' = [h \in (DOMAIN ledger) \cup {4} |-> IF h = 4 THEN b ELSE ledger[h]]

Next == AppendSend \/ AppendRecv

Inv ==
    \A h \in DOMAIN ledger :
        LET b == ledger[h]
        IN /\ (b.type = "open" \/ PublicKeyOf(ledger, b.previous) \in {1, 2})
           /\ (b.type # "receive" \/ (BalanceAt(ledger, b.previous) + ValueOfSendBlock(ledger, b.source) = 9))
"#;
    let src = module("NanoLedgerWalkers", ledger_src);
    let base = spec::load(&src, cfg);
    let layout = Arc::new(Layout::new(observe_shapes(&base)));
    let interp = assert_explore_all_backends_and_paranoid(&src, cfg, &layout, "NanoLedgerWalkers");
    assert_eq!(interp.outcome, Outcome::Ok);
    let h = Harness::with_shapes(&src, cfg, layout.vars.to_vec());
    assert_zero_interp_and_outlined(&h, "NanoLedgerWalkers", &["PublicKeyOf", "BalanceAt", "ValueOfSendBlock"]);
    assert_all_tiers_agree(&h, "NanoLedgerWalkers", 32, false);

    // 2. Syntactic perturbations:
    //    - Reordered parameter order `LookupPK(h, l)`,
    //    - Non-recursive transitive helper `ReadBal(l, h) == l[h].balance` +
    //      outlined >= 24-node non-recursive helper `ScoreBlock(l, h)`,
    //    - Chained `f[k1][k2]` with total fixed-domain `f[acct]` and fallible `k2`,
    //    - Chained `f[k1][k2]` and `LET row == f[k] IN row["type"]` with fallible `k1`.
    let pert_specs: [(&str, &str, &[&str]); 4] = [
        (
            "ReorderedFnAppParam",
            r#"EXTENDS Integers
VARIABLE ledger
OpenBlock(pk, bal) == [type |-> "open", pk |-> pk, balance |-> bal]
SendBlock(prev, bal) == [type |-> "send", previous |-> prev, balance |-> bal]
RECURSIVE LookupPK(_, _)
LookupPK(h, l) ==
    LET sb == l[h]
    IN IF sb.type = "open" THEN sb.pk ELSE LookupPK(sb.previous, l)
Init == ledger = [h \in {1} |-> OpenBlock(1, 10)]
Next ==
    /\ 2 \notin DOMAIN ledger
    /\ ledger' = [h \in (DOMAIN ledger) \cup {2} |-> IF h = 2 THEN SendBlock(1, 4) ELSE ledger[h]]
Inv == \A h \in DOMAIN ledger : ledger[h].type = "open" \/ LookupPK(ledger[h].previous, ledger) = 1
"#,
            &["LookupPK"],
        ),
        (
            "TransitiveAndOutlinedFnAppHelper",
            r#"EXTENDS Integers
VARIABLE ledger
OpenBlock(pk, bal) == [type |-> "open", pk |-> pk, balance |-> bal]
SendBlock(prev, bal) == [type |-> "send", previous |-> prev, balance |-> bal]
ReadBal(l, h) == l[h].balance - 1
ScoreBlock(l, h) ==
    LET b0 == ReadBal(l, h)
    IN ((b0 + 1) + (b0 + 2)) + ((b0 + 3) + (b0 + 4)) + ((b0 + 5) + (b0 + 6)) + ((b0 + 7) + (b0 + 8))
RECURSIVE SumChain(_, _)
SumChain(l, h) ==
    LET b == ReadBal(l, h)
        sb == l[h]
    IN IF sb.type = "open" THEN b ELSE b + SumChain(l, sb.previous)
Init == ledger = [h \in {1} |-> OpenBlock(1, 10)]
Next ==
    /\ 2 \notin DOMAIN ledger
    /\ ledger' = [h \in (DOMAIN ledger) \cup {2} |-> IF h = 2 THEN SendBlock(1, 4) ELSE ledger[h]]
Inv ==
    \A h \in DOMAIN ledger :
        LET blk == ledger[h]
        IN blk.type = "open" \/ (ScoreBlock(ledger, blk.previous) > 0 /\ ScoreBlock(ledger, blk.previous) > 1 /\ SumChain(ledger, blk.previous) >= 0)
"#,
            &["ScoreBlock", "SumChain"],
        ),
        (
            "ChainedFnAppTotalFirstKey",
            r#"EXTENDS Integers
VARIABLE tbl
OpenB(v) == [type |-> "open", val |-> v]
StepB(p, v) == [type |-> "step", previous |-> p, val |-> v]
RECURSIVE Walk2(_, _, _)
Walk2(f, acct, h) ==
    LET b == f[acct][h]
    IN IF b.type = "open" THEN b.val ELSE b.val + Walk2(f, acct, b.previous)
Init ==
    tbl = [a \in {"a1", "a2"} |-> [h \in {1} |-> OpenB(IF a = "a1" THEN 1 ELSE 2)]]
Next ==
    /\ 2 \notin DOMAIN tbl["a1"]
    /\ tbl' = [a \in {"a1", "a2"} |->
                [h \in (DOMAIN tbl[a]) \cup {2} |->
                    IF h = 2 THEN StepB(1, 3) ELSE tbl[a][h]]]
Inv ==
    \A a \in {"a1", "a2"} : \A h \in DOMAIN tbl[a] :
        LET b == tbl[a][h]
        IN b.type = "open" \/ Walk2(tbl, a, b.previous) \in {1, 2}
"#,
            &["Walk2"],
        ),
        (
            "ChainedFnAppFallibleFirstKey",
            r#"EXTENDS Integers
VARIABLE ledger
OpenB(v) == [kind |-> 0, val |-> v]
StepB(p, v) == [kind |-> 1, previous |-> p, val |-> v]
RECURSIVE WalkSub(_, _)
WalkSub(f, h) ==
    IF f[h]["kind"] = 0 THEN f[h]["val"]
    ELSE f[h]["val"] + WalkSub(f, f[h]["previous"])
RECURSIVE WalkLetSub(_, _)
WalkLetSub(f, h) ==
    LET row == f[h]
    IN IF row["kind"] = 0 THEN row["val"]
       ELSE row["val"] + WalkLetSub(f, row["previous"])
Init == ledger = [h \in {1} |-> OpenB(7)]
Next ==
    /\ 2 \notin DOMAIN ledger
    /\ ledger' = [h \in (DOMAIN ledger) \cup {2} |-> IF h = 2 THEN StepB(1, 3) ELSE ledger[h]]
Inv ==
    \A h \in DOMAIN ledger :
        LET b == ledger[h]
        IN b.kind = 0 \/ (WalkSub(ledger, b.previous) = 7 /\ WalkLetSub(ledger, b.previous) = 7)
"#,
            &["WalkSub", "WalkLetSub"],
        ),
    ];

    for (name, body, req_fns) in pert_specs {
        let msrc = module(name, body);
        let base = spec::load(&msrc, cfg);
        let layout = Arc::new(Layout::new(observe_shapes(&base)));
        let interp = assert_explore_all_backends_and_paranoid(&msrc, cfg, &layout, name);
        assert_eq!(interp.outcome, Outcome::Ok, "{name}");
        let h = Harness::with_shapes(&msrc, cfg, layout.vars.to_vec());
        assert_zero_interp_and_outlined(&h, name, req_fns);
        assert_all_tiers_agree(&h, name, 32, false);
    }
}

#[test]
fn fnapp_strictness_preserves_keep_lazy_soundness_and_error_order() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Unused lazy-domain `FnConstruct` and `DefKind::Fn` passed to `ApplyFn`:
    //    when `flag = TRUE`, must return `0` without evaluating `(1..0)[1]`.
    let unused_lazy_construct = r#"EXTENDS Integers, Sequences
VARIABLE flag
ApplyFn(f, k) == IF flag THEN 0 ELSE f[k]
Init == flag = TRUE
Next == flag' = flag
Inv == ApplyFn([x \in (1..0)[1] |-> x], 1) = 0
"#;
    check_keep_lazy_spec("FnAppUnusedLazyConstruct", unused_lazy_construct, cfg, false, false, None);

    let unused_lazy_def_fn = r#"EXTENDS Integers, Sequences
VARIABLE flag
ApplyFn(f, k) == IF flag THEN 0 ELSE f[k]
Init == flag = TRUE
Next == flag' = flag
Inv ==
    LET g[x \in (1..0)[1]] == x
    IN ApplyFn(g, 1) = 0
"#;
    check_keep_lazy_spec("FnAppUnusedLazyDefFn", unused_lazy_def_fn, cfg, false, false, None);

    // 2. Partial lazy `FnConstruct` and `DefKind::Fn` applied only to a safe
    //    point `k = 1` must never eagerly materialize the failing point `x = 2`.
    let partial_lazy_apply = r#"EXTENDS Integers
VARIABLE k
ApplyFn(f, idx) == f[idx]
Init == k = 1
Next == k' = k
Inv ==
    /\ ApplyFn([x \in {1, 2} |-> IF x = 1 THEN 10 ELSE 1 \div 0], k) = 10
    /\ (LET g[x \in {1, 2}] == IF x = 1 THEN 10 ELSE 1 \div 0 IN ApplyFn(g, k)) = 10
"#;
    check_keep_lazy_spec("FnAppPartialLazyPoint", partial_lazy_apply, cfg, false, false, None);

    // 3. `ApplyFn2(f, k) == f[k]` with failing lazy domain `(1..0)[1]` and
    //    failing argument `k = 1 \div 0` must preserve exact TLC error order
    //    across all backends (identical to `-interp`).
    let bad_dom_and_arg = r#"EXTENDS Integers, Sequences
VARIABLE x
ApplyFn2(f, k) == f[k]
Init == x = 0
Next == x' = x
Inv == ApplyFn2([i \in (1..0)[1] |-> i], 1 \div x) = 0
"#;
    check_keep_lazy_spec("FnAppBadDomAndArgOrder", bad_dom_and_arg, cfg, true, false, None);

    // 4. Chained `f[k1][k2]` where `k1` is a failing `FnConstruct` (not
    //    `keep_lazy`-invariant) must NOT force `k1` strictly ahead of `f[k1]`:
    //    `f[k1]` raises NotInDomain, not DivByZero.
    let chained_lazy_k1 = r#"EXTENDS Integers
VARIABLE f
Lookup2(tbl, k1, k2) == tbl[k1][k2]
Init == f = [a \in {1} |-> [b \in {1} |-> 42]]
Next == f' = f
Inv == Lookup2(f, [i \in {1, 2} |-> 1 \div 0], 1) = 42
"#;
    let out_lazy_k1 = check_keep_lazy_spec("FnAppChainedLazyK1", chained_lazy_k1, cfg, true, false, None);
    if let Outcome::Error(err) = &out_lazy_k1 {
        assert!(!err.message.to_lowercase().contains("zero"), "FnAppChainedLazyK1 must fail on domain lookup, not div-by-zero: {err:?}");
    }

    // 5. Chained `f[k1][k2]` on a dynamic `Shape::Map` where `k1 \notin DOMAIN f`
    //    must NOT hoist failing `k2 = 1 \div 0` ahead of `f[k1]`.
    let chained_dynamic_map_err = r#"EXTENDS Integers
VARIABLE m
Lookup2(tbl, k1, k2) == tbl[k1][k2]
Init == m = [a \in {1} |-> [b \in {1} |-> 42]]
Next == m' = [a \in {1, 2} |-> [b \in {1} |-> 42]]
Inv == Lookup2(m, 99, 1 \div 0) = 42
"#;
    let out_dyn_map = check_keep_lazy_spec("FnAppChainedDynamicMapErrOrder", chained_dynamic_map_err, cfg, true, false, None);
    if let Outcome::Error(err) = &out_dyn_map {
        assert!(
            !err.message.to_lowercase().contains("zero"),
            "FnAppChainedDynamicMapErrOrder must fail on f[99] domain lookup, not div-by-zero: {err:?}"
        );
    }
}

#[test]
fn overridden_builtin_never_hoists_unused_arguments() {
    // `.cfg` `CONSTANT + <- UseSecondOnly`: `+` is overridden by a non-strict
    // user operator that ignores its first argument. `walk_strict_stmt`,
    // `walk_strict_expr`, and `has_refinable_spine` must check
    // `!ip.is_builtin_overridden(op)` so unused `args[0]` (both volatile
    // `TLCSet` in actions and fallible `1 \div 0` in inline & outlined
    // helpers) is never eagerly evaluated.
    let cfg = "CONSTANT + <- UseSecondOnly\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Action-level inline & multi-use `Helper(IF TLCSet(1, 99) THEN 1 ELSE 0, 1)`
    //    never runs `TLCSet(1, 99)`.
    let action_src = r#"EXTENDS Integers, TLC
VARIABLE x
UseSecondOnly(a, b) == b
HelperStmt(a, b) == /\ (a + b) = 1 /\ (a + b) = 1 /\ x' = 1
HelperExpr(a, b) == x' = (a + b)
Init == /\ TLCSet(1, 0) /\ x = 0
Next ==
  \/ (x = 0 /\ HelperStmt(IF TLCSet(1, 99) THEN 1 ELSE 0, 1))
  \/ (x = 1 /\ HelperExpr(IF TLCSet(1, 99) THEN 1 ELSE 0, 1))
Inv == TLCGet(1) = 0
"#;
    let action_mod = module("OverriddenPlusActionLazy", action_src);
    let action_layout = Arc::new(Layout::new(vec![tlx_layout::Shape::Int { lo: 0, hi: 2 }]));
    assert_explore_all_backends_and_paranoid(&action_mod, cfg, &action_layout, "OverriddenPlusActionLazy");

    // 2. Expression-level inline, outlined (large multi-call body), and
    //    conditional/refinable-spine `Helper(1 \div 0, 1)` never evaluates
    //    unused `args[0]`.
    let expr_src = r#"EXTENDS Integers, TLC
VARIABLE x
UseSecondOnly(a, b) == b
HelperInline(a, b) == a + b
HelperRefine(a, b) == IF b = 1 THEN a + b ELSE a + 2
HelperSpine(a, b) == (IF b = 1 THEN a ELSE a) + b
HelperOutlined(a, b) ==
  LET r1 == a + b
      r2 == IF r1 = 1 THEN r1 ELSE r1
      r3 == IF r2 = 1 THEN r2 ELSE r2
      r4 == IF r3 = 1 THEN r3 ELSE r3
      r5 == IF r4 = 1 THEN r4 ELSE r4
  IN r5
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv ==
  /\ HelperInline(1 \div 0, 1) = 1
  /\ HelperRefine(1 \div 0, 1) = 1
  /\ HelperSpine(1 \div 0, 1) = 1
  /\ HelperOutlined(1 \div 0, 1) = 1
  /\ HelperOutlined(1 \div 0, 1) = 1
  /\ HelperOutlined(1 \div 0, 1) = 1
"#;
    let expr_mod = module("OverriddenPlusExprLazy", expr_src);
    let expr_layout = Arc::new(Layout::new(vec![tlx_layout::Shape::Int { lo: 0, hi: 2 }]));
    assert_explore_all_backends_and_paranoid(&expr_mod, cfg, &expr_layout, "OverriddenPlusExprLazy");
}

//! Conditional strictness refinement, out-of-order strict outlining, and
//! `IF`-level thunk sharing for deferred-error operator calls (`lower/stmt/params.rs`).
//!
//! Ensures recursive folds over multi-use conditional helpers (e.g.
//! `DyadicRationals!Add`, reordered/swapped/`CASE`/wrapped equivalents,
//! fallible-condition joint-branch thunks, and single-branch multi-use
//! compound thunks) scale linearly in IR size without breaking TLC's lazy
//! deferred-error semantics or evaluation order.

use tlx_compile::ir::Expr;
use tlx_testkit::diff::{DiffReport, Harness};
use tlx_testkit::module;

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

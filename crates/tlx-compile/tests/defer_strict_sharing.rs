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

fn check_keep_lazy_spec(name: &str, body: &str, cfg: &str, expect_error: bool, require_native: bool, require_outlined: Option<&str>) {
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

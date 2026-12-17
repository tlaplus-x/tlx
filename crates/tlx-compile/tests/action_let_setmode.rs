//! Regression, soundness, and syntactic-perturbation tests for action-level
//! `LET` set-mode propagation (`Exact < ActionIter < SetExt`) and
//! `SetMode::ActionIter` set difference (`\`) / intersection (`\cap`).
//!
//! Covers:
//! 1. Zero-region, zero-boxed, zero-interpreter native lowering for action
//!    `LET` bindings (`Pos \ UNION pieces` and `Pos \cap Mask`) used in
//!    `\E e \in empty` and forwarded into helper operators `Update(e, empty)`.
//! 2. Negative Exact-mode soundness tests: `LET` bindings escaping into
//!    `x' = s`, `[p \in s |-> ...]`, lazy function constructors, or by-name
//!    action parameters preserve exact witness/value semantics under
//!    `TLX_PARANOID=1`.
//! 3. Negative duplicate-multiplicity soundness tests: `LazySet::Cup` and
//!    `LazySet::Union` (directly, as LHS of `\`, and in `LazyCup \cap s`
//!    or through by-name action helpers) preserve exact transition
//!    multiplicity under `TLX_PARANOID=1`.
//! 4. Syntactic-perturbation invariance across 2D/3D products, `0..n-1` vs
//!    `1..n`, `\` vs `\cap`, 2-binder/3-binder quantifiers, multi-arg /
//!    nested / action-level / `LET`-defined helpers, nested `LET`s, and
//!    `UNCHANGED`, verified across `-interp`, IR closure, JIT, C, and
//!    `TLX_PARANOID=1`.

use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::support::{assert_all_tiers_agree, assert_explore_all_backends_and_paranoid};
use tlx_compile::coverage::Coverage;
use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_layout::Layout;
use tlx_runtime::{Outcome, Report};
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, spec};

fn assert_actions_fully_native(h: &Harness, label: &str) {
    assert!(
        h.not_native().is_empty(),
        "{label}: expected all actions/invariants native, got {:?}\nlayout: {:?}\n{}",
        h.not_native(),
        h.layout,
        h.actions.iter().filter_map(|a| a.as_ref().map(|a| h.dump(&a.name))).collect::<Vec<_>>().join("\n")
    );
    assert_eq!(
        h.native.mixed, 0,
        "{label}: expected 0 host-region functions, got mixed={} (actions={:?}, invariants={:?})",
        h.native.mixed, h.native.mixed_actions, h.native.mixed_invariants
    );
    assert!(!h.actions.is_empty(), "{label}: expected at least one compiled action");
    for (idx, a) in h.actions.iter().enumerate() {
        let a = a.as_ref().unwrap_or_else(|| panic!("{label}: action #{idx} failed to lower"));
        let cov = Coverage::of_stmt(&a.body);
        assert!(cov.fully_typed(), "{label}: action {} has boxed={} interp={} nodes:\n{}", a.name, cov.boxed, cov.interp, h.dump(&a.name));
    }
    for f in &h.typing.funcs {
        let mut cov = Coverage::default();
        cov.expr(&f.body);
        assert!(cov.fully_typed(), "{label}: outlined helper {} has boxed={} interp={} nodes", f.name, cov.boxed, cov.interp);
    }
}

fn assert_explore_ok_all_backends(src: &str, cfg: &str, layout: &Arc<Layout>, label: &str) -> Report<tlx_eval::model::State> {
    let interp = assert_explore_all_backends_and_paranoid(src, cfg, layout, label);
    assert_eq!(interp.outcome, Outcome::Ok, "{label}: expected interpreter Outcome::Ok");
    assert!(interp.stats.distinct > 0 && interp.stats.generated > 0, "{label}: trivial state space");
    interp
}

// ---------------------------------------------------------------------------
// 1. Zero-region action lowering: SlidingPuzzles-style SetMinus & Cap
// ---------------------------------------------------------------------------

#[test]
fn action_let_product_diff_and_helper_forwarding_lower_fully_native() {
    // Mirrors SlidingPuzzles: both top-level `LET empty == Pos \ UNION pieces`
    // and non-split conjunct `TRUE /\ LET empty == Pos \ UNION pieces` (so
    // `Lowerer::go` directly runs `let_temps_stmt` as well as `reducible_set_operands`
    // and helper parameter forwarding).
    let src = module(
        "ActionLetProductDiff",
        r#"EXTENDS Naturals, FiniteSets
VARIABLE pieces
W == 3
H == 4
Pos == (0..(W - 1)) \X (0..(H - 1))
Adjacent(p1, p2) ==
    \/ (p1[1] = p2[1] /\ (p1[2] = p2[2] + 1 \/ p2[2] = p1[2] + 1))
    \/ (p1[2] = p2[2] /\ (p1[1] = p2[1] + 1 \/ p2[1] = p1[1] + 1))
CanMove(piece, dst, emp) ==
    /\ dst \in emp
    /\ \E q \in piece : Adjacent(q, dst)
Init == pieces = { {<<0, 0>>, <<0, 1>>}, {<<1, 0>>}, {<<2, 2>>} }
TopLet ==
    LET empty == Pos \ UNION pieces
    IN \E e \in empty :
        /\ \E p \in pieces :
            /\ CanMove(p, e, empty)
            /\ pieces' = (pieces \ {p}) \cup {{e}}
NestedLet ==
    /\ Cardinality(pieces) > 0
    /\ LET empty == Pos \ UNION pieces
       IN \E e \in empty :
           /\ e \in empty
           /\ \E p \in pieces :
               /\ CanMove(p, e, empty)
               /\ pieces' = (pieces \ {p}) \cup {{e}}
Next == TopLet \/ NestedLet
Inv == Cardinality(pieces) = 3
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_actions_fully_native(&h, "action LET Pos \\ UNION pieces");
    assert_all_tiers_agree(&h, "action LET Pos \\ UNION pieces", 64, false);
    assert_explore_ok_all_backends(&src, cfg, &h.layout, "action LET Pos \\ UNION pieces");
}

#[test]
fn action_let_product_diff_assigned_in_helper_set_lowers_fully_native() {
    // Directly exercises `board' \in MoveSet(e, empty)` (unassigned `\in` RHS
    // calling a state-level helper forwarding `empty`) alongside `\E e \in empty`.
    let src = module(
        "ActionLetUpdateIn",
        r#"EXTENDS Naturals, FiniteSets
VARIABLE board
Pos == (0..2) \X (0..3)
MoveSet(e, emp) ==
    { (board \ {p}) \cup {{e}} :
        p \in { piece \in board :
            /\ e \in emp
            /\ \E q \in piece : q[1] = e[1] \/ q[2] = e[2] } }
Init == board = { {<<0, 0>>, <<0, 1>>}, {<<1, 1>>}, {<<2, 2>>} }
Next ==
    /\ Cardinality(board) > 0
    /\ LET empty == Pos \ UNION board
       IN \E e \in empty : board' \in MoveSet(e, empty)
Inv == Cardinality(board) = 3
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_actions_fully_native(&h, "action LET board' \\in MoveSet(e, empty)");
    assert_all_tiers_agree(&h, "action LET board' \\in MoveSet(e, empty)", 64, false);
    assert_explore_ok_all_backends(&src, cfg, &h.layout, "action LET board' \\in MoveSet(e, empty)");
}

#[test]
fn action_let_product_cap_lowers_fully_native() {
    // Exercises both `Pos \cap mask` and `mask \cap Pos` in an action `LET`.
    let src = module(
        "ActionLetProductCap",
        r#"EXTENDS Naturals, FiniteSets
Pos == (1..3) \X (1..3)
HasPartner(p, usable) == \E q \in usable : q # p /\ (q[1] = p[1] \/ q[2] = p[2])
VARIABLE mask, cur
Init ==
    /\ mask = {<<1, 1>>, <<1, 2>>, <<2, 2>>, <<3, 3>>}
    /\ cur = <<1, 1>>
Next ==
    \/ LET usable == Pos \cap mask
       IN \E e \in usable :
           /\ HasPartner(e, usable)
           /\ cur' = e
           /\ mask' = (mask \ {e}) \cup {<<2, 1>>}
    \/ LET usable == mask \cap Pos
       IN \E e \in usable :
           /\ Cardinality(usable) > 0
           /\ cur' = e
           /\ mask' = (mask \ {e}) \cup {<<1, 1>>}
Inv == cur \in Pos
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_actions_fully_native(&h, "action LET Pos \\cap mask");
    assert_all_tiers_agree(&h, "action LET Pos \\cap mask", 64, false);
    assert_explore_ok_all_backends(&src, cfg, &h.layout, "action LET Pos \\cap mask");
}

// ---------------------------------------------------------------------------
// 2. Negative Exact-mode soundness tests (witness & value preservation)
// ---------------------------------------------------------------------------

#[test]
fn action_let_escaping_to_assignment_and_fcn_domain_preserves_exact_semantics() {
    // `s` is used BOTH extensionally (`\E e \in s`, `<<0, 0>> \in s`) AND in
    // Exact value-escaping positions (`x' = s`, `[p \in s |-> 1]`, lazy
    // function body `f[1]`, by-name action wrapper `Run(x' = s)`).
    // Every Exact use must force `s` to stay in `SetMode::Exact`.
    let src = module(
        "ActionLetExactEscape",
        r#"EXTENDS Naturals
Pos == (0..1) \X (0..1)
Drop == (1..1) \X (1..1)
Run(A) == A
VARIABLES x, y, f
Init ==
    /\ x = {}
    /\ y = <<0, 0>>
    /\ f = [p \in {<<0, 0>>} |-> 1]
AssignDirect ==
    LET s == Pos \ Drop
    IN /\ \E e \in s : y' = e
       /\ x' = s
       /\ UNCHANGED f
AssignFcnDom ==
    LET s == Pos \ Drop
    IN /\ <<0, 0>> \in s
       /\ f' = [p \in s |-> 1]
       /\ UNCHANGED <<x, y>>
AssignViaByName ==
    LET s == Pos \ Drop
    IN /\ <<0, 0>> \in s
       /\ Run(x' = s)
       /\ UNCHANGED <<y, f>>
AssignViaLazyFn ==
    LET s == Pos \ Drop
        act == [k \in {1} |-> x' = s]
    IN /\ <<0, 0>> \in s
       /\ act[1]
       /\ UNCHANGED <<y, f>>
Next == AssignDirect \/ AssignFcnDom \/ AssignViaByName \/ AssignViaLazyFn
Inv == y \in Pos
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_all_tiers_agree(&h, "action LET exact escape", 64, false);
    assert_explore_ok_all_backends(&src, cfg, &h.layout, "action LET exact escape");
}

// ---------------------------------------------------------------------------
// 3. Negative duplicate-multiplicity tests (LazySet::Cup & LazySet::Union)
// ---------------------------------------------------------------------------

#[test]
fn action_let_lazy_cup_and_union_preserve_exact_multiplicity() {
    // Every disjunct builds a lazy set with duplicate emissions in TLC action
    // enumeration (`LazySet::Cup`, `LazySet::Cup \ {...}`, `LazySet::Cup \cap s`,
    // `LazySet::Union`, and through a by-name action wrapper `Run`).
    // Under `-tlc` and `TLX_PARANOID=1`, compiled `generated` counts and
    // per-state successor multisets must match `InterpModel` identically.
    let src = module(
        "ActionLetLazyMultiplicity",
        r#"EXTENDS Naturals
P == (0..1) \X (0..1)
Run(A) == A
VARIABLE x
Init == x = <<0, 0>>
CupDirect ==
    LET u == P \cup P
    IN /\ <<0, 0>> \in u
       /\ \E p \in u : x' = p
CupDiff ==
    LET u == (P \cup P) \ {<<0, 0>>}
    IN /\ <<1, 1>> \in u
       /\ \E p \in u : x' = p
CupCapWithLet ==
    LET s == (0..1) \X (0..1)
        cap == (P \cup P) \cap s
    IN /\ <<0, 0>> \in s
       /\ <<0, 0>> \in cap
       /\ \E p \in cap : x' = p
UnionLazy ==
    LET u == UNION {P, P}
    IN /\ <<0, 0>> \in u
       /\ \E p \in u : x' = p
CupThroughByName ==
    LET u == P \cup P
    IN /\ <<0, 0>> \in u
       /\ Run(\E p \in u : x' = p)
Next == CupDirect \/ CupDiff \/ CupCapWithLet \/ UnionLazy \/ CupThroughByName
Inv == x \in P
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_all_tiers_agree(&h, "action LET lazy multiplicity", 64, false);
    assert_explore_ok_all_backends(&src, cfg, &h.layout, "action LET lazy multiplicity");
}

#[test]
fn nested_action_let_capturing_enclosing_target_param_preserves_multiplicity() {
    // Exact reproducer for a state-dependent union `mask \cup P` passed into
    // an action operator whose nested `LET` (0-ary, parameterized, or lazy
    // function constructor) captures the enclosing assignment-target parameter
    // `dst` (`x'`). Must preserve `ActionIter` (never relax `mask \cup P` to
    // `SetExt` / `bitUnion`), matching exact TLC multiplicity across `-interp`,
    // IR, C, JIT, and `TLX_PARANOID=1`.
    let single_src = module(
        "NestedActionLetCapturedTargetSingle",
        r#"EXTENDS Naturals
VARIABLES mask, x
P == (0..1) \X (0..1)
Draw(dst, options) ==
    LET Inner == dst \in options /\ UNCHANGED mask
    IN Inner
Init ==
    /\ mask = {<<0, 0>>, <<0, 1>>, <<1, 0>>, <<1, 1>>}
    /\ x = <<0, 0>>
Next ==
    /\ x \in P
    /\ LET u == mask \cup P
       IN /\ <<0, 0>> \in u
          /\ Draw(x', u)
Inv == x \in P
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_single = Harness::new(&single_src, cfg);
    let report = h_single.run_reachable(64);
    report.assert_ok("nested action LET capturing target param (single)");
    let (ir, native) = report.totals();
    assert_eq!(ir.wrong + native.wrong + ir.bailout + native.bailout, 0, "{}", report.render());
    assert!(ir.agree > 0, "{}", report.render());
    let interp = assert_explore_ok_all_backends(&single_src, cfg, &h_single.layout, "nested action LET capturing target param (single)");
    assert_eq!((interp.stats.distinct, interp.stats.generated), (4, 33));

    let multi_src = module(
        "NestedActionLetCapturedTargetMulti",
        r#"EXTENDS Naturals
VARIABLES mask, x
P == (0..1) \X (0..1)
DrawZeroAry(dst, options) ==
    LET Inner == dst \in options /\ UNCHANGED mask
    IN Inner
DrawParam(dst, options) ==
    LET Inner(opts) == dst \in opts /\ UNCHANGED mask
    IN Inner(options)
DrawLazyFn(dst, options) ==
    LET act == [k \in {1} |-> dst \in options /\ UNCHANGED mask]
    IN act[1]
DrawHO(Step(_)) == Step(x') /\ UNCHANGED mask
Init ==
    /\ mask = {<<0, 0>>, <<0, 1>>, <<1, 0>>, <<1, 1>>}
    /\ x = <<0, 0>>
Next ==
    \/ (/\ x \in P
        /\ LET u == mask \cup P
           IN /\ <<0, 0>> \in u
              /\ DrawZeroAry(x', u))
    \/ (/\ x \in P
        /\ LET u == mask \cup P
           IN /\ <<0, 0>> \in u
              /\ DrawParam(x', u))
    \/ (/\ x \in P
        /\ LET u == mask \cup P
           IN /\ <<0, 0>> \in u
              /\ DrawLazyFn(x', u))
    \/ (/\ x \in P
        /\ LET u == mask \cup P
           IN /\ <<0, 0>> \in u
              /\ DrawHO(LAMBDA dst : dst \in u))
    \/ (/\ x \in P
        /\ LET u == mask \cup P
               Put(dst) == dst \in u
           IN /\ <<0, 0>> \in u
              /\ DrawHO(Put))
Inv == x \in P
"#,
    );
    let h_multi = Harness::new(&multi_src, cfg);
    let report_multi = h_multi.run_reachable(64);
    report_multi.assert_ok("nested action LET capturing target param (multi)");
    let (ir_m, native_m) = report_multi.totals();
    assert_eq!(ir_m.wrong + native_m.wrong + ir_m.bailout + native_m.bailout, 0, "{}", report_multi.render());
    assert!(ir_m.agree > 0, "{}", report_multi.render());
    assert_explore_ok_all_backends(&multi_src, cfg, &h_multi.layout, "nested action LET capturing target param (multi)");
}

// ---------------------------------------------------------------------------
// 4. Syntactic-perturbation invariance (Rule 5)
// ---------------------------------------------------------------------------

#[test]
fn syntactic_perturbations_3d_multibinder_nested_let_helpers_lower_fully_native() {
    // Covers:
    // - 3D Cartesian product `(0..1) \X (0..1) \X (0..1)` and `1..2` bounds
    // - 2-binder and 3-binder `\E` quantifiers over `LET` bindings
    // - Nested helper chain `Outer -> Inner(e, empty, k)` and action-level
    //   helper `Step(e1, e2, empty)` plus `LET`-defined helper `LocalOk`
    // - Nested `LET`s and `UNCHANGED (LET ...)`
    let src = module(
        "ActionLetPerturbations",
        r#"EXTENDS Naturals, FiniteSets
Grid3D == (0..1) \X (0..1) \X (0..1)
Grid1Based == (1..2) \X (1..2)
InnerCheck(e, emp, k) == e \in emp /\ Cardinality(emp) >= k
OuterCheck(e, emp, k) == InnerCheck(e, emp, k)
VARIABLES cells3, cells2
Init ==
    /\ cells3 = { {<<0, 0, 0>>}, {<<1, 1, 1>>} }
    /\ cells2 = {<<1, 1>>}
Step2(e1, e2, emp) ==
    /\ OuterCheck(e1, emp, 2)
    /\ OuterCheck(e2, emp, 2)
    /\ e1 # e2
    /\ cells2' = {e1, e2}
    /\ UNCHANGED cells3
Move3D ==
    /\ Cardinality(cells3) > 0
    /\ LET base == Grid3D
       IN LET empty == base \ UNION cells3
              LocalOk(p) == p \in empty
          IN \E e1 \in empty, e2 \in empty, e3 \in empty :
              /\ LocalOk(e1) /\ OuterCheck(e2, empty, 1) /\ e3 \in empty
              /\ e1 # e2 /\ e2 # e3
              /\ cells3' = { {e1}, {e2} }
              /\ UNCHANGED (LET u2 == Grid1Based \ cells2 IN cells2)
Move2D ==
    LET empty2 == Grid1Based \ cells2
    IN \E e1, e2 \in empty2 : Step2(e1, e2, empty2)
Next == Move3D \/ Move2D
Inv == Cardinality(UNION cells3) = 2 /\ cells2 \subseteq Grid1Based
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_actions_fully_native(&h, "syntactic perturbations (3D, 1..n, multi-binder, nested LET, helpers)");
    assert_all_tiers_agree(&h, "syntactic perturbations", 64, false);
    assert_explore_ok_all_backends(&src, cfg, &h.layout, "syntactic perturbations");
}

// ---------------------------------------------------------------------------
// 5. Mutual-recursion complexity, coinductive cache soundness, and parity
// ---------------------------------------------------------------------------

#[test]
fn mutual_recursion_four_op_nano_shape_lowers_fast_and_agrees_all_backends() {
    // Models a Nano.tla-shaped 4-operator mutually recursive call graph
    // (`BalanceAt` <-> `ValueOfSendBlock` <-> `ValueOfReceiveBlock` <->
    // `PreviousBalance`), each taking multiple parameters, performing 3+
    // cross-calls, using nested `LET`s referencing outer parameters and
    // `CHOOSE`, unrolled during IR lowering.
    // Without target-presence short-circuiting, cycle guards, and SCC
    // memoization, IR lowering hangs >60s.
    let src = module(
        "MutualRecursionNanoShape",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES ledger, tip, bal
RECURSIVE BalanceAt(_, _), ValueOfSendBlock(_, _, _), ValueOfReceiveBlock(_, _), PreviousBalance(_, _)
BalanceAt(hash, ld) ==
    IF hash = 0 THEN 10
    ELSE LET b == ld[hash]
             prev == PreviousBalance(b, ld)
         IN IF b.kind = "send" THEN prev - ValueOfSendBlock(b, hash, ld)
            ELSE IF b.kind = "recv" THEN prev + ValueOfReceiveBlock(b, ld)
            ELSE prev + BalanceAt(hash - 1, ld)
ValueOfSendBlock(block, hash, ld) ==
    IF hash = 0 \/ block.prev = 0 THEN block.amt
    ELSE LET p == PreviousBalance(block, ld)
             r == ValueOfReceiveBlock(ld[block.prev], ld)
             b == BalanceAt(hash - 1, ld)
         IN IF p >= r /\ b >= block.amt THEN block.amt ELSE 0
ValueOfReceiveBlock(block, ld) ==
    IF block.prev = 0 THEN block.amt
    ELSE LET src == ld[block.prev]
             s == ValueOfSendBlock(src, block.prev, ld)
             b == BalanceAt(block.prev, ld)
         IN IF s >= 0 /\ b >= 0 THEN block.amt ELSE 0
PreviousBalance(block, ld) ==
    IF block.prev = 0 THEN 10
    ELSE LET h == block.prev
             base == BalanceAt(h, ld)
         IN IF base >= 0 THEN base ELSE 0
Genesis == [kind |-> "open", prev |-> 0, amt |-> 1]
Init ==
    /\ ledger = [i \in 0..2 |-> Genesis]
    /\ tip = 0
    /\ bal = 10
Step ==
    /\ tip < 2
    /\ LET nextHash == tip + 1
           chosen == CHOOSE k \in {"send", "recv"} : k = IF tip = 0 THEN "send" ELSE "recv"
           blk == [kind |-> chosen, prev |-> tip, amt |-> 1]
           ld2 == [ledger EXCEPT ![nextHash] = blk]
       IN /\ ledger' = ld2
          /\ tip' = nextHash
          /\ bal' = BalanceAt(nextHash, ld2)
Next == Step
Inv == bal >= 0 /\ tip <= 2
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // Measure pure IR lowering time directly (excluding C compiler startup).
    let base = Arc::new(spec::load(&src, cfg));
    let layout = Arc::new(Layout::new(crate::support::observe_shapes(&base)));
    let ir_settings = Settings::from_lookup(|k| (k == "TLX_NO_NATIVE").then(|| "1".into())).unwrap();
    let t0 = Instant::now();
    let _enc = EncModel::new(base, layout.clone(), Vec::new(), &ir_settings);
    let lower_elapsed = t0.elapsed();
    assert!(
        lower_elapsed < Duration::from_millis(500),
        "4-op mutually recursive Nano-shaped IR lowering took {:?} (expected < 500ms)",
        lower_elapsed
    );

    let h = Harness::new(&src, cfg);
    assert_all_tiers_agree(&h, "4-op Nano-shaped mutual recursion", 64, false);
    assert_explore_ok_all_backends(&src, cfg, &h.layout, "4-op Nano-shaped mutual recursion");
}

#[test]
fn mutual_recursion_coinductive_exact_soundness_and_positive_extensional() {
    // 1. Negative coinductive soundness: `ActA` calls `ActB` before forcing
    // `Exact` (`x' = S`), and `FcnA` calls `FcnB` before building `[k \in S |-> k]`
    // over a `1..2` interval witness; `ActB` and `FcnB` are then invoked
    // directly in separate disjuncts. Both must resolve to `Exact` (no stale
    // provisional `SetExt` cache pollution), and `DupA`/`DupB` must preserve
    // `ActionIter` duplicate multiplicity on `P \cup P`.
    let neg_src = module(
        "MutualCoinductiveNegative",
        r#"EXTENDS Naturals
Pos == (0..1) \X (0..1)
Drop == {<<1, 1>>}
VARIABLES x, f, m
RECURSIVE ActA(_, _), ActB(_, _), FcnA(_, _), FcnB(_, _), DupA(_, _), DupB(_, _)
ActA(S, d) == IF d = 0 THEN x' = S ELSE ActB(S, d - 1)
ActB(T, d) == ActA(T, d)
FcnA(S, k) == IF k = 0 THEN [p \in S |-> p] ELSE FcnB(S, k - 1)
FcnB(T, k) == FcnA(T, k)
DupA(S, d) == IF d = 0 THEN \E e \in S : m' = e ELSE DupB(S, d - 1)
DupB(T, d) == DupA(T, d)
Init ==
    /\ x = {}
    /\ f = [p \in 1..2 |-> p]
    /\ m = <<0, 0>>
CallActA ==
    LET s == Pos \ Drop
    IN /\ <<0, 0>> \in s
       /\ ActA(s, 1)
       /\ UNCHANGED <<f, m>>
CallActB ==
    LET s == Pos \ Drop
    IN /\ <<0, 0>> \in s
       /\ ActB(s, 1)
       /\ UNCHANGED <<f, m>>
CallFcnA ==
    LET dom == 1..2
    IN /\ 1 \in dom
       /\ f' = FcnA(dom, 1)
       /\ UNCHANGED <<x, m>>
CallFcnB ==
    LET dom == 1..2
    IN /\ 1 \in dom
       /\ f' = FcnB(dom, 1)
       /\ UNCHANGED <<x, m>>
CallDupA ==
    LET u == Pos \cup Pos
    IN /\ <<0, 0>> \in u
       /\ DupA(u, 1)
       /\ UNCHANGED <<x, f>>
CallDupB ==
    LET u == Pos \cup Pos
    IN /\ <<0, 0>> \in u
       /\ DupB(u, 1)
       /\ UNCHANGED <<x, f>>
Next == CallActA \/ CallActB \/ CallFcnA \/ CallFcnB \/ CallDupA \/ CallDupB
Inv == m \in Pos /\ f[1] = 1 /\ f[2] = 2
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h_neg = Harness::new(&neg_src, cfg);
    assert_all_tiers_agree(&h_neg, "mutual recursion coinductive Exact soundness", 64, false);
    assert_explore_ok_all_backends(&neg_src, cfg, &h_neg.layout, "mutual recursion coinductive Exact soundness");

    // 2. Positive extensional propagation across mutually recursive helpers:
    // `EvenIn` <-> `OddIn` observe `empty` purely extensionally, so `Pos \ UNION pieces`
    // lowers fully native with zero host regions or boxed nodes.
    let pos_src = module(
        "MutualCoinductivePositive",
        r#"EXTENDS Naturals, FiniteSets
VARIABLE pieces
Pos == (0..2) \X (0..2)
RECURSIVE EvenIn(_, _, _), OddIn(_, _, _)
EvenIn(e, S, k) == IF k = 0 THEN e \in S ELSE OddIn(e, S, k - 1)
OddIn(e, T, k) == IF k = 0 THEN Cardinality(T) > 0 ELSE EvenIn(e, T, k - 1)
Init == pieces = { {<<0, 0>>, <<0, 1>>}, {<<1, 1>>} }
Next ==
    /\ Cardinality(pieces) > 0
    /\ LET empty == Pos \ UNION pieces
       IN \E e \in empty :
           /\ EvenIn(e, empty, 2)
           /\ OddIn(e, empty, 1)
           /\ \E p \in pieces : pieces' = (pieces \ {p}) \cup {{e}}
Inv == Cardinality(pieces) = 2
"#,
    );
    let h_pos = Harness::new(&pos_src, cfg);
    assert_actions_fully_native(&h_pos, "mutual recursion positive extensional propagation");
    assert_all_tiers_agree(&h_pos, "mutual recursion positive extensional propagation", 64, false);
    assert_explore_ok_all_backends(&pos_src, cfg, &h_pos.layout, "mutual recursion positive extensional propagation");
}

#[test]
fn mutual_recursion_syntactic_perturbations_2way_3way_nested_let_all_backends() {
    // Covers 2-way mutual recursion, 3-way mutual recursion (`Ring1 -> Ring2 -> Ring3 -> Ring1`),
    // mixed DemandCtx (`MixA` under `SetExt` calling `MixB` calling `MixA` under `Exact`),
    // and nested `LET`s referencing outer parameters (including mutually recursive `LET`s).
    let src = module(
        "MutualRecursionPerturbations",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES x, y
RECURSIVE Ring1(_, _), Ring2(_, _), Ring3(_, _), MixA(_, _), MixB(_, _)
Ring1(S, k) ==
    IF k = 0 THEN x \in S
    ELSE LET sub == S \ {0}
         IN Ring2(sub, k - 1) /\ Ring3(S, 0)
Ring2(S, k) ==
    IF k = 0 THEN Cardinality(S) > 0
    ELSE Ring3(S, k - 1)
Ring3(S, k) ==
    IF k = 0 THEN 1 \in S
    ELSE Ring1(S, k - 1)
MixA(S, d) == IF d = 0 THEN S ELSE MixB(S, d - 1)
MixB(T, d) == IF d = 0 THEN T ELSE IF 1 \in MixA(T, d - 1) THEN MixA(T, d - 1) ELSE T
LetCycle(S) ==
    LET RECURSIVE L1(_, _), L2(_, _)
        L1(a, k) == IF k = 0 THEN a \in S ELSE L2(a, k - 1)
        L2(b, k) == IF k = 0 THEN b \in S ELSE L1(b, k - 1)
    IN L1(x, 1)
Init == x = 1 /\ y = 1..2
Next ==
    \/ /\ LET dom == 1..2
          IN /\ Ring1(dom, x)
             /\ LetCycle(dom)
             /\ x' \in dom
             /\ y' = MixB(dom, 1)
    \/ /\ LET dom == 1..2
          IN /\ 1 \in MixA(dom, 1)
             /\ x' = x
             /\ y' = MixA(dom, 0)
Inv == x \in 1..2 /\ y = 1..2
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&src, cfg);
    assert_all_tiers_agree(&h, "mutual recursion syntactic perturbations", 64, false);
    assert_explore_ok_all_backends(&src, cfg, &h.layout, "mutual recursion syntactic perturbations");
}

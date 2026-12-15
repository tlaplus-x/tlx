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

use crate::support::{assert_all_tiers_agree, assert_explore_all_backends_and_paranoid};
use tlx_compile::coverage::Coverage;
use tlx_layout::Layout;
use tlx_runtime::{Outcome, Report};
use tlx_testkit::diff::Harness;
use tlx_testkit::module;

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

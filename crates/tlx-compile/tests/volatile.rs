//! Nondeterministic and side-effecting builtins (RandomElement,
//! RandomSubset, ...) must not be folded into constants at compile time:
//! they are evaluated every time the action runs.

use std::sync::Arc;

use tlx_compile::ir::{ExprKind, Stmt};
use tlx_compile::lower::Lowerer;
use tlx_compile::types::Typing;
use tlx_layout::{Layout, Shape};

const SPEC: &str = r#"---- MODULE Volatile ----
EXTENDS Naturals, FiniteSets, TLC, Randomization
VARIABLE x
Pick(S) == RandomElement(S)
Sub == RandomSubset(3, 1..10)
Init == x = 0
A1 == x' = RandomElement(1..1000)
A2 == x' = Pick(1..1000)
A3 == x' = Cardinality(RandomSubset(3, 1..10))
A4 == x' = Cardinality(RandomSetOfSubsets(2, 2, 1..5))
A5 == x' = LET s == RandomSubset(2, 1..10) IN Cardinality(s)
Next == A1 \/ A2 \/ A3 \/ A4 \/ A5
====
"#;

/// The values assigned in `s`.
fn assigned(s: &Stmt, out: &mut Vec<ExprKind>) {
    if let Stmt::Assign { value, .. } = s {
        out.push((*value.kind).clone());
    }
    s.for_each_sub_stmt(&mut |b| assigned(b, out));
}

#[test]
fn random_builtins_are_not_constants() {
    let model = tlx_testkit::spec::load(SPEC, "INIT Init\nNEXT Next\n");
    let mut lw = Lowerer::with_typing(&model.ip, Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1000 }]))));
    let mut n = 0;
    for a in model.actions() {
        let f = lw.lower_action(a).unwrap_or_else(|e| panic!("lower {}: {}", a.name, e.0));
        let mut vals = Vec::new();
        assigned(&f.body, &mut vals);
        for v in vals {
            n += 1;
            assert!(!matches!(v, ExprKind::Const(_)), "action {}: a random value was folded into a constant", a.name);
        }
    }
    assert_eq!(n, 5);
}

#[test]
fn enc_model_forwards_can_pipeline_successors() {
    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::Model;

    let pure_base = Arc::new(tlx_testkit::spec::load(
        "---- MODULE PureEnc ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' \\in 0..10\n====\n",
        "INIT Init\nNEXT Next\n",
    ));
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 10 }]));
    let settings = Settings::from_lookup(|_| None).unwrap();
    let pure_enc = EncModel::new(pure_base, layout, Vec::new(), &settings);
    assert!(pure_enc.can_pipeline_successors());

    let volatile_base = Arc::new(tlx_testkit::spec::load(SPEC, "INIT Init\nNEXT Next\n"));
    let vol_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1000 }]));
    let volatile_enc = EncModel::new(volatile_base, vol_layout, Vec::new(), &settings);
    assert!(!volatile_enc.can_pipeline_successors());
}

#[test]
fn enc_model_view_error_after_violation_preserves_exact_generated_count() {
    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::{explore, Model, Options, Outcome};

    let tla = "---- MODULE QueueView ----\n\
               EXTENDS Naturals, Sequences\n\
               VARIABLE queue\n\
               Init == queue = <<0>>\n\
               Next == \\E x \\in {1, 2} : queue' = IF x = 1 THEN <<1>> ELSE <<>>\n\
               Inv == queue # <<1>>\n\
               OkInv == TRUE\n\
               V == Head(queue)\n\
               ====\n";
    let settings = Settings::from_lookup(|_| None).unwrap();
    let seq_shape = Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 2 }), max_len: 2 };
    let layout = Arc::new(Layout::new(vec![seq_shape]));

    let base_viol = Arc::new(tlx_testkit::spec::load(tla, "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n"));
    let enc_viol = EncModel::new(base_viol, layout.clone(), Vec::new(), &settings);
    assert!(enc_viol.can_pipeline_successors());
    let r_viol = explore(&enc_viol, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(r_viol.outcome, Outcome::InvariantViolated("Inv".into()));
    assert_eq!(r_viol.stats.distinct, 2);
    assert_eq!(r_viol.stats.generated, 2);

    let base_err = Arc::new(tlx_testkit::spec::load(tla, "INIT Init\nNEXT Next\nINVARIANT OkInv\nVIEW V\n"));
    let enc_err = EncModel::new(base_err, layout, Vec::new(), &settings);
    assert!(enc_err.can_pipeline_successors());
    let r_err = explore(&enc_err, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert!(matches!(r_err.outcome, Outcome::Error(_)), "expected VIEW error, got {:?}", r_err.outcome);
    assert_eq!(r_err.stats.distinct, 2);
    assert_eq!(r_err.stats.generated, 3);
}

#[test]
fn higher_order_interp_region_is_volatile_and_not_memoized() {
    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::{explore, Model, Options, Outcome};

    // Higher-order `CallOp(TLCSet, 9)` (and `CONSTANT SetReg <- TLCSet`) whose
    // application falls back to `ExprKind::Interp` carrying
    // `Deferred::OpRef(_, OpRef::Builtin(TlcSet) | OpRef::Const(_))`: must be
    // marked volatile (`stmt_volatile == true`, `!can_pipeline_successors()`,
    // `RegionInfo.pure == false`) and never memoized across transitions.
    let tla_direct = tlx_testkit::module(
        "HigherOrderVolatileDirect",
        r#"EXTENDS Integers, TLC
VARIABLE x
CallOp(Op(_, _), v) ==
  /\ [k \in {1, 2} |-> IF k = 1 THEN Op(1, v) ELSE "a"] = [k \in {1, 2} |-> IF k = 1 THEN TRUE ELSE "a"]
  /\ x' = x + 1
CallOpPred(Op(_, _), v) ==
  /\ x >= 0
  /\ [k \in {1, 2} |-> IF k = 1 THEN Op(1, v) ELSE "a"] = [k \in {1, 2} |-> IF k = 1 THEN TRUE ELSE "a"]
Init == /\ TLCSet(1, 0) /\ x = 0
Next ==
  /\ x < 2
  /\ IF x = 0 THEN CallOp(TLCSet, 9) ELSE TLCGet(1) = 9 /\ CallOp(TLCSet, 10)
Inv == (x = 0 => TLCGet(1) = 0) /\ (x = 1 => TLCGet(1) = 9) /\ (x = 2 => TLCGet(1) = 10)
Probe == CallOpPred(TLCSet, 9)
"#,
    );
    let tla_const = tlx_testkit::module(
        "HigherOrderVolatileConst",
        r#"EXTENDS Integers, TLC
CONSTANT SetReg(_, _)
VARIABLE x
CallOp(Op(_, _), v) ==
  /\ [k \in {1, 2} |-> IF k = 1 THEN Op(1, v) ELSE "a"] = [k \in {1, 2} |-> IF k = 1 THEN TRUE ELSE "a"]
  /\ x' = x + 1
CallOpPred(Op(_, _), v) ==
  /\ x >= 0
  /\ [k \in {1, 2} |-> IF k = 1 THEN Op(1, v) ELSE "a"] = [k \in {1, 2} |-> IF k = 1 THEN TRUE ELSE "a"]
Init == /\ TLCSet(1, 0) /\ x = 0
Next ==
  /\ x < 2
  /\ IF x = 0 THEN CallOp(SetReg, 9) ELSE TLCGet(1) = 9 /\ CallOp(SetReg, 10)
Inv == (x = 0 => TLCGet(1) = 0) /\ (x = 1 => TLCGet(1) = 9) /\ (x = 2 => TLCGet(1) = 10)
Probe == CallOpPred(SetReg, 9)
"#,
    );

    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 3 }]));
    let settings = Settings::from_lookup(|_| None).unwrap();
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };

    for (label, src, cfg) in [
        ("direct_builtin_oparg", tla_direct, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        ("const_builtin_oparg", tla_const, "CONSTANT SetReg <- TLCSet\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
    ] {
        fn visit_expr_deep(e: &tlx_compile::ir::Expr, f: &mut impl FnMut(&tlx_compile::ir::Expr)) {
            f(e);
            e.for_each_child(&mut |c| visit_expr_deep(c, f));
        }

        fn expr_has_interp_op(e: &tlx_compile::ir::Expr) -> (bool, bool) {
            let mut has_deferred_opref = false;
            let mut has_env_interp = false;
            visit_expr_deep(e, &mut |sub| {
                if let ExprKind::Interp { deferred, env, .. } = &*sub.kind {
                    has_deferred_opref |= deferred.iter().any(|d| matches!(d, tlx_compile::ir::Deferred::OpRef(..)));
                    has_env_interp |= !env.is_empty();
                }
            });
            (has_deferred_opref, has_env_interp)
        }

        let base = Arc::new(tlx_testkit::spec::load(&src, cfg));
        let mut lw = Lowerer::with_typing(&base.ip, Typing::new(layout.clone()));
        let mut any_volatile = false;
        let mut saw_interp_in_action = false;
        let mut actions = Vec::new();
        for a in base.actions() {
            let f = lw.lower_action(a).unwrap_or_else(|e| panic!("{label}: lower {}: {}", a.name, e.0));
            any_volatile |= lw.stmt_volatile(&f.body);
            f.body.for_each_expr_deep(&mut |top| {
                visit_expr_deep(top, &mut |e| {
                    if let ExprKind::Interp { deferred, env, .. } = &*e.kind {
                        if deferred.iter().any(|d| matches!(d, tlx_compile::ir::Deferred::OpRef(..))) || !env.is_empty() {
                            saw_interp_in_action = true;
                            assert!(lw.ir_volatile(e), "{label}: action Interp carrying OpRef/env must be volatile");
                        }
                    }
                });
            });
            actions.push(Some(f));
        }
        assert!(saw_interp_in_action, "{label}: action must exercise Interp carrying OpRef or env");
        assert!(any_volatile, "{label}: higher-order TLCSet action must be marked volatile");

        // Lower `Probe == CallOpPred(TLCSet/SetReg, 9)` directly so `Lowerer`
        // inlines `CallOpPred` and emits `ExprKind::Interp { deferred: [Deferred::OpRef(..)] }`.
        let (probe_body, _) = tlx_testkit::spec::operator_body(&base.ip, "Probe");
        let probe_pred = lw.lower_pred("Probe", probe_body);
        let (probe_has_opref, _) = expr_has_interp_op(&probe_pred.body);
        assert!(probe_has_opref, "{label}: Probe must emit Interp with Deferred::OpRef");
        assert!(lw.ir_volatile(&probe_pred.body), "{label}: Probe with Deferred::OpRef(TLCSet/SetReg) must be volatile");

        // Verify `NativePlan` refuses to mix volatile-beyond-output `TLCSet`
        // actions and `Probe` into host regions at all (`mixes_next`/`mixes_pred`
        // reject them via `stmt_volatile_beyond_output`/`ir_volatile`).
        let preds = [probe_pred];
        let verified = tlx_compile::verify::Program::new(&lw.typing, None, &actions, &preds, &[]).expect("valid IR");
        let mixed_cfg = tlx_compile::native_plan::Mixed { oracle: &lw, force: 0, loops: true };
        let plan = tlx_compile::native_plan::build_plan(&verified, None, Some(&mixed_cfg));
        assert!(
            plan.regions.is_empty() && !plan.native.mixed_invariants[0],
            "{label}: volatile-beyond-output higher-order TLCSet must not be mixed into host regions"
        );

        let enc = EncModel::new(base.clone(), layout.clone(), Vec::new(), &settings);
        assert!(!enc.can_pipeline_successors(), "{label}: volatile higher-order model must not pipeline successors");

        // Also check the interpreter and every compiled backend + paranoid.
        let irep = explore(base.as_ref(), &opts);
        assert_eq!(irep.outcome, Outcome::Ok, "{label}: interpreter failed: {:?}", irep.outcome);
        crate::support::assert_explore_all_backends_and_paranoid(&src, cfg, &layout, label);
    }

    // Output-only higher-order `PrintT` (and `CONSTANT Log <- PrintT`) IS allowed
    // into mixed-mode `Next` host regions (`mixes_next` permits output), so
    // `RegionTable` MUST create a host region and mark `r.info.pure == false`
    // (never memoizing the side-effecting `Interp` across states).
    let tla_print_direct = tlx_testkit::module(
        "HigherOrderPrintDirect",
        r#"EXTENDS Integers, TLC
VARIABLE x
CallLog(Op(_), v) ==
  /\ [k \in {1, 2} |-> IF k = 1 THEN Op(v) ELSE "a"] = [k \in {1, 2} |-> IF k = 1 THEN TRUE ELSE "a"]
  /\ x' = x + 1
Init == x = 0
Next == x < 2 /\ CallLog(PrintT, x)
"#,
    );
    let tla_print_const = tlx_testkit::module(
        "HigherOrderPrintConst",
        r#"EXTENDS Integers, TLC
CONSTANT Log(_)
VARIABLE x
CallLog(Op(_), v) ==
  /\ [k \in {1, 2} |-> IF k = 1 THEN Op(v) ELSE "a"] = [k \in {1, 2} |-> IF k = 1 THEN TRUE ELSE "a"]
  /\ x' = x + 1
Init == x = 0
Next == x < 2 /\ CallLog(Log, x)
"#,
    );
    for (label, src, cfg) in [
        ("print_direct_oparg", tla_print_direct, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"),
        ("print_const_oparg", tla_print_const, "CONSTANT Log <- PrintT\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"),
    ] {
        let base = Arc::new(tlx_testkit::spec::load(&src, cfg));
        let mut lw = Lowerer::with_typing(&base.ip, Typing::new(layout.clone()));
        let actions: Vec<_> = base
            .actions()
            .iter()
            .map(|a| Some(lw.lower_action(a).unwrap_or_else(|e| panic!("{label}: lower {}: {}", a.name, e.0))))
            .collect();
        let verified = tlx_compile::verify::Program::new(&lw.typing, None, &actions, &[], &[]).expect("valid IR");
        let mixed_cfg = tlx_compile::native_plan::Mixed { oracle: &lw, force: 0, loops: true };
        let plan = tlx_compile::native_plan::build_plan(&verified, None, Some(&mixed_cfg));
        let mut saw_impure_region = false;
        for r in plan.regions.regions() {
            let mut has_interp = false;
            fn walk(e: &tlx_compile::ir::Expr, hit: &mut bool) {
                if let ExprKind::Interp { deferred, env, .. } = &*e.kind {
                    if deferred.iter().any(|d| matches!(d, tlx_compile::ir::Deferred::OpRef(..))) || !env.is_empty() {
                        *hit = true;
                    }
                }
                e.for_each_child(&mut |c| walk(c, hit));
            }
            walk(&r.expr, &mut has_interp);
            if has_interp {
                saw_impure_region = true;
                assert!(!r.info.pure, "{label}: host region containing higher-order PrintT Interp must have pure = false");
            }
        }
        assert!(saw_impure_region, "{label}: RegionTable must contain a mixed host region for higher-order PrintT");
    }
}

#[test]
fn two_level_call_by_name_volatile_thunk_is_not_folded() {
    use tlx_compile::enc::EncModel;
    use tlx_compile::settings::Settings;
    use tlx_runtime::Model;

    // 2-level call-by-name forwarding (`Outer(a) == Inner(a)`,
    // `Inner(b) == b + 0`): `volatile_expr` must transitively walk `tenv` so
    // `RandomElement(1..1000)` is neither folded to `Const` nor marked pure.
    let tla = tlx_testkit::module(
        "TwoLevelVolatileThunk",
        r#"EXTENDS Naturals, TLC
VARIABLE x
Inner(b) == b + 0
Outer(a) == Inner(a)
Init == x = 0
Next == x' = Outer(RandomElement(1..1000))
"#,
    );
    let cfg = "INIT Init\nNEXT Next\n";
    let base = Arc::new(tlx_testkit::spec::load(&tla, cfg));
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1000 }]));
    let mut lw = Lowerer::with_typing(&base.ip, Typing::new(layout.clone()));
    let mut vals = Vec::new();
    let mut any_volatile = false;
    for a in base.actions() {
        let f = lw.lower_action(a).unwrap_or_else(|e| panic!("lower {}: {}", a.name, e.0));
        any_volatile |= lw.stmt_volatile(&f.body);
        assigned(&f.body, &mut vals);
    }
    assert!(!vals.is_empty());
    assert!(vals.iter().all(|v| !matches!(v, ExprKind::Const(_))), "2-level volatile thunk was constant-folded: {vals:?}");
    assert!(any_volatile, "2-level volatile thunk action must be marked volatile");

    let settings = Settings::from_lookup(|_| None).unwrap();
    let enc = EncModel::new(base, layout, Vec::new(), &settings);
    assert!(!enc.can_pipeline_successors());
}

#[test]
fn higher_order_op_param_and_counts_paths_preserve_tlc_string_order() {
    use tlx_compile::enc::EncModel;
    use tlx_runtime::{explore, Options, Outcome};

    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };

    // 1. Higher-order `BuildMap(MakeStr, S)` over non-`order_safe` `S`:
    //    `expr_makes_strings` must walk `LBind::Op(LOp::Ref(OpRef::Def(MakeStr)))`
    //    so `BuildMap` iterates `S` in TLC order (`{3}` before `{1, 2}`),
    //    preserving `-tlc` string creation order. Each run uses fresh uninterned
    //    integers so no prior run can seed the global interner.
    let ho_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let inner = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 3, witness: tlx_layout::SetWitness::Enumerated };
    let ho_layout =
        Arc::new(Layout::new(vec![Shape::Set { elem: Box::new(inner), max_card: 4, witness: tlx_layout::SetWitness::Enumerated }]));
    let make_ho = |b: u64| {
        tlx_testkit::module(
            "HigherOrderMakeStrOrder",
            &format!(
                r#"EXTENDS Integers, FiniteSets, TLC
VARIABLE S
MakeStr(x) == IF ToString({b} + Cardinality(x)) # "" THEN Cardinality(x) ELSE 0
BuildMap(Op(_), T) == {{Op(x) : x \in T}}
Init == S = {{{{1, 2}}, {{3}}}}
Next == S' = S
Inv ==
  /\ BuildMap(MakeStr, S) = {{1, 2}}
  /\ (CHOOSE s \in {{ToString({b} + 2), ToString({b} + 1)}} : TRUE) = ToString({b} + 1)
"#
            ),
        )
    };
    let mut seq_base: u64 = 82_100_000;
    let ho_ibase = Arc::new(tlx_testkit::spec::load(&make_ho(seq_base), ho_cfg));
    seq_base += 100;
    ho_ibase.ip.set_compatibility(true);
    assert_eq!(explore(ho_ibase.as_ref(), &opts).outcome, Outcome::Ok);
    for paranoid in [false, true] {
        for (backend, settings) in crate::support::backends(paranoid) {
            let base = Arc::new(tlx_testkit::spec::load(&make_ho(seq_base), ho_cfg));
            seq_base += 100;
            base.ip.set_compatibility(true);
            let em = EncModel::new(base, ho_layout.clone(), vec![], &settings);
            let got = explore(&em, &opts);
            assert_eq!(got.outcome, Outcome::Ok, "BuildMap(MakeStr, S) paranoid={paranoid} {backend}: {:?}", got.outcome);
        }
    }

    // 2. `counts_paths` with a branching string-creating conjunct followed by
    //    a string-creating continuation: `\A i \in 1..15 : (x = 0 \/ x = 1)`
    //    exceeds `STMT_BUDGET` (`2^15 > 20_000`) to force `count_branches = true`
    //    (emitting `Stmt::Repeat` for the pure conjunct, with only 1 runtime
    //    path when `x = 0`), while `counts_paths` must decline `BranchStr`
    //    (never emitting `repeat_n`'s `Stmt::ForEach(IntRange(1, path_count))`)
    //    across direct, higher-order `OpArg(Builtin(ToString))`, `CONSTANT`
    //    operator overrides, and cyclic recursive definitions so the
    //    continuation interns `{b} + 3` before the second branch interns `{b} + 2`.
    let cp_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }]));
    let cp_cases: [(&str, &str, fn(u64) -> String); 5] = [
        ("direct", "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", |b| {
            tlx_testkit::module(
                "CountsPathsStringOrderDirect",
                &format!(
                    r#"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
BranchStr == (ToString({b} + 1 + x) # "") \/ (ToString({b} + 2 + x) # "")
Next ==
  /\ x = 0
  /\ (\A i \in 1..15 : (x = 0 \/ x = 1))
  /\ BranchStr
  /\ (ToString({b} + 3) # "")
  /\ x' = 1
Inv == x = 1 => (CHOOSE s \in {{ToString({b} + 2), ToString({b} + 3)}} : TRUE) = ToString({b} + 3)
"#
                ),
            )
        }),
        ("higher_order_builtin_oparg", "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", |b| {
            tlx_testkit::module(
                "CountsPathsStringOrderHo",
                &format!(
                    r#"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Render(Op(_), v) == Op(v)
BranchStr == (Render(ToString, {b} + 1 + x) # "") \/ (Render(ToString, {b} + 2 + x) # "")
Next ==
  /\ x = 0
  /\ (\A i \in 1..15 : (x = 0 \/ x = 1))
  /\ BranchStr
  /\ (ToString({b} + 3) # "")
  /\ x' = 1
Inv == x = 1 => (CHOOSE s \in {{ToString({b} + 2), ToString({b} + 3)}} : TRUE) = ToString({b} + 3)
"#
                ),
            )
        }),
        ("higher_order_const_builtin", "CONSTANT Show <- ToString\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", |b| {
            tlx_testkit::module(
                "CountsPathsStringOrderConstBuiltin",
                &format!(
                    r#"EXTENDS Integers, TLC
CONSTANT Show(_)
VARIABLE x
Init == x = 0
Render(Op(_), v) == Op(v)
BranchStr == (Render(Show, {b} + 1 + x) # "") \/ (Render(Show, {b} + 2 + x) # "")
Next ==
  /\ x = 0
  /\ (\A i \in 1..15 : (x = 0 \/ x = 1))
  /\ BranchStr
  /\ (ToString({b} + 3) # "")
  /\ x' = 1
Inv == x = 1 => (CHOOSE s \in {{ToString({b} + 2), ToString({b} + 3)}} : TRUE) = ToString({b} + 3)
"#
                ),
            )
        }),
        ("higher_order_const_def", "CONSTANT Show <- MyToStr\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", |b| {
            tlx_testkit::module(
                "CountsPathsStringOrderConstDef",
                &format!(
                    r#"EXTENDS Integers, TLC
CONSTANT Show(_)
VARIABLE x
Init == x = 0
MyToStr(v) == ToString(v)
Render(Op(_), v) == Op(v)
BranchStr == (Render(Show, {b} + 1 + x) # "") \/ (Render(Show, {b} + 2 + x) # "")
Next ==
  /\ x = 0
  /\ (\A i \in 1..15 : (x = 0 \/ x = 1))
  /\ BranchStr
  /\ (ToString({b} + 3) # "")
  /\ x' = 1
Inv == x = 1 => (CHOOSE s \in {{ToString({b} + 2), ToString({b} + 3)}} : TRUE) = ToString({b} + 3)
"#
                ),
            )
        }),
        ("higher_order_recursive_cycle", "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n", |b| {
            tlx_testkit::module(
                "CountsPathsStringOrderRecCycle",
                &format!(
                    r#"EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Render(Op(_), v) == Op(v)
RECURSIVE RecBranch(_)
RecBranch(n) ==
  IF n > 0 THEN RecBranch(n - 1)
  ELSE (Render(ToString, {b} + 1 + x) # "") \/ (Render(ToString, {b} + 2 + x) # "")
BranchStr == RecBranch(0)
Next ==
  /\ x = 0
  /\ (\A i \in 1..15 : (x = 0 \/ x = 1))
  /\ BranchStr
  /\ (ToString({b} + 3) # "")
  /\ x' = 1
Inv == x = 1 => (CHOOSE s \in {{ToString({b} + 2), ToString({b} + 3)}} : TRUE) = ToString({b} + 3)
"#
                ),
            )
        }),
    ];

    for (label, cp_cfg, make_cp) in cp_cases {
        let cp_ibase = Arc::new(tlx_testkit::spec::load(&make_cp(seq_base), cp_cfg));
        seq_base += 100;
        {
            let mut lw = Lowerer::with_typing(&cp_ibase.ip, Typing::new(cp_layout.clone()));
            let (mut repeat_count, mut foreach_count, mut branches_count) = (0usize, 0usize, 0usize);
            fn count_stmts(s: &Stmt, rep: &mut usize, fe: &mut usize, br: &mut usize) {
                match s {
                    Stmt::Repeat { .. } => *rep += 1,
                    Stmt::ForEach { .. } => *fe += 1,
                    Stmt::Branches(_) => *br += 1,
                    _ => {}
                }
                s.for_each_sub_stmt(&mut |c| count_stmts(c, rep, fe, br));
            }
            for a in cp_ibase.actions() {
                let f = lw.lower_action(a).unwrap_or_else(|e| panic!("CountsPathsStringOrder({label}) lower: {}", e.0));
                count_stmts(&f.body, &mut repeat_count, &mut foreach_count, &mut branches_count);
            }
            assert_eq!(repeat_count, 1, "{label}: expected 1 Repeat for pure quantifier");
            assert_eq!(foreach_count, 0, "{label}: BranchStr must not be lowered via counts_paths repeat_n ForEach");
            assert!(branches_count >= 1, "{label}: BranchStr must stay Stmt::Branches so continuation runs per branch");
        }
        cp_ibase.ip.set_compatibility(true);
        let irep = explore(cp_ibase.as_ref(), &opts);
        assert_eq!(irep.outcome, Outcome::Ok, "CountsPathsStringOrder({label}) interp: {:?}", irep.outcome);
        for paranoid in [false, true] {
            for (backend, settings) in crate::support::backends(paranoid) {
                let base = Arc::new(tlx_testkit::spec::load(&make_cp(seq_base), cp_cfg));
                seq_base += 100;
                base.ip.set_compatibility(true);
                let em = EncModel::new(base, cp_layout.clone(), vec![], &settings);
                let got = explore(&em, &opts);
                assert_eq!(got.outcome, Outcome::Ok, "CountsPathsStringOrder({label}) paranoid={paranoid} {backend}: {:?}", got.outcome);
            }
        }
    }
}

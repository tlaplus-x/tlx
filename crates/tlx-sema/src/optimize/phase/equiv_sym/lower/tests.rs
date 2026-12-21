use std::collections::{BTreeMap, HashMap};
use std::panic::{catch_unwind, AssertUnwindSafe};

use tlx_front::ast::Span;
use tlx_front::cfg::{parse_cfg, Config};

use super::LowerCtx;
use crate::builtins::Builtin as B;
use crate::hir::*;
use crate::optimize::phase::equiv_sym::{collect_const_bindings, validate_typed_groups, GroupInfo, MovedKeys};
use crate::optimize::phase::sym_norm::SymNormalizer;
use crate::optimize::phase::sym_totality::{collect_const_info, Shape, TotalityChecker};
use crate::optimize::phase::SymGroup;
use crate::Program;

const TEST_TLA: &str = r#"
---- MODULE LowerScopeTest ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS A, B
VARIABLES x, f

Init ==
  /\ x \in A
  /\ f = [a \in A |-> [b \in B |-> 0]]

Next ==
  /\ x' \in A
  /\ f' = [f EXCEPT ![x][CHOOSE b \in B : TRUE] = @ + 1]
====
"#;

const TEST_CFG: &str = r#"
CONSTANTS
  A = {a1, a2}
  B = {b1, b2}
INIT Init
NEXT Next
"#;

fn load_fixture(mod_name: &str, tla: &str, cfg_src: &str) -> (Program, Config) {
    let dir = tlx_testkit::TempDir::with_spec(mod_name, tla, cfg_src);
    let tla_path = dir.join(format!("{mod_name}.tla"));
    let mut prog = Program::load(&tla_path, &[]).expect("load program");
    prog.resolve_all_root();
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    (prog, cfg)
}

fn def_expr(prog: &mut Program, name: &str) -> Expr {
    let Some(RootSymbol::Def(id)) = prog.lookup_root(name) else {
        panic!("missing def {name}");
    };
    Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, prog.defs[id.idx()].span)
}

fn setup_groups() -> (Vec<GroupInfo>, MovedKeys) {
    let sym_groups = vec![SymGroup::model(vec!["a1".into(), "a2".into()]), SymGroup::model(vec!["b1".into(), "b2".into()])];
    validate_typed_groups(&sym_groups).expect("valid groups")
}

fn span() -> Span {
    Span::default()
}

fn const_expr(prog: &Program, name: &str) -> Expr {
    let cid = prog
        .consts
        .iter()
        .position(|c| c.name.as_ref() == name)
        .map(|i| ConstId(i as u32))
        .unwrap_or_else(|| panic!("missing const {name}"));
    Expr::new(ExprKind::Const(cid), span())
}

fn assert_false_expr() -> Expr {
    Expr::new(
        ExprKind::Builtin {
            op: B::Assert,
            args: vec![Expr::new(ExprKind::Bool(false), span()), Expr::new(ExprKind::Str("fail".into()), span())],
        },
        span(),
    )
}

#[test]
fn scope_restores_on_midway_none_and_preserves_subsequent_debruijn() {
    let (mut prog, cfg) = load_fixture("LowerScopeTest", TEST_TLA, TEST_CFG);
    let (groups, all_keys) = setup_groups();
    let init_root = def_expr(&mut prog, "Init");
    let next_root = def_expr(&mut prog, "Next");
    let consts = collect_const_bindings(&prog, &cfg).expect("const bindings");
    let const_info = collect_const_info(&prog, &cfg);
    let mut norm = SymNormalizer::for_equiv_with_config(&prog, &cfg);
    let init = norm.normalize(&init_root).expect("norm init");
    let next = norm.normalize_with_current_state(&next_root).expect("norm next");
    let empty_folds = HashMap::new();
    let totality = TotalityChecker::with_const_info_and_rec_ops(
        &prog,
        &groups,
        &all_keys,
        const_info,
        &init,
        &next,
        Some(&empty_folds),
        norm.rec_ops.clone(),
    );
    let mut ctx = LowerCtx::new(&prog, &groups, &all_keys, &consts, &totality);

    let a_set = const_expr(&prog, "A");
    let b_set = const_expr(&prog, "B");
    let l0 = LocalId(10);
    let l1 = LocalId(11);
    let l0_expr = Expr::new(ExprKind::Local(l0), span());

    // 1. Failing `lower_witness_bounds` mid-loop after binding `l0 \in A` (marks group 0).
    let failing_bounds = vec![
        Bound { vars: BoundVars::Many(vec![l0]), set: a_set.clone() },
        Bound { vars: BoundVars::Many(vec![l1]), set: assert_false_expr() },
    ];
    assert!(ctx.lower_witness_bounds(&failing_bounds, false, None).is_none());
    assert_eq!(ctx.local_depth(), 0);
    assert_eq!(ctx.used_groups, 0);
    assert!(ctx.lookup_local_index(l0).is_none());
    assert!(matches!(ctx.infer_expr_shape(&l0_expr), Shape::Top));

    // 2. Failing `with_scope` after binding local, marking group 0, and applying positive fact.
    let res: Option<()> = ctx.with_scope(|scope| {
        scope.bind_sym_key(l0, 0);
        let eq_fact = Expr::new(ExprKind::Builtin { op: B::In, args: vec![l0_expr.clone(), a_set.clone()] }, span());
        scope.apply_positive_fact(&eq_fact);
        assert_eq!(scope.local_depth(), 1);
        assert_eq!(scope.used_groups, 1);
        assert!(!matches!(scope.infer_expr_shape(&l0_expr), Shape::Top));
        None
    });
    assert!(res.is_none());
    assert_eq!(ctx.local_depth(), 0);
    assert_eq!(ctx.used_groups, 0);
    assert!(ctx.lookup_local_index(l0).is_none());
    assert!(matches!(ctx.infer_expr_shape(&l0_expr), Shape::Top));

    // 3. Failing `lower_form` on conjunction with positive fact and `Assert` failure.
    let failing_conj = Expr::new(
        ExprKind::And(vec![
            Expr::new(ExprKind::Builtin { op: B::In, args: vec![Expr::new(ExprKind::Var(VarId(0)), span()), a_set.clone()] }, span()),
            assert_false_expr(),
        ]),
        span(),
    );
    assert!(ctx.lower_form(&failing_conj, false).is_none());
    assert_eq!(ctx.local_depth(), 0);
    assert_eq!(ctx.used_groups, 0);

    // 4. Failing `lower_empty_var_expr` after referencing group A and then hitting `Assert`.
    let failing_empty = Expr::new(ExprKind::Tuple(vec![a_set.clone(), assert_false_expr()]), span());
    assert!(ctx.lower_empty_var_expr(&failing_empty).is_none());
    assert_eq!(ctx.local_depth(), 0);
    assert_eq!(ctx.used_groups, 0);
    assert_eq!(ctx.var_lean_idx(VarId(0)), Some(0));

    // 5. Subsequent valid lowering on the same `LowerCtx` succeeds with exact De Bruijn index 0.
    let valid_quant = Expr::new(
        ExprKind::Quant {
            kind: QuantKind::Exists,
            bounds: vec![Bound { vars: BoundVars::Many(vec![l0]), set: b_set }],
            body: Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![l0_expr.clone(), l0_expr] }, span()),
        },
        span(),
    );
    let lowered = ctx.lower_form(&valid_quant, false).expect("valid quant lowers cleanly");
    assert!(lowered.contains("(Expr.localVar 0)"), "expected De Bruijn index 0, got: {lowered}");
    assert!(!lowered.contains("(Expr.localVar 1)"), "unexpected shifted De Bruijn index: {lowered}");
    assert_eq!(ctx.local_depth(), 0);
    assert_eq!(ctx.used_groups, 1 << 1);
}

#[test]
fn scope_restores_on_unwind() {
    let (mut prog, cfg) = load_fixture("LowerScopeTest", TEST_TLA, TEST_CFG);
    let (groups, all_keys) = setup_groups();
    let init_root = def_expr(&mut prog, "Init");
    let next_root = def_expr(&mut prog, "Next");
    let consts = collect_const_bindings(&prog, &cfg).expect("const bindings");
    let const_info = collect_const_info(&prog, &cfg);
    let mut norm = SymNormalizer::for_equiv_with_config(&prog, &cfg);
    let init = norm.normalize(&init_root).expect("norm init");
    let next = norm.normalize_with_current_state(&next_root).expect("norm next");
    let empty_folds = HashMap::new();
    let totality = TotalityChecker::with_const_info_and_rec_ops(
        &prog,
        &groups,
        &all_keys,
        const_info,
        &init,
        &next,
        Some(&empty_folds),
        norm.rec_ops.clone(),
    );
    let mut ctx = LowerCtx::new(&prog, &groups, &all_keys, &consts, &totality);

    let l0 = LocalId(20);
    let l0_expr = Expr::new(ExprKind::Local(l0), span());
    let a_set = const_expr(&prog, "A");

    let panicked = catch_unwind(AssertUnwindSafe(|| {
        let _ = ctx.with_scope::<()>(|scope| {
            scope.bind_sym_key(l0, 0);
            scope.enter_verified_quant();
            let fact = Expr::new(ExprKind::Builtin { op: B::In, args: vec![l0_expr.clone(), a_set.clone()] }, span());
            scope.apply_positive_fact(&fact);
            panic!("simulated panic mid-lowering");
        });
    }));
    assert!(panicked.is_err());
    assert_eq!(ctx.local_depth(), 0);
    assert_eq!(ctx.used_groups, 0);
    assert!(!ctx.in_verified_quant);
    assert!(ctx.lookup_local_index(l0).is_none());
    assert!(matches!(ctx.infer_expr_shape(&l0_expr), Shape::Top));

    let lowered = ctx.with_sym_key_local(l0, 0, |ctx| ctx.lower_expr(&l0_expr, false)).expect("subsequent lowering after unwind succeeds");
    assert_eq!(lowered, "(Expr.localVar 0)");
    assert_eq!(ctx.local_depth(), 0);
    assert_eq!(ctx.used_groups, 1);
}

#[test]
fn nested_scope_commits_used_groups_only_on_some() {
    let (mut prog, cfg) = load_fixture("LowerScopeTest", TEST_TLA, TEST_CFG);
    let (groups, all_keys) = setup_groups();
    let init_root = def_expr(&mut prog, "Init");
    let next_root = def_expr(&mut prog, "Next");
    let consts = collect_const_bindings(&prog, &cfg).expect("const bindings");
    let const_info = collect_const_info(&prog, &cfg);
    let mut norm = SymNormalizer::for_equiv_with_config(&prog, &cfg);
    let init = norm.normalize(&init_root).expect("norm init");
    let next = norm.normalize_with_current_state(&next_root).expect("norm next");
    let empty_folds = HashMap::new();
    let totality = TotalityChecker::with_const_info_and_rec_ops(
        &prog,
        &groups,
        &all_keys,
        const_info,
        &init,
        &next,
        Some(&empty_folds),
        norm.rec_ops.clone(),
    );
    let mut ctx = LowerCtx::new(&prog, &groups, &all_keys, &consts, &totality);

    let l0 = LocalId(30);
    let l1 = LocalId(31);
    let res = ctx.with_scope(|outer| {
        outer.bind_sym_key(l0, 0);
        assert_eq!(outer.used_groups, 1 << 0);

        let failed_inner: Option<()> = outer.with_scope(|inner| {
            inner.bind_sym_key(l1, 1);
            assert_eq!(inner.local_depth(), 2);
            assert_eq!(inner.used_groups, (1 << 0) | (1 << 1));
            None
        });
        assert!(failed_inner.is_none());
        assert_eq!(outer.local_depth(), 1);
        assert_eq!(outer.used_groups, 1 << 0);
        assert_eq!(outer.lookup_local_index(l0), Some(0));
        assert!(outer.lookup_local_index(l1).is_none());

        let ok_inner = outer.with_scope(|inner| {
            inner.bind_sym_key(l1, 1);
            assert_eq!(inner.lookup_local_index(l1), Some(0));
            assert_eq!(inner.lookup_local_index(l0), Some(1));
            Some(())
        });
        assert!(ok_inner.is_some());
        assert_eq!(outer.local_depth(), 1);
        assert_eq!(outer.used_groups, (1 << 0) | (1 << 1));
        Some(())
    });
    assert!(res.is_some());
    assert_eq!(ctx.local_depth(), 0);
    assert_eq!(ctx.used_groups, (1 << 0) | (1 << 1));
}

#[test]
fn syntactic_perturbation_comprehensions_except_and_eq() {
    let tla = r#"
---- MODULE EquivPerturb ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS A
VARIABLES x, f2, f3, s2, s3

Init ==
  /\ x \in A
  /\ f2 = [a \in A, b \in A |-> IF a = b THEN 1 ELSE 0]
  /\ f3 = [a \in A, b \in A, c \in A |-> IF c = a THEN 1 ELSE 0]
  /\ s2 = {<<a, b>> : a \in A, b \in A}
  /\ s3 = {<<a, b, c>> : a \in A, b \in A, c \in A}

Next ==
  /\ \E a \in A, b \in A :
       /\ x' = a
       /\ f2' = [f2 EXCEPT ![<<a, b>>] = IF @ = 0 THEN 1 ELSE 0]
       /\ f3' = [f3 EXCEPT ![<<a, b, x>>] = IF @ = 0 THEN 1 ELSE 0]
       /\ s2' = {p \in s2 : p[1] = a}
       /\ s3' = s3

NestedExceptA == [f2 EXCEPT ![<<x, x>>] = @ + 1]
NestedMapInit == [a \in A |-> [b \in A |-> 0]]
NestedExceptFlat == [NestedMapInit EXCEPT ![x][x] = @ + 1]
NestedExceptExplicit == [NestedMapInit EXCEPT ![x] = [@ EXCEPT ![x] = @ + 1]]
EqForward == \E a \in A, b \in A : a = b
EqSwapped == \E a \in A, b \in A : b = a
====
"#;
    let cfg_src = r#"
CONSTANTS
  A = {a1, a2}
INIT Init
NEXT Next
"#;
    let (mut prog, cfg) = load_fixture("EquivPerturb", tla, cfg_src);
    let sym_groups = vec![SymGroup::model(vec!["a1".into(), "a2".into()])];
    let (groups, all_keys) = validate_typed_groups(&sym_groups).expect("valid groups");
    let init_root = def_expr(&mut prog, "Init");
    let next_root = def_expr(&mut prog, "Next");
    let flat_root = def_expr(&mut prog, "NestedExceptFlat");
    let expl_root = def_expr(&mut prog, "NestedExceptExplicit");
    let eq_fwd_root = def_expr(&mut prog, "EqForward");
    let eq_swp_root = def_expr(&mut prog, "EqSwapped");
    let consts: BTreeMap<_, _> = collect_const_bindings(&prog, &cfg).expect("const bindings");
    let const_info = collect_const_info(&prog, &cfg);
    let mut norm = SymNormalizer::for_equiv_with_config(&prog, &cfg);
    let init = norm.normalize(&init_root).expect("norm init");
    let next = norm.normalize_with_current_state(&next_root).expect("norm next");
    let empty_folds = HashMap::new();
    let totality = TotalityChecker::with_const_info_and_rec_ops(
        &prog,
        &groups,
        &all_keys,
        const_info,
        &init,
        &next,
        Some(&empty_folds),
        norm.rec_ops.clone(),
    );
    let mut ctx = LowerCtx::new(&prog, &groups, &all_keys, &consts, &totality);

    let init_lean = ctx.lower_form(&init, false).expect("2- and 3-binder Init lowers");
    assert!(init_lean.contains("Expr.fnConstruct"));
    assert!(init_lean.contains("Expr.setMap"));
    assert_eq!(ctx.local_depth(), 0);

    let next_lean = ctx.lower_form(&next, true).expect("Next with EXCEPT and SetFilter lowers");
    assert!(next_lean.contains("Expr.except"));
    assert!(next_lean.contains("Expr.setFilter"));
    assert_eq!(ctx.local_depth(), 0);

    let flat_e = norm.normalize(&flat_root).expect("norm flat");
    let expl_e = norm.normalize(&expl_root).expect("norm explicit");
    let flat_lean = ctx.lower_expr(&flat_e, false).expect("flat nested EXCEPT lowers");
    let expl_lean = ctx.lower_expr(&expl_e, false).expect("explicit nested EXCEPT lowers");
    let inner_at_update = "(Expr.except (Expr.localVar 1) (Expr.localVar 0) (Expr.atomOp 0 [(Expr.localVar 0), (Expr.atom 0)]))";
    assert!(flat_lean.contains(inner_at_update), "flat nested EXCEPT should bind inner @ at De Bruijn 0: {flat_lean}");
    assert!(expl_lean.contains(inner_at_update), "explicit nested EXCEPT should bind inner @ at De Bruijn 0: {expl_lean}");
    assert_eq!(ctx.local_depth(), 0);

    let eq_fwd = norm.normalize(&eq_fwd_root).expect("norm eq_fwd");
    let eq_swp = norm.normalize(&eq_swp_root).expect("norm eq_swp");
    let fwd_lean = ctx.lower_form(&eq_fwd, false).expect("eq_fwd lowers");
    let swp_lean = ctx.lower_form(&eq_swp, false).expect("eq_swp lowers");
    assert!(fwd_lean.contains("(Form.eq (Expr.localVar 1) (Expr.localVar 0))"));
    assert!(swp_lean.contains("(Form.eq (Expr.localVar 0) (Expr.localVar 1))"));
    assert_eq!(ctx.local_depth(), 0);
}

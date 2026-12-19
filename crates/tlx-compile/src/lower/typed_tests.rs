use super::*;

fn t(id: u32) -> Expr {
    Expr::new(Ty::Int, ExprKind::Temp(id))
}

fn conv_t(id: u32) -> Expr {
    Expr::new(Ty::Int, ExprKind::Convert(Expr::new(Ty::Enc(0), ExprKind::Temp(id))))
}

fn cmp(op: CmpOp, x: Expr, y: Expr) -> Expr {
    Expr::new(Ty::Bool, ExprKind::IntCmp(op, x, y))
}

#[test]
fn clamp_floor_else_and_then_forms_including_reversed_and_inclusive() {
    // Else-branch clamps (`IF c THEN a ELSE t`):
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, t(0), int_lit(0)), &t(0), false), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, t(0), int_lit(-1)), &t(0), false), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, t(0), int_lit(0)), &t(0), false), Some(1));
    assert_eq!(clamp_floor(&cmp(CmpOp::Gt, int_lit(0), t(0)), &t(0), false), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, int_lit(-1), t(0)), &t(0), false), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, int_lit(0), t(0)), &t(0), false), Some(1));

    // Then-branch clamps (`IF c THEN t ELSE b`):
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, t(0), int_lit(0)), &t(0), true), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Gt, t(0), int_lit(-1)), &t(0), true), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Gt, t(0), int_lit(0)), &t(0), true), Some(1));
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, int_lit(0), t(0)), &t(0), true), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, int_lit(-1), t(0)), &t(0), true), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, int_lit(0), t(0)), &t(0), true), Some(1));

    // Encoded integer temps decoded via `Convert(Temp(t))`:
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, conv_t(2), int_lit(0)), &conv_t(2), false), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, conv_t(2), int_lit(0)), &conv_t(2), true), Some(0));
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, int_lit(0), conv_t(2)), &conv_t(2), true), Some(0));
}

#[test]
fn clamp_floor_rejects_mismatched_temp_and_wrong_direction() {
    // Negative control: guard tests a different temp `t(1)` than branch `t(0)`.
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, t(1), int_lit(0)), &t(0), false), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, int_lit(0), t(1)), &t(0), false), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, t(1), int_lit(0)), &t(0), true), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, conv_t(1), int_lit(0)), &conv_t(0), false), None);

    // Wrong comparison direction provides an upper bound, not a lower bound.
    assert_eq!(clamp_floor(&cmp(CmpOp::Gt, t(0), int_lit(0)), &t(0), false), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, t(0), int_lit(0)), &t(0), false), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, int_lit(0), t(0)), &t(0), false), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, int_lit(0), t(0)), &t(0), false), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, t(0), int_lit(0)), &t(0), true), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, t(0), int_lit(0)), &t(0), true), None);
}

#[test]
fn clamp_floor_checked_i64_boundaries() {
    // Exclusive comparisons at i64::MAX stay exact without arithmetic.
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, t(0), int_lit(i64::MAX)), &t(0), false), Some(i64::MAX));
    assert_eq!(clamp_floor(&cmp(CmpOp::Gt, int_lit(i64::MAX), t(0)), &t(0), false), Some(i64::MAX));
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, t(0), int_lit(i64::MAX)), &t(0), true), Some(i64::MAX));
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, int_lit(i64::MAX), t(0)), &t(0), true), Some(i64::MAX));

    // Inclusive comparisons at i64::MAX must return None via checked_add(1) instead of overflowing.
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, t(0), int_lit(i64::MAX)), &t(0), false), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Ge, int_lit(i64::MAX), t(0)), &t(0), false), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Gt, t(0), int_lit(i64::MAX)), &t(0), true), None);
    assert_eq!(clamp_floor(&cmp(CmpOp::Lt, int_lit(i64::MAX), t(0)), &t(0), true), None);

    // Inclusive comparisons at i64::MIN increment cleanly.
    assert_eq!(clamp_floor(&cmp(CmpOp::Le, t(0), int_lit(i64::MIN)), &t(0), false), Some(i64::MIN + 1));
    assert_eq!(clamp_floor(&cmp(CmpOp::Gt, t(0), int_lit(i64::MIN)), &t(0), true), Some(i64::MIN + 1));
}

#[test]
fn const_bool_of_preserves_short_circuit_and_rejects_fallible_wrappers() {
    let fallible = Expr::new(Ty::Bool, ExprKind::Fail("boom".into()));
    assert_eq!(const_bool_of(&bool_lit(true)), Some(true));
    assert_eq!(const_bool_of(&bool_lit(false)), Some(false));
    assert_eq!(const_bool_of(&not(bool_lit(true))), Some(false));
    assert_eq!(const_bool_of(&not(bool_lit(false))), Some(true));
    assert_eq!(const_bool_of(&to_bool(val_lit(Value::TRUE))), Some(true));
    assert_eq!(const_bool_of(&and(vec![bool_lit(true), bool_lit(false), fallible.clone()])), Some(false));
    assert_eq!(const_bool_of(&and(vec![fallible.clone(), bool_lit(false)])), None);
    assert_eq!(const_bool_of(&or(vec![bool_lit(false), bool_lit(true), fallible.clone()])), Some(true));
    assert_eq!(const_bool_of(&or(vec![fallible.clone(), bool_lit(true)])), None);
    let let_wrapped = Expr::new(Ty::Bool, ExprKind::Let { temp: 0, value: fallible, body: bool_lit(true) });
    assert_eq!(const_bool_of(&let_wrapped), None);
}

#[test]
fn constant_and_dynamic_fold_with_recursive_closure_lower_cleanly_within_budget() {
    use tlx_layout::{Layout, Shape};
    use tlx_testkit::spec;

    fn count_expr_kinds(s: &Stmt) -> (usize, usize, bool) {
        fn walk(e: &Expr, ifs: &mut usize, interps: &mut usize, has_unwind_fail: &mut bool) {
            match &*e.kind {
                ExprKind::If(..) => *ifs += 1,
                ExprKind::Interp { .. } => *interps += 1,
                ExprKind::Fail(m) if m.contains("unwind") => *has_unwind_fail = true,
                _ => {}
            }
            e.for_each_child(&mut |c| walk(c, ifs, interps, has_unwind_fail));
        }
        let (mut ifs, mut interps, mut has_unwind_fail) = (0, 0, false);
        s.for_each_expr_deep(&mut |e| walk(e, &mut ifs, &mut interps, &mut has_unwind_fail));
        (ifs, interps, has_unwind_fail)
    }

    let const_spec = r#"---- MODULE ConstFoldUnit ----
EXTENDS Naturals, FiniteSets
VARIABLE x
RECURSIVE Fold(_, _, _)
Fold(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN Fold(Op, Op(v, w), T)
Closure(R) ==
    LET tc[n \in Nat] ==
        IF n = 0 THEN R
        ELSE LET prev == tc[n - 1]
             IN prev \cup {<<a[1], b[2]>> : a \in prev, b \in R}
    IN tc[3]
Step(acc, e) == Closure(acc \cup {<<e, e>>})
Init == x = {}
Next == x' = Fold(Step, {<<1, 2>>}, {1, 2, 3})
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let m = spec::load(const_spec, cfg);
    let pair = Shape::Tuple(vec![Shape::Int { lo: 1, hi: 3 }, Shape::Int { lo: 1, hi: 3 }].into());
    let set_pairs = Shape::Set { elem: Box::new(pair), max_card: 16, witness: tlx_layout::SetWitness::Enumerated };
    let mut lw = Lowerer::with_typing(&m.ip, Typing::new(Arc::new(Layout::new(vec![set_pairs.clone()]))));
    let act = m.actions().iter().find(|a| &*a.name == "Next").expect("Next");
    let lowered = lw.lower_action(act).expect("constant FoldLower must lower");
    let (ifs, interps, has_unwind_fail) = count_expr_kinds(&lowered.body);
    assert!(!has_unwind_fail, "unwind placeholder leaked into IR");
    assert_eq!(ifs, 0, "constant FoldLower must prune dead branches completely, temps={}", lowered.temps.len());
    assert_eq!(interps, 0, "constant FoldLower must fold without interpreter fallback");
    assert!(lowered.temps.len() <= 8, "unexpected temp bloat: {}", lowered.temps.len());

    let dyn_spec = r#"---- MODULE DynFoldUnit ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
RECURSIVE Fold(_, _, _)
Fold(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN LET T == S \ {w}
            IN Fold(Op, Op(v, w), T)
Closure(R) ==
    LET tc[n \in Nat] ==
        IF n = 0 THEN R
        ELSE LET prev == tc[n - 1]
             IN prev \cup {<<a[1], b[2]>> : a \in prev, b \in R}
    IN tc[3]
Step(acc, e) == IF e = 2 THEN 1 \div 0 ELSE Closure(Closure(acc \cup {<<e, e>>}))
Init == x = {} /\ y = {1, 2, 3}
Next == x' = Fold(Step, {<<1, 2>>}, y) /\ y' = y
====
"#;
    let md = spec::load(dyn_spec, cfg);
    let set_ints = Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 3 }), max_card: 8, witness: tlx_layout::SetWitness::Enumerated };
    let mut lwd = Lowerer::with_typing(&md.ip, Typing::new(Arc::new(Layout::new(vec![set_pairs, set_ints]))));
    let dact = md.actions().iter().find(|a| &*a.name == "Next").expect("Next");
    let dlowered = lwd.lower_action(dact).expect("dynamic DoubleClosure FoldLower must lower cleanly");
    let (_, dinterps, dunwind_fail) = count_expr_kinds(&dlowered.body);
    let mut dumped = String::new();
    crate::ir_fmt::stmt(&dlowered.body, 0, &mut dumped);
    assert!(!dunwind_fail, "unwind placeholder leaked into dynamic FoldLower IR");
    assert!(
        dinterps >= 1,
        "expected clean ExprKind::Interp fallback on fallible dynamic double-closure fold (expr_work={}, temps={}):\n{dumped}",
        lwd.expr_work,
        dlowered.temps.len()
    );
    assert!(dlowered.temps.len() <= 16, "frame restore must discard partial temps on unwind, got {}", dlowered.temps.len());
}

#[test]
fn closed_const_handles_shared_and_nested_let_diamonds_linearly() {
    use tlx_layout::{Layout, Shape};
    use tlx_testkit::spec;

    // 1. Single 16-level 4-way LET diamond (4^15 = 10^9 paths without memoization).
    let mut flat_defs = String::from("    LET A0 == TRUE\n");
    for i in 1..=15 {
        let p = format!("A{}", i - 1);
        flat_defs.push_str(&format!("        A{i} == ({p} /\\ {p} /\\ {p} /\\ {p})\n"));
    }
    flat_defs.push_str("    IN A15\n");
    let flat_spec =
        format!("---- MODULE SharedLetDiamond ----\nVARIABLE x\nInit == x = TRUE\nNext == x' = x\nInv == x = (\n{flat_defs})\n====\n");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let m = spec::load(&flat_spec, cfg);
    let mut lw = Lowerer::with_typing(&m.ip, Typing::new(Arc::new(Layout::new(vec![Shape::Bool]))));
    let inv = lw.lower_pred("Inv", &m.invariant_exprs()[0]);
    let mut dumped = String::new();
    crate::ir_fmt::expr(&inv.body, 0, &mut dumped);
    assert!(
        matches!(
            &*inv.body.kind,
            ExprKind::Eq(_, rhs) if matches!(&*rhs.kind, ExprKind::Const(Value::Bool(true)) | ExprKind::ConstWords(_))
        ),
        "expected shared LET diamond to constant-fold cleanly without blowup (expr_work={}):\n{dumped}",
        lw.expr_work
    );
    assert!(lw.expr_work < 64, "shared LET diamond burned unexpected expr_work={}", lw.expr_work);

    // 2. Nested-LET diamond where each level opens a fresh H::Let inside its body
    //    (proves CONST_PROBE_BUDGET bounds probe work even across fresh H::Let scopes).
    let mut nested_defs = String::from("    LET A0 == TRUE\n");
    for i in 1..=15 {
        let p = format!("A{}", i - 1);
        nested_defs.push_str(&format!("        A{i} == LET B{i} == {p} IN (B{i} /\\ B{i} /\\ B{i} /\\ B{i})\n"));
    }
    nested_defs.push_str("    IN A15\n");
    let nested_spec =
        format!("---- MODULE NestedLetDiamond ----\nVARIABLE x\nInit == x = TRUE\nNext == x' = x\nInv == x = (\n{nested_defs})\n====\n");
    let mn = spec::load(&nested_spec, cfg);
    let mut lwn = Lowerer::with_typing(&mn.ip, Typing::new(Arc::new(Layout::new(vec![Shape::Bool]))));
    let _inv_n = lwn.lower_pred("Inv", &mn.invariant_exprs()[0]);
    assert!(lwn.expr_work <= EXPR_WORK_BUDGET, "nested LET diamond must stay within budget");
}

#[test]
fn regions_post_declines_widening_without_setting_expr_unwind() {
    use tlx_layout::{Layout, Shape};
    use tlx_testkit::spec;

    let src = "---- MODULE RegionsPostRefusal ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0\n====\n";
    let m = spec::load(src, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let mut lw = Lowerer::with_typing(&m.ip, Typing::new(Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1 }]))));
    let span = m.invariant_exprs()[0].span;
    let l0 = LocalId(0);
    // Construct a shadowed self-referential Thunk (`l0 -> Thunk(l0, inner)`)
    // that `try_interp` declines, and a foldable IR node `x` containing an
    // inner `Interp`. `regions_post` must return `x` intact with
    // `expr_unwind == false`.
    let inner_env = LEnv::new(Env::default()).bind(l0, LBind::Ir(int_lit(1)));
    let l0_expr = hir::Expr::new(H::Local(l0), span);
    let shadowed_env = LEnv::new(Env::default()).bind(l0, LBind::Thunk(l0_expr.clone(), inner_env));
    let wrapped_e = hir::Expr::new(H::Builtin { op: B::Neg, args: vec![l0_expr.clone()] }, span);
    let inner_interp = Expr::new(Ty::Val, ExprKind::Interp { expr: l0_expr, binds: vec![], deferred: vec![], env: Env::default() });
    let x = Expr::new(Ty::Val, ExprKind::ValOp { op: B::Neg, args: vec![inner_interp] });
    let out = lw.regions_post(&wrapped_e, &shadowed_env, x);
    assert!(!lw.expr_unwind, "optional regions_post refusal must never set expr_unwind");
    assert!(matches!(&*out.kind, ExprKind::ValOp { op: B::Neg, .. }), "regions_post must preserve existing usable IR `x`");
}

#[test]
fn live_action_angle_checks_subscript_first_while_trans_pred_and_box_keep_action_first() {
    use tlx_layout::{Layout, Shape};
    use tlx_testkit::spec;

    let src = "---- MODULE AngleOrderIr ----\n\
        EXTENDS Sequences\n\
        VARIABLE b\n\
        Init == b \\in {TRUE, FALSE}\n\
        Next == b' = FALSE\n\
        Angle == <<CASE b -> FALSE>>_b\n\
        AngleBrokenSub == <<FALSE>>_(Head(<<>>))\n\
        Box == [CASE b -> FALSE]_b\n\
        ====\n";
    let m = spec::load(src, "INIT Init\nNEXT Next\nACTION_CONSTRAINT Angle\n");
    let def_expr = |name: &str| {
        let def = m.ip.prog.defs.iter().find(|d| d.name.as_ref() == name).unwrap();
        let hir::DefKind::Op(expr) = &def.kind else { panic!("not an op") };
        expr.clone()
    };
    let angle = def_expr("Angle");
    let angle_broken = def_expr("AngleBrokenSub");
    let boxed = def_expr("Box");
    let mut lw = Lowerer::with_typing(&m.ip, Typing::new(Arc::new(Layout::new(vec![Shape::Bool]))));

    // Liveness `<<A>>_v` (`LNAction.eval`): `!(v' = v)` first, `A` second.
    // Homogeneous `Shape::Bool` subscript is statically proven total (`sub_total == true`).
    let (live_angle, sub_total) = lw.lower_live_action_in("live_angle", &angle, &Env::default());
    assert!(sub_total, "homogeneous Bool variable subscript must be proven total");
    let ExprKind::And(parts) = &*live_angle.body.kind else {
        panic!("expected And for live_angle, got {:?}", live_angle.body.kind);
    };
    assert_eq!(parts.len(), 2);
    assert!(matches!(&*parts[0].kind, ExprKind::Not(_)), "live_angle must test !(v' = v) first: {:?}", parts);
    assert!(matches!(&*parts[1].kind, ExprKind::If(..)), "live_angle must test CASE action second: {:?}", parts);

    // Fallible subscript and `Shape::Dyn` variable subscript must NOT be marked total.
    let (_, broken_total) = lw.lower_live_action_in("live_angle_broken", &angle_broken, &Env::default());
    assert!(!broken_total, "fallible Head(<<>>) subscript must not be marked total");
    let mut lw_dyn = Lowerer::with_typing(&m.ip, Typing::new(Arc::new(Layout::new(vec![Shape::Dyn]))));
    let (_, dyn_total) = lw_dyn.lower_live_action_in("live_angle_dyn", &angle, &Env::default());
    assert!(!dyn_total, "Shape::Dyn variable subscript must not be marked total");

    // Regular transition predicate `<<A>>_v` (`Tool.evalApplImpl`): `A` first, `!(v' = v)` second.
    let trans_angle = lw.lower_trans_pred("trans_angle", &angle);
    let ExprKind::And(parts) = &*trans_angle.body.kind else {
        panic!("expected And for trans_angle, got {:?}", trans_angle.body.kind);
    };
    assert_eq!(parts.len(), 2);
    assert!(matches!(&*parts[0].kind, ExprKind::If(..)), "trans_angle must test CASE action first: {:?}", parts);
    assert!(matches!(&*parts[1].kind, ExprKind::Not(_)), "trans_angle must test !(v' = v) second: {:?}", parts);

    // `[A]_v` keeps `A` first in both liveness and transition-predicate lowering.
    let (live_box, box_sub_total) = lw.lower_live_action_in("live_box", &boxed, &Env::default());
    assert!(!box_sub_total);
    for pred in [live_box, lw.lower_trans_pred("trans_box", &boxed)] {
        let ExprKind::Or(parts) = &*pred.body.kind else {
            panic!("expected Or for {}, got {:?}", pred.name, pred.body.kind);
        };
        assert_eq!(parts.len(), 2);
        assert!(matches!(&*parts[0].kind, ExprKind::If(..)), "{} must test CASE action first: {:?}", pred.name, parts);
    }
}

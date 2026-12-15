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

//! `Init` lowering for partial equivariant symmetry certificates.
//!
//! Consumes the per-occurrence [`InitEvalPlan`] computed once by `TotalityChecker`
//! (mirroring `tlx-eval/src/enumerate.rs:465`): enumerative action nodes lower
//! directly for `evalActionP`, while subtrees marked [`InitEvalPlan::Predicate`]
//! lower via short-circuiting `evalFormP` wrapped in `Form.ofExpr (Expr.ofForm _)`.

use super::super::ir::{FormId, RuleExpr, RuleForm};
use super::LowerCtx;
use crate::hir::*;
use crate::optimize::phase::sym_totality::InitEvalPlan;

impl<'a> LowerCtx<'a> {
    pub(in crate::optimize::phase) fn lower_init_form_ir(&mut self, e: &Expr) -> Option<FormId> {
        let Some(plan) = self.init_eval_plan.take() else {
            return self.lower_form_ir(e, false);
        };
        self.with_used_groups_rollback(|ctx| ctx.lower_init_form_rec(e, &plan))
    }

    pub(super) fn lower_init_form_rec(&mut self, e: &Expr, plan: &InitEvalPlan) -> Option<FormId> {
        self.bump()?;
        match (plan, &*e.kind) {
            (InitEvalPlan::Predicate, _) => {
                let pred = self.lower_form_rec(e, false, false, false)?;
                let of_form = self.expr(RuleExpr::OfForm(pred))?;
                self.form(RuleForm::OfExpr(of_form))
            }
            (InitEvalPlan::ActionLeaf, _) => self.lower_form_rec(e, false, false, false),
            (InitEvalPlan::And(sub_plans), ExprKind::And(es)) if sub_plans.len() == es.len() => {
                if es.is_empty() {
                    return self.form(RuleForm::Truth(true));
                }
                self.with_scope(|scope| {
                    let mut acc = scope.lower_init_form_rec(&es[0], &sub_plans[0])?;
                    scope.apply_positive_fact_at(&es[0], false);
                    for (item, item_plan) in es[1..].iter().zip(&sub_plans[1..]) {
                        let rhs = scope.lower_init_form_rec(item, item_plan)?;
                        acc = scope.form(RuleForm::Conj(acc, rhs))?;
                        scope.apply_positive_fact_at(item, false);
                    }
                    Some(acc)
                })
            }
            (InitEvalPlan::Or(sub_plans), ExprKind::Or(es)) if sub_plans.len() == es.len() => {
                if es.is_empty() {
                    return self.form(RuleForm::Truth(false));
                }
                self.with_scope(|scope| {
                    let mut acc: Option<FormId> = None;
                    for (item, item_plan) in es.iter().zip(sub_plans) {
                        scope.reset_check_env_to_entry();
                        let rhs = scope.lower_init_form_rec(item, item_plan)?;
                        acc = Some(match acc {
                            None => rhs,
                            Some(prev) => scope.form(RuleForm::Disj(prev, rhs))?,
                        });
                    }
                    acc
                })
            }
            (InitEvalPlan::Exists(body_plan), ExprKind::Quant { kind: QuantKind::Exists, bounds, body }) => {
                self.lower_quant_with_eager_bounds(QuantKind::Exists, bounds, body, false, false, true, Some(body_plan))
            }
            (InitEvalPlan::If { then: tp, els: ep }, ExprKind::If { cond, then, els }) => {
                let c = self.lower_form_rec(cond, false, false, false)?;
                self.with_scope(|scope| {
                    scope.apply_positive_fact_at(cond, false);
                    let t = scope.lower_init_form_rec(then, tp)?;
                    scope.reset_check_env_to_entry();
                    scope.apply_negative_fact_at(cond, false);
                    let f = scope.lower_init_form_rec(els, ep)?;
                    scope.form(RuleForm::Ite(c, t, f))
                })
            }
            (InitEvalPlan::Case { arms: arm_plans, other: op }, ExprKind::Case { arms, other: Some(other) })
                if arm_plans.len() == arms.len() =>
            {
                self.with_scope(|scope| {
                    let mut lowered = Vec::with_capacity(arms.len());
                    for ((g, b), arm_plan) in arms.iter().zip(arm_plans) {
                        let lg = scope.lower_form_rec(g, false, false, false)?;
                        let arm_saved = scope.snapshot_check_env();
                        scope.apply_positive_fact_at(g, false);
                        let lb = scope.lower_init_form_rec(b, arm_plan)?;
                        scope.replace_check_env(arm_saved);
                        lowered.push((lg, lb));
                        scope.apply_negative_fact_at(g, false);
                    }
                    let mut acc = scope.lower_init_form_rec(other, op)?;
                    for (lg, lb) in lowered.into_iter().rev() {
                        acc = scope.form(RuleForm::Ite(lg, lb, acc))?;
                    }
                    Some(acc)
                })
            }
            _ => None,
        }
    }
}

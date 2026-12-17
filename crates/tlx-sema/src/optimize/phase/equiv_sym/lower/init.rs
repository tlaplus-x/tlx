//! `Init` lowering for partial equivariant symmetry certificates.
//!
//! Consumes the per-occurrence [`InitEvalPlan`] computed once by `TotalityChecker`
//! (mirroring `tlx-eval/src/enumerate.rs:465`): enumerative action nodes lower
//! directly for `evalActionP`, while subtrees marked [`InitEvalPlan::Predicate`]
//! lower via short-circuiting `evalFormP` wrapped in `Form.ofExpr (Expr.ofForm _)`.

use super::LowerCtx;
use crate::hir::*;
use crate::optimize::phase::sym_totality::InitEvalPlan;

impl<'a> LowerCtx<'a> {
    pub(in crate::optimize::phase) fn lower_init_form(&mut self, e: &Expr) -> Option<String> {
        let Some(plan) = self.init_eval_plan.take() else {
            return self.lower_form(e, false);
        };
        let out = self.lower_init_form_rec(e, &plan)?;
        self.commit_bytes(out)
    }

    pub(super) fn lower_init_form_rec(&mut self, e: &Expr, plan: &InitEvalPlan) -> Option<String> {
        self.bump()?;
        match (plan, &*e.kind) {
            (InitEvalPlan::Predicate, _) => {
                let pred = self.lower_form_rec(e, false, false, false)?;
                self.charge(format!("(Form.ofExpr (Expr.ofForm {pred}))"))
            }
            (InitEvalPlan::ActionLeaf, _) => self.lower_form_rec(e, false, false, false),
            (InitEvalPlan::And(sub_plans), ExprKind::And(es)) if sub_plans.len() == es.len() => {
                if es.is_empty() {
                    return Some("(Form.truth true)".to_string());
                }
                let saved = self.check_env.clone();
                let mut acc = self.lower_init_form_rec(&es[0], &sub_plans[0]);
                if acc.is_some() {
                    self.totality.apply_positive_fact(&es[0], false, &mut self.check_env);
                    for (item, item_plan) in es[1..].iter().zip(&sub_plans[1..]) {
                        match self.lower_init_form_rec(item, item_plan) {
                            Some(rhs) => {
                                acc = self.charge(format!("(Form.conj {} {rhs})", acc.unwrap()));
                                if acc.is_none() {
                                    break;
                                }
                                self.totality.apply_positive_fact(item, false, &mut self.check_env);
                            }
                            None => {
                                acc = None;
                                break;
                            }
                        }
                    }
                }
                self.check_env = saved;
                acc
            }
            (InitEvalPlan::Or(sub_plans), ExprKind::Or(es)) if sub_plans.len() == es.len() => {
                if es.is_empty() {
                    return Some("(Form.truth false)".to_string());
                }
                let saved = self.check_env.clone();
                let mut acc: Option<String> = None;
                for (item, item_plan) in es.iter().zip(sub_plans) {
                    self.check_env = saved.clone();
                    let Some(rhs) = self.lower_init_form_rec(item, item_plan) else {
                        self.check_env = saved;
                        return None;
                    };
                    acc = Some(match acc {
                        None => rhs,
                        Some(prev) => self.charge(format!("(Form.disj {prev} {rhs})"))?,
                    });
                }
                self.check_env = saved;
                acc
            }
            (InitEvalPlan::Exists(body_plan), ExprKind::Quant { kind: QuantKind::Exists, bounds, body }) => {
                self.lower_quant_with_eager_bounds(QuantKind::Exists, bounds, body, false, false, true, Some(body_plan))
            }
            (InitEvalPlan::If { then: tp, els: ep }, ExprKind::If { cond, then, els }) => {
                let c = self.lower_form_rec(cond, false, false, false)?;
                let saved = self.check_env.clone();
                self.totality.apply_positive_fact(cond, false, &mut self.check_env);
                let t = self.lower_init_form_rec(then, tp);
                self.check_env = saved.clone();
                self.totality.apply_negative_fact(cond, false, &mut self.check_env);
                let f = self.lower_init_form_rec(els, ep);
                self.check_env = saved;
                self.charge(format!("(Form.ite {c} {} {})", t?, f?))
            }
            (InitEvalPlan::Case { arms: arm_plans, other: op }, ExprKind::Case { arms, other: Some(other) })
                if arm_plans.len() == arms.len() =>
            {
                let saved = self.check_env.clone();
                let mut lowered = Vec::with_capacity(arms.len());
                for ((g, b), arm_plan) in arms.iter().zip(arm_plans) {
                    let lg = self.lower_form_rec(g, false, false, false)?;
                    let arm_saved = self.check_env.clone();
                    self.totality.apply_positive_fact(g, false, &mut self.check_env);
                    let lb = self.lower_init_form_rec(b, arm_plan);
                    self.check_env = arm_saved;
                    let Some(lb) = lb else {
                        self.check_env = saved;
                        return None;
                    };
                    lowered.push((lg, lb));
                    self.totality.apply_negative_fact(g, false, &mut self.check_env);
                }
                let lo = self.lower_init_form_rec(other, op);
                self.check_env = saved;
                let mut acc = lo?;
                for (lg, lb) in lowered.into_iter().rev() {
                    acc = self.charge(format!("(Form.ite {lg} {lb} {acc})"))?;
                }
                Some(acc)
            }
            _ => None,
        }
    }
}

//! Inductive choice-irrelevance invariant synthesis (`InvPlan`), rule-IR step/init kinds,
//! and branch empty/uniform guard extraction.

use super::super::variable;
use super::domain_infer::{group_mask_exact, VarShape};
use super::mentions_local;
use super::pure_expr::AuxScope;
use super::{Emitter, GroupMask, InitCase, KeyRef, StepCase};
use crate::{builtins::Builtin as B, hir::*};

#[derive(Clone, Debug)]
pub(super) enum FlagInitKind {
    Empty,
    Singleton { mask: GroupMask, key_idx: usize },
    All { mask: GroupMask },
    Cardinal { mask: GroupMask, card: usize },
}

impl FlagInitKind {
    pub(super) fn lean(&self, e: &Emitter<'_>) -> String {
        match self {
            Self::Empty => "FlagInit.empty".into(),
            Self::Singleton { mask, key_idx } => format!("(FlagInit.singleton {} {key_idx})", e.mask_lean(*mask)),
            Self::All { mask } => format!("(FlagInit.all {})", e.mask_lean(*mask)),
            Self::Cardinal { mask, card } => format!("(FlagInit.cardinal {} {card})", e.mask_lean(*mask)),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum MsgInitKind {
    Empty,
    ComprehensionConst { mask: GroupMask, meta_id: usize, const_id: usize },
    ComprehensionCore { mask: GroupMask, meta_id: usize, core_id: usize },
}

impl MsgInitKind {
    pub(super) fn lean(&self, e: &Emitter<'_>) -> String {
        match self {
            Self::Empty => "MsgInit.empty".into(),
            Self::ComprehensionConst { mask, meta_id, const_id } => {
                format!("(MsgInit.comprehensionConst {} {meta_id} {const_id})", e.mask_lean(*mask))
            }
            Self::ComprehensionCore { mask, meta_id, core_id } => {
                format!("(MsgInit.comprehensionCore {} {meta_id} {core_id})", e.mask_lean(*mask))
            }
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum FlagStepKind {
    Keep,
    Clear,
    Singleton { mask: GroupMask, target: KeyRef },
    ClearPoint { target: KeyRef },
    SetPoint { mask: GroupMask, target: KeyRef },
    GeneralAll { mask: GroupMask, pred: String },
    Cardinal { mask: GroupMask, card: usize },
}

impl FlagStepKind {
    pub(super) fn lean(&self, e: &Emitter<'_>) -> String {
        match self {
            Self::Keep => "FlagStep.keep".into(),
            Self::Clear => "FlagStep.clear".into(),
            Self::Singleton { mask, target } => format!("(FlagStep.singleton {} {})", e.mask_lean(*mask), target.lean()),
            Self::ClearPoint { target } => format!("(FlagStep.clearPoint {})", target.lean()),
            Self::SetPoint { mask, target } => format!("(FlagStep.setPoint {} {})", e.mask_lean(*mask), target.lean()),
            Self::GeneralAll { mask, pred } => format!("(FlagStep.generalAll {} {pred})", e.mask_lean(*mask)),
            Self::Cardinal { mask, card } => format!("(FlagStep.cardinal {} {card})", e.mask_lean(*mask)),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum MsgStepKind {
    Keep,
    Clear,
    ComprehensionAll { mask: GroupMask, meta_expr: String, val_expr: String },
    AddConst { mask: GroupMask, target: KeyRef, meta_expr: String, const_id: usize },
    AddWhenEmpty { mask: GroupMask, target: KeyRef, meta_expr: String, val_expr: String },
    AddMatchingGuard { mask: GroupMask, target: KeyRef, meta_expr: String, ug_idx: usize },
    AddGeneral { mask: GroupMask, target: KeyRef, meta_expr: String, val_expr: String },
}

impl MsgStepKind {
    pub(super) fn lean(&self, e: &Emitter<'_>) -> String {
        match self {
            Self::Keep => "MsgStep.keep".into(),
            Self::Clear => "MsgStep.clear".into(),
            Self::ComprehensionAll { mask, meta_expr, val_expr } => {
                format!("(MsgStep.comprehensionAll {} {meta_expr} {val_expr})", e.mask_lean(*mask))
            }
            Self::AddConst { mask, target, meta_expr, const_id } => {
                format!("(MsgStep.addConst {} {} {meta_expr} {const_id})", e.mask_lean(*mask), target.lean())
            }
            Self::AddWhenEmpty { mask, target, meta_expr, val_expr } => {
                format!("(MsgStep.addWhenEmpty {} {} {meta_expr} {val_expr})", e.mask_lean(*mask), target.lean())
            }
            Self::AddMatchingGuard { mask, target, meta_expr, ug_idx } => {
                format!("(MsgStep.addMatchingGuard {} {} {meta_expr} {ug_idx})", e.mask_lean(*mask), target.lean())
            }
            Self::AddGeneral { mask, target, meta_expr, val_expr } => {
                format!("(MsgStep.addGeneral {} {} {meta_expr} {val_expr})", e.mask_lean(*mask), target.lean())
            }
        }
    }
}

pub(super) struct InvPlan {
    pub(super) at_most_one_flags: Vec<(usize, GroupMask)>,
    pub(super) const_val_msgs: Vec<(usize, usize)>,
    pub(super) uniform_val_msgs: Vec<usize>,
}

impl Emitter<'_> {
    pub(super) fn inspect_uniform_guard(
        &mut self,
        gexpr: &Expr,
        keys: &[(LocalId, GroupMask)],
        aux: &AuxScope,
        uniform_guards: &mut Vec<(usize, String)>,
    ) {
        let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &*gexpr.kind else { return };
        let [Bound { vars: BoundVars::Many(ids), set }] = bounds.as_slice() else { return };
        let [m_id] = ids.as_slice() else { return };
        let Some(mv) = variable(set, false) else { return };
        let VarShape::MsgSet { msg_id, val_field: Some(ref vf), .. } = self.shapes[mv.idx()].clone() else { return };
        let ExprKind::Builtin { op: B::Eq, args } = &*body.kind else { return };
        let [lhs, rhs] = args.as_slice() else { return };
        let target_opt = if matches!(&*lhs.kind, ExprKind::Field { record, field } if field == vf && matches!(&*record.kind, ExprKind::Local(l) if l == m_id))
            && !mentions_local(rhs, *m_id)
        {
            Some(rhs)
        } else if matches!(&*rhs.kind, ExprKind::Field { record, field } if field == vf && matches!(&*record.kind, ExprKind::Local(l) if l == m_id))
            && !mentions_local(lhs, *m_id)
        {
            Some(lhs)
        } else {
            None
        };
        if let Some(texpr) = target_opt {
            if let Some(vp) = self.pure_expr(texpr, keys, aux) {
                uniform_guards.push((msg_id, vp));
            }
        }
    }

    pub(super) fn synthesize_inv_plan(&self, init_cases: &[InitCase], step_cases: &[StepCase]) -> Option<InvPlan> {
        let mut at_most_one_flags = Vec::new();
        for &(fid, fmask) in &self.req_at_most_one_flags {
            let init_ok = init_cases.iter().all(|ic| match ic.flag_inits[fid] {
                FlagInitKind::Empty => true,
                FlagInitKind::Singleton { mask: smask, .. } => (smask & !fmask) == 0,
                _ => false,
            });
            let step_ok = step_cases.iter().all(|sc| match sc.flag_steps[fid] {
                FlagStepKind::Keep | FlagStepKind::Clear | FlagStepKind::ClearPoint { .. } => true,
                FlagStepKind::Singleton { mask: smask, .. } => (smask & !fmask) == 0,
                FlagStepKind::SetPoint { mask: smask, .. } => {
                    (smask & !fmask) == 0 && sc.empty_flag_guards.iter().any(|&(efid, gmask)| efid == fid && (fmask & !gmask) == 0)
                }
                _ => false,
            });
            if !init_ok || !step_ok {
                return None;
            }
            at_most_one_flags.push((fid, fmask));
        }

        let mut const_val_msgs = Vec::new();
        let mut uniform_val_msgs = Vec::new();
        for &mid in &self.req_uniform_msgs {
            let mut candidate_cid: Option<usize> = None;
            let mut const_possible = true;
            for ic in init_cases {
                match ic.msg_inits[mid] {
                    MsgInitKind::Empty => {}
                    MsgInitKind::ComprehensionConst { const_id, .. } => match candidate_cid {
                        None => candidate_cid = Some(const_id),
                        Some(c) if c == const_id => {}
                        Some(_) => const_possible = false,
                    },
                    MsgInitKind::ComprehensionCore { .. } => const_possible = false,
                }
            }
            for sc in step_cases {
                match sc.msg_steps[mid] {
                    MsgStepKind::Keep | MsgStepKind::Clear => {}
                    MsgStepKind::AddConst { const_id, .. } => match candidate_cid {
                        None => candidate_cid = Some(const_id),
                        Some(c) if c == const_id => {}
                        Some(_) => const_possible = false,
                    },
                    _ => const_possible = false,
                }
            }
            if const_possible {
                const_val_msgs.push((mid, candidate_cid.unwrap_or(0)));
                continue;
            }

            let init_ok = init_cases.iter().all(|ic| {
                matches!(
                    ic.msg_inits[mid],
                    MsgInitKind::Empty | MsgInitKind::ComprehensionConst { .. } | MsgInitKind::ComprehensionCore { .. }
                )
            });
            let step_ok = step_cases.iter().all(|sc| match sc.msg_steps[mid] {
                MsgStepKind::Keep | MsgStepKind::Clear | MsgStepKind::ComprehensionAll { .. } => true,
                MsgStepKind::AddWhenEmpty { .. } => sc.empty_msg_guards.contains(&mid),
                MsgStepKind::AddMatchingGuard { ug_idx, .. } => {
                    sc.choices.is_empty() && sc.uniform_guards.get(ug_idx).is_some_and(|(m, _)| *m == mid)
                }
                _ => false,
            });
            if !init_ok || !step_ok {
                return None;
            }
            uniform_val_msgs.push(mid);
        }

        Some(InvPlan { at_most_one_flags, const_val_msgs, uniform_val_msgs })
    }

    /// Structurally match empty-message-set and empty-flag guards directly on
    /// HIR (`m = {}`, `S = {}`, or `\A x \in G: ~flag[x]` / `x \notin S`)
    /// instead of scraping rendered Lean `PureTest` strings.
    pub(super) fn inspect_empty_guard(
        &self,
        gexpr: &Expr,
        empty_flag_guards: &mut Vec<(usize, GroupMask)>,
        empty_msg_guards: &mut Vec<usize>,
    ) {
        match &*gexpr.kind {
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                if let Some(mid) = self.msgset_empty_id(&args[0], &args[1]).or_else(|| self.msgset_empty_id(&args[1], &args[0])) {
                    empty_msg_guards.push(mid);
                }
                if let Some(pair) = self.keyset_flag_empty_id(&args[0], &args[1]).or_else(|| self.keyset_flag_empty_id(&args[1], &args[0]))
                {
                    empty_flag_guards.push(pair);
                }
            }
            ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
                let BoundVars::Many(ids) = &bounds[0].vars else { return };
                let [id] = ids.as_slice() else { return };
                let Some(exact) = self.domains.exact_set(&bounds[0].set) else { return };
                let Some((gmask, fixed)) = group_mask_exact(self.groups, &exact) else { return };
                if gmask == 0 || !fixed.is_empty() {
                    return;
                }
                if let Some(fid) = self.negated_flag_at_local(body, *id, gmask) {
                    empty_flag_guards.push((fid, gmask));
                }
            }
            _ => {}
        }
    }

    fn negated_flag_at_local(&self, body: &Expr, id: LocalId, gmask: GroupMask) -> Option<usize> {
        let is_id = |e: &Expr| matches!(&*e.kind, ExprKind::Local(l) if *l == id);
        let match_pos_flag = |e: &Expr| -> Option<usize> {
            match &*e.kind {
                ExprKind::FnApp { func, args } if args.len() == 1 && is_id(&args[0]) => {
                    let (fmask, flag_id) = self.bool_map_flag_target(func)?;
                    ((gmask & !fmask) == 0).then_some(flag_id)
                }
                ExprKind::Builtin { op: B::In, args } if args.len() == 2 && is_id(&args[0]) => {
                    let v = variable(&args[1], false)?;
                    let VarShape::KeySetFlag { mask: fmask, flag_id } = self.shapes[v.idx()] else { return None };
                    ((gmask & !fmask) == 0).then_some(flag_id)
                }
                _ => None,
            }
        };
        match &*body.kind {
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => match_pos_flag(&args[0]),
            ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 && is_id(&args[0]) => {
                let v = variable(&args[1], false)?;
                let VarShape::KeySetFlag { mask: fmask, flag_id } = self.shapes[v.idx()] else { return None };
                ((gmask & !fmask) == 0).then_some(flag_id)
            }
            _ => None,
        }
    }
}

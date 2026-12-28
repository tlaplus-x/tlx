//! Core action, formula, and expression totality checking for `TotalityChecker`.

mod builtins;
mod choose;
mod member;
mod nonempty;

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::super::ordinary_unchanged;
use super::super::sym_norm::RecOpKind;
use super::narrow::{extract_local_offset, extract_seq_len_offset};
use super::shape::*;
use super::{CheckEnv, ConstInfo, InitEvalPlan, MvType, Shape, TotalityChecker, MAX_I32_U32};
use crate::{builtins::Builtin as B, hir::*};

const MAX_DISTRIBUTED_OR_ARMS: usize = 16;

/// Find the first bounded disjunction followed by trailing conjuncts in `es`,
/// returning `(prefix, distributed_arms)` where each arm conjoins the disjunct
/// with the trailing suffix.
fn split_distributed_or<'a>(es: &'a [Expr], span: Span) -> Option<(&'a [Expr], impl Iterator<Item = Expr> + 'a)> {
    let or_idx = es.iter().enumerate().position(|(i, it)| {
        i + 1 < es.len() && matches!(&*it.kind, ExprKind::Or(arms) if !arms.is_empty() && arms.len() <= MAX_DISTRIBUTED_OR_ARMS)
    })?;
    let ExprKind::Or(arms) = &*es[or_idx].kind else { unreachable!() };
    let suffix = &es[or_idx + 1..];
    let iter = arms.iter().map(move |arm| {
        let mut combined = Vec::with_capacity(1 + suffix.len());
        combined.push(arm.clone());
        combined.extend_from_slice(suffix);
        Expr::new(ExprKind::And(combined), span)
    });
    Some((&es[..or_idx], iter))
}

fn merge_branch_bound_vars(acc: &mut Option<Option<(bool, BTreeSet<VarId>)>>, branch: Option<(bool, BTreeSet<VarId>)>) {
    match acc {
        None => *acc = Some(branch),
        Some(existing) => {
            if let (Some((p1, a)), Some((p2, b))) = (existing, &branch) {
                if p1 == p2 {
                    a.retain(|v| b.contains(v));
                }
            }
        }
    }
}

fn merge_branch_prime_overrides(acc: &mut Option<HashMap<VarId, Shape>>, branch: &CheckEnv) {
    match acc {
        None => {
            let mut map = HashMap::new();
            for (&(v, primed), sh) in &branch.var_overrides {
                if primed {
                    map.insert(v, sh.clone());
                }
            }
            *acc = Some(map);
        }
        Some(existing) => {
            existing.retain(|v, cur| {
                if let Some(sh) = branch.var_overrides.get(&(*v, true)) {
                    *cur = cap_shape(join_shape(cur, sh));
                    true
                } else {
                    false
                }
            });
        }
    }
}

fn apply_joined_prime_overrides(env: &mut CheckEnv, joined: Option<HashMap<VarId, Shape>>) {
    if let Some(map) = joined {
        for (v, sh) in map {
            env.bind_var_override(v, true, sh);
        }
    }
}

fn propagate_prime_overrides(dst: &mut CheckEnv, src: &CheckEnv) {
    for (&(v, primed), sh) in &src.var_overrides {
        if primed {
            dst.bind_var_override(v, true, sh.clone());
        }
    }
}

impl<'a> TotalityChecker<'a> {
    // ---- Action-level vs Value-position totality checking ----

    /// Check top-level `Init` / `Next` action formula.
    /// Action-level `And`, `Or`, and `Exists` enumerate successors exhaustively (never
    /// short-circuit across keys), while every guard, non-action formula, and value-position
    /// expression (`ok' = (\E ...)`, `IF cond`, `~P`, `P => Q`, `\A`, etc.) requires full totality.
    /// When `init_plan` is `Some`, records the per-occurrence `Init` evaluation mode so partial
    /// `Init` lowering consumes the exact enumerative-vs-predicate decisions validated here.
    pub(super) fn check_action_formula(
        &self,
        e: &Expr,
        allow_prime: bool,
        env: &mut CheckEnv,
        bound_targets: &mut BTreeSet<VarId>,
        mut init_plan: Option<&mut InitEvalPlan>,
        steps: &mut usize,
    ) -> bool {
        let _scope = self.inference_work.enter(*steps);
        if *steps == 0 || !self.inference_work.step() {
            *steps = 0;
            return false;
        }
        *steps -= 1;
        if !allow_prime {
            let num_vars = self.program.vars.len();
            if env.has_bound_all_vars(num_vars) {
                // Mirrors `tlx-eval/src/enumerate.rs:465`: once Init has assigned every
                // state variable, remaining conjuncts evaluate as short-circuiting
                // predicates (`self.test`), not enumerative action formulas.
                if let Some(slot) = init_plan {
                    *slot = InitEvalPlan::Predicate;
                }
                return self.check_form(e, false, false, env, steps);
            }
            if bound_targets.len() >= num_vars && env.partial_key_free {
                // Mixed Init paths (some already assigned all vars, others have not):
                // require strict totality where enumeration vs short-circuiting differs.
                let mut strict_env = env.clone();
                strict_env.partial_key_free = false;
                let ok = self.check_action_formula(e, allow_prime, &mut strict_env, bound_targets, init_plan, steps);
                env.bound_vars = strict_env.bound_vars;
                env.unreachable |= strict_env.unreachable;
                return ok;
            }
        }
        match &*e.kind {
            ExprKind::Bool(_) => {
                if let Some(slot) = init_plan {
                    *slot = InitEvalPlan::ActionLeaf;
                }
                true
            }
            ExprKind::And(es) => self.check_action_and(e.span, es, allow_prime, env, bound_targets, init_plan, steps),
            ExprKind::Or(es) => self.check_action_or(es, allow_prime, env, bound_targets, init_plan, steps),
            ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => {
                let mut local_env = env.clone();
                for b in bounds {
                    if self.check_quant_domain(&b.set, allow_prime, false, &local_env, steps).is_none() {
                        return false;
                    }
                    let (elem, _) = self.bound_elem_info(&b.set, false, &local_env);
                    if self.inference_work.exceeded() {
                        *steps = 0;
                        return false;
                    }
                    if self.bind_bound_vars_checked(&b.vars, &b.set, elem, false, &mut local_env).is_none() {
                        return false;
                    }
                    if self.inference_work.exceeded() {
                        *steps = 0;
                        return false;
                    }
                }
                let mut body_plan = InitEvalPlan::ActionLeaf;
                let slot = init_plan.is_some().then_some(&mut body_plan);
                let ok = self.check_action_formula(body, allow_prime, &mut local_env, bound_targets, slot, steps);
                if ok {
                    if let Some(slot) = init_plan {
                        *slot = InitEvalPlan::Exists(Box::new(body_plan));
                    }
                    if allow_prime {
                        propagate_prime_overrides(env, &local_env);
                    }
                }
                env.bound_vars = local_env.bound_vars;
                env.unreachable |= local_env.unreachable;
                ok
            }
            ExprKind::If { cond, then, els } => {
                if !self.check_form(cond, allow_prime, false, env, steps) {
                    return false;
                }
                let mut t_env = env.clone();
                if !self.apply_fact_checked(cond, true, false, &mut t_env, steps) {
                    return false;
                }
                let mut t_bound = bound_targets.clone();
                let mut then_plan = InitEvalPlan::ActionLeaf;
                let t_slot = init_plan.is_some().then_some(&mut then_plan);
                if !self.check_action_formula(then, allow_prime, &mut t_env, &mut t_bound, t_slot, steps) {
                    return false;
                }
                let mut e_env = env.clone();
                if !self.apply_fact_checked(cond, false, false, &mut e_env, steps) {
                    return false;
                }
                let mut e_bound = bound_targets.clone();
                let mut els_plan = InitEvalPlan::ActionLeaf;
                let e_slot = init_plan.is_some().then_some(&mut els_plan);
                if !self.check_action_formula(els, allow_prime, &mut e_env, &mut e_bound, e_slot, steps) {
                    return false;
                }
                if let Some(slot) = init_plan {
                    *slot = InitEvalPlan::If { then: Box::new(then_plan), els: Box::new(els_plan) };
                }
                bound_targets.extend(t_bound);
                bound_targets.extend(e_bound);
                if t_env.unreachable && e_env.unreachable {
                    env.unreachable = true;
                } else if allow_prime && t_env.unreachable {
                    env.bound_vars = e_env.bound_vars;
                    env.var_overrides = e_env.var_overrides;
                } else if allow_prime && e_env.unreachable {
                    env.bound_vars = t_env.bound_vars;
                    env.var_overrides = t_env.var_overrides;
                } else {
                    if allow_prime {
                        if env.cond_prime_shapes.len() < 16 {
                            for (&(v, primed), ts) in &t_env.var_overrides {
                                if primed && !env.var_overrides.contains_key(&(v, true)) {
                                    if let Some(es) = e_env.var_overrides.get(&(v, true)) {
                                        if ts != es {
                                            env.cond_prime_shapes.push((cond.clone(), v, ts.clone(), es.clone()));
                                        }
                                    }
                                }
                            }
                        }
                        let mut joined_primes = None;
                        merge_branch_prime_overrides(&mut joined_primes, &t_env);
                        merge_branch_prime_overrides(&mut joined_primes, &e_env);
                        apply_joined_prime_overrides(env, joined_primes);
                    }
                    t_env.intersect_var_bound(&e_env.bound_vars);
                    env.bound_vars = t_env.bound_vars;
                }
                true
            }
            ExprKind::Case { arms, other } => {
                self.check_action_case(arms, other.as_ref(), allow_prime, env, bound_targets, init_plan.as_deref_mut(), steps)
            }
            ExprKind::AngleAction { action, sub } if allow_prime && init_plan.is_none() => {
                if !self.check_action_formula(action, true, env, bound_targets, None, steps) {
                    return false;
                }
                let Some(s0) = self.check_expr(sub, true, false, env, steps) else { return false };
                let Some(s1) = self.check_expr(sub, true, true, env, steps) else { return false };
                shapes_comparable(&s0, &s1) && shape_has_safe_set_cards(&s0, self.groups) && shape_has_safe_set_cards(&s1, self.groups)
            }
            ExprKind::Builtin { op: B::Unchanged | B::Eq | B::In | B::SubsetEq, .. } => {
                if let Some(slot) = init_plan {
                    *slot = InitEvalPlan::ActionLeaf;
                }
                self.check_action_assign(e, allow_prime, env, bound_targets, steps)
            }
            // Any other action guard or leaf formula must be strictly total!
            _ => {
                if let Some(slot) = init_plan {
                    *slot = InitEvalPlan::ActionLeaf;
                }
                self.check_form(e, allow_prime, false, env, steps)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_action_and(
        &self,
        span: Span,
        es: &[Expr],
        allow_prime: bool,
        env: &mut CheckEnv,
        bound_targets: &mut BTreeSet<VarId>,
        init_plan: Option<&mut InitEvalPlan>,
        steps: &mut usize,
    ) -> bool {
        let mut local_env = env.clone();
        let mut local_bound = bound_targets.clone();
        let mut sub_plans = init_plan.is_some().then(|| Vec::with_capacity(es.len()));
        let mut failed = false;
        for item in es {
            let mut child_plan = InitEvalPlan::ActionLeaf;
            let slot = sub_plans.is_some().then_some(&mut child_plan);
            if !self.check_action_formula(item, allow_prime, &mut local_env, &mut local_bound, slot, steps) {
                failed = true;
                break;
            }
            if let Some(ps) = &mut sub_plans {
                ps.push(child_plan);
            }
            if !self.apply_fact_checked(item, true, false, &mut local_env, steps) {
                failed = true;
                break;
            }
        }
        if !failed {
            if let (Some(slot), Some(ps)) = (init_plan, sub_plans) {
                *slot = InitEvalPlan::And(ps);
            }
            *bound_targets = local_bound;
            if allow_prime {
                propagate_prime_overrides(env, &local_env);
            }
            env.bound_vars = local_env.bound_vars;
            env.unreachable |= local_env.unreachable;
            return true;
        }
        // Distribute post-disjunction shared primed filters `(A_1 \/ ... \/ A_k) /\ P_primed`
        // so arm-specific primed bindings and facts flow into trailing conjuncts.
        if allow_prime && init_plan.is_none() {
            if let Some((prefix, dist_arms)) = split_distributed_or(es, span) {
                let mut prefix_env = env.clone();
                let mut prefix_bound = bound_targets.clone();
                for item in prefix {
                    if !self.check_action_formula(item, allow_prime, &mut prefix_env, &mut prefix_bound, None, steps)
                        || !self.apply_fact_checked(item, true, false, &mut prefix_env, steps)
                    {
                        return false;
                    }
                }
                if !self.check_action_or(dist_arms, allow_prime, &mut prefix_env, &mut prefix_bound, None, steps) {
                    return false;
                }
                *bound_targets = prefix_bound;
                if prefix_env.unreachable {
                    env.unreachable = true;
                } else {
                    propagate_prime_overrides(env, &prefix_env);
                    env.bound_vars = prefix_env.bound_vars;
                }
                return true;
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn check_action_or<I, E>(
        &self,
        arms: I,
        allow_prime: bool,
        env: &mut CheckEnv,
        bound_targets: &mut BTreeSet<VarId>,
        init_plan: Option<&mut InitEvalPlan>,
        steps: &mut usize,
    ) -> bool
    where
        I: IntoIterator<Item = E>,
        E: Borrow<Expr>,
    {
        let mut out_bound = bound_targets.clone();
        let mut def_bound = None;
        let mut joined_primes = None;
        let mut all_unreachable = true;
        let mut saw_any = false;
        let mut sub_plans = init_plan.is_some().then(Vec::new);
        for item in arms {
            saw_any = true;
            let mut branch_bound = bound_targets.clone();
            let mut branch_env = env.clone();
            let mut child_plan = InitEvalPlan::ActionLeaf;
            let slot = sub_plans.is_some().then_some(&mut child_plan);
            if !self.check_action_formula(item.borrow(), allow_prime, &mut branch_env, &mut branch_bound, slot, steps) {
                return false;
            }
            if let Some(ps) = &mut sub_plans {
                ps.push(child_plan);
            }
            out_bound.extend(branch_bound);
            if !allow_prime {
                merge_branch_bound_vars(&mut def_bound, branch_env.bound_vars);
                if !branch_env.unreachable {
                    all_unreachable = false;
                }
            } else if !branch_env.unreachable {
                all_unreachable = false;
                merge_branch_prime_overrides(&mut joined_primes, &branch_env);
                merge_branch_bound_vars(&mut def_bound, branch_env.bound_vars);
            }
        }
        if !saw_any {
            all_unreachable = false;
        }
        if let (Some(slot), Some(ps)) = (init_plan, sub_plans) {
            *slot = InitEvalPlan::Or(ps);
        }
        *bound_targets = out_bound;
        if all_unreachable {
            env.unreachable = true;
        } else {
            if let Some(db) = def_bound {
                env.bound_vars = db;
            }
            if allow_prime {
                apply_joined_prime_overrides(env, joined_primes);
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn check_action_case(
        &self,
        arms: &[(Expr, Expr)],
        other: Option<&Expr>,
        allow_prime: bool,
        env: &mut CheckEnv,
        bound_targets: &mut BTreeSet<VarId>,
        init_plan: Option<&mut InitEvalPlan>,
        steps: &mut usize,
    ) -> bool {
        let Some(o) = other else { return false };
        let mut out_bound = bound_targets.clone();
        let mut def_bound = None;
        let mut joined_primes = None;
        let mut all_unreachable = true;
        let mut arm_plans = init_plan.is_some().then(|| Vec::with_capacity(arms.len()));
        for (c, b) in arms {
            if !self.check_form(c, allow_prime, false, env, steps) {
                return false;
            }
            let mut arm_bound = bound_targets.clone();
            let mut arm_env = env.clone();
            let mut arm_plan = InitEvalPlan::ActionLeaf;
            let slot = arm_plans.is_some().then_some(&mut arm_plan);
            if !self.check_action_formula(b, allow_prime, &mut arm_env, &mut arm_bound, slot, steps) {
                return false;
            }
            if let Some(ps) = &mut arm_plans {
                ps.push(arm_plan);
            }
            out_bound.extend(arm_bound);
            if !allow_prime {
                merge_branch_bound_vars(&mut def_bound, arm_env.bound_vars);
                if !arm_env.unreachable {
                    all_unreachable = false;
                }
            } else if !arm_env.unreachable {
                all_unreachable = false;
                merge_branch_prime_overrides(&mut joined_primes, &arm_env);
                merge_branch_bound_vars(&mut def_bound, arm_env.bound_vars);
            }
        }
        let mut other_bound = bound_targets.clone();
        let mut other_env = env.clone();
        let mut other_plan = InitEvalPlan::ActionLeaf;
        let o_slot = arm_plans.is_some().then_some(&mut other_plan);
        if !self.check_action_formula(o, allow_prime, &mut other_env, &mut other_bound, o_slot, steps) {
            return false;
        }
        if let (Some(slot), Some(ps)) = (init_plan, arm_plans) {
            *slot = InitEvalPlan::Case { arms: ps, other: Box::new(other_plan) };
        }
        out_bound.extend(other_bound);
        if !allow_prime {
            merge_branch_bound_vars(&mut def_bound, other_env.bound_vars);
            if !other_env.unreachable {
                all_unreachable = false;
            }
        } else if !other_env.unreachable {
            all_unreachable = false;
            merge_branch_prime_overrides(&mut joined_primes, &other_env);
            merge_branch_bound_vars(&mut def_bound, other_env.bound_vars);
        }
        *bound_targets = out_bound;
        if all_unreachable {
            env.unreachable = true;
        } else {
            if let Some(db) = def_bound {
                env.bound_vars = db;
            }
            if allow_prime {
                apply_joined_prime_overrides(env, joined_primes);
            }
        }
        true
    }

    /// Record an earlier primed conjunct from a decomposed action branch in `env`:
    /// binds unbound primed assignment targets (`u' = rhs`, `u' \in S`, `u' \subseteq S`,
    /// `UNCHANGED ...`) with their candidate pre-filter shapes, and narrows already-bound
    /// primed overrides via `apply_positive_fact` on subsequent guards.
    pub(in crate::optimize::phase) fn apply_primed_branch_term(&self, term: &Expr, env: &mut CheckEnv) {
        let mut steps = super::MAX_STEPS;
        if let ExprKind::Builtin { op, args } = &*term.kind {
            if self.try_bind_action_assign(*op, args, true, env, None, &mut steps).is_some() {
                return;
            }
        }
        self.apply_positive_fact(term, false, env);
    }

    /// Shared assignment binder for `UNCHANGED`, `v(') = rhs`, `v(') \in S`, and `v(') \subseteq S`.
    /// Returns `Some(true)` if an unbound assignment was checked and recorded, `Some(false)` if an
    /// unbound assignment's RHS/domain failed totality checking, or `None` if `op`/`args` is not an
    /// unbound assignment (caller falls through to predicate/guard checking).
    fn try_bind_action_assign(
        &self,
        op: B,
        args: &[Expr],
        allow_prime: bool,
        env: &mut CheckEnv,
        bound_targets: Option<&mut BTreeSet<VarId>>,
        steps: &mut usize,
    ) -> Option<bool> {
        let is_bound = |v: VarId, bt: &Option<&mut BTreeSet<VarId>>, env: &CheckEnv| match bt {
            Some(set) => set.contains(&v),
            None => env.is_var_bound(v),
        };
        let mut bound_targets = bound_targets;
        match (op, args) {
            (B::Unchanged, [arg]) if allow_prime && ordinary_unchanged(arg) => {
                let mut frame_vars = BTreeSet::new();
                collect_var_frame(arg, &mut frame_vars);
                if frame_vars.iter().all(|v| !is_bound(*v, &bound_targets, env)) {
                    for v in frame_vars {
                        if let Some(bt) = &mut bound_targets {
                            bt.insert(v);
                        }
                        env.mark_var_bound(v);
                        let pre = env
                            .var_overrides
                            .get(&(v, false))
                            .cloned()
                            .unwrap_or_else(|| self.var_shapes.get(v.idx()).cloned().unwrap_or(Shape::Top));
                        env.bind_var_override(v, true, pre);
                    }
                    return Some(true);
                }
                None
            }
            (B::Eq, [lhs, rhs]) => {
                let v = target_var(lhs, allow_prime)?;
                if is_bound(v, &bound_targets, env) {
                    return None;
                }
                let Some(rhs_sh) = self.check_expr(rhs, allow_prime, false, env, steps) else {
                    return Some(false);
                };
                if let Some(bt) = &mut bound_targets {
                    bt.insert(v);
                }
                env.mark_var_bound(v);
                env.bind_var_override(v, allow_prime, rhs_sh);
                Some(true)
            }
            (B::In, [lhs, rhs]) => {
                let v = target_var(lhs, allow_prime)?;
                if is_bound(v, &bound_targets, env) {
                    return None;
                }
                let Some((elem_sh, _)) = self.check_enumerable_set(rhs, allow_prime, false, env, steps) else {
                    return Some(false);
                };
                if let Some(bt) = &mut bound_targets {
                    bt.insert(v);
                }
                env.mark_var_bound(v);
                env.bind_var_override(v, allow_prime, elem_sh);
                Some(true)
            }
            (B::SubsetEq, [lhs, rhs]) => {
                let v = target_var(lhs, allow_prime)?;
                if is_bound(v, &bound_targets, env) {
                    return None;
                }
                let Some((elem_sh, ca)) = self.check_enumerable_set(rhs, allow_prime, false, env, steps) else {
                    return Some(false);
                };
                if ca > 30 {
                    return Some(false);
                }
                if let Some(bt) = &mut bound_targets {
                    bt.insert(v);
                }
                env.mark_var_bound(v);
                env.bind_var_override(v, allow_prime, Shape::Set { elem: Box::new(elem_sh), finite: true, max_card: Some(ca) });
                Some(true)
            }
            _ => None,
        }
    }

    /// Check `UNCHANGED`, `v(') = rhs`, `v(') \in S`, and `v(') \subseteq S` in action position.
    /// Matches `Enumerator::assign_eq`/`assign_subseteq`: ONLY an unbound target on the left
    /// (`args[0]`) assigns `v`/`v'`; RHS is checked before marking `v` bound so self-reads fail.
    fn check_action_assign(
        &self,
        e: &Expr,
        allow_prime: bool,
        env: &mut CheckEnv,
        bound_targets: &mut BTreeSet<VarId>,
        steps: &mut usize,
    ) -> bool {
        let ExprKind::Builtin { op, args } = &*e.kind else {
            return self.check_form(e, allow_prime, false, env, steps);
        };
        if let Some(res) = self.try_bind_action_assign(*op, args, allow_prime, env, Some(bound_targets), steps) {
            return res;
        }
        match (op, args.as_slice()) {
            (B::Unchanged, [arg]) if allow_prime => {
                let Some(s0) = self.check_expr(arg, true, false, env, steps) else { return false };
                let Some(s1) = self.check_expr(arg, true, true, env, steps) else { return false };
                shapes_comparable(&s0, &s1) && shape_has_safe_set_cards(&s0, self.groups) && shape_has_safe_set_cards(&s1, self.groups)
            }
            (B::Eq, [lhs, rhs]) => {
                if !self.check_form(e, allow_prime, false, env, steps) {
                    return false;
                }
                if let (Some(Shape::Int(Some((l1, h1)))), Some(Shape::Int(Some((l2, h2))))) =
                    (self.check_expr(lhs, allow_prime, false, env, steps), self.check_expr(rhs, allow_prime, false, env, steps))
                {
                    if h1 < l2 || h2 < l1 {
                        env.unreachable = true;
                    }
                }
                if self.inference_work.exceeded() {
                    *steps = 0;
                    return false;
                }
                true
            }
            _ => self.check_form(e, allow_prime, false, env, steps),
        }
    }

    // ---- Strict Boolean formula & value expression totality ----

    pub(super) fn check_form(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> bool {
        let _scope = self.inference_work.enter(*steps);
        if *steps == 0 || !self.inference_work.step() {
            *steps = 0;
            return false;
        }
        *steps -= 1;
        match &*e.kind {
            ExprKind::Bool(_) => true,
            ExprKind::And(es) => {
                let mut local_env = env.clone();
                let mut failed = false;
                for (idx, item) in es.iter().enumerate() {
                    if !self.check_form(item, allow_prime, in_prime, &local_env, steps) {
                        failed = true;
                        break;
                    }
                    if idx + 1 < es.len() && !self.apply_fact_checked(item, true, in_prime, &mut local_env, steps) {
                        failed = true;
                        break;
                    }
                }
                if !failed {
                    return true;
                }
                if allow_prime && !in_prime {
                    if let Some((prefix, mut dist_arms)) = split_distributed_or(es, e.span) {
                        let mut prefix_env = env.clone();
                        for item in prefix {
                            if !self.check_form(item, allow_prime, in_prime, &prefix_env, steps)
                                || !self.apply_fact_checked(item, true, in_prime, &mut prefix_env, steps)
                            {
                                return false;
                            }
                        }
                        return dist_arms.all(|dist| self.check_form(&dist, allow_prime, in_prime, &prefix_env, steps));
                    }
                }
                false
            }
            ExprKind::Or(es) => {
                let mut local_env = env.clone();
                for (idx, item) in es.iter().enumerate() {
                    if !self.check_form(item, allow_prime, in_prime, &local_env, steps) {
                        return false;
                    }
                    if idx + 1 < es.len() && !self.apply_fact_checked(item, false, in_prime, &mut local_env, steps) {
                        return false;
                    }
                }
                true
            }
            ExprKind::If { cond, then, els } => {
                if !self.check_form(cond, allow_prime, in_prime, env, steps) {
                    return false;
                }
                let mut t_env = env.clone();
                if !self.apply_fact_checked(cond, true, in_prime, &mut t_env, steps)
                    || !self.check_form(then, allow_prime, in_prime, &t_env, steps)
                {
                    return false;
                }
                let mut e_env = env.clone();
                self.apply_fact_checked(cond, false, in_prime, &mut e_env, steps)
                    && self.check_form(els, allow_prime, in_prime, &e_env, steps)
            }
            ExprKind::Case { arms, other } => {
                let mut rem_env = env.clone();
                for (c, b) in arms {
                    if !self.check_form(c, allow_prime, in_prime, &rem_env, steps) {
                        return false;
                    }
                    let mut arm_env = rem_env.clone();
                    if !self.apply_fact_checked(c, true, in_prime, &mut arm_env, steps) {
                        return false;
                    }
                    if (!arm_env.unreachable || self.has_int_groups()) && !self.check_form(b, allow_prime, in_prime, &arm_env, steps) {
                        return false;
                    }
                    if !self.apply_fact_checked(c, false, in_prime, &mut rem_env, steps) {
                        return false;
                    }
                }
                match other {
                    Some(o) => {
                        (!self.has_int_groups() && rem_env.unreachable) || self.check_form(o, allow_prime, in_prime, &rem_env, steps)
                    }
                    None => !arms.is_empty() && rem_env.unreachable,
                }
            }
            ExprKind::Quant { bounds, body, .. } => {
                let mut local_env = env.clone();
                for b in bounds {
                    if self.check_quant_domain(&b.set, allow_prime, in_prime, &local_env, steps).is_none() {
                        return false;
                    }
                    let (elem, _) = self.bound_elem_info(&b.set, in_prime, &local_env);
                    if self.inference_work.exceeded() {
                        *steps = 0;
                        return false;
                    }
                    if !shape_is_key_free(&elem) {
                        local_env.partial_key_free = false;
                    }
                    if self.bind_bound_vars_checked(&b.vars, &b.set, elem, in_prime, &mut local_env).is_none() {
                        return false;
                    }
                    if self.inference_work.exceeded() {
                        *steps = 0;
                        return false;
                    }
                }
                self.check_form(body, allow_prime, in_prime, &local_env, steps)
            }
            ExprKind::BoxAction { action, sub } | ExprKind::AngleAction { action, sub } if allow_prime && !in_prime => {
                if !self.check_form(action, allow_prime, false, env, steps) {
                    return false;
                }
                let Some(s0) = self.check_expr(sub, true, false, env, steps) else { return false };
                let Some(s1) = self.check_expr(sub, true, true, env, steps) else { return false };
                shapes_comparable(&s0, &s1) && shape_has_safe_set_cards(&s0, self.groups) && shape_has_safe_set_cards(&s1, self.groups)
            }
            ExprKind::Builtin { op, args } => self.check_form_builtin(e, *op, args, allow_prime, in_prime, env, steps),
            _ => self.check_expr(e, allow_prime, in_prime, env, steps).is_some_and(|s| is_bool_shape(&s)),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_form_builtin(
        &self,
        e: &Expr,
        op: B,
        args: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match (op, args) {
            (B::Not, [a]) => self.check_form(a, allow_prime, in_prime, env, steps),
            (B::Implies, [a, b]) => {
                if !self.check_form(a, allow_prime, in_prime, env, steps) {
                    return false;
                }
                let mut local_env = env.clone();
                self.apply_fact_checked(a, true, in_prime, &mut local_env, steps)
                    && self.check_form(b, allow_prime, in_prime, &local_env, steps)
            }
            (B::Equiv, [a, b]) => {
                self.check_form(a, allow_prime, in_prime, env, steps) && self.check_form(b, allow_prime, in_prime, env, steps)
            }
            (B::Eq | B::Neq, [a, b]) => {
                if self.check_age_deadline_cmp(a, b, allow_prime, in_prime, env, steps) {
                    return true;
                }
                let Some(sa) = self.check_expr(a, allow_prime, in_prime, env, steps) else { return false };
                let Some(sb) = self.check_expr(b, allow_prime, in_prime, env, steps) else { return false };
                shapes_comparable(&sa, &sb) && shape_has_safe_set_cards(&sa, self.groups) && shape_has_safe_set_cards(&sb, self.groups)
            }
            (B::Lt | B::Le | B::Gt | B::Ge, [a, b]) => {
                if self.check_age_deadline_cmp(a, b, allow_prime, in_prime, env, steps) {
                    return true;
                }
                let Some(sa) = self.check_expr(a, allow_prime, in_prime, env, steps) else { return false };
                let Some(sb) = self.check_expr(b, allow_prime, in_prime, env, steps) else { return false };
                is_int_shape(&sa) && is_int_shape(&sb)
            }
            (B::In | B::NotIn, [a, s]) => {
                let Some(sa) = self.check_expr(a, allow_prime, in_prime, env, steps) else { return false };
                self.check_membership(&sa, s, allow_prime, in_prime, env, steps)
            }
            (B::SubsetEq, [a, b]) => {
                let Some(sa) = self.check_expr(a, allow_prime, in_prime, env, steps) else { return false };
                let Some(ea) = set_elem_of_shape(&sa) else { return false };
                shape_has_safe_set_cards(&sa, self.groups) && self.check_membership(&ea, b, allow_prime, in_prime, env, steps)
            }
            (B::IsFiniteSet, [s]) => self
                .check_expr(s, allow_prime, in_prime, env, steps)
                .is_some_and(|ss| is_finite_set_arg(&ss) && shape_has_safe_set_cards(&ss, self.groups)),
            (B::IsInjective, [f]) => {
                let Some(sf) = self.check_expr(f, allow_prime, in_prime, env, steps) else { return false };
                fn_dom_range(&sf).is_some_and(|(d, r, c)| {
                    c.is_some_and(|n| n <= MAX_I32_U32)
                        && shape_self_comparable(&d)
                        && shape_self_comparable(&r)
                        && shape_has_safe_set_cards(&d, self.groups)
                        && shape_has_safe_set_cards(&r, self.groups)
                })
            }
            (B::IsABag | B::BagIn | B::SqSubseteq, _) => self.check_bag_form(op, args, allow_prime, in_prime, env, steps).unwrap_or(false),
            (B::Unchanged, [a]) if allow_prime && !in_prime => {
                let Some(s0) = self.check_expr(a, true, false, env, steps) else { return false };
                let Some(s1) = self.check_expr(a, true, true, env, steps) else { return false };
                shapes_comparable(&s0, &s1) && shape_has_safe_set_cards(&s0, self.groups) && shape_has_safe_set_cards(&s1, self.groups)
            }
            (B::Prime, [a]) if allow_prime && !in_prime => self.check_form(a, allow_prime, true, env, steps),
            (B::TLCEval, [a]) => self.check_form(a, allow_prime, in_prime, env, steps),
            (B::Assert, _) => false,
            _ => self.check_expr(e, allow_prime, in_prime, env, steps).is_some_and(|s| is_bool_shape(&s)),
        }
    }

    /// Strict totality check for a value expression, returning its verified `Shape`.
    /// When any `SymGroupKind::Str` group is active, rejects any expression whose
    /// verified shape contains an unbounded `Shape::Str { unmoved: None, .. }` so
    /// unmoved strings remain provably disjoint from moved `Str` keys.
    pub(super) fn check_expr(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> Option<Shape> {
        let _scope = self.inference_work.enter(*steps);
        let mut shape = self
            .check_expr_inner(e, allow_prime, in_prime, env, steps)
            .or_else(|| (*steps > 0 && !self.inference_work.exceeded()).then(|| self.try_closed_const_shape(e)).flatten())?;
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        for (oe, op, os) in &env.expr_overrides {
            if expr_alpha_eq(e, in_prime, oe, *op) {
                shape = narrow_shape(&shape, os);
            }
        }
        if self.has_str_groups() && shape_has_unbounded_str(&shape) {
            return None;
        }
        Some(shape)
    }

    fn check_expr_inner(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> Option<Shape> {
        if *steps == 0 || !self.inference_work.step() {
            *steps = 0;
            return None;
        }
        *steps -= 1;
        match &*e.kind {
            ExprKind::Bool(_) => Some(Shape::Bool),
            ExprKind::Num(n) => i32::try_from(*n).ok().map(|k| Shape::Int(Some((k, k)))),
            ExprKind::Str(s) => Some(self.str_atom_shape(s)),
            ExprKind::CfgLiteral(v) => {
                let s = self.cfg_value_shape(v);
                (!shape_contains_top(&s) && shape_self_comparable(&s) && shape_has_safe_set_cards(&s, self.groups)).then_some(s)
            }
            ExprKind::Var(v) => {
                if let Some((tracked_prime, bv)) = &env.bound_vars {
                    if in_prime == *tracked_prime && !bv.contains(v) {
                        return None;
                    }
                    // Inside `Next`, never fall back to post-filtered `var_shapes` for a primed
                    // variable: candidate shapes flow through `var_overrides` and narrow only
                    // after checked guards execute.
                    if *tracked_prime && in_prime {
                        return env.var_overrides.get(&(*v, true)).cloned();
                    }
                }
                Some(
                    env.var_overrides
                        .get(&(*v, in_prime))
                        .cloned()
                        .unwrap_or_else(|| self.var_shapes.get(v.idx()).cloned().unwrap_or(Shape::Top)),
                )
            }
            ExprKind::Local(l) => {
                if let Some(s) = env.locals.get(l) {
                    return Some(s.clone());
                }
                if self.allow_choose_folds.is_some_and(|fv| fv.contains_key(l)) {
                    return Some(Shape::Int(None));
                }
                None
            }
            ExprKind::At => env.at_shape.clone(),
            ExprKind::Const(c) => match self.consts.get(c)? {
                ConstInfo::Value(v) => {
                    let s = self.cfg_value_shape(v);
                    (!shape_contains_top(&s) && shape_self_comparable(&s) && shape_has_safe_set_cards(&s, self.groups)).then_some(s)
                }
                ConstInfo::Builtin(op) => {
                    let b = Expr::new(ExprKind::Builtin { op: *op, args: vec![] }, e.span);
                    self.check_expr(&b, false, false, &CheckEnv::default(), steps)
                }
                ConstInfo::Subst(def_id) => match &self.program.defs[def_id.idx()].kind {
                    DefKind::Op(body) => self.check_expr(body, false, false, &CheckEnv::default(), steps),
                    _ => None,
                },
            },
            ExprKind::And(_) | ExprKind::Or(_) | ExprKind::Quant { .. } => {
                self.check_form(e, allow_prime, in_prime, env, steps).then_some(Shape::Bool)
            }
            ExprKind::Tuple(es) => {
                let parts = es.iter().map(|x| self.check_expr(x, allow_prime, in_prime, env, steps)).collect::<Option<Vec<_>>>()?;
                Some(Shape::tuple(parts))
            }
            ExprKind::Record(fs) => {
                let mut map = BTreeMap::new();
                for (name, val) in fs {
                    map.insert(name.clone(), self.check_expr(val, allow_prime, in_prime, env, steps)?);
                }
                Some(Shape::record(map))
            }
            ExprKind::Field { record, field } => {
                let rs = self.check_expr(record, allow_prime, in_prime, env, steps)?;
                field_of_shape_total(&rs, field).or_else(|| env.partial_key_free.then(|| field_of_shape_partial(&rs, field)).flatten())
            }
            ExprKind::Choose { vars, set, body } => self.check_choose_expr(vars, set.as_ref(), body, allow_prime, in_prime, env, steps),
            ExprKind::SetEnum(es) => self.check_set_enum(e, es, allow_prime, in_prime, env, steps),
            ExprKind::SetFilter { bound, pred } => self.check_set_filter(bound, pred, allow_prime, in_prime, env, steps),
            ExprKind::SetMap { expr, bounds } => self.check_set_map(expr, bounds, allow_prime, in_prime, env, steps),
            ExprKind::FnConstruct { bounds, body } => self.check_fn_construct(bounds, body, allow_prime, in_prime, env, steps),
            ExprKind::FnApp { func, args } => self.check_fn_app_base(func, args, allow_prime, in_prime, env, steps),
            ExprKind::Except { base, updates } => self.check_except_expr(e, base, updates, allow_prime, in_prime, env, steps),
            ExprKind::If { .. } | ExprKind::Case { .. } => self.check_if_or_case(e, allow_prime, in_prime, env, steps),
            ExprKind::FnSet { .. } | ExprKind::RecordSet(_) => self.check_fn_or_record_set(e, allow_prime, in_prime, env, steps),
            ExprKind::Builtin { op, args } => self.check_builtin(e, (*op, args), allow_prime, in_prime, env, steps),
            ExprKind::Apply { op: OpRef::Def(id), args } => match (self.rec_ops.get(id), args.as_slice()) {
                (Some(RecOpKind::FixSet), [init, step_lam]) => {
                    let ExprKind::Lambda { params, body } = &*step_lam.kind else { return None };
                    let [s_var] = params.as_slice() else { return None };
                    self.compute_fix_set_bound(init, *s_var, body, allow_prime, in_prime, env, steps).map(|(_, sh)| sh)
                }
                (Some(RecOpKind::IterRec), [init, step_lam]) => {
                    let ExprKind::Lambda { params, body } = &*step_lam.kind else { return None };
                    let [x_var] = params.as_slice() else { return None };
                    let ExprKind::If { cond, then, els } = &*body.kind else { return None };
                    self.compute_iter_rec_info(init, *x_var, cond, then, els, allow_prime, in_prime, env, steps).map(|(_, sh, _)| sh)
                }
                (Some(RecOpKind::LetRec), [init, step_lam]) => {
                    let ExprKind::Lambda { params, body } = &*step_lam.kind else { return None };
                    let [x_var] = params.as_slice() else { return None };
                    self.compute_let_rec_info(*id, init, *x_var, body, allow_prime, in_prime, env, steps).map(|(_, sh, _)| sh)
                }
                (Some(RecOpKind::LetRec), [arg]) => {
                    let Some((rid, arg_guard, ret_shape)) = &env.active_rec else { return None };
                    if rid != id {
                        return None;
                    }
                    let arg_sh = self.check_expr(arg, allow_prime, in_prime, env, steps)?;
                    if matches!(arg_sh, Shape::Bottom) {
                        return Some(Shape::Bottom);
                    }
                    if !arg_guard.admits(&arg_sh) {
                        return None;
                    }
                    Some(ret_shape.clone())
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn check_if_or_case(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> Option<Shape> {
        match &*e.kind {
            ExprKind::If { cond, then, els } => {
                if !self.check_form(cond, allow_prime, in_prime, env, steps) {
                    return None;
                }
                let mut t_env = env.clone();
                if !self.apply_fact_checked(cond, true, in_prime, &mut t_env, steps) {
                    return None;
                }
                let a = if t_env.unreachable && !self.has_int_groups() {
                    Shape::Bottom
                } else {
                    self.check_expr(then, allow_prime, in_prime, &t_env, steps)?
                };
                let mut e_env = env.clone();
                if !self.apply_fact_checked(cond, false, in_prime, &mut e_env, steps) {
                    return None;
                }
                let b = if e_env.unreachable && !self.has_int_groups() {
                    Shape::Bottom
                } else {
                    self.check_expr(els, allow_prime, in_prime, &e_env, steps)?
                };
                let joined = join_shape(&a, &b);
                if self.has_int_groups() && shape_contains_top(&joined) {
                    return None;
                }
                Some(joined)
            }
            ExprKind::Case { arms, other } => {
                let mut rem_env = env.clone();
                let mut acc = Shape::Bottom;
                for (c, b) in arms {
                    if !self.check_form(c, allow_prime, in_prime, &rem_env, steps) {
                        return None;
                    }
                    let mut arm_env = rem_env.clone();
                    if !self.apply_fact_checked(c, true, in_prime, &mut arm_env, steps) {
                        return None;
                    }
                    if !arm_env.unreachable || self.has_int_groups() {
                        let s = self.check_expr(b, allow_prime, in_prime, &arm_env, steps)?;
                        acc = join_shape(&acc, &s);
                    }
                    if !self.apply_fact_checked(c, false, in_prime, &mut rem_env, steps) {
                        return None;
                    }
                }
                match other {
                    Some(o) => {
                        if !rem_env.unreachable || self.has_int_groups() {
                            let s = self.check_expr(o, allow_prime, in_prime, &rem_env, steps)?;
                            acc = join_shape(&acc, &s);
                        }
                    }
                    None if !arms.is_empty() && rem_env.unreachable => {}
                    None => return None,
                }
                if self.has_int_groups() && shape_contains_top(&acc) {
                    return None;
                }
                Some(acc)
            }
            _ => None,
        }
    }

    fn check_fn_or_record_set(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> Option<Shape> {
        match &*e.kind {
            ExprKind::FnSet { domain, range } => {
                let (d, dc) = self.check_enumerable_set(domain, allow_prime, in_prime, env, steps)?;
                let (r, rc) = self.check_enumerable_set(range, allow_prime, in_prime, env, steps)?;
                let exact_dom = self.is_exact_static_set(domain);
                let card = if dc == 0 || rc <= 1 { Some(1) } else { rc.checked_pow(dc) }.filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Set {
                    elem: Box::new(Shape::Func { dom: Box::new(d), exact_dom, range: Box::new(r), max_dom: Some(dc) }),
                    finite: true,
                    max_card: Some(card),
                })
            }
            ExprKind::RecordSet(fs) => {
                let mut map = BTreeMap::new();
                let mut card: Option<u32> = Some(1);
                for (name, set) in fs {
                    let (elem, c) = self.check_enumerable_set(set, allow_prime, in_prime, env, steps)?;
                    map.insert(name.clone(), elem);
                    card = card.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
                }
                let elem = Shape::record(map);
                let card = card.or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(card) })
            }
            _ => None,
        }
    }

    fn check_set_enum(&self, e: &Expr, es: &[Expr], allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> Option<Shape> {
        if let Some(gi) = self.exact_int_group_set_expr(es) {
            let card = u32::try_from(self.groups[gi].int_keys.len()).ok().filter(|&v| v <= MAX_I32_U32)?;
            return Some(Shape::Set { elem: Box::new(Shape::IntKey { groups: 1u16 << gi }), finite: true, max_card: Some(card) });
        }
        if self.subgroup_generators.is_some() {
            if let Some(sh) = self.try_closed_const_shape(e) {
                return Some(sh);
            }
        }
        let mut elem = Shape::Bottom;
        for x in es {
            let s = self.check_expr(x, allow_prime, in_prime, env, steps)?;
            if !shape_has_safe_set_cards(&s, self.groups) {
                return None;
            }
            if !matches!(elem, Shape::Bottom) && !shapes_comparable(&elem, &s) {
                return None;
            }
            elem = join_shape(&elem, &s);
        }
        let card = u32::try_from(es.len()).ok().filter(|&v| v <= MAX_I32_U32)?;
        Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(card) })
    }

    /// True iff `set` is guaranteed to evaluate to a plain `Value::Set(_)` or
    /// `Value::Interval(..)` (never a `LazySet`), so `tlx-eval` builds
    /// `FnConstruct` (outside `KeepLazy`) and `SetFilter` eagerly.
    pub(in crate::optimize::phase) fn is_plain_eager_set(&self, set: &Expr, in_prime: bool, env: &CheckEnv) -> bool {
        fn is_plain_scalar_elem(s: &Shape) -> bool {
            matches!(s, Shape::Bottom | Shape::Bool | Shape::Int(_) | Shape::IntKey { .. } | Shape::Str { .. } | Shape::Model { .. })
        }
        match &*set.kind {
            ExprKind::SetEnum(_) | ExprKind::SetMap { .. } | ExprKind::Builtin { op: B::DotDot | B::Boolean, .. } => true,
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => self.is_plain_eager_set(&args[0], in_prime, env),
            ExprKind::SetFilter { bound, .. } => self.is_plain_eager_set(&bound.set, in_prime, env),
            ExprKind::Builtin { op: B::Cup | B::Cap | B::SetMinus, args } => args.iter().all(|a| self.is_plain_eager_set(a, in_prime, env)),
            ExprKind::If { then, els, .. } => self.is_plain_eager_set(then, in_prime, env) && self.is_plain_eager_set(els, in_prime, env),
            ExprKind::Case { arms, other } => {
                arms.iter().all(|(_, b)| self.is_plain_eager_set(b, in_prime, env))
                    && other.as_ref().is_some_and(|o| self.is_plain_eager_set(o, in_prime, env))
            }
            ExprKind::Const(_)
            | ExprKind::CfgLiteral(_)
            | ExprKind::Var(_)
            | ExprKind::Local(_)
            | ExprKind::FnApp { .. }
            | ExprKind::Field { .. } => {
                let mut steps = 1000;
                match self.infer_expr(set, in_prime, &self.var_shapes, env, &mut steps) {
                    Shape::Set { elem, finite: true, .. } => is_plain_scalar_elem(&elem),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn check_set_filter(
        &self,
        bound: &Bound,
        pred: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        let (elem, max_card) = self.check_enumerable_set(&bound.set, allow_prime, in_prime, env, steps)?;
        let mut local_env = env.clone();
        // `tlx-eval` builds a lazy filter over non-plain sets (`SUBSET S`,
        // `S \X T`, etc.), while `PartialEval.lean` evaluates `pred` eagerly over
        // all domain elements. When the domain is provably plain/eager, `tlx-eval`
        // evaluates `pred` for every element without short-circuiting, matching
        // `PartialEval.lean` even when elements contain moved keys.
        if !self.is_plain_eager_set(&bound.set, in_prime, env) {
            local_env.partial_key_free = false;
        }
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        self.bind_bound_vars_checked(&bound.vars, &bound.set, elem.clone(), in_prime, &mut local_env)?;
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        if !self.check_form(pred, allow_prime, in_prime, &local_env, steps) {
            return None;
        }
        let elem = self.narrow_filter_elem(bound, pred, &elem, in_prime, &self.var_shapes, env);
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(max_card) })
    }

    fn check_set_map(
        &self,
        expr: &Expr,
        bounds: &[Bound],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        let mut local_env = env.clone();
        let mut card: Option<u32> = Some(1);
        for b in bounds {
            let (elem, c) = self.check_enumerable_set(&b.set, allow_prime, in_prime, env, steps)?;
            self.bind_bound_vars_checked(&b.vars, &b.set, elem, in_prime, &mut local_env)?;
            if self.inference_work.exceeded() {
                *steps = 0;
                return None;
            }
            let count = match &b.vars {
                BoundVars::Many(ids) => ids.len(),
                BoundVars::Tuple(_) => 1,
            };
            for _ in 0..count {
                card = card.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
            }
        }
        let res = self.check_expr(expr, allow_prime, in_prime, &local_env, steps)?;
        if !shape_self_comparable(&res) || !shape_has_safe_set_cards(&res, self.groups) {
            return None;
        }
        let card = tighten_card(card, shape_universe_size(&res, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
        Some(Shape::Set { elem: Box::new(res), finite: true, max_card: Some(card) })
    }

    #[allow(clippy::too_many_arguments)]
    fn check_fn_construct(
        &self,
        bounds: &[Bound],
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        let mut local_env = env.clone();
        let mut doms = Vec::new();
        let mut max_dom: Option<u32> = Some(1);
        let mut all_plain = true;
        for b in bounds {
            let (elem, c) = self.check_enumerable_set(&b.set, allow_prime, in_prime, env, steps)?;
            all_plain &= self.is_plain_eager_set(&b.set, in_prime, env);
            if self.inference_work.exceeded() {
                *steps = 0;
                return None;
            }
            self.bind_bound_vars_checked(&b.vars, &b.set, elem.clone(), in_prime, &mut local_env)?;
            if self.inference_work.exceeded() {
                *steps = 0;
                return None;
            }
            match &b.vars {
                BoundVars::Many(ids) => {
                    for _ in ids {
                        doms.push(elem.clone());
                        max_dom = max_dom.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
                    }
                }
                BoundVars::Tuple(_) => {
                    doms.push(elem);
                    max_dom = max_dom.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
                }
            }
        }
        // `tlx-eval` keeps functions lazy under `KeepLazy` (`FnApp` head) or
        // non-plain domains (`SUBSET S`, `S \X T`), evaluating only applied points,
        // while `PartialEval.lean` evaluates `body` eagerly across the domain.
        // For eager plain-domain functions, `tlx-eval` evaluates `body` on every
        // domain element without short-circuiting, matching `PartialEval.lean`
        // even when keys are moved.
        if env.in_fn_app_head || !all_plain {
            local_env.partial_key_free = false;
        }
        let exact_dom = bounds.iter().all(|b| self.is_exact_static_set(&b.set));
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        let range = self.check_expr(body, allow_prime, in_prime, &local_env, steps)?;
        let dom = if doms.len() == 1 { doms.pop().unwrap() } else { Shape::tuple(doms) };
        let max_dom = max_dom.or_else(|| shape_universe_size(&dom, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
        Some(Shape::Func { dom: Box::new(dom), exact_dom, range: Box::new(range), max_dom: Some(max_dom) })
    }

    #[allow(clippy::too_many_arguments)]
    fn check_except_expr(
        &self,
        e: &Expr,
        base: &Expr,
        updates: &[(Vec<ExceptKey>, Expr)],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        let mut cur = self.check_expr(base, allow_prime, in_prime, env, steps)?;
        for (ui, (path, rhs)) in updates.iter().enumerate() {
            let mut step_shape = cur.clone();
            let mut step_expr: Option<Expr> = Some(base.clone());
            let mut absent = false;
            for (step_idx, k) in path.iter().enumerate() {
                if step_idx > 0 && ui > 0 {
                    step_expr = None;
                }
                match k {
                    ExceptKey::Field(f) => {
                        if !absent {
                            let valid =
                                except_field_valid_for(&step_shape) || (env.partial_key_free && except_field_error_equiv(&step_shape));
                            if !valid {
                                return None;
                            }
                        }
                        step_expr = step_expr.map(|record| Expr::new(ExprKind::Field { record, field: f.clone() }, e.span));
                    }
                    ExceptKey::Index(ixs) => {
                        let mut ix_shapes = Vec::with_capacity(ixs.len());
                        for ix in ixs {
                            ix_shapes.push(self.check_expr(ix, allow_prime, in_prime, env, steps)?);
                        }
                        if !absent {
                            let dom_nonempty = ixs.len() == 1
                                && match (&*ixs[0].kind, step_expr.as_ref()) {
                                    (ExprKind::Local(l), Some(ce)) => env.local_is_in_dom(*l, ce, in_prime),
                                    _ => false,
                                };
                            let key_shape = if ix_shapes.len() == 1 { ix_shapes.pop().unwrap() } else { Shape::tuple(ix_shapes) };
                            let valid = except_index_valid_for_with_dom_proof(&step_shape, &key_shape, dom_nonempty, self.groups)
                                || (env.partial_key_free && except_index_error_equiv(&step_shape, &key_shape, dom_nonempty, self.groups));
                            if !valid {
                                return None;
                            }
                            if except_key_provably_absent(&step_shape, &key_shape, self.groups) {
                                absent = true;
                            }
                        }
                        step_expr = step_expr.map(|func| Expr::new(ExprKind::FnApp { func, args: ixs.clone() }, e.span));
                    }
                }
                if !absent {
                    step_shape = lookup_except_path(&step_shape, std::slice::from_ref(k));
                }
            }
            // A provably absent key leaves the value unchanged without evaluating `rhs`.
            if absent {
                continue;
            }
            let old_at = self.except_old_at_shape_with_flags(base, &cur, path, in_prime, env, ui == 0);
            let mut rhs_env = env.clone();
            rhs_env.enter_except_rhs(old_at);
            rhs_env.at_is_threshold_counter = !in_prime
                && !self.threshold_counters.is_empty()
                && matches!(&*base.kind, ExprKind::Var(v) if self.threshold_counters.contains(v))
                && matches!(path.as_slice(), [ExceptKey::Index(ixs)] if ixs.len() == 1);
            let val = self.check_expr(rhs, allow_prime, in_prime, &rhs_env, steps)?;
            cur = apply_except_shape(&cur, path, &val);
        }
        Some(cur)
    }

    fn check_fn_app_base(
        &self,
        func: &Expr,
        args: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        let mut func_env = env.clone();
        func_env.in_fn_app_head = true;
        let fs = self.check_expr(func, allow_prime, in_prime, &func_env, steps)?;
        let arg_shapes = args.iter().map(|a| self.check_expr(a, allow_prime, in_prime, env, steps)).collect::<Option<Vec<_>>>()?;
        let key_shape = if arg_shapes.len() == 1 { arg_shapes[0].clone() } else { Shape::tuple(arg_shapes) };
        if matches!(fs, Shape::Bottom) || matches!(key_shape, Shape::Bottom) {
            return Some(Shape::Bottom);
        }
        if args.len() == 1 {
            if let ExprKind::Str(field) = &*args[0].kind {
                if matches!(&fs, Shape::Record(_)) {
                    return field_of_shape_total(&fs, field);
                }
            }
            // Write-once DAG pointer target (`M[M[r].f]`): provably allocated in `DOMAIN M`
            // with permanent upper-bound shape `tsh` proved from `Init` + `Next`.
            if let Some(tsh) = self.acyclic_pointer_target(func, &args[0], in_prime, env) {
                if fnapp_index_valid_for(&fs, &key_shape, self.groups) {
                    if let Some(key) = fn_app_place(func, args, in_prime) {
                        if let Some(ov) = env.fn_app_overrides.get(&key) {
                            return Some(narrow_shape(ov, &tsh));
                        }
                    }
                    if let Some((_, range, _)) = fn_dom_range(&fs) {
                        return Some(narrow_shape(&range, &tsh));
                    }
                }
            }
            // Proven `x \in DOMAIN f` via unified `local_dom` or `proven_in_dom`:
            let proven_dom = match &*args[0].kind {
                ExprKind::Local(l) => env.local_is_in_dom(*l, func, in_prime),
                _ => false,
            } || env
                .proven_in_dom
                .iter()
                .any(|(k, f, fp)| expr_alpha_eq(&args[0], in_prime, k, *fp) && expr_alpha_eq(func, in_prime, f, *fp));
            if proven_dom && fnapp_index_valid_for(&fs, &key_shape, self.groups) {
                if let Some(key) = fn_app_place(func, args, in_prime) {
                    if let Some(ov) = env.fn_app_overrides.get(&key) {
                        return Some(self.refine_flagged_fn_app(func, args, in_prime, env, ov.clone()));
                    }
                }
                if let Some((_, range, _)) = fn_dom_range(&fs) {
                    return Some(self.refine_flagged_fn_app(func, args, in_prime, env, range));
                }
            }
            if let Shape::Tuple(ts) = &fs {
                if let Shape::Int(Some((lo, hi))) = key_shape {
                    if lo >= 1 && (hi as usize) <= ts.len() {
                        let mut out = Shape::Bottom;
                        for item in &ts[(lo as usize - 1)..(hi as usize)] {
                            out = join_shape(&out, item);
                        }
                        return Some(out);
                    }
                }
                return env.partial_key_free.then(|| self.check_fn_app_partial(&fs, &key_shape, args.len())).flatten();
            }
            if let Shape::Seq { elem, min_len, .. } = &fs {
                if let Shape::Int(Some((lo, hi))) = key_shape {
                    if lo >= 1 && (hi as u32) <= *min_len {
                        return Some((**elem).clone());
                    }
                }
                // `seq[Len(seq) + offset]` is in bounds when `offset <= 0` and `min_len + offset >= 1`.
                if let Some((s, offset)) = extract_seq_len_offset(self, &args[0]) {
                    if offset <= 0 && i128::from(*min_len) + i128::from(offset) >= 1 && expr_alpha_eq(&s, in_prime, func, in_prime) {
                        return Some((**elem).clone());
                    }
                }
                // General affine bound `seq[l + offset]` when `1 <= l + offset <= Len(seq)`.
                if is_int_shape(&key_shape) {
                    if let Some((l, offset)) = extract_local_offset(self, &args[0]) {
                        if env.local_seq_index_in_bounds(l, offset, func, in_prime) {
                            return Some((**elem).clone());
                        }
                    }
                }
                return env.partial_key_free.then(|| self.check_fn_app_partial(&fs, &key_shape, args.len())).flatten();
            }
        }
        // General fixed-domain function application: requires `exact_dom == true` so
        // dynamic subset domains like `[q \in {r} |-> r]` can NEVER masquerade as `Proc`!
        if let Shape::Func { dom, exact_dom: true, range, .. } = &fs {
            if shape_in_exact_domain(&key_shape, dom) && fnapp_index_valid_for(&fs, &key_shape, self.groups) {
                if let Some(key) = fn_app_place(func, args, in_prime) {
                    if let Some(ov) = env.fn_app_overrides.get(&key) {
                        return Some(self.refine_flagged_fn_app(func, args, in_prime, env, ov.clone()));
                    }
                }
                return Some(self.refine_flagged_fn_app(func, args, in_prime, env, (**range).clone()));
            }
        }
        if env.partial_key_free {
            if let Some(res) = self.check_fn_app_partial(&fs, &key_shape, args.len()) {
                if let Some(key) = fn_app_place(func, args, in_prime) {
                    if let Some(ov) = env.fn_app_overrides.get(&key) {
                        return Some(narrow_shape(ov, &res));
                    }
                }
                return Some(res);
            }
        }
        None
    }

    fn check_fn_app_partial(&self, fs: &Shape, key_shape: &Shape, arity: usize) -> Option<Shape> {
        if shape_contains_top(fs) || shape_contains_top(key_shape) || !shape_has_safe_set_cards(key_shape, self.groups) {
            return None;
        }
        match fs {
            Shape::Bottom => Some(Shape::Bottom),
            Shape::Func { dom, range, .. } => {
                if !shapes_comparable(dom, key_shape) || (self.has_int_groups() && shape_contains_top(range)) {
                    return None;
                }
                Some((**range).clone())
            }
            Shape::Seq { elem, .. } if arity == 1 => shapes_comparable(&Shape::Int(None), key_shape).then(|| (**elem).clone()),
            Shape::Tuple(ts) if arity == 1 => {
                if !shapes_comparable(&Shape::Int(None), key_shape) {
                    return None;
                }
                let mut out = Shape::Bottom;
                for item in ts.iter() {
                    out = join_shape(&out, item);
                }
                (!(self.has_int_groups() && shape_contains_top(&out))).then_some(out)
            }
            Shape::Record(fields) if arity == 1 => {
                if !shapes_comparable(&Shape::str_unmoved(fields.keys().cloned().collect()), key_shape) {
                    return None;
                }
                let mut out = Shape::Bottom;
                for item in fields.values() {
                    out = join_shape(&out, item);
                }
                (!(self.has_int_groups() && shape_contains_top(&out))).then_some(out)
            }
            Shape::Union(us) if !us.is_empty() => {
                let mut out = Shape::Bottom;
                let mut saw_callable = false;
                for u in us.iter() {
                    match u {
                        Shape::Model { mv_type: MvType::Untyped, .. } | Shape::Bottom => {}
                        _ => {
                            saw_callable = true;
                            let arm = self.check_fn_app_partial(u, key_shape, arity)?;
                            out = join_shape(&out, &arm);
                        }
                    }
                }
                (saw_callable && !(self.has_int_groups() && shape_contains_top(&out))).then_some(out)
            }
            _ => None,
        }
    }
}

//! Strict action, formula, expression, and membership totality checking for
//! `TotalityChecker`.

use std::collections::{BTreeMap, BTreeSet};

use super::super::ordinary_unchanged;
use super::super::sym_norm::RecOpKind;
use super::shape::*;
use super::{CheckEnv, ConstInfo, MvType, Shape, TotalityChecker, MAX_I32_U32};
use crate::{builtins::Builtin as B, hir::*};
use tlx_front::cfg::CfgValue;

const MAX_FIX_SET_BOUND: u32 = 64;
const MAX_ITER_REC_STEPS: u32 = 16;

impl<'a> TotalityChecker<'a> {
    // ---- Action-level vs Value-position totality checking ----

    /// Check top-level `Init` / `Next` action formula.
    /// Action-level `And`, `Or`, and `Exists` enumerate successors exhaustively (never
    /// short-circuit across keys), while every guard, non-action formula, and value-position
    /// expression (`ok' = (\E ...)`, `IF cond`, `~P`, `P => Q`, `\A`, etc.) requires full totality.
    pub(super) fn check_action_formula(
        &self,
        e: &Expr,
        allow_prime: bool,
        env: &mut CheckEnv,
        bound_targets: &mut BTreeSet<VarId>,
        steps: &mut usize,
    ) -> bool {
        if *steps == 0 {
            return false;
        }
        *steps -= 1;
        match &*e.kind {
            ExprKind::Bool(_) => true,
            ExprKind::And(es) => {
                let mut local_env = env.clone();
                for item in es {
                    if !self.check_action_formula(item, allow_prime, &mut local_env, bound_targets, steps) {
                        return false;
                    }
                    self.apply_positive_fact(item, false, &mut local_env);
                }
                env.bound_vars = local_env.bound_vars;
                true
            }
            ExprKind::Or(es) => {
                let mut out_bound = bound_targets.clone();
                let mut def_bound: Option<Option<(bool, BTreeSet<VarId>)>> = None;
                for item in es {
                    let mut branch_bound = bound_targets.clone();
                    let mut branch_env = env.clone();
                    if !self.check_action_formula(item, allow_prime, &mut branch_env, &mut branch_bound, steps) {
                        return false;
                    }
                    out_bound.extend(branch_bound);
                    match &mut def_bound {
                        None => def_bound = Some(branch_env.bound_vars),
                        Some(acc) => {
                            if let (Some((p1, a)), Some((p2, b))) = (acc, &branch_env.bound_vars) {
                                if p1 == p2 {
                                    a.retain(|v| b.contains(v));
                                }
                            }
                        }
                    }
                }
                *bound_targets = out_bound;
                if let Some(db) = def_bound {
                    env.bound_vars = db;
                }
                true
            }
            ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => {
                let mut local_env = env.clone();
                for b in bounds {
                    if self.check_quant_domain(&b.set, allow_prime, false, &local_env, steps).is_none() {
                        return false;
                    }
                    let (elem, origin) = self.bound_elem_info(&b.set, false, &local_env);
                    let seq_margin = self.seq_margin_of_set(&b.set, false, &local_env);
                    match &b.vars {
                        BoundVars::Many(ids) => {
                            for &id in ids {
                                local_env.bind_local(id, elem.clone(), origin.clone());
                                if let Some((ref seq, sp, margin)) = seq_margin {
                                    local_env.bind_local_seq_margin(id, seq.clone(), sp, margin);
                                }
                            }
                        }
                        BoundVars::Tuple(ids) => {
                            let Some(parts) = extract_exact_tuple_arity(&elem, ids.len()) else { return false };
                            for (&id, p) in ids.iter().zip(parts) {
                                local_env.bind_local(id, p, None);
                            }
                        }
                    }
                }
                let ok = self.check_action_formula(body, allow_prime, &mut local_env, bound_targets, steps);
                env.bound_vars = local_env.bound_vars;
                ok
            }
            ExprKind::If { cond, then, els } => {
                if !self.check_form(cond, allow_prime, false, env, steps) {
                    return false;
                }
                let mut t_env = env.clone();
                self.apply_positive_fact(cond, false, &mut t_env);
                let mut t_bound = bound_targets.clone();
                if !self.check_action_formula(then, allow_prime, &mut t_env, &mut t_bound, steps) {
                    return false;
                }
                let mut e_env = env.clone();
                self.apply_negative_fact(cond, false, &mut e_env);
                let mut e_bound = bound_targets.clone();
                if !self.check_action_formula(els, allow_prime, &mut e_env, &mut e_bound, steps) {
                    return false;
                }
                bound_targets.extend(t_bound);
                bound_targets.extend(e_bound);
                t_env.intersect_var_bound(&e_env.bound_vars);
                env.bound_vars = t_env.bound_vars;
                true
            }
            ExprKind::Case { arms, other } => {
                let Some(o) = other else { return false };
                let mut out_bound = bound_targets.clone();
                let mut def_bound: Option<Option<(bool, BTreeSet<VarId>)>> = None;
                for (c, b) in arms {
                    if !self.check_form(c, allow_prime, false, env, steps) {
                        return false;
                    }
                    let mut arm_bound = bound_targets.clone();
                    let mut arm_env = env.clone();
                    if !self.check_action_formula(b, allow_prime, &mut arm_env, &mut arm_bound, steps) {
                        return false;
                    }
                    out_bound.extend(arm_bound);
                    match &mut def_bound {
                        None => def_bound = Some(arm_env.bound_vars),
                        Some(acc) => {
                            if let (Some((p1, a)), Some((p2, b))) = (acc, &arm_env.bound_vars) {
                                if p1 == p2 {
                                    a.retain(|v| b.contains(v));
                                }
                            }
                        }
                    }
                }
                let mut other_bound = bound_targets.clone();
                let mut other_env = env.clone();
                if !self.check_action_formula(o, allow_prime, &mut other_env, &mut other_bound, steps) {
                    return false;
                }
                out_bound.extend(other_bound);
                if let Some(acc) = &mut def_bound {
                    if let (Some((p1, a)), Some((p2, b))) = (acc, &other_env.bound_vars) {
                        if p1 == p2 {
                            a.retain(|v| b.contains(v));
                        }
                    }
                    env.bound_vars = def_bound.unwrap();
                } else {
                    env.bound_vars = other_env.bound_vars;
                }
                *bound_targets = out_bound;
                true
            }
            ExprKind::Builtin { op: B::Unchanged, args } if allow_prime && args.len() == 1 => {
                if ordinary_unchanged(&args[0]) {
                    let mut frame_vars = BTreeSet::new();
                    collect_var_frame(&args[0], &mut frame_vars);
                    if frame_vars.iter().all(|v| !bound_targets.contains(v)) {
                        for v in frame_vars {
                            bound_targets.insert(v);
                            env.mark_var_bound(v);
                        }
                        return true;
                    }
                }
                // Computed or already-bound expression inside `UNCHANGED`: evaluate in both states and require total equality.
                let Some(s0) = self.check_expr(&args[0], true, false, env, steps) else { return false };
                let Some(s1) = self.check_expr(&args[0], true, true, env, steps) else { return false };
                shapes_comparable(&s0, &s1) && shape_has_safe_set_cards(&s0, self.groups) && shape_has_safe_set_cards(&s1, self.groups)
            }
            // Primed assignment `v' = rhs` or `v' \in S` in action position:
            // Matches `Enumerator::assign_eq`: ONLY an unbound target on the **left** (`args[0]`)
            // assigns `v'`; `rhs = v'` or an already-bound `v'` is evaluated as an equality test.
            // Mark `v` bound ONLY AFTER checking its RHS so self-reads like `ok' = (... \/ ok')` fail.
            ExprKind::Builtin { op: B::Eq, args } if allow_prime && args.len() == 2 => {
                if let Some(v) = target_var(&args[0], true) {
                    if !bound_targets.contains(&v) {
                        if self.check_expr(&args[1], allow_prime, false, env, steps).is_none() {
                            return false;
                        }
                        bound_targets.insert(v);
                        env.mark_var_bound(v);
                        return true;
                    }
                }
                self.check_form(e, allow_prime, false, env, steps)
            }
            ExprKind::Builtin { op: B::In, args } if allow_prime && args.len() == 2 => {
                if let Some(v) = target_var(&args[0], true) {
                    if !bound_targets.contains(&v) {
                        // Fresh `v' \in S` enumerates `S` to generate successors, so `S` must be
                        // finitely enumerable (e.g. reject `n' \in Nat`).
                        if self.check_enumerable_set(&args[1], allow_prime, false, env, steps).is_none() {
                            return false;
                        }
                        bound_targets.insert(v);
                        env.mark_var_bound(v);
                        return true;
                    }
                }
                self.check_form(e, allow_prime, false, env, steps)
            }
            // Initial assignment `v = rhs` or `v \in S` in Init:
            // Matches `Enumerator::assign_eq`: ONLY an unbound target on the **left** (`args[0]`)
            // assigns `v`; `rhs = v` or an already-bound `v` is evaluated as an equality test.
            // Mark `v` bound ONLY AFTER checking its RHS so unbound Init self-reads fail.
            ExprKind::Builtin { op: B::Eq, args } if !allow_prime && args.len() == 2 => {
                if let Some(v) = target_var(&args[0], false) {
                    if !bound_targets.contains(&v) {
                        if self.check_expr(&args[1], false, false, env, steps).is_none() {
                            return false;
                        }
                        bound_targets.insert(v);
                        env.mark_var_bound(v);
                        return true;
                    }
                }
                self.check_form(e, false, false, env, steps)
            }
            ExprKind::Builtin { op: B::In, args } if !allow_prime && args.len() == 2 => {
                if let Some(v) = target_var(&args[0], false) {
                    if !bound_targets.contains(&v) {
                        if self.check_enumerable_set(&args[1], false, false, env, steps).is_none() {
                            return false;
                        }
                        bound_targets.insert(v);
                        env.mark_var_bound(v);
                        return true;
                    }
                }
                self.check_form(e, false, false, env, steps)
            }
            // Subset assignment `v \subseteq S` (Init) or `v' \subseteq S` (Next):
            // Matches `Enumerator::assign_subseteq`: ONLY an unbound target on the left (`args[0]`)
            // enumerates `powerset(S)` (requiring `|S| <= 30`, `2^30 <= i32::MAX`).
            ExprKind::Builtin { op: B::SubsetEq, args } if args.len() == 2 => {
                if let Some(v) = target_var(&args[0], allow_prime) {
                    if !bound_targets.contains(&v) {
                        if self.check_enumerable_set(&args[1], allow_prime, false, env, steps).is_none_or(|(_, ca)| ca > 30) {
                            return false;
                        }
                        bound_targets.insert(v);
                        env.mark_var_bound(v);
                        return true;
                    }
                }
                self.check_form(e, allow_prime, false, env, steps)
            }
            // Any other action guard or leaf formula must be strictly total!
            _ => self.check_form(e, allow_prime, false, env, steps),
        }
    }

    // ---- Strict Boolean formula & value expression totality ----

    pub(super) fn check_form(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> bool {
        if *steps == 0 {
            return false;
        }
        *steps -= 1;
        match &*e.kind {
            ExprKind::Bool(_) => true,
            ExprKind::And(es) => {
                let mut local_env = env.clone();
                for item in es {
                    if !self.check_form(item, allow_prime, in_prime, &local_env, steps) {
                        return false;
                    }
                    self.apply_positive_fact(item, in_prime, &mut local_env);
                }
                true
            }
            ExprKind::Or(es) => {
                let mut local_env = env.clone();
                for item in es {
                    if !self.check_form(item, allow_prime, in_prime, &local_env, steps) {
                        return false;
                    }
                    self.apply_negative_fact(item, in_prime, &mut local_env);
                }
                true
            }
            ExprKind::If { cond, then, els } => {
                if !self.check_form(cond, allow_prime, in_prime, env, steps) {
                    return false;
                }
                let mut t_env = env.clone();
                self.apply_positive_fact(cond, in_prime, &mut t_env);
                if !self.check_form(then, allow_prime, in_prime, &t_env, steps) {
                    return false;
                }
                let mut e_env = env.clone();
                self.apply_negative_fact(cond, in_prime, &mut e_env);
                self.check_form(els, allow_prime, in_prime, &e_env, steps)
            }
            ExprKind::Case { arms, other } => {
                let Some(o) = other else { return false };
                arms.iter().all(|(c, b)| {
                    self.check_form(c, allow_prime, in_prime, env, steps) && self.check_form(b, allow_prime, in_prime, env, steps)
                }) && self.check_form(o, allow_prime, in_prime, env, steps)
            }
            ExprKind::Quant { bounds, body, .. } => {
                let mut local_env = env.clone();
                for b in bounds {
                    if self.check_quant_domain(&b.set, allow_prime, in_prime, &local_env, steps).is_none() {
                        return false;
                    }
                    let (elem, origin) = self.bound_elem_info(&b.set, in_prime, &local_env);
                    let seq_margin = self.seq_margin_of_set(&b.set, in_prime, &local_env);
                    match &b.vars {
                        BoundVars::Many(ids) => {
                            for &id in ids {
                                local_env.bind_local(id, elem.clone(), origin.clone());
                                if let Some((ref seq, sp, margin)) = seq_margin {
                                    local_env.bind_local_seq_margin(id, seq.clone(), sp, margin);
                                }
                            }
                        }
                        BoundVars::Tuple(ids) => {
                            let Some(parts) = extract_exact_tuple_arity(&elem, ids.len()) else { return false };
                            for (&id, p) in ids.iter().zip(parts) {
                                local_env.bind_local(id, p, None);
                            }
                        }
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
            ExprKind::Builtin { op, args } => match (op, args.as_slice()) {
                (B::Not, [a]) => self.check_form(a, allow_prime, in_prime, env, steps),
                (B::Implies, [a, b]) => {
                    if !self.check_form(a, allow_prime, in_prime, env, steps) {
                        return false;
                    }
                    let mut local_env = env.clone();
                    self.apply_positive_fact(a, in_prime, &mut local_env);
                    self.check_form(b, allow_prime, in_prime, &local_env, steps)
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
                (B::IsABag | B::BagIn | B::SqSubseteq, _) => {
                    self.check_bag_form(*op, args, allow_prime, in_prime, env, steps).unwrap_or(false)
                }
                (B::Unchanged, [a]) if allow_prime && !in_prime => {
                    let Some(s0) = self.check_expr(a, true, false, env, steps) else { return false };
                    let Some(s1) = self.check_expr(a, true, true, env, steps) else { return false };
                    shapes_comparable(&s0, &s1) && shape_has_safe_set_cards(&s0, self.groups) && shape_has_safe_set_cards(&s1, self.groups)
                }
                (B::Prime, [a]) if allow_prime && !in_prime => self.check_form(a, allow_prime, true, env, steps),
                (B::TLCEval, [a]) => self.check_form(a, allow_prime, in_prime, env, steps),
                (B::Assert, _) => false,
                _ => self.check_expr(e, allow_prime, in_prime, env, steps).is_some_and(|s| is_bool_shape(&s)),
            },
            _ => self.check_expr(e, allow_prime, in_prime, env, steps).is_some_and(|s| is_bool_shape(&s)),
        }
    }

    /// Strict totality check for a value expression, returning its verified `Shape`.
    /// When any `SymGroupKind::Str` group is active, rejects any expression whose
    /// verified shape contains an unbounded `Shape::Str { unmoved: None, .. }` so
    /// unmoved strings remain provably disjoint from moved `Str` keys.
    pub(super) fn check_expr(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> Option<Shape> {
        let shape = self.check_expr_inner(e, allow_prime, in_prime, env, steps)?;
        if self.has_str_groups() && shape_has_unbounded_str(&shape) {
            return None;
        }
        Some(shape)
    }

    fn check_expr_inner(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> Option<Shape> {
        if *steps == 0 {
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
                Some(Shape::Tuple(parts))
            }
            ExprKind::Record(fs) => {
                let mut map = BTreeMap::new();
                for (name, val) in fs {
                    map.insert(name.clone(), self.check_expr(val, allow_prime, in_prime, env, steps)?);
                }
                Some(Shape::Record(map))
            }
            ExprKind::Field { record, field } => {
                let rs = self.check_expr(record, allow_prime, in_prime, env, steps)?;
                field_of_shape_total(&rs, field)
            }
            ExprKind::Choose { vars, set, body } => {
                let Some(fv) = self.allow_choose_folds else {
                    return self.check_choose_key_free(vars, set.as_ref(), body, allow_prime, in_prime, env, steps);
                };
                let s = set.as_ref()?;
                let (elem, max_card) = self.check_enumerable_set(s, allow_prime, in_prime, env, steps)?;
                let mut local_env = env.clone();
                let (_, origin) = self.bound_elem_info(s, in_prime, env);
                let is_fold = matches!(vars, BoundVars::Many(ids) if ids.len() == 1 && fv.contains_key(&ids[0]));
                match vars {
                    BoundVars::Many(ids) if ids.len() == 1 => local_env.bind_local(ids[0], elem.clone(), origin),
                    BoundVars::Tuple(ids) => {
                        let parts = extract_exact_tuple_arity(&elem, ids.len())?;
                        for (&id, p) in ids.iter().zip(parts) {
                            local_env.bind_local(id, p, None);
                        }
                    }
                    _ => return None,
                }
                if is_fold {
                    let Shape::Int(Some((lo, hi))) = self.check_expr(body, allow_prime, in_prime, &local_env, steps)? else {
                        return None;
                    };
                    let max_pos = i32::try_from((max_card as i128) * (hi.max(0) as i128)).ok()?;
                    let min_neg = i32::try_from((max_card as i128) * (lo.min(0) as i128)).ok()?;
                    Some(Shape::Int(Some((min_neg, max_pos))))
                } else {
                    self.check_form(body, allow_prime, in_prime, &local_env, steps).then_some(elem)
                }
            }
            ExprKind::SetEnum(es) => {
                if let Some(gi) = self.exact_int_group_set_expr(es) {
                    let card = u32::try_from(self.groups[gi].int_keys.len()).ok().filter(|&v| v <= MAX_I32_U32)?;
                    return Some(Shape::Set { elem: Box::new(Shape::IntKey { groups: 1u16 << gi }), finite: true, max_card: Some(card) });
                }
                if self.subgroup_generators.is_some() && self.has_int_groups() {
                    if let Some(sh) = self.try_closed_const_shape(e) {
                        if shape_has_int_key(&sh) {
                            return Some(sh);
                        }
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
            ExprKind::SetFilter { bound, pred } => {
                let (elem, max_card) = self.check_enumerable_set(&bound.set, allow_prime, in_prime, env, steps)?;
                let mut local_env = env.clone();
                let (_, origin) = self.bound_elem_info(&bound.set, in_prime, env);
                match &bound.vars {
                    BoundVars::Many(ids) => {
                        for &id in ids {
                            local_env.bind_local(id, elem.clone(), origin.clone());
                        }
                    }
                    BoundVars::Tuple(ids) => {
                        let parts = extract_exact_tuple_arity(&elem, ids.len())?;
                        for (&id, p) in ids.iter().zip(parts) {
                            local_env.bind_local(id, p, None);
                        }
                    }
                }
                if !self.check_form(pred, allow_prime, in_prime, &local_env, steps) {
                    return None;
                }
                // Elements of the filtered set satisfy `pred`.
                let elem = self.narrow_filter_elem(bound, pred, &elem, in_prime, &self.var_shapes, env);
                Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(max_card) })
            }
            ExprKind::SetMap { expr, bounds } => {
                let mut local_env = env.clone();
                let mut card: Option<u32> = Some(1);
                for b in bounds {
                    let (elem, c) = self.check_enumerable_set(&b.set, allow_prime, in_prime, &local_env, steps)?;
                    let (_, origin) = self.bound_elem_info(&b.set, in_prime, &local_env);
                    let count = match &b.vars {
                        BoundVars::Many(ids) => {
                            for &id in ids {
                                local_env.bind_local(id, elem.clone(), origin.clone());
                            }
                            ids.len()
                        }
                        BoundVars::Tuple(ids) => {
                            let parts = extract_exact_tuple_arity(&elem, ids.len())?;
                            for (&id, p) in ids.iter().zip(parts) {
                                local_env.bind_local(id, p, None);
                            }
                            1
                        }
                    };
                    for _ in 0..count {
                        card = card.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
                    }
                }
                let res = self.check_expr(expr, allow_prime, in_prime, &local_env, steps)?;
                if !shape_self_comparable(&res) || !shape_has_safe_set_cards(&res, self.groups) {
                    return None;
                }
                let card = card.or_else(|| shape_universe_size(&res, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Set { elem: Box::new(res), finite: true, max_card: Some(card) })
            }
            ExprKind::FnConstruct { bounds, body } => (|| {
                let mut local_env = env.clone();
                let mut doms = Vec::new();
                let mut max_dom: Option<u32> = Some(1);
                for b in bounds {
                    let (elem, c) = self.check_enumerable_set(&b.set, allow_prime, in_prime, &local_env, steps)?;
                    let (_, origin) = self.bound_elem_info(&b.set, in_prime, &local_env);
                    match &b.vars {
                        BoundVars::Many(ids) => {
                            let dom_except = super::bags::dom_cup_singleton(&b.set);
                            for &id in ids {
                                local_env.bind_local(id, elem.clone(), origin.clone());
                                if origin.is_none() {
                                    if let Some((f, excl)) = dom_except {
                                        local_env.bind_local_dom_except(id, f.clone(), in_prime, excl.clone());
                                    }
                                }
                                doms.push(elem.clone());
                                max_dom = max_dom.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
                            }
                        }
                        BoundVars::Tuple(ids) => {
                            let parts = extract_exact_tuple_arity(&elem, ids.len())?;
                            for (&id, p) in ids.iter().zip(parts) {
                                local_env.bind_local(id, p, None);
                            }
                            doms.push(elem);
                            max_dom = max_dom.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
                        }
                    }
                }
                let exact_dom = bounds.iter().all(|b| self.is_exact_static_set(&b.set));
                let range = self.check_expr(body, allow_prime, in_prime, &local_env, steps)?;
                let dom = if doms.len() == 1 { doms.pop().unwrap() } else { Shape::Tuple(doms) };
                let max_dom = max_dom.or_else(|| shape_universe_size(&dom, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Func { dom: Box::new(dom), exact_dom, range: Box::new(range), max_dom: Some(max_dom) })
            })()
            .or_else(|| self.try_closed_const_shape(e)),
            ExprKind::FnApp { func, args } => {
                let mut res = self.check_fn_app_base(func, args, allow_prime, in_prime, env, steps)?;
                for (oe, op, os) in &env.expr_overrides {
                    if expr_alpha_eq(e, in_prime, oe, *op) {
                        res = narrow_shape(&res, os);
                    }
                }
                Some(res)
            }
            ExprKind::Except { base, updates } => {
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
                                if !absent && !except_field_valid_for(&step_shape) {
                                    return None;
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
                                            (ExprKind::Local(l), Some(ce)) => {
                                                env.local_dom.get(l).is_some_and(|(orig, op)| expr_struct_eq(ce, in_prime, orig, *op))
                                            }
                                            _ => false,
                                        };
                                    let key_shape = if ix_shapes.len() == 1 { ix_shapes.pop().unwrap() } else { Shape::Tuple(ix_shapes) };
                                    if !except_index_valid_for_with_dom_proof(&step_shape, &key_shape, dom_nonempty, self.groups) {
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
                    let old_at = except_old_at_shape(base, &cur, path, in_prime, env, ui == 0);
                    let mut rhs_env = env.clone();
                    rhs_env.at_shape = Some(old_at);
                    rhs_env.at_is_threshold_counter = !in_prime
                        && !self.threshold_counters.is_empty()
                        && matches!(&*base.kind, ExprKind::Var(v) if self.threshold_counters.contains(v))
                        && matches!(path.as_slice(), [ExceptKey::Index(ixs)] if ixs.len() == 1);
                    let val = self.check_expr(rhs, allow_prime, in_prime, &rhs_env, steps)?;
                    cur = apply_except_shape(&cur, path, &val);
                }
                Some(cur)
            }
            ExprKind::If { cond, then, els } => {
                if !self.check_form(cond, allow_prime, in_prime, env, steps) {
                    return None;
                }
                let mut t_env = env.clone();
                self.apply_positive_fact(cond, in_prime, &mut t_env);
                let a = self.check_expr(then, allow_prime, in_prime, &t_env, steps)?;
                let mut e_env = env.clone();
                self.apply_negative_fact(cond, in_prime, &mut e_env);
                let b = self.check_expr(els, allow_prime, in_prime, &e_env, steps)?;
                let joined = join_shape(&a, &b);
                if self.has_int_groups() && shape_contains_top(&joined) {
                    return None;
                }
                Some(joined)
            }
            ExprKind::Case { arms, other } => {
                if other.is_none() {
                    return self.try_closed_const_shape(e);
                }
                let o = other.as_ref()?;
                let mut acc = self.check_expr(o, allow_prime, in_prime, env, steps)?;
                for (c, b) in arms {
                    if !self.check_form(c, allow_prime, in_prime, env, steps) {
                        return None;
                    }
                    let s = self.check_expr(b, allow_prime, in_prime, env, steps)?;
                    acc = join_shape(&acc, &s);
                }
                if self.has_int_groups() && shape_contains_top(&acc) {
                    return None;
                }
                Some(acc)
            }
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
                let elem = Shape::Record(map);
                let card = card.or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(card) })
            }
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
                _ => None,
            },
            _ => None,
        }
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
        let fs = self.check_expr(func, allow_prime, in_prime, env, steps)?;
        let arg_shapes = args.iter().map(|a| self.check_expr(a, allow_prime, in_prime, env, steps)).collect::<Option<Vec<_>>>()?;
        let key_shape = if arg_shapes.len() == 1 { arg_shapes[0].clone() } else { Shape::Tuple(arg_shapes) };
        if matches!(fs, Shape::Bottom) || matches!(key_shape, Shape::Bottom) {
            return Some(Shape::Bottom);
        }
        // Fast exact checks:
        if args.len() == 1 {
            if let ExprKind::Str(field) = &*args[0].kind {
                if matches!(&fs, Shape::Record(_)) {
                    return field_of_shape_total(&fs, field);
                }
            }
            // Proven `x \in DOMAIN f` (or `x \in 1..Len(seq)`) via DomOrigin or `proven_in_dom`:
            let proven_dom = match &*args[0].kind {
                ExprKind::Local(l) => {
                    env.local_dom.get(l).is_some_and(|(orig_expr, orig_prime)| expr_struct_eq(func, in_prime, orig_expr, *orig_prime))
                }
                _ => false,
            } || env
                .proven_in_dom
                .iter()
                .any(|(k, f, fp)| expr_struct_eq(&args[0], in_prime, k, *fp) && expr_struct_eq(func, in_prime, f, *fp));
            if proven_dom && fnapp_index_valid_for(&fs, &key_shape, self.groups) {
                if let Some(key) = fn_app_place(func, args, in_prime) {
                    if let Some(ov) = env.fn_app_overrides.get(&key) {
                        return Some(ov.clone());
                    }
                }
                if let Some((_, range, _)) = fn_dom_range(&fs) {
                    return Some(range);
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
                return None;
            }
            if let Shape::Seq { elem, min_len, .. } = &fs {
                if let Shape::Int(Some((lo, hi))) = key_shape {
                    if lo >= 1 && (hi as u32) <= *min_len {
                        return Some((**elem).clone());
                    }
                }
                // `seq[Len(seq)]` is in bounds whenever `min_len >= 1`.
                if *min_len >= 1 {
                    if let ExprKind::Builtin { op: B::Len, args: la } = &*args[0].kind {
                        if la.len() == 1 && expr_struct_eq(&la[0], in_prime, func, in_prime) {
                            return Some((**elem).clone());
                        }
                    }
                }
                // `seq[l + c]` / `seq[c + l]` is in bounds when `1 <= l <= Len(seq) - margin` and `0 <= c <= margin`.
                if let ExprKind::Builtin { op: B::Plus, args: pa } = &*args[0].kind {
                    if pa.len() == 2 {
                        let pair = match (&*pa[0].kind, &*pa[1].kind) {
                            (ExprKind::Local(l), _) => self.const_exact_i32(&pa[1]).map(|c| (*l, c)),
                            (_, ExprKind::Local(l)) => self.const_exact_i32(&pa[0]).map(|c| (*l, c)),
                            _ => None,
                        };
                        if let Some((l, c)) = pair {
                            if let Some((orig, op, margin)) = env.local_seq_margin.get(&l) {
                                if c >= 0 && c <= *margin && expr_struct_eq(func, in_prime, orig, *op) {
                                    return Some((**elem).clone());
                                }
                            }
                        }
                    }
                }
                return None;
            }
        }
        // General fixed-domain function application: requires `exact_dom == true` so
        // dynamic subset domains like `[q \in {r} |-> r]` can NEVER masquerade as `Proc`!
        if let Shape::Func { dom, exact_dom: true, range, .. } = &fs {
            if shape_in_exact_domain(&key_shape, dom) && fnapp_index_valid_for(&fs, &key_shape, self.groups) {
                if let Some(key) = fn_app_place(func, args, in_prime) {
                    if let Some(ov) = env.fn_app_overrides.get(&key) {
                        return Some(ov.clone());
                    }
                }
                return Some((**range).clone());
            }
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn check_choose_key_free(
        &self,
        vars: &BoundVars,
        set: Option<&Expr>,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        let s = set?;
        let (elem, _) = self.check_enumerable_set(s, allow_prime, in_prime, env, steps)?;
        if !shape_is_key_free(&elem) {
            return None;
        }
        let mut local_env = env.clone();
        let (_, origin) = self.bound_elem_info(s, in_prime, env);
        match vars {
            BoundVars::Many(ids) if ids.len() == 1 => local_env.bind_local(ids[0], elem.clone(), origin),
            BoundVars::Tuple(ids) => {
                let parts = extract_exact_tuple_arity(&elem, ids.len())?;
                for (&id, p) in ids.iter().zip(parts) {
                    local_env.bind_local(id, p, None);
                }
            }
            _ => return None,
        }
        if !self.check_form(body, allow_prime, in_prime, &local_env, steps) {
            return None;
        }
        if !self.is_set_provably_nonempty(s, in_prime, env, steps) {
            return None;
        }
        if !self.choose_witness_exists(vars, s, body, allow_prime, in_prime, env, &local_env, steps) {
            return None;
        }
        Some(elem)
    }

    fn is_set_provably_nonempty(&self, s: &Expr, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> bool {
        if env.unreachable {
            return true;
        }
        if env.nonempty_sets.iter().any(|(ns, np)| expr_alpha_eq(s, in_prime, ns, *np))
            || env.proven_members.iter().any(|(_, ps, pp)| expr_alpha_eq(s, in_prime, ps, *pp))
        {
            return true;
        }
        match &*s.kind {
            ExprKind::SetEnum(es) => !es.is_empty(),
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => true,
            ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => true,
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => self.is_set_provably_nonempty(&args[0], in_prime, env, steps),
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                self.is_set_provably_nonempty(&args[0], in_prime, env, steps)
                    || self.is_set_provably_nonempty(&args[1], in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Times, args } if !args.is_empty() => {
                args.iter().all(|a| self.is_set_provably_nonempty(a, in_prime, env, steps))
            }
            ExprKind::Builtin { op: B::DotDot, args } if args.len() == 2 => {
                let sa = self.infer_expr(&args[0], in_prime, &self.var_shapes, env, steps);
                let sb = self.infer_expr(&args[1], in_prime, &self.var_shapes, env, steps);
                matches!((sa, sb), (Shape::Int(Some((_, ah))), Shape::Int(Some((bl, _)))) if ah <= bl)
            }
            ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 => {
                match self.infer_expr(&args[0], in_prime, &self.var_shapes, env, steps) {
                    Shape::Tuple(ts) => !ts.is_empty(),
                    Shape::Seq { min_len, .. } => min_len >= 1,
                    Shape::Record(fs) => !fs.is_empty(),
                    _ => false,
                }
            }
            ExprKind::SetMap { bounds, .. } => bounds.iter().all(|b| self.is_set_provably_nonempty(&b.set, in_prime, env, steps)),
            ExprKind::Const(c) => match self.consts.get(c) {
                Some(ConstInfo::Value(tlx_front::cfg::CfgValue::Set(es))) => !es.is_empty(),
                Some(ConstInfo::Subst(did)) => match &self.program.defs[did.idx()].kind {
                    DefKind::Op(body) => self.is_set_provably_nonempty(body, false, &CheckEnv::default(), steps),
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn choose_witness_exists(
        &self,
        vars: &BoundVars,
        set: &Expr,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        local_env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        if env.unreachable {
            return true;
        }
        match &*body.kind {
            ExprKind::Bool(true) => true,
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
                self.choose_witness_exists(vars, set, &args[0], allow_prime, in_prime, env, local_env, steps)
            }
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                let BoundVars::Many(ids) = vars else { return false };
                let [x] = ids.as_slice() else { return false };
                let target = if matches!(&*args[0].kind, ExprKind::Local(l) if *l == *x) && !expr_mentions_local(&args[1], *x) {
                    Some(&args[1])
                } else if matches!(&*args[1].kind, ExprKind::Local(l) if *l == *x) && !expr_mentions_local(&args[0], *x) {
                    Some(&args[0])
                } else {
                    None
                };
                target.is_some_and(|t| {
                    env.proven_members.iter().any(|(e, ps, pp)| expr_alpha_eq(t, in_prime, e, *pp) && expr_alpha_eq(set, in_prime, ps, *pp))
                })
            }
            ExprKind::Quant { kind: QuantKind::Forall, bounds, body: qbody } if bounds.len() == 1 => {
                if !expr_alpha_eq(&bounds[0].set, in_prime, set, in_prime) {
                    return false;
                }
                let (x_vars, u_vars): (&[LocalId], &[LocalId]) = match (vars, &bounds[0].vars) {
                    (BoundVars::Many(xs), BoundVars::Many(us)) if xs.len() == 1 && us.len() == 1 => (xs, us),
                    (BoundVars::Tuple(xs), BoundVars::Tuple(us)) if xs.len() == us.len() => (xs, us),
                    _ => return false,
                };
                if x_vars.iter().any(|x| u_vars.contains(x)) {
                    return false;
                }
                let inner = match &*qbody.kind {
                    ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => &args[0],
                    _ => qbody,
                };
                let ExprKind::Builtin { op: B::Le | B::Ge, args } = &*inner.kind else { return false };
                let [lhs, rhs] = args.as_slice() else { return false };
                let pairs: Vec<(LocalId, LocalId)> = x_vars.iter().copied().zip(u_vars.iter().copied()).collect();
                let check_dir = |kx: &Expr, ku: &Expr, steps: &mut usize| -> bool {
                    u_vars.iter().all(|&u| !expr_mentions_local(kx, u))
                        && x_vars.iter().all(|&x| !expr_mentions_local(ku, x))
                        && expr_alpha_eq_with_map(kx, in_prime, ku, in_prime, &pairs)
                        && self.check_expr(kx, allow_prime, in_prime, local_env, steps).is_some_and(|sh| is_int_shape(&sh))
                };
                check_dir(lhs, rhs, steps) || check_dir(rhs, lhs, steps)
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn compute_fix_set_bound(
        &self,
        init: &Expr,
        s_var: LocalId,
        step: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape)> {
        let (init_elem, init_card) = self.check_enumerable_set(init, allow_prime, in_prime, env, steps)?;
        let syn_upper: Option<u32> = outer_s_free_universe(step, s_var)
            .and_then(|u| self.check_enumerable_set(u, allow_prime, in_prime, env, steps))
            .and_then(|(_, uc)| init_card.checked_add(uc));
        let mut acc_elem = init_elem;
        let mut assumed_card = init_card;
        for _ in 0..6 {
            let mut step_env = env.clone();
            step_env.bind_local(s_var, Shape::Set { elem: Box::new(acc_elem.clone()), finite: true, max_card: Some(assumed_card) }, None);
            let (step_elem, _) = self.check_enumerable_set(step, allow_prime, in_prime, &step_env, steps)?;
            if !shapes_comparable(&acc_elem, &step_elem) {
                return None;
            }
            let next_elem = join_shape(&acc_elem, &step_elem);
            let univ_bound = shape_universe_size(&next_elem, self.groups);
            let bound = match (univ_bound, syn_upper) {
                (Some(a), Some(b)) => a.min(b),
                (Some(a), None) | (None, Some(a)) => a,
                (None, None) => return None,
            };
            if bound > MAX_FIX_SET_BOUND {
                return None;
            }
            if shape_leq(&step_elem, &acc_elem) && next_elem == acc_elem && bound <= assumed_card {
                if !shape_self_comparable(&acc_elem) || !shape_has_safe_set_cards(&acc_elem, self.groups) {
                    return None;
                }
                let final_shape = Shape::Set { elem: Box::new(acc_elem), finite: true, max_card: Some(bound) };
                let mut verify_env = env.clone();
                verify_env.bind_local(s_var, final_shape.clone(), None);
                self.check_enumerable_set(step, allow_prime, in_prime, &verify_env, steps)?;
                return Some((bound, final_shape));
            }
            acc_elem = next_elem;
            assumed_card = bound;
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn compute_iter_rec_info(
        &self,
        init: &Expr,
        x_var: LocalId,
        cond: &Expr,
        step: &Expr,
        base: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, Shape)> {
        let init_shape = self.check_expr(init, allow_prime, in_prime, env, steps)?;
        let seeds: Vec<Shape> = match &init_shape {
            Shape::Int(Some((lo, hi))) if *lo <= *hi && (*hi as i128 - *lo as i128) <= MAX_ITER_REC_STEPS as i128 => {
                (*lo..=*hi).map(|v| Shape::Int(Some((v, v)))).collect()
            }
            Shape::Str { groups: 0, unmoved: Some(ss) } if !ss.is_empty() && ss.len() <= MAX_ITER_REC_STEPS as usize => {
                ss.iter().map(|s| Shape::str_unmoved(BTreeSet::from([s.clone()]))).collect()
            }
            _ => vec![init_shape.clone()],
        };
        let mut max_fuel = 1u32;
        let mut res_shape = Shape::Bottom;
        let mut x_union = init_shape;
        for seed in seeds {
            let (fuel, out, seen_x) = self.simulate_iter_rec(seed, x_var, cond, step, base, allow_prime, in_prime, env, steps)?;
            max_fuel = max_fuel.max(fuel);
            res_shape = join_shape(&res_shape, &out);
            x_union = join_shape(&x_union, &seen_x);
        }
        Some((max_fuel, res_shape, x_union))
    }

    #[allow(clippy::too_many_arguments)]
    fn simulate_iter_rec(
        &self,
        seed: Shape,
        x_var: LocalId,
        cond: &Expr,
        step: &Expr,
        base: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, Shape)> {
        let mut cur = seed;
        let mut out = Shape::Bottom;
        let mut seen_x = cur.clone();
        for iter in 0..=MAX_ITER_REC_STEPS {
            let mut iter_env = env.clone();
            iter_env.bind_local(x_var, cur.clone(), None);
            if !self.check_form(cond, allow_prime, in_prime, &iter_env, steps) {
                return None;
            }
            let mut f_env = iter_env.clone();
            self.apply_negative_fact(cond, in_prime, &mut f_env);
            let b_shape = self.check_expr(base, allow_prime, in_prime, &f_env, steps)?;
            if !f_env.unreachable {
                out = join_shape(&out, &b_shape);
            }
            let mut t_env = iter_env.clone();
            self.apply_positive_fact(cond, in_prime, &mut t_env);
            if t_env.unreachable {
                return Some((iter + 1, out, seen_x));
            }
            if iter == MAX_ITER_REC_STEPS {
                return None;
            }
            let next_shape = self.check_expr(step, allow_prime, in_prime, &t_env, steps)?;
            if matches!(next_shape, Shape::Bottom) {
                return Some((iter + 1, out, seen_x));
            }
            seen_x = join_shape(&seen_x, &next_shape);
            cur = next_shape;
        }
        None
    }

    fn check_builtin(
        &self,
        e: &Expr,
        (op, args): (B, &[Expr]),
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        match (op, args) {
            (B::Prime, [a]) if allow_prime && !in_prime => self.check_expr(a, allow_prime, true, env, steps),
            (B::TLCEval, [a]) => self.check_expr(a, allow_prime, in_prime, env, steps),
            (
                B::Not
                | B::Implies
                | B::Equiv
                | B::Eq
                | B::Neq
                | B::In
                | B::NotIn
                | B::SubsetEq
                | B::Lt
                | B::Le
                | B::Gt
                | B::Ge
                | B::IsFiniteSet
                | B::IsInjective
                | B::IsABag
                | B::BagIn
                | B::SqSubseteq,
                _,
            ) => self.check_form(e, allow_prime, in_prime, env, steps).then_some(Shape::Bool),
            (B::Boolean, []) => Some(Shape::Set { elem: Box::new(Shape::Bool), finite: true, max_card: Some(2) }),
            (B::DotDot, [a, b]) => {
                let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
                let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
                match (sa, sb) {
                    (Shape::Int(Some((al, ah))), Shape::Int(Some((_bl, bh)))) => {
                        let max_card =
                            if bh < al { 0 } else { u32::try_from(bh as i128 - al as i128 + 1).ok().filter(|&v| v <= MAX_I32_U32)? };
                        let elem = if bh < al { Shape::Bottom } else { Shape::Int(Some((al, bh.max(ah)))) };
                        Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(max_card) })
                    }
                    (Shape::Int(Some((1, 1))), Shape::Int(None))
                        if self.allow_unbounded_seq_len
                            && matches!(&*b.kind, ExprKind::Builtin { op: B::Len, args } if args.len() == 1 && self.is_definitely_seq(&args[0], in_prime, env)) =>
                    {
                        Some(Shape::Set { elem: Box::new(Shape::Int(None)), finite: true, max_card: None })
                    }
                    _ => None,
                }
            }
            (B::Cup, [a, b]) => {
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                let (eb, cb) = self.check_enumerable_set(b, allow_prime, in_prime, env, steps)?;
                if !shapes_comparable(&ea, &eb) {
                    return None;
                }
                let joined = join_shape(&ea, &eb);
                let card = ca.checked_add(cb).or_else(|| shape_universe_size(&joined, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Set { elem: Box::new(joined), finite: true, max_card: Some(card) })
            }
            (B::Cap, [a, b]) => {
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                let (eb, cb) = self.check_enumerable_set(b, allow_prime, in_prime, env, steps)?;
                if !shapes_comparable(&ea, &eb)
                    || !self.check_membership(&ea, b, allow_prime, in_prime, env, steps)
                    || !self.check_membership(&eb, a, allow_prime, in_prime, env, steps)
                {
                    return None;
                }
                Some(Shape::Set { elem: Box::new(join_shape(&ea, &eb)), finite: true, max_card: Some(ca.min(cb)) })
            }
            (B::SetMinus, [a, b]) => {
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                let (eb, _) = self.check_enumerable_set(b, allow_prime, in_prime, env, steps)?;
                if !shapes_comparable(&ea, &eb) || !self.check_membership(&ea, b, allow_prime, in_prime, env, steps) {
                    return None;
                }
                Some(Shape::Set { elem: Box::new(ea), finite: true, max_card: Some(ca) })
            }
            (B::Subset, [a]) => {
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                if ca > 30 {
                    return None;
                }
                Some(Shape::Set {
                    elem: Box::new(Shape::Set { elem: Box::new(ea), finite: true, max_card: Some(ca) }),
                    finite: true,
                    max_card: Some(1u32 << ca),
                })
            }
            (B::KSubset, [k, a]) => {
                let Shape::Int(Some((kl, _))) = self.check_expr(k, allow_prime, in_prime, env, steps)? else { return None };
                if kl < 0 {
                    return None;
                }
                let (ea, ca) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                if ca > 30 {
                    return None;
                }
                Some(Shape::Set {
                    elem: Box::new(Shape::Set { elem: Box::new(ea), finite: true, max_card: Some(ca) }),
                    finite: true,
                    max_card: Some(1u32 << ca),
                })
            }
            (B::SelectSeq, [s, lam]) => {
                let ss = self.check_expr(s, allow_prime, in_prime, env, steps)?;
                let (elem, _, max_len) = seq_elem_bounds(&ss)?;
                let ExprKind::Lambda { params, body } = &*lam.kind else { return None };
                if params.len() != 1 {
                    return None;
                }
                let mut local_env = env.clone();
                local_env.bind_local(params[0], elem.clone(), None);
                if !self.check_form(body, allow_prime, in_prime, &local_env, steps) {
                    return None;
                }
                Some(Shape::Seq { elem: Box::new(elem), min_len: 0, max_len })
            }
            (B::Union, [a]) => {
                let (outer, oc) = self.check_enumerable_set(a, allow_prime, in_prime, env, steps)?;
                match outer {
                    Shape::Bottom => Some(Shape::Set { elem: Box::new(Shape::Bottom), finite: true, max_card: Some(0) }),
                    Shape::Set { elem, finite: true, max_card } => {
                        if !shape_self_comparable(&elem) || !shape_has_safe_set_cards(&elem, self.groups) {
                            return None;
                        }
                        let ic = max_card.or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                        let card = oc.checked_mul(ic).or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                        Some(Shape::Set { elem, finite: true, max_card: Some(card) })
                    }
                    _ => None,
                }
            }
            (B::Times, es) if es.len() >= 2 => {
                let mut parts = Vec::with_capacity(es.len());
                let mut card: Option<u32> = Some(1);
                for x in es {
                    let (e, c) = self.check_enumerable_set(x, allow_prime, in_prime, env, steps)?;
                    parts.push(e);
                    card = card.and_then(|a| a.checked_mul(c)).filter(|&v| v <= MAX_I32_U32);
                }
                let elem = Shape::Tuple(parts);
                let card = card.or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Set { elem: Box::new(elem), finite: true, max_card: Some(card) })
            }
            (B::Domain, [f]) => {
                let fs = self.check_expr(f, allow_prime, in_prime, env, steps)?;
                match domain_of_shape(&fs) {
                    Shape::Set { elem, finite: true, max_card } => {
                        let card = max_card.or_else(|| shape_universe_size(&elem, self.groups)).filter(|&v| v <= MAX_I32_U32)?;
                        Some(Shape::Set { elem, finite: true, max_card: Some(card) })
                    }
                    _ => None,
                }
            }
            (B::Cardinality, [s]) => {
                let (_, max_c) = self.check_enumerable_set(s, allow_prime, in_prime, env, steps)?;
                Some(Shape::Int(Some((0, max_c as i32))))
            }
            (B::Len, [s]) => match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                Shape::Bottom => Some(Shape::Bottom),
                Shape::Tuple(ts) => i32::try_from(ts.len()).ok().map(|n| Shape::Int(Some((n, n)))),
                Shape::Seq { min_len, max_len: Some(hi), .. } if hi <= MAX_I32_U32 => {
                    Some(Shape::Int(Some((min_len.min(MAX_I32_U32) as i32, hi as i32))))
                }
                Shape::Seq { .. } if self.allow_unbounded_seq_len => Some(Shape::Int(None)),
                _ => None,
            },
            (B::Append, [s, x]) => {
                let ex = self.check_expr(x, allow_prime, in_prime, env, steps)?;
                match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                    Shape::Tuple(mut ts) => {
                        ts.push(ex);
                        Some(Shape::Tuple(ts))
                    }
                    Shape::Seq { elem, min_len, max_len: Some(hi) } if hi < MAX_I32_U32 => {
                        let joined = join_shape(&elem, &ex);
                        if self.has_int_groups() && shape_contains_top(&joined) {
                            return None;
                        }
                        Some(Shape::Seq { elem: Box::new(joined), min_len: min_len.saturating_add(1), max_len: Some(hi + 1) })
                    }
                    _ => None,
                }
            }
            (B::Concat, [a, b]) => {
                let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
                let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
                match (sa, sb) {
                    (Shape::Tuple(mut ta), Shape::Tuple(tb)) => {
                        ta.extend(tb);
                        Some(Shape::Tuple(ta))
                    }
                    (a, b) => {
                        let (ea, lo1, hi1) = seq_elem_bounds(&a)?;
                        let (eb, lo2, hi2) = seq_elem_bounds(&b)?;
                        let joined = join_shape(&ea, &eb);
                        if self.has_int_groups() && shape_contains_top(&joined) {
                            return None;
                        }
                        let hi = hi1?.checked_add(hi2?).filter(|&v| v <= MAX_I32_U32)?;
                        Some(Shape::Seq { elem: Box::new(joined), min_len: lo1.saturating_add(lo2), max_len: Some(hi) })
                    }
                }
            }
            (B::Head, [s]) => match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                Shape::Tuple(ts) if !ts.is_empty() => Some(ts[0].clone()),
                Shape::Seq { elem, min_len, .. } if min_len >= 1 => Some(*elem),
                _ => None,
            },
            (B::Tail, [s]) => match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                Shape::Tuple(ts) if !ts.is_empty() => Some(Shape::Tuple(ts[1..].to_vec())),
                Shape::Seq { elem, min_len, max_len } if min_len >= 1 => {
                    Some(Shape::Seq { elem, min_len: min_len - 1, max_len: max_len.map(|m| m.saturating_sub(1)) })
                }
                _ => None,
            },
            (B::ColonGt, [k, v]) => {
                let ks = self.check_expr(k, allow_prime, in_prime, env, steps)?;
                let vs = self.check_expr(v, allow_prime, in_prime, env, steps)?;
                let exact_dom = match &*k.kind {
                    ExprKind::Num(_) => true,
                    ExprKind::Str(s) => !self.all_keys.contains_str(s),
                    _ => false,
                };
                Some(Shape::Func { dom: Box::new(ks), exact_dom, range: Box::new(vs), max_dom: Some(1) })
            }
            (B::AtAt, [a, b]) => {
                if let Some(sh) = self.try_closed_const_shape(e) {
                    return Some(sh);
                }
                let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
                let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
                let (da, ra, ca) = fn_dom_range(&sa)?;
                let (db, rb, cb) = fn_dom_range(&sb)?;
                if !shapes_comparable(&da, &db)
                    || !shape_self_comparable(&da)
                    || !shape_self_comparable(&db)
                    || !shape_has_safe_set_cards(&da, self.groups)
                    || !shape_has_safe_set_cards(&db, self.groups)
                {
                    return None;
                }
                let joined_dom = join_shape(&da, &db);
                let joined_ran = join_shape(&ra, &rb);
                if self.has_int_groups() && (shape_contains_top(&joined_dom) || shape_contains_top(&joined_ran)) {
                    return None;
                }
                let ca = ca.or_else(|| shape_universe_size(&da, self.groups));
                let cb = cb.or_else(|| shape_universe_size(&db, self.groups));
                let card = ca
                    .and_then(|x| cb.and_then(|y| x.checked_add(y)))
                    .or_else(|| shape_universe_size(&joined_dom, self.groups))
                    .filter(|&v| v <= MAX_I32_U32)?;
                Some(Shape::Func { dom: Box::new(joined_dom), exact_dom: false, range: Box::new(joined_ran), max_dom: Some(card) })
            }
            // Strict checked 32-bit signed arithmetic across all modes, plus
            // scoped mathematical Nat counter increments when certifying
            // threshold-counter/symmetry compositions.
            (B::Plus, [a, b]) => self
                .check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_add)
                .or_else(|| self.check_threshold_counter_add(a, b, allow_prime, in_prime, env, steps)),
            (B::Minus, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_sub),
            (B::Mul, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_mul),
            (B::Div, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_div_pos),
            (B::Mod, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_mod_pos),
            (B::Pow, [a, b]) => self.check_arith_bin((a, b), allow_prime, in_prime, env, steps, arith_pow),
            (B::Gcd, [a, b]) => {
                let Shape::Int(Some((al, _))) = self.check_expr(a, allow_prime, in_prime, env, steps)? else { return None };
                let Shape::Int(Some((bl, _))) = self.check_expr(b, allow_prime, in_prime, env, steps)? else { return None };
                (al > i32::MIN && bl > i32::MIN).then_some(Shape::Int(Some((0, i32::MAX))))
            }
            (B::Neg, [a]) => {
                let Shape::Int(Some((lo, hi))) = self.check_expr(a, allow_prime, in_prime, env, steps)? else { return None };
                Some(Shape::Int(Some(arith_neg(lo, hi)?)))
            }
            (B::SubSeq, [s, lo, hi]) => {
                let ss = self.check_expr(s, allow_prime, in_prime, env, steps)?;
                let (elem, min_len, max_len) = seq_elem_bounds(&ss)?;
                if self.has_int_groups() && shape_contains_top(&elem) {
                    return None;
                }
                let Shape::Int(Some((l_lo, _))) = self.check_expr(lo, allow_prime, in_prime, env, steps)? else { return None };
                let Shape::Int(Some((h_lo, h_hi))) = self.check_expr(hi, allow_prime, in_prime, env, steps)? else { return None };
                if l_lo > h_hi || (l_lo >= 1 && (h_hi as u32) <= min_len && h_lo >= 0) {
                    Some(Shape::Seq { elem: Box::new(elem), min_len: 0, max_len })
                } else {
                    None
                }
            }
            (B::FoldSet, [op_lam, base, set]) => self.check_fold_set(op_lam, base, set, allow_prime, in_prime, env, steps),
            (B::FoldFunction, [op_lam, base, fun]) => self.check_fold_function(op_lam, base, fun, allow_prime, in_prime, env, steps),
            (B::FoldFunctionOnSet, [op_lam, base, fun, indices]) => {
                self.check_fold_function_on_set(op_lam, base, fun, indices, allow_prime, in_prime, env, steps)
            }
            (B::MapThenFoldSet, [op_lam, base, f_lam, choose_lam, set, ..]) if args.len() == 5 || args.len() == 6 => {
                self.check_map_then_fold_set(op_lam, base, f_lam, choose_lam, set, args.get(5), allow_prime, in_prime, env, steps)
            }
            (B::FoldSeq, [op_lam, base, seq]) => {
                if self.is_definitely_seq(seq, in_prime, env) {
                    self.check_seq_fold(op_lam, base, seq, false, false, false, allow_prime, in_prime, env, steps)
                } else {
                    self.check_fold_function(op_lam, base, seq, allow_prime, in_prime, env, steps)
                }
            }
            (B::FoldLeft, [op_lam, base, seq]) => {
                self.check_seq_fold(op_lam, base, seq, false, false, true, allow_prime, in_prime, env, steps)
            }
            (B::FoldRight, [op_lam, seq, base]) => {
                self.check_seq_fold(op_lam, base, seq, true, false, false, allow_prime, in_prime, env, steps)
            }
            (B::FoldLeftDomain, [op_lam, base, seq]) => {
                self.check_seq_fold(op_lam, base, seq, false, true, true, allow_prime, in_prime, env, steps)
            }
            (B::FoldRightDomain, [op_lam, seq, base]) => {
                self.check_seq_fold(op_lam, base, seq, true, true, false, allow_prime, in_prime, env, steps)
            }
            _ => self.check_bag_builtin(op, args, allow_prime, in_prime, env, steps),
        }
    }

    /// Scoped strictly to certified relative-age projections: accepts
    /// `(stamp + d) cmp clock` / `clock cmp (stamp + d)` (or `stamp cmp clock`)
    /// where `clock` is the proven mathematical clock variable, `0 <= d <= i32::MAX / 2`,
    /// and `stamp` itself passes strict totality as an integer expression.
    fn check_age_deadline_cmp(&self, a: &Expr, b: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> bool {
        let Some(clock) = self.age_clock else {
            return false;
        };
        let is_clock = |e: &Expr| matches!(&*e.kind, ExprKind::Var(v) if *v == clock);
        let other = if is_clock(a) {
            b
        } else if is_clock(b) {
            a
        } else {
            return false;
        };
        let stamp = match &*other.kind {
            ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => match (&*args[0].kind, &*args[1].kind) {
                (_, ExprKind::Num(d)) if *d >= 0 && *d <= (i32::MAX / 2) as i128 => &args[0],
                (ExprKind::Num(d), _) if *d >= 0 && *d <= (i32::MAX / 2) as i128 => &args[1],
                _ => return false,
            },
            _ => other,
        };
        self.check_expr(stamp, allow_prime, in_prime, env, steps).is_some_and(|s| is_int_shape(&s))
    }

    /// Scoped strictly to certified threshold-counter/symmetry compositions:
    /// accepts `counter + d` / `d + counter` where `counter` is a proven
    /// mathematical Nat counter variable (or its map lookup / `@`) and `d` is
    /// a non-negative bounded integer constant. Returns `Shape::Int(None)` so
    /// the unbounded result cannot feed back into checked 32-bit arithmetic.
    fn check_threshold_counter_add(
        &self,
        a: &Expr,
        b: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        if self.threshold_counters.is_empty() || in_prime {
            return None;
        }
        let is_counter_read = |e: &Expr| -> bool {
            match &*e.kind {
                ExprKind::Var(v) => self.threshold_counters.contains(v),
                ExprKind::At => env.at_is_threshold_counter,
                ExprKind::FnApp { func, args } if args.len() == 1 => {
                    matches!(&*func.kind, ExprKind::Var(v) if self.threshold_counters.contains(v))
                }
                _ => false,
            }
        };
        for (ctr, delta) in [(a, b), (b, a)] {
            if !is_counter_read(ctr) {
                continue;
            }
            let Shape::Int(Some((lo, hi))) = self.check_expr(delta, allow_prime, in_prime, env, steps)? else {
                continue;
            };
            if lo < 0 || hi > i32::MAX / 2 {
                continue;
            }
            if self.check_expr(ctr, allow_prime, in_prime, env, steps).is_some_and(|s| is_int_shape(&s)) {
                return Some(Shape::Int(None));
            }
        }
        None
    }

    fn check_arith_bin(
        &self,
        (a, b): (&Expr, &Expr),
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
        op: fn((i32, i32), (i32, i32)) -> Option<(i32, i32)>,
    ) -> Option<Shape> {
        let sa = self.check_expr(a, allow_prime, in_prime, env, steps)?;
        let sb = self.check_expr(b, allow_prime, in_prime, env, steps)?;
        if matches!(sa, Shape::Bottom) || matches!(sb, Shape::Bottom) {
            return Some(Shape::Bottom);
        }
        let Shape::Int(Some(ba)) = sa else { return None };
        let Shape::Int(Some(bb)) = sb else { return None };
        Some(Shape::Int(Some(op(ba, bb)?)))
    }

    /// Recursive finite enumerability + verified `<= i32::MAX` cardinality bound.
    /// Explicitly rejects `Nat`, `Int`, `STRING`, `Seq(S)`, `SUBSET Nat`, `SUBSET (1..31)`,
    /// and any set whose cardinality is not bounded by `i32::MAX`.
    pub(super) fn check_enumerable_set(
        &self,
        s: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(Shape, u32)> {
        if *steps == 0 {
            return None;
        }
        match &*s.kind {
            ExprKind::Builtin { op: B::Nat | B::Int | B::StringSet | B::Seq, .. } => None,
            _ => match self.check_expr(s, allow_prime, in_prime, env, steps)? {
                Shape::Bottom => Some((Shape::Bottom, 0)),
                Shape::Set { elem, finite: true, max_card } => {
                    if !shape_self_comparable(&elem) || !shape_has_safe_set_cards(&elem, self.groups) {
                        return None;
                    }
                    let bound = max_card
                        .or_else(|| shape_universe_size(&elem, self.groups))
                        .or_else(|| {
                            (self.allow_unbounded_seq_len
                                && matches!(
                                    &*s.kind,
                                    ExprKind::Builtin { op: B::DotDot, args }
                                        if args.len() == 2
                                            && matches!(&*args[0].kind, ExprKind::Num(1))
                                            && matches!(&*args[1].kind, ExprKind::Builtin { op: B::Len, args: la } if la.len() == 1)
                                ))
                            .then_some(MAX_I32_U32)
                        })
                        .filter(|&v| v <= MAX_I32_U32)?;
                    Some((*elem, bound))
                }
                _ => None,
            },
        }
    }

    /// Check a quantifier domain. `\E S \in SUBSET X` (or `\A`) enumerates the
    /// powerset lazily at run time, so the domain is enumerable whenever `X` is
    /// finite and the powerset's own cardinality — an over-approximation of the
    /// model, and the reason `check_enumerable_set` caps `SUBSET` results — is
    /// not required here. Value-position `SUBSET` keeps the exact guard, so
    /// `Cardinality(SUBSET X)` still refuses when `2^|X|` would overflow.
    fn check_quant_domain(&self, s: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> Option<(Shape, u32)> {
        if let ExprKind::Builtin { op: B::Subset, args } = &*s.kind {
            if let [base] = args.as_slice() {
                let (elem, _) = self.check_enumerable_set(base, allow_prime, in_prime, env, steps)?;
                return Some((Shape::Set { elem: Box::new(elem), finite: true, max_card: None }, MAX_I32_U32));
            }
        }
        self.check_enumerable_set(s, allow_prime, in_prime, env, steps)
    }

    /// Check `x \in S` membership with exact runtime preconditions for each set
    /// constructor (matching `tlx-value/src/ops/member.rs`).
    fn check_membership(&self, val: &Shape, set: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> bool {
        match &*set.kind {
            ExprKind::Builtin { op: B::Nat | B::Int, args } if args.is_empty() => shapes_comparable(val, &Shape::Int(None)),
            ExprKind::Builtin { op: B::StringSet, args } if args.is_empty() => {
                shapes_comparable(val, &Shape::Str { groups: self.str_groups_mask(), unmoved: None })
            }
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => shapes_comparable(val, &Shape::Bool),
            ExprKind::Builtin { op: B::Seq, args } if args.len() == 1 => {
                if !is_seq_or_untyped_model(val) || self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps).is_none()
                {
                    return false;
                }
                self.check_seq_set_member(val, &args[0], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => {
                // `v \in SUBSET S` requires `v` to be a finitely enumerable Set with safe cardinality
                // (untyped model values and overflowing sets ERROR at runtime!).
                let Some(val_elem) = set_elem_of_shape_strict(val) else { return false };
                shape_has_safe_set_cards(val, self.groups) && self.check_membership(&val_elem, &args[0], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::KSubset, args } if args.len() == 2 => {
                if self.check_expr(set, allow_prime, in_prime, env, steps).is_none() {
                    return false;
                }
                let Some(val_elem) = set_elem_of_shape_strict(val) else { return false };
                shape_has_safe_set_cards(val, self.groups) && self.check_membership(&val_elem, &args[1], allow_prime, in_prime, env, steps)
            }
            ExprKind::SetFilter { bound, .. } => {
                self.check_expr(set, allow_prime, in_prime, env, steps).is_some()
                    && shape_has_safe_set_cards(val, self.groups)
                    && self.check_membership(val, &bound.set, allow_prime, in_prime, env, steps)
            }
            ExprKind::FnSet { domain, range } => {
                if !is_fn_like_or_untyped_model(val) {
                    return false;
                }
                let Some((dom, _)) = self.check_enumerable_set(domain, allow_prime, in_prime, env, steps) else { return false };
                if self.check_membership_domain_elem(range, allow_prime, in_prime, env, steps).is_none() {
                    return false;
                }
                self.check_fn_set_member(val, (&dom, range), allow_prime, in_prime, env, steps)
            }
            ExprKind::RecordSet(fs) => {
                if !is_record_or_empty_tuple_or_untyped_model(val) {
                    return false;
                }
                let mut sorted: BTreeMap<&str, &Expr> = BTreeMap::new();
                for (name, s) in fs {
                    if self.check_membership_domain_elem(s, allow_prime, in_prime, env, steps).is_none() {
                        return false;
                    }
                    sorted.insert(name.as_ref(), s);
                }
                self.check_record_set_member(val, &sorted, allow_prime, in_prime, env, steps)
            }
            ExprKind::If { cond, then, els } => {
                if !self.check_form(cond, allow_prime, in_prime, env, steps) {
                    return false;
                }
                let mut t_env = env.clone();
                self.apply_positive_fact(cond, in_prime, &mut t_env);
                if !self.check_membership(val, then, allow_prime, in_prime, &t_env, steps) {
                    return false;
                }
                let mut e_env = env.clone();
                self.apply_negative_fact(cond, in_prime, &mut e_env);
                self.check_membership(val, els, allow_prime, in_prime, &e_env, steps)
            }
            ExprKind::Case { arms, other } => {
                let Some(o) = other else { return false };
                arms.iter().all(|(c, b)| {
                    self.check_form(c, allow_prime, in_prime, env, steps)
                        && self.check_membership(val, b, allow_prime, in_prime, env, steps)
                }) && self.check_membership(val, o, allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
                self.check_membership(val, &args[0], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                // Eager union construction requires comparable element shapes across both operands.
                let Some(ea) = self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps) else {
                    return false;
                };
                let Some(eb) = self.check_membership_domain_elem(&args[1], allow_prime, in_prime, env, steps) else {
                    return false;
                };
                if !shapes_comparable(&ea, &eb) {
                    return false;
                }
                self.check_membership(val, &args[0], allow_prime, in_prime, env, steps)
                    && self.check_membership(val, &args[1], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Cap | B::SetMinus, args } if args.len() == 2 => {
                self.check_expr(set, allow_prime, in_prime, env, steps).is_some()
                    && shape_has_safe_set_cards(val, self.groups)
                    && self.check_membership(val, &args[0], allow_prime, in_prime, env, steps)
                    && self.check_membership(val, &args[1], allow_prime, in_prime, env, steps)
            }
            ExprKind::Builtin { op: B::Times, args } if args.len() >= 2 => {
                if !is_tuple_or_untyped_model(val) {
                    return false;
                }
                for a in args {
                    if self.check_membership_domain_elem(a, allow_prime, in_prime, env, steps).is_none() {
                        return false;
                    }
                }
                self.check_times_set_member(val, args, allow_prime, in_prime, env, steps)
            }
            _ => {
                // Only truly materialized sets (explicit enumerations, intervals, literal cfg sets,
                // and completed pre-state variables normalized by `to_state`) skip lazy-set
                // membership checks; freshly bound `Init` variables (`bound_vars == Some((false, _))`),
                // primed `Next` variables, `UNION`, `DOMAIN`, `Const(Subst)`, `Local`, and computed
                // expressions may still hold lazy sets during enumeration.
                let is_materialized = match &*set.kind {
                    ExprKind::SetEnum(_) | ExprKind::SetMap { .. } | ExprKind::Builtin { op: B::DotDot | B::Boolean, .. } => true,
                    ExprKind::Const(c) => matches!(self.consts.get(c), Some(ConstInfo::Value(_))),
                    ExprKind::CfgLiteral(v) => matches!(&**v, CfgValue::Set(_)),
                    _ if !in_prime && !matches!(env.bound_vars, Some((false, _))) && is_prestate_var_projection(set) => true,
                    _ => false,
                };
                match self.check_enumerable_set(set, allow_prime, in_prime, env, steps) {
                    Some((elem, _)) => {
                        if !is_materialized
                            && (shape_may_contain_lazy_strict(&elem) || !shape_safe_for_lazy_membership(val, &elem, self.groups))
                        {
                            return false;
                        }
                        shapes_comparable(val, &elem) && shape_has_safe_set_cards(val, self.groups)
                    }
                    None => false,
                }
            }
        }
    }

    fn check_seq_set_member(
        &self,
        val: &Shape,
        range_expr: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match val {
            Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
            Shape::Tuple(ts) => ts.iter().all(|t| self.check_membership(t, range_expr, allow_prime, in_prime, env, steps)),
            Shape::Seq { elem, .. } => self.check_membership(elem, range_expr, allow_prime, in_prime, env, steps),
            Shape::Union(us) if !us.is_empty() => {
                us.iter().all(|u| self.check_seq_set_member(u, range_expr, allow_prime, in_prime, env, steps))
            }
            _ => false,
        }
    }

    fn check_fn_set_member(
        &self,
        val: &Shape,
        (dom, range_expr): (&Shape, &Expr),
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match val {
            Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
            Shape::Union(us) if !us.is_empty() => {
                us.iter().all(|u| self.check_fn_set_member(u, (dom, range_expr), allow_prime, in_prime, env, steps))
            }
            _ => {
                let Some((vdom, vrng, _)) = fn_dom_range(val) else { return false };
                shapes_comparable(&vdom, dom)
                    && shape_has_safe_set_cards(&vdom, self.groups)
                    && shape_has_safe_set_cards(dom, self.groups)
                    && self.check_membership(&vrng, range_expr, allow_prime, in_prime, env, steps)
            }
        }
    }

    fn check_times_set_member(
        &self,
        val: &Shape,
        factors: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match val {
            Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
            Shape::Tuple(ts) => {
                ts.len() != factors.len()
                    || ts.iter().zip(factors).all(|(t, f)| self.check_membership(t, f, allow_prime, in_prime, env, steps))
            }
            Shape::Union(us) if !us.is_empty() => {
                us.iter().all(|u| self.check_times_set_member(u, factors, allow_prime, in_prime, env, steps))
            }
            _ => false,
        }
    }

    /// Check `val \in [f1 : S1, ...]` in exact runtime field order (`member.rs:138-148`):
    /// when field counts match, the runtime evaluates `member(r[k], S[k])` for every
    /// matching prefix field before stopping at the first differing field name.
    fn check_record_set_member(
        &self,
        val: &Shape,
        sorted_fields: &BTreeMap<&str, &Expr>,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        match val {
            Shape::Bottom | Shape::Model { mv_type: MvType::Untyped, .. } => true,
            Shape::Tuple(ts) => ts.is_empty(),
            Shape::Union(us) if !us.is_empty() => {
                us.iter().all(|u| self.check_record_set_member(u, sorted_fields, allow_prime, in_prime, env, steps))
            }
            Shape::Record(r) => {
                if r.len() != sorted_fields.len() {
                    return true;
                }
                // Runtime records iterate `Sym`s in intern order, so any shared field may be
                // checked before a differing field name is reached.
                for (name, v_shape) in r {
                    if let Some(&s_expr) = sorted_fields.get(name.as_ref()) {
                        if !self.check_membership(v_shape, s_expr, allow_prime, in_prime, env, steps) {
                            return false;
                        }
                    }
                }
                true
            }
            _ => false,
        }
    }

    fn check_membership_domain_elem(
        &self,
        set: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        match &*set.kind {
            ExprKind::Builtin { op: B::Nat, args } if args.is_empty() => Some(Shape::Int(Some((0, i32::MAX)))),
            ExprKind::Builtin { op: B::Int, args } if args.is_empty() => Some(Shape::Int(None)),
            ExprKind::Builtin { op: B::StringSet, args } if args.is_empty() => {
                Some(Shape::Str { groups: self.str_groups_mask(), unmoved: None })
            }
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => Some(Shape::Bool),
            ExprKind::Builtin { op: B::Seq, args } if args.len() == 1 => {
                let elem = self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps)?;
                Some(Shape::Seq { elem: Box::new(elem), min_len: 0, max_len: None })
            }
            ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => {
                let finite = self.check_enumerable_set(&args[0], allow_prime, in_prime, env, steps).is_some();
                let elem = self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps)?;
                Some(Shape::Set { elem: Box::new(elem), finite, max_card: None })
            }
            ExprKind::FnSet { domain, range } => {
                let (dom, _) = self.check_enumerable_set(domain, allow_prime, in_prime, env, steps)?;
                let rng = self.check_membership_domain_elem(range, allow_prime, in_prime, env, steps)?;
                Some(Shape::Func { dom: Box::new(dom), exact_dom: false, range: Box::new(rng), max_dom: None })
            }
            ExprKind::RecordSet(fs) => {
                let mut map = BTreeMap::new();
                for (name, s) in fs {
                    map.insert(name.clone(), self.check_membership_domain_elem(s, allow_prime, in_prime, env, steps)?);
                }
                Some(Shape::Record(map))
            }
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                let a = self.check_membership_domain_elem(&args[0], allow_prime, in_prime, env, steps)?;
                let b = self.check_membership_domain_elem(&args[1], allow_prime, in_prime, env, steps)?;
                if !shapes_comparable(&a, &b) {
                    return None;
                }
                Some(join_shape(&a, &b))
            }
            ExprKind::Builtin { op: B::Times, args } if args.len() >= 2 => {
                let mut parts = Vec::with_capacity(args.len());
                for a in args {
                    parts.push(self.check_membership_domain_elem(a, allow_prime, in_prime, env, steps)?);
                }
                Some(Shape::Tuple(parts))
            }
            _ => self.check_enumerable_set(set, allow_prime, in_prime, env, steps).map(|(elem, _)| elem),
        }
    }
}

fn is_prestate_var_projection(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Var(_) => true,
        ExprKind::Field { record, .. } => is_prestate_var_projection(record),
        ExprKind::FnApp { func, .. } => is_prestate_var_projection(func),
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => is_prestate_var_projection(&args[0]),
        _ => false,
    }
}

fn outer_s_free_universe(step: &Expr, s_var: LocalId) -> Option<&Expr> {
    match &*step.kind {
        ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => outer_s_free_universe(&args[0], s_var),
        ExprKind::SetFilter { bound, .. } => outer_s_free_universe(&bound.set, s_var),
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => outer_s_free_universe(&args[0], s_var),
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
            outer_s_free_universe(&args[0], s_var).or_else(|| outer_s_free_universe(&args[1], s_var))
        }
        _ => (!expr_mentions_local(step, s_var)).then_some(step),
    }
}

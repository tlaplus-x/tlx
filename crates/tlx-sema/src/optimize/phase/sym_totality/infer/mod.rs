//! State-variable fixed-point shape inference and constant shape queries for
//! `TotalityChecker`.

mod bool_tag;
mod expr;
mod phase_shape;
mod post_bounds;
mod work;

pub(super) use bool_tag::BoolTagMap;
pub(super) use expr::collect_rec_call_args;
pub(super) use phase_shape::PhaseShapeMap;
pub(super) use work::InferenceWork;

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_front::cfg::CfgValue;

use super::super::SymGroupKind;
use super::progress::{apply_progress_bound, infer_progress_bounds, merge_progress_bounds, seed_progress_bound, ProgressBound};
use super::shape::*;
use super::{CheckEnv, ConstInfo, MvType, Shape, TotalityChecker, MAX_STEPS, MAX_STR_SET, MAX_UNMOVED_SET};
use crate::{builtins::Builtin as B, hir::*};

const MAX_INIT_ROUNDS: usize = 16;
const MAX_NEXT_ROUNDS: usize = 40;
const WIDEN_ROUND: usize = 24;
const HARD_WIDEN_ROUND: usize = 34;
const MAX_PROGRESS_PASSES: usize = 4;

impl<'a> TotalityChecker<'a> {
    // ---- Fixed-point shape inference (Init + Next with verified post-fixed-point closure) ----

    pub(super) fn infer_and_store_shapes(&mut self, init: &Expr, next: &Expr) {
        let mut cur = self.infer_var_shapes(init, next);
        let tags = bool_tag::infer_bool_tag_shapes(self, init, next, &cur);
        if !tags.is_empty() {
            self.bool_tags = tags;
            let tightened = self.infer_var_shapes(init, next);
            if !tightened.iter().any(|s| matches!(s, Shape::Top)) {
                cur = tightened;
            } else {
                self.bool_tags.clear();
            }
        }
        let phase_shapes = phase_shape::infer_phase_var_shapes(self, init, next, &cur);
        if !phase_shapes.is_empty() {
            let old_tops = cur.iter().filter(|s| shape_contains_top(s)).count();
            self.phase_var_shapes = phase_shapes;
            let tightened = self.infer_var_shapes(init, next);
            let new_tops = tightened.iter().filter(|s| shape_contains_top(s)).count();
            if new_tops <= old_tops {
                cur = tightened;
            } else {
                self.phase_var_shapes.clear();
            }
        }
        let (phase_ints, flagged) = super::progress::infer_phase_correlations(self, init, next, &cur);
        self.phase_int_bounds = phase_ints;
        if !flagged.is_empty() {
            let old_tops = cur.iter().filter(|s| shape_contains_top(s)).count();
            self.flagged_map_bounds = flagged;
            let tightened = self.infer_var_shapes(init, next);
            let new_tops = tightened.iter().filter(|s| shape_contains_top(s)).count();
            if new_tops <= old_tops {
                cur = tightened;
            } else {
                self.flagged_map_bounds.clear();
            }
        }
        self.var_shapes = cur;
    }

    pub(super) fn infer_var_shapes(&self, init: &Expr, next: &Expr) -> Vec<Shape> {
        let n = self.program.vars.len();
        if n == 0 {
            return Vec::new();
        }
        let Some(init_shapes) = self.run_init_fixpoint(init, n) else {
            return vec![Shape::Top; n];
        };

        // Bounded outer fixed-point loop interleaving Next shape inference with
        // Init+Next-only finite-progress bounds; stops as soon as shapes and
        // progress bounds stabilize.
        let mut prog_bounds: Vec<Option<ProgressBound>> = vec![None; n];
        let mut cur = init_shapes.clone();
        for _ in 0..MAX_PROGRESS_PASSES {
            let (next_cur, converged) = self.run_next_fixpoint(next, &init_shapes, &prog_bounds);
            let Some(next_cur) = next_cur else {
                return vec![Shape::Top; n];
            };
            cur = next_cur;
            if !converged {
                if prog_bounds.iter().any(Option::is_some) {
                    return vec![Shape::Top; n];
                }
                break;
            }
            let discovered = infer_progress_bounds(self, init, next, &init_shapes, &cur);
            let merged = merge_progress_bounds(&prog_bounds, &discovered);
            if merged == prog_bounds {
                break;
            }
            prog_bounds = merged;
        }

        // Explicit post-fixed-point closure verification: if any variable still
        // grows in one step of Init or Next (modulo proven progress bounds),
        // discard all unverified bounds and fall back to `Top`.
        if !self.verify_post_fixpoint(init, next, &cur, &prog_bounds) {
            return vec![Shape::Top; n];
        }
        cur
    }

    pub(super) fn run_init_fixpoint(&self, init: &Expr, n: usize) -> Option<Vec<Shape>> {
        let mut cur = vec![Shape::Bottom; n];
        for _ in 0..MAX_INIT_ROUNDS {
            let mut next_img = vec![Shape::Bottom; n];
            let mut steps = MAX_STEPS;
            self.collect_assignments(init, false, &cur, &CheckEnv::default(), &mut next_img, &mut steps);
            if steps == 0 {
                return None;
            }
            let joined: Vec<Shape> = cur.iter().zip(&next_img).map(|(a, b)| cap_shape(join_shape(a, b))).collect();
            if joined == cur {
                // Any variable still `Bottom` after Init was never assigned -> sound fallback `Top`.
                for s in &mut cur {
                    if matches!(s, Shape::Bottom) {
                        *s = Shape::Top;
                    }
                }
                return Some(cur);
            }
            cur = joined;
        }
        None
    }

    fn run_next_fixpoint(&self, next: &Expr, init_shapes: &[Shape], prog_bounds: &[Option<ProgressBound>]) -> (Option<Vec<Shape>>, bool) {
        let n = init_shapes.len();
        let thresholds = self.collect_int_thresholds(next, init_shapes);
        let mut cur: Vec<Shape> = init_shapes
            .iter()
            .zip(prog_bounds)
            .map(|(s, b)| b.as_ref().map_or_else(|| s.clone(), |pb| seed_progress_bound(s, pb)))
            .collect();
        for round in 0..MAX_NEXT_ROUNDS {
            let mut next_img = vec![Shape::Bottom; n];
            let mut steps = MAX_STEPS;
            self.collect_assignments(next, true, &cur, &CheckEnv::default(), &mut next_img, &mut steps);
            if steps == 0 {
                return (None, false);
            }
            let mut joined: Vec<Shape> = cur
                .iter()
                .zip(&next_img)
                .enumerate()
                .map(|(i, (a, b))| {
                    let j = cap_shape(join_shape(a, b));
                    prog_bounds[i].as_ref().map_or(j.clone(), |pb| apply_progress_bound(&j, pb))
                })
                .collect();
            if round >= WIDEN_ROUND {
                let active_thresholds: &[i32] = if round < HARD_WIDEN_ROUND { &thresholds } else { &[] };
                for (i, (old, new)) in cur.iter().zip(&mut joined).enumerate() {
                    if old != new {
                        let w = widen_diff_with_thresholds(old, new, active_thresholds);
                        *new = prog_bounds[i].as_ref().map_or(w.clone(), |pb| apply_progress_bound(&w, pb));
                    }
                }
            }
            if joined == cur {
                return (Some(cur), true);
            }
            cur = joined;
        }
        (Some(cur), false)
    }

    fn verify_post_fixpoint(&self, init: &Expr, next: &Expr, cur: &[Shape], prog_bounds: &[Option<ProgressBound>]) -> bool {
        let n = cur.len();
        let mut verify_init = vec![Shape::Bottom; n];
        let mut verify_next = vec![Shape::Bottom; n];
        let mut steps = MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        self.collect_assignments(init, false, cur, &CheckEnv::default(), &mut verify_init, &mut steps);
        self.collect_assignments(next, true, cur, &CheckEnv::default(), &mut verify_next, &mut steps);
        if steps == 0 || self.inference_work.exceeded() {
            return false;
        }
        for i in 0..n {
            let next_checked =
                prog_bounds[i].as_ref().map_or_else(|| verify_next[i].clone(), |pb| apply_progress_bound(&verify_next[i], pb));
            if !shape_leq(&verify_init[i], &cur[i]) || !shape_leq(&next_checked, &cur[i]) {
                return false;
            }
        }
        true
    }

    pub(super) fn collect_assignments(&self, e: &Expr, primed: bool, vars: &[Shape], env: &CheckEnv, out: &mut [Shape], steps: &mut usize) {
        let _scope = self.inference_work.enter(*steps);
        if self.inference_work.exceeded() {
            *steps = 0;
            return;
        }
        if *steps == 0 || env.unreachable {
            return;
        }
        if !self.inference_work.step() {
            *steps = 0;
            return;
        }
        *steps -= 1;
        match &*e.kind {
            ExprKind::And(es) => {
                if primed && es.len() >= 2 && post_bounds::has_post_primed_constraint(es) {
                    let mut sub_out = vec![Shape::Bottom; out.len()];
                    let Some(local_env) = self.collect_and_assignments(es, primed, vars, env, &mut sub_out, steps) else {
                        return;
                    };
                    self.clamp_primed_post_constraints(es, vars, &local_env, &mut sub_out, steps);
                    if *steps == 0 || self.inference_work.exceeded() {
                        *steps = 0;
                        return;
                    }
                    for (dst, src) in out.iter_mut().zip(&sub_out) {
                        if !matches!(src, Shape::Bottom) {
                            *dst = cap_shape(join_shape(dst, src));
                        }
                    }
                } else {
                    let _ = self.collect_and_assignments(es, primed, vars, env, out, steps);
                }
            }
            ExprKind::Or(es) => {
                for item in es {
                    self.collect_assignments(item, primed, vars, env, out, steps);
                    if *steps == 0 || self.inference_work.exceeded() {
                        break;
                    }
                }
            }
            ExprKind::If { cond, then, els } => {
                let mut t_env = env.clone();
                if !self.apply_fact_with_vars_checked(cond, true, false, vars, &mut t_env, steps) {
                    return;
                }
                self.collect_assignments(then, primed, vars, &t_env, out, steps);
                if *steps == 0 || self.inference_work.exceeded() {
                    if self.inference_work.exceeded() {
                        *steps = 0;
                    }
                    return;
                }
                let mut e_env = env.clone();
                if !self.apply_fact_with_vars_checked(cond, false, false, vars, &mut e_env, steps) {
                    return;
                }
                self.collect_assignments(els, primed, vars, &e_env, out, steps);
            }
            ExprKind::Case { arms, other } => {
                let mut rem_env = env.clone();
                for (cond, body) in arms {
                    let mut arm_env = rem_env.clone();
                    if !self.apply_fact_with_vars_checked(cond, true, false, vars, &mut arm_env, steps) {
                        return;
                    }
                    self.collect_assignments(body, primed, vars, &arm_env, out, steps);
                    if *steps == 0 || !self.apply_fact_with_vars_checked(cond, false, false, vars, &mut rem_env, steps) {
                        return;
                    }
                }
                if let Some(o) = other {
                    self.collect_assignments(o, primed, vars, &rem_env, out, steps);
                }
            }
            ExprKind::Quant { kind: QuantKind::Exists | QuantKind::Forall, bounds, body } => {
                let mut local_env = env.clone();
                if !self.bind_quant_bounds(bounds, false, vars, &mut local_env, steps) {
                    return;
                }
                self.collect_assignments(body, primed, vars, &local_env, out, steps);
            }
            ExprKind::Builtin { op: B::Implies, args } if args.len() == 2 => {
                // `Enumerator::implies` tests `args[0]` and executes `args[1]` as an action.
                let mut local_env = env.clone();
                if !self.apply_fact_with_vars_checked(&args[0], true, false, vars, &mut local_env, steps) {
                    return;
                }
                self.collect_assignments(&args[1], primed, vars, &local_env, out, steps);
            }
            ExprKind::BoxAction { action, sub } if primed => {
                self.collect_assignments(action, primed, vars, env, out, steps);
                self.collect_unchanged(sub, vars, out);
            }
            ExprKind::AngleAction { action, .. } if primed => {
                self.collect_assignments(action, primed, vars, env, out, steps);
            }
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                if let Some(v) = target_var(&args[0], primed) {
                    let s = self.infer_expr(&args[1], false, vars, env, steps);
                    out[v.idx()] = cap_shape(join_shape(&out[v.idx()], &s));
                } else if let Some(v) = target_var(&args[1], primed) {
                    let s = self.infer_expr(&args[0], false, vars, env, steps);
                    out[v.idx()] = cap_shape(join_shape(&out[v.idx()], &s));
                } else if self.may_hide_target(&args[0], primed, env) {
                    out.fill(Shape::Top);
                }
            }
            ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
                if let Some(v) = target_var(&args[0], primed) {
                    let s = self.infer_set_elem(&args[1], false, vars, env, steps);
                    out[v.idx()] = cap_shape(join_shape(&out[v.idx()], &s));
                } else if self.may_hide_target(&args[0], primed, env) {
                    out.fill(Shape::Top);
                }
            }
            ExprKind::Builtin { op: B::SubsetEq, args } if args.len() == 2 => {
                if let Some(v) = target_var(&args[0], primed) {
                    let (elem, finite, max_card) = self.infer_set_info(&args[1], false, vars, env, steps);
                    let s = if finite { Shape::Set { elem: Box::new(elem), finite: true, max_card } } else { Shape::Top };
                    out[v.idx()] = cap_shape(join_shape(&out[v.idx()], &s));
                } else if self.may_hide_target(&args[0], primed, env) {
                    out.fill(Shape::Top);
                }
            }
            ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                self.collect_unchanged(&args[0], vars, out);
            }
            // Fail closed on remaining action constructs that `Enumerator::go_inner` can execute
            // to assign variables (`A \cdot B`, unexpanded `LET`/`Apply`, lazy `FnApp`, by-name `Local`).
            ExprKind::Builtin { op: B::Compose, .. } if primed => out.fill(Shape::Top),
            ExprKind::Let { .. } | ExprKind::Apply { .. } => out.fill(Shape::Top),
            ExprKind::FnApp { func, .. }
                if matches!(&*func.kind, ExprKind::Apply { .. } | ExprKind::Let { .. })
                    || (matches!(&*func.kind, ExprKind::FnConstruct { .. }) && self.fn_construct_may_assign(func, primed))
                    || matches!(&*func.kind, ExprKind::Local(l) if !env.locals.contains_key(l)) =>
            {
                out.fill(Shape::Top);
            }
            ExprKind::Local(l) if !env.locals.contains_key(l) => out.fill(Shape::Top),
            _ => {}
        }
        if self.inference_work.exceeded() {
            *steps = 0;
        }
    }

    fn collect_and_assignments(
        &self,
        es: &[Expr],
        primed: bool,
        vars: &[Shape],
        env: &CheckEnv,
        out: &mut [Shape],
        steps: &mut usize,
    ) -> Option<CheckEnv> {
        let mut local_env = env.clone();
        for (idx, item) in es.iter().enumerate() {
            self.collect_assignments(item, primed, vars, &local_env, out, steps);
            if *steps == 0
                || self.inference_work.exceeded()
                || (idx + 1 < es.len() && !self.apply_fact_with_vars_checked(item, true, false, vars, &mut local_env, steps))
            {
                if self.inference_work.exceeded() {
                    *steps = 0;
                }
                return None;
            }
        }
        Some(local_env)
    }

    fn collect_unchanged(&self, arg: &Expr, vars: &[Shape], out: &mut [Shape]) {
        match &*arg.kind {
            ExprKind::Var(v) => out[v.idx()] = join_shape(&out[v.idx()], &vars[v.idx()]),
            ExprKind::Tuple(es) => {
                for e in es {
                    self.collect_unchanged(e, vars, out);
                }
            }
            _ => {}
        }
    }

    fn bind_quant_bounds(&self, bounds: &[Bound], in_prime: bool, vars: &[Shape], env: &mut CheckEnv, steps: &mut usize) -> bool {
        for b in bounds {
            let elem = self.infer_set_elem(&b.set, in_prime, vars, env, steps);
            if self.inference_work.exceeded() {
                *steps = 0;
                return false;
            }
            if matches!(elem, Shape::Bottom) {
                return false;
            }
            match &b.vars {
                BoundVars::Many(ids) => {
                    for &id in ids {
                        env.bind_local(id, elem.clone(), None);
                    }
                }
                BoundVars::Tuple(ids) => {
                    if let Some(parts) = extract_exact_tuple_arity(&elem, ids.len()) {
                        for (&id, p) in ids.iter().zip(parts) {
                            env.bind_local(id, p, None);
                        }
                    } else {
                        for &id in ids {
                            env.bind_local(id, Shape::Top, None);
                        }
                    }
                }
            }
        }
        true
    }

    // ---- Constant & static set shape queries ----

    /// True iff `e` is a closed pure expression whose referenced `Const` leaves
    /// are strictly `.cfg` values or pure builtins (never `ConstInfo::Subst`
    /// targeting a state-dependent definition), so evaluating `e` cannot read or
    /// assign any state variable.
    fn is_stateless_closed_expr(&self, e: &Expr) -> bool {
        if !super::super::equiv_sym::const_eval::is_closed_expr(e) {
            return false;
        }
        fn consts_stateless(consts: &std::collections::BTreeMap<ConstId, ConstInfo<'_>>, e: &Expr) -> bool {
            if let ExprKind::Const(c) = &*e.kind {
                return matches!(consts.get(c), Some(ConstInfo::Value(_) | ConstInfo::Builtin(_)));
            }
            let mut ok = true;
            crate::visit::children(e, &mut |child| {
                if ok {
                    ok = consts_stateless(consts, child);
                }
            });
            ok
        }
        consts_stateless(&self.consts, e)
    }

    /// True iff executing a `FnConstruct` body through `Enumerator::fn_app` in
    /// action position could assign any target variable (`Init` when `!primed`,
    /// `Next` when `primed`). Prime-free state-dependent helper functions (such
    /// as `CanServiceCall[e, c]`) can never assign primed variables during `Next`.
    fn fn_construct_may_assign(&self, func: &Expr, primed: bool) -> bool {
        if self.is_stateless_closed_expr(func) {
            return false;
        }
        if !primed {
            return true;
        }
        fn contains_prime_or_unexpanded(e: &Expr) -> bool {
            match &*e.kind {
                ExprKind::Apply { .. }
                | ExprKind::Let { .. }
                | ExprKind::InstVar { .. }
                | ExprKind::BoxAction { .. }
                | ExprKind::AngleAction { .. } => return true,
                ExprKind::Builtin { op: B::Prime | B::Unchanged | B::Compose | B::Enabled, .. } => return true,
                _ => {}
            }
            let mut found = false;
            crate::visit::children(e, &mut |c| {
                if !found {
                    found = contains_prime_or_unexpanded(c);
                }
            });
            found
        }
        contains_prime_or_unexpanded(func)
    }

    pub(super) fn try_closed_const_shape(&self, e: &Expr) -> Option<Shape> {
        let val = super::super::equiv_sym::const_eval::eval_stabilized_closed_const(
            self.groups,
            self.all_keys,
            &|cid| match self.consts.get(&cid) {
                Some(ConstInfo::Value(v)) => Some(*v),
                _ => None,
            },
            self.const_oracle,
            self.subgroup_generators,
            e,
        )?;
        super::super::equiv_sym::const_eval::const_val_to_shape(&val, self.groups)
    }

    pub(super) fn exact_int_group_cfg_set(&self, es: &[CfgValue]) -> Option<usize> {
        if !self.has_int_groups() || es.is_empty() {
            return None;
        }
        let mut ints = BTreeSet::new();
        for v in es {
            let CfgValue::Int(n) = v else { return None };
            let k = i32::try_from(*n).ok()?;
            ints.insert(k);
        }
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == SymGroupKind::Int && g.int_key_set == ints {
                return Some(gi);
            }
        }
        None
    }

    pub(super) fn exact_int_group_set_expr(&self, es: &[Expr]) -> Option<usize> {
        if !self.has_int_groups() || es.is_empty() {
            return None;
        }
        let mut ints = BTreeSet::new();
        for e in es {
            let k = self.const_exact_i32(e)?;
            ints.insert(k);
        }
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == SymGroupKind::Int && g.int_key_set == ints {
                return Some(gi);
            }
        }
        None
    }

    pub(super) fn cfg_value_shape(&self, v: &CfgValue) -> Shape {
        match v {
            CfgValue::Bool(_) => Shape::Bool,
            CfgValue::Int(n) => i32::try_from(*n).map_or(Shape::Top, |k| Shape::Int(Some((k, k)))),
            CfgValue::Str(s) => self.str_atom_shape(s),
            CfgValue::ModelValue(m) => self.model_atom_shape(m),
            CfgValue::Tuple(es) => Shape::tuple(es.iter().map(|x| self.cfg_value_shape(x)).collect()),
            CfgValue::Set(es) => {
                if let Some(gi) = self.exact_int_group_cfg_set(es) {
                    return Shape::Set {
                        elem: Box::new(Shape::IntKey { groups: 1u16 << gi }),
                        finite: true,
                        max_card: u32::try_from(self.groups[gi].int_keys.len()).ok(),
                    };
                }
                let mut elem = Shape::Bottom;
                for x in es {
                    elem = join_shape(&elem, &self.cfg_value_shape(x));
                }
                Shape::Set { elem: Box::new(elem), finite: true, max_card: u32::try_from(es.len()).ok() }
            }
        }
    }

    pub(super) fn const_exact_i32(&self, e: &Expr) -> Option<i32> {
        let mut steps = 64usize;
        self.const_exact_i32_inner(e, &mut Vec::new(), 0, &mut steps)
    }

    fn const_exact_i32_inner(&self, e: &Expr, seen: &mut Vec<ConstId>, depth: usize, steps: &mut usize) -> Option<i32> {
        if depth >= 32 || *steps == 0 {
            return None;
        }
        *steps -= 1;
        match &*e.kind {
            ExprKind::Num(n) => i32::try_from(*n).ok(),
            ExprKind::CfgLiteral(v) => match &**v {
                CfgValue::Int(n) => i32::try_from(*n).ok(),
                _ => None,
            },
            ExprKind::Const(c) => match self.consts.get(c)? {
                ConstInfo::Value(CfgValue::Int(n)) => i32::try_from(*n).ok(),
                ConstInfo::Subst(def_id) => {
                    if seen.contains(c) {
                        return None;
                    }
                    seen.push(*c);
                    let res = match &self.program.defs[def_id.idx()].kind {
                        DefKind::Op(body) => self.const_exact_i32_inner(body, seen, depth + 1, steps),
                        _ => None,
                    };
                    seen.pop();
                    res
                }
                _ => None,
            },
            ExprKind::Builtin { op: B::Neg, args } if args.len() == 1 => {
                self.const_exact_i32_inner(&args[0], seen, depth + 1, steps)?.checked_neg()
            }
            ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => {
                let a = self.const_exact_i32_inner(&args[0], seen, depth + 1, steps)?;
                let b = self.const_exact_i32_inner(&args[1], seen, depth + 1, steps)?;
                a.checked_add(b)
            }
            ExprKind::Builtin { op: B::Minus, args } if args.len() == 2 => {
                let a = self.const_exact_i32_inner(&args[0], seen, depth + 1, steps)?;
                let b = self.const_exact_i32_inner(&args[1], seen, depth + 1, steps)?;
                a.checked_sub(b)
            }
            ExprKind::Builtin { op: B::Mul, args } if args.len() == 2 => {
                let a = self.const_exact_i32_inner(&args[0], seen, depth + 1, steps)?;
                let b = self.const_exact_i32_inner(&args[1], seen, depth + 1, steps)?;
                a.checked_mul(b)
            }
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => self.const_exact_i32_inner(&args[0], seen, depth + 1, steps),
            _ => None,
        }
    }

    fn cfg_set_is_exact(&self, es: &[CfgValue]) -> bool {
        if es.is_empty() {
            return true;
        }
        if self.exact_int_group_cfg_set(es).is_some() {
            return true;
        }
        let mut bools = [false; 2];
        let mut ints = BTreeSet::new();
        let mut unmoved_strs: BTreeSet<&str> = BTreeSet::new();
        let mut str_keys: BTreeSet<&str> = BTreeSet::new();
        let mut model_keys: BTreeSet<&str> = BTreeSet::new();
        let mut unmoved_models: BTreeSet<&str> = BTreeSet::new();
        for v in es {
            match v {
                CfgValue::Bool(b) => bools[usize::from(*b)] = true,
                CfgValue::Int(n) => {
                    let Ok(k) = i32::try_from(*n) else { return false };
                    ints.insert(k);
                }
                CfgValue::Str(s) => {
                    if self.all_keys.contains_str(s.as_str()) {
                        str_keys.insert(s.as_str());
                    } else {
                        unmoved_strs.insert(s.as_str());
                    }
                }
                CfgValue::ModelValue(m) => {
                    if self.all_keys.contains_model(m.as_str()) {
                        model_keys.insert(m.as_str());
                    } else {
                        unmoved_models.insert(m.as_str());
                    }
                }
                _ => return false,
            }
        }
        if (bools[0] || bools[1]) && !(bools[0] && bools[1]) {
            return false;
        }
        if !ints.is_empty() {
            let lo = *ints.iter().next().unwrap();
            let hi = *ints.iter().next_back().unwrap();
            if (hi as i128 - lo as i128 + 1) != ints.len() as i128 {
                return false;
            }
        }
        if unmoved_strs.len() > MAX_STR_SET || unmoved_models.len() > MAX_UNMOVED_SET {
            return false;
        }
        for g in self.groups {
            let keys = match g.kind {
                SymGroupKind::Model => &model_keys,
                SymGroupKind::Str => &str_keys,
                SymGroupKind::Int => continue,
            };
            let count = g.key_set.iter().filter(|k| keys.contains(k.as_ref())).count();
            if count > 0 && count != g.key_set.len() {
                return false;
            }
        }
        true
    }

    /// True ONLY when `s` is statically guaranteed to evaluate to the exact set
    /// represented by its inferred element shape (no dynamic subsets, no integer gaps).
    pub(super) fn is_exact_static_set(&self, s: &Expr) -> bool {
        self.is_exact_static_set_inner(s, &mut Vec::new(), 0)
    }

    fn is_exact_static_set_inner(&self, s: &Expr, seen: &mut Vec<ConstId>, depth: usize) -> bool {
        if depth >= 32 {
            return false;
        }
        match &*s.kind {
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => true,
            ExprKind::Builtin { op: B::DotDot, args } if args.len() == 2 => {
                self.const_exact_i32(&args[0]).is_some() && self.const_exact_i32(&args[1]).is_some()
            }
            ExprKind::Builtin { op: B::Times, args } if args.len() >= 2 => {
                args.iter().all(|a| self.is_exact_static_set_inner(a, seen, depth + 1))
            }
            ExprKind::RecordSet(fs) => fs.iter().all(|(_, set)| self.is_exact_static_set_inner(set, seen, depth + 1)),
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                if !self.is_exact_static_set_inner(&args[0], seen, depth + 1) || !self.is_exact_static_set_inner(&args[1], seen, depth + 1)
                {
                    return false;
                }
                let mut steps = 500;
                let sa = self.infer_set_elem(&args[0], false, &self.var_shapes, &CheckEnv::default(), &mut steps);
                let sb = self.infer_set_elem(&args[1], false, &self.var_shapes, &CheckEnv::default(), &mut steps);
                // Only allow `Cup` exactness on exact scalar sets (`Bool`, `Str`, `Model`):
                // joining `Int` intervals can add gaps and joining `Tuple`s componentwise loses
                // correlation (e.g. `({"a"} \X {"a"}) \cup ({"b"} \X {"b"})` would include `<<"a","b">>`).
                shape_is_exact_cup_scalar(&sa) && shape_is_exact_cup_scalar(&sb) && !matches!(join_shape(&sa, &sb), Shape::Top)
            }
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => self.is_exact_static_set_inner(&args[0], seen, depth + 1),
            ExprKind::CfgLiteral(v) => match &**v {
                CfgValue::Set(es) => self.cfg_set_is_exact(es),
                _ => false,
            },
            ExprKind::Const(c) => match self.consts.get(c) {
                Some(ConstInfo::Value(CfgValue::Set(es))) => self.cfg_set_is_exact(es),
                Some(ConstInfo::Subst(def_id)) => {
                    if seen.contains(c) {
                        return false;
                    }
                    seen.push(*c);
                    let res = match &self.program.defs[def_id.idx()].kind {
                        DefKind::Op(body) => self.is_exact_static_set_inner(body, seen, depth + 1),
                        _ => false,
                    };
                    seen.pop();
                    res
                }
                _ => false,
            },
            ExprKind::SetEnum(es) => {
                let mut vals = Vec::with_capacity(es.len());
                for x in es {
                    match &*x.kind {
                        ExprKind::Bool(b) => vals.push(CfgValue::Bool(*b)),
                        ExprKind::Num(n) => {
                            let Ok(k) = i64::try_from(*n) else { return false };
                            vals.push(CfgValue::Int(k));
                        }
                        ExprKind::Str(st) => vals.push(CfgValue::Str(st.to_string())),
                        ExprKind::CfgLiteral(v) => match &**v {
                            v @ (CfgValue::Bool(_) | CfgValue::Int(_) | CfgValue::Str(_) | CfgValue::ModelValue(_)) => {
                                vals.push(v.clone());
                            }
                            _ => return false,
                        },
                        ExprKind::Const(c) => match self.consts.get(c) {
                            Some(ConstInfo::Value(
                                v @ (CfgValue::Bool(_) | CfgValue::Int(_) | CfgValue::Str(_) | CfgValue::ModelValue(_)),
                            )) => {
                                vals.push((*v).clone());
                            }
                            _ => return false,
                        },
                        _ => return false,
                    }
                }
                self.cfg_set_is_exact(&vals)
            }
            _ => false,
        }
    }

    pub(super) fn model_atom_shape(&self, m: &str) -> Shape {
        let mv_type = MvType::of_name(m);
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == SymGroupKind::Model && g.key_set.contains(m) {
                return Shape::Model { groups: 1u16 << gi, mv_type, unmoved: Some(Shape::empty_str_set()) };
            }
        }
        Shape::Model { groups: 0, mv_type, unmoved: Some(Arc::new(BTreeSet::from([Arc::from(m)]))) }
    }

    pub(super) fn str_atom_shape(&self, s: &str) -> Shape {
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == SymGroupKind::Str && g.key_set.contains(s) {
                return Shape::Str { groups: 1u16 << gi, unmoved: Some(Shape::empty_str_set()) };
            }
        }
        Shape::Str { groups: 0, unmoved: Some(Arc::new(BTreeSet::from([Arc::from(s)]))) }
    }
    /// True if `lhs` could resolve to an assignment target via `Enumerator::target`
    /// (`Let`, `Apply` other than pure normalized recursive value operators in
    /// `self.rec_ops`, or a by-name `Local`, directly or inside `Prime`).
    fn may_hide_target(&self, lhs: &Expr, primed: bool, env: &CheckEnv) -> bool {
        let inner = if primed {
            match &*lhs.kind {
                ExprKind::Builtin { op: B::Prime, args } if args.len() == 1 => &args[0],
                _ => lhs,
            }
        } else {
            lhs
        };
        if let ExprKind::Apply { op: OpRef::Def(id), .. } = &*inner.kind {
            if self.rec_ops.contains_key(id) {
                return false;
            }
        }
        matches!(&*inner.kind, ExprKind::Let { .. } | ExprKind::Apply { .. })
            || matches!(&*inner.kind, ExprKind::Local(l) if !env.locals.contains_key(l))
    }
}

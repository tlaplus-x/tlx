//! `CHOOSE` witness existence and bounded `RECURSIVE` operator totality checks
//! for `TotalityChecker`.

use std::collections::BTreeSet;
use std::sync::Arc;

use super::super::env::RecArgGuard;
use super::super::infer::collect_rec_call_args;
use super::super::map_dag::{extract_map_pointer_step, AcyclicMapFact, AllocMode, FieldPath};
use super::super::narrow::{flip_cmp, negate_cmp};
use super::super::shape::*;
use super::super::{CheckEnv, ConstInfo, Shape, TotalityChecker};
use crate::optimize::phase::flatten_conjuncts;
use crate::{builtins::Builtin as B, hir::*};

const MAX_FIX_SET_BOUND: u32 = 64;
const MAX_ITER_REC_STEPS: u32 = 16;

impl<'a> TotalityChecker<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_choose_expr(
        &self,
        vars: &BoundVars,
        set: Option<&Expr>,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<Shape> {
        let Some(fv) = self.allow_choose_folds else {
            return self.check_choose_key_free(vars, set, body, allow_prime, in_prime, env, steps);
        };
        let s = set?;
        let (elem, max_card) = self.check_enumerable_set(s, allow_prime, in_prime, env, steps)?;
        let mut local_env = env.clone();
        let is_fold = matches!(vars, BoundVars::Many(ids) if ids.len() == 1 && fv.contains_key(&ids[0]));
        if !matches!(vars, BoundVars::Many(ids) if ids.len() == 1) && !matches!(vars, BoundVars::Tuple(_)) {
            return None;
        }
        self.bind_bound_vars_checked(vars, s, elem.clone(), in_prime, &mut local_env)?;
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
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

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_choose_key_free_at(
        &self,
        vars: &BoundVars,
        set: Option<&Expr>,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
    ) -> Option<Shape> {
        let mut steps = super::super::MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        self.check_choose_key_free(vars, set, body, allow_prime, in_prime, env, &mut steps)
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
        if !matches!(vars, BoundVars::Many(ids) if ids.len() == 1) && !matches!(vars, BoundVars::Tuple(_)) {
            return None;
        }
        let mut local_env = env.clone();
        self.bind_bound_vars_checked(vars, s, elem.clone(), in_prime, &mut local_env)?;
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        if !self.check_form(body, allow_prime, in_prime, &local_env, steps) {
            return None;
        }
        if !env.partial_key_free
            && (!self.is_set_provably_nonempty(s, in_prime, env, steps)
                || !self.choose_witness_exists(vars, s, body, allow_prime, in_prime, env, &local_env, steps))
        {
            return None;
        }
        if self.inference_work.exceeded() {
            *steps = 0;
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
                    || (!self.inference_work.exceeded() && self.is_set_provably_nonempty(&args[1], in_prime, env, steps))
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
            ExprKind::CfgLiteral(v) => matches!(&**v, tlx_front::cfg::CfgValue::Set(es) if !es.is_empty()),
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
        let body = peel_singleton_connectives(body);
        if self.choose_witness_from_exists_fact(vars, set, body, in_prime, env) {
            return true;
        }
        match &*body.kind {
            ExprKind::Bool(true) => true,
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                let BoundVars::Many(ids) = vars else { return false };
                let [x] = ids.as_slice() else { return false };
                let target = if matches!(&*args[0].kind, ExprKind::Local(l) if *l == *x) && !mentions_local(&args[1], *x) {
                    Some(&args[1])
                } else if matches!(&*args[1].kind, ExprKind::Local(l) if *l == *x) && !mentions_local(&args[0], *x) {
                    Some(&args[0])
                } else {
                    None
                };
                target.is_some_and(|t| {
                    env.proven_members.iter().any(|(e, ps, pp)| expr_alpha_eq(t, in_prime, e, *pp) && expr_alpha_eq(set, in_prime, ps, *pp))
                })
            }
            // Total-order extremum over a non-empty finite set:
            //   `\A u \in S : k(x) <= k(u)` / `k(u) >= k(x)` / `~(k(x) > k(u))` / `u # x => k(x) <= k(u)`
            ExprKind::Quant { kind: QuantKind::Forall, bounds, body: qbody } if bounds.len() == 1 => {
                self.check_extremum_quant(vars, set, &bounds[0], qbody, false, allow_prime, in_prime, local_env, steps)
            }
            // Equivalent negated-existential extremum:
            //   `~(\E u \in S : k(u) < k(x))` / `~(\E u \in S : k(x) > k(u))` / `~(\E u \in S : u # x /\ k(u) < k(x))`
            ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
                let inner = peel_singleton_connectives(&args[0]);
                let ExprKind::Quant { kind: QuantKind::Exists, bounds, body: qbody } = &*inner.kind else {
                    return false;
                };
                bounds.len() == 1 && self.check_extremum_quant(vars, set, &bounds[0], qbody, true, allow_prime, in_prime, local_env, steps)
            }
            _ => self.choose_witness_from_uniform_card(vars, set, body, in_prime, env, steps),
        }
    }

    fn choose_witness_from_exists_fact(&self, vars: &BoundVars, set: &Expr, body: &Expr, in_prime: bool, env: &CheckEnv) -> bool {
        env.positive_facts.iter().any(|(fact, fp)| {
            let ExprKind::Quant { kind: QuantKind::Exists, bounds, body: qbody } = &*peel_singleton_connectives(fact).kind else {
                return false;
            };
            let Some((first_vars, first_set, rest_body)) = split_first_quant_bound(QuantKind::Exists, bounds, qbody) else {
                return false;
            };
            if !expr_alpha_eq(first_set, *fp, set, in_prime) {
                return false;
            }
            let pairs: Vec<(LocalId, LocalId)> = match (vars, &first_vars) {
                (BoundVars::Many(xs), BoundVars::Many(us)) if xs.len() == 1 && us.len() == 1 => vec![(xs[0], us[0])],
                (BoundVars::Tuple(xs), BoundVars::Tuple(us)) if xs.len() == us.len() => {
                    xs.iter().copied().zip(us.iter().copied()).collect()
                }
                _ => return false,
            };
            pred_alpha_eq_with_map(body, in_prime, &rest_body, *fp, &pairs)
        })
    }

    /// Discharge `CHOOSE v \in V : Cardinality({m \in S : P(m) /\ f(m) = v}) >= K`
    /// when `K >= 1` (or `> K` with `K >= 0`) and in-scope positive branch facts prove:
    /// (a) `Cardinality({m \in S : P(m)}) >= K` (matching `S`, `P`, `K`), and
    /// (b) `\E u \in V : \A m \in S : P(m) => f(m) = u` (or `\A m \in {m \in S : P(m)} : f(m) = u`).
    fn choose_witness_from_uniform_card(
        &self,
        vars: &BoundVars,
        set: &Expr,
        body: &Expr,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        let BoundVars::Many(ids) = vars else { return false };
        let [v] = ids.as_slice() else { return false };
        let Some((card_set, rel, k_expr)) = parse_card_lower_bound(body) else { return false };
        if mentions_local(k_expr, *v) {
            return false;
        }
        let k_shape = self.infer_expr(k_expr, in_prime, &self.var_shapes, env, steps);
        let positive_threshold = match (rel, k_shape) {
            (B::Ge | B::Eq, Shape::Int(Some((lo, _)))) => lo >= 1,
            (B::Gt, Shape::Int(Some((lo, _)))) => lo >= 0,
            _ => false,
        };
        if !positive_threshold {
            return false;
        }
        let ExprKind::SetFilter { bound, pred } = &*peel_singleton_connectives(card_set).kind else { return false };
        let BoundVars::Many(m_ids) = &bound.vars else { return false };
        let [m] = m_ids.as_slice() else { return false };
        if *m == *v || mentions_local(&bound.set, *v) {
            return false;
        }
        let Some((opt_p, f_expr)) = split_filter_eq_local(pred, *v) else { return false };
        let has_card_fact = env.positive_facts.iter().any(|(fa, fpa)| {
            let Some((fset, frel, fk)) = parse_card_lower_bound(fa) else { return false };
            (frel == rel || (frel == B::Eq && rel == B::Ge))
                && expr_alpha_eq(fk, *fpa, k_expr, in_prime)
                && matches_filtered_set(fset, *fpa, &bound.set, *m, opt_p.as_ref(), in_prime)
        });
        if !has_card_fact {
            return false;
        }
        env.positive_facts.iter().any(|(fb, fpb)| {
            let ExprKind::Quant { kind: QuantKind::Exists, bounds: eb, body: ebody } = &*peel_singleton_connectives(fb).kind else {
                return false;
            };
            let [eb0] = eb.as_slice() else { return false };
            let BoundVars::Many(u_ids) = &eb0.vars else { return false };
            let [u] = u_ids.as_slice() else { return false };
            if !expr_alpha_eq(&eb0.set, *fpb, set, in_prime) {
                return false;
            }
            let ExprKind::Quant { kind: QuantKind::Forall, bounds: ab, body: abody } = &*peel_singleton_connectives(ebody).kind else {
                return false;
            };
            let [ab0] = ab.as_slice() else { return false };
            let BoundVars::Many(m2_ids) = &ab0.vars else { return false };
            let [m2] = m2_ids.as_slice() else { return false };
            if *m2 == *u {
                return false;
            }
            let map = [(*m, *m2)];
            if expr_alpha_eq(&ab0.set, *fpb, &bound.set, in_prime) {
                match &opt_p {
                    None => extract_eq_local(abody, *u).is_some_and(|f2| expr_alpha_eq_with_map(&f_expr, in_prime, f2, *fpb, &map)),
                    Some(p_expr) => {
                        let ExprKind::Builtin { op: B::Implies, args } = &*peel_singleton_connectives(abody).kind else {
                            return false;
                        };
                        let [ant, con] = args.as_slice() else { return false };
                        conj_alpha_eq(p_expr, in_prime, ant, *fpb, &map)
                            && extract_eq_local(con, *u).is_some_and(|f2| expr_alpha_eq_with_map(&f_expr, in_prime, f2, *fpb, &map))
                    }
                }
            } else {
                opt_p.is_some()
                    && matches_filtered_set(&ab0.set, *fpb, &bound.set, *m, opt_p.as_ref(), in_prime)
                    && extract_eq_local(abody, *u).is_some_and(|f2| expr_alpha_eq_with_map(&f_expr, in_prime, f2, *fpb, &map))
            }
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn check_extremum_quant(
        &self,
        vars: &BoundVars,
        set: &Expr,
        qbound: &Bound,
        qbody: &Expr,
        negated_exists: bool,
        allow_prime: bool,
        in_prime: bool,
        local_env: &CheckEnv,
        steps: &mut usize,
    ) -> bool {
        if !expr_alpha_eq(&qbound.set, in_prime, set, in_prime) {
            return false;
        }
        let (x_vars, u_vars): (&[LocalId], &[LocalId]) = match (vars, &qbound.vars) {
            (BoundVars::Many(xs), BoundVars::Many(us)) if xs.len() == 1 && us.len() == 1 => (xs, us),
            (BoundVars::Tuple(xs), BoundVars::Tuple(us)) if xs.len() == us.len() => (xs, us),
            _ => return false,
        };
        if x_vars.iter().any(|x| u_vars.contains(x)) {
            return false;
        }
        let cmp = extract_extremum_cmp_pair(qbody, x_vars, u_vars, negated_exists);
        let Some((lhs, rhs)) = cmp else { return false };
        let pairs: Vec<(LocalId, LocalId)> = x_vars.iter().copied().zip(u_vars.iter().copied()).collect();
        let check_dir = |kx: &Expr, ku: &Expr, steps: &mut usize| -> bool {
            u_vars.iter().all(|&u| !mentions_local(kx, u))
                && x_vars.iter().all(|&x| !mentions_local(ku, x))
                && expr_alpha_eq_with_map(kx, in_prime, ku, in_prime, &pairs)
                && self.check_expr(kx, allow_prime, in_prime, local_env, steps).is_some_and(|sh| is_int_shape(&sh))
        };
        check_dir(lhs, rhs, steps) || check_dir(rhs, lhs, steps)
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::optimize::phase::sym_totality) fn compute_fix_set_bound(
        &self,
        init: &Expr,
        s_var: LocalId,
        step: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape)> {
        let _scope = self.inference_work.enter(*steps);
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
    pub(in crate::optimize::phase::sym_totality) fn compute_iter_rec_info(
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
    ) -> Option<(u32, Shape, CheckEnv)> {
        let _scope = self.inference_work.enter(*steps);
        let init_shape = self.check_expr(init, allow_prime, in_prime, env, steps)?;
        if let Some((fuel, ret, x_union)) =
            self.compute_iter_rec_simulated(&init_shape, x_var, cond, step, base, allow_prime, in_prime, env, steps)
        {
            let mut body_env = env.clone();
            body_env.bind_local(x_var, x_union, None);
            return Some((fuel, ret, body_env));
        }
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        if let Some(res) = self.compute_iter_rec_acyclic_map(init, &init_shape, x_var, cond, step, base, allow_prime, in_prime, env, steps)
        {
            return Some(res);
        }
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        if env.partial_key_free {
            return self.compute_iter_rec_partial(&init_shape, x_var, cond, step, base, allow_prime, in_prime, env, steps);
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_iter_rec_partial(
        &self,
        init_shape: &Shape,
        x_var: LocalId,
        cond: &Expr,
        step: &Expr,
        base: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, CheckEnv)> {
        let mut x_union = init_shape.clone();
        for round in 0..8 {
            if shape_contains_top(&x_union) {
                return None;
            }
            let mut iter_env = env.clone();
            iter_env.bind_local(x_var, x_union.clone(), None);
            if !self.check_form(cond, allow_prime, in_prime, &iter_env, steps) {
                return None;
            }
            let mut t_env = iter_env.clone();
            if !self.apply_fact_checked(cond, true, in_prime, &mut t_env, steps) {
                return None;
            }
            let step_sh = if t_env.unreachable { Shape::Bottom } else { self.check_expr(step, allow_prime, in_prime, &t_env, steps)? };
            if shape_leq(&step_sh, &x_union) {
                let mut f_env = iter_env.clone();
                if !self.apply_fact_checked(cond, false, in_prime, &mut f_env, steps) {
                    return None;
                }
                let base_sh = if f_env.unreachable { Shape::Bottom } else { self.check_expr(base, allow_prime, in_prime, &f_env, steps)? };
                if shape_contains_top(&x_union) || shape_contains_top(&base_sh) {
                    return None;
                }
                return Some((0, base_sh, iter_env));
            }
            let joined = cap_shape(join_shape(&x_union, &step_sh));
            x_union = if round >= 4 { cap_shape(widen_diff(&x_union, &joined)) } else { joined };
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_acyclic_rec_env(
        &self,
        fact: &AcyclicMapFact,
        map_expr: &Expr,
        map_range: &Shape,
        init: &Expr,
        x_var: LocalId,
        x_union: &Shape,
        in_prime: bool,
        env: &CheckEnv,
    ) -> (CheckEnv, bool) {
        let mut body_env = env.clone();
        let entry_allocated = self.is_acyclic_slot_allocated(map_expr, init, in_prime, env, fact, 0);
        if !entry_allocated {
            body_env.bind_local(x_var, x_union.clone(), None);
            return (body_env, false);
        }
        match &fact.mode {
            AllocMode::Sentinel(sent) => {
                body_env.bind_local(x_var, x_union.clone(), None);
                if let Some(alloc_range) = exclude_single_value(map_range, sent) {
                    let x_local = Expr::new(ExprKind::Local(x_var), init.span);
                    if let Some(key) = fn_app_place(map_expr, std::slice::from_ref(&x_local), in_prime) {
                        body_env.fn_app_overrides.insert(key, alloc_range);
                    } else {
                        let slot = Expr::new(ExprKind::FnApp { func: map_expr.clone(), args: vec![x_local] }, init.span);
                        body_env.expr_overrides.push((slot, in_prime, alloc_range));
                    }
                    return (body_env, true);
                }
                (body_env, false)
            }
            AllocMode::PartialDomain => {
                body_env.bind_local(x_var, x_union.clone(), Some((map_expr.clone(), in_prime)));
                (body_env, true)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_iter_rec_simulated(
        &self,
        init_shape: &Shape,
        x_var: LocalId,
        cond: &Expr,
        step: &Expr,
        base: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, Shape)> {
        let seeds: Vec<Shape> = match init_shape {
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
        let mut x_union = init_shape.clone();
        for seed in seeds {
            let (fuel, out, seen_x) = self.simulate_iter_rec(seed, x_var, cond, step, base, allow_prime, in_prime, env, steps)?;
            max_fuel = max_fuel.max(fuel);
            res_shape = join_shape(&res_shape, &out);
            x_union = join_shape(&x_union, &seen_x);
        }
        Some((max_fuel, res_shape, x_union))
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_iter_rec_acyclic_map(
        &self,
        init: &Expr,
        init_shape: &Shape,
        x_var: LocalId,
        cond: &Expr,
        step: &Expr,
        base: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, CheckEnv)> {
        let (map, fields) = extract_map_pointer_step(step, x_var)?;
        let fact = self.lookup_acyclic_map(&map, &fields)?.clone();
        let map_sh = self.check_expr(&map, allow_prime, in_prime, env, steps)?;
        let (_, map_range, _) = fn_dom_range(&map_sh)?;
        let mut x_union = init_shape.clone();
        for _ in 0..4 {
            let (iter_env, assumes_allocated) = self.prepare_acyclic_rec_env(&fact, &map, &map_range, init, x_var, &x_union, in_prime, env);
            if self.inference_work.exceeded() {
                *steps = 0;
                return None;
            }
            if !self.check_form(cond, allow_prime, in_prime, &iter_env, steps) {
                return None;
            }
            let mut t_env = iter_env.clone();
            if !self.apply_fact_checked(cond, true, in_prime, &mut t_env, steps) {
                return None;
            }
            let step_sh = if t_env.unreachable { Shape::Bottom } else { self.check_expr(step, allow_prime, in_prime, &t_env, steps)? };
            if assumes_allocated && !matches!(step_sh, Shape::Bottom) && !shape_leq(&step_sh, &fact.dom_shape) {
                return None;
            }
            if shape_leq(&step_sh, &x_union) {
                let mut f_env = iter_env.clone();
                if !self.apply_fact_checked(cond, false, in_prime, &mut f_env, steps) {
                    return None;
                }
                if f_env.unreachable {
                    return None;
                }
                let base_sh = self.check_expr(base, allow_prime, in_prime, &f_env, steps)?;
                if matches!(base_sh, Shape::Bottom)
                    || (self.has_int_groups() && (shape_contains_top(&x_union) || shape_contains_top(&base_sh)))
                {
                    return None;
                }
                return Some((fact.max_nodes + 1, base_sh, iter_env));
            }
            x_union = join_shape(&x_union, &step_sh);
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::optimize::phase::sym_totality) fn compute_let_rec_info(
        &self,
        id: DefId,
        init: &Expr,
        x_var: LocalId,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, CheckEnv)> {
        let _scope = self.inference_work.enter(*steps);
        let init_shape = self.check_expr(init, allow_prime, in_prime, env, steps)?;
        let mut rec_args = Vec::new();
        collect_rec_call_args(id, body, &mut rec_args);
        if rec_args.is_empty() {
            return None;
        }
        if let Some((fuel, ret, x_union)) = self.compute_let_rec_simulated(id, &init_shape, x_var, body, allow_prime, in_prime, env, steps)
        {
            let mut body_env = env.clone();
            body_env.bind_local(x_var, x_union, None);
            return Some((fuel, ret, body_env));
        }
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        if let Some(res) =
            self.compute_let_rec_acyclic_map(id, init, &init_shape, x_var, body, &rec_args, allow_prime, in_prime, env, steps)
        {
            return Some(res);
        }
        if self.inference_work.exceeded() {
            *steps = 0;
            return None;
        }
        if env.partial_key_free {
            return self.compute_let_rec_partial(id, &init_shape, x_var, body, &rec_args, allow_prime, in_prime, env, steps);
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_let_rec_partial(
        &self,
        id: DefId,
        init_shape: &Shape,
        x_var: LocalId,
        body: &Expr,
        rec_args: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, CheckEnv)> {
        let mut x_union = init_shape.clone();
        let mut ret_union = Shape::Bottom;
        for round in 0..8 {
            if shape_contains_top(&x_union) || shape_contains_top(&ret_union) {
                return None;
            }
            let mut body_env = env.clone();
            body_env.bind_local(x_var, x_union.clone(), None);
            body_env.active_rec = Some((id, RecArgGuard::Shape(x_union.clone()), ret_union.clone()));
            let mut next_x = x_union.clone();
            for ra in rec_args {
                let s = self.infer_expr(ra, in_prime, &self.var_shapes, &body_env, steps);
                if self.inference_work.exceeded() {
                    *steps = 0;
                    return None;
                }
                next_x = cap_shape(join_shape(&next_x, &s));
            }
            if round >= 4 && next_x != x_union {
                next_x = cap_shape(widen_diff(&x_union, &next_x));
            }
            if next_x != x_union {
                x_union = next_x;
                continue;
            }
            let out = self.check_expr(body, allow_prime, in_prime, &body_env, steps)?;
            let next_ret = cap_shape(join_shape(&ret_union, &out));
            if shape_leq(&out, &ret_union) && next_ret == ret_union {
                if shape_contains_top(&x_union) || shape_contains_top(&ret_union) {
                    return None;
                }
                body_env.active_rec = None;
                return Some((0, ret_union, body_env));
            }
            ret_union = if round >= 4 { cap_shape(widen_diff(&ret_union, &next_ret)) } else { next_ret };
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_let_rec_simulated(
        &self,
        id: DefId,
        init_shape: &Shape,
        x_var: LocalId,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, Shape)> {
        enum SimSeed {
            Int(i32),
            Str(Arc<str>),
        }
        impl SimSeed {
            fn shape(&self) -> Shape {
                match self {
                    SimSeed::Int(v) => Shape::Int(Some((*v, *v))),
                    SimSeed::Str(s) => Shape::str_unmoved(BTreeSet::from([s.clone()])),
                }
            }
        }
        let (mut pending, mut solved_guard) = match init_shape {
            Shape::Int(Some((lo, hi))) if *lo <= *hi && (*hi as i128 - *lo as i128) <= MAX_ITER_REC_STEPS as i128 => {
                ((*lo..=*hi).map(SimSeed::Int).collect::<Vec<_>>(), RecArgGuard::ExactInts(BTreeSet::new()))
            }
            Shape::Str { groups: 0, unmoved: Some(ss) } if !ss.is_empty() && ss.len() <= MAX_ITER_REC_STEPS as usize => {
                (ss.iter().cloned().map(SimSeed::Str).collect::<Vec<_>>(), RecArgGuard::ExactStrs(BTreeSet::new()))
            }
            _ => return None,
        };
        let mut solved_x = Shape::Bottom;
        let mut solved_ret = Shape::Bottom;
        for depth in 1..=MAX_ITER_REC_STEPS + 1 {
            let mut next_pending = Vec::new();
            let mut round_guard = solved_guard.clone();
            let mut round_x = solved_x.clone();
            let mut round_ret = solved_ret.clone();
            let mut progressed = false;
            for seed in pending {
                let seed_sh = seed.shape();
                let mut local_env = env.clone();
                local_env.bind_local(x_var, seed_sh.clone(), None);
                local_env.active_rec = Some((id, solved_guard.clone(), solved_ret.clone()));
                if let Some(out) = self.check_expr(body, allow_prime, in_prime, &local_env, steps) {
                    if !matches!(out, Shape::Bottom) {
                        match (&mut round_guard, &seed) {
                            (RecArgGuard::ExactInts(set), SimSeed::Int(v)) => {
                                progressed |= set.insert(*v);
                            }
                            (RecArgGuard::ExactStrs(set), SimSeed::Str(s)) => {
                                progressed |= set.insert(s.clone());
                            }
                            _ => unreachable!("seed kind matches solved_guard kind"),
                        }
                        round_x = join_shape(&round_x, &seed_sh);
                        round_ret = join_shape(&round_ret, &out);
                        continue;
                    }
                } else if self.inference_work.exceeded() {
                    *steps = 0;
                    return None;
                }
                next_pending.push(seed);
            }
            if !progressed && !next_pending.is_empty() {
                return None;
            }
            solved_guard = round_guard;
            solved_x = round_x;
            solved_ret = round_ret;
            if next_pending.is_empty() {
                if self.has_int_groups() && (shape_contains_top(&solved_x) || shape_contains_top(&solved_ret)) {
                    return None;
                }
                return Some((depth, solved_ret, solved_x));
            }
            pending = next_pending;
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_let_rec_acyclic_map(
        &self,
        id: DefId,
        init: &Expr,
        init_shape: &Shape,
        x_var: LocalId,
        body: &Expr,
        rec_args: &[Expr],
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
    ) -> Option<(u32, Shape, CheckEnv)> {
        let mut map_expr: Option<Expr> = None;
        let mut all_fields: BTreeSet<FieldPath> = BTreeSet::new();
        let mut saw_direct = false;
        let mut saw_field = false;
        for arg in rec_args {
            let (m, fs) = extract_map_pointer_step(arg, x_var)?;
            match &map_expr {
                None => map_expr = Some(m),
                Some(prev) if expr_alpha_eq(prev, in_prime, &m, in_prime) => {}
                Some(_) => return None,
            }
            if fs.is_empty() {
                saw_direct = true;
            } else {
                saw_field = true;
                all_fields.extend(fs);
            }
        }
        if saw_direct && saw_field {
            return None;
        }
        let map_expr = map_expr?;
        let fields_vec: Vec<FieldPath> = all_fields.into_iter().collect();
        let fact = self.lookup_acyclic_map(&map_expr, &fields_vec)?.clone();
        let map_sh = self.check_expr(&map_expr, allow_prime, in_prime, env, steps)?;
        let (dom_sh, map_range, _) = fn_dom_range(&map_sh)?;
        let mut candidates = vec![init_shape.clone()];
        let widened = join_shape(init_shape, &dom_sh);
        if widened != *init_shape {
            candidates.push(widened);
        }
        for x_union in candidates {
            if self.has_int_groups() && shape_contains_top(&x_union) {
                continue;
            }
            let (base_env, assumes_allocated) =
                self.prepare_acyclic_rec_env(&fact, &map_expr, &map_range, init, x_var, &x_union, in_prime, env);
            if self.inference_work.exceeded() {
                *steps = 0;
                return None;
            }
            // If we assume `x` is allocated, every recursive call argument checked
            // against `x_union` must stay within `fact.dom_shape` so the inductive
            // allocation invariant holds at every recursive call.
            if assumes_allocated && !shape_leq(&x_union, &fact.dom_shape) {
                continue;
            }
            let mut ret = Shape::Bottom;
            let mut ok = true;
            // Verify all `fuel = fact.max_nodes + 1` call levels (0..=fact.max_nodes)
            // so max-depth arithmetic (e.g., traversing `max_nodes` allocated slots
            // plus one terminal non-domain/sentinel call) cannot overflow or error.
            for level in 0..=fact.max_nodes {
                let mut local_env = base_env.clone();
                local_env.active_rec = Some((id, RecArgGuard::Shape(x_union.clone()), ret.clone()));
                let Some(out) = self.check_expr(body, allow_prime, in_prime, &local_env, steps) else {
                    if self.inference_work.exceeded() {
                        *steps = 0;
                        return None;
                    }
                    ok = false;
                    break;
                };
                if level == 0 && matches!(out, Shape::Bottom) {
                    ok = false;
                    break;
                }
                ret = join_shape(&ret, &out);
                if self.has_int_groups() && shape_contains_top(&ret) {
                    ok = false;
                    break;
                }
            }
            if ok && !matches!(ret, Shape::Bottom) {
                return Some((fact.max_nodes + 1, ret, base_env));
            }
        }
        None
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
            if !self.apply_fact_checked(cond, false, in_prime, &mut f_env, steps) {
                return None;
            }
            let b_shape = self.check_expr(base, allow_prime, in_prime, &f_env, steps)?;
            if !f_env.unreachable {
                out = join_shape(&out, &b_shape);
            }
            let mut t_env = iter_env.clone();
            if !self.apply_fact_checked(cond, true, in_prime, &mut t_env, steps) {
                return None;
            }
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
}

/// Split off the leading single binder of a (possibly multi-bound) quantifier,
/// returning `(first_vars, first_set, residual_body)` so curried and multi-bound
/// quantifiers match uniformly (`\E x \in S, y \in T : P` <-> `\E x \in S : \E y \in T : P`).
fn split_first_quant_bound<'a>(kind: QuantKind, bounds: &'a [Bound], qbody: &Expr) -> Option<(BoundVars, &'a Expr, Expr)> {
    let first = bounds.first()?;
    let tail = &bounds[1..];
    match &first.vars {
        BoundVars::Many(us) if us.is_empty() => None,
        BoundVars::Many(us) if us.len() == 1 => {
            let rest = if tail.is_empty() {
                peel_singleton_connectives(qbody).clone()
            } else {
                Expr::new(ExprKind::Quant { kind, bounds: tail.to_vec(), body: qbody.clone() }, qbody.span)
            };
            Some((BoundVars::Many(vec![us[0]]), &first.set, rest))
        }
        BoundVars::Many(us) => {
            let mut rest_bounds = Vec::with_capacity(bounds.len());
            rest_bounds.push(Bound { vars: BoundVars::Many(us[1..].to_vec()), set: first.set.clone() });
            rest_bounds.extend_from_slice(tail);
            let rest = Expr::new(ExprKind::Quant { kind, bounds: rest_bounds, body: qbody.clone() }, qbody.span);
            Some((BoundVars::Many(vec![us[0]]), &first.set, rest))
        }
        BoundVars::Tuple(us) => {
            let rest = if tail.is_empty() {
                peel_singleton_connectives(qbody).clone()
            } else {
                Expr::new(ExprKind::Quant { kind, bounds: tail.to_vec(), body: qbody.clone() }, qbody.span)
            };
            Some((BoundVars::Tuple(us.clone()), &first.set, rest))
        }
    }
}

/// Compare two total Boolean predicates up to alpha-equivalence, double negation,
/// symmetric/flipped comparisons, and classical De Morgan duals (`~(a = b)` <-> `a # b`,
/// `~(a < b)` <-> `a >= b`, `~(\A ...)` <-> `\E ...`, `~(P => Q)` <-> `P /\ ~Q`).
fn pred_alpha_eq_with_map(a: &Expr, ap: bool, b: &Expr, bp: bool, initial_map: &[(LocalId, LocalId)]) -> bool {
    let mut map = initial_map.to_vec();
    let mut budget = 256usize;
    pred_equiv(a, ap, false, b, bp, false, &mut map, &mut budget)
}

#[allow(clippy::too_many_arguments)]
fn pred_equiv(
    a: &Expr,
    ap: bool,
    mut neg_a: bool,
    b: &Expr,
    bp: bool,
    mut neg_b: bool,
    map: &mut Vec<(LocalId, LocalId)>,
    budget: &mut usize,
) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    let mut a = peel_singleton_connectives(a);
    while let ExprKind::Builtin { op: B::Not, args } = &*a.kind {
        if args.len() == 1 {
            neg_a = !neg_a;
            a = peel_singleton_connectives(&args[0]);
        } else {
            break;
        }
    }
    let mut b = peel_singleton_connectives(b);
    while let ExprKind::Builtin { op: B::Not, args } = &*b.kind {
        if args.len() == 1 {
            neg_b = !neg_b;
            b = peel_singleton_connectives(&args[0]);
        } else {
            break;
        }
    }
    if neg_a == neg_b {
        if expr_alpha_eq_with_map(a, ap, b, bp, map) {
            return true;
        }
        return match (&*a.kind, &*b.kind) {
            (ExprKind::Builtin { op: op1 @ (B::Eq | B::Neq), args: aa }, ExprKind::Builtin { op: op2, args: ba })
                if op1 == op2 && aa.len() == 2 && ba.len() == 2 =>
            {
                expr_alpha_eq_with_map(&aa[0], ap, &ba[1], bp, map) && expr_alpha_eq_with_map(&aa[1], ap, &ba[0], bp, map)
            }
            (ExprKind::Builtin { op: op1 @ (B::Lt | B::Le | B::Gt | B::Ge), args: aa }, ExprKind::Builtin { op: op2, args: ba })
                if *op2 == flip_cmp(*op1) && aa.len() == 2 && ba.len() == 2 =>
            {
                expr_alpha_eq_with_map(&aa[0], ap, &ba[1], bp, map) && expr_alpha_eq_with_map(&aa[1], ap, &ba[0], bp, map)
            }
            (ExprKind::And(aa), ExprKind::And(ba)) | (ExprKind::Or(aa), ExprKind::Or(ba)) if aa.len() == ba.len() => {
                aa.iter().zip(ba).all(|(x, y)| pred_equiv(x, ap, false, y, bp, false, map, budget))
            }
            (ExprKind::Builtin { op: B::Implies, args: aa }, ExprKind::Builtin { op: B::Implies, args: ba })
                if aa.len() == 2 && ba.len() == 2 =>
            {
                pred_equiv(&aa[0], ap, false, &ba[0], bp, false, map, budget)
                    && pred_equiv(&aa[1], ap, false, &ba[1], bp, false, map, budget)
            }
            (ExprKind::Quant { kind: k1, bounds: b1, body: body1 }, ExprKind::Quant { kind: k2, bounds: b2, body: body2 }) if k1 == k2 => {
                quant_pred_equiv(*k1, b1, body1, ap, false, *k2, b2, body2, bp, false, map, budget)
            }
            _ => false,
        };
    }
    match (&*a.kind, &*b.kind) {
        (ExprKind::Bool(x), ExprKind::Bool(y)) => x != y,
        (ExprKind::Builtin { op: B::Eq, args: aa }, ExprKind::Builtin { op: B::Neq, args: ba })
        | (ExprKind::Builtin { op: B::Neq, args: aa }, ExprKind::Builtin { op: B::Eq, args: ba })
            if aa.len() == 2 && ba.len() == 2 =>
        {
            (expr_alpha_eq_with_map(&aa[0], ap, &ba[0], bp, map) && expr_alpha_eq_with_map(&aa[1], ap, &ba[1], bp, map))
                || (expr_alpha_eq_with_map(&aa[0], ap, &ba[1], bp, map) && expr_alpha_eq_with_map(&aa[1], ap, &ba[0], bp, map))
        }
        (ExprKind::Builtin { op: B::In, args: aa }, ExprKind::Builtin { op: B::NotIn, args: ba })
        | (ExprKind::Builtin { op: B::NotIn, args: aa }, ExprKind::Builtin { op: B::In, args: ba })
            if aa.len() == 2 && ba.len() == 2 =>
        {
            expr_alpha_eq_with_map(&aa[0], ap, &ba[0], bp, map) && expr_alpha_eq_with_map(&aa[1], ap, &ba[1], bp, map)
        }
        (
            ExprKind::Builtin { op: op1 @ (B::Lt | B::Le | B::Gt | B::Ge), args: aa },
            ExprKind::Builtin { op: op2 @ (B::Lt | B::Le | B::Gt | B::Ge), args: ba },
        ) if aa.len() == 2 && ba.len() == 2 => {
            let neg_op = negate_cmp(*op1);
            if *op2 == neg_op {
                expr_alpha_eq_with_map(&aa[0], ap, &ba[0], bp, map) && expr_alpha_eq_with_map(&aa[1], ap, &ba[1], bp, map)
            } else if *op2 == flip_cmp(neg_op) {
                expr_alpha_eq_with_map(&aa[0], ap, &ba[1], bp, map) && expr_alpha_eq_with_map(&aa[1], ap, &ba[0], bp, map)
            } else {
                false
            }
        }
        (ExprKind::And(aa), ExprKind::Or(ba)) | (ExprKind::Or(aa), ExprKind::And(ba)) if aa.len() == ba.len() => {
            aa.iter().zip(ba).all(|(x, y)| pred_equiv(x, ap, neg_a, y, bp, neg_b, map, budget))
        }
        (ExprKind::Builtin { op: B::Implies, args: aa }, ExprKind::And(ba)) if aa.len() == 2 && ba.len() == 2 => {
            pred_equiv(&aa[0], ap, false, &ba[0], bp, false, map, budget) && pred_equiv(&aa[1], ap, true, &ba[1], bp, false, map, budget)
        }
        (ExprKind::And(aa), ExprKind::Builtin { op: B::Implies, args: ba }) if aa.len() == 2 && ba.len() == 2 => {
            pred_equiv(&aa[0], ap, false, &ba[0], bp, false, map, budget) && pred_equiv(&aa[1], ap, false, &ba[1], bp, true, map, budget)
        }
        (
            ExprKind::Quant { kind: k1 @ QuantKind::Forall, bounds: b1, body: body1 },
            ExprKind::Quant { kind: k2 @ QuantKind::Exists, bounds: b2, body: body2 },
        )
        | (
            ExprKind::Quant { kind: k1 @ QuantKind::Exists, bounds: b1, body: body1 },
            ExprKind::Quant { kind: k2 @ QuantKind::Forall, bounds: b2, body: body2 },
        ) => quant_pred_equiv(*k1, b1, body1, ap, neg_a, *k2, b2, body2, bp, neg_b, map, budget),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn quant_pred_equiv(
    k1: QuantKind,
    b1: &[Bound],
    body1: &Expr,
    ap: bool,
    neg_a: bool,
    k2: QuantKind,
    b2: &[Bound],
    body2: &Expr,
    bp: bool,
    neg_b: bool,
    map: &mut Vec<(LocalId, LocalId)>,
    budget: &mut usize,
) -> bool {
    let Some((v1, s1, rest1)) = split_first_quant_bound(k1, b1, body1) else { return false };
    let Some((v2, s2, rest2)) = split_first_quant_bound(k2, b2, body2) else { return false };
    if !expr_alpha_eq_with_map(s1, ap, s2, bp, map) {
        return false;
    }
    let mark = map.len();
    match (&v1, &v2) {
        (BoundVars::Many(xs), BoundVars::Many(ys)) | (BoundVars::Tuple(xs), BoundVars::Tuple(ys)) if xs.len() == ys.len() => {
            for (&xi, &yi) in xs.iter().zip(ys) {
                map.push((xi, yi));
            }
        }
        _ => return false,
    }
    let ok = pred_equiv(&rest1, ap, neg_a, &rest2, bp, neg_b, map, budget);
    map.truncate(mark);
    ok
}

fn unwrap_cardinality(e: &Expr) -> Option<&Expr> {
    let ExprKind::Builtin { op: B::Cardinality, args } = &*peel_singleton_connectives(e).kind else {
        return None;
    };
    let [s] = args.as_slice() else { return None };
    Some(s)
}

fn parse_card_lower_bound(e: &Expr) -> Option<(&Expr, B, &Expr)> {
    let ExprKind::Builtin { op, args } = &*peel_singleton_connectives(e).kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    if let Some(s) = unwrap_cardinality(a) {
        if matches!(op, B::Ge | B::Gt | B::Eq) {
            return Some((s, *op, b));
        }
    }
    if let Some(s) = unwrap_cardinality(b) {
        let flipped = match op {
            B::Le => B::Ge,
            B::Lt => B::Gt,
            B::Eq => B::Eq,
            _ => return None,
        };
        return Some((s, flipped, a));
    }
    None
}

fn extract_eq_local(e: &Expr, target: LocalId) -> Option<&Expr> {
    let ExprKind::Builtin { op: B::Eq, args } = &*peel_singleton_connectives(e).kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    if matches!(&*a.kind, ExprKind::Local(l) if *l == target) && !mentions_local(b, target) {
        Some(b)
    } else if matches!(&*b.kind, ExprKind::Local(l) if *l == target) && !mentions_local(a, target) {
        Some(a)
    } else {
        None
    }
}

fn split_filter_eq_local(pred: &Expr, v: LocalId) -> Option<(Option<Expr>, Expr)> {
    let mut conjs = Vec::new();
    flatten_conjuncts(peel_singleton_connectives(pred), &mut conjs);
    let mut f_expr: Option<&Expr> = None;
    let mut rest: Vec<Expr> = Vec::new();
    for c in conjs {
        if let Some(f) = extract_eq_local(c, v) {
            if f_expr.is_some() {
                return None;
            }
            f_expr = Some(f);
        } else {
            if mentions_local(c, v) {
                return None;
            }
            rest.push(c.clone());
        }
    }
    let f = f_expr?.clone();
    let opt_p = match rest.len() {
        0 => None,
        1 => Some(rest.pop().unwrap()),
        _ => Some(Expr::new(ExprKind::And(rest), pred.span)),
    };
    Some((opt_p, f))
}

fn conj_alpha_eq(a: &Expr, ap: bool, b: &Expr, bp: bool, map: &[(LocalId, LocalId)]) -> bool {
    let (mut ca, mut cb) = (Vec::new(), Vec::new());
    flatten_conjuncts(peel_singleton_connectives(a), &mut ca);
    flatten_conjuncts(peel_singleton_connectives(b), &mut cb);
    ca.len() == cb.len()
        && ca
            .iter()
            .zip(&cb)
            .all(|(x, y)| expr_alpha_eq_with_map(peel_singleton_connectives(x), ap, peel_singleton_connectives(y), bp, map))
}

fn matches_filtered_set(fact_set: &Expr, fp: bool, base_set: &Expr, m: LocalId, opt_p: Option<&Expr>, in_prime: bool) -> bool {
    let fact_set = peel_singleton_connectives(fact_set);
    match opt_p {
        None => {
            if expr_alpha_eq(fact_set, fp, base_set, in_prime) {
                return true;
            }
            matches!(
                &*fact_set.kind,
                ExprKind::SetFilter { bound, pred }
                    if expr_alpha_eq(&bound.set, fp, base_set, in_prime)
                        && matches!(&*peel_singleton_connectives(pred).kind, ExprKind::Bool(true))
            )
        }
        Some(p_expr) => {
            let ExprKind::SetFilter { bound, pred } = &*fact_set.kind else { return false };
            let BoundVars::Many(m2_ids) = &bound.vars else { return false };
            let [m2] = m2_ids.as_slice() else { return false };
            expr_alpha_eq(&bound.set, fp, base_set, in_prime) && conj_alpha_eq(p_expr, in_prime, pred, fp, &[(m, *m2)])
        }
    }
}

fn is_var_pair_cmp(e: &Expr, expected_op: B, x_vars: &[LocalId], u_vars: &[LocalId]) -> bool {
    let inner = peel_singleton_connectives(e);
    if let ExprKind::Builtin { op: B::Not, args } = &*inner.kind {
        if args.len() == 1 {
            let flipped = match expected_op {
                B::Eq => B::Neq,
                B::Neq => B::Eq,
                _ => return false,
            };
            return is_var_pair_cmp(&args[0], flipped, x_vars, u_vars);
        }
    }
    let ExprKind::Builtin { op, args } = &*inner.kind else { return false };
    if *op != expected_op || args.len() != 2 {
        return false;
    }
    if x_vars.len() == 1 && u_vars.len() == 1 {
        let (x, u) = (x_vars[0], u_vars[0]);
        matches!(
            (&*args[0].kind, &*args[1].kind),
            (ExprKind::Local(a), ExprKind::Local(b)) if (*a == x && *b == u) || (*a == u && *b == x)
        )
    } else {
        let is_tuple_of = |expr: &Expr, ids: &[LocalId]| match &*expr.kind {
            ExprKind::Tuple(es) => {
                es.len() == ids.len() && es.iter().zip(ids).all(|(item, id)| matches!(&*item.kind, ExprKind::Local(l) if l == id))
            }
            _ => false,
        };
        (is_tuple_of(&args[0], x_vars) && is_tuple_of(&args[1], u_vars)) || (is_tuple_of(&args[0], u_vars) && is_tuple_of(&args[1], x_vars))
    }
}

/// Extract `(lhs, rhs)` from an extremum total-order comparison body:
/// - Under `\A` (`negated_exists == false`): non-strict `<=` / `>=`, or `~(a < b)` / `~(a > b)`,
///   optionally guarded by `u # x => ...` or `u = x \/ ...` (reflexive on `Int`).
/// - Under `~\E` (`negated_exists == true`): strict `<` / `>`, or `~(a <= b)` / `~(a >= b)`,
///   optionally conjoined with `u # x /\ ...`.
fn extract_extremum_cmp_pair<'a>(e: &'a Expr, x_vars: &[LocalId], u_vars: &[LocalId], strict: bool) -> Option<(&'a Expr, &'a Expr)> {
    let e = peel_singleton_connectives(e);
    match &*e.kind {
        ExprKind::Builtin { op: B::Le | B::Ge, args } if !strict && args.len() == 2 => Some((&args[0], &args[1])),
        ExprKind::Builtin { op: B::Lt | B::Gt, args } if strict && args.len() == 2 => Some((&args[0], &args[1])),
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => {
            let inner = peel_singleton_connectives(&args[0]);
            match &*inner.kind {
                ExprKind::Builtin { op: B::Lt | B::Gt, args } if !strict && args.len() == 2 => Some((&args[0], &args[1])),
                ExprKind::Builtin { op: B::Le | B::Ge, args } if strict && args.len() == 2 => Some((&args[0], &args[1])),
                _ => None,
            }
        }
        ExprKind::Builtin { op: B::Implies, args } if !strict && args.len() == 2 && is_var_pair_cmp(&args[0], B::Neq, x_vars, u_vars) => {
            extract_extremum_cmp_pair(&args[1], x_vars, u_vars, false)
        }
        ExprKind::Or(es) if !strict && es.len() == 2 => {
            if is_var_pair_cmp(&es[0], B::Eq, x_vars, u_vars) {
                extract_extremum_cmp_pair(&es[1], x_vars, u_vars, false)
            } else if is_var_pair_cmp(&es[1], B::Eq, x_vars, u_vars) {
                extract_extremum_cmp_pair(&es[0], x_vars, u_vars, false)
            } else {
                None
            }
        }
        ExprKind::And(es) if strict && es.len() == 2 => {
            if is_var_pair_cmp(&es[0], B::Neq, x_vars, u_vars) {
                extract_extremum_cmp_pair(&es[1], x_vars, u_vars, true)
            } else if is_var_pair_cmp(&es[1], B::Neq, x_vars, u_vars) {
                extract_extremum_cmp_pair(&es[0], x_vars, u_vars, true)
            } else {
                None
            }
        }
        _ => None,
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
        _ => (!mentions_local(step, s_var)).then_some(step),
    }
}

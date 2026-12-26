//! Set non-emptiness proving for `TotalityChecker`, including `SetFilter`
//! witness matching and `UNION` over indexed set families (`UNION {F(x) : x \in D}`).

use std::collections::HashMap;

use super::super::narrow::{expr_mentions_free_at, guard_proves_nonempty_set, set_elems_provably_nonempty};
use super::super::shape::*;
use super::super::{CheckEnv, ConstInfo, Shape, TotalityChecker};
use super::choose::{pred_alpha_eq_with_map, split_first_quant_bound};
use crate::optimize::phase::hir_util::{mentions_free_local, try_subst_local, try_subst_locals};
use crate::{builtins::Builtin as B, hir::*};

const MAX_NONEMPTY_DEPTH: usize = 16;
const MAX_FILTER_PEEL_DEPTH: usize = 8;

struct FilterLayer<'a> {
    vars: &'a BoundVars,
    pred: &'a Expr,
}

/// If `sub` (at priming `sub_prime`) is statically a subset of `target_dom`
/// (at priming `target_prime`) via nested `SetFilter` / `SetMinus` wrappers,
/// return the `SetFilter` predicate layers (innermost-to-outermost) that every
/// member of `sub` satisfies.
fn subset_domain_preds<'a>(sub: &'a Expr, sub_prime: bool, target_dom: &Expr, target_prime: bool) -> Option<Vec<FilterLayer<'a>>> {
    let target = peel_singleton_connectives(target_dom);
    let mut cur = sub;
    let mut layers = Vec::new();
    for _ in 0..=MAX_FILTER_PEEL_DEPTH {
        let unwrapped = peel_singleton_connectives(cur);
        if expr_alpha_eq(unwrapped, sub_prime, target, target_prime) {
            return Some(layers);
        }
        if layers.len() >= MAX_FILTER_PEEL_DEPTH {
            return None;
        }
        match &*unwrapped.kind {
            ExprKind::SetFilter { bound, pred } => {
                layers.push(FilterLayer { vars: &bound.vars, pred });
                cur = &bound.set;
            }
            ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
                cur = &args[0];
            }
            _ => return None,
        }
    }
    None
}

/// Collect `SetFilter` predicate layers directly enclosing `set` (up to `MAX_FILTER_PEEL_DEPTH`).
fn peel_set_filter_layers(set: &Expr) -> Vec<FilterLayer<'_>> {
    let mut cur = set;
    let mut layers = Vec::new();
    for _ in 0..MAX_FILTER_PEEL_DEPTH {
        let unwrapped = peel_singleton_connectives(cur);
        match &*unwrapped.kind {
            ExprKind::SetFilter { bound, pred } => {
                layers.push(FilterLayer { vars: &bound.vars, pred });
                cur = &bound.set;
            }
            ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
                cur = &args[0];
            }
            _ => break,
        }
    }
    layers
}

/// True iff `e` contains an uninlined `ExprKind::Let` node (whose separate `Def`
/// bodies are not rewritten by `visit::subst_locals_bounded`).
fn expr_has_let(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::Let { .. }) {
        return true;
    }
    let mut found = false;
    crate::visit::children(e, &mut |child| {
        if !found {
            found = expr_has_let(child);
        }
    });
    found
}

/// True iff any binder inside `e` declares a local matching `pred`, using the
/// canonical binder-scoped traversal in [`crate::visit::for_each_scoped_child`].
fn expr_binds_local_matching(e: &Expr, pred: &mut impl FnMut(LocalId) -> bool) -> bool {
    fn rec(e: &Expr, shadowed: &mut Vec<LocalId>, pred: &mut impl FnMut(LocalId) -> bool) -> bool {
        let base_len = shadowed.len();
        let mut found = false;
        crate::visit::for_each_scoped_child(e, shadowed, &mut |child, sh| {
            if sh[base_len..].iter().any(|&id| pred(id)) || rec(child, sh, pred) {
                found = true;
                false
            } else {
                true
            }
        });
        found
    }
    rec(e, &mut Vec::new(), pred)
}

/// Capture-avoidingly rename bound variables `from` to `to` in `expr`.
/// Fails closed (`None`) on binder arity/kind mismatch, uninlined `LET`,
/// inner-binder capture, or free-variable conflation.
fn rename_bound_vars(expr: &Expr, from: &BoundVars, to: &BoundVars) -> Option<Expr> {
    match (from, to) {
        (BoundVars::Many(fs), BoundVars::Many(ts)) if fs.len() == 1 && ts.len() == 1 => {
            let (f, t) = (fs[0], ts[0]);
            if f == t {
                return Some(expr.clone());
            }
            if expr_has_let(expr) || expr_binds_local_matching(expr, &mut |id| id == t) || mentions_free_local(expr, Some(t)) {
                return None;
            }
            try_subst_local(expr, f, &Expr::new(ExprKind::Local(t), expr.span))
        }
        (BoundVars::Tuple(fs), BoundVars::Tuple(ts)) if fs.len() == ts.len() => {
            if ts.iter().enumerate().any(|(i, t)| ts[i + 1..].contains(t)) {
                return None;
            }
            let mut map = HashMap::new();
            let mut targets = Vec::new();
            for (&f, &t) in fs.iter().zip(ts) {
                if f != t {
                    map.insert(f, Expr::new(ExprKind::Local(t), expr.span));
                    targets.push(t);
                }
            }
            if map.is_empty() {
                return Some(expr.clone());
            }
            if expr_has_let(expr) || expr_binds_local_matching(expr, &mut |id| targets.contains(&id)) {
                return None;
            }
            if targets.iter().any(|&t| !fs.contains(&t) && mentions_free_local(expr, Some(t))) {
                return None;
            }
            try_subst_locals(expr, &map)
        }
        _ => None,
    }
}

fn is_state_shift_node(e: &Expr) -> bool {
    matches!(
        &*e.kind,
        ExprKind::Builtin {
            op: B::Prime | B::Unchanged | B::Enabled | B::Always | B::Eventually | B::LeadsTo | B::Compose | B::WhilePlus,
            ..
        } | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::TemporalQuant { .. }
    )
}

/// True iff `e` may observe state variables or action/temporal context, so
/// substituting `e` inside `Prime` or another state-shifting operator could
/// alter its evaluation state.
fn expr_is_state_dependent(e: &Expr) -> bool {
    if is_state_shift_node(e)
        || matches!(
            &*e.kind,
            ExprKind::Var(_) | ExprKind::InstVar { .. } | ExprKind::At | ExprKind::Apply { .. } | ExprKind::OpArg(_) | ExprKind::Let { .. }
        )
    {
        return true;
    }
    let mut found = false;
    crate::visit::children(e, &mut |child| {
        if !found {
            found = expr_is_state_dependent(child);
        }
    });
    found
}

/// True iff a free occurrence of `target` in `e` lies inside a state-shifting
/// operator (`Prime`, `UNCHANGED`, `ENABLED`, or temporal/action modality).
fn local_occurs_under_state_shift(e: &Expr, target: LocalId) -> bool {
    fn rec(e: &Expr, target: LocalId, in_shift: bool, shadowed: &mut Vec<LocalId>) -> bool {
        if in_shift
            && !shadowed.contains(&target)
            && matches!(
                &*e.kind,
                ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) | ExprKind::Apply { op: OpRef::Param(l), .. }
                    if *l == target
            )
        {
            return true;
        }
        let next_shift = in_shift || is_state_shift_node(e);
        let mut found = false;
        crate::visit::for_each_scoped_child(e, shadowed, &mut |child, sh| {
            if rec(child, target, next_shift, sh) {
                found = true;
                false
            } else {
                true
            }
        });
        found
    }
    rec(e, target, false, &mut Vec::new())
}

/// Capture-avoidingly substitute a single-variable binder `from` with `repl` in `expr`,
/// declining substitution if a state-dependent `repl` would be captured under `Prime`
/// or another state-shifting operator.
fn subst_single_bound(expr: &Expr, from: &BoundVars, repl: &Expr) -> Option<Expr> {
    let BoundVars::Many(fs) = from else { return None };
    let [f] = fs.as_slice() else { return None };
    if expr_mentions_free_at(repl)
        || expr_has_let(expr)
        || expr_binds_local_matching(expr, &mut |id| mentions_free_local(repl, Some(id)))
        || (expr_is_state_dependent(repl) && local_occurs_under_state_shift(expr, *f))
    {
        return None;
    }
    try_subst_local(expr, *f, repl)
}

fn bound_var_pairs(a: &BoundVars, b: &BoundVars) -> Option<Vec<(LocalId, LocalId)>> {
    match (a, b) {
        (BoundVars::Many(xs), BoundVars::Many(us)) if xs.len() == 1 && us.len() == 1 => Some(vec![(xs[0], us[0])]),
        (BoundVars::Tuple(xs), BoundVars::Tuple(us)) if xs.len() == us.len() => Some(xs.iter().copied().zip(us.iter().copied()).collect()),
        _ => None,
    }
}

impl<'a> TotalityChecker<'a> {
    pub(super) fn is_set_provably_nonempty(&self, s: &Expr, in_prime: bool, env: &CheckEnv, steps: &mut usize) -> bool {
        self.is_set_provably_nonempty_rec(s, in_prime, env, steps, 0)
    }

    fn is_set_provably_nonempty_rec(&self, s: &Expr, in_prime: bool, env: &CheckEnv, steps: &mut usize, depth: usize) -> bool {
        if env.unreachable {
            return true;
        }
        if depth >= MAX_NONEMPTY_DEPTH || *steps == 0 || !self.inference_work.step() {
            return false;
        }
        *steps -= 1;
        if env.nonempty_sets.iter().any(|(ns, np)| expr_alpha_eq(s, in_prime, ns, *np))
            || env.proven_members.iter().any(|(_, ps, pp)| expr_alpha_eq(s, in_prime, ps, *pp))
        {
            return true;
        }
        match &*s.kind {
            ExprKind::SetEnum(es) => !es.is_empty(),
            ExprKind::Builtin { op: B::Boolean, args } if args.is_empty() => true,
            ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => true,
            ExprKind::Builtin { op: B::TLCEval, args } if args.len() == 1 => {
                self.is_set_provably_nonempty_rec(&args[0], in_prime, env, steps, depth + 1)
            }
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                self.is_set_provably_nonempty_rec(&args[0], in_prime, env, steps, depth + 1)
                    || (!self.inference_work.exceeded() && self.is_set_provably_nonempty_rec(&args[1], in_prime, env, steps, depth + 1))
            }
            ExprKind::Builtin { op: B::Times, args } if !args.is_empty() => {
                args.iter().all(|a| self.is_set_provably_nonempty_rec(a, in_prime, env, steps, depth + 1))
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
            ExprKind::Builtin { op: B::Union, args } if args.len() == 1 => {
                self.is_union_provably_nonempty(&args[0], in_prime, env, steps, depth + 1)
            }
            ExprKind::SetMap { bounds, .. } => {
                !bounds.is_empty() && bounds.iter().all(|b| self.is_set_provably_nonempty_rec(&b.set, in_prime, env, steps, depth + 1))
            }
            ExprKind::SetFilter { bound, pred } => {
                let pred_inner = peel_singleton_connectives(pred);
                if matches!(&*pred_inner.kind, ExprKind::Bool(true)) {
                    return self.is_set_provably_nonempty_rec(&bound.set, in_prime, env, steps, depth + 1);
                }
                self.set_filter_has_witness(bound, pred_inner, in_prime, env)
            }
            ExprKind::CfgLiteral(v) => matches!(&**v, tlx_front::cfg::CfgValue::Set(es) if !es.is_empty()),
            ExprKind::Const(c) => match self.consts.get(c) {
                Some(ConstInfo::Value(tlx_front::cfg::CfgValue::Set(es))) => !es.is_empty(),
                Some(ConstInfo::Subst(did)) => match &self.program.defs[did.idx()].kind {
                    DefKind::Op(body) => self.is_set_provably_nonempty_rec(body, false, &CheckEnv::default(), steps, depth + 1),
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        }
    }

    fn set_filter_has_witness(&self, bound: &Bound, pred: &Expr, in_prime: bool, env: &CheckEnv) -> bool {
        env.positive_facts.iter().any(|(fact, fp)| {
            if *fp != in_prime {
                return false;
            }
            let ExprKind::Quant { kind: QuantKind::Exists, bounds, body } = &*peel_singleton_connectives(fact).kind else {
                return false;
            };
            let Some((first_vars, first_set, rest_body)) = split_first_quant_bound(QuantKind::Exists, bounds, body) else {
                return false;
            };
            if subset_domain_preds(first_set, *fp, &bound.set, in_prime).is_none() {
                return false;
            }
            let Some(pairs) = bound_var_pairs(&bound.vars, &first_vars) else {
                return false;
            };
            pred_alpha_eq_with_map(pred, in_prime, &rest_body, *fp, &pairs)
        })
    }

    fn is_union_provably_nonempty(&self, set_of_sets: &Expr, in_prime: bool, env: &CheckEnv, steps: &mut usize, depth: usize) -> bool {
        if depth >= MAX_NONEMPTY_DEPTH || *steps == 0 || self.inference_work.exceeded() {
            return false;
        }
        let inner = peel_singleton_connectives(set_of_sets);
        if set_elems_provably_nonempty(self, inner) && self.is_set_provably_nonempty_rec(inner, in_prime, env, steps, depth + 1) {
            return true;
        }
        if self.inference_work.exceeded() {
            return false;
        }
        match &*inner.kind {
            ExprKind::SetEnum(es) => {
                es.iter().any(|e| !self.inference_work.exceeded() && self.is_set_provably_nonempty_rec(e, in_prime, env, steps, depth + 1))
            }
            ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
                self.is_union_provably_nonempty(&args[0], in_prime, env, steps, depth + 1)
                    || (!self.inference_work.exceeded() && self.is_union_provably_nonempty(&args[1], in_prime, env, steps, depth + 1))
            }
            ExprKind::SetMap { expr: body, bounds } if !bounds.is_empty() => {
                if self.is_union_setmap_unconditional_nonempty(body, bounds, in_prime, env, steps, depth) {
                    return true;
                }
                if !self.inference_work.exceeded() && bounds.len() == 1 {
                    return self.is_union_setmap_witness_nonempty(body, &bounds[0], in_prime, env, steps, depth);
                }
                false
            }
            _ => false,
        }
    }

    fn apply_bound_filter_layers(&self, bound: &Bound, in_prime: bool, env: &mut CheckEnv) -> bool {
        for layer in peel_set_filter_layers(&bound.set).into_iter().rev() {
            if let Some(renamed) = rename_bound_vars(layer.pred, layer.vars, &bound.vars) {
                self.apply_fact(&renamed, true, in_prime, env);
                if self.inference_work.exceeded() {
                    return false;
                }
            }
        }
        true
    }

    fn is_union_setmap_unconditional_nonempty(
        &self,
        body: &Expr,
        bounds: &[Bound],
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
        depth: usize,
    ) -> bool {
        let mut bound_locals = Vec::new();
        for b in bounds {
            for &id in b.vars.locals() {
                if env.locals.contains_key(&id) || bound_locals.contains(&id) {
                    return false;
                }
                bound_locals.push(id);
            }
        }
        if !self.is_set_provably_nonempty_rec(&bounds[0].set, in_prime, env, steps, depth + 1) {
            return false;
        }
        let mut local_env = env.clone();
        for (idx, b) in bounds.iter().enumerate() {
            if idx > 0 && !self.is_set_provably_nonempty_rec(&b.set, in_prime, &local_env, steps, depth + 1) {
                return false;
            }
            if self.inference_work.exceeded() {
                return false;
            }
            let elem = self.infer_set_elem(&b.set, in_prime, &self.var_shapes, &local_env, steps);
            if self.inference_work.exceeded() || self.bind_bound_vars_checked(&b.vars, &b.set, elem, in_prime, &mut local_env).is_none() {
                return false;
            }
            if !self.apply_bound_filter_layers(b, in_prime, &mut local_env) {
                return false;
            }
        }
        !self.inference_work.exceeded() && self.is_set_provably_nonempty_rec(body, in_prime, &local_env, steps, depth + 1)
    }

    fn is_union_setmap_witness_nonempty(
        &self,
        body: &Expr,
        bound: &Bound,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
        depth: usize,
    ) -> bool {
        let can_bind_target = !bound.vars.locals().iter().any(|l| env.locals.contains_key(l));
        let single_or_tuple = matches!(&bound.vars, BoundVars::Many(ids) if ids.len() == 1) || matches!(&bound.vars, BoundVars::Tuple(_));

        // Source A: non-empty filtered subset `{y \in D_sub : P(y)}` in `env.nonempty_sets`.
        if single_or_tuple {
            for (ns, np) in &env.nonempty_sets {
                if *np != in_prime || self.inference_work.exceeded() {
                    continue;
                }
                let Some(layers) = subset_domain_preds(ns, *np, &bound.set, in_prime) else { continue };
                if layers.is_empty() {
                    continue;
                }
                let preds: Vec<Expr> =
                    layers.into_iter().rev().filter_map(|layer| rename_bound_vars(layer.pred, layer.vars, &bound.vars)).collect();
                if !preds.is_empty() && self.check_union_witness_preds(body, bound, &preds, can_bind_target, in_prime, env, steps, depth) {
                    return true;
                }
            }
        }

        // Source B: existential fact `\E y \in D_sub : P(y)` in `env.positive_facts`.
        if single_or_tuple {
            for (fact, fp) in &env.positive_facts {
                if *fp != in_prime || self.inference_work.exceeded() {
                    continue;
                }
                let ExprKind::Quant { kind: QuantKind::Exists, bounds: qbounds, body: qbody } = &*peel_singleton_connectives(fact).kind
                else {
                    continue;
                };
                let Some((first_vars, first_set, rest_body)) = split_first_quant_bound(QuantKind::Exists, qbounds, qbody) else {
                    continue;
                };
                let Some(layers) = subset_domain_preds(first_set, *fp, &bound.set, in_prime) else { continue };
                let mut preds: Vec<Expr> =
                    layers.into_iter().rev().filter_map(|layer| rename_bound_vars(layer.pred, layer.vars, &bound.vars)).collect();
                if let Some(renamed_body) = rename_bound_vars(&rest_body, &first_vars, &bound.vars) {
                    preds.push(renamed_body);
                }
                if !preds.is_empty() && self.check_union_witness_preds(body, bound, &preds, can_bind_target, in_prime, env, steps, depth) {
                    return true;
                }
            }
        }

        // Source C: proven member `elem \in D_sub` in `env.proven_members`.
        if matches!(&bound.vars, BoundVars::Many(ids) if ids.len() == 1) {
            for (elem_e, ps, pp) in &env.proven_members {
                if *pp != in_prime || self.inference_work.exceeded() {
                    continue;
                }
                let Some(layers) = subset_domain_preds(ps, *pp, &bound.set, in_prime) else { continue };
                let Some(inst_body) = subst_single_bound(body, &bound.vars, elem_e) else { continue };
                let inst_preds: Vec<Expr> =
                    layers.into_iter().rev().filter_map(|layer| subst_single_bound(layer.pred, layer.vars, elem_e)).collect();
                if inst_preds.iter().any(|p| guard_proves_nonempty_set(self, p, true, &inst_body, in_prime, in_prime)) {
                    return true;
                }
                if inst_preds.is_empty() {
                    if self.is_set_provably_nonempty_rec(&inst_body, in_prime, env, steps, depth + 1) {
                        return true;
                    }
                } else {
                    let mut witness_env = env.clone();
                    for p in &inst_preds {
                        self.apply_fact(p, true, in_prime, &mut witness_env);
                        if self.inference_work.exceeded() {
                            return false;
                        }
                    }
                    if self.is_set_provably_nonempty_rec(&inst_body, in_prime, &witness_env, steps, depth + 1) {
                        return true;
                    }
                }
            }
        }

        false
    }

    #[allow(clippy::too_many_arguments)]
    fn check_union_witness_preds(
        &self,
        body: &Expr,
        bound: &Bound,
        preds: &[Expr],
        can_bind_target: bool,
        in_prime: bool,
        env: &CheckEnv,
        steps: &mut usize,
        depth: usize,
    ) -> bool {
        if preds.iter().any(|p| guard_proves_nonempty_set(self, p, true, body, in_prime, in_prime)) {
            return true;
        }
        if !can_bind_target || self.inference_work.exceeded() {
            return false;
        }
        let elem = self.infer_set_elem(&bound.set, in_prime, &self.var_shapes, env, steps);
        if self.inference_work.exceeded() {
            return false;
        }
        let mut witness_env = env.clone();
        if self.bind_bound_vars_checked(&bound.vars, &bound.set, elem, in_prime, &mut witness_env).is_none()
            || self.inference_work.exceeded()
            || !self.apply_bound_filter_layers(bound, in_prime, &mut witness_env)
        {
            return false;
        }
        for p in preds {
            self.apply_fact(p, true, in_prime, &mut witness_env);
            if self.inference_work.exceeded() {
                return false;
            }
        }
        self.is_set_provably_nonempty_rec(body, in_prime, &witness_env, steps, depth + 1)
    }
}

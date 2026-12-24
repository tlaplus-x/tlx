//! Syntactic analysis of temporal formulas: splitting a SPECIFICATION into
//! Init and Next, and classifying the parts of a PROPERTY that TLC checks
//! during breadth-first search.

use std::collections::HashMap;
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;

use crate::env::Env;
use crate::error::EvalError;
use crate::eval::Ctx;
use crate::interp::Interp;

/// A part of a PROPERTY that TLC checks during breadth-first search, with
/// the name TLC reports its violation by (see `classify_property`).
pub(super) enum PropPart {
    /// `[]P` with P a state predicate: checked like an invariant.
    Invariant(String, Expr),
    /// `[][A]_v`: checked on every transition.
    Action(String, Expr),
    /// A state predicate without `[]`: must hold in the initial states.
    Init(String, Expr),
    /// Anything else: a temporal (liveness) formula (reported by the name
    /// of its PROPERTY).
    Liveness(Expr),
}

/// TLC's error for a property that is trivially true
/// (EC.TLC_LIVE_FORMULA_TAUTOLOGY).
pub const TAUTOLOGY: &str = "Temporal formula is a tautology (its negation is unsatisfiable).";

mod classify;

pub(crate) use classify::{classify_property, tlc_has_value};

/// Whether `e` contains no primes, actions or temporal operators (`seen`:
/// definitions already being looked through).
fn is_state_level(ip: &Interp, e: &Expr, seen: &mut Vec<DefId>) -> bool {
    // ENABLED A is a state predicate, whatever A is.
    if matches!(&*e.kind, ExprKind::Builtin { op: B::Enabled, .. }) {
        return true;
    }
    let body_is_state_level = |kind: &DefKind, seen: &mut Vec<DefId>| match kind {
        DefKind::Op(body) | DefKind::Fn { body, .. } => is_state_level(ip, body, seen),
        DefKind::Pending => true,
    };
    let here = match &*e.kind {
        ExprKind::Builtin { op: B::Prime | B::Unchanged | B::Always | B::Eventually | B::LeadsTo, .. }
        | ExprKind::BoxAction { .. }
        | ExprKind::AngleAction { .. }
        | ExprKind::Fairness { .. }
        | ExprKind::TemporalQuant { .. } => false,
        ExprKind::Apply { op: OpRef::Def(d), .. } | ExprKind::OpArg(OpRef::Def(d)) => {
            let d = ip.redirect_def(*d);
            if seen.contains(&d) {
                true
            } else {
                seen.push(d);
                body_is_state_level(&ip.prog.defs[d.idx()].kind, seen)
            }
        }
        ExprKind::Let { defs, .. } => defs.iter().all(|d| body_is_state_level(&ip.prog.defs[d.idx()].kind, seen)),
        _ => true,
    };
    if !here {
        return false;
    }
    let mut ok = true;
    tlx_sema::visit::children(e, &mut |c| {
        if ok && !is_state_level(ip, c, seen) {
            ok = false;
        }
    });
    ok
}

/// Split `Init /\ [][Next]_vars /\ fairness` into its parts: `next` is
/// `(Next, vars, within)`, `within` the INSTANCE statement if
/// `[][Next]_vars` was found under the substitutions of an instance (TLC's
/// SpecProcessor then wraps Next in them: one unnamed action located there,
/// see `Interp::split_actions`); the temporal conjuncts other than
/// `[][Next]_vars` (fairness, ...) go to `temporal`; the initial parts to
/// `inits`, each with the INSTANCE statement it is under. `under`: the
/// INSTANCE statement `e` is under, if any. A labelled expression is SANY's
/// `LabelNode`, which `SpecProcessor.processConfigSpec` does not decompose:
/// it stays one initial part (if state-level) or one temporal conjunct.
pub(super) type NextPart = (Expr, Expr, Option<Span>);

pub(super) fn split_spec(
    ip: &Interp,
    e: &Expr,
    under: Option<Span>,
    inits: &mut Vec<(Expr, Option<Span>)>,
    next: &mut Option<NextPart>,
    temporal: &mut Vec<Expr>,
) {
    if e.labeled {
        if is_temporal(ip, e) {
            temporal.push(e.clone());
        } else {
            inits.push((e.clone(), under));
        }
        return;
    }
    match &*e.kind {
        ExprKind::And(es) => es.iter().for_each(|c| split_spec(ip, c, under, inits, next, temporal)),
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => match temporal_body(ip, *d) {
            // Only look through definitions that are themselves temporal.
            Some(body) => {
                let under = under.or_else(|| ip.prog.def_instance(ip.redirect_def(*d)).map(|(_, at)| at));
                split_spec(ip, body, under, inits, next, temporal)
            }
            None => inits.push((e.clone(), under)),
        },
        ExprKind::Let { body, .. } => split_spec(ip, body, under, inits, next, temporal),
        ExprKind::Apply { op: OpRef::Def(d), args } => {
            // An operator wrapping (part of) the behavior spec, e.g.
            // `MyNext([][Next]_vars)`, `LET id(a) == a IN id(Init /\ ...)` or
            // a parameterized instance's `I(7)!Spec`: split its body with the
            // arguments substituted (as TLC's SpecProcessor does, binding them
            // in a context). Fairness only (`Fair(v) == WF_v(Next)`) stays
            // one temporal conjunct.
            // (Not under an INSTANCE's substitutions: as `classify`.)
            if let Some(body) = unfold(ip, *d, args).filter(|b| under.is_none() && is_temporal(ip, b)) {
                let under = under.or_else(|| ip.prog.def_instance(ip.redirect_def(*d)).map(|(_, at)| at));
                let (mut i2, mut n2, mut t2) = (Vec::new(), next.clone(), Vec::new());
                split_spec(ip, &body, under, &mut i2, &mut n2, &mut t2);
                if !i2.is_empty() || n2.is_some() != next.is_some() {
                    inits.extend(i2);
                    *next = n2;
                    temporal.extend(t2);
                    return;
                }
            }
            if temporal_body(ip, *d).is_none() && !is_temporal(ip, e) {
                inits.push((e.clone(), under));
            } else {
                temporal.push(e.clone());
            }
        }
        ExprKind::Builtin { op: B::Always, args } => match &*args[0].kind {
            ExprKind::BoxAction { action, sub } if next.is_none() => *next = Some((action.clone(), sub.clone(), under)),
            _ => temporal.push(e.clone()),
        },
        ExprKind::Fairness { .. } | ExprKind::Builtin { op: B::Eventually | B::LeadsTo, .. } | ExprKind::TemporalQuant { .. } => {
            temporal.push(e.clone())
        }
        ExprKind::Quant { body, .. } if is_temporal(ip, body) => temporal.push(e.clone()),
        _ => inits.push((e.clone(), under)),
    }
}

/// The state variables that the subscript `sub` of the next-state relation
/// does not seem to contain (TLC's warning): those not among its
/// components, found as TLC's `SubscriptCollector` does, through tuples,
/// definitions, LET and instantiation; other expressions are ignored.
pub(super) fn vars_not_in_subscript(ip: &Interp, sub: &Expr) -> Vec<VarId> {
    /// The arguments of the definitions entered (for their parameters),
    /// each to be looked at in the scope it was found in.
    struct Scope<'a> {
        args: Vec<(LocalId, &'a Expr)>,
        up: Option<&'a Scope<'a>>,
    }
    fn collect<'a>(ip: &'a Interp, e: &'a Expr, scope: &Scope<'a>, depth: u32, out: &mut Vec<VarId>) {
        if depth > 64 {
            return;
        }
        match &*e.kind {
            ExprKind::Var(v) => out.push(*v),
            ExprKind::Tuple(es) => es.iter().for_each(|c| collect(ip, c, scope, depth + 1, out)),
            ExprKind::Let { body, .. } => collect(ip, body, scope, depth + 1, out),
            ExprKind::Local(l) => {
                if let (Some((_, arg)), Some(up)) = (scope.args.iter().find(|(p, _)| p == l), scope.up) {
                    collect(ip, arg, up, depth + 1, out);
                }
            }
            ExprKind::Apply { op: OpRef::Def(d), args } => {
                let d = ip.redirect_def(*d);
                if ip.has_def_value(d) {
                    return;
                }
                let def = &ip.prog.defs[d.idx()];
                if let DefKind::Op(body) = &def.kind {
                    let inner = Scope { args: def.params.iter().copied().zip(args.iter()).collect(), up: Some(scope) };
                    collect(ip, body, &inner, depth + 1, out);
                }
            }
            _ => {}
        }
    }
    let mut found = Vec::new();
    collect(ip, sub, &Scope { args: Vec::new(), up: None }, 0, &mut found);
    (0..ip.prog.vars.len()).map(|i| VarId(i as u32)).filter(|v| !found.contains(v)).collect()
}

/// A state predicate: no primes, actions or temporal operators.
pub(super) fn is_action_free(ip: &Interp, e: &Expr) -> bool {
    is_state_level(ip, e, &mut Vec::new())
}

/// Whether `e` contains temporal operators (through 0-ary definitions).
pub(super) fn is_temporal_expr(ip: &Interp, e: &Expr) -> bool {
    is_temporal(ip, e)
}

/// Result of probing a quantifier's bound domains in `Ctx::NONE` (empty state).
pub(super) enum ConstBoundsProbe {
    /// At least one bound domain evaluated to empty after evaluating every
    /// bound domain left-to-right.
    Empty,
    /// All bound domains are non-empty enumerable sets (`total`: product
    /// cardinality when `compute_details` is set and bounded by `usize::MAX`).
    NonEmpty { total: Option<usize> },
    /// Probing stopped on the active deterministic evaluation-step fuel budget.
    Incomplete,
    /// At least one bound could not be evaluated or validated in `Ctx::NONE`
    /// (state-dependent, non-enumerable, erroring, or invalid tuple shape).
    Failed,
}

/// Evaluate every bound domain of `bounds` in `Ctx::NONE` (without effects),
/// left-to-right, before checking emptiness, matching TLC's `ContextEnumerator`.
///
/// Refuses speculative probing when any bound domain expression (or captured
/// `env` binding) may transitively evaluate an effectful builtin (`IOExec`,
/// `TLCSet`, `PrintT`, ...), while still permitting pure state/action
/// constructs (`ENABLED`, primes, subscripted actions) even when unrelated
/// definitions in the module use effects.
///
/// When `compute_details` is `true`, also computes the bounded product
/// cardinality and validates `BoundVars::Tuple` element shapes when all domains
/// are non-empty (used by `classify::probe_forall`). When `false`, skips
/// streamed cardinality computation and post-emptiness tuple validation so
/// non-empty bounds return in `O(1)` (used by `liveness::Builder::formula`).
pub(super) fn probe_const_bounds(ip: &Arc<Interp>, bounds: &[Bound], env: &Env, compute_details: bool) -> ConstBoundsProbe {
    if bounds.is_empty() || exprs_may_have_effects(ip, bounds.iter().map(|b| b.set.clone()), env) {
        return ConstBoundsProbe::Failed;
    }
    let shape = ip.without_effects(|| -> Result<Option<(bool, Option<usize>)>, EvalError> {
        let mut any_empty = false;
        let mut total: Option<usize> = compute_details.then_some(1);
        let mut domains: Vec<(&BoundVars, crate::eval::BoundElems)> =
            if compute_details { Vec::with_capacity(bounds.len()) } else { Vec::new() };
        let mul_slots =
            |total: Option<usize>, len: usize, slots: usize| -> Option<usize> { (0..slots).try_fold(total?, |t, _| t.checked_mul(len)) };
        for b in bounds {
            let elems = match ip.bound_elems(&b.set, env, &Ctx::NONE) {
                Ok(e) => e,
                Err(e) if e.is_fuel_exhausted() => return Err(e),
                Err(_) => return Ok(None),
            };
            let slots = match &b.vars {
                BoundVars::Many(ls) => ls.len(),
                BoundVars::Tuple(_) => 1,
            };
            match &elems {
                crate::eval::BoundElems::Elems(e) => {
                    if e.is_empty() {
                        any_empty = true;
                    } else if !any_empty {
                        total = mul_slots(total, e.len(), slots);
                    }
                }
                crate::eval::BoundElems::Stream(v) => {
                    let empty = match tlx_value::ops::for_each_enumerated(v, &mut |_| Ok(false)) {
                        Ok(empty) => empty,
                        Err(_) if tlx_value::fuel::is_exhausted() => return Err(EvalError::fuel_exhausted()),
                        Err(_) => return Ok(None),
                    };
                    if empty {
                        any_empty = true;
                    } else if !any_empty && total.is_some() {
                        let card = match tlx_value::ops::cardinality(v) {
                            Ok(c) => usize::try_from(c).ok(),
                            Err(_) if tlx_value::fuel::is_exhausted() => return Err(EvalError::fuel_exhausted()),
                            Err(_) => None,
                        };
                        total = card.and_then(|c| mul_slots(total, c, slots));
                    }
                }
            }
            if compute_details {
                domains.push((&b.vars, elems));
            }
        }
        if any_empty {
            return Ok(Some((true, None)));
        }
        if compute_details {
            for (vars, elems) in &domains {
                if matches!(vars, BoundVars::Tuple(_)) {
                    match elems {
                        crate::eval::BoundElems::Elems(e) => {
                            for i in 0..e.len() {
                                match ip.bind_bound_vars(vars, e.get(i), env) {
                                    Ok(_) => {}
                                    Err(e) if e.is_fuel_exhausted() => return Err(e),
                                    Err(_) => return Ok(None),
                                }
                            }
                        }
                        crate::eval::BoundElems::Stream(_) => return Ok(None),
                    }
                }
            }
        }
        Ok(Some((false, total)))
    });
    match shape {
        Err(e) if e.is_fuel_exhausted() => ConstBoundsProbe::Incomplete,
        Err(_) | Ok(None) => ConstBoundsProbe::Failed,
        Ok(Some((true, _))) => ConstBoundsProbe::Empty,
        Ok(Some((false, total))) => ConstBoundsProbe::NonEmpty { total },
    }
}

/// The body of operator definition `d` (after cfg redirection) if it
/// contains temporal operators.
pub(super) fn temporal_body(ip: &Interp, d: DefId) -> Option<&Expr> {
    temporal_body_in(ip, d, &mut Vec::new())
}

/// `temporal_body`; `seen`: the definitions being looked through (a
/// recursive definition is not temporal through its recursive calls).
fn temporal_body_in<'a>(ip: &'a Interp, d: DefId, seen: &mut Vec<DefId>) -> Option<&'a Expr> {
    let d = ip.redirect_def(d);
    if seen.contains(&d) {
        return None;
    }
    let DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { return None };
    seen.push(d);
    let temporal = is_temporal_in(ip, body, seen);
    seen.pop();
    temporal.then_some(body)
}

/// Whether `e` (looking through definitions) contains temporal operators.
fn is_temporal(ip: &Interp, e: &Expr) -> bool {
    is_temporal_in(ip, e, &mut Vec::new())
}

fn is_temporal_in(ip: &Interp, e: &Expr, seen: &mut Vec<DefId>) -> bool {
    // (Definitions that refer to each other forever, e.g. through cfg
    // redirections `Init <- ReDefInit` with `ReDefInit == Init`, count as
    // not temporal here: evaluating them reports the runaway recursion.)
    if tlx_base::stack::low() {
        return false;
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::Always | B::Eventually | B::LeadsTo, .. } | ExprKind::Fairness { .. } => true,
        ExprKind::And(es) | ExprKind::Or(es) => es.iter().any(|c| is_temporal_in(ip, c, seen)),
        ExprKind::Builtin { op: B::Not | B::Implies | B::Equiv, args } => args.iter().any(|c| is_temporal_in(ip, c, seen)),
        ExprKind::If { then, els, .. } => is_temporal_in(ip, then, seen) || is_temporal_in(ip, els, seen),
        ExprKind::Quant { body, .. } | ExprKind::Let { body, .. } => is_temporal_in(ip, body, seen),
        // A temporal definition, or an operator applied to a temporal
        // formula (`id([]P)`).
        ExprKind::Apply { op, args } => {
            matches!(op, OpRef::Def(d) if temporal_body_in(ip, *d, seen).is_some()) || args.iter().any(|a| is_temporal_in(ip, a, seen))
        }
        _ => false,
    }
}

/// The body of definition `d` (after cfg redirection) applied to `args`,
/// with the arguments substituted for the parameters; operator arguments
/// (`F(_)` parameters given a definition or a LAMBDA) are applied in place.
/// `None` for a definition without a TLA+ body (native, cfg value) and when
/// a LET definition in the body uses a parameter (its body is a separate
/// definition that the substitution does not reach).
fn unfold(ip: &Interp, d: DefId, args: &[Expr]) -> Option<Expr> {
    let (d, body) = ip.plain_op_body(d)?;
    let def = &ip.prog.defs[d.idx()];
    if def.params.len() != args.len() || ip.has_def_value(d) {
        return None;
    }
    let map: HashMap<LocalId, Expr> = def.params.iter().copied().zip(args.iter().cloned()).collect();
    if tlx_sema::visit::let_uses_local(&ip.prog, body, &mut |l| map.contains_key(&l)) {
        return None;
    }
    let mut out = body.clone();
    subst(ip, &mut out, &map).then_some(out)
}

/// Substitute `map` in `e` (see `unfold`); false if an operator parameter is
/// applied but its argument is neither an operator nor a LAMBDA.
fn subst(ip: &Interp, e: &mut Expr, map: &HashMap<LocalId, Expr>) -> bool {
    struct SpecSubst<'a> {
        ip: &'a Interp,
        map: &'a HashMap<LocalId, Expr>,
    }
    impl tlx_sema::visit::LocalRewriter for SpecSubst<'_> {
        fn pre(&mut self, e: &Expr, shadowed: &[LocalId], _depth: usize) -> tlx_sema::visit::RewriteAction {
            match &*e.kind {
                ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) if !shadowed.contains(l) => {
                    self.map.get(l).map_or(tlx_sema::visit::RewriteAction::Keep, |r| tlx_sema::visit::RewriteAction::Replace(r.clone()))
                }
                _ => tlx_sema::visit::RewriteAction::Keep,
            }
        }

        fn apply_param(&mut self, l: LocalId, args: &mut Vec<Expr>, span: Span, _shadowed: &[LocalId]) -> tlx_sema::visit::RewriteAction {
            let Some(r) = self.map.get(&l) else {
                return tlx_sema::visit::RewriteAction::Keep;
            };
            match &*r.kind {
                ExprKind::OpArg(op) => {
                    tlx_sema::visit::RewriteAction::Replace(Expr::new(ExprKind::Apply { op: *op, args: std::mem::take(args) }, span))
                }
                ExprKind::Lambda { params, body } if params.len() == args.len() => {
                    let inner: HashMap<LocalId, Expr> = params.iter().copied().zip(std::mem::take(args)).collect();
                    let mut b = body.clone();
                    if subst(self.ip, &mut b, &inner) {
                        tlx_sema::visit::RewriteAction::Replace(b)
                    } else {
                        tlx_sema::visit::RewriteAction::Abort
                    }
                }
                _ => tlx_sema::visit::RewriteAction::Abort,
            }
        }
    }
    tlx_sema::visit::try_rewrite_locals(e, &mut Vec::new(), 0, &mut SpecSubst { ip, map })
}

/// Whether any expression in `exprs` (in `env`) may transitively evaluate an
/// effectful builtin (`IOExec`, `TLCSet`, `TLCGet`, `Print`, `RandomElement`,
/// ...), while permitting pure state/action constructs such as `ENABLED`,
/// primes, and subscripted actions even when unrelated module definitions use
/// effects.
pub(super) fn exprs_may_have_effects(ip: &Interp, exprs: impl IntoIterator<Item = Expr>, env: &Env) -> bool {
    ip.program_has_effects && ip.reaches_builtin(exprs.into_iter().collect(), &[env], |op| ip.is_effectful_builtin(op))
}

/// Whether any expression in `stack` or operator/thunk binding in `envs`
/// transitively reaches a builtin matching `matches_builtin` (or an unresolved
/// `DefKind::Pending` or lazy-callable value).
pub(super) fn reaches_builtin(ip: &Interp, stack: Vec<Expr>, envs: &[&Env], matches_builtin: impl FnMut(B) -> bool) -> bool {
    ip.reaches_builtin(stack, envs, matches_builtin)
}

impl super::InterpModel {
    /// Whether checking the invariants may evaluate volatile builtins (then
    /// every check counts, see `Model::invariant_key`).
    pub fn invariants_volatile(&self) -> bool {
        reaches_builtin(&self.ip, self.invariants.clone(), &[], |op| self.ip.is_effectful_builtin(op))
    }

    /// Expressions evaluated during state expansion (actions, constraints,
    /// invariants, action properties, and `VIEW`).
    fn step_roots(&self, extra_cap: usize) -> Vec<Expr> {
        let mut roots = Vec::with_capacity(
            extra_cap
                + self.actions.len()
                + self.constraints.len()
                + self.action_constraints.len()
                + self.invariants.len()
                + self.action_props.len()
                + usize::from(self.view.is_some()),
        );
        roots.extend(self.actions.iter().map(|a| a.expr.clone()));
        for es in [&self.constraints, &self.action_constraints, &self.invariants, &self.action_props] {
            roots.extend(es.iter().cloned());
        }
        roots.extend(self.view.iter().cloned());
        roots
    }

    /// Whether the search (`Init`, actions, constraints, invariants, action
    /// properties, or `VIEW`) may evaluate volatile builtins (random choices,
    /// `TLCGet`/`TLCSet` registers, printing, files, `IOExec`).
    pub fn search_is_volatile(&self) -> bool {
        let mut roots = self.step_roots(1);
        roots.push(self.init.clone());
        let envs: Vec<&Env> = self.actions.iter().map(|a| &a.env).collect();
        reaches_builtin(&self.ip, roots, &envs, |op| self.ip.is_effectful_builtin(op))
    }

    /// Whether state-expansion steps (actions, constraints, action constraints,
    /// invariants, action properties, or `VIEW`) may evaluate any effectful
    /// builtin or action composition (`\cdot`, which mutates `extra_generated`).
    pub(super) fn step_has_effects_or_compose(&self) -> bool {
        let roots = self.step_roots(0);
        let envs: Vec<&Env> = self.actions.iter().map(|a| &a.env).collect();
        reaches_builtin(&self.ip, roots, &envs, |op| self.ip.is_effectful_builtin(op) || op == B::Compose)
    }
}

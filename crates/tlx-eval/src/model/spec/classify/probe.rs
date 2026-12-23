//! Classification-spine dependency analysis and bounded probing helpers for
//! `PROPERTY` decomposition (`classify`).

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;

use super::{probe_forall, resolve_application, CEnv, ClassifyBinding, ForallProbe, MAX_LOWER_DEPTH};
use crate::env::{expr_depends_on_local, Binding, LocalDependencyOptions};
use crate::error::{ConfigErrorKind, EResult, EvalError};
use crate::eval::Ctx;
use crate::interp::Interp;
use crate::model::startup;
use tlx_value::Value;

/// Cumulative speculative-probe step budget across one `PROPERTY`
/// classification pass: element-binding iterations and probe-mode
/// classification nodes.
pub(super) const MAX_CLASSIFY_PROBE_STEPS: usize = 16_384;

/// Run `f` under the deterministic speculative-probe evaluation fuel unless
/// the current thread already has an active budget (which nested probes share).
pub(super) fn with_probe_fuel<R>(ip: &Arc<Interp>, f: impl FnOnce() -> R) -> R {
    if tlx_value::fuel::is_active() {
        f()
    } else {
        ip.with_eval_fuel(Interp::PROBE_PASS_FUEL, f)
    }
}

/// Whether `e` references a lexically scoped (`LET`) definition or contains a
/// `LET` node anywhere. A remaining `Apply`/`OpArg` to a strip-time LET
/// definition can capture a quantifier binder through that definition's body,
/// which a purely syntactic `local_uses` scan cannot follow; callers retain the
/// quantifier layer to stay sound when this returns true.
pub(super) fn references_scoped_def(ip: &Interp, e: &Expr, depth: usize) -> bool {
    if depth > MAX_LOWER_DEPTH {
        return true;
    }
    match &*e.kind {
        ExprKind::Let { .. } => true,
        ExprKind::Apply { op: OpRef::Def(d), args } => {
            ip.prog.def_is_let(*d)
                || ip.prog.def_is_let(ip.redirect_def(*d))
                || args.iter().any(|a| references_scoped_def(ip, a, depth + 1))
        }
        ExprKind::OpArg(OpRef::Def(d)) => ip.prog.def_is_let(*d) || ip.prog.def_is_let(ip.redirect_def(*d)),
        _ => {
            let mut found = false;
            tlx_sema::visit::children(e, &mut |c| {
                if !found && references_scoped_def(ip, c, depth + 1) {
                    found = true;
                }
            });
            found
        }
    }
}

/// Whether `e` can observe a target local, either syntactically/through
/// call-by-name bindings or by capturing it in an operator closure (a `LAMBDA`
/// or LET operator parameter applied in a bound domain).
pub(super) fn expr_observes_target(ip: &Interp, e: &Expr, env: &CEnv, targets: &[LocalId], active: &mut Vec<DefId>, depth: usize) -> bool {
    if depth > MAX_LOWER_DEPTH {
        return true;
    }
    if targets.is_empty() {
        return false;
    }
    let base = env.interp();
    if expr_depends_on_local(
        &ip.prog,
        e,
        &base,
        &mut |l| targets.contains(&l),
        LocalDependencyOptions { pending_matches: false, global_def_guard: false, guard_local_cycles: true },
    ) {
        return true;
    }
    scan_operator_closures(ip, e, env, targets, active, depth)
}

fn scan_operator_closures(ip: &Interp, e: &Expr, env: &CEnv, targets: &[LocalId], active: &mut Vec<DefId>, depth: usize) -> bool {
    if depth > MAX_LOWER_DEPTH {
        return true;
    }
    match &*e.kind {
        ExprKind::Apply { op: OpRef::Param(l), args } => {
            if operator_binding_observes(ip, *l, env, targets, active, depth + 1) {
                return true;
            }
            args.iter().any(|a| scan_operator_closures(ip, a, env, targets, active, depth + 1))
        }
        ExprKind::OpArg(OpRef::Param(l)) => operator_binding_observes(ip, *l, env, targets, active, depth + 1),
        ExprKind::Local(l) => match env.lookup(*l) {
            Some(ClassifyBinding::Lazy { expr, env: arg_env, active: inner_active }) => {
                let saved = std::mem::replace(active, inner_active.clone());
                let found = scan_operator_closures(ip, expr, arg_env, targets, active, depth + 1);
                *active = saved;
                found
            }
            Some(ClassifyBinding::Op(op)) => classify_op_observes_target(ip, op, targets, active, depth + 1),
            _ => false,
        },
        ExprKind::Apply { op: OpRef::Def(d), args } => {
            if (ip.prog.def_is_let(*d) || ip.prog.def_is_let(ip.redirect_def(*d)))
                && def_closures_observe(ip, *d, env, targets, active, depth + 1)
            {
                return true;
            }
            args.iter().any(|a| scan_operator_closures(ip, a, env, targets, active, depth + 1))
        }
        ExprKind::OpArg(OpRef::Def(d)) => {
            (ip.prog.def_is_let(*d) || ip.prog.def_is_let(ip.redirect_def(*d)))
                && def_closures_observe(ip, *d, env, targets, active, depth + 1)
        }
        ExprKind::Let { defs, body } => {
            if defs.iter().any(|d| def_closures_observe(ip, *d, env, targets, active, depth + 1)) {
                return true;
            }
            scan_operator_closures(ip, body, env, targets, active, depth + 1)
        }
        _ => {
            let mut found = false;
            tlx_sema::visit::children(e, &mut |c| {
                if !found && scan_operator_closures(ip, c, env, targets, active, depth + 1) {
                    found = true;
                }
            });
            found
        }
    }
}

fn def_closures_observe(ip: &Interp, d: DefId, env: &CEnv, targets: &[LocalId], active: &mut Vec<DefId>, depth: usize) -> bool {
    if depth > MAX_LOWER_DEPTH {
        return true;
    }
    let rd = ip.redirect_def(d);
    if active.contains(&rd) {
        return false;
    }
    let found = match &ip.prog.defs[rd.idx()].kind {
        DefKind::Op(body) => {
            active.push(rd);
            let r = scan_operator_closures(ip, body, env, targets, active, depth + 1);
            active.pop();
            r
        }
        DefKind::Fn { bounds, body } => {
            active.push(rd);
            let r = bounds.iter().any(|b| scan_operator_closures(ip, &b.set, env, targets, active, depth + 1))
                || scan_operator_closures(ip, body, env, targets, active, depth + 1);
            active.pop();
            r
        }
        DefKind::Pending => true,
    };
    found
}

fn operator_binding_observes(ip: &Interp, l: LocalId, env: &CEnv, targets: &[LocalId], active: &mut Vec<DefId>, depth: usize) -> bool {
    match env.lookup(l) {
        Some(ClassifyBinding::Op(op)) => classify_op_observes_target(ip, op, targets, active, depth + 1),
        Some(ClassifyBinding::Lazy { expr, env: arg_env, active: inner_active }) => {
            let saved = std::mem::replace(active, inner_active.clone());
            let found = expr_observes_target(ip, expr, arg_env, targets, active, depth + 1);
            *active = saved;
            found
        }
        _ => false,
    }
}

fn classify_op_observes_target(ip: &Interp, op: &super::ClassifyOp, targets: &[LocalId], active: &mut Vec<DefId>, depth: usize) -> bool {
    if depth > MAX_LOWER_DEPTH {
        return true;
    }
    match op {
        super::ClassifyOp::Lambda { params, body, env: lam_env } => {
            let filtered: Vec<LocalId> = targets.iter().copied().filter(|l| !params.contains(l)).collect();
            expr_observes_target(ip, body, lam_env, &filtered, active, depth + 1)
        }
        super::ClassifyOp::Ref(OpRef::Def(d)) => {
            let rd = ip.redirect_def(*d);
            if active.contains(&rd) {
                return false;
            }
            let Some((rd, body)) = ip.plain_op_body(*d) else { return false };
            active.push(rd);
            let found = expr_observes_target(ip, body, &CEnv::default(), targets, active, depth + 1);
            active.pop();
            found
        }
        super::ClassifyOp::Ref(_) => false,
    }
}

/// Whether probe-mode classification of `e` can observe a bound local in
/// `targets` (a concrete element binding supplied by an enclosing `\A`).
/// Mirrors the `classify` dispatch arms so values read only inside labelled,
/// `[]`, or leaf expressions are treated as opaque.
pub(super) fn spine_observes_locals(
    ip: &Arc<Interp>,
    e: &Expr,
    subs: bool,
    env: &CEnv,
    targets: &[LocalId],
    active: &mut Vec<DefId>,
    depth: usize,
) -> bool {
    if depth > MAX_LOWER_DEPTH {
        return true;
    }
    if targets.is_empty() || e.labeled || startup::trivial_bool_conjunct(ip, e).is_some() {
        return false;
    }
    match &*e.kind {
        ExprKind::And(es) => es.iter().any(|c| spine_observes_locals(ip, c, subs, env, targets, active, depth + 1)),
        ExprKind::Let { body, .. } => spine_observes_locals(ip, body, subs, env, targets, active, depth + 1),
        ExprKind::Local(l) => {
            if targets.contains(l) {
                return true;
            }
            match env.lookup(*l) {
                Some(ClassifyBinding::Lazy { expr, env: arg_env, active: inner_active }) => {
                    let saved = std::mem::replace(active, inner_active.clone());
                    let found = spine_observes_locals(ip, expr, subs, arg_env, targets, active, depth + 1);
                    *active = saved;
                    found
                }
                _ => false,
            }
        }
        ExprKind::Apply { .. } => {
            let Some(resolved) = resolve_application(ip, e, subs, env, active) else { return false };
            resolved.descend(active, |resolved, active| {
                spine_observes_locals(ip, &resolved.body, resolved.subs, &resolved.env, targets, active, depth + 1)
            })
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => {
            if bounds.is_empty() {
                return false;
            }
            for b in bounds {
                if expr_observes_target(ip, &b.set, env, targets, active, depth + 1) {
                    return true;
                }
            }
            let inner_locals: Vec<LocalId> = bounds.iter().flat_map(|b| b.vars.locals().iter().copied()).collect();
            let filtered: Vec<LocalId> = targets.iter().copied().filter(|l| !inner_locals.contains(l)).collect();
            if filtered.is_empty() {
                return false;
            }
            spine_observes_locals(ip, body, subs, env, &filtered, active, depth + 1)
        }
        ExprKind::Builtin { op: B::Always, .. } => false,
        _ => false,
    }
}

struct ValidationKey {
    expr: usize,
    subs: bool,
    active: Vec<DefId>,
    values: Vec<(LocalId, u64, Value)>,
}

impl PartialEq for ValidationKey {
    fn eq(&self, other: &Self) -> bool {
        self.expr == other.expr
            && self.subs == other.subs
            && self.active == other.active
            && self.values.len() == other.values.len()
            && self
                .values
                .iter()
                .zip(&other.values)
                .all(|((l, fp, v), (l2, fp2, v2))| l == l2 && fp == fp2 && tlx_value::order::eq_tlc(v, v2).unwrap_or(false))
    }
}

impl Eq for ValidationKey {}

impl Hash for ValidationKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.expr.hash(state);
        self.subs.hash(state);
        self.active.hash(state);
        for (local, fp, _) in &self.values {
            local.hash(state);
            fp.hash(state);
        }
    }
}

/// Maximum memoized deferred-validation results retained by one `PROPERTY`
/// classification pass. Admission failure falls back to uncached validation.
const MAX_VALIDATION_CACHE_ENTRIES: usize = 4096;

/// Memoized completed deferred validations for pure quantifier subtrees,
/// keyed by what the classification spine can observe: domain expressions and
/// concrete Boolean checks (opaque body predicates are not descended).
/// Shared monotonically for the whole `PROPERTY` classification pass.
#[derive(Default)]
pub(super) struct DomainValidationCache {
    done: HashMap<ValidationKey, ()>,
}

fn scan_local_ref(env: &CEnv, bound_values: &[(LocalId, Value)], l: LocalId, refs: &mut Vec<LocalId>, impure: &mut bool) {
    match env.lookup(l) {
        Some(ClassifyBinding::Lazy { .. }) | Some(ClassifyBinding::Op(_)) => *impure = true,
        Some(ClassifyBinding::Value(_)) => {
            if bound_values.iter().any(|(b, _)| *b == l) {
                refs.push(l);
            } else {
                *impure = true;
            }
        }
        None => {}
    }
}

/// Locals whose concrete values affect evaluation of a bound domain expression.
fn scan_bound_refs(e: &Expr, env: &CEnv, bound_values: &[(LocalId, Value)], refs: &mut Vec<LocalId>, impure: &mut bool, depth: usize) {
    if *impure {
        return;
    }
    if depth > MAX_LOWER_DEPTH {
        *impure = true;
        return;
    }
    match &*e.kind {
        ExprKind::Local(l) => scan_local_ref(env, bound_values, *l, refs, impure),
        ExprKind::Apply { .. } | ExprKind::OpArg(_) | ExprKind::Lambda { .. } | ExprKind::Let { .. } => {
            *impure = true;
        }
        _ => tlx_sema::visit::children(e, &mut |c| {
            if !*impure {
                scan_bound_refs(c, env, bound_values, refs, impure, depth + 1);
            }
        }),
    }
}

/// Locals whose concrete values affect deferred validation of `e`'s
/// classification spine: nested forall domain expressions, concrete Boolean
/// reads, and helper/operator expansions that follow the same spine arms as
/// validation. Opaque `[]` predicates and other leaf payloads are skipped.
/// Capturing or unresolved expansions disable caching conservatively.
#[allow(clippy::too_many_arguments)]
fn scan_body_validation_refs(
    ip: &Arc<Interp>,
    e: &Expr,
    subs: bool,
    env: &CEnv,
    bound_values: &[(LocalId, Value)],
    refs: &mut Vec<LocalId>,
    impure: &mut bool,
    active: &mut Vec<DefId>,
    depth: usize,
) {
    if *impure {
        return;
    }
    if depth > MAX_LOWER_DEPTH {
        *impure = true;
        return;
    }
    if e.labeled || startup::trivial_bool_conjunct(ip, e).is_some() {
        return;
    }
    match &*e.kind {
        ExprKind::And(es) => {
            for c in es {
                scan_body_validation_refs(ip, c, subs, env, bound_values, refs, impure, active, depth + 1);
                if *impure {
                    break;
                }
            }
        }
        ExprKind::Let { body, .. } => {
            scan_body_validation_refs(ip, body, subs, env, bound_values, refs, impure, active, depth + 1);
        }
        ExprKind::Local(l) => scan_local_ref(env, bound_values, *l, refs, impure),
        ExprKind::Apply { op: OpRef::Param(_), .. } => {
            // A dynamically supplied operator can have a different identity
            // (and captured environment) at each call while the enclosing
            // expression is shared; bypass caching rather than under-keying.
            if !subs {
                *impure = true;
            }
        }
        ExprKind::Apply { .. } => {
            let Some(resolved) = resolve_application(ip, e, subs, env, active) else { return };
            resolved.descend(active, |resolved, active| {
                scan_body_validation_refs(ip, &resolved.body, resolved.subs, &resolved.env, bound_values, refs, impure, active, depth + 1);
            });
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => {
            for b in bounds {
                scan_bound_refs(&b.set, env, bound_values, refs, impure, depth + 1);
                if *impure {
                    return;
                }
            }
            scan_body_validation_refs(ip, body, subs, env, bound_values, refs, impure, active, depth + 1);
        }
        ExprKind::Builtin { op: B::Always, .. } => {}
        _ => {}
    }
}

fn validation_key(
    ip: &Arc<Interp>,
    e: &Expr,
    subs: bool,
    env: &CEnv,
    active: &[DefId],
    bound_values: &[(LocalId, Value)],
) -> Option<ValidationKey> {
    let ExprKind::Quant { kind: QuantKind::Forall, bounds, body } = &*e.kind else { return None };
    let mut refs = Vec::new();
    let mut impure = false;
    for b in bounds {
        scan_bound_refs(&b.set, env, bound_values, &mut refs, &mut impure, 0);
        if impure {
            return None;
        }
    }
    let mut scan_active = active.to_vec();
    scan_body_validation_refs(ip, body, subs, env, bound_values, &mut refs, &mut impure, &mut scan_active, 0);
    if impure {
        return None;
    }
    refs.sort();
    refs.dedup();
    let mut values: Vec<(LocalId, u64, Value)> = bound_values
        .iter()
        .filter(|(l, _)| refs.binary_search(l).is_ok())
        .map(|(l, v)| Some((*l, tlx_value::fingerprint::fingerprint(v).ok()?, v.clone())))
        .collect::<Option<_>>()?;
    values.sort_by_key(|(l, _, _)| *l);
    Some(ValidationKey { expr: Arc::as_ptr(&e.kind) as usize, subs, active: active.to_vec(), values })
}

/// Re-check the startup classification checks (empty domains, concrete false
/// binders, and dependent-domain evidence) of quantifiers whose concrete
/// element probing was cut short by the shared probe budget. The pass skips
/// enumeration when the body is independent of the bound locals; pure
/// dependent suffixes are memoized by their referenced outer binding values so
/// equivalent subtrees are not replayed.
pub(super) fn validate_expression_domains(
    ip: &Arc<Interp>,
    e: &Expr,
    subs: bool,
    env: &CEnv,
    active: &[DefId],
    evidence: &mut HashMap<Span, bool>,
) -> EResult<()> {
    let mut active = active.to_vec();
    let mut cache = DomainValidationCache::default();
    ip.without_effects(|| validate_forall_domains(ip, e, subs, env, &mut active, &[], &mut cache, evidence, 0))
}

#[allow(clippy::too_many_arguments)]
fn validate_forall_domains(
    ip: &Arc<Interp>,
    e: &Expr,
    subs: bool,
    env: &CEnv,
    active: &mut Vec<DefId>,
    bound_values: &[(LocalId, Value)],
    cache: &mut DomainValidationCache,
    evidence: &mut HashMap<Span, bool>,
    depth: usize,
) -> EResult<()> {
    if depth > MAX_LOWER_DEPTH {
        return Ok(());
    }
    if e.labeled || startup::trivial_bool_conjunct(ip, e).is_some() {
        return Ok(());
    }
    match &*e.kind {
        ExprKind::And(es) => {
            for c in es {
                validate_forall_domains(ip, c, subs, env, active, bound_values, cache, evidence, depth + 1)?;
            }
            Ok(())
        }
        ExprKind::Let { body, .. } => validate_forall_domains(ip, body, subs, env, active, bound_values, cache, evidence, depth + 1),
        ExprKind::Local(l) => match env.lookup(*l) {
            Some(ClassifyBinding::Lazy { expr, env: arg_env, active: inner_active }) => {
                let saved = std::mem::replace(active, inner_active.clone());
                let r = validate_forall_domains(ip, expr, subs, arg_env, active, bound_values, cache, evidence, depth + 1);
                *active = saved;
                r
            }
            Some(ClassifyBinding::Value(Value::Bool(false))) => {
                let cname = ip.prog.locals[l.idx()].name.to_string();
                Err(EvalError::config(ConfigErrorKind::SpecTrivial, format!("The spec is trivially false because {cname} is false.")))
            }
            _ => Ok(()),
        },
        ExprKind::Apply { .. } => {
            let Some(resolved) = resolve_application(ip, e, subs, env, active) else { return Ok(()) };
            resolved.descend(active, |resolved, active| {
                validate_forall_domains(ip, &resolved.body, resolved.subs, &resolved.env, active, bound_values, cache, evidence, depth + 1)
            })
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => {
            let key = validation_key(ip, e, subs, env, active, bound_values);
            if let Some(key) = &key {
                if cache.done.contains_key(key) {
                    return Ok(());
                }
            }
            let outcome = (|| -> EResult<()> {
                if bounds.is_empty() {
                    return Ok(());
                }
                let total = match probe_forall(ip, bounds, env) {
                    ForallProbe::Empty => {
                        return Err(EvalError::config(ConfigErrorKind::Tautology, super::super::TAUTOLOGY));
                    }
                    ForallProbe::Incomplete => return Err(EvalError::fuel_exhausted()),
                    ForallProbe::NotForall => {
                        evidence.entry(e.span).and_modify(|v| *v &= false).or_insert(false);
                        return Ok(());
                    }
                    ForallProbe::NonEmpty { total } => {
                        evidence.entry(e.span).and_modify(|v| *v &= true).or_insert(true);
                        total
                    }
                };
                let bound_locals: Vec<LocalId> = bounds.iter().flat_map(|b| b.vars.locals().iter().copied()).collect();
                let mut spine_active = active.clone();
                let references = spine_observes_locals(ip, body, subs, env, &bound_locals, &mut spine_active, depth + 1);
                if !references {
                    return validate_forall_domains(ip, body, subs, env, active, bound_values, cache, evidence, depth + 1);
                }
                let limit = usize::try_from(tlx_value::limits::growth_limit()).unwrap_or(usize::MAX);
                if total.is_none_or(|n| n > limit) {
                    return Ok(());
                }
                let base = env.interp();
                let mut failed: Option<EvalError> = None;
                let mut loop_active = active.clone();
                ip.for_each_binding(bounds, &base, &Ctx::NONE, &mut |env2| {
                    let mut entries = Vec::with_capacity(bound_locals.len());
                    let mut next_values = bound_values.to_vec();
                    for l in &bound_locals {
                        match env2.lookup(*l) {
                            Some(Binding::Val(v)) => {
                                entries.push((*l, ClassifyBinding::Value(v.clone())));
                                next_values.push((*l, v.clone()));
                            }
                            _ => {
                                failed = Some(EvalError::new("internal error: quantifier binder is not a value"));
                                return Ok(false);
                            }
                        }
                    }
                    let elenv = env.bind_entries(ip, entries);
                    match validate_forall_domains(ip, body, subs, &elenv, &mut loop_active, &next_values, cache, evidence, depth + 1) {
                        Ok(()) => Ok(true),
                        Err(e) => {
                            failed = Some(e);
                            Ok(false)
                        }
                    }
                })?;
                if let Some(e) = failed {
                    return Err(e);
                }
                Ok(())
            })();
            if outcome.is_ok() {
                if let Some(key) = key {
                    if cache.done.len() < MAX_VALIDATION_CACHE_ENTRIES {
                        cache.done.insert(key, ());
                    }
                }
            }
            outcome
        }
        _ => Ok(()),
    }
}

//! Classification-spine dependency analysis and bounded probing helpers for
//! `PROPERTY` decomposition (`classify`).

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;

use super::{probe_forall, resolve_application, CEnv, ClassifyBinding, ForallProbe, MAX_LOWER_DEPTH};
use crate::env::{expr_depends_on_local, Binding, Env, LocalDependencyOptions};
use crate::error::{ConfigErrorKind, EResult, EvalError};
use crate::eval::Ctx;
use crate::interp::Interp;
use crate::model::startup;
use tlx_value::Value;

/// Cumulative speculative-probe step budget across one `PROPERTY`
/// classification pass: element-binding iterations and probe-mode
/// classification nodes.
pub(super) const MAX_CLASSIFY_PROBE_STEPS: usize = 16_384;

/// Per-quantifier streamed-validation binding cap (`CODE-15`): covers pure
/// streamed products above default `-maxSetSize` (e.g. `1..1001 \X 1..1001`)
/// without truncating smaller nested dependent domains.
const MAX_STREAMED_VALIDATION_BINDINGS: usize = 2_000_000;

/// Maximum per-quantifier product cardinality for probing and deferred
/// streamed validation of spine-observing constant quantifiers.
pub(super) fn validation_binding_limit() -> usize {
    usize::try_from(tlx_value::limits::growth_limit()).unwrap_or(usize::MAX).max(MAX_STREAMED_VALIDATION_BINDINGS)
}

/// Outcome of deferred quantifier domain validation (`validate_forall_domains`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ValidationSummary {
    /// Whether any validated branch produces a runtime property part
    /// (anything other than trivial `TRUE` or a `Bool(true)` quantifier binder).
    pub(super) any_runtime: bool,
    /// Whether validation visited every branch completely without hitting a
    /// depth, cardinality, or streamed-binding cap.
    pub(super) complete: bool,
}

impl ValidationSummary {
    const fn trivial_true() -> Self {
        Self { any_runtime: false, complete: true }
    }

    const fn runtime() -> Self {
        Self { any_runtime: true, complete: true }
    }

    const fn incomplete() -> Self {
        Self { any_runtime: true, complete: false }
    }

    fn merge(&mut self, other: Self) {
        self.any_runtime |= other.any_runtime;
        self.complete &= other.complete;
    }
}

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

/// Maximum disjoint validated integer runs tracked per interval-cache key
/// (`CODE-15`).
const MAX_INTERVAL_RUNS: usize = 64;

/// Cache key for a single-variable integer-interval slot (`slot_idx`) of a
/// quantifier, keyed by every outer binding value observed by inner sibling
/// domain expressions (`slots[..slot_idx]`) or the quantifier's spine `body`.
struct IntervalCacheKey {
    expr: usize,
    slot_idx: usize,
    subs: bool,
    active: Vec<DefId>,
    values: Vec<(LocalId, u64, Value)>,
}

impl PartialEq for IntervalCacheKey {
    fn eq(&self, other: &Self) -> bool {
        self.expr == other.expr
            && self.slot_idx == other.slot_idx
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

impl Eq for IntervalCacheKey {}

impl Hash for IntervalCacheKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.expr.hash(state);
        self.slot_idx.hash(state);
        self.subs.hash(state);
        self.active.hash(state);
        for (local, fp, _) in &self.values {
            local.hash(state);
            fp.hash(state);
        }
    }
}

/// Half-open integer range `[lo, end)` completely validated for an
/// [`IntervalCacheKey`], preserving whether any element produced runtime parts.
#[derive(Clone, Copy)]
struct ValidatedInterval {
    lo: i64,
    end: i64,
    any_runtime: bool,
}

/// Memoized completed deferred validations for pure quantifier subtrees and
/// validated integer-interval subranges, keyed by what the classification
/// spine can observe: domain expressions and concrete Boolean checks (opaque
/// body predicates are not descended). Stores [`ValidationSummary`] /
/// `any_runtime` so hits preserve whether runtime parts exist (`CODE-09`).
/// Shared monotonically for the whole `PROPERTY` classification pass.
#[derive(Default)]
pub(super) struct DomainValidationCache {
    done: HashMap<ValidationKey, ValidationSummary>,
    intervals: HashMap<IntervalCacheKey, Vec<ValidatedInterval>>,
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
/// A `Lazy` binding introduced by expanding a helper *inside* the keyed root
/// (`root_env.lookup(l).is_none()`) is followed back toward `root_env`; any
/// `Lazy`/`Op` binding already present in `root_env` marks the scan impure.
#[allow(clippy::too_many_arguments)]
fn scan_bound_refs(
    e: &Expr,
    env: &CEnv,
    root_env: &CEnv,
    bound_values: &[(LocalId, Value)],
    refs: &mut Vec<LocalId>,
    impure: &mut bool,
    depth: usize,
) {
    if *impure {
        return;
    }
    if depth > MAX_LOWER_DEPTH {
        *impure = true;
        return;
    }
    match &*e.kind {
        ExprKind::Local(l) => match env.lookup(*l) {
            Some(ClassifyBinding::Lazy { expr, env: arg_env, .. }) if root_env.lookup(*l).is_none() => {
                scan_bound_refs(expr, arg_env, root_env, bound_values, refs, impure, depth + 1);
            }
            _ => scan_local_ref(env, bound_values, *l, refs, impure),
        },
        ExprKind::Apply { .. } | ExprKind::OpArg(_) | ExprKind::Lambda { .. } | ExprKind::Let { .. } => {
            *impure = true;
        }
        _ => tlx_sema::visit::children(e, &mut |c| {
            if !*impure {
                scan_bound_refs(c, env, root_env, bound_values, refs, impure, depth + 1);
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
    root_env: &CEnv,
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
                scan_body_validation_refs(ip, c, subs, env, root_env, bound_values, refs, impure, active, depth + 1);
                if *impure {
                    break;
                }
            }
        }
        ExprKind::Let { body, .. } => {
            scan_body_validation_refs(ip, body, subs, env, root_env, bound_values, refs, impure, active, depth + 1);
        }
        ExprKind::Local(l) => match env.lookup(*l) {
            Some(ClassifyBinding::Lazy { expr, env: arg_env, active: inner_active }) if root_env.lookup(*l).is_none() => {
                let saved = std::mem::replace(active, inner_active.clone());
                scan_body_validation_refs(ip, expr, subs, arg_env, root_env, bound_values, refs, impure, active, depth + 1);
                *active = saved;
            }
            _ => scan_local_ref(env, bound_values, *l, refs, impure),
        },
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
                scan_body_validation_refs(
                    ip,
                    &resolved.body,
                    resolved.subs,
                    &resolved.env,
                    root_env,
                    bound_values,
                    refs,
                    impure,
                    active,
                    depth + 1,
                );
            });
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => {
            for b in bounds {
                scan_bound_refs(&b.set, env, root_env, bound_values, refs, impure, depth + 1);
                if *impure {
                    return;
                }
            }
            scan_body_validation_refs(ip, body, subs, env, root_env, bound_values, refs, impure, active, depth + 1);
        }
        ExprKind::Builtin { op: B::Always, .. } => {}
        _ => {}
    }
}

fn build_key_values(mut refs: Vec<LocalId>, bound_values: &[(LocalId, Value)]) -> Option<Vec<(LocalId, u64, Value)>> {
    refs.sort();
    refs.dedup();
    let mut values: Vec<(LocalId, u64, Value)> = bound_values
        .iter()
        .filter(|(l, _)| refs.binary_search(l).is_ok())
        .map(|(l, v)| Some((*l, tlx_value::fingerprint::fingerprint(v).ok()?, v.clone())))
        .collect::<Option<_>>()?;
    values.sort_by_key(|(l, _, _)| *l);
    Some(values)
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
        scan_bound_refs(&b.set, env, env, bound_values, &mut refs, &mut impure, 0);
        if impure {
            return None;
        }
    }
    let mut scan_active = active.to_vec();
    scan_body_validation_refs(ip, body, subs, env, env, bound_values, &mut refs, &mut impure, &mut scan_active, 0);
    if impure {
        return None;
    }
    let values = build_key_values(refs, bound_values)?;
    Some(ValidationKey { expr: Arc::as_ptr(&e.kind) as usize, subs, active: active.to_vec(), values })
}

type InterpSlot<'a> = (&'a BoundVars, Option<LocalId>, crate::eval::BoundElems);

fn slot_locals<'a>(slot: &'a InterpSlot<'a>) -> &'a [LocalId] {
    match &slot.1 {
        Some(l) => std::slice::from_ref(l),
        None => slot.0.locals(),
    }
}

#[allow(clippy::too_many_arguments)]
fn interval_slot_key(
    ip: &Arc<Interp>,
    e: &Expr,
    slots: &[InterpSlot<'_>],
    slot_sets: &[&Expr],
    slot_idx: usize,
    body: &Expr,
    subs: bool,
    quant_env: &CEnv,
    cur_env: &CEnv,
    active: &[DefId],
    bound_values: &[(LocalId, Value)],
) -> Option<IntervalCacheKey> {
    for slot in &slots[..=slot_idx] {
        let shadows = slot_locals(slot).iter().any(|l| cur_env.lookup(*l).is_some() || bound_values.iter().any(|(b, _)| b == l));
        if shadows {
            return None;
        }
    }
    let mut refs = Vec::new();
    let mut impure = false;
    for &set in &slot_sets[..slot_idx] {
        scan_bound_refs(set, quant_env, quant_env, bound_values, &mut refs, &mut impure, 0);
        if impure {
            return None;
        }
    }
    let mut scan_active = active.to_vec();
    scan_body_validation_refs(ip, body, subs, cur_env, cur_env, bound_values, &mut refs, &mut impure, &mut scan_active, 0);
    if impure {
        return None;
    }
    let values = build_key_values(refs, bound_values)?;
    Some(IntervalCacheKey { expr: Arc::as_ptr(&e.kind) as usize, slot_idx, subs, active: active.to_vec(), values })
}

fn uncovered_interval_subranges(runs: &[ValidatedInterval], lo: i64, end: i64, acc: &mut ValidationSummary) -> Vec<(i64, i64)> {
    let mut uncovered = Vec::new();
    let mut cur = lo;
    for seg in runs {
        if seg.end <= cur {
            continue;
        }
        if seg.lo >= end {
            break;
        }
        if seg.lo > cur {
            uncovered.push((cur, seg.lo));
        }
        acc.merge(ValidationSummary { any_runtime: seg.any_runtime, complete: true });
        cur = seg.end.min(end);
        if cur >= end {
            break;
        }
    }
    if cur < end {
        uncovered.push((cur, end));
    }
    uncovered
}

fn insert_interval_run(runs: &mut Vec<ValidatedInterval>, lo: i64, end: i64, any_runtime: bool) {
    if lo >= end {
        return;
    }
    let insert_at = runs.partition_point(|r| r.lo < lo);
    if (insert_at > 0 && runs[insert_at - 1].end > lo) || (insert_at < runs.len() && runs[insert_at].lo < end) {
        return;
    }
    if insert_at > 0 && runs[insert_at - 1].end == lo && runs[insert_at - 1].any_runtime == any_runtime {
        runs[insert_at - 1].end = end;
        if insert_at < runs.len() && runs[insert_at].lo == end && runs[insert_at].any_runtime == any_runtime {
            runs[insert_at - 1].end = runs[insert_at].end;
            runs.remove(insert_at);
        }
        return;
    }
    if insert_at < runs.len() && runs[insert_at].lo == end && runs[insert_at].any_runtime == any_runtime {
        runs[insert_at].lo = lo;
        return;
    }
    if runs.len() < MAX_INTERVAL_RUNS {
        runs.insert(insert_at, ValidatedInterval { lo, end, any_runtime });
    }
}

struct ValidationState {
    cache: DomainValidationCache,
    evidence: HashMap<Span, bool>,
}

/// Re-check the startup classification checks (empty domains, non-empty closed
/// constant tuple-binder mismatches, trivial `FALSE` conjuncts, concrete false
/// binders, all-`TRUE` completion, and dependent-domain evidence) of quantifiers
/// whose concrete element probing was cut short by the shared probe budget. The pass skips
/// enumeration when the body is independent of the bound locals; pure
/// dependent suffixes and integer-interval subranges are memoized by their
/// referenced outer binding values so equivalent subtrees are not replayed.
pub(super) fn validate_expression_domains(
    ip: &Arc<Interp>,
    e: &Expr,
    subs: bool,
    env: &CEnv,
    active: &[DefId],
    evidence: &mut HashMap<Span, bool>,
) -> EResult<ValidationSummary> {
    let mut active = active.to_vec();
    let mut state = ValidationState { cache: DomainValidationCache::default(), evidence: HashMap::new() };
    let summary = ip.without_effects(|| validate_forall_domains(ip, e, subs, env, &mut active, &[], &mut state, 0))?;
    // Commit positive dependent-domain evidence only when validation visited
    // every binding completely; incomplete passes mark observed spans `false`
    // so an unverified tail cannot hoist `[]` over a state-dependent bound.
    for (span, ok) in state.evidence {
        let merged = ok && summary.complete;
        evidence.entry(span).and_modify(|v| *v &= merged).or_insert(merged);
    }
    Ok(summary)
}

#[allow(clippy::too_many_arguments)]
fn validate_forall_domains(
    ip: &Arc<Interp>,
    e: &Expr,
    subs: bool,
    env: &CEnv,
    active: &mut Vec<DefId>,
    bound_values: &[(LocalId, Value)],
    state: &mut ValidationState,
    depth: usize,
) -> EResult<ValidationSummary> {
    if depth > MAX_LOWER_DEPTH {
        return Ok(ValidationSummary::incomplete());
    }
    if e.labeled {
        return Ok(ValidationSummary::runtime());
    }
    if let Some((b, cname)) = startup::trivial_bool_conjunct(ip, e) {
        if !b {
            return Err(EvalError::config(ConfigErrorKind::SpecTrivial, format!("The spec is trivially false because {cname} is false.")));
        }
        return Ok(ValidationSummary::trivial_true());
    }
    match &*e.kind {
        ExprKind::And(es) => {
            let mut acc = ValidationSummary::trivial_true();
            for c in es {
                acc.merge(validate_forall_domains(ip, c, subs, env, active, bound_values, state, depth + 1)?);
            }
            Ok(acc)
        }
        ExprKind::Let { body, .. } => validate_forall_domains(ip, body, subs, env, active, bound_values, state, depth + 1),
        ExprKind::Local(l) => match env.lookup(*l) {
            Some(ClassifyBinding::Lazy { expr, env: arg_env, active: inner_active }) => {
                let saved = std::mem::replace(active, inner_active.clone());
                let r = validate_forall_domains(ip, expr, subs, arg_env, active, bound_values, state, depth + 1);
                *active = saved;
                r
            }
            Some(ClassifyBinding::Value(Value::Bool(true))) => Ok(ValidationSummary::trivial_true()),
            Some(ClassifyBinding::Value(Value::Bool(false))) => {
                let cname = ip.prog.locals[l.idx()].name.to_string();
                Err(EvalError::config(ConfigErrorKind::SpecTrivial, format!("The spec is trivially false because {cname} is false.")))
            }
            _ => Ok(ValidationSummary::runtime()),
        },
        ExprKind::Apply { .. } => {
            let Some(resolved) = resolve_application(ip, e, subs, env, active) else {
                return Ok(ValidationSummary::runtime());
            };
            resolved.descend(active, |resolved, active| {
                validate_forall_domains(ip, &resolved.body, resolved.subs, &resolved.env, active, bound_values, state, depth + 1)
            })
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => {
            validate_quant_domains(ip, e, bounds, body, subs, env, active, bound_values, state, depth)
        }
        _ => Ok(ValidationSummary::runtime()),
    }
}

#[allow(clippy::too_many_arguments)]
fn validate_quant_domains(
    ip: &Arc<Interp>,
    e: &Expr,
    bounds: &[Bound],
    body: &Expr,
    subs: bool,
    env: &CEnv,
    active: &mut Vec<DefId>,
    bound_values: &[(LocalId, Value)],
    state: &mut ValidationState,
    depth: usize,
) -> EResult<ValidationSummary> {
    let key = validation_key(ip, e, subs, env, active, bound_values);
    if let Some(key) = &key {
        if let Some(&summary) = state.cache.done.get(key) {
            return Ok(summary);
        }
    }
    let outcome = (|| -> EResult<ValidationSummary> {
        if bounds.is_empty() {
            return Ok(ValidationSummary::runtime());
        }
        let total = match probe_forall(ip, bounds, env) {
            ForallProbe::Empty => {
                return Err(EvalError::config(ConfigErrorKind::Tautology, super::super::TAUTOLOGY));
            }
            ForallProbe::ConstError(err) => return Err(err),
            ForallProbe::Incomplete => return Err(EvalError::fuel_exhausted()),
            ForallProbe::NotForall => {
                state.evidence.entry(e.span).and_modify(|v| *v &= false).or_insert(false);
                return Ok(ValidationSummary::runtime());
            }
            ForallProbe::NonEmpty { total } => {
                state.evidence.entry(e.span).and_modify(|v| *v &= true).or_insert(true);
                total
            }
        };
        let bound_locals: Vec<LocalId> = bounds.iter().flat_map(|b| b.vars.locals().iter().copied()).collect();
        let mut spine_active = active.clone();
        let references = spine_observes_locals(ip, body, subs, env, &bound_locals, &mut spine_active, depth + 1);
        if !references {
            return validate_forall_domains(ip, body, subs, env, active, bound_values, state, depth + 1);
        }
        let limit = validation_binding_limit();
        if total.is_none_or(|n| n > limit) {
            return Ok(ValidationSummary::incomplete());
        }
        let base = env.interp();
        let mut slots: Vec<InterpSlot<'_>> = Vec::with_capacity(bounds.len());
        let mut slot_sets: Vec<&Expr> = Vec::with_capacity(bounds.len());
        let mut any_empty = false;
        for b in bounds {
            let (bound_slots, empty, _) = ip.binding_slots(std::slice::from_ref(b), &base, &Ctx::NONE)?;
            any_empty |= empty;
            slot_sets.extend(std::iter::repeat_n(&b.set, bound_slots.len()));
            slots.extend(bound_slots);
        }
        if any_empty || slots.is_empty() {
            return Ok(ValidationSummary::runtime());
        }
        let mut loop_active = active.clone();
        validate_slot_group(ip, e, &slots, &slot_sets, body, subs, env, env, &mut loop_active, bound_values, state, depth)
    })();
    if let Ok(summary) = outcome {
        if summary.complete {
            if let Some(key) = key {
                if state.cache.done.len() < MAX_VALIDATION_CACHE_ENTRIES {
                    state.cache.done.insert(key, summary);
                }
            }
        }
    }
    outcome
}

fn record_interval_run(cache: &mut DomainValidationCache, key: &Option<IntervalCacheKey>, lo: i64, end: i64, any_runtime: bool) {
    let Some(k) = key else { return };
    if let Some(runs) = cache.intervals.get_mut(k) {
        insert_interval_run(runs, lo, end, any_runtime);
    } else if cache.intervals.len() < MAX_VALIDATION_CACHE_ENTRIES {
        let mut runs = Vec::new();
        insert_interval_run(&mut runs, lo, end, any_runtime);
        if !runs.is_empty() {
            let cloned =
                IntervalCacheKey { expr: k.expr, slot_idx: k.slot_idx, subs: k.subs, active: k.active.clone(), values: k.values.clone() };
            cache.intervals.insert(cloned, runs);
        }
    }
}

fn bind_slot_locals_from_env(
    ip: &Interp,
    slots: &[InterpSlot<'_>],
    cur_env: &CEnv,
    bound_values: &[(LocalId, Value)],
    env2: &Env,
) -> EResult<(CEnv, Vec<(LocalId, Value)>)> {
    let extra: usize = slots.iter().map(|s| slot_locals(s).len()).sum();
    let mut entries = Vec::with_capacity(extra);
    let mut next_values = Vec::with_capacity(bound_values.len() + extra);
    next_values.extend_from_slice(bound_values);
    for slot in slots {
        for &l in slot_locals(slot) {
            match env2.lookup(l) {
                Some(Binding::Val(v)) => {
                    entries.push((l, ClassifyBinding::Value(v.clone())));
                    next_values.push((l, v.clone()));
                }
                _ => return Err(EvalError::new("internal error: quantifier binder is not a value")),
            }
        }
    }
    Ok((cur_env.bind_entries(ip, entries), next_values))
}

fn slots_have_stream(slots: &[InterpSlot<'_>]) -> bool {
    slots.iter().any(|(_, _, elems)| matches!(elems, crate::eval::BoundElems::Stream(_)))
}

fn for_each_slot_cenv(
    ip: &Arc<Interp>,
    slots: &[InterpSlot<'_>],
    cur_env: &CEnv,
    bound_values: &[(LocalId, Value)],
    f: &mut dyn FnMut(CEnv, Vec<(LocalId, Value)>) -> EResult<()>,
) -> EResult<()> {
    let base = cur_env.interp();
    let mut failed: Option<EvalError> = None;
    ip.for_each_binding_slots(slots, slots_have_stream(slots), &base, &mut |env2| {
        let (elenv, next_values) = match bind_slot_locals_from_env(ip, slots, cur_env, bound_values, env2) {
            Ok(v) => v,
            Err(err) => {
                failed = Some(err);
                return Ok(false);
            }
        };
        match f(elenv, next_values) {
            Ok(()) => Ok(true),
            Err(err) => {
                failed = Some(err);
                Ok(false)
            }
        }
    })?;
    match failed {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

#[allow(clippy::too_many_arguments)]
fn validate_slot_group(
    ip: &Arc<Interp>,
    e: &Expr,
    slots: &[InterpSlot<'_>],
    slot_sets: &[&Expr],
    body: &Expr,
    subs: bool,
    quant_env: &CEnv,
    cur_env: &CEnv,
    active: &mut Vec<DefId>,
    bound_values: &[(LocalId, Value)],
    state: &mut ValidationState,
    depth: usize,
) -> EResult<ValidationSummary> {
    let mut acc = ValidationSummary::trivial_true();
    let iv_idx = slots
        .iter()
        .rposition(|(_, l, elems)| l.is_some() && matches!(elems, crate::eval::BoundElems::Elems(crate::eval::Elems::Interval(..))));
    let Some(iv_idx) = iv_idx else {
        for_each_slot_cenv(ip, slots, cur_env, bound_values, &mut |elenv, next_values| {
            acc.merge(validate_forall_domains(ip, body, subs, &elenv, active, &next_values, state, depth + 1)?);
            Ok(())
        })?;
        return Ok(acc);
    };
    if iv_idx + 1 < slots.len() {
        let outer = &slots[iv_idx + 1..];
        for_each_slot_cenv(ip, outer, cur_env, bound_values, &mut |elenv, next_values| {
            let child = validate_slot_group(
                ip,
                e,
                &slots[..=iv_idx],
                &slot_sets[..=iv_idx],
                body,
                subs,
                quant_env,
                &elenv,
                active,
                &next_values,
                state,
                depth,
            )?;
            acc.merge(child);
            Ok(())
        })?;
        return Ok(acc);
    }
    let (vars, Some(local), crate::eval::BoundElems::Elems(crate::eval::Elems::Interval(lo, end))) = &slots[iv_idx] else {
        unreachable!();
    };
    let ikey = interval_slot_key(ip, e, slots, slot_sets, iv_idx, body, subs, quant_env, cur_env, active, bound_values);
    let uncovered = match ikey.as_ref().and_then(|k| state.cache.intervals.get(k)) {
        Some(runs) => uncovered_interval_subranges(runs, *lo, *end, &mut acc),
        None => vec![(*lo, *end)],
    };
    for (u_lo, u_end) in uncovered {
        let sub_slot = [(*vars, Some(*local), crate::eval::BoundElems::Elems(crate::eval::Elems::Interval(u_lo, u_end)))];
        let mut run: Option<(i64, i64, bool)> = None;
        for_each_slot_cenv(ip, &sub_slot, cur_env, bound_values, &mut |elenv, next_values| {
            let v = match next_values.last() {
                Some((_, Value::Int(v))) => *v,
                _ => return Err(EvalError::new("internal error: interval quantifier binder is not an integer")),
            };
            let child = if iv_idx == 0 {
                validate_forall_domains(ip, body, subs, &elenv, active, &next_values, state, depth + 1)?
            } else {
                validate_slot_group(
                    ip,
                    e,
                    &slots[..iv_idx],
                    &slot_sets[..iv_idx],
                    body,
                    subs,
                    quant_env,
                    &elenv,
                    active,
                    &next_values,
                    state,
                    depth,
                )?
            };
            acc.merge(child);
            if !child.complete {
                if let Some((r_lo, r_end, r_rt)) = run.take() {
                    record_interval_run(&mut state.cache, &ikey, r_lo, r_end, r_rt);
                }
                return Ok(());
            }
            match run {
                Some((r_lo, r_end, r_rt)) if r_end == v && r_rt == child.any_runtime => run = Some((r_lo, v + 1, r_rt)),
                Some((r_lo, r_end, r_rt)) => {
                    record_interval_run(&mut state.cache, &ikey, r_lo, r_end, r_rt);
                    run = Some((v, v + 1, child.any_runtime));
                }
                None => run = Some((v, v + 1, child.any_runtime)),
            }
            Ok(())
        })?;
        if let Some((r_lo, r_end, r_rt)) = run {
            record_interval_run(&mut state.cache, &ikey, r_lo, r_end, r_rt);
        }
    }
    Ok(acc)
}

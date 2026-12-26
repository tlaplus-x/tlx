//! Classification of a PROPERTY into the parts TLC checks during BFS
//! (`SpecProcessor.processConfigProps`): parsing the property expression into
//! initial predicates, invariants, action properties and liveness obligations
//! while carrying TLC's lazy argument, LET and quantifier environments.

use std::collections::HashMap;
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_value::Value;

use super::super::{span_location, startup};
use super::{is_state_level, is_temporal, PropPart, TAUTOLOGY};
use crate::env::{Binding, Env, OpVal, Thunk};
use crate::error::{ConfigErrorKind, EResult, EvalError};
use crate::eval::Ctx;
use crate::interp::Interp;

mod probe;
use probe::{
    expr_observes_target, references_scoped_def, spine_observes_locals, validate_expression_domains, validation_binding_limit,
    with_probe_fuel, ValidationSummary, MAX_CLASSIFY_PROBE_STEPS,
};

/// Split the temporal property `e` of the PROPERTY `name` (its definition
/// applied) into the parts TLC checks during BFS, as TLC's
/// `SpecProcessor.processConfigProps` decomposes it, starting with the body
/// of the PROPERTY's definition: through 0-ary definitions, LET,
/// conjunctions, operators applied to arguments (the arguments bound, also
/// operator arguments; not within an INSTANCE with substitutions) and
/// universal quantification over constant sets (an empty one makes the
/// property a tautology, an error). A part is named as TLC names it: by the
/// innermost definition it was reached through, or by the location of the
/// conjunct or quantifier body it was split off as (TLC's
/// `SemanticNode.toString`) when that came later; the operator `X` of an
/// invariant `[]X`. A part under quantifiers is the part quantified over
/// their sets: TLC checks it once per element, under the same name, so
/// checking the conjunction finds the same first violation. A `TRUE`/`FALSE`
/// literal, boolean constant, or 0-ary constant-level definition is a value
/// for TLC: TRUE adds nothing, FALSE is an error (TLC_CONFIG_SPEC_IS_TRIVIAL).
/// A labelled expression is SANY's `LabelNode`, which `SpecProcessor` never
/// decomposes: it is classified whole by the leaf rule (init predicate,
/// action property, or liveness obligation).
pub(crate) fn classify_property(ip: &Arc<Interp>, e: &Expr, name: &str, out: &mut Vec<PropPart>) -> EResult<()> {
    let env = CEnv::default();
    let mut walk = Walk {
        quants: Vec::new(),
        active: Vec::new(),
        probe: false,
        summary: ProbeSummary::default(),
        probe_status: HashMap::new(),
        probe_remaining: MAX_CLASSIFY_PROBE_STEPS,
        probe_aborted: false,
    };
    let r = match &*e.kind {
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => match ip.plain_op_body(*d) {
            Some((t, body)) if !tlc_has_value(ip, t) => {
                classify(ip, body, name.to_string(), ip.prog.def_instance(t).is_some(), &env, &mut walk, out)
            }
            _ => classify(ip, e, name.to_string(), false, &env, &mut walk, out),
        },
        _ => classify(ip, e, name.to_string(), false, &env, &mut walk, out),
    };
    r.map_err(|e| match e {
        ClassifyError::Eval(e) => e.with_config(ConfigErrorKind::Eval),
        ClassifyError::Unlowered => {
            EvalError::config(ConfigErrorKind::Eval, "internal error: property classification left an expression unlowered")
        }
    })
}

/// A quantifier (constant `\A` bounds) a part of a property is under, and
/// whether its constant-level domains were probed nonempty in the empty state
/// (so an unused quantifier layer is redundant and can be omitted).
struct QuantLayer {
    bounds: Vec<Bound>,
    span: Span,
    constant_nonempty: bool,
}

/// The quantifiers (constant `\A` bounds) a part of a property is under.
type Quants = Vec<QuantLayer>;

/// A failure while classifying a property part. `Unlowered` asks an enclosing
/// operator expansion to keep its unexpanded application when an inner part
/// captures an `Env`-bound parameter through a LET definition.
enum ClassifyError {
    Eval(EvalError),
    Unlowered,
}

impl From<EvalError> for ClassifyError {
    fn from(e: EvalError) -> Self {
        ClassifyError::Eval(e)
    }
}

type CResult<T = ()> = Result<T, ClassifyError>;

/// Stack-protection bound for lowering a leaf expression (the interpreter's
/// recursion guard is checked as well).
const MAX_LOWER_DEPTH: usize = 256;

/// A binding in the syntactic classification environment: a parameter passed
/// unevaluated (TLC's `LazyValue`), an element of a constant quantifier
/// domain, or a higher-order operator argument.
#[derive(Clone)]
enum ClassifyBinding {
    Lazy { expr: Expr, env: CEnv, active: Vec<DefId> },
    Value(Value),
    Op(ClassifyOp),
}

/// A higher-order operator argument resolved in its caller's scope.
#[derive(Clone)]
enum ClassifyOp {
    Ref(OpRef),
    Lambda { params: Vec<LocalId>, body: Expr, env: CEnv },
}

/// The environment `classify` carries alongside the interpreter environment
/// that evaluating constant domains uses.
#[derive(Clone, Default)]
struct CEnv(Option<Arc<CFrame>>);

struct CFrame {
    parent: CEnv,
    bindings: Vec<(LocalId, ClassifyBinding)>,
    interp: Env,
}

impl CEnv {
    fn lookup(&self, l: LocalId) -> Option<&ClassifyBinding> {
        let mut cur = self;
        while let Some(frame) = &cur.0 {
            if let Some((_, b)) = frame.bindings.iter().rev().find(|(id, _)| *id == l) {
                return Some(b);
            }
            cur = &frame.parent;
        }
        None
    }

    fn interp(&self) -> Env {
        match &self.0 {
            Some(frame) => frame.interp.clone(),
            None => Env::default(),
        }
    }

    /// Extend this environment with bindings whose interpreter values are
    /// built at the binding site (`interp` already contains the parent
    /// bindings).
    fn bind_entries(&self, ip: &Interp, entries: Vec<(LocalId, ClassifyBinding)>) -> CEnv {
        if entries.is_empty() {
            return self.clone();
        }
        let interp_entries: Vec<(LocalId, Binding)> = entries
            .iter()
            .map(|(l, b)| {
                let binding = match b {
                    ClassifyBinding::Lazy { expr, env, .. } => {
                        let aenv = env.interp();
                        match ip.prog.expr_id(expr) {
                            Some(id) => Binding::Name(id, aenv),
                            None => Binding::Thunk(Arc::new(Thunk { expr: expr.clone(), env: aenv, memo: None })),
                        }
                    }
                    ClassifyBinding::Value(v) => Binding::Val(v.clone()),
                    ClassifyBinding::Op(op) => Binding::Op(match op {
                        ClassifyOp::Ref(r) => OpVal::Ref(*r),
                        ClassifyOp::Lambda { params, body, env } => OpVal::lambda(params.clone().into(), body.clone(), env.interp()),
                    }),
                };
                (*l, binding)
            })
            .collect();
        let interp = self.interp().bind_all(interp_entries);
        CEnv(Some(Arc::new(CFrame { parent: self.clone(), bindings: entries, interp })))
    }
}

#[derive(Clone, Copy, Default)]
struct ProbeSummary {
    runtime: bool,
    non_init: bool,
}

/// Per-quantifier outcome of probing with concrete outer element bindings:
/// `true` only when every observed binding let the bound sets evaluate.
struct ProbeResult {
    summary: ProbeSummary,
    probe_status: HashMap<Span, bool>,
    aborted: bool,
}

struct Walk {
    quants: Quants,
    active: Vec<DefId>,
    probe: bool,
    summary: ProbeSummary,
    probe_status: HashMap<Span, bool>,
    probe_remaining: usize,
    probe_aborted: bool,
}

/// Wrap `x` in the quantifier layers a part was classified under. A layer
/// whose constant-level domains were probed nonempty and whose binders do not
/// occur in `x` is redundant (forall over a nonempty domain of an unused
/// binder is the body itself) and is omitted, so a large quantifier around one
/// independent part does not duplicate that part in liveness translation.
fn wrap_quants(ip: &Interp, walk: &Walk, mut x: Expr) -> Expr {
    for layer in walk.quants.iter().rev() {
        if layer.constant_nonempty {
            let used =
                layer.bounds.iter().flat_map(|b| b.vars.locals().iter().copied()).any(|l| tlx_sema::visit::local_uses(&ip.prog, &x, l) > 0);
            if !used && !references_scoped_def(ip, &x, 0) {
                continue;
            }
        }
        x = Expr::new(ExprKind::Quant { kind: QuantKind::Forall, bounds: layer.bounds.clone(), body: x }, layer.span);
    }
    x
}

/// Classify `e` as TLC's `SpecProcessor.processConfigProps` does with a
/// `Context`: lazy parameter bindings, constant quantifier elements and
/// operator arguments are looked up while traversing; emitted expressions are
/// lowered back to closed HIR. `subs`: `e` is in the body of a definition
/// from an INSTANCE with substitutions, where TLC no longer inlines
/// operators applied to arguments.
fn classify(ip: &Arc<Interp>, e: &Expr, name: String, subs: bool, env: &CEnv, walk: &mut Walk, out: &mut Vec<PropPart>) -> CResult {
    if walk.probe {
        walk.probe_remaining = walk.probe_remaining.saturating_sub(1);
    }
    let loc = |x: &Expr| span_location(ip, x.span);
    if e.labeled {
        return classify_leaf(ip, e, name, env, walk, out);
    }
    if let Some((b, cname)) = startup::trivial_bool_conjunct(ip, e) {
        if !b {
            return Err(ClassifyError::Eval(EvalError::config(
                ConfigErrorKind::SpecTrivial,
                format!("The spec is trivially false because {cname} is false."),
            )));
        }
        return Ok(());
    }
    match &*e.kind {
        ExprKind::And(es) => {
            for c in es {
                classify(ip, c, loc(c), subs, env, walk, out)?;
            }
            Ok(())
        }
        ExprKind::Let { body, .. } => classify(ip, body, name, subs, env, walk, out),
        ExprKind::Local(l) => match env.lookup(*l) {
            Some(ClassifyBinding::Lazy { expr, env: arg_env, active }) => {
                let expr = expr.clone();
                let arg_env = arg_env.clone();
                let saved = std::mem::replace(&mut walk.active, active.clone());
                let r = classify(ip, &expr, name, subs, &arg_env, walk, out);
                walk.active = saved;
                r
            }
            Some(ClassifyBinding::Value(Value::Bool(b))) => {
                if *b {
                    Ok(())
                } else {
                    let cname = ip.prog.locals[l.idx()].name.to_string();
                    Err(ClassifyError::Eval(EvalError::config(
                        ConfigErrorKind::SpecTrivial,
                        format!("The spec is trivially false because {cname} is false."),
                    )))
                }
            }
            _ => classify_leaf(ip, e, name, env, walk, out),
        },
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => match resolve_application(ip, e, subs, env, &walk.active) {
            Some(resolved) => {
                let def_name = ip.prog.defs[d.idx()].name.to_string();
                walk.descend_resolved(&resolved, |walk, resolved| {
                    classify(ip, &resolved.body, def_name, resolved.subs, &resolved.env, walk, out)
                })
            }
            None if walk.active.contains(&ip.redirect_def(*d)) || ip.is_recursive(*d) => classify_leaf(ip, e, name, env, walk, out),
            None => emit_liveness(ip, e, env, walk, out),
        },
        ExprKind::Apply { op: OpRef::Def(d), args } if !args.is_empty() => {
            if let Some(resolved) = resolve_application(ip, e, subs, env, &walk.active) {
                let op_name = ip.prog.defs[d.idx()].name.to_string();
                return expand_shape(ip, e, &resolved, op_name, env, walk, out);
            }
            classify_leaf(ip, e, name, env, walk, out)
        }
        ExprKind::Apply { op: OpRef::Param(l), .. } => {
            if let Some(resolved) = resolve_application(ip, e, subs, env, &walk.active) {
                let op_name = ip.prog.locals[l.idx()].name.to_string();
                return expand_shape(ip, e, &resolved, op_name, env, walk, out);
            }
            classify_leaf(ip, e, name, env, walk, out)
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => handle_forall(ip, e, bounds, body, name, subs, env, walk, out),
        ExprKind::Builtin { op: B::Always, args } => handle_always(ip, e, &args[0], name, env, walk, out),
        _ => classify_leaf(ip, e, name, env, walk, out),
    }
}

/// The expanded body of an applied definition or operator parameter, with its
/// bound environment, effective substitution flag and optional definition
/// whose scope covers the body descent.
struct ResolvedBody {
    body: Expr,
    env: CEnv,
    subs: bool,
    active: Option<DefId>,
}

impl ResolvedBody {
    fn descend<R>(&self, active: &mut Vec<DefId>, f: impl FnOnce(&Self, &mut Vec<DefId>) -> R) -> R {
        let pushed = self.active;
        if let Some(d) = pushed {
            active.push(d);
        }
        let r = f(self, active);
        if pushed.is_some() {
            active.pop();
        }
        r
    }
}

impl Walk {
    fn descend_resolved<R>(&mut self, resolved: &ResolvedBody, f: impl FnOnce(&mut Walk, &ResolvedBody) -> R) -> R {
        let pushed = resolved.active;
        if let Some(d) = pushed {
            self.active.push(d);
        }
        let r = f(self, resolved);
        if pushed.is_some() {
            self.active.pop();
        }
        r
    }
}

/// Resolve an application to its expanded body when the classification spine
/// may expand it: a 0-ary definition, a parameterized definition applied in a
/// non-substituted body, or an operator-valued parameter application. Checks
/// recursion/arity, selects the LET or default body environment, and carries
/// the effective `subs` flag and optional active definition.
fn resolve_application(ip: &Interp, e: &Expr, subs: bool, env: &CEnv, active: &[DefId]) -> Option<ResolvedBody> {
    match &*e.kind {
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
            if active.contains(&ip.redirect_def(*d)) || ip.is_recursive(*d) {
                return None;
            }
            let (rd, body) = ip.plain_op_body(*d)?;
            let base = if ip.prog.def_is_let(rd) { env.clone() } else { CEnv::default() };
            let body_subs = subs || ip.prog.def_instance(rd).is_some();
            Some(ResolvedBody { body: body.clone(), env: base, subs: body_subs, active: Some(rd) })
        }
        ExprKind::Apply { op: OpRef::Def(d), args } if !args.is_empty() => {
            if subs {
                return None;
            }
            let (rd, body) = ip.plain_op_body(*d)?;
            let param_count = ip.prog.defs[rd.idx()].params.len();
            if param_count != args.len() || ip.is_recursive(rd) || active.contains(&rd) {
                return None;
            }
            let entries = bind_params(ip, rd, args, env, active)?;
            let body_subs = subs || ip.prog.def_instance(rd).is_some();
            let base = if ip.prog.def_is_let(rd) { env.clone() } else { CEnv::default() };
            let body_env = base.bind_entries(ip, entries);
            Some(ResolvedBody { body: body.clone(), env: body_env, subs: body_subs, active: Some(rd) })
        }
        ExprKind::Apply { op: OpRef::Param(l), args } => {
            if subs {
                return None;
            }
            let Some(ClassifyBinding::Op(op)) = env.lookup(*l) else { return None };
            let entries = bind_op_params(ip, op, args, env, active)?;
            let (body, base, subdef) = op_body(ip, op, env, active)?;
            let body_env = base.bind_entries(ip, entries);
            Some(ResolvedBody { body, env: body_env, subs, active: subdef })
        }
        _ => None,
    }
}

/// Bind definition `d`'s formal parameters to `args` as TLC's
/// `getOpContext(..., eval=false)` binds them.
fn bind_params(ip: &Interp, d: DefId, args: &[Expr], env: &CEnv, active: &[DefId]) -> Option<Vec<(LocalId, ClassifyBinding)>> {
    let params = &ip.prog.defs[d.idx()].params;
    let mut entries = Vec::with_capacity(params.len());
    for (p, arg) in params.iter().zip(args) {
        let binding = if ip.prog.locals[p.idx()].arity == 0 {
            ClassifyBinding::Lazy { expr: arg.clone(), env: env.clone(), active: active.to_vec() }
        } else {
            ClassifyBinding::Op(op_from_expr(ip, arg, env)?)
        };
        entries.push((*p, binding));
    }
    Some(entries)
}

/// Bind the parameters of a higher-order operator value to `args`.
fn bind_op_params(ip: &Interp, op: &ClassifyOp, args: &[Expr], env: &CEnv, active: &[DefId]) -> Option<Vec<(LocalId, ClassifyBinding)>> {
    let params: &[LocalId] = match op {
        ClassifyOp::Lambda { params, .. } => params,
        ClassifyOp::Ref(OpRef::Def(d)) => &ip.prog.defs[ip.redirect_def(*d).idx()].params,
        _ => return Some(Vec::new()),
    };
    if params.len() != args.len() {
        return None;
    }
    let mut entries = Vec::with_capacity(params.len());
    for (p, arg) in params.iter().zip(args) {
        let binding = if ip.prog.locals[p.idx()].arity == 0 {
            ClassifyBinding::Lazy { expr: arg.clone(), env: env.clone(), active: active.to_vec() }
        } else {
            ClassifyBinding::Op(op_from_expr(ip, arg, env)?)
        };
        entries.push((*p, binding));
    }
    Some(entries)
}

/// The body, base environment and optional recursion-guard definition of a
/// higher-order operator value applied to arguments.
fn op_body(ip: &Interp, op: &ClassifyOp, env: &CEnv, active: &[DefId]) -> Option<(Expr, CEnv, Option<DefId>)> {
    match op {
        ClassifyOp::Lambda { body, env: lam_env, .. } => Some((body.clone(), lam_env.clone(), None)),
        ClassifyOp::Ref(OpRef::Def(d)) => {
            let (rd, body) = ip.plain_op_body(*d)?;
            if ip.is_recursive(rd) || active.contains(&rd) {
                return None;
            }
            let base = if ip.prog.def_is_let(rd) { env.clone() } else { CEnv::default() };
            Some((body.clone(), base, Some(rd)))
        }
        _ => None,
    }
}

/// Classify an expanded operator/lexical body transactionally so an
/// unlowerable LET capture can fall back to the original application.
fn expand_shape(
    ip: &Arc<Interp>,
    e: &Expr,
    resolved: &ResolvedBody,
    name: String,
    outer_env: &CEnv,
    walk: &mut Walk,
    out: &mut Vec<PropPart>,
) -> CResult {
    if walk.probe {
        return walk.descend_resolved(resolved, |walk, resolved| {
            classify(ip, &resolved.body, name.clone(), resolved.subs, &resolved.env, walk, out)
        });
    }
    let mut temp = Vec::new();
    let r = walk.descend_resolved(resolved, |walk, resolved| {
        classify(ip, &resolved.body, name.clone(), resolved.subs, &resolved.env, walk, &mut temp)
    });
    match r {
        Ok(()) => {
            // As TLC's temporal leaf, keep an operator applied to arguments
            // as one formula when expanding it yielded only liveness parts.
            if !temp.is_empty() && temp.iter().all(|p| matches!(p, PropPart::Liveness(_))) {
                let original = lower_expr(ip, e, outer_env).ok_or(ClassifyError::Unlowered)?;
                out.push(PropPart::Liveness(wrap_quants(ip, walk, original)));
            } else {
                out.extend(temp);
            }
            Ok(())
        }
        Err(ClassifyError::Eval(e)) => Err(ClassifyError::Eval(e)),
        Err(ClassifyError::Unlowered) => {
            fallback_expansion(ip, e, &resolved.body, &name, resolved.subs, &resolved.env, outer_env, walk, out)
        }
    }
}

/// Keep the unexpanded application `e` when an inner part could not be
/// lowered because a LET definition captures an `Env`-bound parameter, after
/// running the full classification in probe mode to surface any trivial
/// error or split.
#[allow(clippy::too_many_arguments)]
fn fallback_expansion(
    ip: &Arc<Interp>,
    e: &Expr,
    body: &Expr,
    name: &str,
    body_subs: bool,
    body_env: &CEnv,
    outer_env: &CEnv,
    walk: &mut Walk,
    out: &mut Vec<PropPart>,
) -> CResult {
    let result = probe_classify(ip, body, name, body_subs, body_env, &walk.active, &mut walk.probe_remaining)?;
    if result.aborted {
        let summary = validate_aborted_forall(ip, body, body_subs, body_env, walk)?;
        if summary.complete && !summary.any_runtime {
            return Ok(());
        }
    }
    let summary = result.summary;
    if !summary.runtime {
        return Ok(());
    }
    let original = lower_expr(ip, e, outer_env).ok_or(ClassifyError::Unlowered)?;
    let wrapped = wrap_quants(ip, walk, original);
    if summary.non_init {
        out.push(PropPart::Liveness(wrapped));
    } else {
        out.push(PropPart::Init(name.to_string(), wrapped));
    }
    Ok(())
}

/// Classify `e` in probe mode: no parts are emitted, only errors and the
/// shape of a fallback summary are computed.
fn probe_classify(
    ip: &Arc<Interp>,
    e: &Expr,
    name: &str,
    subs: bool,
    env: &CEnv,
    active: &[DefId],
    probe_remaining: &mut usize,
) -> EResult<ProbeResult> {
    let mut walk = Walk {
        quants: Vec::new(),
        active: active.to_vec(),
        probe: true,
        summary: ProbeSummary::default(),
        probe_status: HashMap::new(),
        probe_remaining: *probe_remaining,
        probe_aborted: false,
    };
    let mut discard = Vec::new();
    let r = classify(ip, e, name.to_string(), subs, env, &mut walk, &mut discard);
    *probe_remaining = walk.probe_remaining;
    match r {
        Ok(()) => Ok(ProbeResult { summary: walk.summary, probe_status: walk.probe_status, aborted: walk.probe_aborted }),
        Err(ClassifyError::Eval(e)) => Err(e),
        Err(ClassifyError::Unlowered) => Err(EvalError::new("internal error: probe classification tried to lower")),
    }
}

/// Resolve an operator argument expression in the caller's classification
/// environment.
fn op_from_expr(ip: &Interp, e: &Expr, env: &CEnv) -> Option<ClassifyOp> {
    match &*e.kind {
        ExprKind::OpArg(r) => op_from_ref(ip, *r, env),
        ExprKind::Lambda { params, body } => Some(ClassifyOp::Lambda { params: params.clone(), body: body.clone(), env: env.clone() }),
        ExprKind::Local(l) => match env.lookup(*l) {
            Some(ClassifyBinding::Op(op)) => Some(op.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn op_from_ref(ip: &Interp, r: OpRef, env: &CEnv) -> Option<ClassifyOp> {
    match r {
        OpRef::Param(l) => match env.lookup(l) {
            Some(ClassifyBinding::Op(op)) => Some(op.clone()),
            _ => None,
        },
        OpRef::Def(d) => {
            let t = ip.redirect_def(d);
            let let_d = if ip.prog.def_is_let(d) {
                Some(d)
            } else if ip.prog.def_is_let(t) {
                Some(t)
            } else {
                None
            };
            if let Some(ld) = let_d {
                let def = &ip.prog.defs[ld.idx()];
                if let DefKind::Op(body) = &def.kind {
                    return Some(ClassifyOp::Lambda { params: def.params.clone(), body: body.clone(), env: env.clone() });
                }
            }
            Some(ClassifyOp::Ref(OpRef::Def(d)))
        }
        other => Some(ClassifyOp::Ref(other)),
    }
}

/// Emit a liveness part for `e`, lowered under `env` (or record the probe
/// summary without emitting).
fn emit_liveness(ip: &Arc<Interp>, e: &Expr, env: &CEnv, walk: &mut Walk, out: &mut Vec<PropPart>) -> CResult {
    if walk.probe {
        walk.summary.runtime = true;
        walk.summary.non_init = true;
        return Ok(());
    }
    let resolved = lower_expr(ip, e, env).ok_or(ClassifyError::Unlowered)?;
    out.push(PropPart::Liveness(wrap_quants(ip, walk, resolved)));
    Ok(())
}

/// The fallback classification of a leaf: a state predicate becomes an
/// initial-state part, anything else a liveness obligation.
fn classify_leaf(ip: &Arc<Interp>, e: &Expr, name: String, env: &CEnv, walk: &mut Walk, out: &mut Vec<PropPart>) -> CResult {
    if walk.probe {
        let state = is_state_level(ip, e, &mut Vec::new()) && !is_temporal(ip, e);
        walk.summary.runtime = true;
        if !state {
            walk.summary.non_init = true;
        }
        return Ok(());
    }
    let resolved = lower_expr(ip, e, env).ok_or(ClassifyError::Unlowered)?;
    if is_state_level(ip, &resolved, &mut Vec::new()) && !is_temporal(ip, &resolved) {
        out.push(PropPart::Init(name, wrap_quants(ip, walk, resolved)));
        Ok(())
    } else {
        out.push(PropPart::Liveness(wrap_quants(ip, walk, resolved)));
        Ok(())
    }
}

/// `[]P`, `[][A]_v` or a temporal formula in `Always`.
fn handle_always(ip: &Arc<Interp>, e: &Expr, arg0: &Expr, name: String, env: &CEnv, walk: &mut Walk, out: &mut Vec<PropPart>) -> CResult {
    if walk.probe {
        walk.summary.runtime = true;
        walk.summary.non_init = true;
        return Ok(());
    }
    if matches!(&*arg0.kind, ExprKind::BoxAction { .. }) {
        let resolved = lower_expr(ip, arg0, env).ok_or(ClassifyError::Unlowered)?;
        out.push(PropPart::Action(name, wrap_quants(ip, walk, resolved)));
        return Ok(());
    }
    let resolved_arg = lower_expr(ip, arg0, env).ok_or(ClassifyError::Unlowered)?;
    if is_state_level(ip, &resolved_arg, &mut Vec::new()) {
        let name = if arg0.labeled {
            name
        } else {
            match &*arg0.kind {
                ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => ip.prog.defs[d.idx()].name.to_string(),
                ExprKind::Var(v) => ip.prog.vars[v.idx()].name.to_string(),
                ExprKind::Const(c) => ip.prog.consts[c.idx()].name.to_string(),
                ExprKind::Bool(b) => if *b { "TRUE" } else { "FALSE" }.to_string(),
                _ => name,
            }
        };
        out.push(PropPart::Invariant(name, wrap_quants(ip, walk, resolved_arg)));
    } else {
        let resolved = lower_expr(ip, e, env).ok_or(ClassifyError::Unlowered)?;
        out.push(PropPart::Liveness(wrap_quants(ip, walk, resolved)));
    }
    Ok(())
}

/// What evaluating a universal quantifier's domains in `Ctx::NONE` found.
enum ForallProbe {
    /// Bounds could not be evaluated in the empty state (fall back to a leaf).
    NotForall,
    /// Evaluation stopped on the active deterministic fuel budget.
    Incomplete,
    /// A closed constant-level bound domain failed evaluation/enumeration/binding.
    ConstError(EvalError),
    /// At least one domain is empty (TLC's tautology error).
    Empty,
    /// All domains are nonempty; the product cardinality if bounded.
    NonEmpty { total: Option<usize> },
}

/// Evaluate every bound domain of a `\A` in `Ctx::NONE` (without effects),
/// left-to-right, before checking emptiness, via `spec::probe_const_bounds`.
fn probe_forall(ip: &Arc<Interp>, bounds: &[Bound], env: &CEnv) -> ForallProbe {
    match super::probe_const_bounds(ip, bounds, &env.interp(), true) {
        super::ConstBoundsProbe::Empty => ForallProbe::Empty,
        super::ConstBoundsProbe::NonEmpty { total } => ForallProbe::NonEmpty { total },
        super::ConstBoundsProbe::Incomplete => ForallProbe::Incomplete,
        super::ConstBoundsProbe::ConstError(err) => ForallProbe::ConstError(err),
        super::ConstBoundsProbe::Failed => ForallProbe::NotForall,
    }
}

/// Whether any domain expression of `bounds` depends on a variable bound by
/// an enclosing quantifier part, looking through the caller's lazy parameter
/// bindings (`Check(S)` where `Check(group)` quantifies over `group`).
fn bounds_reference_outer_quant(ip: &Interp, bounds: &[Bound], env: &CEnv, outer: &Quants) -> bool {
    let outer_locals: Vec<LocalId> = outer.iter().flat_map(|q| q.bounds.iter()).flat_map(|b| b.vars.locals().iter().copied()).collect();
    if outer_locals.is_empty() {
        return false;
    }
    let mut active = Vec::new();
    bounds.iter().any(|b| expr_observes_target(ip, &b.set, env, &outer_locals, &mut active, 0))
}

/// Classify a bounded universal quantifier in a PROPERTY: probe its domains
/// in the empty state, detect trivial/error bodies under the concrete
/// element bindings when the product is small enough, then classify the body
/// once under the quantifier wrapper for the runtime parts.
#[allow(clippy::too_many_arguments)]
fn handle_forall(
    ip: &Arc<Interp>,
    e: &Expr,
    bounds: &[Bound],
    body: &Expr,
    name: String,
    subs: bool,
    env: &CEnv,
    walk: &mut Walk,
    out: &mut Vec<PropPart>,
) -> CResult {
    let mut probe = with_probe_fuel(ip, || probe_forall(ip, bounds, env));
    if !walk.probe && matches!(probe, ForallProbe::Incomplete) {
        // Fuel exhaustion is not a state-dependent domain: resolve it without
        // the speculative fuel budget before settling on NotForall/Empty.
        probe = probe_forall(ip, bounds, env);
    }
    let (total, constant_nonempty) = match probe {
        ForallProbe::Empty => {
            return Err(ClassifyError::Eval(EvalError::config(ConfigErrorKind::Tautology, TAUTOLOGY)));
        }
        ForallProbe::ConstError(err) => return Err(ClassifyError::Eval(err)),
        ForallProbe::Incomplete => {
            if walk.probe {
                walk.probe_aborted = true;
                return classify_leaf(ip, e, name, env, walk, out);
            }
            // An enclosing exhausted fuel scope prevented the unfueled retry;
            // resolve through deferred validation, which reports an explicit
            // error if evaluation still cannot finish.
            let summary = validate_aborted_forall(ip, e, subs, env, walk)?;
            if summary.complete && !summary.any_runtime {
                return Ok(());
            }
            return classify_leaf(ip, e, name, env, walk, out);
        }
        ForallProbe::NotForall => {
            if walk.probe {
                walk.probe_status.entry(e.span).and_modify(|v| *v &= false).or_insert(false);
                return classify_leaf(ip, e, name, env, walk, out);
            }
            // A bound that depends on an outer quantifier binder cannot be
            // evaluated in the empty state, but TLC sees the outer binder's
            // concrete element and unrolls this quantifier too. Descend only
            // when the concrete outer probe succeeded for this site; a bound
            // that still depends on state must stay a runtime quantifier.
            let probed_ok = walk.probe_status.get(&e.span).copied().unwrap_or(false);
            if !probed_ok || !bounds_reference_outer_quant(ip, bounds, env, &walk.quants) {
                return classify_leaf(ip, e, name, env, walk, out);
            }
            (None, false)
        }
        ForallProbe::NonEmpty { total } => {
            if walk.probe {
                walk.probe_status.entry(e.span).and_modify(|v| *v &= true).or_insert(true);
            }
            (total, true)
        }
    };
    let body_loc = span_location(ip, body.span);
    let bound_locals: Vec<LocalId> = bounds.iter().flat_map(|b| b.vars.locals().iter().copied()).collect();
    let mut spine_active = walk.active.clone();
    let references = spine_observes_locals(ip, body, subs, env, &bound_locals, &mut spine_active, 0);
    let limit = validation_binding_limit();
    if references && total.is_some_and(|n| n <= limit) {
        if walk.probe_remaining == 0 {
            if walk.probe {
                walk.probe_aborted = true;
                return classify_leaf(ip, e, name, env, walk, out);
            }
            let summary = validate_aborted_forall(ip, e, subs, env, walk)?;
            if summary.complete && !summary.any_runtime {
                return Ok(());
            }
        } else {
            let base = env.interp();
            let active = walk.active.clone();
            let probe_name = body_loc.clone();
            let mut any_runtime = false;
            let mut any_non_init = false;
            let mut probe_status: HashMap<Span, bool> = HashMap::new();
            let mut probe_aborted = false;
            let mut child_aborted = false;
            let mut remaining = walk.probe_remaining;
            let r = with_probe_fuel(ip, || {
                ip.without_effects(|| -> EResult<()> {
                    ip.for_each_binding(bounds, &base, &Ctx::NONE, &mut |env2| {
                        if remaining == 0 {
                            probe_aborted = true;
                            return Ok(false);
                        }
                        remaining -= 1;
                        let mut entries = Vec::with_capacity(bound_locals.len());
                        for l in &bound_locals {
                            match env2.lookup(*l) {
                                Some(Binding::Val(v)) => entries.push((*l, ClassifyBinding::Value(v.clone()))),
                                _ => return Err(EvalError::new("internal error: quantifier binder is not a value")),
                            }
                        }
                        let elenv = env.bind_entries(ip, entries);
                        let result = probe_classify(ip, body, &probe_name, subs, &elenv, &active, &mut remaining)?;
                        child_aborted |= result.aborted;
                        any_runtime |= result.summary.runtime;
                        any_non_init |= result.summary.non_init;
                        for (span, ok) in result.probe_status {
                            probe_status.entry(span).and_modify(|v| *v &= ok).or_insert(ok);
                        }
                        Ok(true)
                    })?;
                    Ok(())
                })
            });
            walk.probe_remaining = remaining;
            match r {
                Ok(()) => {}
                Err(err) if err.is_fuel_exhausted() => {
                    probe_aborted = true;
                    walk.probe_remaining = 0;
                }
                Err(err) => return Err(ClassifyError::Eval(err)),
            }
            let aborted = probe_aborted || child_aborted;
            if aborted && walk.probe {
                for (span, ok) in probe_status {
                    walk.probe_status.entry(span).and_modify(|v| *v &= ok).or_insert(ok);
                }
                // The enclosing element probe cannot finish; classify this
                // quantifier as an opaque leaf so the parent does not drop it
                // and reports unknown runtime shape. Keep `probe_status` from
                // the successful domain probes: a dependent bound that was
                // shown nonempty for concrete outer binders may still be
                // decomposed when classification resumes in normal mode.
                walk.probe_aborted = true;
                walk.summary.runtime |= any_runtime;
                walk.summary.non_init |= any_non_init;
                return classify_leaf(ip, e, name, env, walk, out);
            }
            if aborted {
                let summary = validate_aborted_forall(ip, e, subs, env, walk)?;
                if !summary.complete {
                    for span in probe_status.into_keys() {
                        walk.probe_status.insert(span, false);
                    }
                }
                if summary.complete && !summary.any_runtime {
                    return Ok(());
                }
            } else {
                for (span, ok) in probe_status {
                    walk.probe_status.entry(span).and_modify(|v| *v &= ok).or_insert(ok);
                }
            }
            if !aborted && !any_runtime {
                // Every element binding classified to TRUE (dropped), as TLC does
                // after unrolling the quantifier over its finite domains.
                return Ok(());
            }
            if walk.probe && !aborted {
                // The element probes already summarised every binding (the
                // unbound-body pass below would only misreport dependent inner
                // bounds as unprobed).
                walk.summary.runtime |= any_runtime;
                walk.summary.non_init |= any_non_init;
                return Ok(());
            }
        }
    }
    if walk.probe {
        return classify(ip, body, body_loc, subs, env, walk, out);
    }
    // Budget exhaustion only stops speculative element probing; normal mode
    // still decomposes the quantifier so its runtime parts keep the quantifier
    // wrapper and sound classification (an aborted probe must not turn a
    // temporal-body quantifier into an enormous liveness tableau).
    let lowered_bounds: Vec<Bound> = bounds
        .iter()
        .map(|b| {
            let set = lower_expr(ip, &b.set, env).ok_or(ClassifyError::Unlowered)?;
            Ok(Bound { vars: b.vars.clone(), set })
        })
        .collect::<CResult<Vec<_>>>()?;
    walk.quants.push(QuantLayer { bounds: lowered_bounds, span: e.span, constant_nonempty });
    let r = classify(ip, body, body_loc, subs, env, walk, out);
    walk.quants.pop();
    r
}

/// Run deferred quantifier checks after speculative probing aborts and record
/// their complete domain-probe evidence into the classification walk.
fn validate_aborted_forall(ip: &Arc<Interp>, e: &Expr, subs: bool, env: &CEnv, walk: &mut Walk) -> CResult<ValidationSummary> {
    let active = walk.active.clone();
    validate_expression_domains(ip, e, subs, env, &active, &mut walk.probe_status).map_err(ClassifyError::Eval)
}

/// Lower `e` under the classification environment to closed HIR: replace
/// parameters passed lazily by their argument expressions and operator
/// parameters by the operators they denote. `None` when a LET definition
/// captures an environment-bound parameter, whose body cannot be rewritten
/// in the shared `Program`.
fn lower_expr(ip: &Interp, e: &Expr, env: &CEnv) -> Option<Expr> {
    lower_expr_in(ip, e, env, 0, &[])
}

fn lower_expr_in(ip: &Interp, e: &Expr, env: &CEnv, depth: usize, active: &[DefId]) -> Option<Expr> {
    if depth > MAX_LOWER_DEPTH || tlx_base::stack::low() {
        return None;
    }
    let mut out = e.clone();
    let ok = tlx_sema::visit::try_rewrite_locals(&mut out, &mut Vec::new(), depth, &mut LowerRewriter { ip, env, active: active.to_vec() });
    ok.then_some(out)
}

/// Whether a LET-scoped definition captures a parameter bound in `env` (a
/// lazy argument or operator argument), directly or through another LET
/// definition it references.
fn def_needs_env(ip: &Interp, d: DefId, env: &CEnv, seen: &mut Vec<DefId>) -> bool {
    if !ip.prog.def_is_let(d) || seen.contains(&d) {
        return false;
    }
    seen.push(d);
    let needs = match &ip.prog.defs[d.idx()].kind {
        DefKind::Op(body) => expr_needs_env(ip, body, env, seen),
        DefKind::Fn { bounds, body } => bounds.iter().any(|b| expr_needs_env(ip, &b.set, env, seen)) || expr_needs_env(ip, body, env, seen),
        DefKind::Pending => false,
    };
    seen.pop();
    needs
}

fn expr_needs_env(ip: &Interp, e: &Expr, env: &CEnv, seen: &mut Vec<DefId>) -> bool {
    match &*e.kind {
        ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) => {
            matches!(env.lookup(*l), Some(ClassifyBinding::Lazy { .. }) | Some(ClassifyBinding::Op(_)))
        }
        ExprKind::OpArg(OpRef::Def(d)) => ip.prog.def_is_let(*d) && def_needs_env(ip, *d, env, seen),
        ExprKind::Apply { op: OpRef::Def(d), args } => {
            (ip.prog.def_is_let(*d) && def_needs_env(ip, *d, env, seen)) || args.iter().any(|a| expr_needs_env(ip, a, env, seen))
        }
        ExprKind::Apply { op: OpRef::Param(l), args } => {
            matches!(env.lookup(*l), Some(ClassifyBinding::Op(_))) || args.iter().any(|a| expr_needs_env(ip, a, env, seen))
        }
        ExprKind::Let { defs, body } => defs.iter().any(|d| def_needs_env(ip, *d, env, seen)) || expr_needs_env(ip, body, env, seen),
        _ => {
            let mut found = false;
            tlx_sema::visit::children(e, &mut |c| {
                if !found && expr_needs_env(ip, c, env, seen) {
                    found = true;
                }
            });
            found
        }
    }
}

struct LowerRewriter<'a> {
    ip: &'a Interp,
    env: &'a CEnv,
    active: Vec<DefId>,
}

impl tlx_sema::visit::LocalRewriter for LowerRewriter<'_> {
    fn pre(&mut self, e: &Expr, shadowed: &[LocalId], depth: usize) -> tlx_sema::visit::RewriteAction {
        if depth > MAX_LOWER_DEPTH || tlx_base::stack::low() {
            return tlx_sema::visit::RewriteAction::Abort;
        }
        match &*e.kind {
            ExprKind::Local(l) if !shadowed.contains(l) => match self.env.lookup(*l) {
                Some(ClassifyBinding::Lazy { expr, env, .. }) => lower_expr_in(self.ip, expr, env, depth + 1, &self.active)
                    .map_or(tlx_sema::visit::RewriteAction::Abort, tlx_sema::visit::RewriteAction::Replace),
                _ => tlx_sema::visit::RewriteAction::Keep,
            },
            ExprKind::OpArg(OpRef::Param(l)) if !shadowed.contains(l) => match self.env.lookup(*l) {
                Some(ClassifyBinding::Op(op)) => lower_op_arg(self.ip, op, e.span, &self.active)
                    .map_or(tlx_sema::visit::RewriteAction::Abort, tlx_sema::visit::RewriteAction::Replace),
                _ => tlx_sema::visit::RewriteAction::Keep,
            },
            ExprKind::Apply { op: OpRef::Def(d), args }
                if self.ip.prog.def_is_let(*d) && def_needs_env(self.ip, *d, self.env, &mut Vec::new()) =>
            {
                let res = match &self.ip.prog.defs[d.idx()].kind {
                    DefKind::Op(_) => inline_let_apply(self.ip, *d, args, self.env, depth, &self.active),
                    DefKind::Fn { .. } if args.is_empty() => inline_let_fn_value(self.ip, *d, e.span, self.env, depth, &self.active),
                    _ => None,
                };
                res.map_or(tlx_sema::visit::RewriteAction::Abort, tlx_sema::visit::RewriteAction::Replace)
            }
            ExprKind::OpArg(OpRef::Def(d)) if self.ip.prog.def_is_let(*d) && def_needs_env(self.ip, *d, self.env, &mut Vec::new()) => {
                inline_let_op_arg(self.ip, *d, e.span, self.env, depth, &self.active)
                    .map_or(tlx_sema::visit::RewriteAction::Abort, tlx_sema::visit::RewriteAction::Replace)
            }
            _ => tlx_sema::visit::RewriteAction::Keep,
        }
    }

    fn apply_param(&mut self, l: LocalId, args: &mut Vec<Expr>, span: Span, shadowed: &[LocalId]) -> tlx_sema::visit::RewriteAction {
        if shadowed.contains(&l) {
            return tlx_sema::visit::RewriteAction::Keep;
        }
        match self.env.lookup(l) {
            Some(ClassifyBinding::Op(op)) => lower_op_apply(self.ip, op, args, span, self.env, &self.active)
                .map_or(tlx_sema::visit::RewriteAction::Abort, tlx_sema::visit::RewriteAction::Replace),
            _ => tlx_sema::visit::RewriteAction::Keep,
        }
    }
}

/// Inline an application of a LET-scoped operator whose body captures an
/// environment-bound parameter: extend the environment with the callee's
/// parameter bindings (so nested LET definitions also see them) and lower the
/// body under that environment.
fn inline_let_apply(ip: &Interp, d: DefId, args: &[Expr], env: &CEnv, depth: usize, active: &[DefId]) -> Option<Expr> {
    if active.contains(&d) || ip.is_recursive(d) {
        return None;
    }
    let def = &ip.prog.defs[d.idx()];
    let DefKind::Op(body) = &def.kind else { return None };
    if def.params.len() != args.len() {
        return None;
    }
    let mut next_active = active.to_vec();
    next_active.push(d);
    let entries = bind_params(ip, d, args, env, &next_active)?;
    let param_env = env.bind_entries(ip, entries);
    lower_expr_in(ip, body, &param_env, depth + 1, &next_active)
}

/// Inline a LET-scoped function value (`DefKind::Fn`) that captures an
/// environment-bound parameter as a closed function constructor; applying its
/// `FnApp` arguments then evaluates the lowered body.
fn inline_let_fn_value(ip: &Interp, d: DefId, span: Span, env: &CEnv, depth: usize, active: &[DefId]) -> Option<Expr> {
    if active.contains(&d) || ip.is_recursive(d) || ip.is_recursive_fn(d) {
        return None;
    }
    let def = &ip.prog.defs[d.idx()];
    let DefKind::Fn { bounds, body } = &def.kind else { return None };
    if !def.params.is_empty() {
        return None;
    }
    let mut next_active = active.to_vec();
    next_active.push(d);
    let lowered_bounds: Vec<Bound> = bounds
        .iter()
        .map(|b| {
            let set = lower_expr_in(ip, &b.set, env, depth + 1, &next_active)?;
            Some(Bound { vars: b.vars.clone(), set })
        })
        .collect::<Option<_>>()?;
    let lowered_body = lower_expr_in(ip, body, env, depth + 1, &next_active)?;
    Some(Expr::new(ExprKind::FnConstruct { bounds: lowered_bounds, body: lowered_body }, span))
}

/// Inline a LET-scoped operator argument whose body captures an
/// environment-bound parameter as a closed operator lambda.
fn inline_let_op_arg(ip: &Interp, d: DefId, span: Span, env: &CEnv, depth: usize, active: &[DefId]) -> Option<Expr> {
    if active.contains(&d) || ip.is_recursive(d) {
        return None;
    }
    let def = &ip.prog.defs[d.idx()];
    let DefKind::Op(body) = &def.kind else { return None };
    let mut next_active = active.to_vec();
    next_active.push(d);
    let lowered = lower_expr_in(ip, body, env, depth + 1, &next_active)?;
    Some(Expr::new(ExprKind::Lambda { params: def.params.clone(), body: lowered }, span))
}

fn lower_op_arg(ip: &Interp, op: &ClassifyOp, span: Span, active: &[DefId]) -> Option<Expr> {
    match op {
        ClassifyOp::Ref(r) => Some(Expr::new(ExprKind::OpArg(*r), span)),
        ClassifyOp::Lambda { params, body, env } => {
            let lowered = lower_expr_in(ip, body, env, 1, active)?;
            Some(Expr::new(ExprKind::Lambda { params: params.clone(), body: lowered }, span))
        }
    }
}

fn lower_op_apply(ip: &Interp, op: &ClassifyOp, args: &mut Vec<Expr>, span: Span, env: &CEnv, active: &[DefId]) -> Option<Expr> {
    match op {
        ClassifyOp::Ref(OpRef::Def(d)) => Some(Expr::new(ExprKind::Apply { op: OpRef::Def(*d), args: std::mem::take(args) }, span)),
        ClassifyOp::Ref(OpRef::Builtin(b)) => Some(Expr::new(ExprKind::Builtin { op: *b, args: std::mem::take(args) }, span)),
        ClassifyOp::Ref(OpRef::Const(c)) => Some(Expr::new(ExprKind::Apply { op: OpRef::Const(*c), args: std::mem::take(args) }, span)),
        ClassifyOp::Ref(OpRef::Param(_)) => None,
        ClassifyOp::Lambda { params, body, env: lam_env } => {
            if params.len() != args.len() {
                return None;
            }
            let bound_args: Vec<Expr> = std::mem::take(args);
            let mut entries = Vec::with_capacity(params.len());
            for (p, arg) in params.iter().zip(bound_args) {
                let binding = if ip.prog.locals[p.idx()].arity == 0 {
                    ClassifyBinding::Lazy { expr: arg, env: env.clone(), active: active.to_vec() }
                } else {
                    ClassifyBinding::Op(op_from_expr(ip, &arg, env)?)
                };
                entries.push((*p, binding));
            }
            let param_env = lam_env.bind_entries(ip, entries);
            lower_expr_in(ip, body, &param_env, 1, active)
        }
    }
}

/// Whether TLC evaluates definition `d` (after cfg redirection) at startup
/// and keeps its value in place of the definition
/// (SpecProcessor.processConstantDefns): a 0-ary constant-level definition.
/// (TLC's Java overrides with a `minLevel`, as TLCGet and IOExec, make a
/// definition non-constant there; approximated by tlx's pure ones.)
pub(crate) fn tlc_has_value(ip: &Interp, d: DefId) -> bool {
    if ip.has_def_value(d) {
        return true;
    }
    let d = ip.redirect_def(d);
    if ip.has_def_value(d) {
        return true;
    }
    // (Temporal and action operators are not constant level for TLC.)
    ip.is_const_def(d)
        && ip.is_pure_def(d)
        && ip.plain_op_body(d).is_some_and(|(_, body)| is_state_level(ip, body, &mut Vec::new()) && !is_temporal(ip, body))
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::*;
    use crate::model::InterpModel;

    fn model(body: &str) -> EResult<InterpModel> {
        let tla = format!("---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n{body}\n====\n");
        let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
        let dir = tlx_testkit::TempDir::with_spec("spec-classify", &tla, cfg);
        let prog = tlx_sema::Program::load(&dir.join("M.tla"), &[]).unwrap_or_else(|e| panic!("load: {e:?}"));
        let cfg = tlx_front::cfg::parse_cfg(cfg).expect("cfg");
        InterpModel::new(Interp::new(prog, cfg).unwrap_or_else(|e| panic!("interp: {e}")))
    }

    fn init_next(prop: &str) -> String {
        format!("Init == x = 0\nNext == x' = x\n{prop}")
    }

    #[test]
    fn parameterized_and_let_trivial_bodies_are_rejected() {
        let cases = [
            ("Never(v) == FALSE\nProp == Never(x)", "FALSE"),
            ("Prop == LET N(v) == FALSE IN N(x)", "FALSE"),
            ("Never(v) == LET y == v IN FALSE\nProp == Never(x)", "FALSE"),
            ("Pick(a, b) == b\nProp == Pick(x, FALSE)", "FALSE"),
        ];
        for (body, expected) in cases {
            let err = model(&init_next(body)).err().expect("trivial property must be rejected");
            assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial), "{body}");
            assert_eq!(err.message, format!("The spec is trivially false because {expected} is false."), "{body}");
        }
    }

    #[test]
    fn forall_empty_state_probe_and_element_bindings() {
        let body = init_next(r"Prop == \A q \in ({IF FALSE THEN x ELSE 1} \ {1}) : FALSE");
        let err = model(&body).err().expect("empty domain must be a tautology");
        assert_eq!(err.config, Some(ConfigErrorKind::Tautology));
        assert_eq!(err.message, TAUTOLOGY);

        let body = init_next(r"Prop == \A q \in {IF FALSE THEN x ELSE 1} : FALSE");
        let err = model(&body).err().expect("constant false body must be trivial");
        assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial));
        assert_eq!(err.message, "The spec is trivially false because FALSE is false.");

        let body = init_next(r"Prop == [](x >= 0) /\ (\A q \in {FALSE} : q)");
        let err = model(&body).err().expect("bound false element must be trivial");
        assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial));
        assert_eq!(err.message, "The spec is trivially false because q is false.");

        let body = init_next(r"Prop == [](x >= 0) /\ (\A q \in {TRUE} : q)");
        let m = model(&body).expect("true bound element is dropped");
        assert!(m.init_props.is_empty());
        assert_eq!(m.invariants.len(), 1);
        assert!(m.live.props.is_empty());
    }

    #[test]
    fn parameterized_operator_splits_runtime_parts_and_inlines_let_bindings() {
        let body = init_next("Wrap(v) == TRUE /\\ [](v >= 0) /\\ <>(v = 1)\nProp == Wrap(x)");
        let m = model(&body).expect("mixed property classifies");
        assert_eq!(m.invariants.len(), 1, "[] conjunct becomes one invariant");
        assert_eq!(m.live.props.len(), 1, "<> conjunct stays one liveness property");
        assert!(m.init_props.is_empty());

        // A LET definition capturing the lazy argument is inlined into the
        // standalone part, not left referring to the unbound parameter.
        let body = init_next("Never(v) == LET y == v IN y >= 0\nProp == Never(x)");
        let m = model(&body).expect("LET leaf classifies");
        assert_eq!(m.init_props.len(), 1);
        assert_eq!(m.init_props[0].0, "Never");
        assert!(!matches!(&*m.init_props[0].1.kind, ExprKind::Apply { op: OpRef::Def(_), .. }));

        // Mixed invariant/liveness body through a capturing LET keeps both
        // parts (no collapsed liveness fallback).
        let body = init_next("Wrap(v) == LET Y == v IN [](Y >= 0) /\\ <>(v = 1)\nProp == Wrap(x)");
        let m = model(&body).expect("mixed LET property classifies");
        assert_eq!(m.invariants.len(), 1);
        assert_eq!(m.live.props.len(), 1);
        assert!(m.init_props.is_empty());

        // A captured LET operator argument is closed over the caller's
        // argument, including the callee's arguments.
        let body = init_next("Wrap(v) == LET Y == v\n  K(z) == z\nIN [](K(Y) = 0)\nProp == Wrap(x)");
        let m = model(&body).expect("captured LET operator argument classifies");
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());

        // Re-entering the same nonrecursive helper through a lazy argument
        // restores the caller's expansion context and still finds FALSE.
        let body = init_next("Pick(a, b) == b\nProp == Pick(x, Pick(x, FALSE))");
        let err = model(&body).err().expect("nested helper application is trivially false");
        assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial));
        assert_eq!(err.message, "The spec is trivially false because FALSE is false.");

        // A callee parameter captured by a nested LET survives inlining.
        let body = init_next("Wrap(v) == LET K(z) == LET Y == z IN Y + v IN [](K(1) = 1)\nProp == Wrap(x)");
        let m = model(&body).expect("nested LET capture classifies");
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());

        // A LET-defined function capturing the lazy argument lowers to a
        // closed function constructor and keeps its invariant part.
        let body = init_next("Wrap(v) == LET F[i \\in {0}] == v + i IN [](F[0] = 0)\nProp == Wrap(x)");
        let m = model(&body).expect("LET function capture classifies");
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());

        // Dependent quantifier bounds keep the nested invariant split.
        let body = init_next(r"Prop == \A S \in {{0}, {1}} : \A y \in S : [](x = y)");
        let m = model(&body).expect("dependent quantifier classifies");
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());

        // The same dependency through an operator parameter (`Check(group)`
        // called as `Check(S)`) resolves the lazy binding to the outer binder.
        let body = init_next("Check(group) == \\A y \\in group : [](x = y)\nProp == \\A S \\in {{0}, {1}} : Check(S)");
        let m = model(&body).expect("dependent quantifier through helper classifies");
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());

        // A bound that still depends on state after binding the outer element
        // stays a runtime quantifier and is not rejected as trivially false.
        let body = init_next("Prop == \\A S \\in {{1}} : \\A y \\in (S \\cap x) : FALSE");
        let m = model(&body).expect("state-dependent dependent quantifier classifies");
        assert_eq!(m.init_props.len(), 1);
        assert!(m.invariants.is_empty());
        assert!(m.live.props.is_empty());

        // Passing a LET operator as an argument carries its parameters through
        // nested LET definitions.
        let body = init_next("Check(F(_), v) == [](F(v) = 0)\nProp == LET K(z) == LET Y == z IN Y IN Check(K, x)");
        let m = model(&body).expect("passed LET operator argument classifies");
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());
    }
    #[test]
    fn opaque_constant_quantifier_probes_scale_in_constant_time() {
        let t = Instant::now();
        let m = model(&init_next(r"Prop == \A i \in 1..40000 : [](x # i)")).expect("large opaque forall classifies");
        assert!(t.elapsed() < Duration::from_secs(2), "40,000-binder classification took {:?}", t.elapsed());
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());

        // A 4.5M-element independent product still yields one quantified part.
        let t = Instant::now();
        let m = model(&init_next(r"Prop == \A i \in 1..300 : \A j \in 1..300 : \A k \in 1..50 : [](x # i + j + k)"))
            .expect("large nested forall classifies");
        assert!(t.elapsed() < Duration::from_secs(2), "4.5M-binder classification took {:?}", t.elapsed());
        assert_eq!(m.invariants.len(), 1);
        assert!(m.live.props.is_empty());

        // A helper's bound arguments and an independent liveness conjunct:
        // the liveness quantifier layers are unused and omitted.
        let t = Instant::now();
        let m = model(&init_next("Helper(a, b) == [](x # a) /\\ []<>(x >= 0)\nProp == \\A i \\in 1..300, j \\in 1..300 : Helper(i, j)"))
            .expect("helper property classifies");
        assert!(t.elapsed() < Duration::from_secs(2), "helper classification took {:?}", t.elapsed());
        assert_eq!(m.invariants.len(), 1);
        assert_eq!(m.live.props.len(), 1);
        assert_eq!(m.live.state_atoms.len(), 1, "unused quantifier layers must not duplicate liveness atoms");
    }

    #[test]
    fn probe_budget_bounds_deep_dependent_quantifier_startup() {
        let t = Instant::now();
        let m = model(&init_next(r"Prop == \A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : [](x >= 0)"))
            .expect("deep dependent forall classifies");
        assert!(t.elapsed() < Duration::from_secs(2), "deep dependent quantifier classification took {:?}", t.elapsed());
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());
    }

    #[test]
    fn spine_observes_bound_values_through_lazy_and_operator_parameters() {
        let m = model(&init_next(
            "Wrap(v) == v\nPick(a, b) == b\nProp == [](x >= 0) /\\ (\\A b \\in {TRUE, FALSE} : Wrap(b)) /\\ (\\A c \\in {1} : Pick(c, TRUE))",
        ));
        let err = m.err().expect("nested constant false must be rejected");
        assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial));
        assert_eq!(err.message, "The spec is trivially false because b is false.");
    }
    #[test]
    fn captured_let_binders_and_deferred_domains_are_preserved() {
        let body = init_next(r"Prop == \A i \in 1..3 : LET K == i IN [](x # K)");
        let m = model(&body).expect("LET captured binder classifies");
        assert_eq!(m.invariants.len(), 1);
        assert!(m.init_props.is_empty());
        assert!(m.live.props.is_empty());

        let body = init_next("Check(F(_)) == \\A j \\in F(0) : [](x = j)\nProp == \\A S \\in {{1}, {}} : Check(LAMBDA a : S)");
        let err = model(&body).err().expect("captured operator domain must be a tautology");
        assert_eq!(err.config, Some(ConfigErrorKind::Tautology));

        let body = init_next(r"Prop == \A i \in 1..200000 : \A j \in 1..(IF i = 200000 THEN 0 ELSE 1) : [](x >= 0)");
        let t = Instant::now();
        let err = model(&body).err().expect("unprobed empty tail must be a tautology");
        assert_eq!(err.config, Some(ConfigErrorKind::Tautology));
        assert!(t.elapsed() < Duration::from_secs(10), "deferred domain validation took {:?}", t.elapsed());

        // A captured LAMBDA closure reached through a lazy argument still
        // exposes its dependent empty domain.
        let body =
            init_next("Over(D) == \\A j \\in D : [](x = j)\nCheck(F(_)) == Over(F(0))\nProp == \\A S \\in {{1}, {}} : Check(LAMBDA a : S)");
        let err = model(&body).err().expect("lazy operator capture must be a tautology");
        assert_eq!(err.config, Some(ConfigErrorKind::Tautology));

        // Deferred validation also checks concrete false Boolean binders in an
        // exhausted tail and in a later independent conjunct.
        let body = init_next(r"Prop == \A i \in 1..10000 : [](x >= 0) /\ (\A b \in (IF i = 10000 THEN {FALSE} ELSE {TRUE}) : b)");
        let err = model(&body).err().expect("false tail binder must be SpecTrivial");
        assert_eq!(err.message, "The spec is trivially false because b is false.");

        let prefix = r"\A i \in 1..10000 : \A j \in {i} : [](x >= 0)";
        let body = init_next(&format!("Prop == ({prefix}) /\\ (\\A b \\in {{FALSE}} : b)"));
        let err = model(&body).err().expect("false sibling binder must be SpecTrivial");
        assert_eq!(err.message, "The spec is trivially false because b is false.");

        let body = init_next(&format!("Prop == ({prefix}) /\\ (\\A S \\in {{{{0}}, {{1}}}} : \\A y \\in S : [](x = y))"));
        let m = model(&body).expect("dependent sibling invariant classifies");
        assert_eq!(m.invariants.len(), 2);
        assert!(m.live.props.is_empty());
    }
    #[test]
    fn domain_fuel_incomplete_is_resolved_before_splitting() {
        for n in [20usize, 200_000] {
            let body = init_next(&format!(r"Prop == [](x >= 0) /\ (\A j \in {{k \in 1..{n} : k + 1 < 1}} : FALSE)"));
            let err = model(&body).err().expect("empty set-comprehension domain must be a tautology");
            assert_eq!(err.config, Some(ConfigErrorKind::Tautology), "n={n}");

            let body = init_next(&format!(r"Prop == \A j \in {{k \in 1..{n} : k + 1 = 2}} : [](x = j)"));
            let m = model(&body).unwrap_or_else(|e| panic!("n={n}: {e}"));
            assert_eq!(m.invariants.len(), 1, "n={n}");
            assert!(m.live.props.is_empty(), "n={n}");
        }
    }

    #[test]
    fn deferred_validation_memoizes_dependent_five_level_chain() {
        let variants = [
            ("opaque", "", r"\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : \A m \in 1..k : \A n \in 1..m : [](x > 0)", 1),
            (
                "binder-predicate",
                "",
                r"\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : \A m \in 1..k : \A n \in 1..m : [](x > i + j + k + m + n)",
                1,
            ),
            (
                "opaque-helper",
                "Safe(v) == [](x > v)\n",
                r"\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : \A m \in 1..k : \A n \in 1..m : Safe(n)",
                1,
            ),
            (
                "after-prefix",
                "",
                r"(\A a \in 1..10000 : \A b \in {a} : [](x >= 0)) /\ (\A i \in 1..300 : \A j \in 1..i : \A k \in 1..j : \A m \in 1..k : \A n \in 1..m : [](x > i + j + k + m + n))",
                2,
            ),
        ];
        for (label, extra, prop, invariants) in variants {
            let t = Instant::now();
            let body = init_next(&format!("{extra}Prop == {prop}"));
            let m = model(&body).unwrap_or_else(|e| panic!("{label}: {e}"));
            assert!(t.elapsed() < Duration::from_secs(2), "{label} classifier took {:?}", t.elapsed());
            assert_eq!(m.invariants.len(), invariants, "{label}");
            assert!(m.live.props.is_empty(), "{label}");
        }
    }
    #[test]
    fn dynamic_operator_arguments_do_not_share_cached_validation() {
        for n in [20usize, 2000] {
            for order in 0..2 {
                let first = r"All(LAMBDA v : \A j \in {i} : [](x # j + v))";
                let second = r"All(LAMBDA v : \A j \in (IF i = {n} THEN {} ELSE {i}) : [](x # j + v))".replace("{n}", &n.to_string());
                let body_parts = if order == 0 { (first, second.as_str()) } else { (second.as_str(), first) };
                let prop =
                    format!("All(F(_)) == \\A t \\in 1..2 : F(t)\nProp == \\A i \\in 1..{n} : {} /\\ {}", body_parts.0, body_parts.1);
                let body = init_next(&prop);
                let err = model(&body).err().unwrap_or_else(|| panic!("n={n} order={order}: expected empty domain"));
                assert_eq!(err.config, Some(ConfigErrorKind::Tautology), "n={n} order={order}");
            }
        }
    }

    #[test]
    fn post_cap_spec_trivial_const_domain_errors_and_all_true_drop() {
        // Post-cap SpecTrivial inside a mixed constant/state inner quantifier.
        for (extra, atom, expected) in [("", "FALSE", "FALSE"), ("F == FALSE\n", "F", "F")] {
            let prop = format!(
                r"(\A i \in 1..20000 : \A j \in {{i}} : [](x >= 0)) /\ (\A a \in {{1, 2}} : \A b \in (IF a = 1 THEN {{1}} ELSE {{x}}) : {atom})"
            );
            let err = model(&format!("Init == x \\in {{}}\nNext == x' = x\n{extra}Prop == {prop}")).err().expect("post-cap SpecTrivial");
            assert_eq!(err.config, Some(ConfigErrorKind::SpecTrivial), "{atom}");
            assert_eq!(err.message, format!("The spec is trivially false because {expected} is false."), "{atom}");
        }

        // Direct and post-cap constant domain errors fail with ConfigErrorKind::Eval,
        // while state-dependent bounds stay runtime Init parts.
        for prop in [
            r"\A j \in {1 \div 0} : x # j",
            r"\A j \in Nat : x # j",
            r"\A j \in 42 : x # j",
            r"\A <<a, b>> \in {1} : x # a",
            r"\A <<a, b>> \in SUBSET {1} : x # a",
            r"\A j \in {k \in 1..2 : LET G == k IN (1 \div 0) = G} : x # j",
            r"\A i \in 1..20000 : \A j \in (IF i = 19999 THEN {1 \div 0} ELSE {1}) : x # j",
        ] {
            let err = model(&format!("Init == x \\in {{}}\nNext == x' = x\nProp == {prop}"))
                .err()
                .unwrap_or_else(|| panic!("expected error: {prop}"));
            assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{prop}: {}", err.message);
        }
        let state_m = model("Init == x \\in {}\nNext == x' = x\nProp == \\A j \\in {1 \\div x} : x # j").expect("state-dependent bound");
        assert_eq!(state_m.init_props.len(), 1);

        // Post-cap all-TRUE quantifier (with a state-level sibling so
        // `tlc_has_value` is false and `handle_forall` actually runs) drops
        // cleanly without emitting a spurious Init part, while a late
        // non-Boolean element retains its Init part.
        let all_true = model(&init_next(r"Prop == [](x >= 0) /\ (\A i \in 1..20000 : \A b \in (IF i > 0 THEN {TRUE} ELSE {FALSE}) : b)"))
            .expect("all-TRUE");
        assert!(all_true.init_props.is_empty() && all_true.invariants.len() == 1 && all_true.live.is_empty());
        let late_nonbool =
            model(&init_next(r"Prop == [](x >= 0) /\ (\A i \in 1..20000 : \A b \in (IF i = 20000 THEN {1} ELSE {TRUE}) : b)"))
                .expect("late non-bool");
        assert_eq!(late_nonbool.init_props.len(), 1);
        assert_eq!(late_nonbool.invariants.len(), 1);
    }

    #[test]
    fn streamed_validation_detects_empty_domain_above_growth_limit() {
        let t = Instant::now();
        let body = init_next(r"Prop == \A a, b \in 1..1001 : \A k \in (IF a = 1001 /\ b = 1001 THEN {} ELSE {1}) : [](x # k)");
        let err = model(&body).err().expect("1001x1001 late empty domain must be a tautology");
        assert_eq!(err.config, Some(ConfigErrorKind::Tautology));
        assert!(t.elapsed() < Duration::from_secs(15), "1001x1001 validation took {:?}", t.elapsed());

        // Repeated dependent triangle ranges (`2,001,000` raw bindings, `2,000`
        // unique `j` values) reuse validated interval prefixes and complete.
        let tri_taut = "Init == x \\in {}\nNext == x' = x\nProp == \\A i \\in 1..2000 : \\A j \\in 1..i : \\A k \\in (IF j = 2000 THEN {} ELSE {j}) : x # k";
        let err = model(tri_taut).err().expect("triangle late empty domain must be a tautology");
        assert_eq!(err.config, Some(ConfigErrorKind::Tautology));

        let tri_inv = init_next(r"Prop == \A i \in 1..2000 : \A j \in 1..i : \A k \in {j} : [](x # k)");
        let m = model(&tri_inv).expect("triangle invariant classifies cleanly");
        assert_eq!(m.invariants.len(), 1);
        assert!(m.live.is_empty());

        // Outer-dependent triangle ranges (`2,001,000` unique `(i, j)` pairs
        // across small per-quantifier domains `<= 2000`) complete fully.
        let od_taut = "Init == x \\in {}\nNext == x' = x\nProp == \\A i \\in 1..2000 : \\A j \\in 1..i : \\A k \\in (IF i = 2000 /\\ j = 1 THEN {} ELSE {j}) : x # k";
        assert_eq!(model(od_taut).err().expect("outer-dep tautology").config, Some(ConfigErrorKind::Tautology));
        let od_inv = model(&init_next(r"Prop == \A i \in 1..2000 : \A j \in 1..i : \A k \in {i + j} : [](x # k)")).expect("outer-dep inv");
        assert!(od_inv.invariants.len() == 1 && od_inv.live.is_empty());
    }
}

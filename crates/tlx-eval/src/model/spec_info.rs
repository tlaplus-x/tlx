//! What `TLCGet("spec")` and `TLCGet("action")` report: records naming the
//! parts of the model with their source locations, as TLC builds them
//! (tlc2.module.TLCGetSet, tlc2.tool.Action#toRecord).

use std::sync::Arc;

use super::{location_record, InterpModel, Location};
use crate::env::{Binding, Env};
use crate::eval::Ctx;
use crate::{Interp, SpecInfo};
use tlx_front::ast::Span;
use tlx_sema::hir::{DefId, DefKind, Expr, ExprKind, OpRef};
use tlx_sema::source::EndTrim;
use tlx_value::{Sym, Value};

/// Compact per-action metadata captured at model construction so `SpecInfo`
/// records and `Value::Set` sorting are deferred until first `TLCGet("spec")`
/// / `TLCGet("action")` / `TLCExt!Trace` query (`CODE-11`, `CODE-15`).
pub(crate) struct SpecInfoActionInput {
    name: Arc<str>,
    span: Span,
    def: Option<DefId>,
    /// Detached environment (`Weak<Interp>` in any lazy callables) so storing
    /// `SpecInfoInputs` inside `Interp` cannot form an `Arc<Interp>` cycle.
    env: Env,
}

/// Lightweight inputs for lazy on-demand `SpecInfo` materialization.
pub(crate) struct SpecInfoInputs {
    has_behavior: bool,
    init: (String, Span),
    actions: Vec<SpecInfoActionInput>,
    invariants: Vec<(String, Span)>,
    constraints: Vec<(String, Span)>,
    action_constraints: Vec<(String, Span)>,
    temporals: Vec<Span>,
    implied_inits: Vec<(String, Span)>,
    implied_actions: Vec<(String, Span)>,
    implied_temporals: Vec<(String, Span)>,
}

fn rec(fields: Vec<(&str, Value)>) -> Value {
    Value::record(fields.into_iter().map(|(n, v)| (Sym::new(n), v)).collect())
}

/// A set of records; empty if they cannot be compared.
fn set(elems: Vec<Value>) -> Value {
    Value::set_from(elems).unwrap_or_else(|_| Value::empty_set())
}

/// TLC's location record of `sp` (ending at its last non-blank character).
fn location(ip: &Interp, sp: Span) -> Value {
    location_record(&Location::of(ip.prog.file(sp.file), sp, EndTrim::Blank, super::module_name(ip, sp)))
}

fn named(ip: &Interp, name: &str, sp: Span) -> Value {
    rec(vec![("name", Value::str(name)), ("location", location(ip, sp))])
}

/// The span TLC reports for `e`: the body of a (0-ary) operator it names.
fn body_span(ip: &Interp, e: &Expr) -> Span {
    let mut e = e;
    for _ in 0..16 {
        let ExprKind::Apply { op: OpRef::Def(d), args } = &*e.kind else { break };
        if !args.is_empty() {
            break;
        }
        match &ip.prog.defs[d.idx()].kind {
            DefKind::Op(body) => e = body,
            _ => break,
        }
    }
    e.span
}

/// The span of the whole definition named by `e`.
fn def_span(ip: &Interp, e: &Expr) -> Span {
    match &*e.kind {
        ExprKind::Apply { op: OpRef::Def(d), .. } => ip.prog.defs[d.idx()].span,
        _ => e.span,
    }
}

/// The record of one action of the model (all stored values detached from
/// strong `Arc<Interp>` references so caching `SpecInfo` on `Interp` cannot
/// form a reference cycle).
fn action(ip: &Arc<Interp>, a: &SpecInfoActionInput) -> Value {
    let mut fields = vec![("name", Value::str(&a.name)), ("location", location(ip, a.span))];
    if let Some(d) = a.def {
        let params = &ip.prog.defs[d.idx()].params;
        let mut names = Vec::new();
        let mut context = Vec::new();
        for p in params {
            let name = ip.prog.locals[p.idx()].name.clone();
            let v = match a.env.lookup(*p) {
                Some(Binding::Val(v)) => Some(ip.lazy_handles.detach_value(v.clone())),
                Some(b @ (Binding::Thunk(_) | Binding::Name(..))) => {
                    let (e, env) = b.by_name(&ip.prog).unwrap();
                    ip.eval(e, env, &Ctx::NONE).ok().map(|v| ip.lazy_handles.detach_value(v))
                }
                _ => None,
            };
            // (TLC lists the parameters that have a value: none for an
            // operator applied to arguments that are not constant.)
            if let Some(v) = v {
                context.push((Sym::new(&name), v));
                names.push(Value::str(&name));
            }
        }
        if !names.is_empty() {
            fields.push(("context", Value::record(context)));
            fields.push(("parameters", Value::tuple(names)));
        }
    }
    rec(fields)
}

/// Name and span of the initial predicate.
fn init_entry(ip: &Interp, e: &Expr) -> (String, Span) {
    let name = match &*e.kind {
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => ip.prog.defs[d.idx()].name.to_string(),
        _ => "Init".to_string(),
    };
    (name, body_span(ip, e))
}

/// Capture lightweight metadata for lazy `SpecInfo` construction without
/// building `Value::Record`s, scanning source line/column locations, or
/// sorting sets at model startup.
pub(crate) fn prepare(m: &InterpModel, temporals: &[Expr], implied_temporals: &[(String, Expr)]) -> SpecInfoInputs {
    let ip = &m.ip;
    let cfg = &ip.cfg;
    let actions = m
        .actions()
        .iter()
        .map(|a| SpecInfoActionInput {
            // (An action not from a definition: TLC's Action.UNNAMED_ACTION.)
            name: if a.def.is_some() { Arc::clone(&a.name) } else { Arc::from("UnnamedAction") },
            span: a.span(),
            def: a.def,
            env: a.env.map_values(&|v| ip.lazy_handles.detach_value(v.clone())),
        })
        .collect();
    let invariants = m.invariant_names.iter().zip(m.invariant_exprs()).map(|(n, e)| (n.clone(), body_span(ip, e))).collect();
    let constraints = cfg
        .constraints
        .iter()
        .filter(|n| !super::cfg_true_const(ip, n))
        .zip(m.constraint_exprs())
        .map(|(n, e)| (n.clone(), def_span(ip, e)))
        .collect();
    let action_constraints = cfg
        .action_constraints
        .iter()
        .filter(|n| !super::cfg_true_const(ip, n))
        .zip(m.action_constraint_exprs())
        .map(|(n, e)| (n.clone(), def_span(ip, e)))
        .collect();
    let implied_inits = m.init_props.iter().map(|(n, e)| (n.clone(), body_span(ip, e))).collect();
    let implied_actions = m.action_prop_names.iter().zip(m.action_property_exprs()).map(|(n, e)| (n.clone(), body_span(ip, e))).collect();
    let implied_temporals = implied_temporals.iter().map(|(n, e)| (n.clone(), body_span(ip, e))).collect();
    let temporals = temporals.iter().map(|e| e.span).collect();
    SpecInfoInputs {
        has_behavior: m.has_behavior,
        init: init_entry(ip, m.init_expr()),
        actions,
        invariants,
        constraints,
        action_constraints,
        temporals,
        implied_inits,
        implied_actions,
        implied_temporals,
    }
}

/// Materialize `SpecInfo` on demand from `inputs`.
pub(crate) fn build(ip: &Arc<Interp>, inputs: &SpecInfoInputs) -> SpecInfo {
    let named_list = |ps: &[(String, Span)]| -> Vec<Value> { ps.iter().map(|(n, sp)| named(ip, n, *sp)).collect() };
    let actions: Vec<Value> = inputs.actions.iter().map(|a| action(ip, a)).collect();
    let invariants = named_list(&inputs.invariants);
    let constraints = named_list(&inputs.constraints);
    let action_constraints = named_list(&inputs.action_constraints);
    let variables = ip.prog.vars.iter().map(|v| named(ip, &v.name, v.span)).collect();
    let temporals = inputs.temporals.iter().map(|sp| named(ip, "UnnamedAction", *sp)).collect();
    let init_action = named(ip, &inputs.init.0, inputs.init.1);
    let spec = rec(vec![
        ("impliedinits", set(named_list(&inputs.implied_inits))),
        ("impliedactions", set(named_list(&inputs.implied_actions))),
        ("invariants", set(invariants)),
        ("impliedtemporals", set(named_list(&inputs.implied_temporals))),
        ("temporals", set(temporals)),
        ("actions", set(actions.clone())),
        ("inits", set(if inputs.has_behavior { vec![init_action.clone()] } else { Vec::new() })),
        ("variables", set(variables)),
        ("actionconstraints", set(action_constraints)),
        ("constraints", set(constraints)),
    ]);
    SpecInfo { spec, init_action, actions }
}

pub fn spec_info(m: &InterpModel) -> SpecInfo {
    let parts = m.spec_parts();
    let inputs = prepare(m, &parts.temporals, &parts.implied_temporals);
    build(&m.ip, &inputs)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::env::Env;
    use crate::eval::Ctx;
    use crate::{Interp, InterpModel};
    use tlx_sema::hir::{Expr, ExprKind, OpRef};
    use tlx_value::{ops, Sym, Value};

    fn load_model(name: &str, src: &str, cfg_src: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec("spec-info", src, cfg_src);
        let path = dir.path().join(format!("{name}.tla"));
        let prog = tlx_sema::Program::load(&path, &[]).expect("program load");
        let cfg = tlx_front::cfg::parse_cfg(cfg_src).expect("cfg parse");
        let ip = Interp::new(prog, cfg).expect("interp");
        InterpModel::new(ip).expect("model")
    }

    fn eval_def(ip: &Arc<Interp>, name: &str) -> Value {
        let d = ip.root_def(name).expect("def");
        let call = Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, Default::default());
        ip.eval(&call, &Env::default(), &Ctx::NONE).expect("eval")
    }

    #[test]
    fn spec_info_is_lazy_accurate_and_drops_interp_without_cycles() {
        let src = r#"---- MODULE LazySpecInfo ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Step(n) == x' = n
LazyStep(f) == x' = f[1]
Next == (\E i \in 1..20 : Step(i)) \/ (\E f \in {[k \in Nat |-> k]} : LazyStep(f))
Inv == x >= 0
Con == x < 100
ACon == x' < 100
GetSpec == TLCGet("spec")
GetAction == TLCGet("action")
====
"#;
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Con\nACTION_CONSTRAINT ACon\n";

        // 1. Unqueried model leaves `spec_info` unbuilt and drops `Interp` cleanly.
        let model = load_model("LazySpecInfo", src, cfg);
        assert!(!model.ip.spec_info_initialized(), "SpecInfo must not be built eagerly at startup");
        let weak_ip = Arc::downgrade(&model.ip);
        drop(model);
        assert_eq!(weak_ip.strong_count(), 0, "unqueried SpecInfoInputs retained Arc<Interp>");

        // 2. First query materializes exact records, reattaches lazy callables,
        //    and still drops `Interp` without reference cycles.
        let model = load_model("LazySpecInfo", src, cfg);
        assert!(!model.ip.spec_info_initialized());
        let ip = Arc::clone(&model.ip);
        let weak_ip = Arc::downgrade(&ip);
        let spec = eval_def(&ip, "GetSpec");
        let act = eval_def(&ip, "GetAction");
        assert!(ip.spec_info_initialized(), "TLCGet(\"spec\") must materialize SpecInfo");

        let actions = ops::field(&spec, Sym::new("actions")).unwrap();
        let invariants = ops::field(&spec, Sym::new("invariants")).unwrap();
        let variables = ops::field(&spec, Sym::new("variables")).unwrap();
        let constraints = ops::field(&spec, Sym::new("constraints")).unwrap();
        let action_constraints = ops::field(&spec, Sym::new("actionconstraints")).unwrap();
        assert_eq!(ops::cardinality(&actions).unwrap(), 21);
        assert_eq!(ops::cardinality(&invariants).unwrap(), 1);
        assert_eq!(ops::cardinality(&variables).unwrap(), 1);
        assert_eq!(ops::cardinality(&constraints).unwrap(), 1);
        assert_eq!(ops::cardinality(&action_constraints).unwrap(), 1);
        assert_eq!(ops::field(&act, Sym::new("name")).unwrap(), Value::str("UnnamedAction"));

        // Drop returned `Value`s (which hold reattached strong handles), model, and `ip`.
        drop((spec, act, actions, invariants, variables, constraints, action_constraints));
        drop(model);
        drop(ip);
        assert_eq!(weak_ip.strong_count(), 0, "materialized SpecInfo retained Arc<Interp>");
    }

    #[test]
    fn reentrant_spec_info_in_action_parameter_thunk_does_not_deadlock() {
        let src = r#"---- MODULE ReentrantSpecInfo ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Op(a) == x' = x /\ a = a
Next == Op(TLCGet("spec"))
GetSpec == TLCGet("spec")
====
"#;
        let model = load_model("ReentrantSpecInfo", src, "INIT Init\nNEXT Next\n");
        let spec = eval_def(&model.ip, "GetSpec");
        let actions = ops::field(&spec, Sym::new("actions")).unwrap();
        assert_eq!(ops::cardinality(&actions).unwrap(), 1);
    }
}

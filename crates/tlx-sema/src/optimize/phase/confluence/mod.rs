//! Well-founded tau-confluence action prioritization for unconstrained and
//! constrained safety (`System State` and `ConstrainedSystem State`).
//!
//! Recognizes deterministic top-level `Next` disjuncts (`tau` actions) that:
//! - strictly decrease a composite lexicographic natural measure over finite
//!   phase ranks, bounded natural counters, and proved-finite set cardinalities,
//! - preserve checked invariants, state `CONSTRAINT`s, and diamond-invariant
//!   `[][A]_sub` action properties across every `tau` step and skipped diamond,
//! - commute (via leading mutually exclusive phase guards or disjoint slot
//!   read/write footprints) with every sibling `Next` disjunct.
//!
//! Emits a standalone Lean 4 `ConfluenceCertificate.lean` proof discharging
//! `SlotModel` obligations by `decide`, proving `confluence_safety_iff`,
//! `confluence_specification_iff`, `confluence_counterexample_lifts`,
//! `confluence_deadlock_iff`, and (when constrained)
//! `constrained_confluence_safety_iff`,
//! `constrained_confluence_init_counterexample_lifts`,
//! `constrained_confluence_step_counterexample_lifts`, and
//! `constrained_confluence_deadlock_iff`.

mod analyze;
mod footprint;
mod layout;
mod measure;
mod observe;
mod output;
mod tau;

use std::collections::BTreeMap;

use tlx_front::cfg::{CfgValue, Config};

use crate::builtins::Effect;
use crate::hir::{Expr, ExprKind, LocalId, QuantKind};
use crate::{visit, Program};

use super::domain::{cfg_atom, Domains};
use super::normalize::Normalizer;
use super::sym_totality;
use super::{
    branches, branches_with_if, cfg_constants_supported_with_value_defs, mentions_prime_or_unchanged, unwrap_tlc_eval, CheckSpec,
    ConstOracle, EvalCtx,
};

const MAX_ACTIONS: usize = 128;

/// One top-level `Next` action disjunct handed to the confluence analyzer,
/// paired with any ground constant bindings introduced by `split_actions`.
#[derive(Clone, Debug)]
pub struct ConfluenceActionInput {
    pub name: String,
    pub expr: Expr,
    pub bindings: Vec<(LocalId, CfgValue)>,
}

/// Certified tau-confluence action prioritization plan.
#[derive(Clone, Debug)]
pub struct ConfluencePlan {
    /// Indices into the input `actions` slice that are certified `tau` actions,
    /// in their prioritized evaluation order.
    pub tau_actions: Vec<usize>,
    /// Human-readable names of the certified `tau` actions (matching `tau_actions`).
    pub names: Vec<String>,
    /// Standalone Lean 4 certificate (`ConfluenceCertificate.lean` + `GeneratedConfluence`).
    pub certificate: String,
}

/// Derive a certified tau-confluence prioritization plan for a model whose
/// top-level `Next` disjuncts are explicitly provided (matching the exact
/// ground actions executed by `InterpModel` / `EncModel`), optionally
/// delegating closed constant evaluation to `oracle` (e.g., `InterpConstOracle`).
pub fn confluence_reduction(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    actions: &[ConfluenceActionInput],
    spec: CheckSpec<'_>,
    oracle: Option<&dyn ConstOracle>,
) -> Option<ConfluencePlan> {
    // Fail closed on arbitrary `ACTION_CONSTRAINT`s.
    if !spec.action_constraints.is_empty() {
        return None;
    }
    if actions.len() < 2 || actions.len() > MAX_ACTIONS {
        return None;
    }
    if !cfg_constants_supported_with_value_defs(program, cfg) {
        return None;
    }
    if spec.is_constrained() && !sym_totality::check_projection_observations_total(program, cfg, init, next, spec) {
        return None;
    }

    let mut expand = Normalizer::with_config(program, cfg);
    let init_norm = expand.root(init)?;
    let next_norm = expand.root(next)?;
    let norm_spec = spec.try_map(|e| expand.root(e))?;

    let mut norm_actions = Vec::with_capacity(actions.len());
    for act in actions {
        let expr = expand.root(&act.expr)?;
        let mut aliases = BTreeMap::new();
        for (lid, val) in &act.bindings {
            let atom = cfg_atom(val)?;
            aliases.insert(*lid, atom);
        }
        norm_actions.push(layout::NormalizedAction { name: act.name.clone(), expr, aliases });
    }

    // Fail closed on impure, temporal, or unsupported HIR constructs anywhere
    // in the normalized model.
    if !is_supported_hir(&init_norm)
        || !is_supported_hir(&next_norm)
        || !norm_spec.invariants.iter().all(is_supported_hir)
        || !norm_spec.init_props.iter().all(is_supported_hir)
        || !norm_spec.constraints.iter().all(is_supported_hir)
        || !norm_spec.action_props.iter().all(|e| is_supported_action_prop_hir(e, 0))
        || !norm_actions.iter().all(|a| is_supported_hir(&a.expr))
    {
        return None;
    }

    let init_branches = branches_with_if(&init_norm).or_else(|| branches(&init_norm))?;
    let next_branches = branches_with_if(&next_norm).or_else(|| branches(&next_norm))?;
    let domains = Domains::infer(program, cfg, &init_branches, &next_branches)?;
    let ctx = EvalCtx::new(&domains, oracle);

    let analysis = analyze::analyze(program, ctx, &init_branches, &norm_actions, norm_spec.as_spec())?;
    let open_cert = output::emit(program, &analysis)?;
    let certificate = expand.attach_const_subst(open_cert)?;
    let names = summarize_action_names(analysis.tau_original_indices.iter().map(|&idx| actions[idx].name.as_str()));
    Some(ConfluencePlan { tau_actions: analysis.tau_original_indices, names, certificate })
}

fn summarize_action_names<'a>(names: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    let mut order: Vec<String> = Vec::new();
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    for name in names {
        let entry = counts.entry(name.to_owned()).or_insert_with(|| {
            order.push(name.to_owned());
            0
        });
        *entry += 1;
    }
    order
        .into_iter()
        .map(|name| match counts[&name] {
            1 => name,
            n => format!("{name} (x{n})"),
        })
        .collect()
}

fn is_supported_action_prop_hir(e: &Expr, depth: usize) -> bool {
    if depth >= 64 {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::And(es) => es.iter().all(|x| is_supported_action_prop_hir(x, depth + 1)),
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } => {
            bounds.iter().all(|b| is_supported_hir(&b.set)) && is_supported_action_prop_hir(body, depth + 1)
        }
        ExprKind::BoxAction { action, sub } => is_supported_hir(action) && is_supported_hir(sub) && !mentions_prime_or_unchanged(sub),
        _ => false,
    }
}

fn is_supported_hir(e: &Expr) -> bool {
    let mut ok = true;
    check_supported_hir(e, 0, &mut ok);
    ok
}

fn check_supported_hir(e: &Expr, depth: usize, ok: &mut bool) {
    if !*ok || depth >= 128 {
        *ok = false;
        return;
    }
    match &*e.kind {
        ExprKind::Builtin { op, .. } => {
            if op.metadata().effect != Effect::Pure
                || matches!(
                    op,
                    crate::builtins::Builtin::Enabled
                        | crate::builtins::Builtin::Always
                        | crate::builtins::Builtin::Eventually
                        | crate::builtins::Builtin::LeadsTo
                )
            {
                *ok = false;
                return;
            }
        }
        ExprKind::Decimal(_)
        | ExprKind::BoxAction { .. }
        | ExprKind::AngleAction { .. }
        | ExprKind::Fairness { .. }
        | ExprKind::QuantUnbounded { .. }
        | ExprKind::TemporalQuant { .. }
        | ExprKind::InstVar { .. }
        | ExprKind::Apply { .. }
        | ExprKind::OpArg(_)
        | ExprKind::Lambda { .. }
        | ExprKind::Let { .. }
        | ExprKind::At => {
            *ok = false;
            return;
        }
        _ => {}
    }
    visit::children(e, &mut |c| check_supported_hir(c, depth + 1, ok));
}

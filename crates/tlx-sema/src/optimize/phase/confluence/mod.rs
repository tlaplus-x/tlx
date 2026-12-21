//! Well-founded tau-confluence action prioritization for unconstrained safety.
//!
//! Recognizes deterministic top-level `Next` disjuncts (`tau` actions) that:
//! - strictly decrease a well-founded measure over finite phase ranks and/or
//!   natural-number slot counters,
//! - preserve all checked invariants across every `tau` step, and
//! - commute (via leading mutually exclusive phase guards or disjoint slot
//!   read/write footprints) with every sibling `Next` disjunct.
//!
//! Emits a standalone Lean 4 `ConfluenceCertificate.lean` proof discharging
//! `SlotModel` obligations by `decide`, proving `confluence_safety_iff`,
//! `confluence_specification_iff`, `confluence_counterexample_lifts`, and
//! `confluence_deadlock_iff`.

mod analyze;
mod footprint;
mod output;
mod sym_compose;
mod tau;

pub use sym_compose::{confluence_subgroup_symmetry_certificate, confluence_symmetry_certificate};

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config};

use crate::builtins::Effect;
use crate::hir::{Expr, ExprKind, LocalId};
use crate::{visit, Program};

use super::domain::{cfg_atom, Domains};
use super::normalize::Normalizer;
use super::{branches, branches_with_if, cfg_constants_supported_with_value_defs, CheckSpec, ConstOracle, EvalCtx};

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
    /// Exhaustive typed family of [`Self::certificate`].
    pub cert_kind: super::ProofCertKind,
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
    confluence_reduction_avoiding(program, cfg, init, next, actions, spec, oracle, &BTreeSet::new())
}

/// Like [`confluence_reduction`], avoiding `avoid_phase_keys` in phase-slot
/// value domains so variables ranging over symmetric key sets (such as `Colors`)
/// become `Data` slots compatible with composed `GeneratedConfluenceSymmetry`.
#[allow(clippy::too_many_arguments)] // mirrors confluence_reduction plus symmetry-key filter
pub fn confluence_reduction_avoiding(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    actions: &[ConfluenceActionInput],
    spec: CheckSpec<'_>,
    oracle: Option<&dyn ConstOracle>,
    avoid_phase_keys: &BTreeSet<Arc<str>>,
) -> Option<ConfluencePlan> {
    // Stage 12 covers strictly unconstrained safety (`System State`).
    if spec.is_constrained() {
        return None;
    }
    if actions.len() < 2 || actions.len() > MAX_ACTIONS {
        return None;
    }
    if !cfg_constants_supported_with_value_defs(program, cfg) {
        return None;
    }

    let mut expand = Normalizer::with_config(program, cfg);
    let init_norm = expand.root(init)?;
    let next_norm = expand.root(next)?;
    let invs_norm: Vec<Expr> = spec.invariants.iter().map(|e| expand.root(e)).collect::<Option<_>>()?;

    let mut norm_actions = Vec::with_capacity(actions.len());
    for act in actions {
        let expr = expand.root(&act.expr)?;
        let mut aliases = BTreeMap::new();
        for (lid, val) in &act.bindings {
            let atom = cfg_atom(val)?;
            aliases.insert(*lid, atom);
        }
        norm_actions.push(analyze::NormalizedAction { name: act.name.clone(), expr, aliases });
    }

    let moved = if avoid_phase_keys.is_empty() {
        None
    } else {
        let mut mk = super::equiv_sym::MovedKeys::default();
        for k in avoid_phase_keys {
            mk.model.insert(k.clone());
            mk.str.insert(k.clone());
        }
        Some(mk)
    };
    let analysis = prepare_confluence_analysis(program, cfg, &init_norm, &next_norm, &invs_norm, &norm_actions, oracle, moved.as_ref())?;
    let open_cert = output::emit(program, &analysis)?;
    let certificate = expand.attach_const_subst(open_cert)?;
    let names = summarize_action_names(analysis.tau_original_indices.iter().map(|&idx| actions[idx].name.as_str()));
    Some(ConfluencePlan { tau_actions: analysis.tau_original_indices, names, certificate, cert_kind: super::ProofCertKind::Confluence })
}

/// Shared confluence HIR gate, forward domain inference, and slot analysis
/// reused by both standalone `GeneratedConfluence` and composed
/// `GeneratedConfluenceSymmetry` (`CODE-08`).
#[allow(clippy::too_many_arguments)] // passes normalized spec components and optional symmetry-key filter
fn prepare_confluence_analysis(
    program: &Program,
    cfg: &Config,
    init_norm: &Expr,
    next_norm: &Expr,
    invs_norm: &[Expr],
    norm_actions: &[analyze::NormalizedAction],
    oracle: Option<&dyn ConstOracle>,
    avoid_phase_keys: Option<&super::equiv_sym::MovedKeys>,
) -> Option<analyze::ConfluenceAnalysis> {
    // Fail closed on impure, temporal, or unsupported HIR constructs anywhere
    // in the normalized model.
    if !is_supported_hir(init_norm)
        || !is_supported_hir(next_norm)
        || !invs_norm.iter().all(is_supported_hir)
        || !norm_actions.iter().all(|a| is_supported_hir(&a.expr))
    {
        return None;
    }

    let init_branches = branches_with_if(init_norm).or_else(|| branches(init_norm))?;
    let next_branches = branches_with_if(next_norm).or_else(|| branches(next_norm))?;
    let domains = Domains::infer(program, cfg, &init_branches, &next_branches)?;
    let ctx = EvalCtx::new(&domains, oracle);

    analyze::analyze(program, ctx, &init_branches, norm_actions, invs_norm, avoid_phase_keys)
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

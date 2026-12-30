//! Well-founded tau-confluence and Lipton right-mover action prioritization
//! for unconstrained and constrained safety (`ConfluenceCertificate.lean` and
//! `ConfluenceSymCertificate.lean`).
//!
//! Recognizes deterministic top-level `Next` disjuncts (`tau` actions) over
//! scalar, 1D/2D/3D nested-map, and fixed-schema record `Phase`/`Data`/`Nat`/`Set`
//! slots that:
//! - strictly decrease a well-founded measure over finite phase ranks and/or
//!   natural-number slot counters,
//! - preserve invariants (including anti-monotone set invariants under `SetUnion`),
//!   state `CONSTRAINT`s, reflexive `ACTION_CONSTRAINT`s, and reflexive action
//!   `PROPERTY` formulas across every `tau` step, and
//! - right-commute (via generalized leading phase/nat mutex guards, disjoint
//!   slot footprints, associative-commutative `SetUnion`, or one-sided
//!   upward-monotone `MonoGuard` set reads) with every sibling `Next` disjunct.

mod analyze;
mod mono;
mod output;
mod sym_compose;
mod tau;

pub use sym_compose::{confluence_subgroup_symmetry_certificate, confluence_symmetry_certificate};

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config};

use crate::hir::{Expr, LocalId};
use crate::Program;

use super::action_dep::{normalize_actions, NormalizedAction};
use super::domain::Domains;
use super::hir_util::{is_supported_normalized_action_hir, is_supported_normalized_hir};
use super::sym_norm::SymNormalizer;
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
/// delegating closed constant evaluation to `oracle`, and avoiding
/// `avoid_phase_keys` (`Model`/`Str`) in phase-slot value domains so variables
/// ranging over globally-typed symmetric key sets become `Data` slots
/// compatible with composed `GeneratedConfluenceSymmetry`.
///
/// `SymGroupKind::Int` scalarset positions are separated by [`ScalarsetLayout`]
/// during `GeneratedConfluenceSymmetry` lowering rather than filtered by raw
/// integer value, so numeric control phases (`0/1/2`) overlapping an `Int`
/// candidate never suppress standalone or composed confluence.
#[allow(clippy::too_many_arguments)] // passes explicit action list, oracle, and symmetry-key filter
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
    if actions.len() < 2 || actions.len() > MAX_ACTIONS {
        return None;
    }
    if !cfg_constants_supported_with_value_defs(program, cfg) {
        return None;
    }

    let mut expand = SymNormalizer::for_phase_with_config(program, cfg);
    let init_norm = expand.normalize(init)?;
    let next_norm = expand.normalize(next)?;
    let owned_spec = spec.try_map(|e| expand.normalize(e))?;
    let norm_spec = owned_spec.as_spec();
    let norm_actions = normalize_actions(&mut expand, actions)?;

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
    let analysis =
        prepare_confluence_analysis(program, cfg, &init_norm, &next_norm, norm_spec, &norm_actions, oracle, moved.as_ref(), None)?;
    let open_cert = output::emit(program, &analysis)?;
    let certificate = expand.attach_const_subst(open_cert)?;
    let names = summarize_action_names(analysis.tau_original_indices.iter().map(|&idx| actions[idx].name.as_str()));
    Some(ConfluencePlan { tau_actions: analysis.tau_original_indices, names, certificate, cert_kind: super::ProofCertKind::Confluence })
}

/// Shared confluence HIR gate, forward domain inference, and slot analysis
/// reused by both standalone `GeneratedConfluence` and composed
/// `GeneratedConfluenceSymmetry` (`CODE-08`).
#[allow(clippy::too_many_arguments)] // passes normalized spec components, optional symmetry-key filter, and position layouts
fn prepare_confluence_analysis(
    program: &Program,
    cfg: &Config,
    init_norm: &Expr,
    next_norm: &Expr,
    norm_spec: CheckSpec<'_>,
    norm_actions: &[NormalizedAction],
    oracle: Option<&dyn ConstOracle>,
    avoid_phase_keys: Option<&super::equiv_sym::MovedKeys>,
    var_layouts: Option<&[super::ScalarsetLayout]>,
) -> Option<analyze::ConfluenceAnalysis> {
    // Fail closed on impure, temporal, or unsupported HIR constructs anywhere
    // in the normalized model. Error-free stuttering acceptance for action
    // constraints and action properties is checked after domain/slot inference
    // inside `analyze::analyze` (`action_expr_stutter_accepts_total`).
    if !is_supported_normalized_hir(init_norm)
        || !is_supported_normalized_hir(next_norm)
        || !norm_spec.invariants.iter().all(is_supported_normalized_hir)
        || !norm_spec.init_props.iter().all(is_supported_normalized_hir)
        || !norm_spec.constraints.iter().all(is_supported_normalized_hir)
        || !norm_spec.action_constraints.iter().all(is_supported_normalized_action_hir)
        || !norm_spec.action_props.iter().all(is_supported_normalized_action_hir)
        || !norm_actions.iter().all(|a| is_supported_normalized_hir(&a.expr))
    {
        return None;
    }

    let init_branches = branches_with_if(init_norm).or_else(|| branches(init_norm))?;
    let next_branches = branches_with_if(next_norm).or_else(|| branches(next_norm))?;
    let domains = Domains::infer(program, cfg, &init_branches, &next_branches)?;
    let ctx = EvalCtx::new(&domains, oracle);

    analyze::analyze(program, ctx, &init_branches, norm_actions, norm_spec, avoid_phase_keys, var_layouts)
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

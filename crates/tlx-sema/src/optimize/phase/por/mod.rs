//! Automatic synthesis and Lean 4 certification of guard-based NES/NDS
//! stubborn sets and multi-arrival BFS sleep-set partial-order reduction
//! (`StubbornPorCertificate.lean`).
//!
//! Reuses `phase::action_dep` (`SlotLayout`, `ActionFootprint`, `SlotEffect`,
//! `GuardAtom`, `effect_can_enable`, `guards_mutually_exclusive`,
//! `record_non_union_set_reads`, `SymContext`) as the single semantic owner
//! (`CODE-08`), emitting a standalone Lean 4 `GeneratedStubbornPor` certificate
//! proving pairwise independence, NES soundness, orbit equivariance, BFS
//! sleep-set reachability/deadlock preservation, and stubborn-set + GSEA
//! cycle-proviso safety/deadlock preservation over `System` and
//! `ConstrainedSystem`.

mod analyze;
mod output;
#[cfg(test)]
mod tests;

use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config};

use crate::hir::{Expr, VarId};
use crate::Program;

use super::action_dep::{normalize_actions, spec_checks_are_pure, SymContext};
use super::confluence::ConfluenceActionInput;
use super::domain::Domains;
use super::hir_util::{is_supported_normalized_action_hir, is_supported_normalized_hir};
use super::spec::{CheckSpec, ProofCertKind};
use super::sym_norm::SymNormalizer;
use super::{branches, branches_with_if, cfg_constants_supported, ConstOracle, EvalCtx};

/// Maximum number of ground `Next` actions supported by `TransitionPor` `u64` bitmasks.
pub const MAX_POR_ACTIONS: usize = 64;

const _: () = assert!(MAX_POR_ACTIONS == u64::BITS as usize);

/// One structural projection step locating a leaf slot for runtime guard evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PorSlotStep {
    Index(CfgValue),
    Field(Arc<str>),
}

/// Comparison operator for runtime [`PorGuardPred::IntCmp`] evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PorCmpOp {
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Neq,
}

/// Runtime-evaluable leaf predicate corresponding to a certified leading `PorGuard`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PorGuardPred {
    /// Leaf equals one of the discrete atoms in `allowed` (`PhaseEq` / `PhaseIn`).
    InAtoms(Vec<CfgValue>),
    /// Leaf does not equal `forbidden` (`PhaseNe`).
    NeAtom(CfgValue),
    /// Integer leaf satisfies `val <op> bound` (`NatCmp`).
    IntCmp { op: PorCmpOp, bound: i64 },
    /// Set leaf is non-empty (`SetNonEmpty`).
    SetNonEmpty,
    /// Set leaf contains a record with `"type"` field equal to `tag` (`SetHasTag`).
    SetHasRecordTag(CfgValue),
}

/// One certified leading short-circuit-safe guard atom lowered for runtime evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PorGuardAtom {
    pub var: VarId,
    pub path: Vec<PorSlotStep>,
    pub pred: PorGuardPred,
}

/// Complete Lean-certified stubborn-set and BFS sleep-set POR plan shared by
/// `-interp` and `-compile`.
#[derive(Clone, Debug)]
pub struct PorPlan {
    pub action_count: usize,
    /// Bit `b` set in `independent_masks[a]` iff `(a, b)` is certified independent.
    pub independent_masks: Vec<u64>,
    /// Bit `b` set in `interference_masks[a]` iff `¬ independent(a, b)`.
    pub interference_masks: Vec<u64>,
    /// Bit `a` set iff action `a` writes no slot read by `INVARIANT` / `CONSTRAINT` /
    /// `ACTION_CONSTRAINT` / `ACTION_PROP`.
    pub invisible_mask: u64,
    /// Per-action leading guards evaluated at runtime for NES stubborn closure.
    pub action_guards: Vec<Vec<PorGuardAtom>>,
    /// Per-action, per-guard NES masks (`nes_masks[a][g]` lists all actions that can enable `g`).
    pub nes_masks: Vec<Vec<u64>>,
    /// Whether at least one invisible action has an independent partner (so strict
    /// stubborn subsets can form at runtime).
    pub has_stubborn: bool,
    /// Whether every active symmetry generator fixes every action index (`actPerm g a = a`).
    pub actions_symmetry_invariant: bool,
    /// Human-readable details for the `Optimizations:` banner and `-stats json`.
    pub details: Vec<String>,
    pub certificate: String,
    pub cert_kind: ProofCertKind,
}

/// Synthesize and Lean-certify a guard-based NES/NDS stubborn-set and BFS
/// sleep-set POR plan for safety checking (both unconstrained `System` and
/// constrained `ConstrainedSystem`), optionally orbit-equivariant under `sym`.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_por_plan(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    actions: &[ConfluenceActionInput],
    spec: CheckSpec<'_>,
    sym: &SymContext,
    oracle: Option<&dyn ConstOracle>,
) -> Option<PorPlan> {
    if program.vars.is_empty() || actions.len() < 2 || actions.len() > MAX_POR_ACTIONS {
        return None;
    }
    if !cfg_constants_supported(program, cfg) || !spec_checks_are_pure(program, cfg, spec) {
        return None;
    }

    let mut expand = SymNormalizer::for_phase_with_config(program, cfg);
    let init_norm = expand.normalize(init)?;
    let next_norm = expand.normalize(next)?;
    if !is_supported_normalized_hir(&init_norm) || !is_supported_normalized_hir(&next_norm) {
        return None;
    }

    let norm_actions = normalize_actions(&mut expand, actions)?;
    if norm_actions.len() != actions.len() || !norm_actions.iter().all(|a| is_supported_normalized_hir(&a.expr)) {
        return None;
    }

    let owned_spec = spec.try_map(|e| expand.normalize(e))?;
    let norm_spec = owned_spec.as_spec();
    let all_spec_ok =
        [norm_spec.invariants, norm_spec.init_props, norm_spec.constraints].into_iter().flatten().all(is_supported_normalized_hir)
            && [norm_spec.action_constraints, norm_spec.action_props].into_iter().flatten().all(is_supported_normalized_action_hir);
    if !all_spec_ok {
        return None;
    }

    let init_branches = branches_with_if(&init_norm).or_else(|| branches(&init_norm))?;
    let next_branches = branches_with_if(&next_norm).or_else(|| branches(&next_norm))?;
    let domains = Domains::infer(program, cfg, &init_branches, &next_branches)?;
    let ctx = EvalCtx::new(&domains, oracle);

    let analysis = analyze::analyze(program, ctx, &init_branches, &norm_actions, norm_spec, sym)?;
    let constrained = spec.is_constrained();
    let open_cert = output::emit(&analysis, constrained)?;
    let certificate = expand.attach_const_subst(open_cert)?;

    Some(PorPlan {
        action_count: analysis.action_names.len(),
        independent_masks: analysis.independent_masks,
        interference_masks: analysis.interference_masks,
        invisible_mask: analysis.invisible_mask,
        action_guards: analysis.runtime_guards,
        nes_masks: analysis.nes_masks,
        has_stubborn: analysis.has_stubborn,
        actions_symmetry_invariant: analysis.actions_symmetry_invariant,
        details: analysis.details,
        certificate,
        cert_kind: ProofCertKind::StubbornPor,
    })
}

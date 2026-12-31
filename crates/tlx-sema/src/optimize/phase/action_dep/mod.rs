//! Shared multi-dimensional slot layout, algebraic semilattice effect
//! summaries, and short-circuit-safe leading-guard dependency algebra for
//! `optimize::phase` reduction passes.
//!
//! Used by `confluence` (and upcoming mover, stubborn-POR, and progress-measure
//! passes) as the single semantic owner for action read/write footprints,
//! `NatDelta`/`SetUnion` algebraic effects, and guard mutual-exclusion /
//! enabling / disabling queries (`CODE-08`).

mod effects;
mod guards;
mod monotone;
mod slots;
mod sym;
#[cfg(test)]
mod tests;

use std::collections::BTreeMap;

use tlx_front::cfg::CfgValue;

use crate::hir::{Expr, LocalId};

use super::confluence::ConfluenceActionInput;
use super::domain::{cfg_atom, Atom};
use super::sym_norm::SymNormalizer;

/// Normalized top-level ground action paired with its concrete `LocalId -> Atom`
/// binding map, shared across `confluence` and `sweepline` (`CODE-08`).
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct NormalizedAction {
    pub name: String,
    pub expr: Expr,
    pub aliases: BTreeMap<LocalId, Atom>,
}

/// Convert ground `(LocalId, CfgValue)` action bindings into `Atom` aliases.
pub(in crate::optimize::phase) fn convert_action_bindings(bindings: &[(LocalId, CfgValue)]) -> Option<BTreeMap<LocalId, Atom>> {
    let mut aliases = BTreeMap::new();
    for (lid, val) in bindings {
        aliases.insert(*lid, cfg_atom(val)?);
    }
    Some(aliases)
}

/// Normalize each pre-split action expression through `expand` and convert its
/// ground bindings into [`NormalizedAction`] entries (`CODE-08`).
pub(in crate::optimize::phase) fn normalize_actions(
    expand: &mut SymNormalizer<'_>,
    actions: &[ConfluenceActionInput],
) -> Option<Vec<NormalizedAction>> {
    let mut out = Vec::with_capacity(actions.len());
    for act in actions {
        let expr = expand.normalize(&act.expr)?;
        let aliases = convert_action_bindings(&act.bindings)?;
        out.push(NormalizedAction { name: act.name.clone(), expr, aliases });
    }
    Some(out)
}

pub(in crate::optimize::phase) use effects::{
    analyze_action_footprint, record_expr_reads, record_non_union_set_reads, ActionFootprint, SlotEffect,
};
pub(in crate::optimize::phase) use guards::{
    action_expr_stutter_accepts_total, effect_can_enable, is_total_guard_expr_with_locals, CmpOp, GuardAtom, GuardRestrictionSet,
    MAX_QUANT_UNROLL,
};
pub(in crate::optimize::phase) use monotone::{extract_static_set_union_added, is_proved_set_expr};
pub(in crate::optimize::phase) use slots::{SlotLayout, SlotLayoutConfig, SlotPath, SlotRef, SlotStep, SlotTree};
pub(in crate::optimize::phase) use sym::{
    atom_to_cfg, build_sym_generators, leaf_is_plain_int, map_dom_allows_int_perm, spec_checks_are_pure, AtomPerm, SymContext,
};

#[allow(unused_imports)]
pub(in crate::optimize::phase) use effects::{record_action_reads_with_leaf_hook, record_expr_reads_scoped, MAX_READ_WORK};
#[allow(unused_imports)]
pub(in crate::optimize::phase) use guards::{
    effect_can_disable, extract_leading_guards, extract_leading_guards_bounded, guards_mutually_exclusive, MAX_GUARD_WORK,
};
#[allow(unused_imports)]
pub(in crate::optimize::phase) use slots::{SlotTarget, MAX_MAP_KEYS, MAX_PHASES, MAX_SLOT_DEPTH, MAX_TOTAL_SLOTS};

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
mod slots;
#[cfg(test)]
mod tests;

pub(in crate::optimize::phase) use effects::{analyze_action_footprint, record_expr_reads, ActionFootprint};
pub(in crate::optimize::phase) use guards::MAX_QUANT_UNROLL;
pub(in crate::optimize::phase) use slots::{SlotLayout, SlotLayoutConfig, SlotRef, SlotTree};

// Stage-2 shared `action_dep` API surface (consumed by upcoming mover,
// stubborn-POR, and sweep-line passes; exercised directly by unit tests).
#[allow(unused_imports)]
pub(in crate::optimize::phase) use effects::{SlotEffect, MAX_READ_WORK};
#[allow(unused_imports)]
pub(in crate::optimize::phase) use guards::{
    effect_can_disable, effect_can_enable, extract_leading_guards, extract_leading_guards_bounded, guards_mutually_exclusive, CmpOp,
    GuardAtom, MAX_GUARD_WORK,
};
#[allow(unused_imports)]
pub(in crate::optimize::phase) use slots::{SlotStep, SlotTarget, MAX_MAP_KEYS, MAX_PHASES, MAX_SLOT_DEPTH, MAX_TOTAL_SLOTS};

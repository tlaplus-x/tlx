//! Keyed functional-dependency `CHOOSE` symmetry analyzer and Lean 4 emitter
//! (`KeyedFdChooseCertificate.lean`).
//!
//! Certifies symmetry for consensus and atomic-commit specifications whose
//! `CHOOSE` expressions project a key-free value field whose agreement is
//! guaranteed by inductive keyed functional-dependency invariants (`oneShotGuard`,
//! `msgKeyedUniformVal`, `provMapWitness`, `derivedTagWitness`), together with
//! `IntMax`/`IntMin` extremum folds and exact `k`-subset families.

mod emit;
mod ir;
mod lower;
mod lower_expr;
mod schema;
mod synth;

use std::collections::BTreeSet;

use tlx_front::cfg::Config;

use super::super::{
    domain::{Atom, Domains},
    sym_groups::GroupInfo,
    sym_norm::SymNormalizer,
    Branch, CheckSpec, OpenCert, SymGroup,
};
use crate::{hir::Expr, Program};

/// Attempt to certify a `CHOOSE`-bearing model via `KeyedFdChooseCertificate.lean`.
#[allow(clippy::too_many_arguments)]
pub(super) fn certify(
    program: &Program,
    cfg: &Config,
    typed_groups: &[SymGroup],
    groups: &[GroupInfo],
    all_keys: &BTreeSet<Atom>,
    norm: &SymNormalizer<'_>,
    initial: &Expr,
    init_branches: &[Branch],
    next_norm: &Expr,
    steps: &[Branch],
    norm_spec: CheckSpec<'_>,
) -> Option<OpenCert> {
    if init_branches.is_empty() || steps.is_empty() || init_branches.len() > 128 || steps.len() > 512 {
        return None;
    }

    let domains = Domains::infer_with_folds(program, cfg, init_branches, steps, &norm.fold_vars)?;
    let schema = schema::analyze_schema(program, cfg, &domains, groups, all_keys, init_branches, steps, norm_spec)?;

    // Totality and finite-shape gate (identical to classic `choose_sym`).
    let (equiv_groups, equiv_all_keys) = super::super::equiv_sym::validate_typed_groups(typed_groups)?;
    let bound_hints = vec![None; program.vars.len()];
    let _totality = super::super::sym_totality::build_choose_totality_checker(
        program,
        cfg,
        &equiv_groups,
        &equiv_all_keys,
        initial,
        next_norm,
        norm_spec,
        &norm.fold_vars,
        &bound_hints,
    )?;

    let mut lowerer = lower::FdLowerer::new(program, cfg, &domains, groups, all_keys, &schema);
    let mut init_cases = Vec::with_capacity(init_branches.len());
    for ib in init_branches {
        init_cases.push(lowerer.lower_init_branch(ib)?);
    }
    let mut step_cases = Vec::with_capacity(steps.len());
    for sb in steps {
        step_cases.push(lowerer.lower_step_branch(sb)?);
    }
    let observation = lowerer.lower_choice_tests(norm_spec.invariants)?;
    let init_observation = lowerer.lower_choice_tests(norm_spec.init_props)?;
    let constraint_test = lowerer.lower_choice_tests(norm_spec.constraints)?;
    let action_constraint_test = lowerer.lower_pure_tests(norm_spec.action_constraints)?;
    let action_observation = lowerer.lower_pure_tests(norm_spec.action_props)?;

    if !lowerer.used_choose {
        return None;
    }

    let inv = synth::synthesize_and_check_inv(
        schema.maps.len(),
        schema.msg_sets.len(),
        &init_cases,
        &step_cases,
        &observation,
        &init_observation,
        &constraint_test,
    )?;

    Some(emit::emit_certificate(
        groups,
        &schema,
        &lowerer.consts,
        &lowerer.atoms,
        initial,
        &init_cases,
        &step_cases,
        &inv,
        &observation,
        &init_observation,
        &constraint_test,
        &action_constraint_test,
        &action_observation,
        norm_spec.is_constrained(),
    ))
}

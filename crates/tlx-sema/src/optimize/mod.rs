//! Rule-based state reduction on HIR and a restricted transition IR.
//!
//! Checking uses a proved projection of concrete states. Artifact generation
//! cleans up the transition IR before mathematical counter saturation.
//! See docs/optimization.md for the preservation contracts and trust boundary.

mod analysis;
mod lean;
mod phase;
mod projection;

pub use lean::projection_lean;
pub use phase::{
    age_projection, age_projection_with_spec, bounded_perm_group_order, cfg_constants_supported, cfg_constants_supported_with_value_defs,
    choose_symmetry_certificate, choose_symmetry_certificate_with_spec, choose_symmetry_certificate_with_typed_groups, classify_ac_op_body,
    classify_extrema_ite, confluence_reduction, confluence_reduction_avoiding, confluence_subgroup_symmetry_certificate,
    confluence_symmetry_certificate, equiv_symmetry_certificate, equiv_symmetry_certificate_with_spec,
    equiv_symmetry_certificate_with_typed_groups, equiv_symmetry_certificate_with_typed_groups_and_layout,
    equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle, fresh_alloc_subgroup_symmetry_certificate_with_spec,
    fresh_alloc_symmetry_certificate_with_spec, history_projection, history_projection_with_spec, infer_var_domains, is_closed_expr,
    match_rec_fold_let, ordered_projection, ordered_projection_with_spec, partial_equiv_symmetry_certificate_with_spec,
    partial_equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle, phase_projection, phase_projection_with_spec,
    phase_projection_with_spec_avoiding, proves_var_membership, sequence_length_projection, sequence_length_projection_with_spec,
    subgroup_symmetry_certificate_with_spec, subgroup_symmetry_certificate_with_spec_and_layout,
    subgroup_symmetry_certificate_with_spec_and_layout_with_oracle, symmetry_certificate, symmetry_certificate_with_spec,
    symmetry_certificate_with_typed_groups, symmetry_certificate_with_typed_groups_and_layout,
    symmetry_certificate_with_typed_groups_and_layout_with_oracle, symmetry_projection_certificate,
    symmetry_projection_certificate_with_spec, symmetry_projection_certificate_with_typed_groups, symmetry_view_certificate_with_spec,
    symmetry_view_certificate_with_typed_groups, temporal_subgroup_symmetry_certificate_with_spec,
    temporal_subgroup_symmetry_certificate_with_spec_and_layout, temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle,
    temporal_symmetry_certificate_with_spec, temporal_symmetry_certificate_with_typed_groups,
    temporal_symmetry_certificate_with_typed_groups_and_layout, temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle,
    threshold_counter_projection, threshold_counter_projection_with_spec, unobserved_projection, unobserved_projection_with_spec,
    unobserved_projection_with_spec_avoiding, unwrap_tlc_eval, AcOpKind, CertifiedSymmetry, CheckSpec, ConfluenceActionInput,
    ConfluencePlan, ConstOracle, ExtremaKind, FieldProjection, IntLeafCollector, OrderedHistory, OrderedPlan, OrderedShape, PosStep,
    ProofCertKind, ProofCertificate, RawConst, RecFoldStep, ScalarsetLayout, SymGroup, SymGroupKind, SymNormalizer, SymSubgroup,
    TemporalFairness, TemporalSpec, AUTOSYM_MAX_GROUPS, AUTOSYM_MAX_KEYS, AUTOSYM_MAX_ORDER, MAX_CONST_DEPTH, MAX_CONST_NODES,
    MAX_SET_CARD, SUBGROUP_MAX_ORDER, SUBGROUP_MAX_UNIVERSE,
};
pub use projection::unobserved_variables;
mod certify;
mod constant;
mod counter;
mod dead;
mod emit;
mod ir;
mod lower;
mod passes;
mod simplify;
mod verify;
mod verify_cleanup;

#[cfg(test)]
mod cleanup_tests;
#[cfg(test)]
mod tests;

use crate::hir::Span;
use crate::Program;
use tlx_front::cfg::Config;

/// A refusal to translate or validate, retaining its source location.
#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub span: Option<Span>,
    pub message: String,
}

impl Diagnostic {
    fn new(message: impl Into<String>) -> Self {
        Self { span: None, message: message.into() }
    }

    fn at(span: Span, message: impl Into<String>) -> Self {
        Self { span: Some(span), message: message.into() }
    }
}

/// Generated artifacts, constructed only after every pass and finite domain
/// has been validated. The report is explanatory, not a reusable proof token.
#[derive(Debug)]
pub struct Artifact {
    pub module: String,
    pub config: String,
    pub report: String,
    /// Connected pass certificates; None means an internal proposal only.
    pub certificate: Option<String>,
}

/// Lower the complete configured observation set, run the default pass
/// pipeline, and emit a standalone `Optimized` module. Does not model check or
/// claim safety. Unsupported inputs never produce a partial optimization.
pub fn optimize_model(program: &mut Program, config: &Config) -> Result<Artifact, Diagnostic> {
    let model = lower::lower(program, config)?;
    let (model, remarks, certificate) = passes::Pipeline::default().run(model)?;
    verify::finite(&model)?;
    let mut artifact = emit::emit(&model, &remarks);
    artifact.certificate = Some(certificate);
    Ok(artifact)
}

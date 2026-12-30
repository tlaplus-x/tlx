//! Composition of certified state projections (`DerivedState`, `Erasure`,
//! `PhaseField`, and sequential compositions) with declared `.cfg` `SYMMETRY`.
//!
//! Keeps `optimization.rs` within `CODE-02` size bounds while centralizing the
//! declared-symmetry projection gate and composed symmetry certification hook.

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_value::SymAtom;

use super::symmetry_cert::{convert_var_layouts, convert_view_layout};
use super::{behavior, AppliedReductionStage, Behavior, InterpModel, ProjectionMode, SymmetryCertificate};

impl InterpModel {
    /// Collect every model/string atom and integer atom moved by `self.group`
    /// plus `extra_keys` / `extra_ints`, so partial fixed-schema record
    /// erasure and `PhaseField` dead-field sentinels never pick an atom moved
    /// by symmetry.
    fn moved_sym_keys_and_ints(&self, extra_keys: &BTreeSet<Arc<str>>, extra_ints: &BTreeSet<i32>) -> (BTreeSet<Arc<str>>, BTreeSet<i32>) {
        let mut avoid_keys = extra_keys.clone();
        let mut avoid_ints = extra_ints.clone();
        let mut record = |atom: &SymAtom| match atom {
            SymAtom::Model(s) | SymAtom::Str(s) => {
                avoid_keys.insert(Arc::from(s.as_str()));
            }
            SymAtom::Int(n) => {
                avoid_ints.insert(*n);
            }
        };
        if let Some(factors) = self.symmetry_factors() {
            for factor in factors {
                for atom in factor {
                    record(atom);
                }
            }
        } else {
            for map in self.symmetry_maps() {
                for atom in map.keys() {
                    record(atom);
                }
            }
        }
        (avoid_keys, avoid_ints)
    }

    /// Install a certified sequential (`DerivedState -> Erasure -> PhaseField`)
    /// or single-stage projection over a model with an active user-declared
    /// `.cfg` `SYMMETRY` (`!self.group.is_empty()`).
    ///
    /// Installs `view_projection = true` so fingerprinting canonicalizes
    /// `orbit_G(VIEW(s))`. Downstream `apply_reductions` upgrades the
    /// certificate via `apply_augmented` (`GeneratedSequentialSymmetry`,
    /// `GeneratedFieldSymmetry`, `GeneratedErasedEquivSymmetry`); if no
    /// composed symmetry certificate covers a non-`Erasure` projection,
    /// `apply_reductions` falls back safely to `Erasure`-only or unprojected
    /// declared symmetry.
    pub(crate) fn project_with_declared_symmetry(
        &mut self,
        sym_keys: &BTreeSet<Arc<str>>,
        sym_ints: &BTreeSet<i32>,
        mode: ProjectionMode,
    ) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if self.compatibility
            || self.has_non_identity_view()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || tlx_value::limits::max_set_size() < tlx_value::limits::DEFAULT_MAX_SET_SIZE
            || !self.cfg_constants_allow_certification()
        {
            return None;
        }
        let full = mode == ProjectionMode::FullOptimize;
        if !self.live.is_empty() {
            let (rule, fields) = self.project_temporal_message_count(full)?;
            self.install_view_projection();
            return Some((rule, fields));
        }
        let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, cfg) else {
            return None;
        };
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let (avoid_keys, avoid_ints) = self.moved_sym_keys_and_ints(sym_keys, sym_ints);
        let seq_pick = tlx_sema::optimize::sequential_projection_with_spec_avoiding_keys(
            &self.ip.prog,
            cfg,
            &self.init,
            &next,
            spec,
            &avoid_keys,
            &avoid_ints,
        )
        .and_then(|res| self.gate_sequential_projection(res, &next, spec, &avoid_keys, full))
        .map(|(mut rule, mut projection)| {
            if rule == "derived-state-projection" {
                if let Some(fp) = self.prefer_merging_phase_field_over_derived(&next, spec, &avoid_keys, &avoid_ints, full) {
                    rule = "phase-field-projection";
                    projection = fp;
                }
            }
            (rule, projection)
        });
        let (rule, projection) = match seq_pick {
            Some(pair) => pair,
            None => {
                let mc = tlx_sema::optimize::message_count_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)?;
                if (!full || spec.has_action_checks()) && !self.projection_merges(&mc) {
                    return None;
                }
                ("message-count-projection", mc)
            }
        };
        let fields = projection.fields;
        self.set_single_reduction_stage(AppliedReductionStage::new(rule, fields.clone(), None, projection.certificate));
        self.mathematical_counter_arithmetic = false;
        self.ordered_projection = None;
        self.msg_count_layout = projection.msg_count_layout.map(Into::into);
        self.view = Some(projection.view);
        self.state_projection = true;
        self.install_view_projection();
        Some((rule, fields))
    }

    /// Install certified `unobserved-state-projection` alone over an active
    /// declared `.cfg` `SYMMETRY` (used as fallback when a richer composed
    /// projection has no connected symmetry certificate over the declared group).
    pub(crate) fn project_unobserved_with_declared_symmetry(
        &mut self,
        sym_keys: &BTreeSet<Arc<str>>,
    ) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if self.compatibility
            || !self.live.is_empty()
            || self.has_non_identity_view()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || tlx_value::limits::max_set_size() < tlx_value::limits::DEFAULT_MAX_SET_SIZE
            || !self.cfg_constants_allow_certification()
        {
            return None;
        }
        let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, cfg) else {
            return None;
        };
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let (avoid_keys, _) = self.moved_sym_keys_and_ints(sym_keys, &BTreeSet::new());
        let projection =
            tlx_sema::optimize::unobserved_projection_with_spec_avoiding(&self.ip.prog, cfg, &self.init, &next, spec, &avoid_keys)?;
        let fields = projection.fields;
        self.set_single_reduction_stage(AppliedReductionStage::new(
            "unobserved-state-projection",
            fields.clone(),
            None,
            projection.certificate,
        ));
        self.mathematical_counter_arithmetic = false;
        self.ordered_projection = None;
        self.msg_count_layout = projection.msg_count_layout.map(Into::into);
        self.view = Some(projection.view);
        self.state_projection = true;
        self.install_view_projection();
        Some(("unobserved-state-projection", fields))
    }

    /// Certify `combined` (declared `.cfg` `SYMMETRY` factors plus optional
    /// disjoint automatic factors) composed with an already-installed state
    /// projection `VIEW` via `ErasedEquiv`, `FieldSym`, `ThresholdSym`,
    /// `GeneratedMessageCountSymmetry`, `GeneratedMessageCountTemporalSymmetry`,
    /// or `GeneratedSequentialSymmetry`.
    #[allow(clippy::type_complexity)]
    pub(super) fn augmented_erasure_symmetry_certificate_with_view_layout(
        &self,
        combined: &[tlx_sema::optimize::SymGroup],
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>, Option<tlx_value::ScalarsetLayout>)> {
        if !self.state_projection || !self.has_symmetry() {
            return None;
        }
        let declared: Vec<tlx_sema::optimize::SymGroup> =
            self.symmetry_factors()?.into_iter().map(super::super::autosym::sym_group_from_atoms).collect::<Option<_>>()?;
        if !declared.iter().all(|factor| combined.contains(factor)) {
            return None;
        }
        if !self.live.is_empty() {
            if self.projection_cert_kind() != Some(super::ProofCertKind::MessageCountTemporal) {
                return None;
            }
            let reified = self.live.reify_temporal(&self.ip)?;
            let mut fair_buf = Vec::new();
            let temporal = reified.as_temporal_spec(&mut fair_buf);
            let c = self.with_sym_cert_inputs(true, |next, spec, oracle| {
                tlx_sema::optimize::temporal_symmetry_msg_count_projection_certificate_with_typed_groups_and_layout_with_oracle(
                    &self.ip.prog,
                    &self.ip.cfg,
                    &self.init,
                    next,
                    spec,
                    temporal,
                    combined,
                    self.view.as_ref()?,
                    Some(oracle),
                )
            })?;
            return Some((
                SymmetryCertificate::new(c.kind, c.certificate),
                convert_var_layouts(c.var_layouts),
                convert_view_layout(c.view_layout),
            ));
        }
        let c = self.with_sym_cert_inputs(true, |next, spec, oracle| {
            tlx_sema::optimize::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
                &self.ip.prog,
                &self.ip.cfg,
                &self.init,
                next,
                spec,
                combined,
                self.view.as_ref()?,
                Some(oracle),
            )
        })?;
        Some((SymmetryCertificate::new(c.kind, c.certificate), convert_var_layouts(c.var_layouts), convert_view_layout(c.view_layout)))
    }
}

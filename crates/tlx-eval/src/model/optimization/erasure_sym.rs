//! Composition of certified state projections (`DerivedState`, `Erasure`,
//! `PhaseField`, and sequential compositions) with declared `.cfg` `SYMMETRY`.
//!
//! Keeps `optimization.rs` within `CODE-02` size bounds while centralizing the
//! declared-symmetry projection gate and composed symmetry certification hook.

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_value::SymAtom;

use super::symmetry_cert::convert_sym_layouts;
use super::{behavior, Behavior, InterpModel, ProjectionMode, SymmetryCertificate};
use crate::model::SymLayoutSpec;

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
        let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, cfg) else {
            return None;
        };
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let full = mode == ProjectionMode::FullOptimize;
        if !self.live.is_empty() {
            let reified = self.live.reify_temporal(&self.ip)?;
            let mut fair_buf = Vec::new();
            let temporal = reified.as_temporal_spec(&mut fair_buf);
            let projection =
                tlx_sema::optimize::message_count_temporal_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec, temporal)?;
            let needs_merge_witness = !full || spec.has_action_checks();
            if needs_merge_witness && !self.projection_merges(&projection) {
                return None;
            }
            let fields = self.install_automatic_projection("message-count-projection", projection, true);
            return Some(("message-count-projection", fields));
        }
        let (avoid_keys, avoid_ints) = self.moved_sym_keys_and_ints(sym_keys, sym_ints);
        let mut standalone_derived: Option<tlx_sema::optimize::FieldProjection> = None;
        if let Some(res) = tlx_sema::optimize::sequential_projection_with_spec_avoiding_keys(
            &self.ip.prog,
            cfg,
            &self.init,
            &next,
            spec,
            &avoid_keys,
            &avoid_ints,
        ) {
            if let Some((rule, projection)) = self.gate_sequential_projection(res, &next, spec, &avoid_keys, full) {
                if rule == "derived-state-projection" {
                    if let Some(fp) = self.prefer_merging_phase_field_over_derived(&next, spec, &avoid_keys, &avoid_ints, full) {
                        let fields = self.install_automatic_projection("phase-field-projection", fp, true);
                        return Some(("phase-field-projection", fields));
                    }
                    standalone_derived = Some(projection);
                } else {
                    let fields = self.install_automatic_projection(rule, projection, true);
                    return Some((rule, fields));
                }
            }
        }
        if let Some(projection) = tlx_sema::optimize::message_count_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec) {
            let needs_merge_witness = !full || spec.has_action_checks();
            if !needs_merge_witness || self.projection_merges(&projection) {
                let fields = self.install_automatic_projection("message-count-projection", projection, true);
                return Some(("message-count-projection", fields));
            }
        }
        if let Some(res) = self.apply_confluence_avoiding_keys(&avoid_keys, true) {
            return Some(res);
        }
        if let Some(projection) = standalone_derived {
            let fields = self.install_automatic_projection("derived-state-projection", projection, true);
            return Some(("derived-state-projection", fields));
        }
        None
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
        let fields = self.install_automatic_projection("unobserved-state-projection", projection, true);
        Some(("unobserved-state-projection", fields))
    }

    /// Certify `combined` (declared `.cfg` `SYMMETRY` factors plus optional
    /// disjoint automatic factors) composed with an already-installed state
    /// projection `VIEW` via `ErasedEquiv`, `FieldSym`, `ThresholdSym`, or
    /// `GeneratedSequentialSymmetry`.
    pub(super) fn augmented_projected_symmetry_certificate_with_spec(
        &self,
        combined: &[tlx_sema::optimize::SymGroup],
    ) -> Option<(SymmetryCertificate, SymLayoutSpec)> {
        if !self.has_automatic_projection() || (!self.live.is_empty() && !self.has_temporal_state_projection()) || !self.has_symmetry() {
            return None;
        }
        let declared: Vec<tlx_sema::optimize::SymGroup> =
            self.symmetry_factors()?.into_iter().map(super::super::autosym::sym_group_from_atoms).collect::<Option<_>>()?;
        if !declared.iter().all(|factor| combined.iter().any(|g| g.kind == factor.kind && g.keys == factor.keys)) {
            return None;
        }
        let c = self.with_sym_cert_inputs(true, |next, spec, oracle| {
            if !self.live.is_empty() {
                let reified = self.live.reify_temporal(&self.ip)?;
                let mut fair_buf = Vec::new();
                let temporal = reified.as_temporal_spec(&mut fair_buf);
                return tlx_sema::optimize::temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
                    &self.ip.prog,
                    &self.ip.cfg,
                    &self.init,
                    next,
                    spec,
                    temporal,
                    combined,
                    self.view.as_ref()?,
                    Some(oracle),
                );
            }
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
        let layouts = convert_sym_layouts(&c);
        Some((SymmetryCertificate::new(c.kind, c.certificate), layouts))
    }
}

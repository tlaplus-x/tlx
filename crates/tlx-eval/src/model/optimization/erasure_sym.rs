//! Composition of `unobserved-state-projection` with declared `.cfg` `SYMMETRY`.
//!
//! Keeps `optimization.rs` within `CODE-02` size bounds while centralizing the
//! declared-symmetry erasure projection gate and `ErasedEquivCertificate`
//! augmentation hook.

use std::collections::BTreeSet;
use std::sync::Arc;

use tlx_sema::optimize::SymGroupKind;
use tlx_value::SymAtom;

use super::{behavior, Behavior, InterpModel, SymmetryCertificate};

impl InterpModel {
    /// Collect every string atom moved by `self.group` plus `extra_keys`, so
    /// partial fixed-schema record erasure never projects a record whose field
    /// names could be permuted by symmetry.
    fn moved_str_keys(&self, extra_keys: &BTreeSet<Arc<str>>) -> BTreeSet<Arc<str>> {
        let mut avoid = extra_keys.clone();
        if let Some(factors) = self.symmetry_factors() {
            for factor in factors {
                for atom in factor {
                    if let SymAtom::Str(s) = atom {
                        avoid.insert(Arc::from(s.as_str()));
                    }
                }
            }
        } else {
            for map in self.symmetry_maps() {
                for atom in map.keys() {
                    if let SymAtom::Str(s) = atom {
                        avoid.insert(Arc::from(s.as_str()));
                    }
                }
            }
        }
        avoid
    }

    /// Install certified `unobserved-state-projection` over a model with a
    /// user-declared `.cfg` `SYMMETRY` (`!self.group.is_empty()` or
    /// `cfg.symmetry.is_some()`).
    ///
    /// Keeps the certificate kind as `ProofCertKind::Erasure` (where
    /// `covers_symmetry()` is `false`) so `needs_representative_order()`
    /// stays `true` unless a subsequent symmetry certifier upgrades the
    /// certificate to a full composed symmetry certificate (`GeneratedErasedSymmetry`
    /// or `GeneratedErasedEquivSymmetry`). Installs `view_projection = true` so
    /// fingerprinting canonicalizes `orbit_G(VIEW(s))`.
    pub(super) fn project_unobserved_with_declared_symmetry(
        &mut self,
        sym_keys: &BTreeSet<Arc<str>>,
    ) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if !self.live.is_empty()
            || self.has_view()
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
        let avoid_str_keys = self.moved_str_keys(sym_keys);
        let projection =
            tlx_sema::optimize::unobserved_projection_with_spec_avoiding(&self.ip.prog, cfg, &self.init, &next, spec, &avoid_str_keys)?;
        let certificate = projection.certificate?;
        let cert_kind = projection.cert_kind?;
        self.projection_certificate = Some((cert_kind, certificate.into()));
        self.mathematical_counter_arithmetic = false;
        self.ordered_projection = None;
        self.view = Some(projection.view);
        self.state_projection = true;
        self.install_view_projection();
        Some(("unobserved-state-projection", projection.fields))
    }

    /// Certify `combined` (declared `.cfg` `SYMMETRY` factors plus optional
    /// disjoint automatic factors) composed with an already-installed
    /// `unobserved-state-projection` `VIEW` via `ErasedKeyedCertificate` /
    /// `ErasedEquivCertificate`.
    pub(super) fn augmented_erasure_symmetry_certificate(&self, combined: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        if !self.state_projection || !self.live.is_empty() || self.ip.cfg.symmetry.is_none() {
            return None;
        }
        if combined.iter().any(|g| g.kind == SymGroupKind::Int) {
            return None;
        }
        let declared: Vec<tlx_sema::optimize::SymGroup> =
            self.symmetry_factors()?.into_iter().map(super::super::autosym::sym_group_from_atoms).collect::<Option<_>>()?;
        if !declared.iter().all(|factor| combined.contains(factor)) {
            return None;
        }
        let next = self.symmetry_cert_next_with(true)?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let cert = tlx_sema::optimize::symmetry_projection_certificate_with_typed_groups(
            &self.ip.prog,
            &self.ip.cfg,
            &self.init,
            &next,
            spec,
            combined,
            self.view.as_ref()?,
        )?;
        Some(cert)
    }
}

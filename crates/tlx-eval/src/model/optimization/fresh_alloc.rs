//! Fresh-slot allocator `CHOOSE` orbit-symmetry and reconstructible-`VIEW`
//! certification entry points on [`InterpModel`].

use tlx_sema::hir::VarId;

use super::const_oracle::InterpConstOracle;
use super::{InterpModel, ProofCertKind, SymmetryCertificate};

impl InterpModel {
    /// Certify a disjoint product of full key permutation groups via
    /// `FreshAllocSymCertificate` (supporting both full-state and omitting
    /// tuple-`VIEW` quotients). Does not install the group.
    pub(crate) fn fresh_alloc_symmetry_certificate(&self, groups: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        if !self.live.is_empty() || self.state_projection || self.tau_action_count > 0 {
            return None;
        }
        let retained_vars: Option<Vec<VarId>> =
            if self.has_view() && !self.view_retains_all() { Some(self.tuple_view_vars()?) } else { None };
        let next = self.symmetry_cert_next()?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        let lean = tlx_sema::optimize::fresh_alloc_symmetry_certificate_with_spec(
            &self.ip.prog,
            &self.ip.cfg,
            &self.init,
            &next,
            spec,
            groups,
            retained_vars.as_deref(),
            Some(&oracle),
        )?;
        Some(SymmetryCertificate::new(ProofCertKind::FreshAllocSymmetry, lean))
    }

    /// Certify a constant-stabilizing subgroup `G <= prod_i Sym(S_i)` containing
    /// full `Permutations(K)` on the allocator sort `K` via
    /// `FreshAllocSymCertificate` (supporting both full-state and omitting
    /// tuple-`VIEW` quotients). Does not install the subgroup.
    pub(super) fn fresh_alloc_subgroup_symmetry_certificate(
        &self,
        subgroup: &tlx_sema::optimize::SymSubgroup,
    ) -> Option<SymmetryCertificate> {
        if !self.live.is_empty() || self.state_projection || self.tau_action_count > 0 {
            return None;
        }
        let retained_vars: Option<Vec<VarId>> =
            if self.has_view() && !self.view_retains_all() { Some(self.tuple_view_vars()?) } else { None };
        let next = self.symmetry_cert_next()?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        let lean = tlx_sema::optimize::fresh_alloc_subgroup_symmetry_certificate_with_spec(
            &self.ip.prog,
            &self.ip.cfg,
            &self.init,
            &next,
            spec,
            subgroup,
            retained_vars.as_deref(),
            Some(&oracle),
        )?;
        Some(SymmetryCertificate::new(ProofCertKind::FreshAllocSymmetry, lean))
    }
}

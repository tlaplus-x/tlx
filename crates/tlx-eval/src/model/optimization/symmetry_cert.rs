//! Full-product, constant-stabilizing subgroup, fresh-slot allocator,
//! choice-irrelevant, and temporal symmetry certificate dispatchers on
//! [`InterpModel`].

use tlx_sema::hir::{Expr, VarId};

use super::const_oracle::InterpConstOracle;
use super::{ProofCertKind, SymmetryCertificate, ViewKind};
use crate::model::{behavior, Behavior, InterpModel};

/// Convert a `tlx-sema` per-variable scalarset layout into a runtime
/// `tlx-value` layout (interning field symbols and collapsing `IntKey`-free
/// subtrees to `Plain`).
pub(super) fn convert_scalarset_layout(layout: &tlx_sema::optimize::ScalarsetLayout) -> tlx_value::ScalarsetLayout {
    use tlx_sema::optimize::ScalarsetLayout as S;
    use tlx_value::ScalarsetLayout as V;
    match layout {
        S::Plain => V::Plain,
        S::IntKey(_) => V::IntKey,
        S::Set(e) => V::Set(Box::new(convert_scalarset_layout(e))),
        S::Seq(e) => V::Seq(Box::new(convert_scalarset_layout(e))),
        S::Tuple(es) => V::Tuple(es.iter().map(convert_scalarset_layout).collect()),
        S::Record(fs) => V::Record(fs.iter().map(|(k, v)| (tlx_value::Sym::new(k), convert_scalarset_layout(v))).collect()),
        S::Func { dom, range } => {
            V::Func { dom: Box::new(convert_scalarset_layout(dom)), range: Box::new(convert_scalarset_layout(range)) }
        }
        S::Union(arms) => V::Union(arms.iter().map(convert_scalarset_layout).collect()),
    }
    .normalize()
}

/// Convert `Option<Vec<tlx_sema::optimize::ScalarsetLayout>>` to runtime layouts.
pub(super) fn convert_var_layouts(layouts: Option<Vec<tlx_sema::optimize::ScalarsetLayout>>) -> Option<Vec<tlx_value::ScalarsetLayout>> {
    layouts.map(|ls| ls.iter().map(convert_scalarset_layout).collect())
}

/// Convert `Option<tlx_sema::optimize::ScalarsetLayout>` for a certified `VIEW` to a runtime layout.
pub(super) fn convert_view_layout(layout: Option<tlx_sema::optimize::ScalarsetLayout>) -> Option<tlx_value::ScalarsetLayout> {
    layout.as_ref().map(convert_scalarset_layout)
}

fn convert_scalarset_layout_to_sema(layout: &tlx_value::ScalarsetLayout) -> tlx_sema::optimize::ScalarsetLayout {
    use tlx_sema::optimize::ScalarsetLayout as S;
    use tlx_value::ScalarsetLayout as V;
    match layout {
        V::Plain => S::Plain,
        V::IntKey => S::IntKey(0),
        V::Set(e) => S::Set(Box::new(convert_scalarset_layout_to_sema(e))),
        V::Seq(e) => S::Seq(Box::new(convert_scalarset_layout_to_sema(e))),
        V::Tuple(es) => S::Tuple(es.iter().map(convert_scalarset_layout_to_sema).collect()),
        V::Record(fs) => {
            S::Record(fs.iter().map(|(k, v)| (std::sync::Arc::from(k.as_str()), convert_scalarset_layout_to_sema(v))).collect())
        }
        V::Func { dom, range } => {
            S::Func { dom: Box::new(convert_scalarset_layout_to_sema(dom)), range: Box::new(convert_scalarset_layout_to_sema(range)) }
        }
        V::Union(arms) => S::Union(arms.iter().map(convert_scalarset_layout_to_sema).collect()),
    }
    .normalize()
}

/// Convert runtime `Option<&[tlx_value::ScalarsetLayout]>` back to `tlx-sema` layouts.
pub(super) fn convert_var_layouts_to_sema(
    layouts: Option<&[tlx_value::ScalarsetLayout]>,
) -> Option<Vec<tlx_sema::optimize::ScalarsetLayout>> {
    layouts.map(|ls| ls.iter().map(convert_scalarset_layout_to_sema).collect())
}

impl InterpModel {
    /// The next-state relation a symmetry certificate covers. `declared`
    /// permits a group installed from the cfg's `SYMMETRY` declaration: the
    /// caller certifies the combined product that includes the declared one
    /// (`augmented_symmetry_certificate`).
    fn symmetry_cert_next_with(&self, declared: bool) -> Option<Expr> {
        let cfg = &self.ip.cfg;
        let temporal_msg_count_proj = self.state_projection && self.projection_cert_kind() == Some(ProofCertKind::MessageCountTemporal);
        if (!self.live.is_empty()
            && ((self.state_projection && !temporal_msg_count_proj) || (!self.state_projection && self.has_non_identity_view())))
            || (!self.state_projection && matches!(self.classify_view(), ViewKind::Custom))
            || self.ordered_projection.is_some()
            || (self.tau_action_count > 0 && (declared || !self.confluence_symmetry_eligible()))
            || (!declared && !self.group.is_empty())
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || !self.cfg_constants_allow_symmetry()
        {
            return None;
        }
        let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, cfg) else { return None };
        Some(next)
    }

    /// Certify a disjoint product of full key permutation groups. This does not install it.
    pub fn symmetry_certificate(&self, groups: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        self.symmetry_certificate_with_layout(groups).map(|(cert, _)| cert)
    }

    /// Certify a disjoint product of full key permutation groups, returning the
    /// connected Lean certificate (with its exhaustive [`ProofCertKind`]) and
    /// optional per-variable `ScalarsetLayout`s (present whenever any group has
    /// `SymGroupKind::Int`).
    pub fn symmetry_certificate_with_layout(
        &self,
        groups: &[tlx_sema::optimize::SymGroup],
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>)> {
        self.symmetry_certificate_with_layout_opts(groups, true)
    }

    fn certify_full_symmetry_groups(
        &self,
        next: &Expr,
        spec: tlx_sema::optimize::CheckSpec<'_>,
        groups: &[tlx_sema::optimize::SymGroup],
        oracle: &dyn tlx_sema::optimize::ConstOracle,
    ) -> Option<tlx_sema::optimize::CertifiedSymmetry> {
        let cfg = &self.ip.cfg;
        tlx_sema::optimize::symmetry_certificate_with_typed_groups_and_layout_with_oracle(
            &self.ip.prog,
            cfg,
            &self.init,
            next,
            spec,
            groups,
            Some(oracle),
        )
        .or_else(|| {
            tlx_sema::optimize::partial_equiv_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                &self.ip.prog,
                cfg,
                &self.init,
                next,
                spec,
                groups,
                Some(oracle),
            )
        })
    }

    /// Build the shared symmetry-certification inputs (`next`, `CheckSpec`,
    /// `InterpConstOracle`) once and invoke `f` with them.
    pub(in crate::model) fn with_sym_cert_inputs<R>(
        &self,
        allow_declared_sym: bool,
        f: impl FnOnce(&Expr, tlx_sema::optimize::CheckSpec<'_>, &InterpConstOracle<'_>) -> Option<R>,
    ) -> Option<R> {
        let next = self.symmetry_cert_next_with(allow_declared_sym)?;
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        let oracle = InterpConstOracle::new(&self.ip);
        f(&next, spec, &oracle)
    }

    /// Build `FreshAllocSymCertificate` inputs (`retained_vars`, `next`, `spec`,
    /// `oracle`) shared by full-product and subgroup fresh-allocator certifiers.
    fn with_fresh_alloc_inputs<R>(
        &self,
        f: impl FnOnce(&Expr, tlx_sema::optimize::CheckSpec<'_>, Option<&[VarId]>, &InterpConstOracle<'_>) -> Option<R>,
    ) -> Option<R> {
        if !self.live.is_empty() || self.state_projection || self.tau_action_count > 0 {
            return None;
        }
        let retained_vars: Option<Vec<VarId>> = match self.classify_view() {
            ViewKind::None | ViewKind::IdentityTuple(_) => None,
            ViewKind::OmittingTuple(vars) => Some(vars),
            ViewKind::Custom => return None,
        };
        self.with_sym_cert_inputs(false, |next, spec, oracle| f(next, spec, retained_vars.as_deref(), oracle))
    }

    pub(crate) fn fresh_alloc_symmetry_certificate(&self, groups: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        let lean = self.with_fresh_alloc_inputs(|next, spec, retained, oracle| {
            tlx_sema::optimize::fresh_alloc_symmetry_certificate_with_spec(
                &self.ip.prog,
                &self.ip.cfg,
                &self.init,
                next,
                spec,
                groups,
                retained,
                Some(oracle),
            )
        })?;
        Some(SymmetryCertificate::new(ProofCertKind::FreshAllocSymmetry, lean))
    }

    fn fresh_alloc_subgroup_symmetry_certificate(&self, subgroup: &tlx_sema::optimize::SymSubgroup) -> Option<SymmetryCertificate> {
        let lean = self.with_fresh_alloc_inputs(|next, spec, retained, oracle| {
            tlx_sema::optimize::fresh_alloc_subgroup_symmetry_certificate_with_spec(
                &self.ip.prog,
                &self.ip.cfg,
                &self.init,
                next,
                spec,
                subgroup,
                retained,
                Some(oracle),
            )
        })?;
        Some(SymmetryCertificate::new(ProofCertKind::FreshAllocSymmetry, lean))
    }

    pub(in crate::model) fn symmetry_certificate_with_layout_opts(
        &self,
        groups: &[tlx_sema::optimize::SymGroup],
        allow_orbit: bool,
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>)> {
        self.symmetry_certificate_with_view_layout_opts(groups, allow_orbit).map(|(cert, var_layouts, _)| (cert, var_layouts))
    }

    #[allow(clippy::type_complexity)]
    pub(in crate::model) fn symmetry_certificate_with_view_layout_opts(
        &self,
        groups: &[tlx_sema::optimize::SymGroup],
        allow_orbit: bool,
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>, Option<tlx_value::ScalarsetLayout>)> {
        let has_int = groups.iter().any(|g| g.kind == tlx_sema::optimize::SymGroupKind::Int);
        self.with_sym_cert_inputs(false, |next, spec, oracle| {
            if self.tau_action_count > 0 {
                if has_int {
                    return None;
                }
                return self.confluence_symmetry_certificate(next, groups).map(|cert| (cert, None, None));
            }
            let cfg = &self.ip.cfg;
            if !self.live.is_empty() {
                let reified = self.live.reify_temporal(&self.ip)?;
                let mut fair_buf = Vec::new();
                let temporal = reified.as_temporal_spec(&mut fair_buf);
                if self.state_projection {
                    let certified =
                        tlx_sema::optimize::temporal_symmetry_msg_count_projection_certificate_with_typed_groups_and_layout_with_oracle(
                            &self.ip.prog,
                            cfg,
                            &self.init,
                            next,
                            spec,
                            temporal,
                            groups,
                            self.view.as_ref()?,
                            Some(oracle),
                        )?;
                    return Some((
                        SymmetryCertificate::new(certified.kind, certified.certificate),
                        convert_var_layouts(certified.var_layouts),
                        convert_view_layout(certified.view_layout),
                    ));
                }
                let certified = tlx_sema::optimize::temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                    &self.ip.prog,
                    cfg,
                    &self.init,
                    next,
                    spec,
                    temporal,
                    groups,
                    Some(oracle),
                )
                .or_else(|| {
                    tlx_sema::optimize::partial_temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                        &self.ip.prog,
                        cfg,
                        &self.init,
                        next,
                        spec,
                        temporal,
                        groups,
                        Some(oracle),
                    )
                })?;
                return Some((
                    SymmetryCertificate::new(certified.kind, certified.certificate),
                    convert_var_layouts(certified.var_layouts),
                    convert_view_layout(certified.view_layout),
                ));
            }
            if self.state_projection {
                let certified = tlx_sema::optimize::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
                    &self.ip.prog,
                    cfg,
                    &self.init,
                    next,
                    spec,
                    groups,
                    self.view.as_ref()?,
                    Some(oracle),
                )?;
                return Some((
                    SymmetryCertificate::new(certified.kind, certified.certificate),
                    convert_var_layouts(certified.var_layouts),
                    convert_view_layout(certified.view_layout),
                ));
            }
            match self.classify_view() {
                ViewKind::OmittingTuple(retained) => {
                    if has_int {
                        return None;
                    }
                    let span = self.view.as_ref()?.span;
                    if let Some(cert) = tlx_sema::optimize::symmetry_view_certificate_with_typed_groups(
                        &self.ip.prog,
                        cfg,
                        &self.init,
                        next,
                        spec,
                        groups,
                        &retained,
                        span,
                    ) {
                        return Some((cert, None, None));
                    }
                    allow_orbit.then(|| self.fresh_alloc_symmetry_certificate(groups).map(|c| (c, None, None))).flatten()
                }
                ViewKind::None | ViewKind::IdentityTuple(_) | ViewKind::Custom => {
                    if let Some(certified) = self.certify_full_symmetry_groups(next, spec, groups, oracle) {
                        return Some((
                            SymmetryCertificate::new(certified.kind, certified.certificate),
                            convert_var_layouts(certified.var_layouts),
                            convert_view_layout(certified.view_layout),
                        ));
                    }
                    allow_orbit.then(|| self.fresh_alloc_symmetry_certificate(groups).map(|c| (c, None, None))).flatten()
                }
            }
        })
    }

    /// Certify a constant-stabilizing permutation subgroup (`SubgroupSymCertificate.lean`,
    /// or `FreshAllocSymCertificate.lean` when fresh-slot allocator `CHOOSE` / omitting
    /// reconstructible tuple `VIEW` is present), also returning certified per-variable
    /// `ScalarsetLayout`s whenever any sort has `SymGroupKind::Int`. Does not install.
    #[doc(hidden)]
    pub fn subgroup_symmetry_certificate_with_layout(
        &self,
        subgroup: &tlx_sema::optimize::SymSubgroup,
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>)> {
        self.subgroup_symmetry_certificate_with_layout_opts(subgroup, true)
    }

    pub(in crate::model) fn subgroup_symmetry_certificate_with_layout_opts(
        &self,
        subgroup: &tlx_sema::optimize::SymSubgroup,
        allow_orbit: bool,
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>)> {
        if self.state_projection {
            return None;
        }
        if self.has_non_identity_view() {
            return if allow_orbit { self.fresh_alloc_subgroup_symmetry_certificate(subgroup).map(|c| (c, None)) } else { None };
        }
        self.with_sym_cert_inputs(false, |next, spec, oracle| {
            if self.tau_action_count > 0 {
                return self.confluence_subgroup_symmetry_certificate(next, subgroup).map(|cert| (cert, None));
            }
            let cfg = &self.ip.cfg;
            if !self.live.is_empty() {
                let reified = self.live.reify_temporal(&self.ip)?;
                let mut fair_buf = Vec::new();
                let temporal = reified.as_temporal_spec(&mut fair_buf);
                let c = tlx_sema::optimize::temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
                    &self.ip.prog,
                    cfg,
                    &self.init,
                    next,
                    spec,
                    temporal,
                    subgroup,
                    Some(oracle),
                )
                .or_else(|| {
                    tlx_sema::optimize::partial_temporal_subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
                        &self.ip.prog,
                        cfg,
                        &self.init,
                        next,
                        spec,
                        temporal,
                        subgroup,
                        Some(oracle),
                    )
                })?;
                return Some((SymmetryCertificate::new(c.kind, c.certificate), convert_var_layouts(c.var_layouts)));
            }
            if let Some(c) = tlx_sema::optimize::subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
                &self.ip.prog,
                cfg,
                &self.init,
                next,
                spec,
                subgroup,
                Some(oracle),
            ) {
                return Some((SymmetryCertificate::new(c.kind, c.certificate), convert_var_layouts(c.var_layouts)));
            }
            if allow_orbit {
                self.fresh_alloc_subgroup_symmetry_certificate(subgroup).map(|c| (c, None))
            } else {
                None
            }
        })
    }

    /// Certify `combined` — the declared `.cfg` `SYMMETRY` factors plus extra
    /// disjoint full symmetric groups — as one connected product. Fails closed
    /// unless the declared group factors into full symmetric groups and every
    /// one of those factors appears verbatim in `combined`, so the certificate
    /// covers the group actually installed. This does not install it.
    pub fn augmented_symmetry_certificate(&self, combined: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        self.augmented_symmetry_certificate_with_layout(combined).map(|(cert, _)| cert)
    }

    pub fn augmented_symmetry_certificate_with_layout(
        &self,
        combined: &[tlx_sema::optimize::SymGroup],
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>)> {
        self.augmented_symmetry_certificate_with_view_layout(combined).map(|(cert, var_layouts, _)| (cert, var_layouts))
    }

    #[allow(clippy::type_complexity)]
    pub(in crate::model) fn augmented_symmetry_certificate_with_view_layout(
        &self,
        combined: &[tlx_sema::optimize::SymGroup],
    ) -> Option<(SymmetryCertificate, Option<Vec<tlx_value::ScalarsetLayout>>, Option<tlx_value::ScalarsetLayout>)> {
        if self.state_projection {
            return self.augmented_erasure_symmetry_certificate_with_view_layout(combined);
        }
        if self.has_non_identity_view() || self.ip.cfg.symmetry.is_none() {
            return None;
        }
        let declared: Vec<tlx_sema::optimize::SymGroup> =
            self.symmetry_factors()?.into_iter().map(crate::model::autosym::sym_group_from_atoms).collect::<Option<_>>()?;
        if !declared.iter().all(|factor| combined.contains(factor)) {
            return None;
        }
        self.with_sym_cert_inputs(true, |next, spec, oracle| {
            if !self.live.is_empty() {
                let reified = self.live.reify_temporal(&self.ip)?;
                let mut fair_buf = Vec::new();
                let temporal = reified.as_temporal_spec(&mut fair_buf);
                let c = tlx_sema::optimize::temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                    &self.ip.prog,
                    &self.ip.cfg,
                    &self.init,
                    next,
                    spec,
                    temporal,
                    combined,
                    Some(oracle),
                )
                .or_else(|| {
                    tlx_sema::optimize::partial_temporal_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                        &self.ip.prog,
                        &self.ip.cfg,
                        &self.init,
                        next,
                        spec,
                        temporal,
                        combined,
                        Some(oracle),
                    )
                })?;
                return Some((
                    SymmetryCertificate::new(c.kind, c.certificate),
                    convert_var_layouts(c.var_layouts),
                    convert_view_layout(c.view_layout),
                ));
            }
            let c = self.certify_full_symmetry_groups(next, spec, combined, oracle)?;
            Some((SymmetryCertificate::new(c.kind, c.certificate), convert_var_layouts(c.var_layouts), convert_view_layout(c.view_layout)))
        })
    }

    /// Certify a disjoint product of full key permutation groups via the
    /// choice-symmetry certificate (`ChooseSymCertificate`), which proves
    /// `Init` equivariance as well as `CHOOSE` invariance. This does not install it.
    pub fn choose_symmetry_certificate(&self, groups: &[tlx_sema::optimize::SymGroup]) -> Option<SymmetryCertificate> {
        self.choose_symmetry_certificate_opts(groups, true)
    }

    pub(in crate::model) fn choose_symmetry_certificate_opts(
        &self,
        groups: &[tlx_sema::optimize::SymGroup],
        allow_orbit: bool,
    ) -> Option<SymmetryCertificate> {
        if !self.live.is_empty() || self.state_projection || self.tau_action_count > 0 {
            return None;
        }
        if !self.has_non_identity_view() {
            if let Some(cert) = self.with_sym_cert_inputs(false, |next, spec, _| {
                tlx_sema::optimize::choose_symmetry_certificate_with_typed_groups(
                    &self.ip.prog,
                    &self.ip.cfg,
                    &self.init,
                    next,
                    spec,
                    groups,
                )
            }) {
                return Some(cert);
            }
        }
        if allow_orbit {
            self.fresh_alloc_symmetry_certificate(groups)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FpMode, Interp};
    use tlx_sema::Program;
    use tlx_value::Value;

    const AGE: &str = r#"---- MODULE Age ----
EXTENDS Naturals, Sequences
VARIABLE clock, records, h
Empty == [status |-> "empty", payload |-> ""]
Init == /\ clock = 0 /\ records = [k \in {1} |-> Empty] /\ h = <<>>
Tick == /\ clock' = clock + 1 /\ UNCHANGED <<records, h>>
Put == /\ records' = [records EXCEPT ![1] = [created |-> clock, payload |-> "x"]]
       /\ h' = Append(h, "put") /\ UNCHANGED clock
Drop == /\ records[1] # Empty /\ records[1].created + 2 <= clock
        /\ records' = [records EXCEPT ![1] = Empty]
        /\ h' = Append(h, "drop") /\ UNCHANGED clock
Next == Tick \/ Put \/ Drop
Inv == /\ clock \in Nat /\ records \in [{1} -> [created: Nat, payload: {"x"}] \cup {Empty}]
       /\ h \in Seq({"put", "drop"})
====
"#;

    const DECLARED: &str = r#"---- MODULE Declared ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS TxId, Key
VARIABLES tx, key
Init == tx = [t \in TxId |-> 0] /\ key = [k \in Key |-> 0]
Next == \/ \E t \in TxId : tx[t] < 1 /\ tx' = [tx EXCEPT ![t] = 1] /\ UNCHANGED key
        \/ \E k \in Key : key[k] < 1 /\ key' = [key EXCEPT ![k] = 1] /\ UNCHANGED tx
Inv == \A t \in TxId : tx[t] <= 1 /\ \A k \in Key : key[k] <= 1
Syn == Permutations(TxId)
====
"#;

    const NESTED_VIEW: &str = r#"---- MODULE NestedView ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT Proc
VARIABLES pc, phase, ghost
serverVars == <<pc>>
logVars == <<phase>>
ghostVars == <<ghost>>
Init == pc = [p \in Proc |-> 0] /\ phase = FALSE /\ ghost = FALSE
Next == UNCHANGED <<pc, phase, ghost>>
Inv == TRUE
View == <<logVars, serverVars>>
====
"#;

    fn nested_view_model(cfg: &str) -> InterpModel {
        let dir = tlx_testkit::TempDir::with_spec("nested-view", NESTED_VIEW, cfg);
        let program = Program::load(&dir.join("NestedView.tla"), &[]).unwrap();
        let ip = Interp::new(program, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        InterpModel::new(ip).unwrap()
    }

    #[test]
    fn an_augmented_certificate_must_cover_the_declared_factors() {
        let cfg =
            "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2}\nSYMMETRY Syn\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("declared-augment", DECLARED, cfg);
        let p = Program::load(&dir.join("Declared.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let m = InterpModel::new(ip).unwrap();
        let declared: Vec<tlx_sema::optimize::SymGroup> = m
            .symmetry_factors()
            .expect("the declared group factors")
            .into_iter()
            .filter_map(crate::model::autosym::sym_group_from_atoms)
            .collect();
        assert_eq!(declared.len(), 1);
        assert_eq!(declared[0].keys.len(), 2);
        let mut combined = declared.clone();
        combined.push(tlx_sema::optimize::SymGroup::model(vec!["k1".to_owned(), "k2".to_owned()]));
        assert!(m.augmented_symmetry_certificate(&combined).is_some());
        // The certificate must cover every declared factor: dropping one is refused.
        assert!(m.augmented_symmetry_certificate(&combined[1..]).is_none());
        // Without a declared SYMMETRY the certificate is refused outright.
        let plain = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS TxId = {t1, t2} Key = {k1, k2}\n";
        let p = Program::load(&dir.join("Declared.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(plain).unwrap()).unwrap();
        assert!(InterpModel::new(ip).unwrap().augmented_symmetry_certificate(&combined[1..]).is_none());
    }

    #[test]
    fn representative_order_reflects_certified_reductions_and_compatibility() {
        use tlx_runtime::Model;

        // 1. Plain model without VIEW or SYMMETRY never needs Order.
        let plain_cfg = "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("rep-order-decl", DECLARED, plain_cfg);
        let load = |cfg: &str| {
            let p = Program::load(&dir.join("Declared.tla"), &[]).unwrap();
            let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
            InterpModel::new(ip).unwrap()
        };
        let plain = load(plain_cfg);
        assert!(!plain.coarse_fingerprint());
        assert!(!plain.representative_order());

        // 2. Uncertified declared .cfg SYMMETRY retains Order.
        let sym_cfg =
            "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2}\nSYMMETRY Syn\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let mut decl_sym = load(sym_cfg);
        assert!(decl_sym.coarse_fingerprint());
        assert!(decl_sym.representative_order());

        // 3. Certified superset augmentation of declared .cfg SYMMETRY skips Order,
        //    unless compatibility mode (`-tlc`) is set.
        let mv = |s: &str| tlx_value::SymAtom::Model(tlx_value::Sym::new(s));
        let factors: Vec<Vec<tlx_value::SymAtom>> = vec![vec![mv("t1"), mv("t2")], vec![mv("k1"), mv("k2")]];
        let groups: Vec<tlx_sema::optimize::SymGroup> =
            factors.iter().map(|f| crate::model::autosym::sym_group_from_atoms(f).unwrap()).collect();
        let cert = decl_sym.augmented_symmetry_certificate(&groups).expect("certified superset");
        decl_sym.install_augmented_symmetry(factors, Vec::new(), cert).unwrap();
        assert!(decl_sym.coarse_fingerprint());
        assert!(!decl_sym.representative_order());
        decl_sym.compatibility = true;
        assert!(decl_sym.representative_order());

        // 4. Certified automatic symmetry skips Order; uncertified `apply_symmetry`
        //    (without a recorded certificate) retains Order.
        let mut auto_sym = load(plain_cfg);
        let sym_groups = vec![tlx_sema::optimize::SymGroup::model(vec!["t1".to_owned(), "t2".to_owned()])];
        let sym_cert = auto_sym.symmetry_certificate(&sym_groups).expect("certified autosym");
        let swap = std::collections::HashMap::from([
            (mv("t1"), Value::ModelValue(tlx_value::Sym::new("t2"))),
            (mv("t2"), Value::ModelValue(tlx_value::Sym::new("t1"))),
        ]);
        auto_sym.apply_symmetry(vec![swap.clone()]).unwrap();
        assert!(auto_sym.representative_order(), "apply_symmetry without certificate must stay conservative");
        auto_sym.record_symmetry_certificate(sym_cert);
        assert!(!auto_sym.representative_order());
        auto_sym.compatibility = true;
        assert!(auto_sym.representative_order());

        // 5. Certified -optimize projection skips Order; calling apply_symmetry
        //    clears the projection-only certificate until a composed cert is recorded.
        let age_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let age_dir = tlx_testkit::TempDir::with_spec("rep-order-age", AGE, age_cfg);
        let p = Program::load(&age_dir.join("Age.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(age_cfg).unwrap()).unwrap();
        let mut age = InterpModel::new(ip).unwrap();
        assert!(age.project_state().is_some());
        assert!(age.coarse_fingerprint());
        assert!(!age.representative_order());
        age.compatibility = true;
        assert!(age.representative_order());
        age.compatibility = false;
        age.apply_symmetry(vec![swap]).unwrap();
        assert!(age.representative_order(), "stale projection cert must be cleared by apply_symmetry");

        // 6. Declared omitting & bijective tuple VIEWs: uncertified retains Order;
        //    certified composition skips Order unless compatibility is set.
        let view_omit_cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nVIEW View\n";
        let mut omit_view = nested_view_model(view_omit_cfg);
        assert!(omit_view.representative_order());
        let p_swap = std::collections::HashMap::from([
            (mv("p1"), Value::ModelValue(tlx_value::Sym::new("p2"))),
            (mv("p2"), Value::ModelValue(tlx_value::Sym::new("p1"))),
        ]);
        let p_groups = vec![tlx_sema::optimize::SymGroup::model(vec!["p1".to_owned(), "p2".to_owned()])];
        let omit_cert = omit_view.symmetry_certificate(&p_groups).expect("certified erased+sym view");
        omit_view.apply_symmetry(vec![p_swap.clone()]).unwrap();
        omit_view.install_view_projection();
        omit_view.record_symmetry_certificate(omit_cert);
        assert!(!omit_view.representative_order());
        omit_view.compatibility = true;
        assert!(omit_view.representative_order());

        let bij_spec = NESTED_VIEW.replace("View == <<logVars, serverVars>>", "View == <<logVars, serverVars, ghostVars>>");
        let bij_dir = tlx_testkit::TempDir::with_spec("rep-order-bij", &bij_spec, view_omit_cfg);
        let bij_prog = Program::load(&bij_dir.join("NestedView.tla"), &[]).unwrap();
        let mut bij_view = InterpModel::new(Interp::new(bij_prog, tlx_front::cfg::parse_cfg(view_omit_cfg).unwrap()).unwrap()).unwrap();
        assert!(bij_view.view_retains_all());
        assert!(bij_view.representative_order(), "uncertified bijective VIEW must retain Order");
        let bij_cert = bij_view.symmetry_certificate(&p_groups).expect("certified bijective view+sym");
        bij_view.apply_symmetry(vec![p_swap]).unwrap();
        bij_view.record_symmetry_certificate(bij_cert);
        assert!(!bij_view.representative_order());
        bij_view.compatibility = true;
        assert!(bij_view.representative_order());

        // 7. Computed (non-tuple) VIEW always retains Order even if a certificate
        //    string were manually attached.
        let comp_spec = NESTED_VIEW.replace("View == <<logVars, serverVars>>", "View == IF phase THEN 1 ELSE 0");
        let comp_dir = tlx_testkit::TempDir::with_spec("rep-order-comp", &comp_spec, view_omit_cfg);
        let comp_prog = Program::load(&comp_dir.join("NestedView.tla"), &[]).unwrap();
        let mut comp_view = InterpModel::new(Interp::new(comp_prog, tlx_front::cfg::parse_cfg(view_omit_cfg).unwrap()).unwrap()).unwrap();
        comp_view.record_symmetry_certificate(SymmetryCertificate::new(ProofCertKind::EquivSymmetry, "-- synthetic".into()));
        assert!(comp_view.representative_order());
    }

    #[test]
    fn temporal_symmetry_controls_recorded_edges_and_representative_order() {
        use crate::model::WarningKind;
        use tlx_runtime::Model;

        const LIVE_SPEC: &str = r#"---- MODULE TempSymUnit ----
EXTENDS TLC, Naturals
CONSTANT Proc
VARIABLE pc
Init == pc = [p \in Proc |-> 0]
Step == \E p \in Proc : pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1]
Next == Step \/ UNCHANGED pc
Spec == Init /\ [][Next]_pc /\ WF_pc(Step)
Live == <>(\E p \in Proc : pc[p] = 1)
Sym == Permutations(Proc)
====
"#;
        let plain_cfg = "CONSTANT Proc = {p1, p2}\nSPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
        let sym_cfg = "CONSTANT Proc = {p1, p2}\nSYMMETRY Sym\nSPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("temp-sym-unit", LIVE_SPEC, plain_cfg);
        let load = |cfg: &str| {
            let p = Program::load(&dir.join("TempSymUnit.tla"), &[]).unwrap();
            let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
            InterpModel::new(ip).unwrap()
        };

        // 1. Plain temporal model records live edges and needs no representative order.
        let plain = load(plain_cfg);
        assert!(plain.records_live_edges());
        assert!(!plain.representative_order());
        assert!(!plain.liveness_input().concrete);
        assert!(!plain.has_certified_temporal_symmetry());

        // 2. Uncertified .cfg SYMMETRY disables recorded edges and retains Order + warning.
        let decl_sym = load(sym_cfg);
        assert!(!decl_sym.records_live_edges());
        assert!(decl_sym.representative_order());
        assert!(decl_sym.liveness_input().concrete);
        assert!(decl_sym.warnings.iter().any(|w| w.kind == WarningKind::LivenessSymmetry));

        // 3. Certified temporal symmetry enables recorded edges, clears Order and
        //    `LivenessSymmetry`, clears compiled action_masks/next_steps, and survives `with_fp_mode`.
        let mut m = load(plain_cfg);
        let groups = vec![tlx_sema::optimize::SymGroup::model(vec!["p1".to_owned(), "p2".to_owned()])];
        let cert = m.symmetry_certificate(&groups).expect("certified temporal symmetry");
        assert_eq!(cert.kind, ProofCertKind::TemporalSymmetry);
        assert!(cert.contains("GeneratedTemporalSymmetry"), "{}", cert.lean);
        let mv = |s: &str| tlx_value::SymAtom::Model(tlx_value::Sym::new(s));
        let swap = std::collections::HashMap::from([
            (mv("p1"), Value::ModelValue(tlx_value::Sym::new("p2"))),
            (mv("p2"), Value::ModelValue(tlx_value::Sym::new("p1"))),
        ]);
        m.apply_symmetry(vec![swap]).unwrap();
        assert!(m.live.action_masks.is_none());
        assert!(m.live.next_steps.is_empty());
        assert!(!m.records_live_edges(), "uncertified symmetry must stay conservative");
        assert!(m.representative_order());

        m.record_symmetry_certificate(cert);
        assert!(m.has_certified_temporal_symmetry());
        assert!(m.records_live_edges());
        assert!(!m.representative_order());
        assert!(!m.liveness_input().concrete);
        assert!(!m.warnings.iter().any(|w| w.kind == WarningKind::LivenessSymmetry));

        // `with_fp_mode(FpMode::Plain)` preserves `certified_temporal_symmetry`.
        let plain_fp = m.with_fp_mode(FpMode::Plain);
        assert!(plain_fp.has_certified_temporal_symmetry());

        // Compatibility mode (`-tlc`) restores concrete TLC checking and representative order.
        m.compatibility = true;
        assert!(!m.records_live_edges());
        assert!(m.representative_order());
        assert!(m.liveness_input().concrete);
    }
}

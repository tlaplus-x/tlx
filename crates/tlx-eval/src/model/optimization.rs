//! Apply frontend state-reduction proofs through the existing VIEW machinery
//! and coordinate [`ReductionPipeline`] stage installation.

mod confluence;
mod const_oracle;
mod erasure_sym;
mod pipeline;
mod por;
mod probe_select;
mod sweepline;
mod symmetry_cert;
mod view_kind;

use std::sync::Arc;

pub use pipeline::{
    arithmetic_note_for_rule, AppliedReductionStage, InstalledProjection, PreservedGuarantees, ReductionPipeline, ReductionScope,
};
pub use por::EvalPorPlan;
pub use probe_select::ReducedProbe;
pub use sweepline::EvalProgressPlan;
use symmetry_cert::convert_scalarset_layout;
use tlx_sema::hir::*;
pub use tlx_sema::optimize::{ProofCertKind, ProofCertificate as SymmetryCertificate};
use tlx_value::Value;
pub use view_kind::ViewKind;

use crate::{env::Env, error::EResult, eval::Ctx};

use super::{behavior, Behavior, InterpModel};

/// Which certified state-projection and partial-order reductions may be applied.
///
/// Single policy owner (`ARCH-02`) separating Class-A machine-integer-preserving
/// default-mode reductions from the broader `-optimize` suite that may apply
/// mathematical-integer overflow elimination (`docs/compat.md` §0).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProjectionMode {
    /// Class-A default-mode certified reductions that preserve exact 32-bit
    /// machine-integer overflow semantics: `unobserved-state-projection`,
    /// statically `i32`-bounded `threshold-counter-projection` (with merge
    /// witness), `phase-field-projection` (with merge witness),
    /// `message-count-projection` (with merge witness), and
    /// `tau-confluence-prioritization`.
    DefaultSafe,
    /// Full `-optimize` suite, additionally permitting mathematical-integer
    /// counter saturation and heavier structural rewrite projections
    /// (`relative-age-projection`, `history-summary-projection`,
    /// `ordered-allocation-projection`, `sequence-length-projection`).
    FullOptimize,
}

/// Extract variable values directly when `view` is a flat tuple of unprimed
/// state variables (`<<v1, v2, ...>>`), avoiding general expression evaluation.
fn tuple_var_values(view: &Expr, values: &[Value]) -> Option<Vec<Value>> {
    let ExprKind::Tuple(es) = &*view.kind else { return None };
    es.iter()
        .map(|e| match &*e.kind {
            ExprKind::Var(v) => Some(values[v.idx()].clone()),
            _ => None,
        })
        .collect()
}

fn value_to_cfg_scalar(v: &Value) -> Option<tlx_front::cfg::CfgValue> {
    use tlx_front::cfg::CfgValue;
    match v {
        Value::Int(n) => Some(CfgValue::Int(*n)),
        Value::Bool(b) => Some(CfgValue::Bool(*b)),
        Value::Str(s) => Some(CfgValue::Str(s.as_str().to_owned())),
        Value::ModelValue(s) => Some(CfgValue::ModelValue(s.as_str().to_owned())),
        _ => None,
    }
}

impl InterpModel {
    /// The cfg bindings a certified state projection may be installed over.
    /// A zero-arity `Def = value` binding stays refused here: only the
    /// certified symmetry families lower the configured literal.
    fn cfg_constants_allow_certification(&self) -> bool {
        self.cfg_constants_allow(false)
    }

    /// The cfg bindings the certified symmetry families may be installed over:
    /// [`cfg_constants_allow_certification`] plus zero-arity `Def = value`
    /// literal assignments, whose configured value the equivariant lowering
    /// splices in and records in the raw certificate.
    fn cfg_constants_allow_symmetry(&self) -> bool {
        self.cfg_constants_allow(true)
    }

    fn cfg_constants_allow(&self, value_defs: bool) -> bool {
        let cfg = &self.ip.cfg;
        if value_defs {
            tlx_sema::optimize::cfg_constants_supported_with_value_defs(&self.ip.prog, cfg)
        } else {
            tlx_sema::optimize::cfg_constants_supported(&self.ip.prog, cfg)
        }
    }

    fn init_prop_exprs(&self) -> Vec<Expr> {
        self.init_props.iter().map(|(_, e)| e.clone()).collect()
    }

    fn check_spec<'a>(&'a self, init_props: &'a [Expr]) -> tlx_sema::optimize::CheckSpec<'a> {
        tlx_sema::optimize::CheckSpec {
            invariants: &self.invariants,
            init_props,
            constraints: &self.constraints,
            action_constraints: &self.action_constraints,
            action_props: &self.action_props,
        }
    }

    /// Forget proved irrelevant values in fingerprints, retaining concrete
    /// values and original actions for execution and counterexample replay.
    /// Runs the full `-optimize` rule suite (`ProjectionMode::FullOptimize`);
    /// certified mathematical allocation may eliminate eventual overflow.
    /// Safety only. Non-identity VIEWs and symmetry exclude automatic projection.
    pub fn project_state(&mut self) -> Option<(&'static str, Vec<String>)> {
        self.project_state_with_sym_keys(&std::collections::BTreeSet::new(), ProjectionMode::FullOptimize)
    }

    /// Like [`Self::project_state`], parameterized by [`ProjectionMode`] while
    /// avoiding any model value in `sym_keys` as a dead-field sentinel so a
    /// phase-field `VIEW` stays equivariant under permutations moving `sym_keys`.
    pub fn project_state_with_sym_keys(
        &mut self,
        sym_keys: &std::collections::BTreeSet<Arc<str>>,
        mode: ProjectionMode,
    ) -> Option<(&'static str, Vec<String>)> {
        self.project_state_with_sym_keys_and_ints(sym_keys, &std::collections::BTreeSet::new(), mode)
    }

    /// Like [`Self::project_state_with_sym_keys`], also avoiding moved
    /// `SymGroupKind::Int` keys as dead-field sentinels and enabling certified
    /// temporal erasure (`ErasedTemporalCertificate`) when liveness properties
    /// are present.
    pub fn project_state_with_sym_keys_and_ints(
        &mut self,
        sym_keys: &std::collections::BTreeSet<Arc<str>>,
        sym_ints: &std::collections::BTreeSet<i32>,
        mode: ProjectionMode,
    ) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if self.compatibility {
            return None;
        }
        if !self.group.is_empty() {
            return self.project_unobserved_with_declared_symmetry(sym_keys);
        }
        if self.has_non_identity_view()
            || !self.possible.is_empty()
            || !self.postconditions.is_empty()
            || self.alias.is_some()
            || tlx_value::limits::max_set_size() < tlx_value::limits::DEFAULT_MAX_SET_SIZE
        {
            return None;
        }
        if !self.live.is_empty() {
            return self.project_temporal_state(sym_keys, mode);
        }
        let full = mode == ProjectionMode::FullOptimize;
        let mut standalone_derived: Option<tlx_sema::optimize::FieldProjection> = None;
        if self.cfg_constants_allow_certification() {
            if let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, cfg) {
                let init_props = self.init_prop_exprs();
                let spec = self.check_spec(&init_props);
                use tlx_sema::optimize as opt;
                let seq =
                    opt::sequential_projection_with_spec_avoiding_keys(&self.ip.prog, cfg, &self.init, &next, spec, sym_keys, sym_ints);
                let (seq_primary, seq_field_only) = match seq {
                    Some(res) if res.has_erasure || (res.has_derived && res.has_field) => {
                        match self.gate_sequential_projection(res, &next, spec, sym_keys, full) {
                            Some(("derived-state-projection", proj)) => {
                                standalone_derived = Some(proj);
                                (None, None)
                            }
                            other => (other, None),
                        }
                    }
                    Some(res) if res.has_field => (None, Some(res.projection)),
                    Some(res) => {
                        standalone_derived = Some(res.projection);
                        (None, None)
                    }
                    None => (None, None),
                };
                let (seq_rule, seq_proj) = match seq_primary {
                    Some((rule, proj)) => (rule, Some(proj)),
                    None => ("sequential-state-projection", None),
                };
                let candidates = std::iter::once((seq_rule, seq_proj))
                    .chain(std::iter::once_with(|| {
                        (
                            "relative-age-projection",
                            full.then(|| opt::age_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)).flatten(),
                        )
                    }))
                    .chain(std::iter::once_with(|| {
                        (
                            "history-summary-projection",
                            full.then(|| opt::history_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)).flatten(),
                        )
                    }))
                    .chain(std::iter::once_with(|| {
                        (
                            "ordered-allocation-projection",
                            full.then(|| opt::ordered_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)).flatten(),
                        )
                    }))
                    .chain(std::iter::once_with(|| {
                        (
                            "threshold-counter-projection",
                            opt::threshold_counter_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)
                                .filter(|p| full || !p.mathematical_counter_arithmetic),
                        )
                    }))
                    .chain(std::iter::once_with(|| {
                        (
                            "phase-field-projection",
                            seq_field_only.filter(|fp| self.phase_field_passes_merge_gate(fp, spec, full)).or_else(|| {
                                standalone_derived
                                    .as_ref()
                                    .and_then(|_| self.prefer_merging_phase_field_over_derived(&next, spec, sym_keys, sym_ints, full))
                            }),
                        )
                    }))
                    .chain(std::iter::once_with(|| {
                        ("message-count-projection", opt::message_count_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec))
                    }))
                    .chain(std::iter::once_with(|| {
                        (
                            "sequence-length-projection",
                            full.then(|| opt::sequence_length_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec)).flatten(),
                        )
                    }));
                for (rule, candidate) in candidates {
                    let Some(projection) = candidate else { continue };
                    // The projections this rule change newly enables with action checks
                    // additionally require that the quotient actually merges admitted
                    // states: one that merges nothing cannot reduce the search. Rules
                    // that already supported action checks keep their selection.
                    // (`phase-field-projection` already passed `phase_field_passes_merge_gate`.)
                    let newly_enabled =
                        matches!(rule, "ordered-allocation-projection" | "threshold-counter-projection" | "message-count-projection");
                    // A saturation whose caps no reachable counter value exceeds merges
                    // nothing, so its `VIEW` is pure overhead. The static bound on Init,
                    // `Next` and `CONSTRAINT` cannot see guards that bound a counter only
                    // in some control phases, so threshold counters always require a
                    // bounded merge witness. Likewise, `message-count-projection` requires
                    // a merge witness in default mode (and with action checks).
                    let needs_merge_witness = (newly_enabled && spec.has_action_checks())
                        || rule == "threshold-counter-projection"
                        || (!full && rule == "message-count-projection");
                    if needs_merge_witness && !self.projection_merges(&projection) {
                        continue;
                    }
                    let fields = self.install_automatic_projection(rule, projection, false);
                    return Some((rule, fields));
                }
            }
        }
        if let Some(res) = self.apply_confluence_avoiding_keys(sym_keys, false) {
            return Some(res);
        }
        // Standalone `derived-state-projection` is an exact reachable bijection
        // (zero state merges), so install it only after all state-merging
        // projections and `tau-confluence` prioritization decline.
        if let Some(projection) = standalone_derived {
            let fields = self.install_automatic_projection("derived-state-projection", projection, false);
            return Some(("derived-state-projection", fields));
        }
        None
    }

    fn project_temporal_state(
        &mut self,
        sym_keys: &std::collections::BTreeSet<Arc<str>>,
        mode: ProjectionMode,
    ) -> Option<(&'static str, Vec<String>)> {
        let cfg = &self.ip.cfg;
        if !self.cfg_constants_allow_certification() {
            return None;
        }
        let Ok(Behavior::Full { next, .. }) = behavior(&self.ip, cfg) else {
            return None;
        };
        let reified = self.live.reify_temporal(&self.ip)?;
        let mut fair_buf = Vec::new();
        let temporal = reified.as_temporal_spec(&mut fair_buf);
        let init_props = self.init_prop_exprs();
        let spec = self.check_spec(&init_props);
        if let Some(projection) = tlx_sema::optimize::unobserved_temporal_projection_with_spec_avoiding(
            &self.ip.prog,
            cfg,
            &self.init,
            &next,
            spec,
            temporal,
            sym_keys,
        ) {
            let fields = self.install_automatic_projection("unobserved-state-projection", projection, false);
            return Some(("unobserved-state-projection", fields));
        }
        let full = mode == ProjectionMode::FullOptimize;
        let projection =
            tlx_sema::optimize::message_count_temporal_projection_with_spec(&self.ip.prog, cfg, &self.init, &next, spec, temporal)?;
        let needs_merge_witness = !full || spec.has_action_checks();
        if needs_merge_witness && !self.projection_merges(&projection) {
            return None;
        }
        let fields = self.install_automatic_projection("message-count-projection", projection, false);
        Some(("message-count-projection", fields))
    }

    /// Install a certified automatic state projection onto this model, recording
    /// its [`AppliedReductionStage`], [`InstalledProjection`] metadata, and `VIEW`
    /// expression in one place (`CODE-08`, `CODE-12`).
    pub(super) fn install_automatic_projection(
        &mut self,
        rule: &'static str,
        projection: tlx_sema::optimize::FieldProjection,
        install_view_proj: bool,
    ) -> Vec<String> {
        let note = arithmetic_note_for_rule(rule, projection.mathematical_counter_arithmetic);
        let fields = projection.fields;
        let is_temporal = projection.certificate.kind.is_temporal();
        let stage = AppliedReductionStage::new(rule, fields.clone(), note, projection.certificate);
        self.set_single_reduction_stage(stage);
        if is_temporal && !self.live.is_empty() {
            self.live.action_masks = None;
            self.live.next_steps.clear();
        }
        self.installed_projection = Some(InstalledProjection {
            ordered: projection.ordered.map(Arc::new),
            view_layout: projection.view_layout.as_ref().map(convert_scalarset_layout),
            mathematical_counter_arithmetic: projection.mathematical_counter_arithmetic,
        });
        self.view = Some(projection.view);
        self.view_projection = install_view_proj;
        fields
    }

    /// Install a candidate projection's `VIEW` and [`InstalledProjection`]
    /// metadata on a scratch probe model without cloning its Lean certificate.
    pub(super) fn install_probe_projection(&mut self, projection: &tlx_sema::optimize::FieldProjection) {
        self.installed_projection = Some(InstalledProjection {
            ordered: projection.ordered.clone().map(Arc::new),
            view_layout: projection.view_layout.as_ref().map(convert_scalarset_layout),
            mathematical_counter_arithmetic: projection.mathematical_counter_arithmetic,
        });
        self.view = Some(projection.view.clone());
    }

    /// Merge-witness gate shared by standalone `phase-field-projection` and
    /// `PhaseField`-only-merging sequential compositions (`DefaultSafe` mode or
    /// action checks require a bounded reachable merge witness).
    fn phase_field_passes_merge_gate(
        &self,
        projection: &tlx_sema::optimize::FieldProjection,
        spec: tlx_sema::optimize::CheckSpec<'_>,
        full: bool,
    ) -> bool {
        let needs_merge_witness = !full || spec.has_action_checks();
        !needs_merge_witness || self.projection_merges(projection)
    }

    /// When `DerivedState` depended on a `PhaseField`-managed variable and
    /// declined sequential composition, probe an independent `PhaseField`
    /// projection on the original branches and return it if it passes the
    /// mode/action-check merge-witness gate (giving state-merging `PhaseField`
    /// priority over zero-merge standalone `DerivedState`).
    pub(super) fn prefer_merging_phase_field_over_derived(
        &self,
        next: &tlx_sema::hir::Expr,
        spec: tlx_sema::optimize::CheckSpec<'_>,
        sym_keys: &std::collections::BTreeSet<Arc<str>>,
        sym_ints: &std::collections::BTreeSet<i32>,
        full: bool,
    ) -> Option<tlx_sema::optimize::FieldProjection> {
        let fp = tlx_sema::optimize::phase_projection_with_spec_avoiding_keys(
            &self.ip.prog,
            &self.ip.cfg,
            &self.init,
            next,
            spec,
            sym_keys,
            sym_ints,
        )?;
        self.phase_field_passes_merge_gate(&fp, spec, full).then_some(fp)
    }

    /// Apply the `PhaseField` merge-witness gate whenever `PhaseField` is the
    /// only state-merging stage (`has_field && !has_erasure`, including
    /// `DerivedState + PhaseField`). If the merge witness fails while
    /// `DerivedState` fired, falls back to standalone `derived-state-projection`
    /// so eligible compound derived projections are preserved while scalar-only
    /// derived constants with non-merging `PhaseField` decline cleanly.
    pub(super) fn gate_sequential_projection(
        &self,
        res: tlx_sema::optimize::SequentialProjectionResult,
        next: &tlx_sema::hir::Expr,
        spec: tlx_sema::optimize::CheckSpec<'_>,
        avoid_keys: &std::collections::BTreeSet<Arc<str>>,
        full: bool,
    ) -> Option<(&'static str, tlx_sema::optimize::FieldProjection)> {
        let field_only_merging = res.has_field && !res.has_erasure;
        if field_only_merging && !self.phase_field_passes_merge_gate(&res.projection, spec, full) {
            if res.has_derived {
                let fallback = tlx_sema::optimize::derived_projection_with_spec_avoiding(
                    &self.ip.prog,
                    &self.ip.cfg,
                    &self.init,
                    next,
                    spec,
                    avoid_keys,
                )?;
                return Some(("derived-state-projection", fallback));
            }
            return None;
        }
        Some((res.rule_name(), res.projection))
    }

    /// Canonicalize the declared tuple `VIEW`'s projected value at the
    /// fingerprint boundary after a certified erasure+symmetry group is
    /// installed. The composed certificate's key is exactly the orbit of the
    /// projected value, whereas the plain `VIEW`-with-symmetry fingerprint
    /// picks a whole-state least representative first, which would refine the
    /// certified quotient and can lose counterexample replay.
    pub fn install_view_projection(&mut self) {
        self.view_projection = true;
    }

    /// The active composable [`ReductionPipeline`] on this model.
    pub fn reduction_pipeline(&self) -> &ReductionPipeline {
        &self.reduction_pipeline
    }

    /// Append an orthogonal certified reduction stage to this model's
    /// [`ReductionPipeline`].
    pub fn push_reduction_stage(&mut self, stage: AppliedReductionStage) {
        if !self.live.is_empty() && stage.certificate.kind.is_temporal() {
            self.warnings.retain(|w| w.kind != super::WarningKind::LivenessSymmetry);
        }
        Arc::make_mut(&mut self.reduction_pipeline).push(stage);
    }

    /// Replace the active [`ReductionPipeline`] with a single certified stage.
    pub(super) fn set_single_reduction_stage(&mut self, stage: AppliedReductionStage) {
        let pipe = Arc::make_mut(&mut self.reduction_pipeline);
        pipe.clear();
        pipe.push(stage);
    }

    /// Clear all recorded stages from the active [`ReductionPipeline`].
    pub(super) fn clear_reduction_pipeline(&mut self) {
        Arc::make_mut(&mut self.reduction_pipeline).clear();
    }

    /// Retain the proof of the automatic group actually installed by the caller.
    ///
    /// If a state projection or tau-confluence stage is already active and this
    /// certificate covers the composed reduction (`ErasedEquivSymmetry`,
    /// `FieldSymmetry`, `ThresholdSymmetry`, `ConfluenceSymmetry`), upgrades
    /// that stage's certificate in place; otherwise records a standalone
    /// `"keyed-symmetry"` stage.
    pub fn record_symmetry_certificate(&mut self, certificate: SymmetryCertificate) {
        self.record_symmetry_stage(Vec::new(), certificate);
    }

    /// Like [`Self::record_symmetry_certificate`], attaching the group's
    /// display details (e.g. `Permutations(Proc)`) when recording a standalone
    /// `"keyed-symmetry"` stage.
    pub(super) fn record_symmetry_stage(&mut self, details: Vec<String>, certificate: SymmetryCertificate) {
        debug_assert!(certificate.kind.covers_symmetry(), "symmetry certificate kind {:?} does not cover symmetry", certificate.kind);
        let temporal = !self.live.is_empty() && certificate.kind.is_temporal();
        if temporal {
            self.warnings.retain(|w| w.kind != super::WarningKind::LivenessSymmetry);
        }
        let preserved = if temporal { PreservedGuarantees::safety_and_temporal() } else { PreservedGuarantees::safety() };
        let has_proj = self.has_automatic_projection();
        let pipe = Arc::make_mut(&mut self.reduction_pipeline);
        if (has_proj || self.tau_action_count > 0) && pipe.len() == 1 && !pipe.stages[0].is_standalone_symmetry() {
            let stage = &mut pipe.stages[0];
            stage.certificate = certificate;
            stage.preserved = preserved;
            stage.scope = preserved.scope;
        } else {
            pipe.clear();
            pipe.push(AppliedReductionStage::with_preserved("keyed-symmetry", details, preserved, None, certificate));
        }
    }

    /// Record a composed symmetry certificate over a previously captured
    /// projection or tau-confluence stage (used after `apply_symmetry_with_layout`
    /// cleared the uncomposed stage).
    pub(super) fn record_composed_symmetry_stage(&mut self, mut stage: AppliedReductionStage, certificate: SymmetryCertificate) {
        debug_assert!(certificate.kind.covers_symmetry(), "symmetry certificate kind {:?} does not cover symmetry", certificate.kind);
        let temporal = !self.live.is_empty() && certificate.kind.is_temporal();
        if temporal {
            self.warnings.retain(|w| w.kind != super::WarningKind::LivenessSymmetry);
        }
        let preserved = if temporal { PreservedGuarantees::safety_and_temporal() } else { PreservedGuarantees::safety() };
        stage.certificate = certificate;
        stage.preserved = preserved;
        stage.scope = preserved.scope;
        self.set_single_reduction_stage(stage);
    }

    /// Update the primary stage's details when a standalone `"keyed-symmetry"`
    /// stage was installed without group text (e.g. via `install_augmented_symmetry`).
    pub(super) fn set_standalone_symmetry_details(&mut self, details: Vec<String>) {
        let pipe = Arc::make_mut(&mut self.reduction_pipeline);
        if let Some(stage) = pipe.stages.first_mut() {
            if stage.is_standalone_symmetry() {
                stage.details = details;
            }
        }
    }

    /// The primary accepted pass's generated proof; generation never invokes Lean.
    pub fn projection_certificate(&self) -> Option<&str> {
        self.reduction_pipeline.primary_stage().map(|s| s.certificate.lean.as_str())
    }

    /// The primary accepted pass's generated proof paired with its exhaustive
    /// [`ProofCertKind`].
    pub fn projection_certificate_with_kind(&self) -> Option<(ProofCertKind, &str)> {
        self.reduction_pipeline.primary_stage().map(|s| (s.certificate.kind, s.certificate.lean.as_str()))
    }

    pub fn mathematical_counter_arithmetic(&self) -> bool {
        self.installed_projection.as_ref().is_some_and(|p| p.mathematical_counter_arithmetic)
    }

    pub fn ordered_projection(&self) -> Option<&tlx_sema::optimize::OrderedPlan> {
        self.installed_projection.as_ref().and_then(|p| p.ordered.as_deref())
    }

    /// Explicit `Int`-scalarset layout attached to the installed automatic
    /// projection's transformed `VIEW`, if any.
    pub fn projection_view_layout(&self) -> Option<&tlx_value::ScalarsetLayout> {
        self.installed_projection.as_ref().and_then(|p| p.view_layout.as_ref())
    }

    pub(super) fn projected_value(&self, view: &Expr, values: &[Value], level: u32) -> EResult<Value> {
        if let Some(plan) = self.ordered_projection() {
            super::ordered::project(plan, values)
        } else if let Some(parts) = tuple_var_values(view, values) {
            Ok(Value::tuple(parts))
        } else {
            Ok(self.ip.eval(view, &Env::default(), &Ctx::state(values, level))?.normalize()?)
        }
    }

    /// An automatically certified projection, distinct from a declared VIEW.
    pub fn has_automatic_projection(&self) -> bool {
        self.installed_projection.is_some()
    }

    pub fn has_projected_symmetry(&self) -> bool {
        (self.has_automatic_projection() || self.view_projection) && !self.group.is_empty()
    }

    /// Effective `Int`-scalarset layout for canonicalizing the installed `VIEW`
    /// value: prefers an explicit certified `view_layout` on `self.group` or
    /// `self.installed_projection`, falling back to structural derivation from
    /// `self.group.var_layouts()`.
    fn effective_view_layout(&self) -> Option<std::borrow::Cow<'_, tlx_value::ScalarsetLayout>> {
        if let Some(vl) = self.group.view_layout().or_else(|| self.projection_view_layout()) {
            return Some(std::borrow::Cow::Borrowed(vl));
        }
        self.group.var_layouts().and_then(|ls| self.view_scalarset_layout(ls)).map(std::borrow::Cow::Owned)
    }

    /// Canonicalize the projected value, so forgotten fields cannot decide
    /// which permutation represents its orbit. Internal sentinels may have
    /// different types from retained values; use the total structural order
    /// while respecting certified `Int`-scalarset layouts.
    pub(super) fn projected_orbit(&self, projected: Value) -> EResult<Value> {
        let layout = self.effective_view_layout();
        let Some(p) = self.group.least_total_perm_with_layout(&projected, layout.as_deref())? else {
            return Ok(projected);
        };
        let eff = layout.as_deref().unwrap_or(&tlx_value::ScalarsetLayout::Plain);
        Ok(p.apply_with_layout(&projected, eff)?.unwrap_or(projected))
    }

    /// Fast fingerprint for projected symmetry when `view` is a pure tuple of
    /// retained state variables (including 0-ary variable-group definitions):
    /// compares permutations in-place over the original variable indices so
    /// per-variable `ScalarsetLayout`s (`Int` scalarsets) stay aligned, and
    /// falls back to `least_total_state_perm` if TLC comparison encounters
    /// mixed types.
    pub(super) fn projected_orbit_fp(&self, view: &Expr, vals: &[Value], level: u32) -> EResult<u64> {
        if self.ordered_projection().is_none() && self.group.view_layout().is_none() && self.projection_view_layout().is_none() {
            if let Some(vars) = self.tuple_view_vars() {
                let order: Vec<usize> = vars.iter().map(|v| v.idx()).collect();
                let opt_p = match self.group.least_perm(&mut super::symmetry::StateVals::Given(vals), &order) {
                    Ok(p) => p,
                    Err(_) => self.group.least_total_state_perm(vals, &order)?,
                };
                let mut fps = Vec::with_capacity(order.len());
                match opt_p {
                    None => {
                        for &i in &order {
                            fps.push(tlx_value::fingerprint::fingerprint(&vals[i])?);
                        }
                    }
                    Some(perm) => {
                        for &i in &order {
                            let v = &vals[i];
                            let fp = match perm.apply_with_layout(v, self.group.var_layout(i))? {
                                Some(img) => tlx_value::fingerprint::fingerprint(&img)?,
                                None => tlx_value::fingerprint::fingerprint(v)?,
                            };
                            fps.push(fp);
                        }
                    }
                }
                return super::symmetry::combine_fps(&fps);
            }
        }
        let projected = self.projected_value(view, vals, level)?;
        let canonical = self.projected_orbit(projected)?;
        Ok(tlx_value::fingerprint::fingerprint(&canonical)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Interp;
    use tlx_sema::Program;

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

    #[test]
    fn age_installs_a_connected_composition_certificate() {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let dir = tlx_testkit::TempDir::with_spec("age-eval", AGE, cfg);
        let p = Program::load(&dir.join("Age.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let mut m = InterpModel::new(ip).unwrap();
        let (rule, _) = m.project_state().unwrap();
        assert_eq!(rule, "relative-age-projection");
        assert!(m.projection_certificate().unwrap().contains("GeneratedAgeHistory"));
        assert_eq!(m.reduction_pipeline().len(), 1);
        assert_eq!(m.reduction_pipeline().stages[0].arithmetic_note, Some("mathematical clock arithmetic"));
    }

    #[test]
    #[ignore = "requires the local external pragmatic corpus; analysis only"]
    fn external_cleaner_age_filter_has_a_connected_certificate() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../third_party/external/pragmatic/database-blob/storage-cleaner-improved/storagecleanerimproved.tla");
        let cfg = "SPECIFICATION Spec\nCONSTANTS SERVERS = {s1} CLEANERS = {c1}\n\
            METADATAS = {m1} USERIDS = {u1} IMAGES = {i1} UUIDS = {ui1}\nINVARIANTS TypeOk ConsistentReads\n";
        let ip = Interp::new(Program::load(&path, &[]).unwrap(), tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let mut model = InterpModel::new(ip).unwrap();
        // CleanerStartGetBlobKeys stores a set filtered by timestamp age.
        // Its predicate and selected keys are explicit in the certificate.
        let (rule, _) = model.project_state().expect("certified relative-age filtering");
        assert_eq!(rule, "relative-age-projection");
        assert!(model.projection_certificate().unwrap().contains("Test.select"));
        assert!(model.projection_certificate().unwrap().contains("GeneratedAgeHistory"));
    }

    #[test]
    fn installed_projection_lifecycle_and_temporal_augmented_gating() {
        let spec = r#"---- MODULE TempProjGate ----
EXTENDS Naturals, TLC
CONSTANTS Proc
VARIABLE pc, aux
Sym == Permutations(Proc)
Init == pc = [p \in Proc |-> 0] /\ aux = 0
Next == (\E p \in Proc : pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1] /\ aux' = aux) \/ UNCHANGED <<pc, aux>>
Live == []<>(\E p \in Proc : pc[p] = 1)
====
"#;
        let cfg = "CONSTANTS\n  Proc = {p1, p2}\nINIT Init\nNEXT Next\nSYMMETRY Sym\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("temp-proj-gate", spec, cfg);
        let p = Program::load(&dir.join("TempProjGate.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let mut m = InterpModel::new(ip).unwrap();

        assert!(!m.has_automatic_projection());
        assert!(!m.has_temporal_state_projection());
        assert!(m.projection_view_layout().is_none());
        assert!(m.ordered_projection().is_none());
        assert!(!m.mathematical_counter_arithmetic());

        let view_expr = Expr::new(ExprKind::Var(VarId(0)), Span::default());
        let safety_proj = tlx_sema::optimize::FieldProjection {
            view: view_expr.clone(),
            fields: vec!["aux".into()],
            certificate: SymmetryCertificate::new(ProofCertKind::Erasure, String::new()),
            ordered: None,
            view_layout: Some(tlx_sema::optimize::ScalarsetLayout::Plain),
            mathematical_counter_arithmetic: true,
        };
        m.install_automatic_projection("unobserved-state-projection", safety_proj, true);
        assert!(m.has_automatic_projection());
        assert!(!m.has_temporal_state_projection());
        assert_eq!(m.projection_view_layout(), Some(&tlx_value::ScalarsetLayout::Plain));
        assert!(m.mathematical_counter_arithmetic());

        // Installing a temporal projection atomically replaces metadata & flips `has_temporal_state_projection`.
        let temporal_proj = tlx_sema::optimize::FieldProjection {
            view: view_expr,
            fields: vec!["aux".into()],
            certificate: SymmetryCertificate::new(ProofCertKind::ErasedTemporal, String::new()),
            ordered: None,
            view_layout: Some(tlx_sema::optimize::ScalarsetLayout::IntKey(0)),
            mathematical_counter_arithmetic: false,
        };
        m.install_automatic_projection("unobserved-state-projection", temporal_proj, false);
        assert!(m.has_automatic_projection());
        assert!(m.has_temporal_state_projection());
        assert_eq!(m.projection_view_layout(), Some(&tlx_value::ScalarsetLayout::IntKey));
        assert!(!m.mathematical_counter_arithmetic());

        // `install_augmented_symmetry_with_spec` must refuse a safety-only symmetry certificate on a
        // live model with an installed temporal state projection.
        let p1 = tlx_value::SymAtom::Model(tlx_value::Sym::new("p1"));
        let p2 = tlx_value::SymAtom::Model(tlx_value::Sym::new("p2"));
        let swap = std::collections::HashMap::from([
            (p1, Value::ModelValue(tlx_value::Sym::new("p2"))),
            (p2, Value::ModelValue(tlx_value::Sym::new("p1"))),
        ]);
        let safety_cert = SymmetryCertificate::new(ProofCertKind::ErasedEquivSymmetry, String::new());
        let err = m
            .install_augmented_symmetry_with_spec(
                vec![vec![p1, p2]],
                vec![swap.clone()],
                super::super::SymLayoutSpec::default(),
                safety_cert,
            )
            .unwrap_err();
        assert!(err.to_string().contains("liveness projection"), "unexpected error: {err}");

        // A temporal symmetry certificate IS permitted through the unified gate.
        let temporal_cert = SymmetryCertificate::new(ProofCertKind::TemporalSymmetry, String::new());
        m.install_augmented_symmetry_with_spec(vec![vec![p1, p2]], vec![swap], super::super::SymLayoutSpec::default(), temporal_cert)
            .expect("temporal symmetry cert over temporal state projection must pass gate");
        assert!(m.has_projected_symmetry());
    }

    #[test]
    fn sym_layout_spec_view_layout_canonicalizes_transformed_int_key_view_and_honors_plain_override() {
        use std::collections::HashMap;
        use tlx_value::{ScalarsetLayout, SymAtom};

        let spec = r#"---- MODULE ViewLayout ----
EXTENDS Naturals
CONSTANTS P
VARIABLES x, tag
Init == x \in [P -> {0, 1}] /\ tag \in {1, 2}
Next == UNCHANGED <<x, tag>>
RecView == [count |-> tag, m |-> x]
PlainView == IF x[1] = x[2] THEN 1 ELSE 2
====
"#;
        let int_swap = vec![HashMap::from([(SymAtom::Int(1), Value::Int(2)), (SymAtom::Int(2), Value::Int(1))])];
        let var_layouts = vec![
            ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) },
            ScalarsetLayout::Plain,
        ];

        // 1. Computed record VIEW `[count |-> tag, m |-> x]` with explicit `view_layout`:
        //    `m`'s domain is IntKey (permuted by S_2), while `count` is Plain Int (unpermuted).
        let cfg_rec = "CONSTANTS\n  P = {1, 2}\nINIT Init\nNEXT Next\nVIEW RecView\nCHECK_DEADLOCK FALSE\n";
        let dir = tlx_testkit::TempDir::with_spec("view-layout-rec", spec, cfg_rec);
        let p = Program::load(&dir.join("ViewLayout.tla"), &[]).unwrap();
        let ip = Interp::new(p, tlx_front::cfg::parse_cfg(cfg_rec).unwrap()).unwrap();
        let mut m = InterpModel::new(ip).unwrap();
        let view_layout = ScalarsetLayout::Record(Box::from([
            (tlx_value::Sym::new("count"), ScalarsetLayout::Plain),
            (
                tlx_value::Sym::new("m"),
                ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) },
            ),
        ]))
        .normalize();
        // Structural derivation from `var_layouts` alone cannot synthesize a Record VIEW layout.
        assert!(m.view_scalarset_layout(&var_layouts).is_none());
        m.apply_symmetry_with_spec(
            int_swap.clone(),
            super::super::SymLayoutSpec { var_layouts: Some(var_layouts.clone()), view_layout: Some(view_layout.clone()) },
        )
        .unwrap();
        m.install_view_projection();
        assert_eq!(m.view_scalarset_layout(&var_layouts), Some(view_layout));

        let fn_10 =
            Value::Fcn(Arc::from(vec![(Value::Int(1), Value::Int(1)), (Value::Int(2), Value::Int(0))]), tlx_value::FcnDom::Enumerated);
        let fn_01 =
            Value::Fcn(Arc::from(vec![(Value::Int(1), Value::Int(0)), (Value::Int(2), Value::Int(1))]), tlx_value::FcnDom::Enumerated);
        let s1 = Arc::from([fn_10.clone(), Value::Int(2)]);
        let s2 = Arc::from([fn_01, Value::Int(2)]);
        let s_tag1 = Arc::from([fn_10, Value::Int(1)]);

        let v_expr = m.view.clone().unwrap();
        let p1 = m.projected_orbit(m.projected_value(&v_expr, &s1, 0).unwrap()).unwrap();
        let p2 = m.projected_orbit(m.projected_value(&v_expr, &s2, 0).unwrap()).unwrap();
        let p_tag1 = m.projected_orbit(m.projected_value(&v_expr, &s_tag1, 0).unwrap()).unwrap();
        assert_eq!(p1, p2, "symmetric concrete states must share canonical transformed VIEW value");
        assert_ne!(p1, p_tag1, "Plain `count` field must NOT be permuted by IntKey swap");
        assert_eq!(m.compute_fp(&s1, 0, None).unwrap(), m.compute_fp(&s2, 0, None).unwrap());
        assert_ne!(m.compute_fp(&s1, 0, None).unwrap(), m.compute_fp(&s_tag1, 0, None).unwrap());

        // 2. Explicit `view_layout = Some(ScalarsetLayout::Plain)` overrides `IntKey`-bearing `var_layouts`
        //    so plain integer summary `PlainView` is never permuted.
        let cfg_plain = "CONSTANTS\n  P = {1, 2}\nINIT Init\nNEXT Next\nVIEW PlainView\nCHECK_DEADLOCK FALSE\n";
        let dir2 = tlx_testkit::TempDir::with_spec("view-layout-plain", spec, cfg_plain);
        let p2_prog = Program::load(&dir2.join("ViewLayout.tla"), &[]).unwrap();
        let ip2 = Interp::new(p2_prog, tlx_front::cfg::parse_cfg(cfg_plain).unwrap()).unwrap();
        let mut m2 = InterpModel::new(ip2).unwrap();
        m2.apply_symmetry_with_spec(
            int_swap,
            super::super::SymLayoutSpec { var_layouts: Some(var_layouts.clone()), view_layout: Some(ScalarsetLayout::Plain) },
        )
        .unwrap();
        m2.install_view_projection();
        assert_eq!(m2.view_scalarset_layout(&var_layouts), Some(ScalarsetLayout::Plain));
        let pv = m2.projected_orbit(Value::Int(2)).unwrap();
        assert_eq!(pv, Value::Int(2), "Some(Plain) view_layout must keep plain Int VIEW value unpermuted");
    }
}

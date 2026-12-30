//! Composable [`ReductionPipeline`] and typed [`PreservedGuarantees`] schema
//! (`docs/reductions.md` §1.1), shared between `tlx-eval` and `tlx-cli`
//! (`ARCH-01`, `ARCH-02`).

use std::sync::Arc;

use super::{ProofCertKind, SymmetryCertificate};

/// Active automatically certified state-projection metadata installed on an
/// [`crate::model::InterpModel`], unifying projection-owned sidecars in one
/// scoped record (`CODE-03`, `CODE-12`).
#[derive(Clone, Debug, Default)]
pub struct InstalledProjection {
    pub ordered: Option<Arc<tlx_sema::optimize::OrderedPlan>>,
    pub view_layout: Option<tlx_value::ScalarsetLayout>,
    pub mathematical_counter_arithmetic: bool,
}

/// Checking scope preserved by a certified reduction stage
/// (`docs/reductions.md` §1.1, §3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReductionScope {
    /// Preserves safety checks only (invariants, action properties, deadlock,
    /// ASSUME, and POSTCONDITION).
    Safety,
    /// Preserves both safety and temporal/liveness checks.
    SafetyAndTemporal,
}

impl ReductionScope {
    /// Canonical `-stats json` `"scope"` string (`docs/usage.md` §6.3).
    pub const fn json_label(self) -> &'static str {
        match self {
            Self::Safety => "safety",
            Self::SafetyAndTemporal => "safety+liveness",
        }
    }

    /// Human-readable `Optimizations:` banner scope clause (`docs/usage.md` §6.3).
    pub const fn banner_text(self) -> &'static str {
        match self {
            Self::Safety => "safety checks only",
            Self::SafetyAndTemporal => "safety and liveness checks",
        }
    }

    /// Combine two scopes conservatively (temporal holds only when every stage
    /// preserves it).
    pub const fn intersect(self, other: Self) -> Self {
        match (self, other) {
            (Self::SafetyAndTemporal, Self::SafetyAndTemporal) => Self::SafetyAndTemporal,
            _ => Self::Safety,
        }
    }
}

/// Typed guarantee contract matching `docs/reductions.md` §1.1, shared between
/// `tlx-eval` and `tlx-cli`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PreservedGuarantees {
    /// Invariant, action-property, deadlock, ASSUME and POSTCONDITION verdicts match `-tlc`.
    pub v_safe: bool,
    /// Temporal-property verdicts match and every reported lasso witnesses the violation.
    pub v_live: bool,
    /// Every reported counterexample is a genuine behavior of the specification.
    pub cex: bool,
    /// Exhaustive search ("no violation found" means none exists up to fingerprint collision).
    pub complete: bool,
    /// Checking scope (`Safety` vs `SafetyAndTemporal`).
    pub scope: ReductionScope,
}

impl PreservedGuarantees {
    /// Standard safety-only certified reduction guarantees.
    pub const fn safety() -> Self {
        Self { v_safe: true, v_live: false, cex: true, complete: true, scope: ReductionScope::Safety }
    }

    /// Standard temporal + safety certified reduction guarantees.
    pub const fn safety_and_temporal() -> Self {
        Self { v_safe: true, v_live: true, cex: true, complete: true, scope: ReductionScope::SafetyAndTemporal }
    }

    /// Derive guarantees from an exhaustive [`ProofCertKind`].
    pub fn for_cert_kind(kind: ProofCertKind) -> Self {
        if kind.is_temporal() {
            Self::safety_and_temporal()
        } else {
            Self::safety()
        }
    }

    /// Combine two guarantee sets conservatively (conjunction across stages).
    pub const fn intersect(self, other: Self) -> Self {
        Self {
            v_safe: self.v_safe && other.v_safe,
            v_live: self.v_live && other.v_live,
            cex: self.cex && other.cex,
            complete: self.complete && other.complete,
            scope: self.scope.intersect(other.scope),
        }
    }

    /// Canonical `-stats json` `"preserved"` symbol list (`docs/reductions.md` §1.1),
    /// matching existing single-stage JSON bytes (`["V-safe","CEX"]` for safety
    /// and `["V-safe","V-live","CEX"]` for safety+liveness).
    pub fn json_symbols(&self) -> Vec<&'static str> {
        let mut syms = Vec::with_capacity(3);
        if self.v_safe {
            syms.push("V-safe");
        }
        if self.v_live {
            syms.push("V-live");
        }
        if self.cex {
            syms.push("CEX");
        }
        syms
    }
}

/// Mathematical-arithmetic caveat clause for a projection rule, or `None` when
/// checked machine arithmetic is preserved.
pub fn arithmetic_note_for_rule(rule: &'static str, mathematical_counter_arithmetic: bool) -> Option<&'static str> {
    match rule {
        "relative-age-projection" => Some("mathematical clock arithmetic"),
        "ordered-allocation-projection" => Some("mathematical allocation arithmetic"),
        "threshold-counter-projection" if mathematical_counter_arithmetic => Some("mathematical counter arithmetic"),
        _ => None,
    }
}

/// One certified reduction stage active in a [`ReductionPipeline`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AppliedReductionStage {
    /// Canonical rule name (e.g. `"phase-field-projection"`,
    /// `"tau-confluence-prioritization"`, `"keyed-symmetry"`).
    pub rule: &'static str,
    /// Rule-specific details (projected/omitted variables or fields, tau action
    /// names, or symmetry group text).
    pub details: Vec<String>,
    /// Checking scope preserved by this stage.
    pub scope: ReductionScope,
    /// Structured guarantee contract preserved by this stage.
    pub preserved: PreservedGuarantees,
    /// Optional mathematical-arithmetic caveat clause (without leading `"; "`),
    /// or `None` for checked machine arithmetic.
    pub arithmetic_note: Option<&'static str>,
    /// Connected Lean rule-IR certificate proving this stage.
    pub certificate: SymmetryCertificate,
}

impl AppliedReductionStage {
    /// Construct a stage whose `scope` and `preserved` guarantees derive
    /// directly from `certificate.kind`.
    pub fn new(rule: &'static str, details: Vec<String>, arithmetic_note: Option<&'static str>, certificate: SymmetryCertificate) -> Self {
        let preserved = PreservedGuarantees::for_cert_kind(certificate.kind);
        Self { rule, details, scope: preserved.scope, preserved, arithmetic_note, certificate }
    }

    /// Construct a stage with explicit [`PreservedGuarantees`] (ensuring
    /// `scope` matches `preserved.scope`).
    pub fn with_preserved(
        rule: &'static str,
        details: Vec<String>,
        preserved: PreservedGuarantees,
        arithmetic_note: Option<&'static str>,
        certificate: SymmetryCertificate,
    ) -> Self {
        Self { rule, details, scope: preserved.scope, preserved, arithmetic_note, certificate }
    }

    /// Whether this stage represents a standalone certified symmetry group.
    pub fn is_standalone_symmetry(&self) -> bool {
        self.rule == "keyed-symmetry"
    }

    /// Whether this stage uses mathematical (unbounded) counter arithmetic.
    pub fn uses_mathematical_counter_arithmetic(&self) -> bool {
        self.rule == "threshold-counter-projection" && self.arithmetic_note.is_some()
    }
}

/// Ordered sequence of certified reduction stages active on an [`InterpModel`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReductionPipeline {
    pub stages: Vec<AppliedReductionStage>,
}

impl ReductionPipeline {
    pub fn is_empty(&self) -> bool {
        self.stages.is_empty()
    }

    pub fn len(&self) -> usize {
        self.stages.len()
    }

    /// The primary (first) stage, if any.
    pub fn primary_stage(&self) -> Option<&AppliedReductionStage> {
        self.stages.first()
    }

    /// The first non-symmetry projection/POR stage, if any.
    pub fn primary_projection(&self) -> Option<&AppliedReductionStage> {
        self.stages.iter().find(|s| !s.is_standalone_symmetry())
    }

    /// Append an orthogonal certified reduction stage.
    pub fn push(&mut self, stage: AppliedReductionStage) {
        self.stages.push(stage);
    }

    /// Remove all recorded stages.
    pub fn clear(&mut self) {
        self.stages.clear();
    }

    /// Whether at least one stage's certificate covers the active symmetry group.
    pub fn covers_symmetry(&self) -> bool {
        self.stages.iter().any(|s| s.certificate.kind.covers_symmetry())
    }

    /// Whether the pipeline is non-empty and every stage preserves temporal
    /// checking (liveness).
    pub fn is_temporal(&self) -> bool {
        !self.stages.is_empty() && self.stages.iter().all(|s| s.certificate.kind.is_temporal() && s.preserved.v_live)
    }

    /// Whether any stage's certificate uses orbit-simulation semantics.
    pub fn is_orbit_simulation(&self) -> bool {
        self.stages.iter().any(|s| s.certificate.kind.is_orbit_simulation())
    }

    /// Conservative conjunction of guarantees across all stages, or `None` when
    /// no reduction stage is active.
    pub fn combined_preserved(&self) -> Option<PreservedGuarantees> {
        self.stages.iter().map(|s| s.preserved).reduce(PreservedGuarantees::intersect)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guarantees_and_scope_intersect_conservatively() {
        let safe = PreservedGuarantees::safety();
        assert_eq!(safe.scope, ReductionScope::Safety);
        assert_eq!(safe.scope.json_label(), "safety");
        assert_eq!(safe.scope.banner_text(), "safety checks only");
        assert_eq!(safe.json_symbols(), vec!["V-safe", "CEX"]);
        assert!(safe.complete);

        let temporal = PreservedGuarantees::safety_and_temporal();
        assert_eq!(temporal.scope, ReductionScope::SafetyAndTemporal);
        assert_eq!(temporal.scope.json_label(), "safety+liveness");
        assert_eq!(temporal.scope.banner_text(), "safety and liveness checks");
        assert_eq!(temporal.json_symbols(), vec!["V-safe", "V-live", "CEX"]);

        let mut pipe = ReductionPipeline::default();
        assert!(pipe.is_empty());
        assert_eq!(pipe.combined_preserved(), None);
        assert!(!pipe.is_temporal());

        pipe.push(AppliedReductionStage::new(
            "keyed-symmetry",
            vec!["Permutations(Proc)".into()],
            None,
            SymmetryCertificate::new(ProofCertKind::TemporalSymmetry, "-- temporal cert".into()),
        ));
        assert!(pipe.is_temporal());
        assert!(pipe.covers_symmetry());
        assert_eq!(pipe.combined_preserved(), Some(temporal));

        // Adding a safety-only stage conservatively narrows combined scope to Safety.
        pipe.push(AppliedReductionStage::new(
            "phase-field-projection",
            vec!["buf".into()],
            None,
            SymmetryCertificate::new(ProofCertKind::PhaseField, "-- phase cert".into()),
        ));
        assert_eq!(pipe.len(), 2);
        assert!(!pipe.is_temporal());
        assert_eq!(pipe.combined_preserved(), Some(safe));
        assert_eq!(pipe.primary_projection().map(|s| s.rule), Some("phase-field-projection"));
    }

    #[test]
    fn arithmetic_note_maps_only_mathematical_rules() {
        assert_eq!(arithmetic_note_for_rule("relative-age-projection", false), Some("mathematical clock arithmetic"));
        assert_eq!(arithmetic_note_for_rule("ordered-allocation-projection", false), Some("mathematical allocation arithmetic"));
        assert_eq!(arithmetic_note_for_rule("threshold-counter-projection", true), Some("mathematical counter arithmetic"));
        assert_eq!(arithmetic_note_for_rule("threshold-counter-projection", false), None);
        assert_eq!(arithmetic_note_for_rule("phase-field-projection", false), None);
    }
}

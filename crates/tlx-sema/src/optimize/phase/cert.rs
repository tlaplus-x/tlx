//! Lean certificate bodies: the shared unconstrained and constrained theorem
//! footers rendered by `OpenCert::finish`, plus automatic-symmetry dispatch.

use std::fmt::Write;
use tlx_front::cfg::Config;

use crate::hir::Expr;
use crate::Program;

use super::spec::{CertifiedSymmetry, CheckSpec, ProofCertificate, SymGroup, SymGroupKind, TemporalSpec};
use super::{choose_sym, compose, equiv_sym, liveness, msg_count, threshold};

/// Standard safety, stuttering, counterexample-lifting, and deadlock theorems
/// audited with `#print axioms` on every generated certificate.
pub(in crate::optimize) const STANDARD_AXIOMS: [&str; 5] =
    ["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"];

/// Structural shape of an open Lean certificate before finalization.
#[derive(Clone, Copy, Debug)]
pub(in crate::optimize::phase) enum CertKind {
    Standard { state_ty: &'static str, project_def: Option<&'static str>, include_erasure_cert: bool },
    ValidState,
    Composed { stage_prefix: &'static str, stage_project: &'static str, state_ty: &'static str, orbit_rel: &'static str },
    Confluence,
    SweepLine,
    StubbornPor,
    DerivedState,
}

/// An emitted Lean certificate body whose `TlxOptimization.<namespace>` section
/// remains open until its unconstrained theorem tail, optional constrained
/// theorems, and `.cfg` substitution or override obligations are appended
/// structurally and the namespace is closed once.
#[derive(Clone)]
pub(in crate::optimize::phase) struct OpenCert {
    body: String,
    extra_decls: String,
    extra_axioms: Vec<&'static str>,
    namespace: &'static str,
    constrained: bool,
    kind: CertKind,
}

impl OpenCert {
    pub(in crate::optimize::phase) fn standard(body: String, namespace: &'static str, state_ty: &'static str, constrained: bool) -> Self {
        Self {
            body,
            extra_decls: String::new(),
            extra_axioms: Vec::new(),
            namespace,
            constrained,
            kind: CertKind::Standard { state_ty, project_def: None, include_erasure_cert: false },
        }
    }

    pub(in crate::optimize::phase) fn valid_state(body: String, namespace: &'static str, constrained: bool) -> Self {
        Self { body, extra_decls: String::new(), extra_axioms: Vec::new(), namespace, constrained, kind: CertKind::ValidState }
    }

    pub(in crate::optimize::phase) fn composed(
        body: String,
        namespace: &'static str,
        constrained: bool,
        stage_prefix: &'static str,
        stage_project: &'static str,
        state_ty: &'static str,
        orbit_rel: &'static str,
    ) -> Self {
        Self {
            body,
            extra_decls: String::new(),
            extra_axioms: Vec::new(),
            namespace,
            constrained,
            kind: CertKind::Composed { stage_prefix, stage_project, state_ty, orbit_rel },
        }
    }

    pub(in crate::optimize::phase) fn confluence(
        body: String,
        decls: &str,
        extra_axioms: &[&'static str],
        namespace: &'static str,
        constrained: bool,
    ) -> Self {
        Self {
            body,
            extra_decls: decls.to_owned(),
            extra_axioms: extra_axioms.to_vec(),
            namespace,
            constrained,
            kind: CertKind::Confluence,
        }
    }

    pub(in crate::optimize::phase) fn sweepline(
        body: String,
        decls: &str,
        extra_axioms: &[&'static str],
        namespace: &'static str,
        constrained: bool,
    ) -> Self {
        Self { body, extra_decls: decls.to_owned(), extra_axioms: extra_axioms.to_vec(), namespace, constrained, kind: CertKind::SweepLine }
    }

    pub(in crate::optimize::phase) fn stubborn_por(
        body: String,
        decls: &str,
        extra_axioms: &[&'static str],
        namespace: &'static str,
        constrained: bool,
    ) -> Self {
        Self {
            body,
            extra_decls: decls.to_owned(),
            extra_axioms: extra_axioms.to_vec(),
            namespace,
            constrained,
            kind: CertKind::StubbornPor,
        }
    }

    pub(in crate::optimize::phase) fn derived(
        body: String,
        decls: &str,
        extra_axioms: &[&'static str],
        namespace: &'static str,
        constrained: bool,
    ) -> Self {
        Self {
            body,
            extra_decls: decls.to_owned(),
            extra_axioms: extra_axioms.to_vec(),
            namespace,
            constrained,
            kind: CertKind::DerivedState,
        }
    }

    /// Override the default `def project := (model sem).project` line on a
    /// `Standard` certificate.
    pub(in crate::optimize::phase) fn with_project(mut self, project_def: &'static str) -> Self {
        match &mut self.kind {
            CertKind::Standard { project_def: slot, .. } => *slot = Some(project_def),
            other => panic!("with_project requires CertKind::Standard, got {other:?}"),
        }
        self
    }

    /// Include `constrainedIntermediate` and `erasure_constrained_certificate`
    /// when a `Standard` erased-symmetry certificate is constrained.
    pub(in crate::optimize::phase) fn with_erasure_constrained(mut self) -> Self {
        match &mut self.kind {
            CertKind::Standard { include_erasure_cert, .. } => *include_erasure_cert = true,
            other => panic!("with_erasure_constrained requires CertKind::Standard, got {other:?}"),
        }
        self
    }

    /// Append family-specific definitions/theorems and extra `#print axioms`
    /// names emitted alongside the standard unconstrained footer.
    pub(in crate::optimize::phase) fn with_extra(mut self, decls: &str, axioms: &[&'static str]) -> Self {
        if !decls.is_empty() {
            ensure_newline(&mut self.extra_decls);
            self.extra_decls.push_str(decls);
        }
        self.extra_axioms.extend_from_slice(axioms);
        self
    }

    /// Render the unconstrained theorem footer, optional constrained theorems,
    /// invoke `append_obligations` to attach structured `.cfg` substitution or
    /// override obligations without post-hoc text splicing, and close the
    /// namespace once.
    pub(in crate::optimize::phase) fn finish(self, append_obligations: impl FnOnce(&mut String, CertKind, bool)) -> String {
        let mut out = self.body;
        ensure_newline(&mut out);
        push_unconstrained_footer(&mut out, self.kind, &self.extra_decls, &self.extra_axioms);
        if self.constrained {
            match self.kind {
                CertKind::Standard { include_erasure_cert, .. } => {
                    push_constrained_theorems(&mut out, include_erasure_cert, false);
                }
                CertKind::ValidState => {
                    push_constrained_theorems(&mut out, false, true);
                }
                CertKind::Composed { stage_prefix, stage_project, .. } => {
                    push_composed_constrained_theorems(&mut out, stage_prefix, stage_project);
                }
                CertKind::Confluence | CertKind::DerivedState => {}
                CertKind::SweepLine => {
                    push_sweepline_constrained_theorems(&mut out);
                }
                CertKind::StubbornPor => {
                    push_stubborn_por_constrained_theorems(&mut out);
                }
            }
        }
        append_obligations(&mut out, self.kind, self.constrained);
        writeln!(out, "end\nend TlxOptimization.{}", self.namespace).unwrap();
        out
    }
}

fn ensure_newline(out: &mut String) {
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
}

pub(in crate::optimize) fn push_print_axioms(out: &mut String, names: &[&str]) {
    for name in names {
        writeln!(out, "#print axioms {name}").unwrap();
    }
}

fn push_standard_five_theorems(out: &mut String, state_ty: &str) {
    writeln!(
        out,
        "theorem certificate : Certificate (before sem) (after sem) (project sem) :=\n\
         \x20 (model sem).certificate\n\
         theorem optimization_correct :\n\
         \x20 (∀ s, Reachable (before sem) s → (before sem).safe s) ↔\n\
         \x20 (∀ a, Reachable (after sem) a → (after sem).safe a) :=\n\
         \x20 (model sem).optimization_correct\n\
         theorem specification_correct :\n\
         \x20 (∀ s, Reachable (withStuttering (before sem)) s → (before sem).safe s) ↔\n\
         \x20 (∀ a, Reachable (withStuttering (after sem)) a → (after sem).safe a) :=\n\
         \x20 (model sem).specification_correct\n\
         theorem counterexample_lifts {{a}} (ha : Reachable (after sem) a) (bad : ¬ (after sem).safe a) :\n\
         \x20 ∃ s, Reachable (before sem) s ∧ project sem s = a ∧ ¬ (before sem).safe s :=\n\
         \x20 (model sem).counterexample_lifts ha bad\n\
         theorem deadlock_preserved (s : {state_ty}) :\n\
         \x20 (¬ ∃ t, (before sem).next s t) ↔ (¬ ∃ a, (after sem).next (project sem s) a) :=\n\
         \x20 (model sem).deadlock_preserved s"
    )
    .unwrap();
}

fn push_unconstrained_footer(out: &mut String, kind: CertKind, extra_decls: &str, extra_axioms: &[&str]) {
    match kind {
        CertKind::Standard { state_ty, project_def, .. } => {
            let proj = project_def.unwrap_or("def project := (model sem).project");
            writeln!(out, "def before := (model sem).concrete\ndef after := (model sem).reduced\n{proj}").unwrap();
            push_standard_five_theorems(out, state_ty);
            if !extra_decls.is_empty() {
                out.push_str(extra_decls);
                ensure_newline(out);
            }
            push_print_axioms(out, extra_axioms);
            push_print_axioms(out, &STANDARD_AXIOMS);
        }
        CertKind::ValidState => {
            out.push_str(
                "def rawBefore := (model sem).rawConcrete\n\
                 def before := (model sem).validConcrete\n\
                 def after := (model sem).reduced\n\
                 def project := (model sem).project\n\
                 theorem inductive_invariant (s : (model sem).RState) (hs : Reachable (rawBefore sem) s) :\n\
                 \x20 (model sem).valid s :=\n\
                 \x20 (model sem).inductive_invariant s hs\n\
                 theorem certificate : Certificate (before sem) (after sem) (project sem) :=\n\
                 \x20 (model sem).certificate\n\
                 theorem optimization_correct :\n\
                 \x20 (∀ s, Reachable (rawBefore sem) s → (rawBefore sem).safe s) ↔\n\
                 \x20 (∀ a, Reachable (after sem) a → (after sem).safe a) :=\n\
                 \x20 (model sem).optimization_correct\n\
                 theorem specification_correct :\n\
                 \x20 (∀ s, Reachable (withStuttering (rawBefore sem)) s → (rawBefore sem).safe s) ↔\n\
                 \x20 (∀ a, Reachable (withStuttering (after sem)) a → (after sem).safe a) :=\n\
                 \x20 (model sem).specification_correct\n\
                 theorem counterexample_lifts {a} (ha : Reachable (after sem) a) (bad : ¬ (after sem).safe a) :\n\
                 \x20 ∃ s : (model sem).ValidState, Reachable (rawBefore sem) s.val ∧ project sem s = a ∧ ¬ (rawBefore sem).safe s.val :=\n\
                 \x20 (model sem).counterexample_lifts ha bad\n\
                 theorem deadlock_preserved (s : (model sem).ValidState) :\n\
                 \x20 (¬ ∃ t, (rawBefore sem).next s.val t) ↔ (¬ ∃ a, (after sem).next (project sem s) a) :=\n\
                 \x20 (model sem).deadlock_preserved s\n\
                 theorem orbit_key_equivalent (s t : (model sem).ValidState) :\n\
                 \x20 project sem s = project sem t ↔ (model sem).Orbit s t :=\n\
                 \x20 (model sem).orbit_key_equivalent s t\n",
            );
            if !extra_decls.is_empty() {
                out.push_str(extra_decls);
                ensure_newline(out);
            }
            push_print_axioms(out, extra_axioms);
            push_print_axioms(out, &["inductive_invariant", "orbit_key_equivalent"]);
            push_print_axioms(out, &STANDARD_AXIOMS);
        }
        CertKind::Composed { stage_prefix, stage_project, state_ty, orbit_rel } => {
            writeln!(
                out,
                "def before := (model sem).concrete\n\
                 def intermediate := (model sem).intermediate\n\
                 def {stage_project} := (model sem).{stage_project}\n\
                 def symProject := (model sem).symProject\n\
                 def after := (model sem).reduced\n\
                 def project := (model sem).project\n\
                 theorem {stage_prefix}_certificate : Certificate (before sem) (intermediate sem) ({stage_project} sem) :=\n\
                 \x20 (model sem).{stage_prefix}_certificate\n\
                 theorem symmetry_certificate : Certificate (intermediate sem) (after sem) (symProject sem) :=\n\
                 \x20 (model sem).symmetry_certificate"
            )
            .unwrap();
            push_standard_five_theorems(out, state_ty);
            writeln!(
                out,
                "theorem orbit_key_equivalent (s t : {state_ty}) :\n\
                 \x20 project sem s = project sem t ↔ (model sem).{orbit_rel} ({stage_project} sem s) ({stage_project} sem t) :=\n\
                 \x20 (model sem).orbit_key_equivalent s t"
            )
            .unwrap();
            if !extra_decls.is_empty() {
                out.push_str(extra_decls);
                ensure_newline(out);
            }
            writeln!(out, "#print axioms {stage_prefix}_certificate").unwrap();
            push_print_axioms(out, extra_axioms);
            push_print_axioms(out, &["symmetry_certificate", "orbit_key_equivalent"]);
            push_print_axioms(out, &STANDARD_AXIOMS);
        }
        CertKind::Confluence | CertKind::SweepLine | CertKind::StubbornPor | CertKind::DerivedState => {
            if !extra_decls.is_empty() {
                out.push_str(extra_decls);
                ensure_newline(out);
            }
            push_print_axioms(out, extra_axioms);
            push_print_axioms(out, &STANDARD_AXIOMS);
        }
    }
}

/// Standard constrained safety, counterexample-lifting, and deadlock theorems
/// audited with `#print axioms` whenever a certificate has `.cfg` constraints or
/// action/init properties.
pub(in crate::optimize::phase) const CONSTRAINED_AXIOMS: [&str; 5] = [
    "constrained_certificate",
    "constrained_optimization_correct",
    "constrained_init_counterexample_lifts",
    "constrained_step_counterexample_lifts",
    "admitted_deadlock_preserved",
];

/// Shared standalone Lean declarations for `PipelineRule.Application`-backed
/// reachable-system models (`DerivedStateRule`, `MessageCountRule`).
pub(in crate::optimize::phase) const REACHABLE_MODEL_BASE_DECLS: &str = "\
def rawBefore := (model sem).concrete
def rawAfter := (model sem).reduced
def rawProject := (model sem).project
def before := reachableSystem (rawBefore sem)
def after := reachableSystem (rawAfter sem)
def project := (model sem).reachProject
theorem certificate : Certificate (before sem) (after sem) (project sem) :=
  (model sem).certificate
theorem optimization_correct :
  (∀ s, Reachable (rawBefore sem) s → (rawBefore sem).safe s) ↔
  (∀ a, Reachable (rawAfter sem) a → (rawAfter sem).safe a) :=
  (model sem).optimization_correct
theorem specification_correct :
  (∀ s, Reachable (withStuttering (rawBefore sem)) s → (rawBefore sem).safe s) ↔
  (∀ a, Reachable (withStuttering (rawAfter sem)) a → (rawAfter sem).safe a) :=
  (model sem).specification_correct
theorem counterexample_lifts {a} (ha : Reachable (rawAfter sem) a) (bad : ¬ (rawAfter sem).safe a) :
  ∃ s, Reachable (rawBefore sem) s ∧ rawProject sem s = a ∧ ¬ (rawBefore sem).safe s :=
  (model sem).counterexample_lifts ha bad
theorem deadlock_preserved (s : {x // Reachable (rawBefore sem) x}) :
  (¬ ∃ t, (rawBefore sem).next s.val t) ↔ (¬ ∃ a, (rawAfter sem).next (rawProject sem s.val) a) :=
  (model sem).deadlock_preserved s
";

/// Shared standalone constrained Lean declarations for
/// `PipelineRule.reachableConstrainedSystem`-backed models.
pub(in crate::optimize::phase) const REACHABLE_MODEL_CONSTRAINED_DECLS: &str = "\
def rawConstrainedBefore := (model sem).constrainedConcrete
def rawConstrainedAfter := (model sem).constrainedReduced
def constrainedBefore := reachableConstrainedSystem (rawConstrainedBefore sem)
def constrainedAfter := reachableConstrainedSystem (rawConstrainedAfter sem)
theorem constrained_certificate :
  ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) :=
  (model sem).constrained_certificate
theorem constrained_optimization_correct :
  ConstrainedSafe (rawConstrainedBefore sem) ↔ ConstrainedSafe (rawConstrainedAfter sem) :=
  (model sem).constrained_optimization_correct
theorem constrained_init_counterexample_lifts {a}
  (ha : (rawConstrainedAfter sem).initial a)
  (bad : ¬ ((rawConstrainedAfter sem).safe a ∧ (rawConstrainedAfter sem).initSafe a)) :
  ∃ s, (rawConstrainedBefore sem).initial s ∧ rawProject sem s = a ∧
    ¬ ((rawConstrainedBefore sem).safe s ∧ (rawConstrainedBefore sem).initSafe s) :=
  (model sem).constrained_init_counterexample_lifts ha bad
theorem constrained_step_counterexample_lifts {a b}
  (ha : AdmittedReachable (rawConstrainedAfter sem) a)
  (hab : (rawConstrainedAfter sem).next a b)
  (bad : ¬ ((rawConstrainedAfter sem).safe b ∧ (rawConstrainedAfter sem).actionSafe a b)) :
  ∃ s t, AdmittedReachable (rawConstrainedBefore sem) s ∧ (rawConstrainedBefore sem).next s t ∧
    rawProject sem s = a ∧ rawProject sem t = b ∧
    ¬ ((rawConstrainedBefore sem).safe t ∧ (rawConstrainedBefore sem).actionSafe s t) :=
  (model sem).constrained_step_counterexample_lifts ha hab bad
theorem admitted_deadlock_preserved :
  (∃ s, AdmittedReachable (rawConstrainedBefore sem) s ∧ ¬ ∃ t, (rawConstrainedBefore sem).next s t) ↔
  (∃ a, AdmittedReachable (rawConstrainedAfter sem) a ∧ ¬ ∃ b, (rawConstrainedAfter sem).next a b) :=
  (model sem).admitted_deadlock_preserved
";

/// Emit the four standard constrained safety, counterexample-lifting, and
/// admitted-deadlock corollaries deriving from `constrained_certificate sem`.
pub(in crate::optimize::phase) fn push_constrained_corollaries(out: &mut String) {
    out.push_str(
        "theorem constrained_optimization_correct :\n\
         \x20 ConstrainedSafe (constrainedBefore sem) ↔ ConstrainedSafe (constrainedAfter sem) :=\n\
         \x20 TlxOptimization.constrained_safety_iff (constrained_certificate sem)\n\
         theorem constrained_init_counterexample_lifts {a}\n\
         \x20 (ha : (constrainedAfter sem).initial a)\n\
         \x20 (bad : ¬ ((constrainedAfter sem).safe a ∧ (constrainedAfter sem).initSafe a)) :\n\
         \x20 ∃ s, (constrainedBefore sem).initial s ∧ project sem s = a ∧\n\
         \x20   ¬ ((constrainedBefore sem).safe s ∧ (constrainedBefore sem).initSafe s) :=\n\
         \x20 TlxOptimization.constrained_init_counterexample_lifts (constrained_certificate sem) ha bad\n\
         theorem constrained_step_counterexample_lifts {a b}\n\
         \x20 (ha : AdmittedReachable (constrainedAfter sem) a)\n\
         \x20 (hab : (constrainedAfter sem).next a b)\n\
         \x20 (bad : ¬ ((constrainedAfter sem).safe b ∧ (constrainedAfter sem).actionSafe a b)) :\n\
         \x20 ∃ s t, AdmittedReachable (constrainedBefore sem) s ∧ (constrainedBefore sem).next s t ∧\n\
         \x20   project sem s = a ∧ project sem t = b ∧\n\
         \x20   ¬ ((constrainedBefore sem).safe t ∧ (constrainedBefore sem).actionSafe s t) :=\n\
         \x20 TlxOptimization.constrained_step_counterexample_lifts (constrained_certificate sem) ha hab bad\n\
         theorem admitted_deadlock_preserved :\n\
         \x20 (∃ s, AdmittedReachable (constrainedBefore sem) s ∧ ¬ ∃ t, (constrainedBefore sem).next s t) ↔\n\
         \x20 (∃ a, AdmittedReachable (constrainedAfter sem) a ∧ ¬ ∃ b, (constrainedAfter sem).next a b) :=\n\
         \x20 TlxOptimization.constrained_deadlock_iff (constrained_certificate sem)\n",
    );
}

fn push_common_constrained_theorems(out: &mut String, cert_proof: &str) {
    writeln!(
        out,
        "theorem constrained_certificate :\n\
         \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) :=\n\
         \x20 {cert_proof}"
    )
    .unwrap();
    push_constrained_corollaries(out);
}

fn push_composed_constrained_theorems(out: &mut String, stage_prefix: &str, stage_project: &str) {
    writeln!(
        out,
        "def constrainedBefore := (model sem).constrainedConcrete\n\
         def constrainedIntermediate := (model sem).constrainedIntermediate\n\
         def constrainedAfter := (model sem).constrainedReduced\n\
         theorem {stage_prefix}_constrained_certificate :\n\
         \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedIntermediate sem) ({stage_project} sem) :=\n\
         \x20 (model sem).{stage_prefix}_constrained_certificate\n\
         theorem symmetry_constrained_certificate :\n\
         \x20 ConstrainedCertificate (constrainedIntermediate sem) (constrainedAfter sem) (symProject sem) :=\n\
         \x20 (model sem).symmetry_constrained_certificate"
    )
    .unwrap();
    push_common_constrained_theorems(out, "(model sem).constrained_certificate");
    writeln!(out, "#print axioms {stage_prefix}_constrained_certificate\n#print axioms symmetry_constrained_certificate").unwrap();
    push_print_axioms(out, &CONSTRAINED_AXIOMS);
}

fn push_sweepline_constrained_theorems(out: &mut String) {
    out.push_str(
        "def constrainedBefore := (model sem).constrainedConcrete\n\
         def constrainedAfter := (model sem).constrainedConcrete\n",
    );
    push_common_constrained_theorems(out, "identity_constrained_certificate (constrainedBefore sem)");
    out.push_str(
        "theorem admitted_no_regress (s t : (model sem).PState)\n\
         \x20 (hr : AdmittedReachable (constrainedBefore sem) s) (hnext : (constrainedBefore sem).next s t) :\n\
         \x20 progress sem s ≤ progress sem t :=\n\
         \x20 TlxOptimization.SweepLineRule.admitted_no_regress (sweepline_certificate sem) hr hnext\n\
         theorem admitted_stratum_closed_unreachable (p : Nat) (s t : (model sem).PState)\n\
         \x20 (hr : AdmittedReachable (constrainedBefore sem) s) (hp : progress sem s ≥ p)\n\
         \x20 (hpath : ReachableFrom (constrainedBefore sem).toSystem s t) :\n\
         \x20 progress sem t ≥ p :=\n\
         \x20 TlxOptimization.SweepLineRule.admitted_stratum_closed_unreachable (sweepline_certificate sem) p hr hp hpath\n",
    );
    push_print_axioms(out, &["admitted_no_regress", "admitted_stratum_closed_unreachable"]);
    push_print_axioms(out, &CONSTRAINED_AXIOMS);
}

fn push_stubborn_por_constrained_theorems(out: &mut String) {
    out.push_str(
        "def constrainedBefore := (model sem).constrainedConcrete\n\
         def constrainedAfter := (model sem).constrainedConcrete\n",
    );
    push_common_constrained_theorems(out, "(model sem).identity_constrained_certificate");
    out.push_str(
        "theorem constrained_sleep_sets_preserve_reachable_and_deadlock\n\
         \x20 {R : (model sem).MState → Prop} {sleep : (model sem).MState → Fin ActCount → Prop}\n\
         \x20 {ord : (model sem).MState → Fin ActCount → Nat}\n\
         \x20 (hc : (model sem).ConstrainedSleepClosed R sleep ord) :\n\
         \x20 (∀ s, AdmittedReachable (constrainedBefore sem) s → R s) ∧\n\
         \x20 (ConstrainedSafe (constrainedBefore sem) ↔\n\
         \x20   ((∀ s, (constrainedBefore sem).initial s → (constrainedBefore sem).safe s ∧ (constrainedBefore sem).initSafe s) ∧\n\
         \x20    (∀ s a t, R s → AdmittedReachable (constrainedBefore sem) s → ¬ sleep s a →\n\
         \x20       (model sem).actionStep a s t → (constrainedBefore sem).safe t ∧ (constrainedBefore sem).actionSafe s t))) ∧\n\
         \x20 (∀ s, AdmittedReachable (constrainedBefore sem) s →\n\
         \x20   ((¬ ∃ t, (constrainedBefore sem).next s t) ↔\n\
         \x20    (¬ ∃ a t, ¬ sleep s a ∧ (model sem).actionStep a s t) ∧\n\
         \x20    (¬ ∃ a t, sleep s a ∧ (model sem).actionStep a s t))) :=\n\
         \x20 (model sem).constrained_sleep_sets_preserve_reachable_and_deadlock hc\n\
         theorem constrained_stubborn_gsea_preserves_safety_and_deadlock\n\
         \x20 {Q : Type} {abs : ConstrainedSystem Q} {proj : (model sem).MState → Q}\n\
         \x20 {cert : ConstrainedCertificate (constrainedBefore sem) abs proj}\n\
         \x20 {R : Q → Prop} {rep : Q → (model sem).MState} {T : (model sem).MState → Fin ActCount → Prop}\n\
         \x20 {rank : Q → Nat} {maxRank : Nat}\n\
         \x20 (hg : (model sem).ConstrainedGseaClosed abs proj cert R rep T rank maxRank) :\n\
         \x20 (ConstrainedSafe (constrainedBefore sem) ↔\n\
         \x20   ((∀ s, (constrainedBefore sem).initial s → (constrainedBefore sem).safe s ∧ (constrainedBefore sem).initSafe s) ∧\n\
         \x20    (∀ q a t, R q → T (rep q) a → (model sem).actionStep a (rep q) t →\n\
         \x20       (constrainedBefore sem).safe t ∧ (constrainedBefore sem).actionSafe (rep q) t))) ∧\n\
         \x20 ((∃ s, AdmittedReachable (constrainedBefore sem) s ∧ ¬ ∃ t, (constrainedBefore sem).next s t) ↔\n\
         \x20  (∃ q, R q ∧ ¬ ∃ a t, T (rep q) a ∧ (model sem).actionStep a (rep q) t)) :=\n\
         \x20 (model sem).constrained_stubborn_gsea_preserves_safety_and_deadlock hg\n\
         theorem constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock\n\
         \x20 {Q : Type} {abs : ConstrainedSystem Q} {proj : (model sem).MState → Q}\n\
         \x20 {cert : ConstrainedCertificate (constrainedBefore sem) abs proj}\n\
         \x20 {R : Q → Prop} {rep : Q → (model sem).MState}\n\
         \x20 {T : (model sem).MState → Fin ActCount → Prop}\n\
         \x20 {expanded : Q → Fin ActCount → Prop}\n\
         \x20 {sleep : Q → Fin ActCount → Prop}\n\
         \x20 {ord : Q → Fin ActCount → Nat}\n\
         \x20 {rank : Q → Nat} {maxRank : Nat}\n\
         \x20 (hc : (model sem).ConstrainedCombinedPorClosed abs proj cert R rep T expanded sleep ord rank maxRank) :\n\
         \x20 (ConstrainedSafe (constrainedBefore sem) ↔\n\
         \x20   ((∀ s, (constrainedBefore sem).initial s → (constrainedBefore sem).safe s ∧ (constrainedBefore sem).initSafe s) ∧\n\
         \x20    (∀ q a t, R q → expanded q a → (model sem).actionStep a (rep q) t →\n\
         \x20       (constrainedBefore sem).safe t ∧ (constrainedBefore sem).actionSafe (rep q) t))) ∧\n\
         \x20 ((∃ s, AdmittedReachable (constrainedBefore sem) s ∧ ¬ ∃ t, (constrainedBefore sem).next s t) ↔\n\
         \x20  (∃ q, R q ∧\n\
         \x20    (¬ ∃ a t, expanded q a ∧ (model sem).actionStep a (rep q) t) ∧\n\
         \x20    (¬ ∃ a t, sleep q a ∧ (model sem).actionStep a (rep q) t))) :=\n\
         \x20 (model sem).constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock hc\n",
    );
    push_print_axioms(
        out,
        &[
            "constrained_sleep_sets_preserve_reachable_and_deadlock",
            "constrained_stubborn_gsea_preserves_safety_and_deadlock",
            "constrained_combined_stubborn_sleep_gsea_preserves_safety_and_deadlock",
        ],
    );
    push_print_axioms(out, &CONSTRAINED_AXIOMS);
}

fn push_constrained_theorems(out: &mut String, include_erasure_cert: bool, is_choose: bool) {
    if is_choose {
        out.push_str(
            "def rawConstrainedBefore := (model sem).rawConstrained\n\
             def constrainedBefore := (model sem).validConstrained\n\
             def constrainedAfter := (model sem).constrainedReduced\n\
             theorem constrained_certificate :\n\
             \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedAfter sem) (project sem) :=\n\
             \x20 (model sem).constrained_certificate\n\
             theorem constrained_optimization_correct :\n\
             \x20 ConstrainedSafe (rawConstrainedBefore sem) ↔ ConstrainedSafe (constrainedAfter sem) :=\n\
             \x20 (model sem).constrained_optimization_correct\n\
             theorem constrained_init_counterexample_lifts {a}\n\
             \x20 (ha : (constrainedAfter sem).initial a)\n\
             \x20 (bad : ¬ ((constrainedAfter sem).safe a ∧ (constrainedAfter sem).initSafe a)) :\n\
             \x20 ∃ s : (model sem).ValidState, (rawConstrainedBefore sem).initial s.val ∧ project sem s = a ∧\n\
             \x20   ¬ ((rawConstrainedBefore sem).safe s.val ∧ (rawConstrainedBefore sem).initSafe s.val) :=\n\
             \x20 (model sem).constrained_init_counterexample_lifts ha bad\n\
             theorem constrained_step_counterexample_lifts {a b}\n\
             \x20 (ha : AdmittedReachable (constrainedAfter sem) a)\n\
             \x20 (hab : (constrainedAfter sem).next a b)\n\
             \x20 (bad : ¬ ((constrainedAfter sem).safe b ∧ (constrainedAfter sem).actionSafe a b)) :\n\
             \x20 ∃ s t : (model sem).ValidState, AdmittedReachable (rawConstrainedBefore sem) s.val ∧ (rawConstrainedBefore sem).next s.val t.val ∧\n\
             \x20   project sem s = a ∧ project sem t = b ∧\n\
             \x20   ¬ ((rawConstrainedBefore sem).safe t.val ∧ (rawConstrainedBefore sem).actionSafe s.val t.val) :=\n\
             \x20 (model sem).constrained_step_counterexample_lifts ha hab bad\n\
             theorem admitted_deadlock_preserved :\n\
             \x20 (∃ s : (model sem).RState, AdmittedReachable (rawConstrainedBefore sem) s ∧ ¬ ∃ t : (model sem).RState, (rawConstrainedBefore sem).next s t) ↔\n\
             \x20 (∃ a, AdmittedReachable (constrainedAfter sem) a ∧ ¬ ∃ b, (constrainedAfter sem).next a b) :=\n\
             \x20 (model sem).admitted_deadlock_preserved\n",
        );
        push_print_axioms(out, &CONSTRAINED_AXIOMS);
    } else {
        out.push_str(
            "def constrainedBefore := (model sem).constrainedConcrete\n\
             def constrainedAfter := (model sem).constrainedReduced\n",
        );
        if include_erasure_cert {
            out.push_str(
                "def constrainedIntermediate := (model sem).erased.constrainedConcrete\n\
                 theorem erasure_constrained_certificate :\n\
                 \x20 ConstrainedCertificate (constrainedBefore sem) (constrainedIntermediate sem) (erase sem) :=\n\
                 \x20 (model sem).erasure_constrained_certificate\n",
            );
        }
        push_common_constrained_theorems(out, "(model sem).constrained_certificate");
        if include_erasure_cert {
            out.push_str("#print axioms erasure_constrained_certificate\n");
        }
        push_print_axioms(out, &CONSTRAINED_AXIOMS);
    }
}

/// Generate a connected Lean symmetry certificate covering invariants, init properties,
/// constraints, action constraints, and action properties for typed `Model` / `Str` / `Int`
/// groups, returning the certified per-variable [`super::ScalarsetLayout`] whenever any
/// `SymGroupKind::Int` group is present and using `oracle` when provided to evaluate closed
/// constant subexpressions via `tlx-eval`.
pub fn symmetry_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    oracle: Option<&dyn equiv_sym::ConstOracle>,
) -> Option<CertifiedSymmetry> {
    equiv_sym::symmetry_certificate_with_typed_groups_and_layout_with_oracle(program, cfg, init, next, spec, groups, oracle).or_else(|| {
        if groups.iter().any(|g| g.kind == SymGroupKind::Int) {
            return None;
        }
        choose_sym::choose_symmetry_certificate_with_typed_groups(program, cfg, init, next, spec, groups).map(|c| CertifiedSymmetry {
            kind: c.kind,
            certificate: c.lean,
            var_layouts: None,
            view_layout: None,
        })
    })
}

/// Certify a structural projection followed by symmetry covering invariants,
/// init properties, constraints, action constraints, and action properties for
/// `Model`, opaque `Str`, and sort-separated `Int` scalarset groups:
/// unobserved-variable erasure (`ErasedEquivCertificate`), phase-dependent field
/// masking (`FieldSymCertificate`), or in-place threshold-counter saturation
/// (`ThresholdSymCertificate`), returning per-variable [`super::ScalarsetLayout`]s
/// whenever any `SymGroupKind::Int` group is present.
#[allow(clippy::too_many_arguments)]
pub fn symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    view: &Expr,
    oracle: Option<&dyn equiv_sym::ConstOracle>,
) -> Option<CertifiedSymmetry> {
    equiv_sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        program, cfg, init, next, spec, groups, view, oracle,
    )
    .or_else(|| {
        liveness::sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            program, cfg, init, next, spec, groups, view, oracle,
        )
    })
    .or_else(|| {
        threshold::sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            program, cfg, init, next, spec, groups, view, oracle,
        )
    })
    .or_else(|| {
        compose::sym::symmetry_sequential_projection_certificate_with_typed_groups_and_layout_with_oracle(
            program, cfg, init, next, spec, groups, view, oracle,
        )
    })
    .or_else(|| {
        msg_count::sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            program, cfg, init, next, spec, groups, view, oracle,
        )
    })
}

/// Certify a temporal structural projection followed by equivariant temporal
/// symmetry (`MessageCountSymCertificate`) for `Model`, opaque `Str`, and
/// sort-separated `Int` scalarset groups, returning concrete per-variable
/// [`super::ScalarsetLayout`]s and the projected `VIEW` layout whenever any
/// `SymGroupKind::Int` group is present.
#[allow(clippy::too_many_arguments)]
pub fn temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    groups: &[SymGroup],
    view: &Expr,
    oracle: Option<&dyn equiv_sym::ConstOracle>,
) -> Option<CertifiedSymmetry> {
    msg_count::sym::temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        program, cfg, init, next, spec, temporal, groups, view, oracle,
    )
}

/// Certify a structural projection followed by symmetry covering invariants,
/// init properties, constraints, action constraints, and action properties for
/// `Model`, opaque `Str`, and sort-separated `Int` scalarset groups.
pub fn symmetry_projection_certificate_with_typed_groups(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    view: &Expr,
) -> Option<ProofCertificate> {
    symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(program, cfg, init, next, spec, groups, view, None)
        .map(|c| ProofCertificate::new(c.kind, c.certificate))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::{ExprKind, OpRef, RootSymbol, VarId};
    use tlx_front::cfg::parse_cfg;

    #[test]
    fn str_groups_certified_across_sym_and_composed_emitters() {
        let spec = r#"---- MODULE StrCerts ----
CONSTANTS K
VARIABLES x, dead
Init == x \in K /\ dead = 0
Next == x' \in K /\ dead' = dead
Inv == x \in K
====
"#;
        let cfg = parse_cfg("CONSTANTS K = {\"k1\", \"k2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
        let dir = tlx_testkit::TempDir::new("str-certs");
        let path = dir.write("StrCerts.tla", spec);
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        let mut resolve = |name: &str| {
            let Some(RootSymbol::Def(id)) = p.lookup_root(name) else { panic!("missing {name}") };
            Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
        };
        let init = resolve("Init");
        let next = resolve("Next");
        let inv = [resolve("Inv")];
        let view = Expr::new(ExprKind::Tuple(vec![Expr::new(ExprKind::Var(VarId(0)), p.vars[0].span)]), init.span);
        let check = CheckSpec::invariants_only(&inv);
        let str_groups = [SymGroup::str(vec!["k1".into(), "k2".into()])];

        let equiv_cert = equiv_sym::symmetry_certificate_with_typed_groups(&p, &cfg, &init, &next, check, &str_groups)
            .expect("EquivSym should certify Str groups");
        assert!(equiv_cert.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));

        let erased_equiv_cert = equiv_sym::symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
            &p,
            &cfg,
            &init,
            &next,
            check,
            &str_groups,
            &view,
            None,
        )
        .expect("ErasedEquiv should certify Str groups")
        .certificate;
        assert!(erased_equiv_cert.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"));

        let dispatched = symmetry_certificate_with_typed_groups_and_layout_with_oracle(&p, &cfg, &init, &next, check, &str_groups, None)
            .expect("top-level typed dispatch should certify Str groups")
            .certificate;
        assert!(dispatched.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));

        let dispatched_proj = symmetry_projection_certificate_with_typed_groups(&p, &cfg, &init, &next, check, &str_groups, &view)
            .expect("top-level typed projection dispatch should certify Str groups");
        assert!(dispatched_proj.contains("namespace TlxOptimization.GeneratedErasedEquivSymmetry"));
    }

    #[test]
    fn open_cert_renders_all_footer_shapes() {
        let cases: &[(&str, OpenCert, &[&str])] = &[
            (
                "standard",
                OpenCert::standard("def model := ()".into(), "GeneratedStd", "MyState", true)
                    .with_project("def project := customProj")
                    .with_erasure_constrained()
                    .with_extra("theorem extra_thm : True := trivial", &["extra_thm"]),
                &[
                    "def project := customProj\n",
                    "theorem deadlock_preserved (s : MyState) :",
                    "theorem extra_thm : True := trivial\n",
                    "#print axioms extra_thm\n",
                    "#print axioms deadlock_preserved\n",
                    "#print axioms erasure_constrained_certificate\n",
                    "#print axioms admitted_deadlock_preserved\n",
                    "end\nend TlxOptimization.GeneratedStd\n",
                ],
            ),
            (
                "valid_state",
                OpenCert::valid_state("def model := ()\n".into(), "GeneratedValid", true)
                    .with_extra("theorem generators_valid : True := trivial\n", &["generators_valid"]),
                &[
                    "def rawBefore := (model sem).rawConcrete\n",
                    "theorem inductive_invariant",
                    "#print axioms generators_valid\n",
                    "#print axioms orbit_key_equivalent\n",
                    "def rawConstrainedBefore := (model sem).rawConstrained\n",
                    "end\nend TlxOptimization.GeneratedValid\n",
                ],
            ),
            (
                "composed",
                OpenCert::composed(
                    "def model := ()\n".into(),
                    "GeneratedComp",
                    true,
                    "field",
                    "fieldProject",
                    "(model sem).FState",
                    "FieldOrbit",
                ),
                &[
                    "def intermediate := (model sem).intermediate\n",
                    "theorem field_certificate :",
                    "(model sem).FieldOrbit (fieldProject sem s) (fieldProject sem t)",
                    "#print axioms field_certificate\n",
                    "#print axioms field_constrained_certificate\n",
                    "end\nend TlxOptimization.GeneratedComp\n",
                ],
            ),
            (
                "confluence",
                OpenCert::confluence("def model := ()\n".into(), "def before := ()\n", &["extra_conf"], "GeneratedConf", false),
                &[
                    "def before := ()\n",
                    "#print axioms extra_conf\n",
                    "#print axioms certificate\n",
                    "end\nend TlxOptimization.GeneratedConf\n",
                ],
            ),
        ];
        for (name, cert, needles) in cases {
            let rendered = cert.clone().finish(|_, _, _| {});
            for needle in *needles {
                assert!(rendered.contains(needle), "{name}: missing {needle:?} in:\n{rendered}");
            }
        }
    }
}

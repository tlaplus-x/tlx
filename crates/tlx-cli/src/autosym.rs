//! CLI adapter for automatic symmetry and `-optimize` state reduction
//! (`tlx_eval::model::autosym`): translates CLI arguments into
//! [`ReductionOptions`], flushes `-stats` phase timings and section text,
//! emits mandatory Lean certificates via [`crate::proofs::emit_pipeline`], and
//! formats user-facing optimization and suggestion messages from
//! [`ReductionPipeline`].

use std::process::ExitCode;

use tlx_base::format::{self, JsonNewline};
pub use tlx_eval::model::autosym::Applied;
use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions, ReductionReport};
use tlx_eval::model::{AppliedReductionStage, InterpModel, PreservedGuarantees, ReductionPipeline};

use crate::args::Args;
use crate::out::{self, code};
use crate::stats;

/// Run automatic symmetry and `-optimize` state projection for this check
/// (`docs/usage.md` sections 6.2 and 6.3): under `-tlc` print the suggestion;
/// in default mode apply the certified reduction when allowed, write the Lean
/// certificate(s), and label the run. Returns an internal error (exit 101) if
/// the bounded cross-check finds a witness against a proven symmetry.
pub fn run(model: &mut InterpModel, a: &Args) -> Result<Option<Applied>, ExitCode> {
    if a.checksymmetry {
        return Ok(None);
    }
    if a.simulate.is_some() || a.continue_on_violation || !model.has_behavior {
        if !a.tlc {
            let empty = ReductionPipeline::default();
            if a.optimize {
                crate::proofs::emit_pipeline(model, a.proofdir.as_deref(), &empty)?;
            }
            emit_labels(&empty, None, None);
        }
        return Ok(None);
    }
    let forced_env = tlx_base::knobs::Env::process().string_or_default("TLX_AUTOSYM_FORCE");
    let forced: Vec<String> = forced_env.split(',').map(str::trim).filter(|n| !n.is_empty()).map(str::to_owned).collect();
    let skip_explorer_reductions = (!a.compile && a.dump.is_some()) || a.recover.is_some() || a.coverage.is_some();
    let opts = ReductionOptions {
        tlc: a.tlc,
        noautosymmetry: a.noautosymmetry,
        noproject: a.noproject,
        optimize: a.optimize,
        skip_explorer_reductions,
        forced,
    };

    let outcome = match autosym::apply_reductions(model, &opts) {
        Ok(outcome) => outcome,
        Err(failure) => {
            record_report(&failure.report);
            let msg = if failure.added_to_declared {
                format!(
                    "Internal error: the symmetry {} that tlx added to the declared SYMMETRY does not hold ({}; permutation {}). Run with -noautosymmetry.",
                    failure.group, failure.part, failure.permutation
                )
            } else {
                format!(
                    "Internal error: the symmetry {} that tlx proved does not hold ({}; permutation {}). Run with -noautosymmetry.",
                    failure.group, failure.part, failure.permutation
                )
            };
            out::error(code::GENERAL, &msg);
            return Err(ExitCode::from(101));
        }
    };
    record_report(&outcome.report);

    match outcome.kind {
        ReductionKind::Suggestion(suggestion) => {
            if let Some(line) = suggestion {
                out::info(code::GENERAL, &line);
            }
            Ok(None)
        }
        ReductionKind::Applied { pipeline, symmetry } => {
            if !pipeline.is_empty() || a.optimize {
                crate::proofs::emit_pipeline(model, a.proofdir.as_deref(), &pipeline)?;
            }
            let declared_sym = model.has_symmetry().then(|| model.ip.cfg.symmetry.as_deref()).flatten();
            emit_labels(&pipeline, symmetry.as_ref(), declared_sym);
            Ok(symmetry)
        }
    }
}

fn record_report(report: &ReductionReport) {
    for &(phase, elapsed) in &report.phases {
        stats::phase(phase, elapsed);
    }
    if let Some(section) = report.stats_section() {
        tlx_runtime::stats::set_section("auto symmetry", section);
    }
}

/// Emit the `Optimizations:` start line, set the reduced-run label, and record
/// the `-stats json` `"optimizations"` array for `pipeline`.
fn emit_labels(pipeline: &ReductionPipeline, symmetry: Option<&Applied>, declared_symmetry: Option<&str>) {
    match format_pipeline_banner(pipeline, symmetry, declared_symmetry) {
        Some((banner, reduced_kind)) => {
            out::info(code::OPTIMIZATIONS_USED, &banner);
            out::set_reduced(reduced_kind);
        }
        None => {
            out::info(code::OPTIMIZATIONS_USED, "Optimizations: none applicable.");
        }
    }
    tlx_runtime::stats::set_json("optimizations", format_pipeline_json(pipeline, symmetry, declared_symmetry));
}

fn format_preserved_json(preserved: &PreservedGuarantees) -> String {
    let syms = preserved.json_symbols();
    let mut out = String::from("[");
    for (idx, sym) in syms.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push('"');
        out.push_str(sym);
        out.push('"');
    }
    out.push(']');
    out
}

fn format_stage_clause(stage: &AppliedReductionStage, symmetry: Option<&Applied>) -> String {
    let scope_text = stage.scope.banner_text();
    if stage.is_standalone_symmetry() {
        let detail =
            if stage.details.is_empty() { symmetry.map(|s| s.group.as_str()).unwrap_or("").to_owned() } else { stage.details.join(", ") };
        format!("symmetry {detail} (certificate generated; {scope_text})")
    } else {
        let variables = stage.details.join(", ");
        let arithmetic = stage.arithmetic_note.map(|n| format!("; {n}")).unwrap_or_default();
        format!("{} ({variables}; certificate generated; {scope_text}{arithmetic})", stage.rule)
    }
}

/// Format the human-readable `Optimizations:` banner and reduced-run label
/// (`"symmetry"` or `"optimization"`), preserving exact single-stage output.
pub(crate) fn format_pipeline_banner(
    pipeline: &ReductionPipeline,
    symmetry: Option<&Applied>,
    declared_symmetry: Option<&str>,
) -> Option<(String, &'static str)> {
    if pipeline.is_empty() {
        return None;
    }
    if pipeline.len() == 1 {
        let stage = &pipeline.stages[0];
        if stage.is_standalone_symmetry() {
            let group = symmetry.map(|s| s.group.as_str()).or_else(|| stage.details.first().map(String::as_str)).unwrap_or("");
            let scope_text = stage.scope.banner_text();
            return Some((
                format!(
                    "Optimizations: symmetry {group} (certificate generated; {scope_text}).\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics."
                ),
                "symmetry",
            ));
        }
        let clause = format_stage_clause(stage, symmetry);
        let group = symmetry.map(|s| s.group.as_str()).or(declared_symmetry);
        let combined = group.map(|g| format!(", composed with symmetry {g}")).unwrap_or_default();
        return Some((
            format!("Optimizations: {clause}{combined}.\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics."),
            "optimization",
        ));
    }
    let mut clauses: Vec<String> = pipeline.stages.iter().map(|stage| format_stage_clause(stage, symmetry)).collect();
    let has_sym_stage = pipeline.stages.iter().any(AppliedReductionStage::is_standalone_symmetry);
    if !has_sym_stage {
        if let Some(g) = symmetry.map(|s| s.group.as_str()).or(declared_symmetry) {
            clauses.push(format!("composed with symmetry {g}"));
        }
    }
    Some((
        format!("Optimizations: {}.\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics.", clauses.join(", ")),
        "optimization",
    ))
}

/// Format the `-stats json` `"optimizations"` array for `pipeline`, driven by
/// each stage's [`PreservedGuarantees`] and [`ReductionScope`] while keeping
/// exact single-stage backwards compatibility.
pub(crate) fn format_pipeline_json(pipeline: &ReductionPipeline, symmetry: Option<&Applied>, declared_symmetry: Option<&str>) -> String {
    if pipeline.is_empty() {
        return "[]".into();
    }
    if pipeline.len() == 1 {
        let stage = &pipeline.stages[0];
        let scope_json = stage.scope.json_label();
        let preserved_json = format_preserved_json(&stage.preserved);
        if stage.is_standalone_symmetry() {
            let group = symmetry.map(|s| s.group.as_str()).or_else(|| stage.details.first().map(String::as_str)).unwrap_or("");
            return format!(
                r#"[{{"name":"symmetry","scope":"{scope_json}","proof":"generated-lean","preserved":{preserved_json},"detail":{}}}]"#,
                json_string(group)
            );
        }
        let variables = stage.details.join(", ");
        let group = symmetry.map(|s| s.group.as_str()).or(declared_symmetry);
        let sym_entry = group
            .map(|g| {
                let (sym_scope, sym_proof, sym_pres) = if symmetry.is_some() {
                    (scope_json, "generated-lean", preserved_json.as_str())
                } else {
                    ("safety", "none", r#"["V-safe","CEX"]"#)
                };
                format!(
                    r#"{{"name":"symmetry","scope":"{sym_scope}","proof":"{sym_proof}","preserved":{sym_pres},"detail":{}}},"#,
                    json_string(g)
                )
            })
            .unwrap_or_default();
        return format!(
            r#"[{sym_entry}{{"name":"{}","scope":"{scope_json}","proof":"generated-lean","preserved":{preserved_json},"detail":{}}}]"#,
            stage.rule,
            json_string(&variables)
        );
    }

    let mut entries = Vec::with_capacity(pipeline.len() + 1);
    let has_sym_stage = pipeline.stages.iter().any(AppliedReductionStage::is_standalone_symmetry);
    if !has_sym_stage {
        if let Some(g) = symmetry.map(|s| s.group.as_str()).or(declared_symmetry) {
            let combined = pipeline.combined_preserved().unwrap_or_else(PreservedGuarantees::safety);
            let (sym_scope, sym_proof, sym_pres) = if symmetry.is_some() {
                (combined.scope.json_label(), "generated-lean", format_preserved_json(&combined))
            } else {
                ("safety", "none", format_preserved_json(&PreservedGuarantees::safety()))
            };
            entries.push(format!(
                r#"{{"name":"symmetry","scope":"{sym_scope}","proof":"{sym_proof}","preserved":{sym_pres},"detail":{}}}"#,
                json_string(g)
            ));
        }
    }
    for stage in &pipeline.stages {
        let name = if stage.is_standalone_symmetry() { "symmetry" } else { stage.rule };
        let detail = if stage.is_standalone_symmetry() && stage.details.is_empty() {
            symmetry.map(|s| s.group.as_str()).unwrap_or("").to_owned()
        } else {
            stage.details.join(", ")
        };
        entries.push(format!(
            r#"{{"name":"{name}","scope":"{}","proof":"generated-lean","preserved":{},"detail":{}}}"#,
            stage.scope.json_label(),
            format_preserved_json(&stage.preserved),
            json_string(&detail)
        ));
    }
    format!("[{}]", entries.join(","))
}

/// `s` as a JSON string; a line feed keeps its `\u000a` spelling.
fn json_string(s: &str) -> String {
    format::json_string(s, JsonNewline::Unicode)
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_eval::model::{ProofCertKind, SymmetryCertificate};

    #[test]
    fn json_string_keeps_the_unicode_newline_spelling() {
        assert_eq!(json_string("{p1, p2}\n\"q\"\\\t"), "\"{p1, p2}\\u000a\\\"q\\\"\\\\\\u0009\"");
    }

    #[test]
    fn single_stage_pipeline_matches_exact_golden_banner_and_json() {
        // 1. Empty pipeline.
        let empty = ReductionPipeline::default();
        assert_eq!(format_pipeline_banner(&empty, None, None), None);
        assert_eq!(format_pipeline_json(&empty, None, None), "[]");

        // 2. Single safety symmetry stage.
        let mut sym_pipe = ReductionPipeline::default();
        sym_pipe.push(AppliedReductionStage::new(
            "keyed-symmetry",
            vec!["Permutations(Proc)".into()],
            None,
            SymmetryCertificate::new(ProofCertKind::EquivSymmetry, "-- equiv".into()),
        ));
        let sym = Applied { group: "Permutations(Proc)".into() };
        let (banner, kind) = format_pipeline_banner(&sym_pipe, Some(&sym), None).unwrap();
        assert_eq!(kind, "symmetry");
        assert_eq!(
            banner,
            "Optimizations: symmetry Permutations(Proc) (certificate generated; safety checks only).\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics."
        );
        assert_eq!(
            format_pipeline_json(&sym_pipe, Some(&sym), None),
            r#"[{"name":"symmetry","scope":"safety","proof":"generated-lean","preserved":["V-safe","CEX"],"detail":"Permutations(Proc)"}]"#
        );

        // 3. Single temporal symmetry stage.
        let mut temp_pipe = ReductionPipeline::default();
        temp_pipe.push(AppliedReductionStage::new(
            "keyed-symmetry",
            vec!["Permutations(Proc)".into()],
            None,
            SymmetryCertificate::new(ProofCertKind::TemporalSymmetry, "-- temporal".into()),
        ));
        let (banner, kind) = format_pipeline_banner(&temp_pipe, Some(&sym), None).unwrap();
        assert_eq!(kind, "symmetry");
        assert_eq!(
            banner,
            "Optimizations: symmetry Permutations(Proc) (certificate generated; safety and liveness checks).\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics."
        );
        assert_eq!(
            format_pipeline_json(&temp_pipe, Some(&sym), None),
            r#"[{"name":"symmetry","scope":"safety+liveness","proof":"generated-lean","preserved":["V-safe","V-live","CEX"],"detail":"Permutations(Proc)"}]"#
        );

        // 4. Single projection stage composed with symmetry + mathematical arithmetic note.
        let mut proj_pipe = ReductionPipeline::default();
        proj_pipe.push(AppliedReductionStage::new(
            "threshold-counter-projection",
            vec!["c".into()],
            Some("mathematical counter arithmetic"),
            SymmetryCertificate::new(ProofCertKind::ThresholdSymmetry, "-- thresh".into()),
        ));
        let (banner, kind) = format_pipeline_banner(&proj_pipe, Some(&sym), None).unwrap();
        assert_eq!(kind, "optimization");
        assert_eq!(
            banner,
            "Optimizations: threshold-counter-projection (c; certificate generated; safety checks only; mathematical counter arithmetic), composed with symmetry Permutations(Proc).\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics."
        );
        assert_eq!(
            format_pipeline_json(&proj_pipe, Some(&sym), None),
            r#"[{"name":"symmetry","scope":"safety","proof":"generated-lean","preserved":["V-safe","CEX"],"detail":"Permutations(Proc)"},{"name":"threshold-counter-projection","scope":"safety","proof":"generated-lean","preserved":["V-safe","CEX"],"detail":"c"}]"#
        );

        // 5. Single liveness-preserving projection stage uses stage.scope/stage.preserved (never hardcoded safety).
        let mut live_proj = ReductionPipeline::default();
        live_proj.push(AppliedReductionStage::with_preserved(
            "unobserved-state-projection",
            vec!["ghost".into()],
            PreservedGuarantees::safety_and_temporal(),
            None,
            SymmetryCertificate::new(ProofCertKind::Erasure, "-- live erasure".into()),
        ));
        let (banner, _) = format_pipeline_banner(&live_proj, None, None).unwrap();
        assert!(banner.contains("safety and liveness checks"), "{banner}");
        assert_eq!(
            format_pipeline_json(&live_proj, None, None),
            r#"[{"name":"unobserved-state-projection","scope":"safety+liveness","proof":"generated-lean","preserved":["V-safe","V-live","CEX"],"detail":"ghost"}]"#
        );
    }

    #[test]
    fn multi_stage_pipeline_formats_every_stage_with_its_own_scope_and_guarantees() {
        let mut pipe = ReductionPipeline::default();
        pipe.push(AppliedReductionStage::new(
            "phase-field-projection",
            vec!["buf".into(), "tmp".into()],
            None,
            SymmetryCertificate::new(ProofCertKind::PhaseField, "-- phase cert".into()),
        ));
        pipe.push(AppliedReductionStage::new(
            "keyed-symmetry",
            vec!["Permutations(Proc)".into()],
            None,
            SymmetryCertificate::new(ProofCertKind::TemporalSymmetry, "-- temp sym cert".into()),
        ));
        let sym = Applied { group: "Permutations(Proc)".into() };
        let (banner, kind) = format_pipeline_banner(&pipe, Some(&sym), None).unwrap();
        assert_eq!(kind, "optimization");
        assert_eq!(
            banner,
            "Optimizations: phase-field-projection (buf, tmp; certificate generated; safety checks only), symmetry Permutations(Proc) (certificate generated; safety and liveness checks).\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics."
        );
        assert_eq!(
            format_pipeline_json(&pipe, Some(&sym), None),
            r#"[{"name":"phase-field-projection","scope":"safety","proof":"generated-lean","preserved":["V-safe","CEX"],"detail":"buf, tmp"},{"name":"symmetry","scope":"safety+liveness","proof":"generated-lean","preserved":["V-safe","V-live","CEX"],"detail":"Permutations(Proc)"}]"#
        );
    }
}

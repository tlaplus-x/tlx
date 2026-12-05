//! CLI adapter for automatic symmetry and `-optimize` state reduction
//! (`tlx_eval::model::autosym`): translates CLI arguments into
//! [`ReductionOptions`], flushes `-stats` phase timings and section text,
//! emits mandatory Lean certificates via [`crate::proofs::emit`], and formats
//! user-facing optimization and suggestion messages.

use std::process::ExitCode;

use tlx_base::format::{self, JsonNewline};
pub use tlx_eval::model::autosym::Applied;
use tlx_eval::model::autosym::{self, ProjectionApplied, ReductionKind, ReductionOptions, ReductionReport};
use tlx_eval::model::InterpModel;

use crate::args::Args;
use crate::out::{self, code};
use crate::stats;

/// Run automatic symmetry and `-optimize` state projection for this check
/// (`docs/usage.md` sections 6.2 and 6.3): under `-tlc` print the suggestion;
/// in default mode apply the certified reduction when allowed, write the Lean
/// certificate, and label the run. Returns an internal error (exit 101) if the
/// bounded cross-check finds a witness against a proven symmetry.
pub fn run(model: &mut InterpModel, a: &Args) -> Result<Option<Applied>, ExitCode> {
    if a.checksymmetry {
        return Ok(None);
    }
    if a.simulate.is_some() || a.continue_on_violation || !model.has_behavior {
        if !a.tlc {
            if a.optimize {
                crate::proofs::emit(model, a.proofdir.as_deref(), None)?;
            }
            label(None, false);
        }
        return Ok(None);
    }
    let forced_env = tlx_base::knobs::Env::process().string_or_default("TLX_AUTOSYM_FORCE");
    let forced: Vec<String> = forced_env.split(',').map(str::trim).filter(|n| !n.is_empty()).map(str::to_owned).collect();
    let opts = ReductionOptions { tlc: a.tlc, noautosymmetry: a.noautosymmetry, noproject: a.noproject, optimize: a.optimize, forced };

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
        ReductionKind::Applied { projection, symmetry } => {
            if let Some(proj) = projection {
                emit_projection(model, a, &proj, symmetry.as_ref())?;
            } else {
                if let Some(sym) = &symmetry {
                    crate::proofs::emit(model, a.proofdir.as_deref(), Some(("keyed-symmetry", std::slice::from_ref(&sym.group))))?;
                } else if a.optimize {
                    crate::proofs::emit(model, a.proofdir.as_deref(), None)?;
                }
                label(symmetry.as_ref(), model.has_certified_temporal_symmetry());
            }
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

fn emit_projection(model: &InterpModel, a: &Args, proj: &ProjectionApplied, applied: Option<&Applied>) -> Result<(), ExitCode> {
    let rule = proj.rule;
    crate::proofs::emit(model, a.proofdir.as_deref(), Some((rule, &proj.omitted)))?;
    let variables = proj.omitted.join(", ");
    let arithmetic = match rule {
        "relative-age-projection" => "; mathematical clock arithmetic",
        "ordered-allocation-projection" => "; mathematical allocation arithmetic",
        "threshold-counter-projection" if model.mathematical_counter_arithmetic() => "; mathematical counter arithmetic",
        _ => "",
    };
    let group = applied.as_ref().map(|s| s.group.as_str()).or(model.ip.cfg.symmetry.as_deref());
    let combined = group.map(|g| format!(", composed with symmetry {g}")).unwrap_or_default();
    out::info(
        code::OPTIMIZATIONS_USED,
        &format!(
            "Optimizations: {rule} ({variables}; certificate generated; safety checks only{arithmetic}){combined}.\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics."
        ),
    );
    out::set_reduced("optimization");
    let symmetry = group
        .map(|g| {
            format!(
                r#"{{"name":"symmetry","scope":"safety","proof":"{}","preserved":["V-safe","CEX"],"detail":{}}},"#,
                if applied.is_some() { "generated-lean" } else { "none" },
                json_string(g)
            )
        })
        .unwrap_or_default();
    tlx_runtime::stats::set_json(
        "optimizations",
        format!(
            r#"[{symmetry}{{"name":"{rule}","scope":"safety","proof":"generated-lean","preserved":["V-safe","CEX"],"detail":{}}}]"#,
            json_string(&variables)
        ),
    );
    Ok(())
}

/// Name the optimizations of a run in the default mode (`docs/usage.md`
/// section 6.3): the start line, the suffix of the final statistics line,
/// the dump's note and the `optimizations` field of `-stats json`.
fn label(applied: Option<&Applied>, temporal: bool) {
    let Some(a) = applied else {
        out::info(code::OPTIMIZATIONS_USED, "Optimizations: none applicable.");
        tlx_runtime::stats::set_json("optimizations", "[]".into());
        return;
    };
    let (scope_text, scope_json, preserved_json) = if temporal {
        ("safety and liveness checks", "safety+liveness", r#"["V-safe","V-live","CEX"]"#)
    } else {
        ("safety checks only", "safety", r#"["V-safe","CEX"]"#)
    };
    out::info(
        code::OPTIMIZATIONS_USED,
        &format!(
            "Optimizations: symmetry {} (certificate generated; {scope_text}).\nCounts refer to the reduced search; run with -tlc for TLC-identical statistics.",
            a.group
        ),
    );
    out::set_reduced("symmetry");
    let json = format!(
        "[{{\"name\":\"symmetry\",\"scope\":\"{scope_json}\",\"proof\":\"generated-lean\",\"preserved\":{preserved_json},\"detail\":{}}}]",
        json_string(&a.group)
    );
    tlx_runtime::stats::set_json("optimizations", json);
}

/// `s` as a JSON string; a line feed keeps its `\u000a` spelling.
fn json_string(s: &str) -> String {
    format::json_string(s, JsonNewline::Unicode)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_string_keeps_the_unicode_newline_spelling() {
        assert_eq!(json_string("{p1, p2}\n\"q\"\\\t"), "\"{p1, p2}\\u000a\\\"q\\\"\\\\\\u0009\"");
    }
}

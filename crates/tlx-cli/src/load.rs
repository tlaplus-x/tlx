//! Bind the command line to a model: locate and read the configuration file
//! (`-config`, `Spec.cfg`, or the `---- CONFIG Name ----` section of a `.tla`
//! file), parse the specification and the configuration, and build the
//! interpreted model, printing TLC's error messages and exit codes.

use std::path::PathBuf;
use std::process::ExitCode;

use tlx_eval::{Interp, InterpModel};
use tlx_runtime::ErrorKind;
use tlx_sema::{BadLiteral, Program};

use crate::args::{Args, CliInvariant};
use crate::out;
use crate::out::code;
use crate::report::{
    EXIT_ASSERT, EXIT_CONFIG_ERROR, EXIT_EVAL_ERROR, EXIT_GENERAL_ERROR, EXIT_LIVENESS_EVAL, EXIT_SAFETY_EVAL, EXIT_SETUP_ERROR,
};
use crate::{cfg_name_error, cfg_subst_error};

/// What loading a specification produced: a configured model, or an
/// unsupported numeric literal that `check` must report with TLC's startup
/// framing before any configuration binding or model construction.
pub(crate) enum LoadOutcome {
    Model(Box<InterpModel>),
    BadLiteral(BadLiteral),
}

/// Locate the configuration file for `a` via `tlx_front::cfg::resolve_cfg_path`.
pub(crate) fn cfg_path(a: &Args) -> PathBuf {
    tlx_front::cfg::resolve_cfg_path(&a.spec, a.config.as_deref())
}

/// Parse the spec and the cfg and set up the interpreted model, printing
/// errors TLC-style.
pub(crate) fn load_model(a: &mut Args, seed: u64) -> Result<LoadOutcome, ExitCode> {
    let includes = a.includes.clone();
    let classpath = a.classpath.clone();
    let cfg_path = cfg_path(a);
    let mut extra_extends: Vec<String> = Vec::new();
    for (module, _) in &a.postconditions {
        if !extra_extends.contains(module) {
            extra_extends.push(module.clone());
        }
    }
    let mut prog = Program::load_with_extends(&a.spec, &includes, &classpath, &extra_extends).map_err(|es| {
        for e in es {
            eprintln!("{e}");
        }
        out::error(code::GENERAL, "Parsing or semantic analysis failed.");
        ExitCode::from(EXIT_SETUP_ERROR)
    })?;
    for w in prog.take_warnings() {
        out::warning(code::GENERAL, &w.to_string());
    }
    let cfg_text = tlx_front::cfg::read_cfg_text(&cfg_path).map_err(|e| {
        out::error(code::GENERAL, &format!("cannot read {}: {e}", cfg_path.display()));
        ExitCode::from(EXIT_SETUP_ERROR)
    })?;
    let mut cfg = tlx_front::cfg::parse_cfg(&cfg_text).map_err(|es| {
        for e in es {
            eprintln!("{}: {e}", cfg_path.display());
        }
        out::error(code::GENERAL, "Parsing the configuration failed.");
        ExitCode::from(EXIT_SETUP_ERROR)
    })?;
    // Attach CLI `-inv` / `-invlevel` invariants in CLI order after `.cfg`
    // invariants, and CLI `-postCondition` entries after `.cfg` postconditions.
    let mut synth_idx = 1usize;
    for inv in &a.cli_invariants {
        match inv {
            CliInvariant::Expr(expr) if matches!(prog.lookup_root(expr), Some(tlx_sema::hir::RootSymbol::Def(_))) => {
                cfg.invariants.push(expr.clone());
            }
            CliInvariant::Expr(expr) => {
                let op = prog.add_cli_invariant_expr(expr, synth_idx).map_err(|es| {
                    for e in es {
                        eprintln!("{e}");
                    }
                    out::error(code::GENERAL, "Parsing or semantic analysis failed.");
                    ExitCode::from(EXIT_SETUP_ERROR)
                })?;
                synth_idx += 1;
                cfg.invariants.push(op);
            }
            CliInvariant::Level(n) => {
                let t = prog.fresh_root_name("_T");
                let nat = prog.fresh_root_name("_N");
                let expr = format!("LET {t} == INSTANCE TLC {nat} == INSTANCE Naturals IN {nat}!<({t}!TLCGet(\"level\"), {n})");
                let op = prog.add_cli_invariant_expr(&expr, synth_idx).map_err(|es| {
                    for e in es {
                        eprintln!("{e}");
                    }
                    out::error(code::GENERAL, "Parsing or semantic analysis failed.");
                    ExitCode::from(EXIT_SETUP_ERROR)
                })?;
                synth_idx += 1;
                cfg.invariants.push(op);
            }
        }
    }
    cfg.cli_postconditions = a.postconditions.clone();
    // TLC walks every module AST and definition right after SANY resolution,
    // before configuration binding or any constant evaluation.
    if let Err(bad) = prog.check_supported_literals() {
        return Ok(LoadOutcome::BadLiteral(bad));
    }
    // TLC (SpecProcessor.processConfig): a constant the configuration does not
    // assign is an error before anything is checked, even if it is never used
    // (EC.TLC_CONFIG_VALUE_NOT_ASSIGNED_TO_CONSTANT_PARAM, exit 151).
    if let Some(name) = prog.check_cfg_constants(&cfg) {
        out::error(
            code::TLC_CONFIG_VALUE_NOT_ASSIGNED_TO_CONSTANT_PARAM,
            &format!("The constant parameter {name} is not assigned a value by the configuration file."),
        );
        return Err(ExitCode::from(EXIT_CONFIG_ERROR));
    }
    // TLC applies the `<-` substitutions next (SpecProcessor.processSpec): a
    // side that names nothing, a mismatch of arguments or a substituted-for
    // right-hand side is a configuration error (exit 151).
    if let Some(e) = prog.check_cfg_substitutions(&cfg) {
        let (c, text) = cfg_subst_error(&e);
        out::error(c, &text);
        return Err(ExitCode::from(EXIT_CONFIG_ERROR));
    }
    // Then the names the sections refer to (SpecProcessor.processConfig)...
    if let Some(e) = prog.check_cfg_defs(&cfg) {
        let (c, text) = cfg_name_error(&e);
        out::error(c, &text);
        return Err(ExitCode::from(EXIT_CONFIG_ERROR));
    }
    if let Some(e) = prog.check_cfg_levels(&cfg) {
        // TLC's own code for each kind (`EC.TLC_INVARIANT_VIOLATED_LEVEL`,
        // `EC.TLC_LIVE_ACTION_LEVEL_FORMULA`); `out::error` frames it under
        // `-tool` and prints the identical `Error: ...` line otherwise.
        let (c, exit) = match &e {
            tlx_sema::CfgLevelError::Invariant(_) => (code::TLC_INVARIANT_VIOLATED_LEVEL, EXIT_SAFETY_EVAL),
            tlx_sema::CfgLevelError::Property(_) => (code::TLC_LIVE_ACTION_LEVEL_FORMULA, EXIT_CONFIG_ERROR),
        };
        out::error(c, e.message());
        return Err(ExitCode::from(exit));
    }
    // ... and, last, whether the configuration says how to start and step
    // (SpecProcessor.processConfig; EC.TLC_CONFIG_MISSING_INIT/NEXT).
    // Entries valued `TRUE` in TLC's root `defns` are dropped before TLC checks
    // whether any invariants or properties require a behavior spec.
    if cfg.specification.is_none() {
        let invariants = cfg.invariants.iter().any(|n| !cfg.is_true_const(n));
        let properties = cfg.properties.iter().any(|n| !cfg.is_true_const(n));
        if cfg.init.is_none() && (invariants || properties || !prog.vars.is_empty()) {
            out::error(code::TLC_CONFIG_MISSING_INIT, "The configuration file did not specify the initial state predicate.");
            return Err(ExitCode::from(EXIT_CONFIG_ERROR));
        }
        if cfg.next.is_none() && (invariants || properties) {
            out::error(code::TLC_CONFIG_MISSING_NEXT, "The configuration file did not specify the next state predicate.");
            return Err(ExitCode::from(EXIT_CONFIG_ERROR));
        }
    }
    if a.optimize && a.tlc {
        out::info(code::GENERAL, "Rule-based optimization disabled by -tlc.");
    }
    // (The seed is set first: building the model may evaluate constant
    // definitions, which TLC evaluates at startup with the seeded stream.)
    let ip = Interp::new(prog, cfg).map_err(|e| e.with_config(tlx_eval::ConfigErrorKind::ConfigGeneral)).inspect(|ip| {
        ip.set_seed(seed);
        ip.set_compatibility(a.tlc);
    });
    if let Ok(ip) = &ip {
        if let Err((c, d, msg)) = ip.check_constant_substitutions() {
            out::error(
                code::TLC_CONFIG_SUBSTITUTION_NON_CONSTANT,
                &format!("The configuration file substitutes constant {c} with non-constant {d} - specifically: {msg}"),
            );
            return Err(ExitCode::from(EXIT_CONFIG_ERROR));
        }
    }
    let mut model = ip.and_then(if a.checksymmetry { InterpModel::new_unreduced } else { InterpModel::new }).map_err(|e| {
        let (c, exit) = match e.config {
            Some(tlx_eval::ConfigErrorKind::Tautology) => (code::TLC_LIVE_FORMULA_TAUTOLOGY, EXIT_LIVENESS_EVAL),
            Some(tlx_eval::ConfigErrorKind::IdHasValue) => (code::TLC_CONFIG_ID_HAS_VALUE, EXIT_CONFIG_ERROR),
            // TLC uses EC.TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT (2233) for a
            // constant VIEW as well as for another constant used where an
            // operator is required.
            Some(tlx_eval::ConfigErrorKind::ViewConstant) => (code::TLC_CONFIG_ID_MUST_NOT_BE_CONSTANT, EXIT_CONFIG_ERROR),
            Some(tlx_eval::ConfigErrorKind::SpecTrivial) => (code::TLC_CONFIG_SPEC_IS_TRIVIAL, EXIT_CONFIG_ERROR),
            Some(tlx_eval::ConfigErrorKind::MissingNext) => (code::TLC_CONFIG_MISSING_NEXT, EXIT_CONFIG_ERROR),
            Some(tlx_eval::ConfigErrorKind::ConfigGeneral) => (code::TLC_CONFIG_SPECIFIED_NOT_DEFINED, EXIT_CONFIG_ERROR),
            Some(tlx_eval::ConfigErrorKind::ConfigLimit) => (code::GENERAL, EXIT_SETUP_ERROR),
            Some(tlx_eval::ConfigErrorKind::Eval) => {
                let exit = match e.kind {
                    ErrorKind::AssertFailed => EXIT_ASSERT,
                    ErrorKind::IntegerTooBig => EXIT_GENERAL_ERROR,
                    _ => EXIT_EVAL_ERROR,
                };
                (out::kind_code(e.kind), exit)
            }
            // Interp::new and InterpModel::new* attach a ConfigErrorKind to
            // every startup error; `None` here is an internal invariant
            // violation, never a spec/config diagnostic (exit 150).
            None => (code::GENERAL, EXIT_GENERAL_ERROR),
        };
        out::error(c, &e.message);
        ExitCode::from(exit)
    })?;
    model.compatibility = a.tlc;
    // The initial predicate of a SPECIFICATION (SpecProcessor): without one
    // (its conjuncts were definitions valued TRUE), TLC requires that there
    // is nothing to check but the assumptions, and then finds no states.
    match model.spec_init() {
        tlx_eval::model::SpecInit::Some => {}
        tlx_eval::model::SpecInit::TriviallyFalse(name) => {
            out::error(code::TLC_CONFIG_SPEC_IS_TRIVIAL, &format!("The spec is trivially false because {name} is false."));
            return Err(ExitCode::from(EXIT_CONFIG_ERROR));
        }
        tlx_eval::model::SpecInit::Empty if model.checks_states() => {
            out::error(code::TLC_CONFIG_MISSING_INIT, "The configuration file did not specify the initial state predicate.");
            return Err(ExitCode::from(EXIT_CONFIG_ERROR));
        }
        tlx_eval::model::SpecInit::Empty => model.has_behavior = false,
    }
    Ok(LoadOutcome::Model(Box::new(model)))
}

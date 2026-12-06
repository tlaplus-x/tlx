//! Execution driver for the whole-program standalone C executable.
//!
//! When a check is eligible (pure-C Init/actions/predicates, no liveness
//! behavior graph, no value-store GC, no checkpoint/observer/stats/paranoid),
//! compiles a single self-contained C executable (without `-fPIC`/`-shared` or
//! any Rust-C FFI boundary), runs it, forwards progress reports, and maps its
//! result back into a standard `tlx_runtime::Report<EState>` (reconstructing
//! counterexample traces via `rebuild_trace_from_fps`). Any unsupported runtime
//! condition (layout miss, runtime error, memory-limit spill) returns `None` so
//! `driver.rs` transparently falls back to the Rust explorer.

use std::io::{BufRead, BufReader};
use std::process::{Command, Stdio};
use std::time::Instant;

use tlx_eval::InterpModel;
use tlx_native::build::{build_exe, build_exe_pgo, spawn_managed_child, BuildOptions};
use tlx_runtime::io::SpillMode;
use tlx_runtime::queue::BlockKinds;
use tlx_runtime::{outdegree_from_counts, rebuild_trace_from_fps, LiveStats, Model, Options, Outcome, Report, Stats};

use super::model::{EState, EncModel};
use crate::settings::{Jit, Settings};

const ST_OK: i32 = 0;
const ST_INV_VIOLATED: i32 = 1;
const ST_APROP_VIOLATED: i32 = 2;
const ST_DEADLOCK: i32 = 3;
const ST_FP_FULL: i32 = 4;
const ST_MISS: i32 = 6;

/// Outcome of attempting to execute a check via the standalone C binary.
pub(super) enum StandaloneOutcome {
    /// Complete verdict ready to return to the caller.
    Done(Box<Report<EState>>),
    /// The standalone C binary built and ran, then bailed out at runtime
    /// (for example on a speculative layout miss or runtime error), or the
    /// current un-widened layout could not emit standalone C yet. If the
    /// fallback explorer widens the layout, standalone C may succeed on the
    /// widened layout.
    RuntimeFallback,
    /// Not eligible or failed to build/spawn (do not retry standalone C).
    Unavailable,
}

/// Whether the run-level options and model flags permit using the standalone C
/// executable (checked before building `EncModel` so we can skip building a
/// redundant `.so` / JIT library when standalone C will handle the run).
pub(super) fn opts_eligible(base: &InterpModel, opts: &Options, settings: &Settings) -> bool {
    if settings.no_native
        || settings.paranoid
        || settings.inject.is_some()
        || settings.escape
        || settings.jit == Jit::Only
        || !base.live.is_empty()
        || base.has_init_properties()
        || base.uses_trace()
        || base.coverage
        || base.has_symmetry_check()
        || !base.can_pipeline_successors()
        || opts.coverage
        || opts.continue_on_violation
        || opts.checkpoint.as_ref().is_some_and(|c| c.explicit())
        || opts.safepoint_every != 0
        || opts.spill.mode() == SpillMode::Always
        || opts.queue.kinds != BlockKinds::Auto
        || tlx_runtime::stats::on()
    {
        return false;
    }
    if opts.workers > 1
        && base.needs_representative_order()
        && (!base.action_property_names().is_empty() || !base.constraint_exprs().is_empty() || !base.action_constraint_exprs().is_empty())
    {
        return false;
    }
    let env = tlx_base::knobs::Env::process();
    if env.flag("TLX_NO_STANDALONE") || env.flag("TLX_CC_SANITIZE") || env.is_set("TLX_CC_AT_EXIT_MS") || env.is_set("TLX_CC_DELAY_MS") {
        return false;
    }
    if !tlx_native::build::compiler_available(&BuildOptions::default().cc) {
        return false;
    }
    true
}

/// Whether an uncached standalone C compile should first run a short Cranelift
/// JIT warmup probe so small/fast runs finish in milliseconds and early layout
/// misses are caught before paying a multi-second cold C compilation.
pub(super) fn needs_cold_warmup(m: &EncModel, settings: &Settings) -> bool {
    if settings.jit == Jit::Off {
        return false;
    }
    let Some(src) = m.standalone_src.as_deref() else {
        return false;
    };
    let build_opts = BuildOptions::default();
    let use_pgo = tlx_base::knobs::Env::process().flag("TLX_PGO");
    tlx_native::build::cached_exe(src, &build_opts, use_pgo).is_none()
}

/// Try running `m` via its compiled whole-program standalone C executable.
/// Returns `Some(Report)` on a complete verdict (`Ok`, safety violation,
/// deadlock, or `FpSetFull`), or `None` to fall back transparently to
/// `tlx_runtime::explore_from`.
pub(super) fn try_run(m: &EncModel, opts: &Options, settings: &Settings, init_announced: &mut bool) -> StandaloneOutcome {
    if !opts_eligible(&m.base, opts, settings) {
        return StandaloneOutcome::Unavailable;
    }
    if m.value_store().is_some() {
        return StandaloneOutcome::RuntimeFallback;
    }
    let Some(src) = m.standalone_src.as_deref() else {
        return StandaloneOutcome::RuntimeFallback;
    };
    let build_opts = BuildOptions::default();
    let fp_cfg = opts.fp.within(opts.maxmem);
    let can_spill = opts.spill.enabled();
    let use_pgo = tlx_base::knobs::Env::process().flag("TLX_PGO");
    let build_started = Instant::now();
    let exe = if use_pgo {
        let train_fp_init = if fp_cfg.limit >= (1 << 21) && !fp_cfg.fixed { 1usize << 21 } else { fp_cfg.initial };
        let train_args = vec![
            "--workers".into(),
            opts.workers.max(1).to_string(),
            "--deadlock".into(),
            if opts.check_deadlock { "1" } else { "0" }.into(),
            "--fp-init".into(),
            train_fp_init.to_string(),
            "--fp-limit".into(),
            fp_cfg.limit.to_string(),
            "--fp-fixed".into(),
            if fp_cfg.fixed { "1" } else { "0" }.into(),
            "--can-spill".into(),
            if can_spill { "1" } else { "0" }.into(),
            "--maxmem".into(),
            opts.maxmem.to_string(),
            "--train-ms".into(),
            "400".into(),
            "--train-states".into(),
            "5000000".into(),
        ];
        match build_exe_pgo(src, &build_opts, &train_args) {
            Ok(p) => p,
            Err(e) => {
                tlx_base::diag::emit(tlx_base::diag::Topic::Compile, format_args!("standalone C PGO build failed: {e}"));
                return StandaloneOutcome::Unavailable;
            }
        }
    } else {
        match build_exe(src, &build_opts) {
            Ok(p) => p,
            Err(e) => {
                tlx_base::diag::emit(tlx_base::diag::Topic::Compile, format_args!("standalone C build failed: {e}"));
                return StandaloneOutcome::Unavailable;
            }
        }
    };
    let n_acts = m.base.actions().len();
    let n_invs = m.base.invariant_names().len();
    tlx_base::diag::emit(
        tlx_base::diag::Topic::Compile,
        format_args!(
            "native code: {n_acts}/{n_acts} actions, {n_invs}/{n_invs} invariants, Init (standalone C{}, {:.2}s)",
            if use_pgo { " PGO" } else { "" },
            build_started.elapsed().as_secs_f64()
        ),
    );

    let started = Instant::now();
    let mut cmd = Command::new(&exe);
    cmd.args(["--workers", &opts.workers.max(1).to_string()])
        .args(["--deadlock", if opts.check_deadlock { "1" } else { "0" }])
        .args(["--fp-init", &fp_cfg.initial.to_string()])
        .args(["--fp-limit", &fp_cfg.limit.to_string()])
        .args(["--fp-fixed", if fp_cfg.fixed { "1" } else { "0" }])
        .args(["--can-spill", if can_spill { "1" } else { "0" }])
        .args(["--maxmem", &opts.maxmem.to_string()])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    if let Some(p) = &opts.progress {
        cmd.args(["--progress-first-ms", &p.first.as_millis().max(1).to_string()]);
        cmd.args(["--progress-every-ms", &p.every.as_millis().max(1).to_string()]);
    }

    let Ok(mut child) = spawn_managed_child(&mut cmd) else {
        return StandaloneOutcome::Unavailable;
    };
    let Some(stdout) = child.take_stdout() else {
        return StandaloneOutcome::Unavailable;
    };
    let reader = BufReader::new(stdout);

    let mut init_distinct_seen = 0u64;
    let mut result_line: Option<Vec<u64>> = None;
    let mut result_status: Option<i32> = None;
    let mut outdeg_counts = [0u64; 32];
    let mut trace_fps: Vec<u64> = Vec::new();
    let mut trace_err = false;

    for line in reader.lines() {
        let Ok(line) = line else { break };
        let mut parts = line.split_whitespace();
        match parts.next() {
            Some("I") => {
                if let (Some(ig), Some(id)) = (parts.next().and_then(|s| s.parse().ok()), parts.next().and_then(|s| s.parse().ok())) {
                    init_distinct_seen = id;
                    if !*init_announced {
                        *init_announced = true;
                        if let Some(p) = &opts.progress {
                            (p.init_done)(ig, id);
                        }
                    }
                }
            }
            Some("P") => {
                if let (Some(gen), Some(dist), Some(q), Some(depth)) = (
                    parts.next().and_then(|s| s.parse().ok()),
                    parts.next().and_then(|s| s.parse().ok()),
                    parts.next().and_then(|s| s.parse().ok()),
                    parts.next().and_then(|s| s.parse().ok()),
                ) {
                    if let Some(p) = &opts.progress {
                        let live = LiveStats {
                            generated: gen,
                            distinct: dist,
                            queue: q,
                            diameter: depth,
                            initial: init_distinct_seen,
                            duration_secs: started.elapsed().as_secs(),
                        };
                        (p.report)(&live);
                    }
                }
            }
            Some("R") => {
                let Some(st) = parts.next().and_then(|s| s.parse::<i32>().ok()) else { continue };
                let vals: Vec<u64> = parts.filter_map(|s| s.parse::<u64>().ok()).collect();
                if vals.len() >= 9 {
                    result_status = Some(st);
                    result_line = Some(vals);
                }
            }
            Some("O") => {
                for (slot, tok) in outdeg_counts.iter_mut().zip(parts) {
                    if let Ok(v) = tok.parse::<u64>() {
                        *slot = v;
                    }
                }
            }
            Some("T") => match parts.next() {
                Some("ERR") | None => trace_err = true,
                Some(len_tok) => {
                    let expected = len_tok.parse::<usize>().ok();
                    trace_fps = parts.filter_map(|s| s.parse::<u64>().ok()).collect();
                    if expected != Some(trace_fps.len()) {
                        trace_err = true;
                    }
                }
            },
            _ => {}
        }
    }

    let Ok(exit) = child.wait() else {
        return StandaloneOutcome::Unavailable;
    };
    if !exit.success() {
        return StandaloneOutcome::Unavailable;
    }
    let Some(st) = result_status else {
        return StandaloneOutcome::RuntimeFallback;
    };
    if st == ST_MISS {
        return StandaloneOutcome::RuntimeFallback;
    }
    let Some(vals) = result_line else {
        return StandaloneOutcome::RuntimeFallback;
    };
    if !matches!(st, ST_OK | ST_INV_VIOLATED | ST_APROP_VIOLATED | ST_DEADLOCK | ST_FP_FULL) {
        return StandaloneOutcome::RuntimeFallback;
    }
    let needs_trace = matches!(st, ST_INV_VIOLATED | ST_APROP_VIOLATED | ST_DEADLOCK);
    if needs_trace && (trace_err || trace_fps.is_empty()) {
        return StandaloneOutcome::RuntimeFallback;
    }

    let in_init = vals[0] != 0;
    let init_generated = vals[1];
    let init_distinct = vals[2];
    let generated = vals[3];
    let distinct = vals[4];
    let depth = vals[5] as u32;
    let left = vals[6];
    let viol_idx = vals[7] as usize;
    let fp_full_entries = vals[8];

    let outcome = match st {
        ST_OK => Outcome::Ok,
        ST_INV_VIOLATED => {
            let Some(name) = m.invariant_names().get(viol_idx).cloned() else {
                return StandaloneOutcome::RuntimeFallback;
            };
            Outcome::InvariantViolated(name)
        }
        ST_APROP_VIOLATED => {
            let Some(name) = m.action_property_names().get(viol_idx).cloned() else {
                return StandaloneOutcome::RuntimeFallback;
            };
            Outcome::ActionPropertyViolated(name)
        }
        ST_DEADLOCK => Outcome::Deadlock,
        ST_FP_FULL => Outcome::FpSetFull { entries: fp_full_entries },
        _ => return StandaloneOutcome::RuntimeFallback,
    };

    let (trace, trace_note) = if matches!(st, ST_INV_VIOLATED | ST_APROP_VIOLATED | ST_DEADLOCK) && !trace_fps.is_empty() {
        rebuild_trace_from_fps(m, &trace_fps, &outcome)
    } else {
        (Vec::new(), None)
    };

    let stats = Stats { init_generated, init_distinct, generated, distinct, depth, left, outdegree: outdegree_from_counts(outdeg_counts) };

    StandaloneOutcome::Done(Box::new(Report {
        stats,
        outcome,
        trace,
        trace_note,
        trace_store_full: false,
        continued: Vec::new(),
        elapsed: started.elapsed(),
        in_init,
        live_witness: None,
        live_graph: None,
        live_error: None,
        live_atoms_ok: true,
        coverage: None,
    }))
}

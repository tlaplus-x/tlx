//! Helpers shared by the liveness and coverage CLI tests (each test file
//! uses a different subset).
#![allow(dead_code, reason = "every including test file uses only some of the helpers")]

use tlx_testkit::cli::{tests_specs, Run};

/// Check `tests/specs/<name>.tla` with `args`.
pub fn run_spec(name: &str, args: &[&str]) -> Run {
    let mut cmd = tlx_testkit::tlx!();
    cmd.args(["check", &format!("{name}.tla")]).args(args).dir(tests_specs());
    cmd.run()
}

/// The lines of a liveness result: errors, counterexample states, lasso
/// markers and the final counts (testkit's `result_lines` omits `Temporal`,
/// `Back to state` and `Stuttering`).
pub fn liveness_lines(text: &str) -> Vec<String> {
    text.lines()
        .filter(|l| {
            l.starts_with("Error:")
                || l.starts_with("Temporal ")
                || l.starts_with("State ")
                || l.starts_with("/\\ ")
                || l.starts_with("Back to state")
                || l.contains("Stuttering")
                || (l.ends_with("states left on queue.") && !l.starts_with("Progress"))
                || l.starts_with("The depth")
        })
        .map(String::from)
        .collect()
}

/// The lines of the coverage statistics (between the header and
/// `End of statistics`).
pub fn coverage_lines(text: &str) -> Vec<String> {
    text.lines()
        .skip_while(|l| !l.starts_with("The coverage statistics at "))
        .skip(1)
        .take_while(|l| !l.starts_with("End of statistics"))
        .map(String::from)
        .collect()
}

/// The liveness specs of `tests/specs` checked by breadth-first search (no
/// flags, not simulated) whose names are one of `prefixes` and digits.
pub fn liveness_specs(prefixes: &[&str]) -> Vec<String> {
    let mut names = Vec::new();
    for e in std::fs::read_dir(tests_specs()).expect("tests/specs") {
        let p = e.expect("entry").path();
        let Some(name) = p.file_stem().and_then(|s| s.to_str()).map(String::from) else { continue };
        let is_live =
            prefixes.iter().any(|pre| name.strip_prefix(pre).is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit())));
        if p.extension().is_none_or(|x| x != "tla") || !is_live {
            continue;
        }
        let flags = std::fs::read_to_string(p.with_extension("flags")).unwrap_or_default();
        if flags.lines().any(|l| !l.starts_with('#') && !l.trim().is_empty()) || flags.contains("# env") {
            continue;
        }
        names.push(name);
    }
    names.sort();
    names
}

/// One execution tier of a CLI regression: a label for failure messages, the
/// tier flags and the environment overrides that pin that executor.
pub type Backend = (&'static str, &'static [&'static str], &'static [(&'static str, &'static str)]);

/// The interpreter and the three compiled executors (closure IR, Cranelift
/// JIT, generated C).
pub const BACKENDS: [Backend; 4] = [
    ("interp", &["-interp"], &[]),
    ("fast-ir", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")]),
    ("jit", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")]),
    ("cgen", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
];

/// `BACKENDS` plus the `TLX_PARANOID=1` cross-check of compiled code against
/// the interpreter.
pub const BACKENDS_WITH_PARANOID: [Backend; 5] = [
    ("interp", &["-interp"], &[]),
    ("fast-ir", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_NO_NATIVE", "1")]),
    ("jit", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "only"), ("TLX_JIT_VERIFY", "1")]),
    ("cgen", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_JIT", "0"), ("TLX_NATIVE_SYNC", "1")]),
    ("paranoid", &["-compile"], &[("TLX_PRERUN_REUSE", "0"), ("TLX_PARANOID", "1")]),
];

/// Check spec `name` (written to a `TempDir`) on every `backends` tier and
/// require the same `(exit code, output substring)`. `timeout` bounds each run:
/// a regression suite uses it to refuse a runaway evaluation instead of hanging.
pub fn check_backends_within(
    backends: &[Backend],
    name: &str,
    spec: &str,
    cfg: &str,
    extra_args: &[&str],
    timeout: Option<std::time::Duration>,
    expected: (i32, &str),
) {
    let (expected_code, expected_substr) = expected;
    let dir = tlx_testkit::TempDir::with_spec(name, spec, cfg);
    let tla = format!("{name}.tla");
    let cfg_file = format!("{name}.cfg");
    for &(backend, args, envs) in backends {
        let mut cmd = tlx_testkit::tlx!();
        cmd.check(&tla).cfg(&cfg_file).args(["-workers", "1"]).args(extra_args).args(args).dir(&dir).envs(envs.iter().copied());
        if let Some(timeout) = timeout {
            cmd.timeout(timeout);
        }
        let out = cmd.run();
        let text = out.text();
        assert_eq!(out.code, expected_code, "{name} ({backend}): unexpected exit code\n{text}");
        if !expected_substr.is_empty() {
            assert!(text.contains(expected_substr), "{name} ({backend}): missing {expected_substr:?} in output:\n{text}");
        }
    }
}

/// `check_backends_within` without a per-run deadline.
pub fn check_backends(
    backends: &[Backend],
    name: &str,
    spec: &str,
    cfg: &str,
    extra_args: &[&str],
    expected_code: i32,
    expected_substr: &str,
) {
    check_backends_within(backends, name, spec, cfg, extra_args, None, (expected_code, expected_substr));
}

/// `check_backends` on `BACKENDS`.
pub fn check_all_backends(name: &str, spec: &str, cfg: &str, expected_code: i32, expected_substr: &str) {
    check_backends(&BACKENDS, name, spec, cfg, &[], expected_code, expected_substr);
}

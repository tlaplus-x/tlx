//! Shared Lean certificate verification helpers for integration tests.
//!
//! Centralizes Lean binary discovery (`LEAN_BIN`, `PATH`, `~/.elan/bin/lean`),
//! `-t0 -DwarningAsError=true` invocation, standard-axiom allowlist enforcement,
//! `#print axioms` theorem checks, and negative mutation rejection (`CODE-08`).

use std::path::PathBuf;
use std::process::Command;

/// Standard Lean axioms permitted in verified certificates.
pub const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Locate a `lean` binary from `$LEAN_BIN`, `PATH`, or `$HOME/.elan/bin/lean`.
pub fn find_lean_binary() -> Option<PathBuf> {
    if let Ok(explicit) = std::env::var("LEAN_BIN") {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Some(p);
        }
    }
    if let Ok(out) = Command::new("lean").arg("--version").output() {
        if out.status.success() {
            return Some(PathBuf::from("lean"));
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let elan = PathBuf::from(home).join(".elan/bin/lean");
        if elan.is_file() {
            return Some(elan);
        }
    }
    None
}

/// Verify a standalone Lean file with `lean -t0 -DwarningAsError=true` and check
/// `#print axioms` output against [`ALLOWED_AXIOMS`] and `expected_theorems`.
///
/// Always checks that `standalone_lean` contains no `sorry` even if `lean` is
/// unavailable in the environment.
pub fn verify_standalone_if_available(label: &str, standalone_lean: &str, expected_theorems: &[&str]) {
    assert!(!standalone_lean.contains("sorry"), "{label}: certificate must not contain sorry");
    let Some(lean) = find_lean_binary() else {
        return;
    };
    let dir = crate::TempDir::new(&format!("lean-verify-{label}"));
    let path = dir.write("Certificate.lean", standalone_lean);
    let out = Command::new(&lean).args(["-t0", "-DwarningAsError=true"]).arg(&path).output().expect("failed to invoke lean");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{label}: lean verification failed:\nstdout:\n{stdout}\nstderr:\n{stderr}");
    assert!(!stdout.contains("sorryAx"), "{label}: Lean output reports sorryAx:\n{stdout}");
    let mut rest = stdout.as_ref();
    while let Some(idx) = rest.find(" depends on axioms: [") {
        let after = &rest[idx + " depends on axioms: [".len()..];
        let end = after.find(']').unwrap_or_else(|| panic!("{label}: unterminated axiom list in:\n{stdout}"));
        for ax in after[..end].split(',').map(str::trim).filter(|s| !s.is_empty()) {
            assert!(ALLOWED_AXIOMS.contains(&ax), "{label}: unexpected axiom `{ax}` in:\n{stdout}");
        }
        rest = &after[end + 1..];
    }
    for thm in expected_theorems {
        let expected_marker = format!(".{thm}'");
        assert!(
            stdout
                .lines()
                .any(|l| l.contains(&expected_marker) && (l.contains("does not depend on any axioms") || l.contains("depends on axioms:"))),
            "{label}: missing #print axioms output for `{thm}`:\n{stdout}"
        );
    }
}

/// Assert that Lean rejects a mutated standalone certificate file.
pub fn verify_mutation_rejected_if_available(label: &str, mutated_standalone_lean: &str) {
    let Some(lean) = find_lean_binary() else {
        return;
    };
    let dir = crate::TempDir::new(&format!("lean-neg-{label}"));
    let path = dir.write("Broken.lean", mutated_standalone_lean);
    let out = Command::new(&lean).args(["-t0", "-DwarningAsError=true"]).arg(&path).output().expect("failed to invoke lean");
    assert!(!out.status.success(), "{label}: mutated certificate MUST be rejected by Lean");
}

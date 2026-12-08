//! End-to-end CLI cross-tier (`-interp` vs `-compile`) regression tests for
//! composed well-founded tau-confluence prioritization × symmetry
//! (`GeneratedConfluenceSymmetry`), bound directly to the `tlx` binary built
//! from this checkout via `tlx_testkit::tlx_default!()`.

use std::time::Duration;

const SLUSH_RING_TLA: &str = include_str!("fixtures/confluence_sym/SlushRing.tla");
const SLUSH_RING_CFG: &str = include_str!("fixtures/confluence_sym/SlushRing.cfg");

fn parse_cli_counts(stdout: &str) -> (u64, u64) {
    for line in stdout.lines() {
        if let Some((gen_part, rest)) = line.split_once(" states generated, ") {
            if let Some((dist_part, _)) = rest.split_once(" distinct states found") {
                return (gen_part.trim().parse().unwrap(), dist_part.trim().parse().unwrap());
            }
        }
    }
    panic!("missing state counts in tlx output:\n{stdout}");
}

fn read_single_lean(proof_dir: &std::path::Path) -> String {
    let entries: Vec<_> = std::fs::read_dir(proof_dir).unwrap().map(|e| e.unwrap().path().join("Optimization.lean")).collect();
    assert_eq!(entries.len(), 1, "expected 1 generated Lean certificate in {}, found {entries:?}", proof_dir.display());
    std::fs::read_to_string(&entries[0]).unwrap()
}

#[test]
fn slush_ring_composed_confluence_symmetry_matches_across_interp_and_compile() {
    let dir = tlx_testkit::TempDir::with_spec("slush-ring-cli", SLUSH_RING_TLA, SLUSH_RING_CFG);

    let plain = tlx_testkit::tlx_default!()
        .args(["check", "SlushRing.tla", "-interp", "-tlc", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(plain.code, 0, "plain run failed:\n{}", plain.text());
    let (plain_gen, plain_dist) = parse_cli_counts(&plain.stdout);

    let run_tier = |mode: &str, proof_sub: &str| {
        let proof_dir = dir.join(proof_sub);
        let run = tlx_testkit::tlx_default!()
            .args(["check", "SlushRing.tla", mode, "-optimize", "-workers", "1"])
            .env("TLX_SYMMETRY_PARANOID", "10")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{mode} failed:\n{}", run.text());
        assert!(run.stdout.contains("tau-confluence-prioritization"), "{mode} output:\n{}", run.text());
        let lean = read_single_lean(&proof_dir);
        assert!(lean.contains("namespace TlxOptimization.GeneratedConfluenceSymmetry"), "{mode} did not emit GeneratedConfluenceSymmetry");
        assert!(!lean.contains("sorry"), "{mode} certificate contained sorry");
        parse_cli_counts(&run.stdout)
    };

    let (interp_gen, interp_dist) = run_tier("-interp", "proof-interp");
    let (compile_gen, compile_dist) = run_tier("-compile", "proof-compile");
    assert_eq!((interp_gen, interp_dist), (compile_gen, compile_dist), "interp vs compile reduced counts must match");
    assert!(
        interp_dist < plain_dist && interp_gen < plain_gen,
        "composed counts ({interp_gen}, {interp_dist}) must strictly beat plain ({plain_gen}, {plain_dist})"
    );
}

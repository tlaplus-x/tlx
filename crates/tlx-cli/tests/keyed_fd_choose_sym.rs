//! End-to-end CLI tests for keyed functional-dependency `CHOOSE` symmetry:
//! over 6x distinct-state reduction on `KeyedFdChoose`, `-interp` vs `-compile`
//! parity under `TLX_SYMMETRY_PARANOID=10`, and counterexample trace lifting.

use std::path::Path;
use std::time::Duration;

fn fixture_dir() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../proofs/symmetry")
}

fn parse_distinct(out: &str) -> u64 {
    let line = tlx_testkit::cli::counts(out)
        .into_iter()
        .find(|l| l.contains("distinct states found"))
        .unwrap_or_else(|| panic!("missing distinct states line:\n{out}"));
    let before = line.split(" distinct states found").next().unwrap();
    before.split_whitespace().last().unwrap().replace(',', "").parse().expect("distinct count")
}

#[test]
fn keyed_fd_choose_achieves_over_6x_reduction_and_interp_compile_agree() {
    let dir = tlx_testkit::TempDir::new("keyed-fd-cli");
    let spec = fixture_dir().join("KeyedFdChoose.tla");

    // 1. Full unconstrained `KeyedFdChoose` in `-compile`: >6x (actually ~10.87x) distinct-state reduction.
    let unred = tlx_testkit::tlx_default!()
        .args(["check", spec.to_str().unwrap(), "-compile", "-noautosymmetry"])
        .dir(&dir)
        .timeout(Duration::from_secs(90))
        .run();
    assert_eq!(unred.code, 0, "unreduced failed:\n{}", unred.text());
    let unred_distinct = parse_distinct(&unred.stdout);

    let proof_dir = dir.join("proofs_full");
    let red = tlx_testkit::tlx_default!()
        .args(["check", spec.to_str().unwrap(), "-compile"])
        .env("TLX_PROOF_DIR", &proof_dir)
        .env("TLX_SYMMETRY_PARANOID", "10")
        .dir(&dir)
        .timeout(Duration::from_secs(90))
        .run();
    assert_eq!(red.code, 0, "reduced failed:\n{}", red.text());
    assert!(red.stdout.contains("(symmetry-reduced)"), "expected symmetry-reduced:\n{}", red.text());
    assert!(red.stdout.contains("Permutations(RM) x Permutations(Acceptor)"), "expected full product group:\n{}", red.text());
    let red_distinct = parse_distinct(&red.stdout);
    assert!(
        unred_distinct >= red_distinct * 6,
        "expected >6x distinct-state reduction on KeyedFdChoose: unreduced={unred_distinct}, reduced={red_distinct}"
    );

    // 2. Constrained `KeyedFdChoose` (`Cardinality(msgs) <= 6`): exact `-interp` vs `-compile`
    //    agreement under `TLX_SYMMETRY_PARANOID=10` and `GeneratedKeyedChooseSymmetry` emission.
    let base_tla = std::fs::read_to_string(&spec).unwrap();
    let base_cfg = std::fs::read_to_string(fixture_dir().join("KeyedFdChoose.cfg")).unwrap();
    let bounded_tla = base_tla.replace("====", "MsgBound == Cardinality(msgs) <= 6\n====");
    let bounded_cfg = format!("{base_cfg}CONSTRAINT MsgBound\n");
    dir.write("KeyedFdChoose.tla", &bounded_tla);
    dir.write("KeyedFdChoose.cfg", &bounded_cfg);

    let proof_interp = dir.join("proofs_interp");
    let interp = tlx_testkit::tlx_default!()
        .args(["check", "KeyedFdChoose.tla", "-interp"])
        .env("TLX_PROOF_DIR", &proof_interp)
        .env("TLX_SYMMETRY_PARANOID", "10")
        .dir(&dir)
        .timeout(Duration::from_secs(90))
        .run();
    let compile = tlx_testkit::tlx_default!()
        .args(["check", "KeyedFdChoose.tla", "-compile"])
        .env("TLX_PROOF_DIR", dir.join("proofs_compile"))
        .env("TLX_SYMMETRY_PARANOID", "10")
        .dir(&dir)
        .timeout(Duration::from_secs(90))
        .run();
    assert_eq!(interp.code, 0, "interp failed:\n{}", interp.text());
    assert_eq!(compile.code, 0, "compile failed:\n{}", compile.text());
    assert!(interp.stdout.contains("(symmetry-reduced)"));
    assert!(compile.stdout.contains("(symmetry-reduced)"));
    assert_eq!(
        tlx_testkit::cli::counts(&interp.stdout),
        tlx_testkit::cli::counts(&compile.stdout),
        "interp and compile counts must agree:\ninterp:\n{}\ncompile:\n{}",
        interp.text(),
        compile.text()
    );

    let certs: Vec<_> = std::fs::read_dir(&proof_interp)
        .unwrap()
        .filter_map(|e| {
            let p = e.ok()?.path().join("Optimization.lean");
            p.is_file().then_some(p)
        })
        .collect();
    assert_eq!(certs.len(), 1, "expected 1 generated Optimization.lean");
    let cert_src = std::fs::read_to_string(&certs[0]).unwrap();
    assert!(cert_src.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    assert!(!cert_src.contains("sorry"));
}

#[test]
fn keyed_fd_choose_counterexample_trace_matches_unreduced_across_tiers() {
    let dir = tlx_testkit::TempDir::new("keyed-fd-cex");
    let base_tla = std::fs::read_to_string(fixture_dir().join("KeyedFdChoose.tla")).unwrap();
    let base_cfg = std::fs::read_to_string(fixture_dir().join("KeyedFdChoose.cfg")).unwrap();
    let tla =
        base_tla.replace("====", "NoBal1Prepared == ~ \\E m \\in msgs : m.type = \"phase2a\" /\\ m.bal = 1 /\\ m.val = \"prepared\"\n====");
    let cfg = format!("{base_cfg}INVARIANT NoBal1Prepared\n");
    dir.write("KeyedFdChoose.tla", &tla);
    dir.write("KeyedFdChoose.cfg", &cfg);

    for tier in ["-interp", "-compile"] {
        let unred = tlx_testkit::tlx_default!()
            .args(["check", "KeyedFdChoose.tla", tier, "-noautosymmetry"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        let red = tlx_testkit::tlx_default!()
            .args(["check", "KeyedFdChoose.tla", tier])
            .env("TLX_PROOF_DIR", dir.join(format!("proofs_{}", &tier[1..])))
            .env("TLX_SYMMETRY_PARANOID", "10")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(unred.code, 12, "unreduced {tier} should violate NoBal1Prepared:\n{}", unred.text());
        assert_eq!(red.code, 12, "reduced {tier} should violate NoBal1Prepared:\n{}", red.text());
        assert!(red.stdout.contains("Invariant NoBal1Prepared is violated"), "{tier}:\n{}", red.text());
        assert!(red.stdout.contains("State 1: <Initial predicate>"), "{tier}:\n{}", red.text());
        assert!(!red.stdout.contains("trace could not be reconstructed"), "{tier}:\n{}", red.text());
    }
}

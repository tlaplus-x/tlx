//! End-to-end CLI tests for injective-memo fresh-slot allocator `CHOOSE` orbit
//! symmetry and reconstructible `VIEW`s: distinct-state reduction, `-interp` vs
//! `-compile` parity under `TLX_PARANOID=1` and `TLX_SYMMETRY_PARANOID=10`,
//! Lean certificate emission, and counterexample trace replay across tiers.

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
fn fresh_alloc_choose_reduces_and_interp_compile_paranoid_agree() {
    let dir = tlx_testkit::TempDir::new("fresh-alloc-cli");
    let spec = fixture_dir().join("FreshAllocChoose.tla");

    let unred = tlx_testkit::tlx_default!()
        .args(["check", spec.to_str().unwrap(), "-interp", "-tlc"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(unred.code, 0, "unreduced -tlc failed:\n{}", unred.text());
    let unred_distinct = parse_distinct(&unred.stdout);

    // Default mode (without `-optimize`) must leave OrbitSafety off and record
    // the `-stats` note rather than regressing zero-copy ProjectedView speed.
    let def_mode = tlx_testkit::tlx_default!()
        .args(["check", spec.to_str().unwrap(), "-interp", "-stats"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(def_mode.code, 0, "default-mode -interp failed:\n{}", def_mode.text());
    assert!(!def_mode.stdout.contains("(symmetry-reduced)"), "default mode must not activate OrbitSafety:\n{}", def_mode.text());
    assert_eq!(parse_distinct(&def_mode.stdout), unred_distinct, "default mode distinct count must match baseline");
    assert!(def_mode.stderr.contains("requires -optimize"), "default mode -stats must note -optimize gate:\n{}", def_mode.text());

    let proof_interp = dir.join("proofs_interp");
    let interp = tlx_testkit::tlx_default!()
        .args(["check", spec.to_str().unwrap(), "-interp", "-optimize"])
        .env("TLX_PROOF_DIR", &proof_interp)
        .env("TLX_SYMMETRY_PARANOID", "10")
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(interp.code, 0, "reduced -interp failed:\n{}", interp.text());
    assert!(interp.stdout.contains("(symmetry-reduced)"), "expected symmetry-reduced:\n{}", interp.text());
    assert!(interp.stdout.contains("Permutations(Hash)"), "expected Permutations(Hash):\n{}", interp.text());
    assert!(
        interp.stdout.contains("Aut(Node, PrivKey, PubKey; order 2)"),
        "expected coupled Aut(Node, PrivKey, PubKey; order 2):\n{}",
        interp.text()
    );
    let red_distinct = parse_distinct(&interp.stdout);
    assert!(
        unred_distinct >= red_distinct * 2,
        "expected >= 2x distinct-state reduction on FreshAllocChoose: unreduced={unred_distinct}, reduced={red_distinct}"
    );

    let compile = tlx_testkit::tlx_default!()
        .args(["check", spec.to_str().unwrap(), "-compile", "-optimize"])
        .env("TLX_PROOF_DIR", dir.join("proofs_compile"))
        .env("TLX_PARANOID", "1")
        .env("TLX_SYMMETRY_PARANOID", "10")
        .dir(&dir)
        .timeout(Duration::from_secs(90))
        .run();
    assert_eq!(compile.code, 0, "reduced -compile paranoid failed:\n{}", compile.text());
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
    assert!(cert_src.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert_src.contains("sorry"));
}

#[test]
fn fresh_alloc_choose_counterexample_matches_unreduced_across_tiers() {
    let dir = tlx_testkit::TempDir::new("fresh-alloc-cex");
    let base_tla = std::fs::read_to_string(fixture_dir().join("FreshAllocChoose.tla")).unwrap();
    let base_cfg = std::fs::read_to_string(fixture_dir().join("FreshAllocChoose.cfg")).unwrap();
    let tla = base_tla.replace(
        "====",
        "NoTxCommitted == ~ \\E n \\in Node, h \\in Hash : ledger[n][h] /= NoBlock /\\ ledger[n][h].block.kind = \"tx\"\n====",
    );
    let cfg = format!("{base_cfg}INVARIANT NoTxCommitted\n");
    dir.write("FreshAllocChoose.tla", &tla);
    dir.write("FreshAllocChoose.cfg", &cfg);

    for tier in ["-interp", "-compile"] {
        let unred = tlx_testkit::tlx_default!()
            .args(["check", "FreshAllocChoose.tla", tier, "-noautosymmetry"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        let red = tlx_testkit::tlx_default!()
            .args(["check", "FreshAllocChoose.tla", tier, "-optimize"])
            .env("TLX_PROOF_DIR", dir.join(format!("proofs_{}", &tier[1..])))
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(unred.code, 12, "unreduced {tier} should report invariant violation:\n{}", unred.text());
        assert_eq!(red.code, 12, "reduced {tier} should report invariant violation:\n{}", red.text());
        assert!(red.stdout.contains("Invariant NoTxCommitted is violated."), "missing violation message:\n{}", red.text());
        assert!(red.stdout.contains("(symmetry-reduced)"), "expected symmetry-reduced:\n{}", red.text());
    }
}

#[test]
fn nano_small_end_to_end_reduces_and_matches_baseline_if_present() {
    let nano_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../third_party/Examples/specifications/NanoBlockchain");
    let spec = nano_dir.join("MCNano.tla");
    let cfg = nano_dir.join("MCNanoSmall.cfg");
    if !spec.is_file() || !cfg.is_file() {
        return;
    }
    let dir = tlx_testkit::TempDir::new("fresh-alloc-nano-small");
    let unred = tlx_testkit::tlx_default!()
        .args(["check", "-config", cfg.to_str().unwrap(), "-tlc", "-interp", spec.to_str().unwrap()])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(unred.code, 0, "baseline MCNanoSmall -tlc -interp failed:\n{}", unred.text());
    let unred_distinct = parse_distinct(&unred.stdout);

    // Default mode (without `-optimize`) keeps MCNano unreduced and records
    // the `-optimize` gate note under `-stats`.
    let def_mode = tlx_testkit::tlx_default!()
        .args(["check", "-config", cfg.to_str().unwrap(), "-interp", "-stats", spec.to_str().unwrap()])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(def_mode.code, 0, "default-mode MCNanoSmall -interp failed:\n{}", def_mode.text());
    assert!(!def_mode.stdout.contains("(symmetry-reduced)"), "default mode must not activate OrbitSafety:\n{}", def_mode.text());
    assert_eq!(parse_distinct(&def_mode.stdout), unred_distinct, "default-mode MCNanoSmall must match unreduced distinct count");
    assert!(
        def_mode.stderr.contains("requires -optimize"),
        "default-mode MCNanoSmall -stats must note -optimize gate:\n{}",
        def_mode.text()
    );

    let proof_dir = dir.join("proofs_nano");
    let red = tlx_testkit::tlx_default!()
        .args(["check", "-config", cfg.to_str().unwrap(), "-interp", "-optimize", spec.to_str().unwrap()])
        .env("TLX_PROOF_DIR", &proof_dir)
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(red.code, 0, "reduced MCNanoSmall -interp -optimize failed:\n{}", red.text());
    assert!(red.stdout.contains("(symmetry-reduced)"), "expected symmetry-reduced:\n{}", red.text());
    assert!(red.stdout.contains("Permutations(Hash)"), "expected Permutations(Hash):\n{}", red.text());
    assert!(red.stdout.contains("Aut(PrivateKey, PublicKey, Node; order 2)"), "expected Aut subgroup:\n{}", red.text());
    assert!(red.stdout.contains("No error has been found."));
    let red_distinct = parse_distinct(&red.stdout);
    assert!(
        red_distinct * 2 < unred_distinct,
        "expected Hash symmetry to reduce strictly beyond Aut(2) on MCNanoSmall: unreduced={unred_distinct}, reduced={red_distinct}"
    );
    let certs: Vec<_> = std::fs::read_dir(&proof_dir)
        .unwrap()
        .filter_map(|e| {
            let p = e.ok()?.path().join("Optimization.lean");
            p.is_file().then_some(p)
        })
        .collect();
    assert_eq!(certs.len(), 1, "expected 1 generated Optimization.lean for MCNanoSmall");
    let cert_src = std::fs::read_to_string(&certs[0]).unwrap();
    assert!(cert_src.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(cert_src.contains("certificate_with_overrides"));
    assert!(!cert_src.contains("sorry"));
}

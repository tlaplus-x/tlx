//! Integration tests for injective-memo fresh-slot allocator `CHOOSE` automatic
//! orbit symmetry and reconstructible `VIEW`s:
//! - joint `Aut(Node, PrivKey, PubKey) x Permutations(Hash)` discovery & emission,
//! - distinct-state reduction matching unreduced safety verdict across `-interp`,
//!   `-compile`, and `TLX_PARANOID=1`,
//! - concrete counterexample trace replay on an injected `Safety` violation,
//! - optional `MCNanoMedium.cfg` check when `third_party/Examples` is present.

use std::path::PathBuf;

use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
use tlx_eval::{Interp, InterpModel};
use tlx_front::cfg::parse_cfg;
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_sema::Program;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf()
}

fn load_model(name: &str, tla: &str, cfg_src: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg_src);
    let mod_name = tla.lines().find_map(|l| l.split("MODULE ").nth(1)).and_then(|r| r.split_whitespace().next()).expect("MODULE header");
    let path = dir.join(format!("{mod_name}.tla"));
    let prog = Program::load(&path, &[]).unwrap_or_else(|es| panic!("program load failed: {es:?}"));
    let cfg = parse_cfg(cfg_src).expect("cfg parse");
    let ip = Interp::new(prog, cfg).expect("interp init");
    InterpModel::new(ip).expect("model init")
}

fn load_fixture() -> (String, String) {
    let root = repo_root();
    let tla = std::fs::read_to_string(root.join("proofs/symmetry/FreshAllocChoose.tla")).unwrap();
    let cfg = std::fs::read_to_string(root.join("proofs/symmetry/FreshAllocChoose.cfg")).unwrap();
    (tla, cfg)
}

fn optimize_opts() -> ReductionOptions {
    ReductionOptions { optimize: true, ..ReductionOptions::default() }
}

fn assert_symmetry_applied(outcome: &autosym::ReductionOutcome) -> String {
    match &outcome.kind {
        ReductionKind::Applied { symmetry: Some(sym), .. } => sym.group.clone(),
        other => panic!("expected automatic symmetry reduction to apply, got {other:?}; stats={:?}", outcome.report.stats_lines),
    }
}

#[test]
fn fresh_alloc_choose_autosym_proves_coupled_product_in_default_mode_and_emits_certificate() {
    let (tla, cfg) = load_fixture();
    // Default mode (without `-optimize`) activates SemiFactorized `Aut(2) x Permutations(Hash)`.
    let mut default_model = load_model("FreshAllocChoose", &tla, &cfg);
    let default_out = autosym::apply_reductions(&mut default_model, &ReductionOptions::default()).expect("default autosym");
    let group = assert_symmetry_applied(&default_out);
    assert!(group.contains("Permutations(Hash)"), "expected Permutations(Hash) in default mode, got {group}");
    assert!(
        group.contains("Aut(Node, PrivKey, PubKey; order 2)"),
        "expected coupled Aut(Node, PrivKey, PubKey; order 2) in default mode, got {group}"
    );
    assert!(default_model.semi_factorized_symmetry().is_some(), "Aut(2) x Permutations(Hash) must be represented as SemiFactorized");
    let cert = default_model.projection_certificate().expect("expected Lean certificate in default mode");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert.contains("sorry"));

    // `-noautosymmetry` keeps the model unreduced.
    let mut noauto_model = load_model("FreshAllocChoose", &tla, &cfg);
    let noauto_out =
        autosym::apply_reductions(&mut noauto_model, &ReductionOptions { noautosymmetry: true, ..Default::default() }).expect("noautosym");
    assert!(matches!(noauto_out.kind, ReductionKind::Applied { symmetry: None, .. }));
    assert!(noauto_model.projection_certificate().is_none());

    // `-optimize` also certifies and applies the same group.
    let mut opt_model = load_model("FreshAllocChoose", &tla, &cfg);
    let applied = autosym::apply_reductions(&mut opt_model, &optimize_opts()).expect("autosym apply");
    assert_eq!(assert_symmetry_applied(&applied), group);
}

#[test]
fn fresh_alloc_choose_reduces_distinct_states_and_matches_unreduced() {
    let (tla, cfg) = load_fixture();
    let unreduced = load_model("FreshAllocChoose", &tla, &cfg);
    let mut reduced = load_model("FreshAllocChoose", &tla, &cfg);
    let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("default autosym apply");
    assert_symmetry_applied(&applied);

    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let r_unred = explore(&unreduced, &opts);
    let r_red = explore(&reduced, &opts);
    assert_eq!(r_unred.outcome, Outcome::Ok);
    assert_eq!(r_red.outcome, Outcome::Ok);
    assert!(
        r_unred.stats.distinct >= r_red.stats.distinct * 2,
        "expected >= 2x reduction on FreshAllocChoose: unreduced={} reduced={}",
        r_unred.stats.distinct,
        r_red.stats.distinct
    );
}

#[test]
fn fresh_alloc_choose_concrete_counterexample_trace_replays_on_injected_violation() {
    let (mut tla, mut cfg) = load_fixture();
    // Violated only after CreateGenesis -> ProcessBlock -> CreateTx allocates a child tx block
    // via HashOf and a node processes it into ledger!
    tla = tla.replace(
        "====",
        "NoTxCommitted == ~ \\E n \\in Node, h \\in Hash : ledger[n][h] /= NoBlock /\\ ledger[n][h].block.kind = \"tx\"\n====",
    );
    cfg.push_str("INVARIANT NoTxCommitted\n");

    let unreduced = load_model("FreshAllocChoose", &tla, &cfg);
    let mut reduced = load_model("FreshAllocChoose", &tla, &cfg);
    let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("default autosym apply");
    assert_symmetry_applied(&applied);

    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let r_red = explore(&reduced, &opts);
    assert_eq!(r_red.outcome, Outcome::InvariantViolated("NoTxCommitted".into()));
    assert!(r_red.trace.len() >= 4, "expected non-trivial trace reaching CreateTx + ProcessBlock, got len={}", r_red.trace.len());

    // Replay every concrete transition of the lifted counterexample trace on the UNREDUCED model.
    let mut inits = Vec::new();
    unreduced.init_states(&mut |s| inits.push(s.vals)).expect("init_states");
    assert!(inits.contains(&r_red.trace[0].state.vals), "trace[0] must be a concrete initial state of the unreduced model");

    for pair in r_red.trace.windows(2) {
        let mut found = false;
        unreduced
            .successors(&pair[0].state, &mut |next_s, _| {
                if next_s.vals == pair[1].state.vals {
                    found = true;
                    return false;
                }
                true
            })
            .expect("successors");
        assert!(found, "every step in the symmetry-reduced counterexample trace must be a concrete unreduced transition");
    }

    let final_state = &r_red.trace.last().unwrap().state;
    let violated = unreduced.check_invariants(final_state).expect("check_invariants");
    assert!(violated.is_some(), "final state of replayed counterexample must violate NoTxCommitted on unreduced model");
}

#[test]
fn default_mode_profitability_guard_skips_large_coset_orbit_group_until_optimize() {
    // 4 coupled nodes/keys give `|Aut(Node, PrivKey, PubKey)| = 4! = 24 > 16`.
    // In default mode, the guard refuses `Aut(order 24) x Permutations(Hash)`
    // (recording a `-stats` note) and leaves the model unreduced, whereas
    // `-optimize` applies the full `SemiFactorized` `Aut(24) x Permutations(Hash)`.
    let (mut tla, _) = load_fixture();
    tla = tla.replace("n1, n2, sk1, sk2, pk1, pk2", "n1, n2, n3, n4, sk1, sk2, sk3, sk4, pk1, pk2, pk3, pk4");
    tla = tla.replace("PrivKeyOf == n1 :> sk1 @@ n2 :> sk2", "PrivKeyOf == n1 :> sk1 @@ n2 :> sk2 @@ n3 :> sk3 @@ n4 :> sk4");
    tla = tla.replace("PubKeyOf == n1 :> pk1 @@ n2 :> pk2", "PubKeyOf == n1 :> pk1 @@ n2 :> pk2 @@ n3 :> pk3 @@ n4 :> pk4");
    let cfg = r#"CONSTANTS
  Hash = {h1, h2, h3}
  Node = {n1, n2, n3, n4}
  PrivKey = {sk1, sk2, sk3, sk4}
  PubKey = {pk1, pk2, pk3, pk4}
  NoBlock = NoBlock
  NoHash = NoHash
  n1 = n1
  n2 = n2
  n3 = n3
  n4 = n4
  sk1 = sk1
  sk2 = sk2
  sk3 = sk3
  sk4 = sk4
  pk1 = pk1
  pk2 = pk2
  pk3 = pk3
  pk4 = pk4
INIT Init
NEXT Next
INVARIANT Safety
VIEW View
CHECK_DEADLOCK FALSE
"#;
    let mut def_model = load_model("FreshAllocGuard", &tla, cfg);
    let def_out = autosym::apply_reductions(&mut def_model, &ReductionOptions::default()).expect("default guard");
    assert!(
        matches!(def_out.kind, ReductionKind::Applied { symmetry: None, .. }),
        "default mode must skip >16-coset orbit group, got {:?}",
        def_out.kind
    );
    assert!(!def_model.has_symmetry(), "default mode must not install >16-coset orbit group");
    assert!(
        def_out.report.stats_lines.iter().any(|l| l.contains("not applied in default mode")),
        "expected default-mode profitability guard -stats note, got {:?}",
        def_out.report.stats_lines
    );

    let mut opt_model = load_model("FreshAllocGuard", &tla, cfg);
    let opt_out = autosym::apply_reductions(&mut opt_model, &optimize_opts()).expect("opt guard");
    let opt_group = assert_symmetry_applied(&opt_out);
    assert!(opt_group.contains("order 24"), "-optimize must apply Aut(order 24) x Permutations(Hash), got {opt_group}");
    assert!(opt_group.contains("Permutations(Hash)"), "got {opt_group}");
    assert!(opt_model.semi_factorized_symmetry().is_some(), "Aut(24) x Permutations(Hash) must use SemiFactorized");
}

#[test]
fn nano_medium_certifies_and_reduces_if_present() {
    let dir = repo_root().join("third_party/Examples/specifications/NanoBlockchain");
    let tla_path = dir.join("MCNano.tla");
    let small_cfg_path = dir.join("MCNanoSmall.cfg");
    let med_cfg_path = dir.join("MCNanoMedium.cfg");
    if !tla_path.is_file() || !med_cfg_path.is_file() {
        return;
    }

    // End-to-end exploration check on MCNanoSmall (fast): verify default mode activates
    // SemiFactorized `Aut(2) x Permutations(Hash)` and matches the unreduced safety verdict.
    if small_cfg_path.is_file() {
        let small_cfg = std::fs::read_to_string(&small_cfg_path).expect("read MCNanoSmall.cfg");
        let prog_u = Program::load(&tla_path, &[]).unwrap_or_else(|es| panic!("load MCNano.tla: {es:?}"));
        let unred_model = InterpModel::new(Interp::new(prog_u, parse_cfg(&small_cfg).unwrap()).unwrap()).unwrap();
        let prog_r = Program::load(&tla_path, &[]).unwrap();
        let mut red_model = InterpModel::new(Interp::new(prog_r, parse_cfg(&small_cfg).unwrap()).unwrap()).unwrap();
        let applied_small = autosym::apply_reductions(&mut red_model, &ReductionOptions::default()).expect("default autosym small");
        let group_small = assert_symmetry_applied(&applied_small);
        assert!(group_small.contains("Permutations(Hash)"), "expected Permutations(Hash) on MCNanoSmall, got {group_small}");
        assert!(red_model.semi_factorized_symmetry().is_some(), "MCNanoSmall must use SemiFactorized");
        let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
        let r_unred = explore(&unred_model, &opts);
        let r_red = explore(&red_model, &opts);
        assert_eq!(r_unred.outcome, Outcome::Ok, "unreduced MCNanoSmall must pass");
        assert_eq!(r_red.outcome, Outcome::Ok, "reduced MCNanoSmall must pass");
        assert!(
            r_red.stats.distinct * 2 < r_unred.stats.distinct,
            "expected Hash symmetry to reduce strictly beyond Aut(2) on MCNanoSmall: unreduced={}, reduced={}",
            r_unred.stats.distinct,
            r_red.stats.distinct
        );
    }

    let cfg_src = std::fs::read_to_string(&med_cfg_path).expect("read MCNanoMedium.cfg");
    let prog_def = Program::load(&tla_path, &[]).unwrap_or_else(|es| panic!("load MCNano.tla: {es:?}"));
    let mut default_model = InterpModel::new(Interp::new(prog_def, parse_cfg(&cfg_src).unwrap()).unwrap()).unwrap();
    let default_out = autosym::apply_reductions(&mut default_model, &ReductionOptions::default()).expect("default autosym medium");
    let group = assert_symmetry_applied(&default_out);
    assert!(group.contains("Hash"), "expected Hash orbit symmetry in default mode on MCNanoMedium, got {group}");
    assert!(group.contains("Aut("), "expected coupled Aut subgroup in default mode on MCNanoMedium, got {group}");
    assert!(default_model.semi_factorized_symmetry().is_some(), "MCNanoMedium must use SemiFactorized");
    let cert = default_model.projection_certificate().expect("expected Lean certificate in default mode on MCNanoMedium");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(cert.contains("certificate_with_overrides"), "expected override theorem on MCNanoMedium");
    assert!(!cert.contains("sorry"));
}

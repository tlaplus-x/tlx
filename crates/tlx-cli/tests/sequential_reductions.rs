//! End-to-end CLI tests for `DerivedStateCertificate`, sequential multi-stage
//! `DerivedState -> Erasure -> PhaseField -> OrbitQuotient` composition,
//! `IdentityTuple` `VIEW` + `Int` scalarset role-dead masking (`MCetcdraft`
//! shape), and empty vs. invalid `.cfg` `SYMMETRY` handling across `-interp`
//! and `-compile` (`TLX_PARANOID=1`, `TLX_SYMMETRY_PARANOID=1`).

use std::path::Path;
use std::process::Command;
use std::time::Duration;

const CACHED_QUORUM_SPEC: &str = include_str!("../../../proofs/derived/CachedQuorum.tla");
const CACHED_QUORUM_CFG: &str = include_str!("../../../proofs/derived/CachedQuorum.cfg");
const ZAB_SPEC: &str = include_str!("../../../proofs/derived/ZabComposed.tla");
const ZAB_CFG: &str = include_str!("../../../proofs/derived/ZabComposed.cfg");

fn parse_distinct_states(stdout: &str) -> u64 {
    for line in stdout.lines() {
        if let Some(idx) = line.find(" distinct states found") {
            let prefix = &line[..idx];
            if let Some(num) = prefix.split_whitespace().next_back() {
                if let Ok(n) = num.replace(',', "").parse::<u64>() {
                    return n;
                }
            }
        }
    }
    panic!("could not parse distinct state count from:\n{stdout}");
}

fn find_emitted_lean(proof_dir: &Path) -> std::path::PathBuf {
    let entry = std::fs::read_dir(proof_dir).expect("read proof dir").next().expect("proof slot dir").expect("dir entry");
    let path = entry.path().join("Optimization.lean");
    assert!(path.is_file(), "expected {}", path.display());
    path
}

fn verify_with_check_generated(lean_file: &Path) {
    let lean_ok = Command::new("lean").arg("--version").output().is_ok_and(|o| o.status.success());
    if !lean_ok {
        return;
    }
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap();
    let script = repo_root.join("proofs/check_generated.py");
    let out = Command::new("python3")
        .arg(&script)
        .args(["--lean", "lean", "--negative"])
        .arg(lean_file)
        .current_dir(repo_root)
        .output()
        .expect("invoke proofs/check_generated.py");
    assert!(
        out.status.success(),
        "check_generated.py --negative failed for {}:\nSTDOUT:\n{}\nSTDERR:\n{}",
        lean_file.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn zab_composed_reduces_multiplicatively_and_verifies_lean() {
    let dir = tlx_testkit::TempDir::with_spec("zab-composed", ZAB_SPEC, ZAB_CFG);

    // `-tlc` uses declared `SYMMETRY Sym` verbatim without DerivedState/Erasure/PhaseField.
    let tlc = tlx_testkit::tlx_default!()
        .check("ZabComposed.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc: {}", tlc.text());
    let tlc_states = parse_distinct_states(&tlc.stdout);

    let mut verified_lean = false;
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("ZabComposed.tla")
            .args(*args)
            .args(["-optimize", "-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("sequential-state-projection"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("composed with symmetry Permutations(Server)"), "{tier}: {}", run.text());
        let opt_states = parse_distinct_states(&run.stdout);
        assert!(opt_states < tlc_states, "{tier}: expected multiplicative reduction ({opt_states} < {tlc_states}):\n{}", run.text());
        let lean_path = find_emitted_lean(&proof_dir);
        let lean_src = std::fs::read_to_string(&lean_path).unwrap();
        assert!(lean_src.contains("namespace TlxOptimization.GeneratedSequentialSymmetry"));
        if !verified_lean {
            verify_with_check_generated(&lean_path);
            verified_lean = true;
        }
    }

    // Invariant violation variant must keep exact exit code 12 and render concrete
    // `recorder` and `learners` values in the counterexample trace.
    let bad_spec = ZAB_SPEC.replace("s \\in learners[s]", "Cardinality(learners[s]) < 2");
    let bad_spec = bad_spec.replace("EXTENDS Naturals, TLC", "EXTENDS Naturals, FiniteSets, TLC");
    let bad_dir = tlx_testkit::TempDir::with_spec("zab-composed-bad", &bad_spec, ZAB_CFG);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("ZabComposed.tla")
            .args(args)
            .args(["-optimize", "-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&bad_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 12, "{tier}: {}", run.text());
        assert!(run.stdout.contains("recorder ="), "{tier}: {}", run.text());
        assert!(run.stdout.contains("learners ="), "{tier}: {}", run.text());
    }
}

#[test]
fn mcetcdraft_shape_identity_view_and_int_scalarset_composes_role_dead_masking() {
    let spec = r#"---- MODULE MCEtcdShape ----
EXTENDS Naturals, FiniteSets

CONSTANT Server
VARIABLES state, votesGranted, matchIndex

vars == <<state, votesGranted, matchIndex>>
View == <<vars>>

Init ==
    /\ state = [i \in Server |-> "Follower"]
    /\ votesGranted = [i \in Server |-> {}]
    /\ matchIndex = [i \in Server |-> [j \in Server |-> 0]]

Timeout(i) ==
    /\ state[i] = "Follower"
    /\ state' = [state EXCEPT ![i] = "Candidate"]
    /\ votesGranted' = [votesGranted EXCEPT ![i] = {i}]
    /\ UNCHANGED matchIndex

Vote(i, j) ==
    /\ state[i] = "Candidate"
    /\ j \notin votesGranted[i]
    /\ state' = state
    /\ votesGranted' = [votesGranted EXCEPT ![i] = @ \cup {j}]
    /\ UNCHANGED matchIndex

BecomeLeader(i) ==
    /\ state[i] = "Candidate"
    /\ 2 * Cardinality(votesGranted[i]) > Cardinality(Server)
    /\ state' = [state EXCEPT ![i] = "Leader"]
    /\ matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
    /\ UNCHANGED votesGranted

AdvanceMatch(i, j) ==
    /\ state[i] = "Leader"
    /\ matchIndex[i][j] < 1
    /\ state' = state
    /\ matchIndex' = [matchIndex EXCEPT ![i][j] = 1]
    /\ UNCHANGED votesGranted

StepDown(i) ==
    /\ state[i] /= "Follower"
    /\ state' = [state EXCEPT ![i] = "Follower"]
    /\ UNCHANGED <<votesGranted, matchIndex>>

Next ==
    \/ \E i \in Server : Timeout(i)
    \/ \E i \in Server, j \in Server : Vote(i, j)
    \/ \E i \in Server : BecomeLeader(i)
    \/ \E i \in Server, j \in Server : AdvanceMatch(i, j)
    \/ \E i \in Server : StepDown(i)

Inv ==
    /\ \A i \in Server : state[i] = "Candidate" => i \in votesGranted[i]
    /\ \A i \in Server : state[i] = "Leader" => \A j \in Server : matchIndex[i][j] \in {0, 1}
====
"#;
    let cfg = "CONSTANT Server = {1, 2, 3, 4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nVIEW View\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("mcetcd-int-view", spec, cfg);

    // Compare against `-tlc` on a 3-server subset so `-tlc` finishes quickly while
    // also testing the full 4-server Int scalarset under composed reduction.
    let cfg3 = cfg.replace("{1, 2, 3, 4}", "{1, 2, 3}");
    let dir3 = tlx_testkit::TempDir::with_spec("mcetcd-int-view-3", spec, &cfg3);
    let tlc3 = tlx_testkit::tlx_default!()
        .check("MCEtcdShape.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir3)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc3.code, 0, "tlc3: {}", tlc3.text());
    let tlc3_states = parse_distinct_states(&tlc3.stdout);

    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run3 = tlx_testkit::tlx_default!()
            .check("MCEtcdShape.tla")
            .args(args)
            .args(["-optimize", "-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .dir(&dir3)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run3.code, 0, "3/{tier}: {}", run3.text());
        assert!(run3.stdout.contains("phase-field-projection"), "3/{tier}: {}", run3.text());
        assert!(run3.stdout.contains("votesGranted[*]"), "3/{tier}: {}", run3.text());
        assert!(run3.stdout.contains("matchIndex[*]"), "3/{tier}: {}", run3.text());
        assert!(run3.stdout.contains("composed with symmetry Permutations(Server)"), "3/{tier}: {}", run3.text());
        let opt3_states = parse_distinct_states(&run3.stdout);
        assert!(opt3_states * 4 < tlc3_states, "3/{tier}: expected >4x reduction ({opt3_states} vs {tlc3_states})");
    }

    // 4-server `Int` scalarset `{1, 2, 3, 4}` with `IdentityTuple` `View == <<vars>>`
    // verifies cleanly under both `-interp` and `-compile`.
    let proof_dir = dir.join("proofs-4");
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let mut cmd = tlx_testkit::tlx_default!();
        cmd.check("MCEtcdShape.tla").args(*args).args(["-optimize", "-workers", "1"]).envs(env.iter().copied()).env("TLX_PARANOID", "1");
        if idx == 0 {
            cmd.env("TLX_PROOF_DIR", &proof_dir);
        }
        let run4 = cmd.dir(&dir).timeout(Duration::from_secs(60)).run();
        assert_eq!(run4.code, 0, "4/{tier}: {}", run4.text());
        assert!(run4.stdout.contains("phase-field-projection"), "4/{tier}: {}", run4.text());
        assert!(run4.stdout.contains("composed with symmetry Permutations(Server)"), "4/{tier}: {}", run4.text());
    }
    let lean_path = find_emitted_lean(&proof_dir);
    let lean_src = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean_src.contains("namespace TlxOptimization.GeneratedFieldSymmetry"));
}

#[test]
fn derived_state_cached_quorum_positive_negative_and_perturbations() {
    let dir = tlx_testkit::TempDir::with_spec("cached-quorum", CACHED_QUORUM_SPEC, CACHED_QUORUM_CFG);
    let tlc = tlx_testkit::tlx_default!()
        .check("CachedQuorum.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc: {}", tlc.text());
    let tlc_states = parse_distinct_states(&tlc.stdout);

    let mut verified_lean = false;
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("CachedQuorum.tla")
            .args(*args)
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("derived-state-projection"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("cachedQuorum"), "{tier}: must eliminate cachedQuorum:\n{}", run.text());
        // Exact reachable bijection preserves the exact distinct-state count.
        assert_eq!(parse_distinct_states(&run.stdout), tlc_states, "{tier}: {}", run.text());
        let lean_path = find_emitted_lean(&proof_dir);
        let lean_src = std::fs::read_to_string(&lean_path).unwrap();
        assert!(lean_src.contains("namespace TlxOptimization.GeneratedDerivedState"));
        if !verified_lean {
            verify_with_check_generated(&lean_path);
            verified_lean = true;
        }
    }

    // Negative refusal: `Restart(n)` forgets to update `cachedQuorum'[n]`, leaving
    // it stale and violating `QuorumConsistent`. Must refuse `derived-state-projection`
    // and report the violation (exit 12).
    let stale_spec = CACHED_QUORUM_SPEC.replace("cachedQuorum' = [cachedQuorum EXCEPT ![n] = FALSE]", "UNCHANGED cachedQuorum");
    let stale_dir = tlx_testkit::TempDir::with_spec("cached-quorum-stale", &stale_spec, CACHED_QUORUM_CFG);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("CachedQuorum.tla")
            .args(args)
            .args(["-optimize", "-noautosymmetry", "-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&stale_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 12, "stale/{tier}: {}", run.text());
        assert!(!run.stdout.contains("cachedQuorum;"), "stale/{tier} must refuse derived cachedQuorum:\n{}", run.text());
    }

    // Syntactic perturbations: reordered & renamed variables, reversed conjunct/disjunct
    // order, helper operator wrapper, and swapped equality sides in an invariant hint.
    let perturbed = CACHED_QUORUM_SPEC
        .replace("VARIABLES votes, cfg, cachedQuorum", "VARIABLES quorumCache, configMap, ballotSet")
        .replace("votes", "ballotSet")
        .replace("cfg", "configMap")
        .replace("cachedQuorum", "quorumCache")
        .replace(
            "Next ==\n    \\/ \\E n \\in Nodes, v \\in Nodes : CastVote(n, v)\n    \\/ \\E n \\in Nodes : Restart(n)",
            "Next ==\n    \\/ \\E n \\in Nodes : Restart(n)\n    \\/ \\E n \\in Nodes, v \\in Nodes : CastVote(n, v)",
        )
        .replace(
            "QuorumConsistent ==\n    \\A n \\in Nodes : quorumCache[n] => 2 * Cardinality(ballotSet[n]) > Cardinality(configMap[n])",
            "HelperCheck(n) == IsQuorum(ballotSet[n], configMap[n]) = quorumCache[n]\nQuorumConsistent ==\n    \\A n \\in Nodes : HelperCheck(n) /\\ (quorumCache[n] => 2 * Cardinality(ballotSet[n]) > Cardinality(configMap[n]))",
        );
    let p_dir = tlx_testkit::TempDir::with_spec("cached-quorum-perturb", &perturbed, CACHED_QUORUM_CFG);
    let p_run = tlx_testkit::tlx_default!()
        .check("CachedQuorum.tla")
        .args(["-interp", "-optimize", "-noautosymmetry", "-workers", "1"])
        .env("TLX_PARANOID", "1")
        .dir(&p_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(p_run.code, 0, "perturbed: {}", p_run.text());
    assert!(p_run.stdout.contains("derived-state-projection"), "perturbed: {}", p_run.text());
    assert!(p_run.stdout.contains("quorumCache"), "perturbed: {}", p_run.text());
}

#[test]
fn empty_declared_symmetry_unblocks_projections_and_autosym_while_invalid_still_errors() {
    // Empty `.cfg` `SYMMETRY EmptySym` (`EmptySym == {}`) must NOT block
    // sequential projections or automatic symmetry discovery.
    let empty_sym_spec = ZAB_SPEC.replace("Sym == Permutations(Server)", "EmptySym == {}");
    let empty_sym_cfg = ZAB_CFG.replace("SYMMETRY Sym", "SYMMETRY EmptySym");
    let dir = tlx_testkit::TempDir::with_spec("empty-declared-sym", &empty_sym_spec, &empty_sym_cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("ZabComposed.tla")
            .args(args)
            .args(["-optimize", "-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("sequential-state-projection"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("composed with symmetry Permutations(Server)"), "{tier}: {}", run.text());
        assert!(!run.stdout.contains("EmptySym"), "{tier}: {}", run.text());
    }

    // Invalid non-ModelValue `.cfg` `SYMMETRY` (`Permutations({1, 2})`) must
    // still fail with the exact TLC/TLX validation error.
    let bad_sym_spec = r#"---- MODULE BadSym ----
EXTENDS Naturals, TLC
VARIABLE x
BadSym == Permutations({1, 2})
Init == x \in {1, 2}
Next == x' \in {1, 2}
Inv == x \in {1, 2}
====
"#;
    let bad_sym_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY BadSym\nCHECK_DEADLOCK FALSE\n";
    let bad_dir = tlx_testkit::TempDir::with_spec("invalid-int-cfg-sym", bad_sym_spec, bad_sym_cfg);
    let bad_run = tlx_testkit::tlx_default!()
        .check("BadSym.tla")
        .args(["-interp", "-workers", "1"])
        .dir(&bad_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_ne!(bad_run.code, 0, "invalid non-ModelValue SYMMETRY must fail: {}", bad_run.text());
    assert!(bad_run.text().contains("SYMMETRY permutations must map model values"), "expected ModelValue error, got:\n{}", bad_run.text());
}

#[test]
fn derived_configured_duplicate_set_cardinality_preserves_violation() {
    let spec = r#"---- MODULE DupCfgSetCard ----
EXTENDS Naturals, FiniteSets
CONSTANT S
VARIABLES cache, x
Init == cache = {2} /\ x \in {0, 1}
Next == cache' = {Cardinality(S)} /\ UNCHANGED x
Inv == cache = {2} /\ x < 2
====
"#;
    let cfg = "CONSTANT S = {1, 1}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("dup-cfg-set-card", spec, cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("DupCfgSetCard.tla")
            .args(args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 12, "default/{tier}: must report invariant violation:\n{}", run.text());
    }
}

#[test]
fn derived_residual_rewrite_preserves_partial_lookup_errors() {
    // Unrelated partial function lookup in Next must not be folded away during residual rewriting.
    let spec1 = r#"---- MODULE PartialResidual ----
EXTENDS Naturals
VARIABLES cache, x, k
Init == cache = 0 /\ x = 1 /\ k \in {0, 1}
Next == [i \in {1} |-> TRUE][x] /\ x' = 2 /\ UNCHANGED <<cache, k>>
Inv == cache = 0 /\ k < 2
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir1 = tlx_testkit::TempDir::with_spec("partial-residual", spec1, cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("PartialResidual.tla")
            .args(args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir1)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 75, "unrelated/{tier}: must preserve out-of-domain error:\n{}", run.text());
    }

    // Derived KeyedMap applied to an unproven out-of-domain state variable `x` must also keep exit 75.
    let spec2 = r#"---- MODULE PartialDerivedMap ----
EXTENDS Naturals
VARIABLES cache, x, k
Init == cache = [i \in {1} |-> TRUE] /\ x = 1 /\ k \in {0, 1}
Next == cache[x] /\ x' = 2 /\ UNCHANGED <<cache, k>>
Inv == k < 2
====
"#;
    let dir2 = tlx_testkit::TempDir::with_spec("partial-derived-map", spec2, cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("PartialDerivedMap.tla")
            .args(args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir2)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 75, "derived-map/{tier}: must preserve out-of-domain error:\n{}", run.text());
    }
}

#[test]
fn derived_plus_equiv_symmetry_without_phase_field_verifies_lean() {
    let spec = r#"---- MODULE DerivedEquivSym ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES owner, cache
Sym == Permutations(Nodes)
Init == owner \in Nodes /\ cache = {owner}
Next == owner' \in Nodes /\ cache' = {owner'}
Inv == owner \in cache
====
"#;
    let cfg = "CONSTANT Nodes = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("derived-equiv-sym", spec, cfg);

    let mut verified_lean = false;
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("DerivedEquivSym.tla")
            .args(*args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{tier}: {}", run.text());
        assert!(run.stdout.contains("derived-state-projection"), "{tier}: {}", run.text());
        assert!(run.stdout.contains("composed with symmetry"), "{tier}: {}", run.text());
        assert_eq!(parse_distinct_states(&run.stdout), 1, "{tier}: {}", run.text());
        let lean_path = find_emitted_lean(&proof_dir);
        let lean_src = std::fs::read_to_string(&lean_path).unwrap();
        assert!(lean_src.contains("namespace TlxOptimization.GeneratedSequentialSymmetry"));
        if !verified_lean {
            verify_with_check_generated(&lean_path);
            verified_lean = true;
        }
    }

    // Also exercise `DerivedState + Erasure + EquivSym` (no `PhaseField`) with
    // multiple `Next` branches and `CONSTRAINT` in Lean 4.
    let erased_spec = r#"---- MODULE DerivedErasedEquivSym ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES owner, cache, tag
Sym == Permutations(Nodes)
Init == owner \in Nodes /\ cache = {owner} /\ tag = "init"
Next ==
    \/ (owner' \in Nodes /\ cache' = {owner'} /\ tag' = "move")
    \/ (UNCHANGED <<owner, cache>> /\ tag' = "idle")
Inv == owner \in cache
====
"#;
    let erased_cfg =
        "CONSTANT Nodes = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let erased_dir = tlx_testkit::TempDir::with_spec("derived-erased-equiv-sym", erased_spec, erased_cfg);
    let erased_proof = erased_dir.join("proofs");
    let erased_run = tlx_testkit::tlx_default!()
        .check("DerivedErasedEquivSym.tla")
        .args(["-interp", "-workers", "1"])
        .env("TLX_PARANOID", "1")
        .env("TLX_SYMMETRY_PARANOID", "1")
        .env("TLX_PROOF_DIR", &erased_proof)
        .dir(&erased_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(erased_run.code, 0, "erased: {}", erased_run.text());
    assert!(erased_run.stdout.contains("sequential-state-projection"), "erased: {}", erased_run.text());
    assert!(erased_run.stdout.contains("composed with symmetry"), "erased: {}", erased_run.text());
    assert_eq!(parse_distinct_states(&erased_run.stdout), 1, "erased: {}", erased_run.text());
    let erased_lean = find_emitted_lean(&erased_proof);
    assert!(std::fs::read_to_string(&erased_lean).unwrap().contains("namespace TlxOptimization.GeneratedSequentialSymmetry"));
    verify_with_check_generated(&erased_lean);
}

#[test]
fn constrained_sequential_proofs_verify_lean_with_and_without_symmetry() {
    let constrained_cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("zab-constrained", ZAB_SPEC, constrained_cfg);

    // Without symmetry (`GeneratedSequentialProjection` constrained).
    let proof_dir_nosym = dir.join("proofs-nosym");
    let nosym = tlx_testkit::tlx_default!()
        .check("ZabComposed.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", &proof_dir_nosym)
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(nosym.code, 0, "nosym: {}", nosym.text());
    assert!(nosym.stdout.contains("sequential-state-projection"), "nosym: {}", nosym.text());
    let nosym_lean = find_emitted_lean(&proof_dir_nosym);
    assert!(std::fs::read_to_string(&nosym_lean).unwrap().contains("namespace TlxOptimization.GeneratedSequentialProjection"));
    verify_with_check_generated(&nosym_lean);

    // With automatic symmetry (`GeneratedSequentialSymmetry` constrained).
    let proof_dir_sym = dir.join("proofs-sym");
    let sym = tlx_testkit::tlx_default!()
        .check("ZabComposed.tla")
        .args(["-interp", "-workers", "1"])
        .env("TLX_PARANOID", "1")
        .env("TLX_SYMMETRY_PARANOID", "1")
        .env("TLX_PROOF_DIR", &proof_dir_sym)
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(sym.code, 0, "sym: {}", sym.text());
    assert!(sym.stdout.contains("sequential-state-projection"), "sym: {}", sym.text());
    assert!(sym.stdout.contains("composed with symmetry Permutations(Server)"), "sym: {}", sym.text());
    let sym_lean = find_emitted_lean(&proof_dir_sym);
    assert!(std::fs::read_to_string(&sym_lean).unwrap().contains("namespace TlxOptimization.GeneratedSequentialSymmetry"));
    verify_with_check_generated(&sym_lean);
}

#[test]
fn derived_state_respects_default_phase_field_merge_gate_and_preserves_compound_fallback() {
    // Scalar-only derived constant (`cache = 0`) alongside a non-merging PhaseField (`buf` dead in "idle"
    // but never taking two values in "idle") must decline in default mode.
    let scalar_spec = r#"---- MODULE NoMergePhaseDerivedScalar ----
EXTENDS Naturals
VARIABLES phase, buf, cache
Init == phase = "idle" /\ buf = 0 /\ cache = 0
Next ==
    \/ (phase = "idle" /\ phase' = "busy" /\ buf' = 1 /\ UNCHANGED cache)
    \/ (phase = "busy" /\ buf = 1 /\ phase' = "done" /\ buf' = 2 /\ UNCHANGED cache)
    \/ (phase = "done" /\ UNCHANGED <<phase, buf, cache>>)
Inv == cache = 0 /\ (phase = "busy" => buf = 1)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir1 = tlx_testkit::TempDir::with_spec("no-merge-phase-derived-scalar", scalar_spec, cfg);
    let run1 = tlx_testkit::tlx_default!()
        .check("NoMergePhaseDerivedScalar.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&dir1)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(run1.code, 0, "scalar: {}", run1.text());
    assert_eq!(parse_distinct_states(&run1.stdout), 3, "scalar: {}", run1.text());
    assert!(
        !run1.stdout.contains("sequential-state-projection") && !run1.stdout.contains("phase-field-projection"),
        "scalar non-merging PhaseField must decline in default mode:\n{}",
        run1.text()
    );

    // Zero-dependency constant compound variable (`cache = {0}`) alongside the same non-merging
    // PhaseField must also decline standalone `derived-state-projection` (constants are already
    // interned once and save zero heap allocations).
    let const_compound_spec = scalar_spec.replace("cache = 0", "cache = {0}");
    let dir_const = tlx_testkit::TempDir::with_spec("no-merge-phase-derived-const-compound", &const_compound_spec, cfg);
    let run_const = tlx_testkit::tlx_default!()
        .check("NoMergePhaseDerivedScalar.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&dir_const)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(run_const.code, 0, "const-compound: {}", run_const.text());
    assert_eq!(parse_distinct_states(&run_const.stdout), 3, "const-compound: {}", run_const.text());
    assert!(
        !run_const.stdout.contains("derived-state-projection") && !run_const.stdout.contains("sequential-state-projection"),
        "zero-dep constant compound variable must not install standalone DerivedState:\n{}",
        run_const.text()
    );

    // State-dependent compound derived coordinate (`cache = {phase}`) alongside the same
    // non-merging PhaseField must decline `sequential-state-projection` (PhaseField merges
    // nothing) while falling back to standalone `derived-state-projection (cache)`.
    let compound_spec = r#"---- MODULE NoMergePhaseDerivedCompound ----
EXTENDS Naturals
VARIABLES phase, buf, cache
Init == phase = "idle" /\ buf = 0 /\ cache = {phase}
Next ==
    \/ (phase = "idle" /\ phase' = "busy" /\ buf' = 1 /\ cache' = {phase'})
    \/ (phase = "busy" /\ buf = 1 /\ phase' = "done" /\ buf' = 2 /\ cache' = {phase'})
    \/ (phase = "done" /\ UNCHANGED <<phase, buf, cache>>)
Inv == phase \in cache /\ (phase = "busy" => buf = 1)
====
"#;
    let dir2 = tlx_testkit::TempDir::with_spec("no-merge-phase-derived-compound", compound_spec, cfg);
    let run2 = tlx_testkit::tlx_default!()
        .check("NoMergePhaseDerivedCompound.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .dir(&dir2)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(run2.code, 0, "compound: {}", run2.text());
    assert_eq!(parse_distinct_states(&run2.stdout), 3, "compound: {}", run2.text());
    assert!(
        run2.stdout.contains("derived-state-projection") && !run2.stdout.contains("sequential-state-projection"),
        "state-dependent compound DerivedState fallback must install when PhaseField fails merge gate:\n{}",
        run2.text()
    );
}

#[test]
fn derived_point_update_preserves_prestate_actor_and_partial_index_errors() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // Pre-state actor `x` in `[cache EXCEPT ![x] = 1 - x]` with `x' = 1 - x`
    // writes the opposite value at old `x` and violates `Inv` (exit 12).
    let prestate_spec = r#"---- MODULE PrestateActorExcept ----
EXTENDS Naturals
VARIABLES cache, x
Init == cache = [i \in {0, 1} |-> i] /\ x \in {0, 1}
Next == x' = 1 - x /\ cache' = [cache EXCEPT ![x] = 1 - x]
Inv == x < 2 /\ \A i \in {0, 1} : cache[i] = i
====
"#;
    let dir1 = tlx_testkit::TempDir::with_spec("prestate-actor-except", prestate_spec, cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("PrestateActorExcept.tla")
            .args(args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir1)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 12, "prestate-actor/{tier}: must report invariant violation:\n{}", run.text());
    }

    // Partial EXCEPT index `<<1>>[x]` errors at `x = 2` (exit 75); eliminating
    // `cache` must not drop evaluation of the index expression.
    let partial_idx_spec = r#"---- MODULE PartialExceptIndex ----
EXTENDS Naturals
VARIABLES cache, x, k
Init == cache = [i \in {1} |-> TRUE] /\ x = 1 /\ k \in {0, 1}
Next == cache' = [cache EXCEPT ![<<1>>[x]] = TRUE] /\ x' = 2 /\ UNCHANGED k
Inv == cache[1] /\ k < 2
====
"#;
    let dir2 = tlx_testkit::TempDir::with_spec("partial-except-index", partial_idx_spec, cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("PartialExceptIndex.tla")
            .args(args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir2)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 75, "partial-idx/{tier}: must preserve out-of-bounds error:\n{}", run.text());
    }

    // Sibling scalar update with a partial condition must likewise preserve exit 75.
    let partial_scalar_spec = r#"---- MODULE PartialScalarUpdate ----
EXTENDS Naturals
VARIABLES cache, x, k
Init == cache = 0 /\ x = 1 /\ k \in {0, 1}
Next == cache' = (IF <<1>>[x] = 1 THEN 0 ELSE 0) /\ x' = 2 /\ UNCHANGED k
Inv == cache = 0 /\ k < 2
====
"#;
    let dir3 = tlx_testkit::TempDir::with_spec("partial-scalar-update", partial_scalar_spec, cfg);
    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("PartialScalarUpdate.tla")
            .args(args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir3)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 75, "partial-scalar/{tier}: must preserve out-of-bounds error:\n{}", run.text());
    }
}

#[test]
fn expanded_phase_field_branch_emits_unique_remapped_derived_table_verified_in_lean() {
    // Removing `state[s] = "LEADING"` from `StepDown` makes PhaseField expand
    // that branch across both phases. The emitted certificate must contain only
    // the single remapped `DerivedStage.stepScalarUpd` table so negative stale
    // mutations target the active table and fail Lean's `stepScalarPreserved`.
    let expanded_spec = ZAB_SPEC.replace(
        "StepDown(s) ==\n    /\\ state[s] = \"LEADING\"\n    /\\ state' = [state EXCEPT ![s] = \"ELECTION\"]",
        "StepDown(s) ==\n    /\\ state' = [state EXCEPT ![s] = \"ELECTION\"]",
    );
    let nosym_cfg = "CONSTANT Server = {s1, s2, s3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("zab-expanded-stepdown", &expanded_spec, nosym_cfg);
    let proof_dir = dir.join("proofs");
    let run = tlx_testkit::tlx_default!()
        .check("ZabComposed.tla")
        .args(["-interp", "-noautosymmetry", "-workers", "1"])
        .env("TLX_PARANOID", "1")
        .env("TLX_PROOF_DIR", &proof_dir)
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(run.code, 0, "expanded: {}", run.text());
    assert!(run.stdout.contains("sequential-state-projection"), "expanded: {}", run.text());
    let lean_path = find_emitted_lean(&proof_dir);
    let lean_src = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean_src.contains("namespace TlxOptimization.GeneratedSequentialProjection"));
    assert!(!lean_src.contains("namespace Mapped"), "must not emit unused unmapped step tables");
    assert_eq!(lean_src.matches("def stepScalarUpd ").count(), 1, "expected unique active stepScalarUpd");
    verify_with_check_generated(&lean_path);
}

#[test]
fn derived_plus_equiv_sym_rebuilt_record_frame_falls_back_cleanly() {
    let spec = r#"---- MODULE Frame ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLES r, cache
Sym == Permutations(Nodes)
Init == \E n \in Nodes : r = [owner |-> n, val |-> 0] /\ cache = {r}
Next == \/ (\E n \in Nodes : r' = [owner |-> n, val |-> 1] /\ cache' = {r'})
        \/ (r' = [owner |-> r.owner, val |-> r.val] /\ UNCHANGED cache)
Inv == r \in cache
====
"#;
    // Declared SYMMETRY: `r' = [owner |-> r.owner, val |-> r.val]` is not
    // discharged by `EquivRule.formPreservesVar`, so composed symmetry must
    // refuse `GeneratedSequentialSymmetry` and fall back safely to declared
    // symmetry without emitting an invalid Lean certificate.
    let declared_cfg = "CONSTANT Nodes = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let dir1 = tlx_testkit::TempDir::with_spec("frame-rebuilt-record-declared", spec, declared_cfg);
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir1.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("Frame.tla")
            .args(*args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir1)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "declared/{tier}: {}", run.text());
        assert_eq!(parse_distinct_states(&run.stdout), 2, "declared/{tier}: {}", run.text());
        assert!(
            !run.stdout.contains("derived-state-projection") && !run.stdout.contains("sequential-state-projection"),
            "declared/{tier}: must fall back to unprojected declared symmetry when formPreservesVar fails:\n{}",
            run.text()
        );
        if let Ok(mut entries) = std::fs::read_dir(&proof_dir) {
            if let Some(Ok(entry)) = entries.next() {
                let lean_path = entry.path().join("Optimization.lean");
                if lean_path.is_file() {
                    verify_with_check_generated(&lean_path);
                }
            }
        }
    }

    // Automatic symmetry (no declared SYMMETRY): must never emit a broken
    // `GeneratedSequentialSymmetry` and any emitted Lean certificate must verify.
    let auto_cfg = "CONSTANT Nodes = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir2 = tlx_testkit::TempDir::with_spec("frame-rebuilt-record-auto", spec, auto_cfg);
    let mut verified_lean = false;
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir2.join(format!("proofs-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("Frame.tla")
            .args(*args)
            .args(["-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .env("TLX_SYMMETRY_PARANOID", "1")
            .env("TLX_PROOF_DIR", &proof_dir)
            .dir(&dir2)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "auto/{tier}: {}", run.text());
        let lean_path = find_emitted_lean(&proof_dir);
        let lean_src = std::fs::read_to_string(&lean_path).unwrap();
        assert!(
            !lean_src.contains("namespace TlxOptimization.GeneratedSequentialSymmetry"),
            "auto/{tier}: must not emit unprovable GeneratedSequentialSymmetry"
        );
        if !verified_lean {
            verify_with_check_generated(&lean_path);
            verified_lean = true;
        }
    }
}

#[test]
fn phase_derived_cache_does_not_displace_merging_phase_field_across_tiers() {
    // `cache = {phase}` depends on `PhaseField`'s control variable `phase`, so
    // `DerivedState` and `PhaseField` do not compose. The independent merging
    // `PhaseField` (`buf`, merging 128 states down to 65) must still take
    // priority over standalone `DerivedState (cache)` in both default mode and
    // `-optimize` across interpreter and compiled tiers.
    let spec = r#"---- MODULE Wide ----
EXTENDS Naturals
VARIABLES phase, buf, cache
Init == phase = "idle" /\ buf = 0 /\ cache = {"idle"}
Next ==
    \/ (\E n \in 0..63: phase = "idle" /\ phase' = "busy" /\ buf' = n /\ cache' = {"busy"})
    \/ (phase = "busy" /\ buf > 0 /\ phase' = "idle" /\ UNCHANGED buf /\ cache' = {"idle"})
Inv == cache = {phase} /\ (phase = "busy" => buf \in 0..63)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let dir = tlx_testkit::TempDir::with_spec("wide-phase-derived", spec, cfg);
    let baseline = tlx_testkit::tlx_default!()
        .check("Wide.tla")
        .args(["-interp", "-noproject", "-noautosymmetry", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(baseline.code, 0, "baseline: {}", baseline.text());
    assert_eq!(parse_distinct_states(&baseline.stdout), 128, "baseline: {}", baseline.text());

    for extra in [&[][..], &["-optimize"][..]] {
        for (tier, args, env) in tlx_testkit::cli::TIERS {
            let run = tlx_testkit::tlx_default!()
                .check("Wide.tla")
                .args(args)
                .args(extra)
                .args(["-noautosymmetry", "-workers", "1"])
                .envs(env.iter().copied())
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(run.code, 0, "{extra:?}/{tier}: {}", run.text());
            assert!(
                run.stdout.contains("phase-field-projection") && !run.stdout.contains("derived-state-projection"),
                "{extra:?}/{tier}: merging PhaseField must take priority over standalone DerivedState:\n{}",
                run.text()
            );
            assert_eq!(parse_distinct_states(&run.stdout), 65, "{extra:?}/{tier}: {}", run.text());
        }
    }
}

//! End-to-end CLI tests for Konnov–Widder sender-anonymous message-counting
//! (`MessageCountCertificate` and `MessageCountSymCertificate`):
//! - safety + `IndStrengthens` + `Permutations(Proc) x Permutations(Values)`
//! - `WF_vars(Next)` temporal liveness + temporal symmetry + lasso lifting
//! - syntactic perturbations (tuple vs record, 0..N-1 vs 1..N, 2 tags, `Int`
//!   scalarset, explicit `~(msg \in rcvd[p])`, scalar `SUBSET Elem`)
//! - negative refusals (sender-filtered receive, sender-reading invariant,
//!   shrinking global pool) across `-interp` and `-compile` with `TLX_PARANOID=1`.

use std::path::Path;
use std::process::Command;
use std::time::Duration;

const SAFETY_SPEC: &str = include_str!("../../../proofs/msg_count/ConsensusSafety.tla");
const SAFETY_CFG: &str = include_str!("../../../proofs/msg_count/ConsensusSafety.cfg");
const LIVENESS_SPEC: &str = include_str!("../../../proofs/msg_count/ConsensusLiveness.tla");
const LIVENESS_CFG: &str = include_str!("../../../proofs/msg_count/ConsensusLiveness.cfg");
const TUPLE_SPEC: &str = include_str!("../../../proofs/msg_count/TupleTwoTags.tla");
const TUPLE_CFG: &str = include_str!("../../../proofs/msg_count/TupleTwoTags.cfg");

fn parse_distinct_states(stdout: &str) -> u64 {
    for line in stdout.lines().rev() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("Progress(") {
            continue;
        }
        if !trimmed.contains(" states generated, ") {
            continue;
        }
        if let Some(idx) = trimmed.find(" distinct states found") {
            let prefix = &trimmed[..idx];
            if let Some(num) = prefix.split_whitespace().next_back() {
                if let Ok(n) = num.replace(',', "").parse::<u64>() {
                    return n;
                }
            }
        }
    }
    panic!("could not parse final summary distinct state count from:\n{stdout}");
}

fn find_emitted_lean(proof_dir: &Path) -> std::path::PathBuf {
    let entry = std::fs::read_dir(proof_dir).expect("read proof dir").next().expect("proof slot dir").expect("dir entry");
    let path = entry.path().join("Optimization.lean");
    assert!(path.is_file(), "expected {}", path.display());
    path
}

fn verify_with_check_generated(lean_file: &Path) {
    let lean_bin =
        Command::new("lean").arg("--version").output().is_ok_and(|o| o.status.success()).then(|| "lean".to_string()).or_else(|| {
            std::env::var("HOME").ok().and_then(|h| {
                let p = format!("{h}/.elan/bin/lean");
                Path::new(&p).is_file().then_some(p)
            })
        });
    let Some(lean_bin) = lean_bin else { return };
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap();
    let script = repo_root.join("proofs/check_generated.py");
    let out = Command::new("python3")
        .arg(&script)
        .args(["--lean", &lean_bin, "--negative"])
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
fn consensus_safety_and_symmetry_reduce_match_tlc_and_lift_counterexample() {
    let dir = tlx_testkit::TempDir::with_spec("msg-count-safety", SAFETY_SPEC, SAFETY_CFG);

    let tlc = tlx_testkit::tlx_default!()
        .check("ConsensusSafety.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc failed: {}", tlc.text());
    let tlc_states = parse_distinct_states(&tlc.stdout);

    let mut verified_standalone = false;
    let mut verified_sym = false;

    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_standalone = dir.join(format!("proof-standalone-{idx}"));
        let standalone = tlx_testkit::tlx_default!()
            .check("ConsensusSafety.tla")
            .args(*args)
            .args(["-optimize", "-noautosymmetry", "-workers", "1", "-proofdir", proof_standalone.to_str().unwrap()])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(standalone.code, 0, "{tier} standalone failed: {}", standalone.text());
        assert!(
            standalone.text().contains("message-count-projection"),
            "{tier}: expected message-count-projection:\n{}",
            standalone.text()
        );
        let standalone_states = parse_distinct_states(&standalone.stdout);
        assert!(standalone_states < tlc_states, "{tier}: standalone ({standalone_states}) must reduce vs tlc ({tlc_states})");
        if !verified_standalone {
            let lean = find_emitted_lean(&proof_standalone);
            let content = std::fs::read_to_string(&lean).unwrap();
            assert!(content.contains("namespace TlxOptimization.GeneratedMessageCount"));
            verify_with_check_generated(&lean);
            verified_standalone = true;
        }

        let proof_sym = dir.join(format!("proof-sym-{idx}"));
        let composed = tlx_testkit::tlx_default!()
            .check("ConsensusSafety.tla")
            .args(*args)
            .args(["-optimize", "-workers", "1", "-proofdir", proof_sym.to_str().unwrap()])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(composed.code, 0, "{tier} composed failed: {}", composed.text());
        assert!(composed.text().contains("message-count-projection"), "{tier}: expected message-count-projection:\n{}", composed.text());
        let composed_states = parse_distinct_states(&composed.stdout);
        assert!(
            composed_states < standalone_states,
            "{tier}: composed ({composed_states}) must reduce vs standalone ({standalone_states})"
        );
        if !verified_sym {
            let lean = find_emitted_lean(&proof_sym);
            let content = std::fs::read_to_string(&lean).unwrap();
            assert!(content.contains("namespace TlxOptimization.GeneratedMessageCountSymmetry"));
            verify_with_check_generated(&lean);
            verified_sym = true;
        }
    }

    // Buggy invariant must still be caught and lifted cleanly across `-interp` and `-compile`.
    let buggy_spec = SAFETY_SPEC
        .replace(r#"TypeOK == \A p \in Proc : pc[p] \in {"init", "sent", "done"}"#, r#"TypeOK == \A p \in Proc : pc[p] /= "done""#);
    let buggy_dir = tlx_testkit::TempDir::with_spec("msg-count-safety-bug", &buggy_spec, SAFETY_CFG);
    let tlc_bug = tlx_testkit::tlx_default!()
        .check("ConsensusSafety.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&buggy_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc_bug.code, 12, "tlc buggy expected violation: {}", tlc_bug.text());

    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("ConsensusSafety.tla")
            .args(args)
            .args(["-optimize", "-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&buggy_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 12, "{tier} buggy expected lifted violation: {}", run.text());
        assert!(run.text().contains("Invariant TypeOK is violated"), "{tier}: missing violation message:\n{}", run.text());
    }
}

#[test]
fn consensus_liveness_wf_vars_and_temporal_symmetry_match_tlc_and_lift_lasso() {
    let dir = tlx_testkit::TempDir::with_spec("msg-count-liveness", LIVENESS_SPEC, LIVENESS_CFG);

    let tlc = tlx_testkit::tlx_default!()
        .check("ConsensusLiveness.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc liveness failed: {}", tlc.text());
    let tlc_states = parse_distinct_states(&tlc.stdout);

    let mut verified_standalone = false;
    let mut verified_sym = false;

    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_standalone = dir.join(format!("proof-live-standalone-{idx}"));
        let standalone = tlx_testkit::tlx_default!()
            .check("ConsensusLiveness.tla")
            .args(*args)
            .args(["-optimize", "-noautosymmetry", "-workers", "1", "-proofdir", proof_standalone.to_str().unwrap()])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(standalone.code, 0, "{tier} temporal standalone failed: {}", standalone.text());
        assert!(
            standalone.text().contains("message-count-projection"),
            "{tier}: expected message-count-projection:\n{}",
            standalone.text()
        );
        let standalone_states = parse_distinct_states(&standalone.stdout);
        assert!(standalone_states < tlc_states, "{tier}: temporal standalone ({standalone_states}) must reduce vs tlc ({tlc_states})");
        if !verified_standalone {
            let lean = find_emitted_lean(&proof_standalone);
            let content = std::fs::read_to_string(&lean).unwrap();
            assert!(content.contains("namespace TlxOptimization.GeneratedMessageCount"));
            assert!(content.contains("theorem reduced_lasso_lifts"));
            verify_with_check_generated(&lean);
            verified_standalone = true;
        }

        let proof_sym = dir.join(format!("proof-live-sym-{idx}"));
        let composed = tlx_testkit::tlx_default!()
            .check("ConsensusLiveness.tla")
            .args(*args)
            .args(["-optimize", "-workers", "1", "-proofdir", proof_sym.to_str().unwrap()])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(composed.code, 0, "{tier} temporal sym failed: {}", composed.text());
        assert!(composed.text().contains("message-count-projection"), "{tier}: expected message-count-projection:\n{}", composed.text());
        let composed_states = parse_distinct_states(&composed.stdout);
        assert!(
            composed_states < standalone_states,
            "{tier}: temporal sym ({composed_states}) must reduce vs standalone ({standalone_states})"
        );
        if !verified_sym {
            let lean = find_emitted_lean(&proof_sym);
            let content = std::fs::read_to_string(&lean).unwrap();
            assert!(content.contains("namespace TlxOptimization.GeneratedMessageCountTemporalSymmetry"));
            assert!(content.contains("theorem quotient_lasso_lifts"));
            verify_with_check_generated(&lean);
            verified_sym = true;
        }
    }

    // Buggy liveness variant: requiring threshold 3 fails when processes split across v1/v2.
    let buggy_live = LIVENESS_SPEC.replace(">= 2", ">= 3");
    let buggy_dir = tlx_testkit::TempDir::with_spec("msg-count-live-bug", &buggy_live, LIVENESS_CFG);
    let tlc_bug = tlx_testkit::tlx_default!()
        .check("ConsensusLiveness.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&buggy_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc_bug.code, 13, "tlc buggy liveness expected violation: {}", tlc_bug.text());

    for (tier, args, env) in tlx_testkit::cli::TIERS {
        let run = tlx_testkit::tlx_default!()
            .check("ConsensusLiveness.tla")
            .args(args)
            .args(["-optimize", "-workers", "1"])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&buggy_dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 13, "{tier} buggy liveness expected lifted violation: {}", run.text());
        assert!(
            run.text().contains("Temporal property EventuallyAllDecided was violated"),
            "{tier}: missing temporal violation:\n{}",
            run.text()
        );
    }
}

#[test]
fn syntactic_perturbations_tuple_two_tags_int_scalarset_and_scalar_buffer() {
    // 1. Tuple 2-tag with 0..2 Int scalarset & `~(msg \in rcvd[p])`.
    let dir = tlx_testkit::TempDir::with_spec("msg-count-tuple-int", TUPLE_SPEC, TUPLE_CFG);
    let tlc = tlx_testkit::tlx_default!()
        .check("TupleTwoTags.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 0, "tlc tuple failed: {}", tlc.text());
    let tlc_states = parse_distinct_states(&tlc.stdout);

    let mut verified_lean = false;
    for (idx, (tier, args, env)) in tlx_testkit::cli::TIERS.iter().enumerate() {
        let proof_dir = dir.join(format!("proof-tuple-{idx}"));
        let run = tlx_testkit::tlx_default!()
            .check("TupleTwoTags.tla")
            .args(*args)
            .args(["-optimize", "-workers", "1", "-proofdir", proof_dir.to_str().unwrap()])
            .envs(env.iter().copied())
            .env("TLX_PARANOID", "1")
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(run.code, 0, "{tier} tuple failed: {}", run.text());
        assert!(run.text().contains("message-count-projection"), "{tier}: expected message-count-projection:\n{}", run.text());
        let states = parse_distinct_states(&run.stdout);
        assert!(states < tlc_states, "{tier}: tuple ({states}) must reduce vs tlc ({tlc_states})");
        if !verified_lean {
            let lean = find_emitted_lean(&proof_dir);
            let content = std::fs::read_to_string(&lean).unwrap();
            assert!(content.contains("namespace TlxOptimization.GeneratedMessageCountSymmetry"));
            assert!(content.contains("theorem sorts_valid"));
            verify_with_check_generated(&lean);
            verified_lean = true;
        }
    }

    // 2. 1..3 index domain perturbation + scalar unindexed `SUBSET Elem` buffer.
    let one_based_cfg = TUPLE_CFG.replace("{0, 1, 2}", "{1, 2, 3}");
    let one_dir = tlx_testkit::TempDir::with_spec("msg-count-one-based", TUPLE_SPEC, &one_based_cfg);
    let one_run = tlx_testkit::tlx_default!()
        .check("TupleTwoTags.tla")
        .args(["-interp", "-optimize", "-workers", "1"])
        .dir(&one_dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(one_run.code, 0, "1..3 perturbation failed: {}", one_run.text());
    assert!(one_run.text().contains("message-count-projection"));

    let scalar_spec = r#"---- MODULE ScalarBuf ----
EXTENDS Naturals, FiniteSets
CONSTANTS Senders, Values
VARIABLES sent, inbox, decided

Init == sent = {} /\ inbox = {} /\ decided = FALSE

Send ==
    \E s \in Senders, v \in Values :
        sent' = sent \cup {[val |-> v, sndr |-> s]} /\ UNCHANGED <<inbox, decided>>

Recv ==
    \E m \in sent \ inbox :
        inbox' = inbox \cup {m} /\ UNCHANGED <<sent, decided>>

Decide ==
    /\ ~decided
    /\ \E v \in Values : Cardinality({m \in inbox : m.val = v}) >= 2
    /\ decided' = TRUE
    /\ UNCHANGED <<sent, inbox>>

Next == Send \/ Recv \/ Decide
Inv == inbox \subseteq sent
====
"#;
    let scalar_cfg = "CONSTANTS Senders = {s1, s2, s3}\nValues = {v1, v2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let sdir = tlx_testkit::TempDir::with_spec("msg-count-scalar", scalar_spec, scalar_cfg);
    let stlc = tlx_testkit::tlx_default!()
        .check("ScalarBuf.tla")
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&sdir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(stlc.code, 0, "scalar tlc failed: {}", stlc.text());
    let sopt = tlx_testkit::tlx_default!()
        .check("ScalarBuf.tla")
        .args(["-compile", "-optimize", "-workers", "1"])
        .env("TLX_PARANOID", "1")
        .dir(&sdir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(sopt.code, 0, "scalar opt failed: {}", sopt.text());
    assert!(sopt.text().contains("message-count-projection"));
    assert!(parse_distinct_states(&sopt.stdout) < parse_distinct_states(&stlc.stdout));
}

#[test]
fn negative_refusals_skip_message_count_projection_and_match_tlc() {
    let cases = [
        (
            "sender-filtered-receive",
            SAFETY_SPEC.replace(
                r"/\ \E msg \in sent \ rcvd[p] :",
                r"/\ \E msg \in sent \ rcvd[p] : msg.sndr /= p /\",
            ),
        ),
        (
            "sender-reading-invariant",
            SAFETY_SPEC.replace(
                r"IndStrengthens == \A p \in Proc : rcvd[p] \subseteq sent",
                r"IndStrengthens == (\A p \in Proc : rcvd[p] \subseteq sent) /\ (\A p \in Proc : \A m \in rcvd[p] : m.sndr \in Proc)",
            ),
        ),
        (
            "shrinking-pool",
            SAFETY_SPEC.replace(
                r"Next == \E p \in Proc : Send(p) \/ Receive(p) \/ Decide(p)",
                "Drop == \\E m \\in sent : sent' = sent \\ {m} /\\ UNCHANGED <<pc, rcvd>>\nNext == Drop \\/ (\\E p \\in Proc : Send(p) \\/ Receive(p) \\/ Decide(p))",
            ),
        ),
    ];

    for (label, src) in cases {
        let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-neg-{label}"), &src, SAFETY_CFG);
        let tlc = tlx_testkit::tlx_default!()
            .check("ConsensusSafety.tla")
            .args(["-tlc", "-interp", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        let opt = tlx_testkit::tlx_default!()
            .check("ConsensusSafety.tla")
            .args(["-interp", "-optimize", "-noautosymmetry", "-workers", "1"])
            .dir(&dir)
            .timeout(Duration::from_secs(60))
            .run();
        assert_eq!(opt.code, tlc.code, "{label}: exit code mismatch:\ntlc: {}\nopt: {}", tlc.text(), opt.text());
        assert!(!opt.text().contains("message-count-projection"), "{label}: must NOT apply message-count-projection:\n{}", opt.text());
        if tlc.code == 0 {
            assert_eq!(
                parse_distinct_states(&opt.stdout),
                parse_distinct_states(&tlc.stdout),
                "{label}: distinct states must match -tlc when refused"
            );
        }
    }
}

#[test]
fn parse_distinct_states_reads_final_summary_not_progress() {
    let sample = "\
Progress(12) at 2026-12-29 18:00:00: 35,000 states generated, 8,637 distinct states found, 120 states left on queue.\n\
Model checking completed. No error has been found.\n\
42100 states generated, 10489 distinct states found, 0 states left on queue.\n";
    assert_eq!(parse_distinct_states(sample), 10489);
}

fn assert_refused_and_matches_tlc_violation(name: &str, spec: &str, cfg: &str) {
    let dir = tlx_testkit::TempDir::with_spec(&format!("msg-count-sound-{name}"), spec, cfg);
    let file = format!("{name}.tla");
    let tlc = tlx_testkit::tlx_default!()
        .check(&file)
        .args(["-tlc", "-interp", "-workers", "1"])
        .dir(&dir)
        .timeout(Duration::from_secs(60))
        .run();
    assert_eq!(tlc.code, 12, "{name}: expected -tlc invariant violation:\n{}", tlc.text());

    for (tier, args, env) in tlx_testkit::cli::TIERS {
        for extra in [&[][..], &["-optimize"][..], &["-optimize", "-noautosymmetry"][..]] {
            let run = tlx_testkit::tlx_default!()
                .check(&file)
                .args(args)
                .args(extra.iter().copied())
                .args(["-workers", "1"])
                .envs(env.iter().copied())
                .env("TLX_PARANOID", "1")
                .dir(&dir)
                .timeout(Duration::from_secs(60))
                .run();
            assert_eq!(run.code, 12, "{name} ({tier}, {extra:?}): must still catch Inv violation:\n{}", run.text());
            assert!(
                !run.text().contains("message-count-projection"),
                "{name} ({tier}, {extra:?}): must NOT apply message-count-projection:\n{}",
                run.text()
            );
        }
    }
}

#[test]
fn binder_dependent_route_and_enabled_pool_match_tlc_violations() {
    let routes_spec = r#"---- MODULE Routes ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc, Senders
VARIABLES step, sent, rcvd, route

Init ==
    /\ step = 0
    /\ sent = {[val |-> 1, sndr |-> s] : s \in Senders}
    /\ rcvd = [p \in Proc |-> {}]
    /\ route = [p \in Proc |-> p]

DeliverOne(p) ==
    /\ step < 2
    /\ \E m \in sent :
        /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
        /\ step' = step + 1
        /\ UNCHANGED <<sent, route>>

DeliverRouted ==
    /\ step = 2
    /\ \E m \in sent :
        /\ rcvd' = [j \in DOMAIN rcvd |-> IF j = route[j] THEN rcvd[route[j]] \cup {m} ELSE rcvd[j]]
        /\ step' = 3
        /\ UNCHANGED <<sent, route>>

Next == (\E p \in Proc : DeliverOne(p)) \/ DeliverRouted
Inv == step < 3 \/ Cardinality(rcvd["r1"]) = Cardinality(rcvd["r2"])
====
"#;
    let routes_cfg =
        "CONSTANTS Proc = {\"r1\", \"r2\"}\nSenders = {\"A\", \"B\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let pool_spec = r#"---- MODULE Pool ----
EXTENDS Naturals, FiniteSets
CONSTANTS Senders
VARIABLES rcvd

AllMsgs == {[val |-> 1, sndr |-> s] : s \in Senders}
HasB == [val |-> 1, sndr |-> "B"] \in rcvd
DynPool == IF ENABLED(HasB /\ UNCHANGED rcvd) THEN AllMsgs ELSE {[val |-> 1, sndr |-> "A"]}

Init == rcvd = {}
Next ==
    \/ (\E m \in AllMsgs : rcvd = {} /\ rcvd' = rcvd \cup {m})
    \/ (\E m \in DynPool : rcvd /= {} /\ rcvd' = rcvd \cup {m})
Inv == Cardinality(rcvd) < 2
====
"#;
    let pool_cfg = "CONSTANT Senders = {\"A\", \"B\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    assert_refused_and_matches_tlc_violation("Routes", routes_spec, routes_cfg);
    assert_refused_and_matches_tlc_violation("Pool", pool_spec, pool_cfg);
}

#[test]
fn nested_product_and_out_of_domain_sentinel_match_tlc_violations() {
    let pair_spec = r#"---- MODULE Pair ----
EXTENDS Naturals, FiniteSets
VARIABLES rcvd

Pool == ({1, 2} \X {1, 2}) \X {0}
Init == rcvd = {}
Next == \E m \in Pool \ rcvd : rcvd' = rcvd \cup {m}
Inv == Cardinality({m \in rcvd : m[2] = 0}) < 2
====
"#;
    let pair_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let sentinel_spec = r#"---- MODULE Sentinel ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc
VARIABLES sent, rcvd, last

Init ==
    /\ sent = {[val |-> 1, sndr |-> p] : p \in Proc}
    /\ rcvd = [p \in Proc |-> {}]
    /\ last = 1

Timeout ==
    \E i \in 0..2 :
        /\ last' = i
        /\ rcvd' = [j \in Proc |-> IF j = i THEN {} ELSE rcvd[j]]
        /\ UNCHANGED sent

Receive ==
    \E p \in Proc : \E m \in sent \ rcvd[p] :
        /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {m}]
        /\ UNCHANGED <<sent, last>>

Next == Timeout \/ Receive
TypeOK == last \in Proc
====
"#;
    let sentinel_cfg = "CONSTANT Proc = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

    assert_refused_and_matches_tlc_violation("Pair", pair_spec, pair_cfg);
    assert_refused_and_matches_tlc_violation("Sentinel", sentinel_spec, sentinel_cfg);
}

//! Integration tests for keyed functional-dependency `CHOOSE` automatic symmetry:
//! full-product group discovery, certificate emission, distinct-state reduction,
//! optional `PaxosCommit RM=2` check, and concrete counterexample trace replay.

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
    let tla = std::fs::read_to_string(root.join("proofs/symmetry/KeyedFdChoose.tla")).unwrap();
    let cfg = std::fs::read_to_string(root.join("proofs/symmetry/KeyedFdChoose.cfg")).unwrap();
    (tla, cfg)
}

fn assert_symmetry_applied(outcome: &autosym::ReductionOutcome) -> String {
    match &outcome.kind {
        ReductionKind::Applied { symmetry: Some(sym), .. } => sym.group.clone(),
        other => panic!("expected automatic symmetry reduction to apply, got {other:?}"),
    }
}

#[test]
fn keyed_fd_choose_autosym_proves_full_product_and_emits_certificate() {
    let (tla, cfg) = load_fixture();
    let mut model = load_model("KeyedFdChoose", &tla, &cfg);
    let applied = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("autosym apply");
    let group = assert_symmetry_applied(&applied);
    assert_eq!(group, "Permutations(RM) x Permutations(Acceptor)");
    let cert = model.projection_certificate().expect("expected Lean certificate");
    assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    assert!(!cert.contains("sorry"));
}

#[test]
fn single_key_fd_reduces_state_space_and_matches_unreduced() {
    let tla = r#"---- MODULE SingleKeyFdEval ----
EXTENDS Integers, FiniteSets
CONSTANTS Acceptor
Ballot == {0, 1}
Majority == {Q \in SUBSET Acceptor : Cardinality(Q) * 2 > Cardinality(Acceptor)}
RECURSIVE Maximum(_)
Maximum(S) == IF S = {} THEN -1 ELSE LET x == CHOOSE y \in S : TRUE m == Maximum(S \ {x}) IN IF x >= m THEN x ELSE m
VARIABLES accState, msgs
Init ==
  /\ accState = [a \in Acceptor |-> [mbal |-> -1, mval |-> "none", bal |-> -1]]
  /\ msgs = {}
Seed ==
  /\ ~ \E m \in msgs : m.type = "p2a" /\ m.bal = 0
  /\ msgs' = msgs \cup {[type |-> "p2a", bal |-> 0, val |-> "v0"]}
  /\ UNCHANGED accState
P1a(b) ==
  /\ msgs' = msgs \cup {[type |-> "p1a", bal |-> b]}
  /\ UNCHANGED accState
P1b(a) ==
  \E m \in msgs :
    /\ m.type = "p1a"
    /\ accState[a].bal < m.bal
    /\ accState' = [accState EXCEPT ![a].bal = m.bal]
    /\ msgs' = msgs \cup {[type |-> "p1b", bal |-> m.bal, mbal |-> accState[a].mbal, mval |-> accState[a].mval, acc |-> a]}
P2a(b) ==
  /\ ~ \E m \in msgs : m.type = "p2a" /\ m.bal = b
  /\ \E Q \in Majority :
       LET mset == {m \in msgs : m.type = "p1b" /\ m.bal = b /\ m.acc \in Q}
           maxbal == Maximum({m.mbal : m \in mset})
           val == IF maxbal = -1 THEN "v1" ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval
       IN /\ \A a \in Q : \E m \in mset : m.acc = a
          /\ msgs' = msgs \cup {[type |-> "p2a", bal |-> b, val |-> val]}
  /\ UNCHANGED accState
P2b(a) ==
  \E m \in msgs :
    /\ m.type = "p2a"
    /\ accState[a].bal <= m.bal
    /\ accState' = [accState EXCEPT ![a].mbal = m.bal, ![a].mval = m.val, ![a].bal = m.bal]
    /\ msgs' = msgs \cup {[type |-> "p2b", bal |-> m.bal, val |-> m.val, acc |-> a]}
Next == Seed \/ (\E b \in Ballot \ {0} : P1a(b) \/ P2a(b)) \/ (\E a \in Acceptor : P1b(a) \/ P2b(a))
Inv == \A a \in Acceptor : accState[a].mbal \in {-1, 0, 1}
===="#;
    let cfg = "CONSTANTS\n  Acceptor = {a1, a2, a3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let unreduced = load_model("SingleKeyFdEval", tla, cfg);
    let mut reduced = load_model("SingleKeyFdEval", tla, cfg);
    let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("autosym apply");
    assert_symmetry_applied(&applied);

    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let r_unred = explore(&unreduced, &opts);
    let r_red = explore(&reduced, &opts);
    assert_eq!(r_unred.outcome, Outcome::Ok);
    assert_eq!(r_red.outcome, Outcome::Ok);
    assert!(
        r_unred.stats.distinct >= r_red.stats.distinct * 3,
        "expected >= 3x reduction for 3 acceptors: unreduced={} reduced={}",
        r_unred.stats.distinct,
        r_red.stats.distinct
    );
}

#[test]
fn concrete_counterexample_trace_replays_on_injected_violation() {
    let (mut tla, mut cfg) = load_fixture();
    // Violated only after RMPrepare -> Phase2b(bal=0) -> Phase1a(bal=1) -> Phase1b(bal=1)
    // -> Phase2a(bal=1) executes the keyed-FD projected CHOOSE!
    tla = tla.replace("====", "NoBal1Prepared == ~ \\E m \\in msgs : m.type = \"phase2a\" /\\ m.bal = 1 /\\ m.val = \"prepared\"\n====");
    cfg.push_str("INVARIANT NoBal1Prepared\n");

    let unreduced = load_model("KeyedFdChoose", &tla, &cfg);
    let mut reduced = load_model("KeyedFdChoose", &tla, &cfg);
    let applied = autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("autosym apply");
    assert_symmetry_applied(&applied);

    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let r_red = explore(&reduced, &opts);
    assert_eq!(r_red.outcome, Outcome::InvariantViolated("NoBal1Prepared".into()));
    assert!(r_red.trace.len() >= 5, "expected non-trivial trace reaching Phase2a(bal=1), got len={}", r_red.trace.len());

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
    assert!(violated.is_some(), "final state of replayed counterexample must violate NoBal1Prepared on unreduced model");
}

#[test]
fn paxos_commit_rm2_certifies_and_achieves_reduction_if_present() {
    let tla_path = repo_root().join("third_party/Examples/specifications/transaction_commit/PaxosCommit.tla");
    let cfg_path = tla_path.with_extension("cfg");
    if !tla_path.is_file() || !cfg_path.is_file() {
        return;
    }
    let cfg_src = std::fs::read_to_string(&cfg_path).expect("read PaxosCommit.cfg");
    let prog = Program::load(&tla_path, &[]).expect("load PaxosCommit");
    let cfg = parse_cfg(&cfg_src).expect("parse cfg");
    let ip = Interp::new(prog, cfg).expect("interp");
    let mut model = InterpModel::new(ip).expect("model");
    let applied = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("autosym apply");
    assert_eq!(assert_symmetry_applied(&applied), "Permutations(RM) x Permutations(Acceptor)");
    let cert = model.projection_certificate().expect("certificate");
    assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
}

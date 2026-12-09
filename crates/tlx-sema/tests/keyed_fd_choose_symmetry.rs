//! End-to-end semantic + Lean certification tests for keyed functional-dependency
//! `CHOOSE` symmetry (`KeyedChooseEquivCertificate.lean`).

use std::path::Path;

use tlx_front::cfg::parse_cfg;
use tlx_sema::hir::{Expr, ExprKind, OpRef, RootSymbol};
use tlx_sema::optimize::{choose_symmetry_certificate_with_spec, CheckSpec};
use tlx_sema::Program;

const RULES_LEAN: &str = include_str!("../src/optimize/Rules.lean");

const KEYED_CHOOSE_THEOREMS: &[&str] = &[
    "inductive_invariant",
    "orbit_key_equivalent",
    "certificate",
    "optimization_correct",
    "specification_correct",
    "counterexample_lifts",
    "deadlock_preserved",
];

fn load_and_certify(name: &str, tla: &str, cfg_src: &str, groups: &[Vec<String>]) -> Option<String> {
    let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg_src);
    let tla_path = dir.join(format!("{name}.tla"));
    let mut prog = Program::load(&tla_path, &[]).expect("load program");
    prog.resolve_all_root();
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    let mut root_expr = |root: &str| {
        let Some(RootSymbol::Def(id)) = prog.lookup_root(root) else { panic!("missing {root}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, prog.defs[id.idx()].span)
    };
    let init = root_expr(cfg.init.as_deref().expect("INIT"));
    let next = root_expr(cfg.next.as_deref().expect("NEXT"));
    let invariants: Vec<_> = cfg.invariants.iter().map(|n| root_expr(n)).collect();
    let constraints: Vec<_> = cfg.constraints.iter().map(|n| root_expr(n)).collect();
    let action_constraints: Vec<_> = cfg.action_constraints.iter().map(|n| root_expr(n)).collect();
    let spec = CheckSpec {
        invariants: &invariants,
        init_props: &[],
        constraints: &constraints,
        action_constraints: &action_constraints,
        action_props: &[],
    };
    choose_symmetry_certificate_with_spec(&prog, &cfg, &init, &next, spec, groups)
}

fn verify_lean(label: &str, cert: &str, extra_theorems: &[&str]) {
    let standalone = format!("{RULES_LEAN}\n{cert}");
    let mut theorems: Vec<&str> = KEYED_CHOOSE_THEOREMS.to_vec();
    theorems.extend_from_slice(extra_theorems);
    tlx_testkit::lean::verify_standalone_if_available(label, &standalone, &theorems);
}

fn fixture_sources() -> (String, String, Vec<Vec<String>>) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let tla = std::fs::read_to_string(root.join("proofs/symmetry/KeyedFdChoose.tla")).unwrap();
    let cfg = std::fs::read_to_string(root.join("proofs/symmetry/KeyedFdChoose.cfg")).unwrap();
    let groups = vec![vec!["r1".into(), "r2".into()], vec!["a1".into(), "a2".into(), "a3".into()]];
    (tla, cfg, groups)
}

#[test]
fn keyed_fd_choose_fixture_certifies_and_verifies_in_lean() {
    let (tla, cfg, groups) = fixture_sources();
    let cert = load_and_certify("KeyedFdChoose", &tla, &cfg, &groups).expect("KeyedFdChoose must certify via GeneratedKeyedChooseSymmetry");
    assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    assert!(cert.contains("Expr.foldSetAC ACOp.intMax"));
    verify_lean("keyed-fd-choose", &cert, &[]);
}

#[test]
fn single_key_fd_1d_map_certifies_and_verifies_in_lean() {
    let tla = r#"---- MODULE SingleKeyFd ----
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
    let groups = vec![vec!["a1".into(), "a2".into(), "a3".into()]];
    let cert = load_and_certify("SingleKeyFd", tla, cfg, &groups).expect("1-key FD with 1D map must certify");
    assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    verify_lean("single-key-fd-1d", &cert, &[]);
}

#[test]
fn three_key_fd_3d_map_certifies_and_verifies_in_lean() {
    let tla = r#"---- MODULE ThreeKeyFd ----
EXTENDS Integers, FiniteSets
CONSTANTS Shard, RM, Acceptor
Ballot == {0, 1}
Majority == {Q \in SUBSET Acceptor : Cardinality(Q) * 2 > Cardinality(Acceptor)}
RECURSIVE Maximum(_)
Maximum(S) == IF S = {} THEN -1 ELSE LET x == CHOOSE y \in S : TRUE m == Maximum(S \ {x}) IN IF x >= m THEN x ELSE m
VARIABLES voteState, msgs
Init ==
  /\ voteState = [sh \in Shard |-> [rm \in RM |-> [acc \in Acceptor |-> [mbal |-> -1, mval |-> "none", bal |-> -1]]]]
  /\ msgs = {}
Seed(sh, rm) ==
  /\ ~ \E m \in msgs : m.type = "p2a" /\ m.sh = sh /\ m.ins = rm /\ m.bal = 0
  /\ msgs' = msgs \cup {[type |-> "p2a", sh |-> sh, ins |-> rm, bal |-> 0, val |-> "prep"]}
  /\ UNCHANGED voteState
P1a(sh, rm, b) ==
  /\ msgs' = msgs \cup {[type |-> "p1a", sh |-> sh, ins |-> rm, bal |-> b]}
  /\ UNCHANGED voteState
P1b(acc) ==
  \E m \in msgs :
    /\ m.type = "p1a"
    /\ voteState[m.sh][m.ins][acc].bal < m.bal
    /\ voteState' = [voteState EXCEPT ![m.sh][m.ins][acc].bal = m.bal]
    /\ msgs' = msgs \cup {[type |-> "p1b", sh |-> m.sh, ins |-> m.ins, bal |-> m.bal,
                           mbal |-> voteState[m.sh][m.ins][acc].mbal,
                           mval |-> voteState[m.sh][m.ins][acc].mval, acc |-> acc]}
P2a(sh, rm, b) ==
  /\ ~ \E m \in msgs : m.type = "p2a" /\ m.sh = sh /\ m.ins = rm /\ m.bal = b
  /\ \E Q \in Majority :
       LET mset == {m \in msgs : m.type = "p1b" /\ m.sh = sh /\ m.ins = rm /\ m.bal = b /\ m.acc \in Q}
           maxbal == Maximum({m.mbal : m \in mset})
           val == IF maxbal = -1 THEN "abort" ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval
       IN /\ \A acc \in Q : \E m \in mset : m.acc = acc
          /\ msgs' = msgs \cup {[type |-> "p2a", sh |-> sh, ins |-> rm, bal |-> b, val |-> val]}
  /\ UNCHANGED voteState
P2b(acc) ==
  \E m \in msgs :
    /\ m.type = "p2a"
    /\ voteState[m.sh][m.ins][acc].bal <= m.bal
    /\ voteState' = [voteState EXCEPT ![m.sh][m.ins][acc].mbal = m.bal,
                                      ![m.sh][m.ins][acc].mval = m.val,
                                      ![m.sh][m.ins][acc].bal = m.bal]
    /\ msgs' = msgs \cup {[type |-> "p2b", sh |-> m.sh, ins |-> m.ins, bal |-> m.bal, val |-> m.val, acc |-> acc]}
Next ==
  \/ \E sh \in Shard, rm \in RM : Seed(sh, rm)
  \/ \E sh \in Shard, rm \in RM, b \in Ballot \ {0} : P1a(sh, rm, b) \/ P2a(sh, rm, b)
  \/ \E acc \in Acceptor : P1b(acc) \/ P2b(acc)
Inv == \A sh \in Shard, rm \in RM, acc \in Acceptor : voteState[sh][rm][acc].mbal \in {-1, 0, 1}
===="#;
    let cfg = "CONSTANTS\n  Shard = {s1, s2}\n  RM = {r1, r2}\n  Acceptor = {a1, a2, a3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let groups = vec![vec!["s1".into(), "s2".into()], vec!["r1".into(), "r2".into()], vec!["a1".into(), "a2".into(), "a3".into()]];
    let cert = load_and_certify("ThreeKeyFd", tla, cfg, &groups).expect("3-key FD with 3D nested map must certify");
    assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    verify_lean("three-key-fd-3d", &cert, &[]);
}

#[test]
fn custom_sentinel_minimum_renamed_fields_certifies_and_verifies_in_lean() {
    let tla = r#"---- MODULE CustomSentinelMin ----
EXTENDS Integers, FiniteSets
CONSTANTS Slot, Node
Round == {1, 2}
Quorum == {Q \in SUBSET Node : Cardinality(Q) * 2 > Cardinality(Node)}
RECURSIVE Minimum(_)
Minimum(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE m == Minimum(S \ {x}) IN IF x <= m THEN x ELSE m
VARIABLES nodeState, net
Init ==
  /\ nodeState = [sl \in Slot |-> [nd \in Node |-> [vrnd |-> 0, vval |-> "nil", cur |-> 0]]]
  /\ net = {}
Seed(sl) ==
  /\ ~ \E p \in net : p.kind = "prop" /\ p.slot = sl /\ p.rnd = 1
  /\ net' = net \cup {[kind |-> "prop", slot |-> sl, rnd |-> 1, payload |-> "ok"]}
  /\ UNCHANGED nodeState
Req(sl, r) ==
  /\ net' = net \cup {[kind |-> "req", slot |-> sl, rnd |-> r]}
  /\ UNCHANGED nodeState
Ack(nd) ==
  \E p \in net :
    /\ p.kind = "req"
    /\ nodeState[p.slot][nd].cur < p.rnd
    /\ nodeState' = [nodeState EXCEPT ![p.slot][nd].cur = p.rnd]
    /\ net' = net \cup {[kind |-> "ack", slot |-> p.slot, rnd |-> p.rnd,
                         vrnd |-> nodeState[p.slot][nd].vrnd,
                         vval |-> nodeState[p.slot][nd].vval, node |-> nd]}
Propose(sl, r) ==
  /\ ~ \E p \in net : p.kind = "prop" /\ p.slot = sl /\ p.rnd = r
  /\ \E Q \in Quorum :
       LET aset == {p \in net : p.kind = "ack" /\ p.slot = sl /\ p.rnd = r /\ p.node \in Q}
           minr == Minimum({p.vrnd : p \in aset})
           chosen == IF minr = 0 THEN "fallback" ELSE (CHOOSE p \in aset : p.vrnd = minr).vval
       IN /\ \A nd \in Q : \E p \in aset : p.node = nd
          /\ net' = net \cup {[kind |-> "prop", slot |-> sl, rnd |-> r, payload |-> chosen]}
  /\ UNCHANGED nodeState
Vote(nd) ==
  \E p \in net :
    /\ p.kind = "prop"
    /\ nodeState[p.slot][nd].cur <= p.rnd
    /\ nodeState' = [nodeState EXCEPT ![p.slot][nd].vrnd = p.rnd,
                                      ![p.slot][nd].vval = p.payload,
                                      ![p.slot][nd].cur = p.rnd]
    /\ net' = net \cup {[kind |-> "vote", slot |-> p.slot, rnd |-> p.rnd, payload |-> p.payload, node |-> nd]}
Next ==
  \/ \E sl \in Slot : Seed(sl)
  \/ \E sl \in Slot, r \in Round \ {1} : Req(sl, r) \/ Propose(sl, r)
  \/ \E nd \in Node : Ack(nd) \/ Vote(nd)
Inv == \A sl \in Slot, nd \in Node : nodeState[sl][nd].vrnd \in {0, 1, 2}
===="#;
    let cfg = "CONSTANTS\n  Slot = {s1, s2}\n  Node = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let groups = vec![vec!["s1".into(), "s2".into()], vec!["n1".into(), "n2".into(), "n3".into()]];
    let cert =
        load_and_certify("CustomSentinelMin", tla, cfg, &groups).expect("custom sentinel 0/nil + Minimum + renamed fields must certify");
    assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    assert!(cert.contains("Expr.foldSetAC ACOp.intMin"));
    verify_lean("custom-sentinel-min", &cert, &[]);
}

#[test]
fn constrained_model_certifies_and_verifies_in_lean() {
    let (mut tla, mut cfg, groups) = fixture_sources();
    tla = tla.replace("====", "StateBound == Cardinality(msgs) <= 6\nActBound == msgs' # {}\n====");
    cfg.push_str("CONSTRAINT StateBound\nACTION_CONSTRAINT ActBound\n");
    let cert = load_and_certify("KeyedFdChoose", &tla, &cfg, &groups).expect("constrained KeyedFdChoose must certify");
    assert!(cert.contains("constrained_certificate"));
    verify_lean("keyed-fd-constrained", &cert, &["constrained_certificate"]);
}

#[test]
fn syntactic_perturbations_certify() {
    let (base_tla, cfg, groups) = fixture_sources();
    let p1 = base_tla.replace(
        r#"~ \E m \in msgs : m.type = "phase2a" /\ m.ins = rm /\ m.bal = bal"#,
        r#"~ \E m \in msgs : "phase2a" = m.type /\ bal = m.bal /\ rm = m.ins"#,
    );
    let p2 = base_tla.replace(
        r#"m.type = "phase1b" /\ m.ins = rm /\ m.bal = bal /\ m.acc \in Q"#,
        r#""phase1b" = m.type /\ m.acc \in Q /\ bal = m.bal /\ rm = m.ins"#,
    );
    let p3 = base_tla.replace(
        r#"val == IF maxbal = -1 THEN "aborted" ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval"#,
        r#"val == IF -1 # maxbal THEN (CHOOSE m \in mset : maxbal = m.mbal).mval ELSE "aborted""#,
    );
    let combined = p1
        .replace(
            r#"m.type = "phase1b" /\ m.ins = rm /\ m.bal = bal /\ m.acc \in Q"#,
            r#""phase1b" = m.type /\ m.acc \in Q /\ bal = m.bal /\ rm = m.ins"#,
        )
        .replace(
            r#"val == IF maxbal = -1 THEN "aborted" ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval"#,
            r#"val == IF -1 # maxbal THEN (CHOOSE m \in mset : maxbal = m.mbal).mval ELSE "aborted""#,
        );
    let p4 = base_tla.replace(
        "Phase1a(rm, bal) ==\n  /\\ Send([type |-> \"phase1a\", ins |-> rm, bal |-> bal])",
        "Phase1a(rm, bal) ==\n  /\\ (CHOOSE k \\in {0, 1} : TRUE) \\in {0, 1}\n  /\\ Send([type |-> \"phase1a\", ins |-> rm, bal |-> bal])",
    );
    // Upstream PaxosCommit writes `m.bal` to both `bal` (overwritten by Phase1b) and `mbal`
    // (the active key field), testing multi-candidate provenance key-binding inference.
    let p5 = base_tla
        .replace(
            "aState' = [aState EXCEPT ![m.ins][acc].mbal = m.bal,\n                                ![m.ins][acc].mval = m.val,\n                                ![m.ins][acc].bal  = m.bal]",
            "aState' = [aState EXCEPT ![m.ins][acc].bal  = m.bal,\n                                ![m.ins][acc].mbal = m.bal,\n                                ![m.ins][acc].mval = m.val]",
        )
        .replace(
            "RMChooseToAbort(rm) ==\n  /\\ rmState[rm] = \"working\"\n  /\\ rmState' = [rmState EXCEPT ![rm] = \"aborted\"]\n  /\\ UNCHANGED <<aState, msgs>>",
            "RMChooseToAbort(rm) ==\n  /\\ rmState[rm] = \"working\"\n  /\\ rmState' = [rmState EXCEPT ![rm] = \"aborted\"]\n  /\\ Send([type |-> \"phase2a\", ins |-> rm, bal |-> 0, val |-> \"aborted\"])\n  /\\ UNCHANGED aState",
        );
    for (label, tla) in [
        ("reordered_not_exists", p1),
        ("reordered_mset", p2),
        ("swapped_if_neq", p3),
        ("combined", combined),
        ("total_unhoisted_key_free_choose", p4),
        ("dual_key_field_order_and_second_oneshot_sender", p5),
    ] {
        assert_ne!(tla, base_tla, "perturbation {label} must modify spec text");
        let cert = load_and_certify("KeyedFdChoose", &tla, &cfg, &groups)
            .unwrap_or_else(|| panic!("syntactic perturbation `{label}` must certify"));
        assert!(cert.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    }
}

#[test]
fn negative_soundness_controls_fail_closed() {
    let (base_tla, cfg, groups) = fixture_sources();
    let cases: &[(&str, &str, &str)] = &[
        ("missing_phase2a_key_absence_guard", r#"/\ ~ \E m \in msgs : m.type = "phase2a" /\ m.ins = rm /\ m.bal = bal"#, "/\\ TRUE"),
        (
            "conflicting_duplicate_pin_in_key_absence",
            r#"~ \E m \in msgs : m.type = "phase2a" /\ m.ins = rm /\ m.bal = bal"#,
            r#"~ \E m \in msgs : m.type = "phase2a" /\ m.ins = rm /\ m.bal = -1 /\ m.bal = bal"#,
        ),
        (
            "missing_maxbal_sentinel_guard",
            r#"val == IF maxbal = -1 THEN "aborted" ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval"#,
            r#"val == (CHOOSE m \in mset : m.mbal = maxbal).mval"#,
        ),
        (
            "omit_ins_pin_from_mset",
            r#"mset == {m \in msgs : m.type = "phase1b" /\ m.ins = rm /\ m.bal = bal /\ m.acc \in Q}"#,
            r#"mset == {m \in msgs : m.type = "phase1b" /\ m.bal = bal /\ m.acc \in Q}"#,
        ),
        (
            "project_non_value_acc_field",
            r#"val == IF maxbal = -1 THEN "aborted" ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval"#,
            r#"val == IF maxbal = -1 THEN "aborted" ELSE (CHOOSE m \in mset : m.mbal = maxbal).acc"#,
        ),
        (
            "choose_nested_inside_quantifier",
            r#"/\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])"#,
            r#"/\ \A dummy \in {0, 1} : (IF maxbal = -1 THEN "aborted" ELSE (CHOOSE m \in mset : m.mbal = maxbal /\ dummy >= 0).mval) \in {"prepared", "aborted"}
          /\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])"#,
        ),
    ];
    for (label, from, to) in cases {
        let mutated = base_tla.replace(from, to);
        assert_ne!(mutated, base_tla, "negative control {label} failed to mutate fixture");
        let res = load_and_certify("KeyedFdChoose", &mutated, &cfg, &groups);
        assert!(res.is_none(), "negative soundness control `{label}` MUST fail closed (return None)");
    }
}

#[test]
fn review_soundness_regressions_fail_closed() {
    let (base_tla, cfg, groups) = fixture_sources();
    let cases: &[(&str, &str, &str)] = &[
        (
            "non_frame_unchanged_cardinality_msgs",
            r#"/\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])"#,
            r#"/\ UNCHANGED (Cardinality(msgs))
          /\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])"#,
        ),
        (
            "non_frame_unchanged_with_non_value_choose",
            r#"/\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])"#,
            r#"/\ UNCHANGED (IF maxbal = -1 THEN 0 ELSE IF (CHOOSE m \in mset : m.mbal = maxbal).acc \in Acceptor THEN 1 ELSE 0)
          /\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])"#,
        ),
        (
            "unsatisfiable_unhoisted_key_free_choose",
            r#"Phase1a(rm, bal) ==
  /\ Send([type |-> "phase1a", ins |-> rm, bal |-> bal])"#,
            r#"Phase1a(rm, bal) ==
  /\ (CHOOSE k \in {0, 1} : k = 2) = (CHOOSE k \in {0, 1} : k = 2)
  /\ Send([type |-> "phase1a", ins |-> rm, bal |-> bal])"#,
        ),
        (
            "primed_choose_in_action_term",
            r#"Phase1a(rm, bal) ==
  /\ Send([type |-> "phase1a", ins |-> rm, bal |-> bal])"#,
            r#"Phase1a(rm, bal) ==
  /\ (IF \E m \in msgs : m.type = "phase2a" /\ m.ins = rm /\ m.bal = 0 THEN (CHOOSE m \in msgs : m.type = "phase2a" /\ m.ins = rm /\ m.bal = 0).val ELSE "aborted")' \in {"prepared", "aborted"}
  /\ Send([type |-> "phase1a", ins |-> rm, bal |-> bal])"#,
        ),
        (
            "short_circuit_and_second_conjunct_choose",
            r#"TCConsistent ==
  \A r1, r2 \in RM : ~(rmState[r1] = "committed" /\ rmState[r2] = "aborted")"#,
            r#"TCConsistent ==
  /\ \A r1, r2 \in RM : ~(rmState[r1] = "committed" /\ rmState[r2] = "aborted")
  /\ ((\E m \in msgs : m.type = "phase2a" /\ m.bal = 0) /\ (CHOOSE m \in msgs : m.type = "phase2a" /\ m.bal = 0).val = "prepared") \/ TRUE"#,
        ),
        (
            "sentinel_fallback_symmetric_key_in_key_free_choose",
            r#"/\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])"#,
            r#"/\ (CHOOSE k \in {IF maxbal = -1 THEN rm ELSE (CHOOSE m \in mset : m.mbal = maxbal).mval} : TRUE) # "bogus"
          /\ Send([type |-> "phase2a", ins |-> rm, bal |-> bal, val |-> val])"#,
        ),
        (
            "out_of_domain_except_on_map",
            r#"RMChooseToAbort(rm) ==
  /\ rmState[rm] = "working"
  /\ rmState' = [rmState EXCEPT ![rm] = "aborted"]
  /\ UNCHANGED <<aState, msgs>>"#,
            r#"RMChooseToAbort(rm) ==
  \E acc \in Acceptor :
    /\ rmState[rm] = "working"
    /\ rmState' = [rmState EXCEPT ![acc] = "aborted"]
    /\ UNCHANGED <<aState, msgs>>"#,
        ),
    ];
    for (label, from, to) in cases {
        let mutated = base_tla.replace(from, to);
        assert_ne!(mutated, base_tla, "regression case {label} failed to mutate fixture");
        let res = load_and_certify("KeyedFdChoose", &mutated, &cfg, &groups);
        assert!(res.is_none(), "soundness regression `{label}` MUST fail closed (return None)");
    }
}

#[test]
fn active_field_outside_key_fields_fails_closed() {
    let tla = r#"---- MODULE ActiveNotInKeys ----
EXTENDS Integers, FiniteSets
CONSTANTS Acceptor
Majority == {Q \in SUBSET Acceptor : Cardinality(Q) * 2 > Cardinality(Acceptor)}
RECURSIVE Maximum(_)
Maximum(S) == IF S = {} THEN 0 ELSE LET x == CHOOSE y \in S : TRUE m == Maximum(S \ {x}) IN IF x >= m THEN x ELSE m
VARIABLES accState, msgs
Init ==
  /\ accState = [a \in Acceptor |-> [valid |-> 0, mval |-> "none"]]
  /\ msgs = {}
Seed ==
  /\ ~ \E m \in msgs : m.type = "src"
  /\ msgs' = msgs \cup {[type |-> "src", val |-> "v0"]}
  /\ UNCHANGED accState
Load(a) ==
  \E m \in msgs :
    /\ m.type = "src"
    /\ accState' = [accState EXCEPT ![a].valid = 1, ![a].mval = m.val]
    /\ UNCHANGED msgs
Report(a) ==
  /\ msgs' = msgs \cup {[type |-> "rep", valid |-> accState[a].valid, mval |-> accState[a].mval, acc |-> a]}
  /\ UNCHANGED accState
Use ==
  \E Q \in Majority :
    LET mset == {m \in msgs : m.type = "rep" /\ m.acc \in Q}
        v == Maximum({m.valid : m \in mset})
        val == IF v = 0 THEN "v1" ELSE (CHOOSE m \in mset : m.valid = v).mval
    IN /\ \A a \in Q : \E m \in mset : m.acc = a
       /\ msgs' = msgs \cup {[type |-> "done", val |-> val]}
       /\ UNCHANGED accState
Next == Seed \/ (\E a \in Acceptor : Load(a) \/ Report(a)) \/ Use
Inv == \A a \in Acceptor : accState[a].valid \in {0, 1}
===="#;
    let cfg = "CONSTANTS\n  Acceptor = {a1, a2, a3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let groups = vec![vec!["a1".into(), "a2".into(), "a3".into()]];
    assert!(
        load_and_certify("ActiveNotInKeys", tla, cfg, &groups).is_none(),
        "dr.active_field not in dr.key_fields must fail closed instead of emitting an invalid Lean certificate"
    );
}

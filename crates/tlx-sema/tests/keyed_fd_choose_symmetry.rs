//! Unit and syntactic-perturbation tests for keyed functional-dependency
//! `CHOOSE` symmetry certification (`GeneratedKeyedChooseSymmetry`).

use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::{Expr, ExprKind, OpRef, RootSymbol},
    optimize::{choose_symmetry_certificate, symmetry_certificate},
    Program,
};

fn keyed_fd_cert(name: &str, spec: &str, cfg: &str, inv_names: &[&str], groups: &[Vec<String>]) -> Option<String> {
    let dir = tlx_testkit::TempDir::new("keyed-fd-choose-sema");
    let path = dir.write(&format!("{name}.tla"), spec);
    let mut p = Program::load(&path, &[]).unwrap();
    p.resolve_all_root();
    let mut root_expr = |root: &str| {
        let Some(RootSymbol::Def(id)) = p.lookup_root(root) else { panic!("missing {root}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    };
    let init = root_expr("Init");
    let next = root_expr("Next");
    let obs: Vec<Expr> = inv_names.iter().map(|n| root_expr(n)).collect();
    choose_symmetry_certificate(&p, &parse_cfg(cfg).unwrap(), &init, &next, &obs, groups)
}

fn any_sym_cert(name: &str, spec: &str, cfg: &str, inv_names: &[&str], groups: &[Vec<String>]) -> Option<String> {
    let dir = tlx_testkit::TempDir::new("keyed-fd-any-sema");
    let path = dir.write(&format!("{name}.tla"), spec);
    let mut p = Program::load(&path, &[]).unwrap();
    p.resolve_all_root();
    let mut root_expr = |root: &str| {
        let Some(RootSymbol::Def(id)) = p.lookup_root(root) else { panic!("missing {root}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
    };
    let init = root_expr("Init");
    let next = root_expr("Next");
    let obs: Vec<Expr> = inv_names.iter().map(|n| root_expr(n)).collect();
    symmetry_certificate(&p, &parse_cfg(cfg).unwrap(), &init, &next, &obs, groups)
}

fn rm_acc_groups() -> Vec<Vec<String>> {
    vec![vec!["r1".into(), "r2".into()], vec!["a1".into(), "a2".into(), "a3".into()]]
}

#[test]
fn keyed_fd_paxos_commit_shape_certifies() {
    let proof = keyed_fd_cert(
        "KeyedFdChoose",
        include_str!("../../../proofs/symmetry/KeyedFdChoose.tla"),
        include_str!("../../../proofs/symmetry/KeyedFdChoose.cfg"),
        &["TypeOK", "Consistent"],
        &rm_acc_groups(),
    )
    .expect("KeyedFdChoose must certify through GeneratedKeyedChooseSymmetry");
    for needle in [
        "namespace TlxOptimization.GeneratedKeyedChooseSymmetry",
        "opsValid := by decide",
        "theorem inductive_invariant",
        "theorem orbit_key_equivalent",
        "theorem certificate",
        "theorem optimization_correct",
        "theorem specification_correct",
        "theorem counterexample_lifts",
        "theorem deadlock_preserved",
    ] {
        assert!(proof.contains(needle), "missing {needle}");
    }
}

#[test]
fn keyed_fd_single_key_1d_map_perturbation_certifies() {
    let spec = r#"---- MODULE SingleKeyFd ----
EXTENDS Integers, FiniteSets
CONSTANTS Instance, Acceptor, Quorum
VARIABLES slot, msgs
Init ==
    /\ slot = [a \in Acceptor |-> [seen |-> FALSE, payload |-> "none"]]
    /\ msgs = {}
Propose(ins) ==
    /\ ~\E m \in msgs : (m.kind = "prop") /\ (m.id = ins)
    /\ \E v \in {"yes", "no"} :
        msgs' = msgs \cup {[kind |-> "prop", id |-> ins, payload |-> v]}
    /\ UNCHANGED slot
Accept(acc) ==
    \E m \in msgs :
        /\ m.kind = "prop"
        /\ ~slot[acc].seen
        /\ slot' = [slot EXCEPT ![acc].seen = TRUE, ![acc].payload = m.payload]
        /\ msgs' = msgs \cup {[kind |-> "ack", id |-> m.id, src |-> acc, payload |-> m.payload]}
Decide(ins) ==
    /\ \E Q \in Quorum :
        LET mset == {m \in msgs : /\ m.kind = "ack" /\ m.id = ins /\ m.src \in Q}
        IN /\ \A ac \in Q : \E m \in mset : m.src = ac
           /\ msgs' = msgs \cup {[kind |-> "dec", id |-> ins, payload |-> (CHOOSE m \in mset : TRUE).payload]}
    /\ UNCHANGED slot
Next ==
    \/ \E ins \in Instance : Propose(ins) \/ Decide(ins)
    \/ \E acc \in Acceptor : Accept(acc)
Inv ==
    \A m1, m2 \in msgs :
        (m1.kind = "dec" /\ m2.kind = "dec" /\ m1.id = m2.id) => m1.payload = m2.payload
====
"#;
    let cfg = "CONSTANTS\n  Instance = {i1, i2}\n  Acceptor = {a1, a2, a3}\n  Quorum = {{a1, a2}, {a1, a3}, {a2, a3}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = vec![vec!["i1".into(), "i2".into()], vec!["a1".into(), "a2".into(), "a3".into()]];
    let proof = keyed_fd_cert("SingleKeyFd", spec, cfg, &["Inv"], &groups)
        .expect("1-key FD with 1D map must certify without 2-key or ballot assumptions");
    assert!(proof.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));

    // Regression: placing the chosen payload inside a bounded universal quantifier predicate
    // comparing it with a quantified value stays as `ExprKind::Quant` inside `lower_choice_test`
    // and must terminate cleanly (declining certification) instead of recursing infinitely.
    let nested_quant_spec = spec.replace(
        "/\\ msgs' = msgs \\cup {[kind |-> \"dec\", id |-> ins, payload |-> (CHOOSE m \\in mset : TRUE).payload]}",
        "/\\ \\A x \\in {\"yes\", \"no\"} : (CHOOSE m \\in mset : TRUE).payload = x \\/ x # \"yes\"\n           /\\ msgs' = msgs \\cup {[kind |-> \"dec\", id |-> ins, payload |-> (CHOOSE m \\in mset : TRUE).payload]}",
    );
    assert_ne!(nested_quant_spec, spec);
    assert!(
        keyed_fd_cert("SingleKeyFd", &nested_quant_spec, cfg, &["Inv"], &groups).is_none(),
        "nested projected CHOOSE under a bounded quantifier must fail closed without infinite recursion"
    );
}

#[test]
fn keyed_fd_three_key_and_3d_map_perturbation_certifies() {
    let spec = r#"---- MODULE ThreeKeyFd ----
EXTENDS Integers, FiniteSets
CONSTANTS Shard, Instance, Acceptor, Majority, Round
VARIABLES voteState, msgs
Maximum(S) ==
    LET Max[T \in SUBSET S] ==
        IF T = {} THEN -1
        ELSE LET n == CHOOSE x \in T : TRUE
                 rmax == Max[T \ {n}]
             IN IF n >= rmax THEN n ELSE rmax
    IN Max[S]
Init ==
    /\ voteState = [sh \in Shard |-> [ins \in Instance |-> [acc \in Acceptor |-> [mbal |-> -1, bal |-> -1, val |-> "none"]]]]
    /\ msgs = {}
Phase1a(rnd, sh, ins) ==
    /\ msgs' = msgs \cup {[type |-> "p1a", shard |-> sh, ins |-> ins, bal |-> rnd]}
    /\ UNCHANGED voteState
Phase1b(acc) ==
    \E m \in msgs :
        /\ m.type = "p1a"
        /\ voteState[m.shard][m.ins][acc].mbal < m.bal
        /\ voteState' = [voteState EXCEPT ![m.shard][m.ins][acc].mbal = m.bal]
        /\ msgs' = msgs \cup {[type |-> "p1b", shard |-> m.shard, ins |-> m.ins, mbal |-> m.bal,
                               bal |-> voteState[m.shard][m.ins][acc].bal,
                               val |-> voteState[m.shard][m.ins][acc].val, acc |-> acc]}
Phase2a(rnd, sh, ins) ==
    /\ ~\E m \in msgs : (m.type = "p2a") /\ (m.shard = sh) /\ (m.ins = ins) /\ (m.bal = rnd)
    /\ \E MS \in Majority :
        LET mset == {m \in msgs : /\ m.type = "p1b"
                                  /\ m.shard = sh
                                  /\ m.ins = ins
                                  /\ m.mbal = rnd
                                  /\ m.acc \in MS}
            maxbal == Maximum({m.bal : m \in mset})
            val == IF maxbal = -1 THEN "aborted" ELSE (CHOOSE m \in mset : m.bal = maxbal).val
        IN /\ \A ac \in MS : \E m \in mset : m.acc = ac
           /\ msgs' = msgs \cup {[type |-> "p2a", shard |-> sh, ins |-> ins, bal |-> rnd, val |-> val]}
    /\ UNCHANGED voteState
Phase2b(acc) ==
    \E m \in msgs :
        /\ m.type = "p2a"
        /\ voteState[m.shard][m.ins][acc].mbal <= m.bal
        /\ voteState' = [voteState EXCEPT ![m.shard][m.ins][acc].mbal = m.bal,
                                          ![m.shard][m.ins][acc].bal = m.bal,
                                          ![m.shard][m.ins][acc].val = m.val]
        /\ UNCHANGED msgs
Next ==
    \/ \E rnd \in Round, sh \in Shard, ins \in Instance : Phase1a(rnd, sh, ins) \/ Phase2a(rnd, sh, ins)
    \/ \E acc \in Acceptor : Phase1b(acc) \/ Phase2b(acc)
Inv ==
    \A m1, m2 \in msgs :
        (m1.type = "p2a" /\ m2.type = "p2a" /\ m1.shard = m2.shard /\ m1.ins = m2.ins /\ m1.bal = m2.bal) => m1.val = m2.val
====
"#;
    let cfg = "CONSTANTS\n  Shard = {s1, s2}\n  Instance = {i1, i2}\n  Acceptor = {a1, a2, a3}\n  Majority = {{a1, a2}, {a1, a3}, {a2, a3}}\n  Round = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = vec![vec!["s1".into(), "s2".into()], vec!["i1".into(), "i2".into()], vec!["a1".into(), "a2".into(), "a3".into()]];
    let proof = keyed_fd_cert("ThreeKeyFd", spec, cfg, &["Inv"], &groups).expect("3-key (shard, ins, bal) FD with 3D map must certify");
    assert!(proof.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
    // Verify the Shard (group 0) and Instance (group 1) membership guards resolve
    // against the completed key environment (`bound 1` for Shard, `bound 0` for Instance)
    // and never pin the same binder `bound 0` to both groups, so `Phase1a(0, s1, i1)` is
    // enabled from `Init`.
    let shard_guard = "FDPureTest.inGroup (FDKeyRef.bound 1) (fun g : Fin GroupCount => match g.val with | 0 => true | _ => false)";
    let inst_guard = "FDPureTest.inGroup (FDKeyRef.bound 0) (fun g : Fin GroupCount => match g.val with | 1 => true | _ => false)";
    let bogus_shard_on_0 = "FDPureTest.inGroup (FDKeyRef.bound 0) (fun g : Fin GroupCount => match g.val with | 0 => true | _ => false)";
    assert!(proof.contains(shard_guard), "Shard membership guard must target FDKeyRef.bound 1");
    assert!(proof.contains(inst_guard), "Instance membership guard must target FDKeyRef.bound 0");
    assert!(!proof.contains(bogus_shard_on_0), "bound 0 must not be pinned to both Shard (group 0) and Instance (group 1)");
    // Confirm the `Phase1a` branch itself uses `conj (shard_guard) (inst_guard)` with trivial
    // `midGuard`/`postGuard`, empty `kSubsets`/`msgBinders`, and inserts with
    // `symKeys := [FDKeyRef.bound 1, FDKeyRef.bound 0]`, admitting the initial step.
    let phase1a_pre = format!("preGuard := FDPureTest.conj ({shard_guard}) ({inst_guard})");
    assert!(proof.contains(&phase1a_pre), "Phase1a preGuard must conjoin Shard(bound 1) and Instance(bound 0)");
    let p1a_start = proof.find(&phase1a_pre).expect("Phase1a preGuard block");
    let p1a_window = &proof[p1a_start.saturating_sub(80)..(p1a_start + 600).min(proof.len())];
    assert!(p1a_window.contains("kSubsets := []"), "Phase1a must require no k-subsets at Init");
    assert!(p1a_window.contains("msgBinders := []"), "Phase1a must require no existing messages at Init");
    assert!(p1a_window.contains("midGuard := FDPureTest.truth true"), "Phase1a midGuard must be trivially true");
    assert!(p1a_window.contains("postGuard := FDChoiceTest.pure (FDPureTest.truth true)"), "Phase1a postGuard must be trivially true");
    assert!(
        p1a_window.contains("symKeys := [FDKeyRef.bound 0, FDKeyRef.bound 1]"),
        "Phase1a message insertion must reference the same (bound 0, bound 1) key binders"
    );
}

#[test]
fn keyed_fd_custom_sentinels_renamed_fields_and_minimum_certify() {
    // Perturbations: renamed fields (`rnd`, `vrnd`, `vval`, `tag`, `peer`, `inst`),
    // custom integer sentinels `0` and `9` (rounds in `{1, 2}`), custom string sentinel `"nil"`,
    // and `Minimum` (`<=`) with base `9` instead of `Maximum` (`>=`) with base `-1`.
    let spec = r#"---- MODULE MinRenamedFd ----
EXTENDS Integers, FiniteSets
CONSTANTS Inst, Peer, Quorum, Rounds
VARIABLES state, net
Minimum(S) ==
    LET Min[T \in SUBSET S] ==
        IF T = {} THEN 9
        ELSE LET n == CHOOSE x \in T : TRUE
                 rmin == Min[T \ {n}]
             IN IF n <= rmin THEN n ELSE rmin
    IN Min[S]
Init ==
    /\ state = [i \in Inst |-> [p \in Peer |-> [mrnd |-> 0, vrnd |-> 9, vval |-> "nil"]]]
    /\ net = {}
Req(r, i) ==
    /\ net' = net \cup {[tag |-> "req", inst |-> i, rnd |-> r]}
    /\ UNCHANGED state
Resp(p) ==
    \E m \in net :
        /\ m.tag = "req"
        /\ state[m.inst][p].mrnd < m.rnd
        /\ state' = [state EXCEPT ![m.inst][p].mrnd = m.rnd]
        /\ net' = net \cup {[tag |-> "resp", inst |-> m.inst, mrnd |-> m.rnd,
                             vrnd |-> state[m.inst][p].vrnd, vval |-> state[m.inst][p].vval, peer |-> p]}
Prop(r, i) ==
    /\ ~\E m \in net : (m.tag = "prop") /\ (m.inst = i) /\ (m.rnd = r)
    /\ \E Q \in Quorum :
        LET picked == {m \in net : /\ m.tag = "resp"
                                   /\ m.inst = i
                                   /\ m.mrnd = r
                                   /\ m.peer \in Q}
            minrnd == Minimum({m.vrnd : m \in picked})
            chosen == IF minrnd = 9
                      THEN "cancel"
                      ELSE (CHOOSE m \in picked : m.vrnd = minrnd).vval
        IN /\ \A q \in Q : \E m \in picked : m.peer = q
           /\ net' = net \cup {[tag |-> "prop", inst |-> i, rnd |-> r, vval |-> chosen]}
    /\ UNCHANGED state
Vote(p) ==
    \E m \in net :
        /\ m.tag = "prop"
        /\ state[m.inst][p].mrnd <= m.rnd
        /\ state' = [state EXCEPT ![m.inst][p].mrnd = m.rnd,
                                  ![m.inst][p].vrnd = m.rnd,
                                  ![m.inst][p].vval = m.vval]
        /\ UNCHANGED net
Next ==
    \/ \E r \in Rounds, i \in Inst : Req(r, i) \/ Prop(r, i)
    \/ \E p \in Peer : Resp(p) \/ Vote(p)
Inv ==
    \A m1, m2 \in net :
        (m1.tag = "prop" /\ m2.tag = "prop" /\ m1.inst = m2.inst /\ m1.rnd = m2.rnd) => m1.vval = m2.vval
====
"#;
    let cfg = "CONSTANTS\n  Inst = {r1, r2}\n  Peer = {a1, a2, a3}\n  Quorum = {{a1, a2}, {a1, a3}, {a2, a3}}\n  Rounds = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let proof = keyed_fd_cert("MinRenamedFd", spec, cfg, &["Inv"], &rm_acc_groups())
        .expect("custom sentinels (0, 99, \"nil\"), renamed fields, and Minimum fold must certify");
    assert!(proof.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));
}

#[test]
fn keyed_fd_negative_soundness_mutations_fail_closed() {
    let base = include_str!("../../../proofs/symmetry/KeyedFdChoose.tla");
    let cfg = include_str!("../../../proofs/symmetry/KeyedFdChoose.cfg");
    let groups = rm_acc_groups();

    // (a) Removing uniqueness guard `~\E m \in msgs : (m.type = "phase2a") /\ (m.bal = bal) /\ (m.ins = rm)`
    let mut_a = base.replace("/\\ ~\\E m \\in msgs : (m.type = \"phase2a\") /\\ (m.bal = bal) /\\ (m.ins = rm)\n", "/\\ TRUE\n");
    assert_ne!(mut_a, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_a, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(a) removing uniqueness guard must fail closed"
    );

    // (b) Removing `maxbal = -1` guard when `-1` has uninitialized `.val`
    let mut_b = base.replace(
        "val == IF maxbal = -1\n                   THEN \"aborted\"\n                   ELSE (CHOOSE m \\in mset : m.bal = maxbal).val",
        "val == (CHOOSE m \\in mset : m.bal = maxbal).val",
    );
    assert_ne!(mut_b, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_b, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(b) removing sentinel guard must fail closed"
    );

    // (c) Omitting `m.ins = rm` from `mset`
    let mut_c = base.replace("/\\ m.ins = rm\n                                  /\\ m.mbal = bal", "/\\ m.mbal = bal");
    assert_ne!(mut_c, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_c, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(c) omitting key filter `m.ins = rm` from `mset` must fail closed"
    );

    // (d) Choosing key-bearing `.acc` instead of key-free `.val`
    let mut_d = base.replace("ELSE (CHOOSE m \\in mset : m.bal = maxbal).val", "ELSE (CHOOSE m \\in mset : m.bal = maxbal).acc");
    assert_ne!(mut_d, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_d, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(d) choosing key-bearing `.acc` must fail closed"
    );

    // (e) Conflicting repeated data-key equality inside the negated existential absence guard:
    //     `~\E m \in msgs : (m.type = "phase2a") /\ (m.bal = -1) /\ (m.bal = bal) /\ (m.ins = rm)`
    //     is vacuously TRUE for `bal = 0`, allowing two distinct proposals at the same `(rm, bal)`.
    let mut_e = base
        .replace("Phase2a(bal, rm) ==", "Phase2a(bal, rm, prop) ==")
        .replace(
            "/\\ ~\\E m \\in msgs : (m.type = \"phase2a\") /\\ (m.bal = bal) /\\ (m.ins = rm)",
            "/\\ ~\\E m \\in msgs : (m.type = \"phase2a\") /\\ (m.bal = -1) /\\ (m.bal = bal) /\\ (m.ins = rm)",
        )
        .replace("THEN \"aborted\"", "THEN prop")
        .replace("Phase2a(bal, rm)", "(Phase2a(bal, rm, \"prepared\") \\/ Phase2a(bal, rm, \"aborted\"))");
    assert_ne!(mut_e, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_e, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(e) conflicting repeated data-key pin in absence guard must fail closed"
    );

    // (f) Conflicting repeated tag equality inside the negated existential absence guard:
    //     `~\E m \in msgs : (m.type = "phase1b") /\ (m.type = "phase2a") /\ (m.bal = bal) /\ (m.ins = rm)`
    let mut_f = base
        .replace("Phase2a(bal, rm) ==", "Phase2a(bal, rm, prop) ==")
        .replace(
            "/\\ ~\\E m \\in msgs : (m.type = \"phase2a\") /\\ (m.bal = bal) /\\ (m.ins = rm)",
            "/\\ ~\\E m \\in msgs : (m.type = \"phase1b\") /\\ (m.type = \"phase2a\") /\\ (m.bal = bal) /\\ (m.ins = rm)",
        )
        .replace("THEN \"aborted\"", "THEN prop")
        .replace("Phase2a(bal, rm)", "(Phase2a(bal, rm, \"prepared\") \\/ Phase2a(bal, rm, \"aborted\"))");
    assert_ne!(mut_f, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_f, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(f) conflicting repeated tag pin in absence guard must fail closed"
    );

    // (g) Conflicting repeated sym-key equality inside the negated existential absence guard:
    //     `\E rm2 \in RM : rm2 # rm /\ ~\E m \in msgs : (m.type = "phase2a") /\ (m.bal = bal) /\ (m.ins = rm2) /\ (m.ins = rm)`
    let mut_g = base
        .replace("Phase2a(bal, rm) ==", "Phase2a(bal, rm, prop) ==")
        .replace(
            "/\\ ~\\E m \\in msgs : (m.type = \"phase2a\") /\\ (m.bal = bal) /\\ (m.ins = rm)",
            "/\\ \\E rm2 \\in RM : rm2 # rm /\\ ~\\E m \\in msgs : (m.type = \"phase2a\") /\\ (m.bal = bal) /\\ (m.ins = rm2) /\\ (m.ins = rm)",
        )
        .replace("THEN \"aborted\"", "THEN prop")
        .replace("Phase2a(bal, rm)", "(Phase2a(bal, rm, \"prepared\") \\/ Phase2a(bal, rm, \"aborted\"))");
    assert_ne!(mut_g, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_g, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(g) conflicting repeated sym-key pin in absence guard must fail closed"
    );

    // (h) One-step TypeOK record-set field mismatch: narrowing the phase1a record set to
    //     `[type : {"phase1a"}]` drops `ins` and `bal`, so `Phase1a(0, r1)` violates concrete
    //     `TypeOK` immediately and certification must fail closed rather than ignoring missing fields.
    let mut_h = base.replace("[type : {\"phase1a\"}, ins : RM, bal : Ballot]", "[type : {\"phase1a\"}]");
    assert_ne!(mut_h, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_h, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(h) record-set TypeOK field mismatch must fail closed"
    );

    // (i) Record-literal membership with missing fields (`[type |-> "phase1a"] \in msgs`) must also
    //     fail closed rather than matching full `phase1a` records by tag alone.
    let mut_i = base.replace(
        "Consistent ==\n    \\A m1, m2 \\in msgs :",
        "Consistent ==\n    /\\ ~([type |-> \"phase1a\"] \\in msgs)\n    /\\ \\A m1, m2 \\in msgs :",
    );
    assert_ne!(mut_i, base);
    assert!(
        any_sym_cert("KeyedFdChoose", &mut_i, cfg, &["TypeOK", "Consistent"], &groups).is_none(),
        "(i) record-literal membership field mismatch must fail closed"
    );

    // (j) Untagged invariant over all messages when variants store a shared sym field at
    //     different coordinates: adding `actor |-> rm` to `Phase1a` places `ins` at coordinate 1
    //     on `phase1a` (`[actor, ins]`) vs coordinate 0 on `phase1b`/`phase2a`/`phase2b` (`[ins]`).
    //     `AllIns == \A m \in msgs : m.ins \in RM` must decline certification rather than emitting
    //     `FDKeyRef.msgFDKey 0 1` (which fails on `phase1b` after `Phase1a(0, r1)` -> `Phase1b(a1)`),
    //     while tag-guarded `Consistent` still certifies cleanly.
    let mut_j = base
        .replace("[type : {\"phase1a\"}, ins : RM, bal : Ballot]", "[type : {\"phase1a\"}, actor : RM, ins : RM, bal : Ballot]")
        .replace("[type |-> \"phase1a\", ins |-> rm, bal |-> bal]", "[type |-> \"phase1a\", actor |-> rm, ins |-> rm, bal |-> bal]")
        .replace(
            "====\n",
            "AllIns == \\A m \\in msgs : m.ins \\in RM\nAllFiltered == \\A m \\in {x \\in msgs : x.ins \\in RM} : m.type = \"phase1a\"\n====\n",
        );
    assert_ne!(mut_j, base);
    assert!(
        keyed_fd_cert("KeyedFdChoose", &mut_j, cfg, &["AllIns"], &groups).is_none(),
        "(j) untagged invariant reading a shared sym field with divergent variant coordinates must fail closed"
    );
    assert!(
        keyed_fd_cert("KeyedFdChoose", &mut_j, cfg, &["AllFiltered"], &groups).is_none(),
        "(j) filtered universal must not inherit body tag hint into untagged domain filter"
    );
    let j_consistent = keyed_fd_cert("KeyedFdChoose", &mut_j, cfg, &["TypeOK", "Consistent"], &groups)
        .expect("(j) tag-guarded Consistent invariant must still certify when Phase1a has extra actor field");
    assert!(j_consistent.contains("namespace TlxOptimization.GeneratedKeyedChooseSymmetry"));

    // (k) Bounded nested finite-quantifier expansion:
    //     1. A four-binder key-free quantifier over a 16-element Ballot set (16^4 = 65,536
    //        tuples) lowers as a single key-free leaf with zero `bindData` unrolling.
    //     2. A four-binder message-bearing quantifier certifies when within budget (`2^4` tuples)
    //        but declines cleanly on an 8-element Ballot set (`8^4 = 4,096` tuples > budget)
    //        without allocating an exponential `bindData` tree.
    let vals_16 = (0..16).map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
    let cfg_16 = cfg.replace("Ballot = {0}", &format!("Ballot = {{{vals_16}}}"));
    assert_ne!(cfg_16, cfg);
    let mut_k_leaf = base.replace("====\n", "FourKeyFree == \\E a, b, c, d \\in Ballot : a + b = c + d\n====\n");
    assert_ne!(mut_k_leaf, base);
    let k_leaf_cert = keyed_fd_cert("KeyedFdChoose", &mut_k_leaf, &cfg_16, &["FourKeyFree"], &groups)
        .expect("(k1) 4-binder key-free quantifier over 16-element Ballot must lower as O(1) leaf");
    assert!(!k_leaf_cert.contains("FDPureTest.bindData"), "(k1) key-free 4-binder quantifier must not emit bindData unrollings");

    let cfg_2 = cfg.replace("Ballot = {0}", "Ballot = {0, 1}");
    let cfg_8 = cfg.replace("Ballot = {0}", "Ballot = {0, 1, 2, 3, 4, 5, 6, 7}");
    assert_ne!(cfg_8, cfg);
    let mut_k_unroll = base.replace(
        "====\n",
        "FourMsgBound == \\E a, b, c, d \\in Ballot : \\E m \\in msgs : m.type = \"phase1a\" /\\ m.bal = a + b + c + d\n====\n",
    );
    assert_ne!(mut_k_unroll, base);
    assert!(
        keyed_fd_cert("KeyedFdChoose", &mut_k_unroll, &cfg_2, &["FourMsgBound"], &groups).is_some(),
        "(k2) small nested message-bearing finite quantifier within budget must still certify"
    );
    assert!(
        keyed_fd_cert("KeyedFdChoose", &mut_k_unroll, &cfg_8, &["FourMsgBound"], &groups).is_none(),
        "(k2) nested message-bearing finite quantifier exceeding expansion budget must decline cleanly"
    );
}

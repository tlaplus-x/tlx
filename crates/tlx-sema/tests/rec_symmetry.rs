//! Integration and Lean-verified tests for first-order finite-fuel tail and
//! branching map-walk `RECURSIVE` operators (`IterRec` and `LetRec`),
//! including syntactic perturbations, combined `MCNano`-shaped `[Mod]` overrides,
//! and negative soundness controls.

use tlx_front::cfg::parse_cfg;
use tlx_sema::{
    hir::{Expr, ExprKind, OpRef, RootSymbol},
    optimize::{symmetry_certificate_with_spec, CheckSpec},
    Program,
};

const RULES_LEAN: &str = include_str!("../src/optimize/Rules.lean");

fn verify_lean_if_available(label: &str, cert: &str, expected_theorems: &[&str]) {
    let standalone = format!("{RULES_LEAN}\n{cert}");
    tlx_testkit::lean::verify_standalone_if_available(label, &standalone, expected_theorems);
}

fn load_spec(files: &[(&str, &str)], root: &str) -> Program {
    let dir = tlx_testkit::TempDir::new("sema-rec-symmetry");
    let mut root_path = None;
    for (name, src) in files {
        let p = dir.write(name, src);
        if *name == root {
            root_path = Some(p);
        }
    }
    let mut prog = Program::load(&root_path.expect("root file"), &[]).unwrap();
    prog.resolve_all_root();
    prog
}

fn root_call(prog: &mut Program, name: &str) -> Expr {
    let Some(RootSymbol::Def(id)) = prog.lookup_root(name) else {
        panic!("missing root def {name}");
    };
    Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, prog.defs[id.idx()].span)
}

fn certify_files(files: &[(&str, &str)], root: &str, cfg_src: &str, groups: &[Vec<String>]) -> Option<String> {
    let mut prog = load_spec(files, root);
    let cfg = parse_cfg(cfg_src).unwrap();
    let init = root_call(&mut prog, "Init");
    let next = root_call(&mut prog, "Next");
    let inv = root_call(&mut prog, "Inv");
    symmetry_certificate_with_spec(&prog, &cfg, &init, &next, CheckSpec::invariants_only(&[inv]), groups)
}

fn certify_single(module: &str, tla: &str, cfg_src: &str, groups: &[Vec<String>]) -> Option<String> {
    let file = format!("{module}.tla");
    certify_files(&[(&file, tla)], &file, cfg_src, groups)
}

#[test]
fn first_order_tail_rec_public_key_of_and_perturbations() {
    let cfg = "\
CONSTANTS
  Node = {n1, n2}
  PublicKey = {pk1, pk2}
  Hash = {h1, h2, h3}
  NoHash = NoHashVal
  NoBlock = NoBlockVal
INIT Init
NEXT Next
INVARIANT Inv
";
    let groups = [vec!["n1".into(), "n2".into()], vec!["pk1".into(), "pk2".into()]];

    // 1. Canonical PublicKeyOf(ledger, hash) with LET + 1-arm CASE ... OTHER on depth-1 distributedLedger[n].
    let canonical = r#"---- MODULE TailRecCanonical ----
CONSTANTS Node, PublicKey, Hash, NoHash, NoBlock
VARIABLE distributedLedger
OpenBlock == [type : {"open"}, owner : PublicKey]
SendBlock == [type : {"send"}, previous : Hash]
Block == OpenBlock \cup SendBlock
RECURSIVE PublicKeyOf(_, _)
PublicKeyOf(ledger, hash) ==
  LET block == ledger[hash] IN
  CASE block.type = "open" -> block.owner
    [] OTHER -> PublicKeyOf(ledger, block.previous)
Init == distributedLedger = [n \in Node |-> [h \in Hash |-> NoBlock]]
AddOpen(n, h, pk) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "open", owner |-> pk]]
AddSend(n, h, prev) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger[n][prev] # NoBlock
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "send", previous |-> prev]]
Next ==
  \/ \E n \in Node, h \in Hash, pk \in PublicKey : AddOpen(n, h, pk)
  \/ \E n \in Node, h \in Hash, prev \in Hash : AddSend(n, h, prev)
Inv ==
  \A n \in Node, h \in Hash :
    distributedLedger[n][h] # NoBlock => PublicKeyOf(distributedLedger[n], h) \in PublicKey
====
"#;
    let cert_canon = certify_single("TailRecCanonical", canonical, cfg, &groups)
        .expect("PublicKeyOf(ledger, hash) with CASE ... OTHER on depth-1 map must certify");
    assert!(cert_canon.contains("Expr.iterRec"), "tail recursion should lower to Expr.iterRec");
    verify_lean_if_available(
        "tail-rec-public-key-of",
        &cert_canon,
        &["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"],
    );

    // 2. Swapped parameter order PublicKeyOf(hash, ledger) with IF/ELSE instead of CASE.
    let swapped_if = r#"---- MODULE TailRecSwappedIf ----
CONSTANTS Node, PublicKey, Hash, NoHash, NoBlock
VARIABLE distributedLedger
RECURSIVE PublicKeyOf(_, _)
PublicKeyOf(hash, ledger) ==
  LET block == ledger[hash] IN
  IF block.type = "open" THEN block.owner ELSE PublicKeyOf(block.previous, ledger)
Init == distributedLedger = [n \in Node |-> [h \in Hash |-> NoBlock]]
AddOpen(n, h, pk) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "open", owner |-> pk]]
AddSend(n, h, prev) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger[n][prev] # NoBlock
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "send", previous |-> prev]]
Next ==
  \/ \E n \in Node, h \in Hash, pk \in PublicKey : AddOpen(n, h, pk)
  \/ \E n \in Node, h \in Hash, prev \in Hash : AddSend(n, h, prev)
Inv ==
  \A n \in Node, h \in Hash :
    distributedLedger[n][h] # NoBlock => PublicKeyOf(h, distributedLedger[n]) \in PublicKey
====
"#;
    let cert_swapped =
        certify_single("TailRecSwappedIf", swapped_if, cfg, &groups).expect("swapped PublicKeyOf(hash, ledger) with IF/ELSE must certify");
    assert!(cert_swapped.contains("Expr.iterRec"), "swapped IF tail recursion should lower to Expr.iterRec");

    // 3. 3-parameter PublicKeyOf(ledger, hash, fallback) with two invariant args + partial @@ depth-0 map.
    let three_param_partial = r#"---- MODULE TailRecThreeParamPartial ----
EXTENDS TLC
CONSTANTS Node, PublicKey, Hash, NoHash, NoBlock
VARIABLE ledger
RECURSIVE PublicKeyOf(_, _, _)
PublicKeyOf(l, hash, fallback) ==
  IF hash \notin DOMAIN l THEN fallback
  ELSE LET b == l[hash] IN
       IF b.type = "open" THEN b.owner ELSE PublicKeyOf(l, b.previous, fallback)
Init == ledger = [h \in {} |-> NoBlock]
AddOpen(h, pk) ==
  /\ h \notin DOMAIN ledger
  /\ ledger' = ledger @@ (h :> [type |-> "open", owner |-> pk])
AddSend(h, prev) ==
  /\ h \notin DOMAIN ledger
  /\ prev \in DOMAIN ledger
  /\ ledger' = ledger @@ (h :> [type |-> "send", previous |-> prev])
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ \E h \in Hash, prev \in Hash : AddSend(h, prev)
Inv ==
  \A h \in Hash, pk \in PublicKey :
    PublicKeyOf(ledger, h, pk) \in PublicKey
====
"#;
    let pk_only = [vec!["pk1".into(), "pk2".into()]];
    let cert_3p = certify_single("TailRecThreeParamPartial", three_param_partial, cfg, &pk_only)
        .expect("3-parameter tail recursion over partial @@ map must certify");
    assert!(cert_3p.contains("Expr.letRec") || cert_3p.contains("Expr.iterRec"));
}

#[test]
fn first_order_branching_dag_rec_balance_at_and_perturbations() {
    let cfg = "\
CONSTANTS
  Node = {n1, n2}
  PublicKey = {pk1, pk2}
  Hash = {h1, h2, h3}
  NoBlock = NoBlockVal
INIT Init
NEXT Next
INVARIANT Inv
";
    let groups = [vec!["n1".into(), "n2".into()], vec!["pk1".into(), "pk2".into()]];

    // 1. Canonical mutual RECURSIVE BalanceAt(_, _), ValueOfSendBlock(_, _) over depth-1 distributedLedger[n]
    //    with exhaustive CASE (no OTHER) AND calling ValueOfSendBlock directly.
    let canonical_dag = r#"---- MODULE DagRecCanonical ----
EXTENDS Integers
CONSTANTS Node, PublicKey, Hash, NoBlock
VARIABLE distributedLedger
RECURSIVE BalanceAt(_, _), ValueOfSendBlock(_, _)
ValueOfSendBlock(ledger, hash) ==
  LET send == ledger[hash] IN
  BalanceAt(ledger, send.previous) - send.balance
BalanceAt(ledger, hash) ==
  LET block == ledger[hash] IN
  CASE block.type = "open" -> block.amount
    [] block.type = "send" -> block.balance
    [] block.type = "receive" -> BalanceAt(ledger, block.previous) + ValueOfSendBlock(ledger, block.source)
Init == distributedLedger = [n \in Node |-> [h \in Hash |-> NoBlock]]
AddOpen(n, h, pk) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "open", owner |-> pk, amount |-> 10]]
AddSend(n, h, prev) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger[n][prev] # NoBlock
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "send", previous |-> prev, balance |-> 4]]
AddReceive(n, h, prev, src) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger[n][prev] # NoBlock
  /\ distributedLedger[n][src] # NoBlock
  /\ distributedLedger[n][src].type = "send"
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "receive", previous |-> prev, source |-> src]]
Next ==
  \/ \E n \in Node, h \in Hash, pk \in PublicKey : AddOpen(n, h, pk)
  \/ \E n \in Node, h \in Hash, prev \in Hash : AddSend(n, h, prev)
  \/ \E n \in Node, h \in Hash, prev \in Hash, src \in Hash : AddReceive(n, h, prev, src)
Inv ==
  \A n \in Node, h \in Hash :
    distributedLedger[n][h] # NoBlock =>
      /\ BalanceAt(distributedLedger[n], h) \in Int
      /\ (distributedLedger[n][h].type = "send" => ValueOfSendBlock(distributedLedger[n], h) \in Int)
====
"#;
    let cert_dag = certify_single("DagRecCanonical", canonical_dag, cfg, &groups)
        .expect("BalanceAt + direct ValueOfSendBlock with exhaustive CASE must certify");
    assert!(cert_dag.contains("Expr.letRec"), "branching DAG recursion should lower to Expr.letRec");
    assert!(cert_dag.contains("Expr.recCall"), "branching DAG recursion should emit Expr.recCall");
    verify_lean_if_available(
        "branching-dag-rec-balance-at",
        &cert_dag,
        &["certificate", "optimization_correct", "specification_correct", "counterexample_lifts", "deadlock_preserved"],
    );

    // 2. Syntactic perturbations: swapped param order `(hash, ledger)`, 3-param `(hash, ledger, bonus)`,
    //    `CASE ... OTHER`, and `IF/ELSE`, over depth-0 partial `@@` map.
    let perturbations: &[(&str, &str)] = &[
        (
            "DagSwappedCaseOther",
            r#"
RECURSIVE BalanceAt(_, _), ValueOfSendBlock(_, _)
ValueOfSendBlock(hash, l) ==
  LET send == l[hash] IN
  BalanceAt(send.previous, l) - send.balance
BalanceAt(hash, l) ==
  LET block == l[hash] IN
  CASE block.type = "open" -> block.amount
    [] block.type = "send" -> block.balance
    [] OTHER -> BalanceAt(block.previous, l) + ValueOfSendBlock(block.source, l)
Inv ==
  \A h \in DOMAIN ledger :
    /\ BalanceAt(h, ledger) \in Int
    /\ (ledger[h].type = "send" => ValueOfSendBlock(h, ledger) \in Int)
"#,
        ),
        (
            "DagThreeParamIfElse",
            r#"
RECURSIVE BalanceAt(_, _, _), ValueOfSendBlock(_, _, _)
ValueOfSendBlock(l, hash, bonus) ==
  LET send == l[hash] IN
  BalanceAt(l, send.previous, bonus) - send.balance
BalanceAt(l, hash, bonus) ==
  LET block == l[hash] IN
  IF block.type = "open" THEN block.amount + bonus
  ELSE IF block.type = "send" THEN block.balance + bonus
  ELSE BalanceAt(l, block.previous, bonus) + ValueOfSendBlock(l, block.source, bonus)
Inv ==
  \A h \in DOMAIN ledger :
    /\ BalanceAt(ledger, h, 1) \in Int
    /\ (ledger[h].type = "send" => ValueOfSendBlock(ledger, h, 1) \in Int)
"#,
        ),
    ];

    for (mod_name, rec_and_inv) in perturbations {
        let spec = format!(
            r#"---- MODULE {mod_name} ----
EXTENDS Integers, TLC
CONSTANTS Node, PublicKey, Hash, NoBlock
VARIABLE ledger
Init == ledger = [h \in {{}} |-> NoBlock]
AddOpen(h, pk) ==
  /\ h \notin DOMAIN ledger
  /\ ledger' = ledger @@ (h :> [type |-> "open", owner |-> pk, amount |-> 10])
AddSend(h, prev) ==
  /\ h \notin DOMAIN ledger
  /\ prev \in DOMAIN ledger
  /\ ledger' = ledger @@ (h :> [type |-> "send", previous |-> prev, balance |-> 4])
AddReceive(h, prev, src) ==
  /\ h \notin DOMAIN ledger
  /\ prev \in DOMAIN ledger
  /\ src \in DOMAIN ledger
  /\ ledger[src].type = "send"
  /\ ledger' = ledger @@ (h :> [type |-> "receive", previous |-> prev, source |-> src])
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ \E h \in Hash, prev \in Hash : AddSend(h, prev)
  \/ \E h \in Hash, prev \in Hash, src \in Hash : AddReceive(h, prev, src)
{rec_and_inv}
====
"#
        );
        let pk_only = [vec!["pk1".into(), "pk2".into()]];
        let cert =
            certify_single(mod_name, &spec, cfg, &pk_only).unwrap_or_else(|| panic!("{mod_name} syntactic perturbation must certify"));
        assert!(cert.contains("Expr.letRec"), "{mod_name} should lower to Expr.letRec");
    }
}

#[test]
fn mc_nano_combined_module_overrides_and_rec_certifies_and_verifies_lean() {
    let nano = r#"---- MODULE Nano ----
EXTENDS Integers
CONSTANTS Node, PrivateKey, PublicKey, Hash
VARIABLES distributedLedger, hashFunction
NoHash == CHOOSE h : h \notin Hash
NoBlock == CHOOSE b : b \notin Node
CalculateHash(b) == CHOOSE h \in Hash : TRUE
RECURSIVE PublicKeyOf(_, _)
PublicKeyOf(ledger, hash) ==
  LET block == ledger[hash] IN
  CASE block.type = "open" -> block.owner
    [] OTHER -> PublicKeyOf(ledger, block.previous)
RECURSIVE BalanceAt(_, _), ValueOfSendBlock(_, _)
ValueOfSendBlock(ledger, hash) ==
  LET send == ledger[hash] IN
  BalanceAt(ledger, send.previous) - send.balance
BalanceAt(ledger, hash) ==
  LET block == ledger[hash] IN
  CASE block.type = "open" -> block.amount
    [] block.type = "send" -> block.balance
    [] block.type = "receive" -> BalanceAt(ledger, block.previous) + ValueOfSendBlock(ledger, block.source)
Init ==
  /\ distributedLedger = [n \in Node |-> [h \in Hash |-> NoBlock]]
  /\ hashFunction = [h \in Hash |-> NoHash]
PublishOpen(n, h, sk, pk) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ CalculateHash(h) = h
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "open", sig |-> sk, owner |-> pk, amount |-> 10]]
  /\ hashFunction' = [hashFunction EXCEPT ![h] = h]
PublishSend(n, h, prev) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger[n][prev] # NoBlock
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "send", previous |-> prev, balance |-> 4]]
  /\ UNCHANGED hashFunction
PublishReceive(n, h, prev, src) ==
  /\ distributedLedger[n][h] = NoBlock
  /\ distributedLedger[n][prev] # NoBlock
  /\ distributedLedger[n][src] # NoBlock
  /\ distributedLedger[n][src].type = "send"
  /\ distributedLedger' = [distributedLedger EXCEPT ![n][h] = [type |-> "receive", previous |-> prev, source |-> src]]
  /\ UNCHANGED hashFunction
Next ==
  \/ \E n \in Node, h \in Hash, sk \in PrivateKey, pk \in PublicKey : PublishOpen(n, h, sk, pk)
  \/ \E n \in Node, h \in Hash, prev \in Hash : PublishSend(n, h, prev)
  \/ \E n \in Node, h \in Hash, prev \in Hash, src \in Hash : PublishReceive(n, h, prev, src)
Inv ==
  \A n \in Node, h \in Hash :
    distributedLedger[n][h] # NoBlock =>
      /\ PublicKeyOf(distributedLedger[n], h) \in PublicKey
      /\ BalanceAt(distributedLedger[n], h) \in Int
====
"#;
    let mc_nano = r#"---- MODULE MCNano ----
EXTENDS Integers
CONSTANTS Node, PrivateKey, PublicKey, Hash
VARIABLES distributedLedger, hashFunction
N == INSTANCE Nano
CalculateHashImpl(b) == b
Init == N!Init
Next == N!Next
Inv == N!Inv
====
"#;
    let cfg = "\
CONSTANTS
  Node = {n1, n2}
  PrivateKey = {sk1, sk2}
  PublicKey = {pk1, pk2}
  Hash = {h1, h2, h3}
  NoHash = [Nano] NoHashVal
  NoBlock = [Nano] NoBlockVal
  CalculateHash <- [Nano] CalculateHashImpl
INIT Init
NEXT Next
INVARIANT Inv
";
    let groups = [vec!["n1".into(), "n2".into()], vec!["sk1".into(), "sk2".into()], vec!["pk1".into(), "pk2".into()]];
    let cert = certify_files(&[("Nano.tla", nano), ("MCNano.tla", mc_nano)], "MCNano.tla", cfg, &groups)
        .expect("combined MCNano with [Nano] overrides + PublicKeyOf + BalanceAt must certify");
    assert!(cert.contains("[Nano]NoHash") && cert.contains("[Nano]NoBlock") && cert.contains("[Nano]CalculateHash"));
    assert!(cert.contains("Expr.iterRec") && cert.contains("Expr.letRec"));
    verify_lean_if_available(
        "mc-nano-combined",
        &cert,
        &["def_subst_bindings_match", "def_subst_sound", "certificate_with_overrides", "optimization_correct"],
    );
}

#[test]
fn first_order_rec_soundness_negative_controls() {
    let cfg = "\
CONSTANTS
  Node = {n1, n2}
  PublicKey = {pk1, pk2}
  Hash = {h1, h2, h3}
  NoBlock = NoBlockVal
  pk1 = pk1
  h1 = h1
INIT Init
NEXT Next
INVARIANT Inv
";
    let groups = [vec!["pk1".into(), "pk2".into()], vec!["h1".into(), "h2".into(), "h3".into()]];

    // (a) Recursive body directly references a fixed moved key `h1` -> refused.
    let direct_moved = r#"---- MODULE RecDirectMovedKey ----
CONSTANTS Node, PublicKey, Hash, NoBlock, pk1, h1
VARIABLE ledger
RECURSIVE Walk(_, _)
Walk(l, hash) ==
  IF hash = h1 THEN pk1
  ELSE LET b == l[hash] IN
       IF b.type = "open" THEN b.owner ELSE Walk(l, b.previous)
Init == ledger = [h \in Hash |-> NoBlock]
AddOpen(h, pk) ==
  /\ ledger[h] = NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "open", owner |-> pk]]
AddSend(h, prev) ==
  /\ ledger[h] = NoBlock
  /\ ledger[prev] # NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "send", previous |-> prev]]
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ \E h \in Hash, prev \in Hash : AddSend(h, prev)
Inv == \A h \in Hash : ledger[h] # NoBlock => Walk(ledger, h) \in PublicKey
====
"#;
    assert!(
        certify_single("RecDirectMovedKey", direct_moved, cfg, &groups).is_none(),
        "recursive body referencing fixed moved key h1 must fail closed"
    );

    // (b) Depth-2 inlined helper inside recursive body references a fixed moved key `pk1` -> refused.
    let helper_moved = r#"---- MODULE RecDepth2HelperMoved ----
CONSTANTS Node, PublicKey, Hash, NoBlock, pk1, h1
VARIABLE ledger
LeafKey == pk1
ChooseOwner(b) == IF b.owner = LeafKey THEN b.owner ELSE b.owner
RECURSIVE Walk(_, _)
Walk(l, hash) ==
  LET b == l[hash] IN
  IF b.type = "open" THEN ChooseOwner(b) ELSE Walk(l, b.previous)
Init == ledger = [h \in Hash |-> NoBlock]
AddOpen(h, pk) ==
  /\ ledger[h] = NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "open", owner |-> pk]]
AddSend(h, prev) ==
  /\ ledger[h] = NoBlock
  /\ ledger[prev] # NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "send", previous |-> prev]]
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ \E h \in Hash, prev \in Hash : AddSend(h, prev)
Inv == \A h \in Hash : ledger[h] # NoBlock => Walk(ledger, h) \in PublicKey
====
"#;
    assert!(
        certify_single("RecDepth2HelperMoved", helper_moved, cfg, &groups).is_none(),
        "depth-2 inlined helper inside recursive body referencing moved key pk1 must fail closed"
    );

    // (c1) Cyclic map: missing write-once freshness guard (`ledger[h] = NoBlock` omitted -> can overwrite old node to form cycle).
    let no_freshness = r#"---- MODULE CyclicNoFreshness ----
CONSTANTS Node, PublicKey, Hash, NoBlock, pk1, h1
VARIABLE ledger
RECURSIVE Walk(_, _)
Walk(l, hash) ==
  LET b == l[hash] IN
  IF b.type = "open" THEN b.owner ELSE Walk(l, b.previous)
Init == ledger = [h \in Hash |-> NoBlock]
AddOpen(h, pk) ==
  /\ ledger[h] = NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "open", owner |-> pk]]
OverwriteSend(h, prev) ==
  /\ ledger[prev] # NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "send", previous |-> prev]]
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ \E h \in Hash, prev \in Hash : OverwriteSend(h, prev)
Inv == \E h \in Hash : ledger[h] # NoBlock /\ Walk(ledger, h) \in PublicKey
====
"#;
    assert!(
        certify_single("CyclicNoFreshness", no_freshness, cfg, &groups).is_none(),
        "dynamic map without write-once freshness guard can form cycles and must fail closed"
    );

    // (c2) Cyclic map: missing existing-target guard (`ledger[prev] # NoBlock` omitted -> self-loop `prev = h`).
    let no_target_guard = r#"---- MODULE CyclicNoTargetGuard ----
CONSTANTS Node, PublicKey, Hash, NoBlock, pk1, h1
VARIABLE ledger
RECURSIVE Walk(_, _)
Walk(l, hash) ==
  LET b == l[hash] IN
  IF b.type = "open" THEN b.owner ELSE Walk(l, b.previous)
Init == ledger = [h \in Hash |-> NoBlock]
AddOpen(h, pk) ==
  /\ ledger[h] = NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "open", owner |-> pk]]
SelfLoopSend(h, prev) ==
  /\ ledger[h] = NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "send", previous |-> prev]]
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ \E h \in Hash, prev \in Hash : SelfLoopSend(h, prev)
Inv == \E h \in Hash : ledger[h] # NoBlock /\ Walk(ledger, h) \in PublicKey
====
"#;
    assert!(
        certify_single("CyclicNoTargetGuard", no_target_guard, cfg, &groups).is_none(),
        "dynamic map without existing-target guard allows self-loops and must fail closed"
    );

    // (d) `BalanceAt` overflowing `i32` across DAG levels -> refused.
    let overflow_dag = r#"---- MODULE DagRecOverflow ----
EXTENDS Integers
CONSTANTS Node, PublicKey, Hash, NoBlock, pk1, h1
VARIABLE ledger
RECURSIVE BalanceAt(_, _)
BalanceAt(l, hash) ==
  LET b == l[hash] IN
  IF b.type = "open" THEN 1000000000
  ELSE BalanceAt(l, b.previous) + BalanceAt(l, b.source)
Init == ledger = [h \in Hash |-> NoBlock]
AddOpen(h, pk) ==
  /\ ledger[h] = NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "open", owner |-> pk]]
AddJoin(h, prev, src) ==
  /\ ledger[h] = NoBlock
  /\ ledger[prev] # NoBlock
  /\ ledger[src] # NoBlock
  /\ ledger' = [ledger EXCEPT ![h] = [type |-> "join", previous |-> prev, source |-> src]]
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ \E h \in Hash, prev \in Hash, src \in Hash : AddJoin(h, prev, src)
Inv == \A h \in Hash : ledger[h] # NoBlock => BalanceAt(ledger, h) \in Int
====
"#;
    assert!(
        certify_single("DagRecOverflow", overflow_dag, cfg, &groups).is_none(),
        "DAG recursion whose arithmetic overflows i32 must fail closed"
    );
}

#[test]
fn first_order_rec_boundary_and_soundness_regressions() {
    let pk_only = [vec!["pk1".into(), "pk2".into()]];
    let cfg = "\
CONSTANTS
  PublicKey = {pk1, pk2}
  Hash = {h1, h2, h3}
  NoHash = NoHashVal
  NoBlock = NoBlockVal
INIT Init
NEXT Next
INVARIANT Inv
";

    // 1. Exact `max_nodes`-step overflow boundary (3 allocated nodes + terminal non-domain call):
    //    `3 * 715827883 = 2147483649 > i32::MAX` MUST refuse, while `3 * 715827882 = 2147483646` certifies.
    let depth_spec = |step_val: i64, mod_name: &str| {
        format!(
            r#"---- MODULE {mod_name} ----
EXTENDS Integers, TLC
CONSTANTS PublicKey, Hash, NoHash, NoBlock
VARIABLE ledger
RECURSIVE Depth(_, _)
Depth(l, h) ==
  IF h \notin DOMAIN l THEN 0
  ELSE {step_val} + Depth(l, l[h].prev)
Init == ledger = [h \in {{}} |-> NoBlock]
AddOpen(h, pk) ==
  /\ h \notin DOMAIN ledger
  /\ ledger' = ledger @@ (h :> [type |-> "open", owner |-> pk, prev |-> NoHash])
AddSend(h, p) ==
  /\ h \notin DOMAIN ledger
  /\ p \in DOMAIN ledger
  /\ ledger' = ledger @@ (h :> [type |-> "send", prev |-> p])
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ \E h \in Hash, p \in Hash : AddSend(h, p)
Inv ==
  /\ \A h \in Hash \cup {{NoHash}} : Depth(ledger, h) >= 0
  /\ \A h \in DOMAIN ledger : ledger[h].type = "open" => ledger[h].owner \in PublicKey
====
"#
        )
    };
    assert!(
        certify_single("DagExactMaxDepthOverflow", &depth_spec(715_827_883, "DagExactMaxDepthOverflow"), cfg, &pk_only).is_none(),
        "3-step DAG depth summing to i32::MAX + 2 must fail closed"
    );
    assert!(
        certify_single("DagExactMaxDepthSafe", &depth_spec(715_827_882, "DagExactMaxDepthSafe"), cfg, &pk_only).is_some(),
        "3-step DAG depth staying within i32::MAX must certify"
    );

    // 2. Convex-hull gap self-loop in simulated LetRec: `{0, 2}` solved MUST NOT admit unsolved `1`.
    let gap_loop = r#"---- MODULE SimLetRecGapLoop ----
EXTENDS Integers
CONSTANTS PublicKey
VARIABLES n, owner
RECURSIVE Loop(_)
Loop(k) == IF k = 0 \/ k = 2 THEN 0 ELSE 0 + Loop(1)
Init == n \in 0..2 /\ owner \in PublicKey
Next == n' \in 0..2 /\ owner' \in PublicKey
Inv == Loop(n) = 0 /\ owner \in PublicKey
====
"#;
    let gap_ok = r#"---- MODULE SimLetRecGapOk ----
EXTENDS Integers
CONSTANTS PublicKey
VARIABLES n, owner
RECURSIVE Down(_)
Down(k) == IF k = 0 \/ k = 2 THEN 0 ELSE 1 + Down(0) + Down(2)
Init == n \in 0..2 /\ owner \in PublicKey
Next == n' \in 0..2 /\ owner' \in PublicKey
Inv == Down(n) >= 0 /\ owner \in PublicKey
====
"#;
    let pk_cfg = "CONSTANTS\n  PublicKey = {pk1, pk2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(
        certify_single("SimLetRecGapLoop", gap_loop, pk_cfg, &pk_only).is_none(),
        "self-loop inside interval gap of solved seeds must fail closed"
    );
    assert!(
        certify_single("SimLetRecGapOk", gap_ok, pk_cfg, &pk_only).is_some(),
        "terminating branching call to solved gap endpoints must certify"
    );

    // 3. Tuple-bound `\E <<h, p>> \in (Hash \X Hash) \ DOMAIN ledger` MUST NOT synthesize
    //    `h \notin DOMAIN ledger` (which falsely certifies a cyclic overwrite).
    let tuple_cycle = r#"---- MODULE TupleBinderCycle ----
EXTENDS TLC
CONSTANTS PublicKey, Hash, NoHash, NoBlock
VARIABLE ledger
RECURSIVE Walk(_, _)
Walk(l, h) ==
  IF h \notin DOMAIN l THEN NoHash
  ELSE IF l[h].type = "open" THEN l[h].owner
  ELSE Walk(l, l[h].prev)
Init == ledger = [h \in {} |-> NoBlock]
AddOpen(h, pk) ==
  /\ h \notin DOMAIN ledger
  /\ ledger' = ledger @@ (h :> [type |-> "open", owner |-> pk])
OverwriteCycle ==
  \E <<h, p>> \in (Hash \X Hash) \ DOMAIN ledger :
    /\ p \in DOMAIN ledger
    /\ ledger' = (h :> [type |-> "send", prev |-> p]) @@ ledger
Next ==
  \/ \E h \in Hash, pk \in PublicKey : AddOpen(h, pk)
  \/ OverwriteCycle
Inv == \A h \in Hash : Walk(ledger, h) \in PublicKey \cup {NoHash}
====
"#;
    assert!(
        certify_single("TupleBinderCycle", tuple_cycle, cfg, &pk_only).is_none(),
        "tuple-bound existential overwrite cycle must fail closed"
    );
}

#[test]
fn memo_coupled_dag_agreement_negative_controls() {
    let pk_only = [vec!["pk1".into(), "pk2".into()]];
    let cfg = "\
CONSTANTS
  PublicKey = {pk1, pk2}
  Hash = {h1, h2, h3}
  NoBlock = NoBlockVal
  InitOwner = InitOwnerVal
  h1 = h1
INIT Init
NEXT Next
INVARIANT Inv
";
    let memo_spec = |mod_name: &str, init_ledger: &str, extra_action: &str| {
        format!(
            r#"---- MODULE {mod_name} ----
CONSTANTS PublicKey, Hash, NoBlock, InitOwner, h1
VARIABLES hashFunction, ledger

HashOf(b) ==
  IF \E h \in Hash : hashFunction[h] = b
  THEN CHOOSE h \in Hash : hashFunction[h] = b
  ELSE CHOOSE h \in Hash : hashFunction[h] = NoBlock

RECURSIVE PublicKeyOf(_, _)
PublicKeyOf(l, hash) ==
  LET block == l[hash] IN
  CASE block.type = "open" -> block.owner
    [] OTHER -> PublicKeyOf(l, block.previous)

Init ==
  /\ hashFunction = [h \in Hash |-> NoBlock]
  /\ ledger = {init_ledger}

AddOpen(pk) ==
  /\ \E h \in Hash : hashFunction[h] = NoBlock
  /\ LET b == [type |-> "open", owner |-> pk]
         h == HashOf(b)
     IN /\ hashFunction' = [hashFunction EXCEPT ![h] = b]
        /\ ledger' = [ledger EXCEPT ![h] = b]

AddSend(prev) ==
  /\ \E h \in Hash : hashFunction[h] = NoBlock
  /\ ledger[prev] # NoBlock
  /\ LET b == [type |-> "send", previous |-> prev]
         h == HashOf(b)
     IN /\ hashFunction' = [hashFunction EXCEPT ![h] = b]
        /\ ledger' = [ledger EXCEPT ![h] = b]

Next ==
  \/ \E pk \in PublicKey : AddOpen(pk)
  \/ \E prev \in Hash : AddSend(prev){extra_action}

Inv ==
  \A h \in Hash :
    ledger[h] # NoBlock => PublicKeyOf(ledger, h) \in PublicKey \cup {{InitOwner}}
====
"#
        )
    };

    // (1) Positive control: both `hashFunction` and `ledger` start all-sentinel
    //     and any reset of `ledger` is also strictly all-sentinel -> certifies.
    let all_sentinel = "[h \\in Hash |-> NoBlock]";
    let clean_reset = "\n  \\/ (/\\ ledger' = [h \\in Hash |-> NoBlock]\n      /\\ UNCHANGED hashFunction)";
    let ok_spec = memo_spec("MemoDagClean", all_sentinel, clean_reset);
    assert!(
        certify_single("MemoDagClean", &ok_spec, cfg, &pk_only).is_some(),
        "memo-coupled DAG with all-sentinel Init and all-sentinel reset must certify"
    );

    // (2) Seeded-ledger Init: `ledger[h1]` starts with a symmetric unmoved
    //     terminal record while `hashFunction` is empty; `AddSend(h1)` can
    //     allocate `h1` and form a 1-step self-loop -> MUST fail closed.
    let seeded_ledger = "[h \\in Hash |-> IF h = h1 THEN [type |-> \"open\", owner |-> InitOwner] ELSE NoBlock]";
    let seeded_init_spec = memo_spec("MemoDagSeededInit", seeded_ledger, "");
    assert!(
        certify_single("MemoDagSeededInit", &seeded_init_spec, cfg, &pk_only).is_none(),
        "memo-coupled DAG with seeded terminal record in Init must fail closed"
    );

    // (3) Seeded-ledger Next reset: `Init` is all-sentinel, but a `Next` branch
    //     resets `ledger` to a seeded terminal record while `hashFunction` stays
    //     unchanged -> breaks agreement and allows a self-loop -> MUST fail closed.
    let seeded_reset = format!("\n  \\/ (/\\ ledger' = {seeded_ledger}\n      /\\ UNCHANGED hashFunction)");
    let seeded_reset_spec = memo_spec("MemoDagSeededReset", all_sentinel, &seeded_reset);
    assert!(
        certify_single("MemoDagSeededReset", &seeded_reset_spec, cfg, &pk_only).is_none(),
        "memo-coupled DAG with seeded terminal reset in Next must fail closed"
    );
}

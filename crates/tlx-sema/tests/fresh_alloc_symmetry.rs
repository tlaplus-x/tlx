//! End-to-end semantic + Lean certification tests for injective-memo fresh-slot
//! allocator `CHOOSE` orbit symmetry and reconstructible `VIEW`s
//! (`FreshAllocSymCertificate.lean`).

use std::path::Path;

use tlx_front::cfg::parse_cfg;
use tlx_sema::hir::{Expr, ExprKind, OpRef, RootSymbol, VarId};
use tlx_sema::optimize::{fresh_alloc_subgroup_symmetry_certificate_with_spec, CheckSpec, SymGroup, SymSubgroup};
use tlx_sema::Program;

const RULES_LEAN: &str = include_str!("../src/optimize/Rules.lean");

const FRESH_ALLOC_THEOREMS: &[&str] = &[
    "generators_valid",
    "generated_subgroup_sound",
    "inductive_invariant",
    "orbit_key_equivalent",
    "certificate",
    "optimization_correct",
    "specification_correct",
    "counterexample_lifts",
    "deadlock_preserved",
];

fn fixture_sources() -> (String, String) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let tla = std::fs::read_to_string(root.join("proofs/symmetry/FreshAllocChoose.tla")).unwrap();
    let cfg = std::fs::read_to_string(root.join("proofs/symmetry/FreshAllocChoose.cfg")).unwrap();
    (tla, cfg)
}

fn coupled_hash_subgroup() -> SymSubgroup {
    SymSubgroup {
        groups: vec![
            SymGroup::model(vec!["h1".into(), "h2".into(), "h3".into()]),
            SymGroup::model(vec!["n1".into(), "n2".into()]),
            SymGroup::model(vec!["sk1".into(), "sk2".into()]),
            SymGroup::model(vec!["pk1".into(), "pk2".into()]),
        ],
        generators: vec![
            vec![vec![1, 0, 2], vec![0, 1], vec![0, 1], vec![0, 1]],
            vec![vec![1, 2, 0], vec![0, 1], vec![0, 1], vec![0, 1]],
            vec![vec![0, 1, 2], vec![1, 0], vec![1, 0], vec![1, 0]],
        ],
    }
}

fn load_and_certify(name: &str, tla: &str, cfg_src: &str, subgroup: &SymSubgroup, retained_names: Option<&[&str]>) -> Option<String> {
    let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg_src);
    let tla_path = dir.join(format!("{name}.tla"));
    let mut prog = Program::load(&tla_path, &[]).expect("load program");
    prog.resolve_all_root();
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    let mut root_expr = |root: &str| {
        let Some(RootSymbol::Def(id)) = prog.lookup_root(root) else {
            panic!("missing {root}");
        };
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
    let retained: Option<Vec<VarId>> = retained_names.map(|names| {
        names
            .iter()
            .map(|nm| {
                let idx = prog.vars.iter().position(|v| v.name.as_ref() == *nm).unwrap_or_else(|| panic!("missing var {nm}"));
                VarId(idx as u32)
            })
            .collect()
    });
    fresh_alloc_subgroup_symmetry_certificate_with_spec(&prog, &cfg, &init, &next, spec, subgroup, retained.as_deref(), None)
}

#[test]
fn fresh_alloc_choose_fixture_certifies_and_verifies_in_lean() {
    let (tla, cfg) = fixture_sources();
    let sg = coupled_hash_subgroup();

    let cert = load_and_certify("FreshAllocChoose", &tla, &cfg, &sg, Some(&["ledger", "received"]))
        .expect("FreshAllocChoose must certify with omitting VIEW");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert.contains("sorry"));

    let standalone = format!("{RULES_LEAN}\n{cert}");
    tlx_testkit::lean::verify_standalone_if_available("fresh-alloc-choose", &standalone, FRESH_ALLOC_THEOREMS);
}

#[test]
fn perturbation_without_view_certifies() {
    let (tla, cfg) = fixture_sources();
    let cfg_no_view: String = cfg.lines().filter(|l| !l.trim_start().starts_with("VIEW")).collect::<Vec<_>>().join("\n") + "\n";
    let cert = load_and_certify("FreshAllocChoose", &tla, &cfg_no_view, &coupled_hash_subgroup(), None)
        .expect("FreshAllocChoose without VIEW must certify");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert.contains("sorry"));
}

#[test]
fn perturbation_reversed_if_branch_order_certifies() {
    let (tla, cfg) = fixture_sources();
    let reversed = tla.replace(
        "HashOf(b) ==\n\
         \x20 IF \\E h \\in Hash : hashFunction[h] = b\n\
         \x20 THEN CHOOSE h \\in Hash : hashFunction[h] = b\n\
         \x20 ELSE CHOOSE h \\in Hash : hashFunction[h] = NoBlock",
        "HashOf(b) ==\n\
         \x20 IF ~(\\E h \\in Hash : hashFunction[h] = b)\n\
         \x20 THEN CHOOSE h \\in Hash : hashFunction[h] = NoBlock\n\
         \x20 ELSE CHOOSE h \\in Hash : hashFunction[h] = b",
    );
    assert_ne!(tla, reversed, "replacement must match FreshAllocChoose.tla");
    let cert = load_and_certify("FreshAllocChoose", &reversed, &cfg, &coupled_hash_subgroup(), Some(&["ledger", "received"]))
        .expect("reversed IF branch order must certify");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert.contains("sorry"));
}

#[test]
fn perturbation_renamed_identifiers_certifies() {
    let (tla, cfg) = fixture_sources();
    let rename = |s: String| {
        s.replace("FreshAllocChoose", "FreshAllocRenamed")
            .replace("HashOf", "SlotFor")
            .replace("UndefinedHashesExist", "FreePtrsLeft")
            .replace("hashFunction", "heap")
            .replace("lastHash", "recentPtr")
            .replace("NoBlock", "NullObj")
            .replace("NoHash", "NullPtr")
            .replace("Hash", "Ptr")
            .replace("ledger", "store")
            .replace("received", "inbox")
            .replace("PrivKeyOf", "SecretOf")
            .replace("PubKeyOf", "VerifyOf")
            .replace("PrivKey", "SKey")
            .replace("PubKey", "PKey")
            .replace("Node", "Peer")
    };
    let tla_r = rename(tla);
    let cfg_r = rename(cfg);
    let cert = load_and_certify("FreshAllocRenamed", &tla_r, &cfg_r, &coupled_hash_subgroup(), Some(&["store", "inbox"]))
        .expect("renamed identifiers must certify without hardcoded names");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert.contains("sorry"));
}

#[test]
fn perturbation_string_scalarset_pool_certifies() {
    let (tla, cfg) = fixture_sources();
    let cfg_str = cfg.replace("Hash = {h1, h2, h3}", "Hash = {\"id1\", \"id2\", \"id3\"}");
    assert_ne!(cfg, cfg_str);
    let sg = SymSubgroup {
        groups: vec![
            SymGroup::str(vec!["id1".into(), "id2".into(), "id3".into()]),
            SymGroup::model(vec!["n1".into(), "n2".into()]),
            SymGroup::model(vec!["sk1".into(), "sk2".into()]),
            SymGroup::model(vec!["pk1".into(), "pk2".into()]),
        ],
        generators: vec![
            vec![vec![1, 0, 2], vec![0, 1], vec![0, 1], vec![0, 1]],
            vec![vec![1, 2, 0], vec![0, 1], vec![0, 1], vec![0, 1]],
            vec![vec![0, 1, 2], vec![1, 0], vec![1, 0], vec![1, 0]],
        ],
    };
    let cert = load_and_certify("FreshAllocChoose", &tla, &cfg_str, &sg, Some(&["ledger", "received"]))
        .expect("Str scalarset allocator pool must certify");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert.contains("sorry"));
}

#[test]
fn negative_asymmetric_init_refused() {
    let (tla, cfg) = fixture_sources();
    let bad_tla = tla
        .replace("CONSTANTS Hash, Node, PrivKey, PubKey, NoBlock, NoHash,", "CONSTANTS Hash, Node, PrivKey, PubKey, NoBlock, NoHash, h1,")
        .replace(
            "hashFunction = [h \\in Hash |-> NoBlock]",
            "hashFunction = [h \\in Hash |-> IF h = h1 THEN [kind |-> \"genesis\", author |-> n1, pub |-> PubKeyOf[n1]] ELSE NoBlock]",
        );
    let mut bad_cfg = cfg.clone();
    bad_cfg.push_str("CONSTANT h1 = h1\n");
    assert_ne!(tla, bad_tla);
    assert!(
        load_and_certify("FreshAllocChoose", &bad_tla, &bad_cfg, &coupled_hash_subgroup(), Some(&["ledger", "received"])).is_none(),
        "asymmetric Init pre-populating hashFunction[h1] must be refused"
    );
}

#[test]
fn negative_overwrite_allocated_slot_refused() {
    let (tla, cfg) = fixture_sources();
    let bad_tla = tla.replace(
        "/\\ hashFunction' = [hashFunction EXCEPT ![h] = b]",
        "/\\ hashFunction' = [hashFunction EXCEPT ![h] = [kind |-> \"tampered\", author |-> n, pub |-> PubKeyOf[n]]]",
    );
    assert_ne!(tla, bad_tla);
    assert!(
        load_and_certify("FreshAllocChoose", &bad_tla, &cfg, &coupled_hash_subgroup(), Some(&["ledger", "received"])).is_none(),
        "overwriting hashFunction[h] with a value different from allocVal must be refused"
    );
}

#[test]
fn negative_raw_unallocated_key_leak_refused() {
    let (tla, cfg) = fixture_sources();
    let bad_tla = tla.replace(
        "Next == CreateGenesis \\/ ProcessBlock \\/ CreateTx",
        "LeakRaw ==\n\
         \x20 \\E n \\in Node :\n\
         \x20   \\E h \\in Hash :\n\
         \x20     /\\ received' = [received EXCEPT ![n] = @ \\cup {[block |-> [kind |-> \"leak\", author |-> n, pub |-> PubKeyOf[n]], sig |-> [data |-> h, key |-> PrivKeyOf[n]]]}]\n\
         \x20     /\\ UNCHANGED <<hashFunction, lastHash, ledger>>\n\
         Next == CreateGenesis \\/ ProcessBlock \\/ CreateTx \\/ LeakRaw",
    );
    assert_ne!(tla, bad_tla);
    assert!(
        load_and_certify("FreshAllocChoose", &bad_tla, &cfg, &coupled_hash_subgroup(), Some(&["ledger", "received"])).is_none(),
        "leaking raw unallocated key h into received without hashFunction[h] /= NoBlock must be refused"
    );
}

#[test]
fn negative_last_hash_specific_equality_while_omitted_refused() {
    let (tla, cfg) = fixture_sources();
    let bad_tla = tla.replace(
        "Safety ==\n  /\\ lastHash \\in Hash \\cup {NoHash}",
        "Safety ==\n  /\\ lastHash \\in Hash \\cup {NoHash}\n  /\\ \\A h \\in Hash : lastHash = h => hashFunction[h] /= NoBlock",
    );
    assert_ne!(tla, bad_tla);
    assert!(
        load_and_certify("FreshAllocChoose", &bad_tla, &cfg, &coupled_hash_subgroup(), Some(&["ledger", "received"])).is_none(),
        "reading lastHash by equality against a specific hash while omitted from VIEW must be refused"
    );
}

#[test]
fn negative_empty_witness_domain_refused() {
    let (tla, cfg) = fixture_sources();
    // Drop Node = {} so broadcast `[m \in Node |-> received[m] \cup {msg}]` writes to an
    // empty domain and leaves hashFunction unreconstructible under VIEW == <<ledger, received>>.
    let bad_tla = tla
        .replace("PrivKeyOf == n1 :> sk1 @@ n2 :> sk2", "PrivKeyOf == [n \\in {} |-> sk1]")
        .replace("PubKeyOf == n1 :> pk1 @@ n2 :> pk2", "PubKeyOf == [n \\in {} |-> pk1]");
    let bad_cfg = cfg.replace("Node = {n1, n2}", "Node = {}");
    let sg_hash_only = SymSubgroup {
        groups: vec![SymGroup::model(vec!["h1".into(), "h2".into(), "h3".into()])],
        generators: vec![vec![vec![1, 0, 2]], vec![vec![1, 2, 0]]],
    };
    assert!(
        load_and_certify("FreshAllocChoose", &bad_tla, &bad_cfg, &sg_hash_only, Some(&["ledger", "received"])).is_none(),
        "empty Node = {{}} losing witness domain needed to reconstruct hashFunction must be refused"
    );
}

#[test]
fn negative_missing_witness_on_omitted_table_refused() {
    let (tla, cfg) = fixture_sources();
    // Action allocates in hashFunction without recording any witness in ledger or received,
    // breaking tbl reconstruction under omitting VIEW == <<ledger, received>>.
    let bad_tla = tla.replace(
        "/\\ received' = [m \\in Node |-> received[m] \\cup {[block |-> b, sig |-> [data |-> h, key |-> PrivKeyOf[n]]]}]",
        "/\\ received' = received",
    );
    assert_ne!(tla, bad_tla);
    assert!(
        load_and_certify("FreshAllocChoose", &bad_tla, &cfg, &coupled_hash_subgroup(), Some(&["ledger", "received"])).is_none(),
        "allocating into omitted hashFunction without writing a retained witness must be refused"
    );
}

#[test]
fn perturbation_reversed_primed_eq_guard_order_certifies() {
    let (tla, cfg) = fixture_sources();
    // Case A: `lastHash' = sb.sig.data` BEFORE `lastHash' = h` (CHOOSE-bearing
    // definition comes second; partition_step_conjuncts must prefer it and turn
    // the earlier equality into a post-guard).
    let before = tla.replace("IN /\\ sb.sig.data = h", "IN /\\ lastHash' = sb.sig.data");
    assert_ne!(tla, before);
    let cert_a = load_and_certify("FreshAllocChoose", &before, &cfg, &coupled_hash_subgroup(), Some(&["ledger", "received"]))
        .expect("reversed primed equality guard order must still certify");
    assert!(cert_a.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert_a.contains("sorry"));

    // Case B: `sb.sig.data = lastHash'` AFTER `lastHash' = h` (primed var on
    // RHS of a sibling guard, matching ValidateSignature(..., lastHash')).
    let after = tla.replace(
        "IN /\\ sb.sig.data = h\n            /\\ hashFunction' = [hashFunction EXCEPT ![h] = sb.block]\n            /\\ lastHash' = h",
        "IN /\\ hashFunction' = [hashFunction EXCEPT ![h] = sb.block]\n            /\\ lastHash' = h\n            /\\ sb.sig.data = lastHash'",
    );
    assert_ne!(tla, after);
    let cert_b = load_and_certify("FreshAllocChoose", &after, &cfg, &coupled_hash_subgroup(), Some(&["ledger", "received"]))
        .expect("trailing primed equality guard must still certify");
    assert!(cert_b.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert_b.contains("sorry"));
}

#[test]
fn module_scoped_cfg_overrides_and_def_subst_certify() {
    let sub_tla = r#"---- MODULE SubAlloc ----
CONSTANTS Hash, Alloc(_, _, _)
VARIABLES lastHash, ledger

NoBlock == CHOOSE b : b \notin {[tag |-> "v"]}
NoHash == CHOOSE h : h \notin Hash

Init ==
  /\ lastHash = NoHash
  /\ ledger = [h \in Hash |-> NoBlock]

Step ==
  /\ LET b == [tag |-> "v"] IN
     /\ Alloc(b, lastHash, lastHash')
     /\ ledger' = [ledger EXCEPT ![lastHash'] = [block |-> b]]

Safety ==
  /\ lastHash \in Hash \cup {NoHash}
====
"#;
    let main_tla = r#"---- MODULE MainAlloc ----
CONSTANTS Hash, Alloc(_, _, _), NoBlockVal, NoHashVal
VARIABLES hashFunction, lastHash, ledger

S == INSTANCE SubAlloc

HasFree == \E h \in Hash : hashFunction[h] = S!NoBlock
HashOf(b) ==
  IF \E h \in Hash : hashFunction[h] = b
  THEN CHOOSE h \in Hash : hashFunction[h] = b
  ELSE CHOOSE h \in Hash : hashFunction[h] = S!NoBlock

AllocImpl(b, oldH, newH) ==
  LET h == HashOf(b) IN
  /\ newH = h
  /\ hashFunction' = [hashFunction EXCEPT ![h] = b]

Init ==
  /\ hashFunction = [h \in Hash |-> S!NoBlock]
  /\ S!Init

Next ==
  IF HasFree
  THEN S!Step
  ELSE /\ UNCHANGED hashFunction
       /\ UNCHANGED lastHash
       /\ UNCHANGED ledger

Safety == S!Safety
====
"#;
    let cfg_src = r#"CONSTANTS
  Alloc <- AllocImpl
  Hash = {h1, h2, h3}
  NoBlockVal = NoBlockVal
  NoHashVal = NoHashVal
  NoBlock = [SubAlloc]NoBlockVal
  NoHash = [SubAlloc]NoHashVal
INIT Init
NEXT Next
INVARIANT Safety
"#;
    let dir = tlx_testkit::TempDir::new("fresh-alloc-mod-override");
    dir.write("SubAlloc.tla", sub_tla);
    dir.write("MainAlloc.tla", main_tla);
    dir.write("MainAlloc.cfg", cfg_src);
    let mut prog = Program::load(&dir.join("MainAlloc.tla"), &[]).expect("load MainAlloc");
    prog.resolve_all_root();
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    let mut root_expr = |name: &str| {
        let Some(RootSymbol::Def(id)) = prog.lookup_root(name) else { panic!("missing {name}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, prog.defs[id.idx()].span)
    };
    let init = root_expr("Init");
    let next = root_expr("Next");
    let inv = root_expr("Safety");
    let spec = CheckSpec { invariants: &[inv], init_props: &[], constraints: &[], action_constraints: &[], action_props: &[] };
    let sg = SymSubgroup {
        groups: vec![SymGroup::model(vec!["h1".into(), "h2".into(), "h3".into()])],
        generators: vec![vec![vec![1, 0, 2]], vec![vec![1, 2, 0]]],
    };
    let ledger_var = VarId(prog.vars.iter().position(|v| v.name.as_ref() == "ledger").unwrap() as u32);
    let cert = fresh_alloc_subgroup_symmetry_certificate_with_spec(&prog, &cfg, &init, &next, spec, &sg, Some(&[ledger_var]), None)
        .expect("module-scoped [SubAlloc] value bindings and <- override must certify");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(cert.contains("def_subst_bindings_match"));
    assert!(cert.contains("certificate_with_overrides"));
    assert!(!cert.contains("sorry"));
}

#[test]
fn repeated_init_equality_certifies_and_verifies_in_lean() {
    let (tla, cfg) = fixture_sources();
    let sg = coupled_hash_subgroup();

    // Duplicate constant initialization equality: must partition into one
    // assignment plus a variable-free guard `NoHash = NoHash` whose emitted
    // Lean certificate satisfies `checkModel` (`spec_valid`).
    let dup_tla = tla.replacen("/\\ lastHash = NoHash", "/\\ lastHash = NoHash\n  /\\ lastHash = NoHash", 1);
    assert_ne!(tla, dup_tla);
    let cert = load_and_certify("FreshAllocChoose", &dup_tla, &cfg, &sg, Some(&["ledger", "received"]))
        .expect("repeated constant Init equality must certify");
    assert!(cert.contains("namespace TlxOptimization.GeneratedFreshAllocSymmetry"));
    assert!(!cert.contains("sorry"));

    let standalone = format!("{RULES_LEAN}\n{cert}");
    tlx_testkit::lean::verify_standalone_if_available("fresh-alloc-dup-init", &standalone, FRESH_ALLOC_THEOREMS);

    // State-variable-referencing Init guards (both direct inequality and
    // duplicate equality referencing another state variable) must be refused
    // rather than emitting an uncheckable certificate.
    let bad_ineq = tla.replacen("/\\ lastHash = NoHash", "/\\ lastHash = NoHash\n  /\\ lastHash # NoBlock", 1);
    assert_ne!(tla, bad_ineq);
    assert!(
        load_and_certify("FreshAllocChoose", &bad_ineq, &cfg, &sg, Some(&["ledger", "received"])).is_none(),
        "Init guard mentioning a state variable must be refused"
    );

    let bad_dup_var = tla.replacen("/\\ lastHash = NoHash", "/\\ lastHash = NoHash\n  /\\ lastHash = hashFunction", 1);
    assert_ne!(tla, bad_dup_var);
    assert!(
        load_and_certify("FreshAllocChoose", &bad_dup_var, &cfg, &sg, Some(&["ledger", "received"])).is_none(),
        "repeated Init equality referencing another state variable must be refused"
    );
}

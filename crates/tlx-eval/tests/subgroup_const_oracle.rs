//! Integration tests for `InterpConstOracle` driving `tlx-sema`'s subgroup and
//! `Int`-scalarset symmetry certification through `Interp::eval`, including
//! syntactic-perturbation invariance, `O(1)` cardinality fail-closed bounds,
//! and real `lean` + `#print axioms` verification when `lean` is available.

use tlx_eval::{Interp, InterpModel};
use tlx_front::cfg::parse_cfg;
use tlx_sema::optimize::{projection_lean, SymGroup, SymSubgroup};
use tlx_sema::Program;

fn load_model(name: &str, tla: &str, cfg_src: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::new(name);
    let path = dir.write(&format!("{name}.tla"), tla);
    let prog = Program::load(&path, &[]).expect("program load");
    let cfg = parse_cfg(cfg_src).expect("cfg parse");
    let ip = Interp::new(prog, cfg).expect("interp init");
    InterpModel::new(ip).expect("model init")
}

/// Verify a generated Lean certificate with real `lean` + `#print axioms`
/// (allowing only standard axioms `propext`, `Classical.choice`, `Quot.sound`).
fn verify_lean_if_available(label: &str, model: &InterpModel, cert: &str, expected_theorems: &[&str]) {
    let standalone = projection_lean(&model.ip.prog, &model.ip.cfg, Some("automatic-symmetry"), &[], None, Some(cert), None, false);
    tlx_testkit::lean::verify_standalone_if_available(label, &standalone, expected_theorems);
}

fn verify_lean_mutation_rejected_if_available(label: &str, model: &InterpModel, mutated_cert: &str) {
    let standalone = projection_lean(&model.ip.prog, &model.ip.cfg, Some("automatic-symmetry"), &[], None, Some(mutated_cert), None, false);
    tlx_testkit::lean::verify_mutation_rejected_if_available(label, &standalone);
}

fn extract_consts_block(cert: &str) -> &str {
    let start = cert.find("def consts : List (ConstVal groupSizes)").expect("missing def consts");
    let rest = &cert[start..];
    let end = rest.find("abbrev ExtVar").expect("missing abbrev ExtVar");
    &rest[..end]
}

#[test]
fn certifies_coupled_model_and_str_subgroups_via_oracle_and_verifies_lean() {
    let tla = r#"---- MODULE CoupledSub ----
EXTENDS TLC, Naturals
CONSTANTS Client, Key, c1, c2, k1, k2
VARIABLE owned
ClientPrimary == c1 :> k1 @@ c2 :> k2
Init == owned = [c \in Client |-> ClientPrimary[c]]
Next == \E c \in Client : owned' = [owned EXCEPT ![c] = ClientPrimary[c]]
Inv == \A c \in Client : owned[c] \in Key
====
"#;
    let cfg = "CONSTANTS Client = {c1, c2}\n Key = {k1, k2}\n c1 = c1\n c2 = c2\n k1 = k1\n k2 = k2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let model = load_model("CoupledSub", tla, cfg);
    let good = SymSubgroup {
        groups: vec![SymGroup::model(vec!["c1".into(), "c2".into()]), SymGroup::model(vec!["k1".into(), "k2".into()])],
        generators: vec![vec![vec![1, 0], vec![1, 0]]],
    };
    let (cert, layouts) =
        model.subgroup_symmetry_certificate_with_layout(&good).expect("coupled (c1 c2)(k1 k2) should certify via InterpConstOracle");
    assert!(layouts.is_none());
    assert!(cert.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"));
    assert!(cert.contains("def consts : List (ConstVal groupSizes)"));
    verify_lean_if_available("coupled-model", &model, &cert, &["generators_valid", "generated_subgroup_sound", "optimization_correct"]);

    // Negative Lean mutation: replacing coupled generator with uncoupled `[[1, 0], [0, 1]]` must fail Lean verification.
    let mutated = cert.replace("[[1, 0], [1, 0]]", "[[1, 0], [0, 1]]");
    assert_ne!(mutated, cert.lean, "mutation must alter generator table");
    verify_lean_mutation_rejected_if_available("coupled-model-broken-gen", &model, &mutated);

    // Uncoupled generator `(c1 c2)` alone breaks ClientPrimary and must be refused.
    let bad = SymSubgroup { groups: good.groups.clone(), generators: vec![vec![vec![1, 0], vec![0, 1]]] };
    assert!(model.subgroup_symmetry_certificate_with_layout(&bad).is_none());

    // Opaque String scalarset variant.
    let tla_str = r#"---- MODULE CoupledStr ----
EXTENDS TLC, Naturals
CONSTANTS Client, Key
VARIABLE owned
ClientPrimary == "c1" :> "k1" @@ "c2" :> "k2"
Init == owned = [c \in Client |-> ClientPrimary[c]]
Next == \E c \in Client : owned' = [owned EXCEPT ![c] = ClientPrimary[c]]
Inv == \A c \in Client : owned[c] \in Key
====
"#;
    let cfg_str = "CONSTANTS Client = {\"c1\", \"c2\"}\n Key = {\"k1\", \"k2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let model_str = load_model("CoupledStr", tla_str, cfg_str);
    let good_str = SymSubgroup {
        groups: vec![SymGroup::str(vec!["c1".into(), "c2".into()]), SymGroup::str(vec!["k1".into(), "k2".into()])],
        generators: vec![vec![vec![1, 0], vec![1, 0]]],
    };
    let (cert_str, _) =
        model_str.subgroup_symmetry_certificate_with_layout(&good_str).expect("coupled opaque String subgroup should certify");
    assert!(cert_str.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"));
    verify_lean_if_available("coupled-str", &model_str, &cert_str, &["generators_valid", "generated_subgroup_sound"]);
}

#[test]
fn certifies_directed_z4_and_undirected_d4_ring_subgroups_and_rejects_d4_on_directed() {
    let tla = r#"---- MODULE RingSub ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2, n3, n4
VARIABLE tok, step
NextNode == [n \in Node |-> CASE n = n1 -> n2 [] n = n2 -> n3 [] n = n3 -> n4 [] n = n4 -> n1]
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == tok \in Node /\ step = 0
Next == step < 3 /\ tok' = NextNode[tok] /\ step' = step + 1
Inv == tok \in Node
StateConstraint == step <= 2
ActProp == [][step' >= step]_<<tok, step>>
====
"#;
    let cfg = "CONSTANTS Node = {n1, n2, n3, n4}\n n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\n\
               INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT StateConstraint\nPROPERTY ActProp\n";
    let model = load_model("RingSub", tla, cfg);

    let z4 = SymSubgroup {
        groups: vec![SymGroup::model(vec!["n1".into(), "n2".into(), "n3".into(), "n4".into()])],
        generators: vec![vec![vec![1, 2, 3, 0]]],
    };
    let (cert, _) = model.subgroup_symmetry_certificate_with_layout(&z4).expect("directed Z_4 constrained ring should certify");
    assert!(cert.contains("theorem constrained_optimization_correct"));
    assert!(cert.contains("theorem generators_valid"));
    verify_lean_if_available("directed-z4", &model, &cert, &["generators_valid", "constrained_optimization_correct"]);

    // Reflection `(n1 n4)(n2 n3)` breaks directed NextNode and must fail closed.
    let d4 = SymSubgroup { groups: z4.groups.clone(), generators: vec![vec![vec![1, 2, 3, 0]], vec![vec![3, 2, 1, 0]]] };
    assert!(model.subgroup_symmetry_certificate_with_layout(&d4).is_none());

    // Undirected ring using Edges certifies full D_4.
    let tla_undir = r#"---- MODULE UndirRing ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == cur \in Node
Next == \E m \in Node : {cur, m} \in Edges /\ cur' = m
Inv == cur \in Node
====
"#;
    let cfg_undir = "CONSTANTS Node = {n1, n2, n3, n4}\n n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let model_u = load_model("UndirRing", tla_undir, cfg_undir);
    let (cert_d4, _) = model_u.subgroup_symmetry_certificate_with_layout(&d4).expect("undirected D_4 ring should certify");
    verify_lean_if_available("undir-d4", &model_u, &cert_d4, &["generators_valid", "generated_subgroup_sound"]);
}

#[test]
fn certifies_int_scalarset_and_coupled_int_key_and_verifies_lean() {
    let full_tla = include_str!("../../../proofs/symmetry/IntScalarset.tla");
    let full_cfg = include_str!("../../../proofs/symmetry/IntScalarset.cfg");
    let full_model = load_model("IntScalarset", full_tla, full_cfg);
    let (full_cert, full_layouts) =
        full_model.symmetry_certificate_with_layout(&[SymGroup::int(vec![1, 2, 3])]).expect("full Int scalarset should certify");
    assert!(full_cert.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
    assert!(full_cert.contains("theorem sorts_valid"));
    let layouts = full_layouts.expect("Int scalarset must emit runtime var_layouts");
    assert_eq!(layouts.len(), 3);
    assert!(layouts[0].has_int_key(), "owner should carry IntKey");
    assert!(layouts[1].has_int_key(), "count domain should carry IntKey");
    assert!(!layouts[2].has_int_key(), "ts must stay Plain");
    verify_lean_if_available("int-scalarset", &full_model, &full_cert, &["sorts_valid", "optimization_correct"]);

    let coupled_tla = include_str!("../../../proofs/symmetry/CoupledIntKey.tla");
    let coupled_cfg = include_str!("../../../proofs/symmetry/CoupledIntKey.cfg");
    let coupled_model = load_model("CoupledIntKey", coupled_tla, coupled_cfg);
    let sg = SymSubgroup {
        groups: vec![SymGroup::model(vec!["c1".into(), "c2".into()]), SymGroup::int(vec![1, 2])],
        generators: vec![vec![vec![1, 0], vec![1, 0]]],
    };
    let (cert_c, clayouts) =
        coupled_model.subgroup_symmetry_certificate_with_layout(&sg).expect("coupled (Model, Int) subgroup should certify");
    assert!(cert_c.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"));
    assert!(cert_c.contains("theorem sorts_valid"));
    let clayouts = clayouts.expect("coupled Int subgroup must emit runtime var_layouts");
    assert!(!clayouts[0].has_int_key(), "next_ts must stay Plain");
    assert!(!clayouts[1].has_int_key(), "client_ts must stay Plain");
    assert!(clayouts[2].has_int_key(), "locks must carry IntKey");
    verify_lean_if_available("coupled-int-key", &coupled_model, &cert_c, &["sorts_valid", "generators_valid", "generated_subgroup_sound"]);

    // Uncoupled generator moving only clients breaks ClientPrimary == c1 :> 1 @@ c2 :> 2.
    let bad_sg = SymSubgroup { groups: sg.groups.clone(), generators: vec![vec![vec![1, 0], vec![0, 1]]] };
    assert!(coupled_model.subgroup_symmetry_certificate_with_layout(&bad_sg).is_none());
}

#[test]
fn syntactic_perturbation_invariance_across_let_filter_fnconstruct_and_seq_normalization() {
    let ring_cfg = "CONSTANTS Node = {n1, n2, n3, n4}\n n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let d4 = SymSubgroup {
        groups: vec![SymGroup::model(vec!["n1".into(), "n2".into(), "n3".into(), "n4".into()])],
        generators: vec![vec![vec![1, 2, 3, 0]], vec![vec![3, 2, 1, 0]]],
    };

    // 1. Literal Edges baseline.
    let lit_tla = r#"---- MODULE EdgesLit ----
EXTENDS Naturals, FiniteSets
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == cur \in Node
Next == \E m \in Node : {cur, m} \in Edges /\ cur' = m
Inv == cur \in Node
====
"#;
    let lit_cert =
        load_model("EdgesLit", lit_tla, ring_cfg).subgroup_symmetry_certificate(&d4).expect("literal Edges should certify under D_4");

    // 2. Recursive LET fold (`RECURSIVE Gather(_)`) computing the same Edges set.
    let rec_let_tla = r#"---- MODULE EdgesRecLet ----
EXTENDS Naturals, FiniteSets
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
NextNode == [n \in Node |-> CASE n = n1 -> n2 [] n = n2 -> n3 [] n = n3 -> n4 [] n = n4 -> n1]
Edges ==
  LET RECURSIVE Gather(_)
      Gather(S) ==
        IF S = {} THEN {}
        ELSE LET x == CHOOSE e \in S : TRUE
             IN {{x, NextNode[x]}} \cup Gather(S \ {x})
  IN Gather(Node)
Init == cur \in Node
Next == \E m \in Node : {cur, m} \in Edges /\ cur' = m
Inv == cur \in Node
====
"#;
    let rec_let_cert = load_model("EdgesRecLet", rec_let_tla, ring_cfg)
        .subgroup_symmetry_certificate(&d4)
        .expect("recursive LET Edges should certify under D_4");
    assert_eq!(extract_consts_block(&rec_let_cert), extract_consts_block(&lit_cert));

    // 3. Recursive function LET (`f[s \in SUBSET Node]`) (6-arg MapThenFoldSet with dom_superset).
    let rec_fn_tla = r#"---- MODULE EdgesRecFn ----
EXTENDS Naturals, FiniteSets
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
NextNode == [n \in Node |-> CASE n = n1 -> n2 [] n = n2 -> n3 [] n = n3 -> n4 [] n = n4 -> n1]
Edges ==
  LET f[s \in SUBSET Node] ==
        IF s = {} THEN {}
        ELSE LET x == CHOOSE e \in s : TRUE
             IN {{x, NextNode[x]}} \cup f[s \ {x}]
  IN f[Node]
Init == cur \in Node
Next == \E m \in Node : {cur, m} \in Edges /\ cur' = m
Inv == cur \in Node
====
"#;
    let rec_fn_cert = load_model("EdgesRecFn", rec_fn_tla, ring_cfg)
        .subgroup_symmetry_certificate(&d4)
        .expect("recursive LET function Edges should certify under D_4");
    assert_eq!(extract_consts_block(&rec_fn_cert), extract_consts_block(&lit_cert));

    // Out-of-domain recursive function LET (`f[Node]` with domain `SUBSET {n1, n2}`) must fail closed.
    let bad_rec_fn_tla = rec_fn_tla.replace("MODULE EdgesRecFn", "MODULE EdgesBadRecFn").replace("SUBSET Node", "SUBSET {n1, n2}");
    assert!(load_model("EdgesBadRecFn", &bad_rec_fn_tla, ring_cfg).subgroup_symmetry_certificate(&d4).is_none());

    // 4. SetFilter over SUBSET Node computing the same Edges set.
    let filter_tla = r#"---- MODULE EdgesFilter ----
EXTENDS Naturals, FiniteSets
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
Edges == {p \in SUBSET Node : Cardinality(p) = 2 /\
  ((n1 \in p /\ n2 \in p) \/ (n2 \in p /\ n3 \in p) \/ (n3 \in p /\ n4 \in p) \/ (n4 \in p /\ n1 \in p))}
Init == cur \in Node
Next == \E m \in Node : {cur, m} \in Edges /\ cur' = m
Inv == cur \in Node
====
"#;
    let filter_cert = load_model("EdgesFilter", filter_tla, ring_cfg)
        .subgroup_symmetry_certificate(&d4)
        .expect("SetFilter Edges should certify under D_4");
    assert_eq!(extract_consts_block(&filter_cert), extract_consts_block(&lit_cert));

    // 5. Multi-binder FnConstruct adjacency matrix certifies under D_4 and rejects non-automorphism.
    let mat_tla = r#"---- MODULE EdgeMatrix ----
EXTENDS Naturals
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
Adj == [u, v \in Node |-> {u, v} \in {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}]
Init == cur \in Node
Next == \E m \in Node : Adj[cur, m] /\ cur' = m
Inv == cur \in Node
====
"#;
    let mat_model = load_model("EdgeMatrix", mat_tla, ring_cfg);
    let mat_cert = mat_model.subgroup_symmetry_certificate(&d4).expect("multi-binder FnConstruct Adj should certify under D_4");
    verify_lean_if_available("multi-binder-adj", &mat_model, &mat_cert, &["generators_valid", "generated_subgroup_sound"]);
    let bad_swap = SymSubgroup { groups: d4.groups.clone(), generators: vec![vec![vec![1, 0, 2, 3]]] };
    assert!(mat_model.subgroup_symmetry_certificate(&bad_swap).is_none());

    // 6. 1..n function vs tuple literal (`<<k1, k2>>` vs `[i \in 1..2 |-> IF i = 1 THEN k1 ELSE k2]`
    //    vs `[i \in {1, 2} |-> ...]` vs `1 :> k1 @@ 2 :> k2`) normalize identically through InterpConstOracle.
    let pair_cfg = "CONSTANTS Key = {k1, k2}\n k1 = k1\n k2 = k2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let swap_k = SymSubgroup { groups: vec![SymGroup::model(vec!["k1".into(), "k2".into()])], generators: vec![vec![vec![1, 0]]] };
    let pair_variants = [
        ("TupleLit", "{<<k1, k2>>, <<k2, k1>>}"),
        ("IntervalFn", "{[i \\in 1..2 |-> IF i = 1 THEN k1 ELSE k2], [i \\in 1..2 |-> IF i = 1 THEN k2 ELSE k1]}"),
        ("EnumFn", "{[i \\in {1, 2} |-> IF i = 1 THEN k1 ELSE k2], [i \\in {1, 2} |-> IF i = 1 THEN k2 ELSE k1]}"),
        ("AtAtFn", "{1 :> k1 @@ 2 :> k2, 1 :> k2 @@ 2 :> k1}"),
    ];
    let mut expected_consts: Option<String> = None;
    for (label, expr) in pair_variants {
        let tla = format!(
            "---- MODULE Pair{label} ----\nEXTENDS TLC, Naturals\nCONSTANTS Key, k1, k2\nVARIABLE p\n\
             Pairs == {expr}\nInit == p \\in Pairs\nNext == p' \\in Pairs\nInv == p[1] \\in Key /\\ p[2] \\in Key\n====\n"
        );
        let pair_model = load_model(&format!("Pair{label}"), &tla, pair_cfg);
        let cert = pair_model.subgroup_symmetry_certificate(&swap_k).unwrap_or_else(|| panic!("{label} should certify identically"));
        let consts = extract_consts_block(&cert).to_owned();
        if let Some(ref prev) = expected_consts {
            assert_eq!(&consts, prev, "{label} must emit identical ConstVal table to TupleLit");
        } else {
            verify_lean_if_available("pair-tuple-vs-fn", &pair_model, &cert, &["generators_valid", "generated_subgroup_sound"]);
            expected_consts = Some(consts);
        }
    }
}

#[test]
fn large_interval_and_unstabilized_constants_fail_closed_in_o1() {
    let cfg = "CONSTANTS Node = {n1, n2}\n n1 = n1\n n2 = n2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let swap = SymSubgroup { groups: vec![SymGroup::model(vec!["n1".into(), "n2".into()])], generators: vec![vec![vec![1, 0]]] };

    // Large interval `Big == 1..1000000` inside a subgroup constant expression must fail closed in O(1)
    // without enumerating 1,000,000 elements.
    let big_interval_tla = r#"---- MODULE BigInterval ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2
VARIABLE x
Big == 1..1000000
BadConst == [i \in Big |-> n1]
Init == x = n1 \/ x = n2
Next == x' = BadConst[1]
Inv == x \in Node
====
"#;
    let big_model = load_model("BigInterval", big_interval_tla, cfg);
    assert!(big_model.subgroup_symmetry_certificate(&swap).is_none());

    // Direct `Big == 1..1000000` paired with a moved key inside a subgroup constant fails closed in O(1).
    let big_pair_tla = r#"---- MODULE BigPair ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2
VARIABLE x
Big == 1..1000000
Table == n1 :> Big @@ n2 :> Big
Init == x \in Node
Next == x' \in Node /\ 1 \in Table[x]
Inv == x \in Node
====
"#;
    let big_pair_model = load_model("BigPair", big_pair_tla, cfg);
    assert!(big_pair_model.subgroup_symmetry_certificate(&swap).is_none());

    // Multi-binder huge second bound (`[a \in Node, b \in 1..1000000 |-> a]`) and huge Cartesian product
    // (`(1..500) \X (1..500)`) must fail closed in O(1) without enumerating elements.
    let big_multi_tla = big_interval_tla
        .replace("MODULE BigInterval", "MODULE BigMulti")
        .replace("BadConst == [i \\in Big |-> n1]", "BadConst == [a \\in Node, b \\in Big |-> a]")
        .replace("BadConst[1]", "BadConst[x, 1]");
    assert!(load_model("BigMulti", &big_multi_tla, cfg).subgroup_symmetry_certificate(&swap).is_none());

    let big_prod_tla = big_interval_tla
        .replace("MODULE BigInterval", "MODULE BigProd")
        .replace("Big == 1..1000000", "Big == (1..500) \\X (1..500)")
        .replace("BadConst[1]", "BadConst[<<1, 1>>]");
    assert!(load_model("BigProd", &big_prod_tla, cfg).subgroup_symmetry_certificate(&swap).is_none());

    // Singleton function set over a huge domain (`[1..1000000000 -> {n1}]`) must fail closed
    // BEFORE entering the function-set enumerator (which would otherwise allocate 10^9 entries).
    let singleton_fcn_set_tla = r#"---- MODULE HugeSingletonFcnSet ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2
VARIABLE x
Table == n1 :> [1..1000000000 -> {n1}] @@ n2 :> [1..1000000000 -> {n2}]
Init == x \in Node
Next == x' \in Node /\ ([i \in 1..1000000000 |-> x] \in Table[x])
Inv == x \in Node
====
"#;
    let t0 = std::time::Instant::now();
    assert!(load_model("HugeSingletonFcnSet", singleton_fcn_set_tla, cfg).subgroup_symmetry_certificate(&swap).is_none());
    assert!(t0.elapsed() < std::time::Duration::from_secs(2), "singleton huge FcnSet must fail before enumeration");

    // Binder-dependent huge inner powerset (`SUBSET (1..n)` for `n \in {24, 25}`) must fail closed
    // under the shared work budget BEFORE executing 2^24 iterations.
    let huge_dep_tla = r#"---- MODULE HugeDependentDomain ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Node, n1, n2
VARIABLE x
Dep == [n \in {24, 25} |-> {Cardinality(s) : s \in SUBSET (1..n)}]
Table == n1 :> Dep @@ n2 :> Dep
Init == x \in Node
Next == x' \in Node /\ 0 \in Table[x][24]
Inv == x \in Node
====
"#;
    let t1 = std::time::Instant::now();
    assert!(load_model("HugeDependentDomain", huge_dep_tla, cfg).subgroup_symmetry_certificate(&swap).is_none());
    assert!(t1.elapsed() < std::time::Duration::from_secs(2), "binder-dependent huge powerset must fail before enumeration");

    // Small passing binder-dependent domain (`n \in {1, 2, 3}` with `SUBSET (1..n)`) certifies and verifies in Lean.
    let small_dep_tla = r#"---- MODULE SmallDependentDomain ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANTS Node, n1, n2
VARIABLE x
Dep == [n \in {1, 2, 3} |-> {Cardinality(s) : s \in SUBSET (1..n)}]
Table == n1 :> Dep @@ n2 :> Dep
Init == x \in Node
Next == x' \in Node /\ 2 \in Table[x][3]
Inv == x \in Node
====
"#;
    let small_dep_model = load_model("SmallDependentDomain", small_dep_tla, cfg);
    let small_dep_cert = small_dep_model.subgroup_symmetry_certificate(&swap).expect("small binder-dependent powerset should certify");
    verify_lean_if_available("small-dep-domain", &small_dep_model, &small_dep_cert, &["generators_valid", "generated_subgroup_sound"]);

    // Bag builtins (`SetToBag`) are outside the strict allowlist and fail closed at admission
    // before materializing any pairs (both oversized `1..10^9` and small `Node`).
    let huge_s2b_tla = r#"---- MODULE HugeSetToBag ----
EXTENDS TLC, Naturals, Bags
CONSTANTS Node, n1, n2
VARIABLE x
Table == n1 :> SetToBag(1..1000000000) @@ n2 :> SetToBag(1..1000000000)
Init == x \in Node
Next == x' \in Node /\ BagIn(1, Table[x])
Inv == x \in Node
====
"#;
    let t2 = std::time::Instant::now();
    assert!(load_model("HugeSetToBag", huge_s2b_tla, cfg).subgroup_symmetry_certificate(&swap).is_none());
    assert!(t2.elapsed() < std::time::Duration::from_secs(2), "SetToBag(1..10^9) must fail before materialization");

    let small_s2b_tla = r#"---- MODULE SmallSetToBag ----
EXTENDS TLC, Naturals, Bags
CONSTANTS Node, n1, n2
VARIABLE x
Table == n1 :> SetToBag(Node) @@ n2 :> SetToBag(Node)
Init == x \in Node
Next == x' \in Node /\ BagIn(x, Table[x])
Inv == x \in Node
====
"#;
    assert!(load_model("SmallSetToBag", small_s2b_tla, cfg).subgroup_symmetry_certificate(&swap).is_none());

    // Oversized interval intersection with an empty result (`(1..1000000000) \cap {}`) must fail closed
    // at admission before scanning the interval, while a small intersection certifies cleanly.
    let huge_cap_tla = r#"---- MODULE HugeIntervalCap ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2
VARIABLE x
Table == n1 :> ((1..1000000000) \cap {}) @@ n2 :> ((1..1000000000) \cap {})
Init == x \in Node
Next == x' \in Node /\ 1 \notin Table[x]
Inv == x \in Node
====
"#;
    let t3 = std::time::Instant::now();
    assert!(load_model("HugeIntervalCap", huge_cap_tla, cfg).subgroup_symmetry_certificate(&swap).is_none());
    assert!(t3.elapsed() < std::time::Duration::from_secs(2), "(1..10^9) \\cap {{}} must fail at admission");

    let small_cap_tla = huge_cap_tla
        .replace("MODULE HugeIntervalCap", "MODULE SmallIntervalCap")
        .replace("(1..1000000000) \\cap {}", "(1..4) \\cap {2, 3}");
    let small_cap_model = load_model("SmallIntervalCap", &small_cap_tla, cfg);
    let small_cap_cert = small_cap_model.subgroup_symmetry_certificate(&swap).expect("small interval intersection should certify");
    verify_lean_if_available("small-interval-cap", &small_cap_model, &small_cap_cert, &["generators_valid", "generated_subgroup_sound"]);

    // Unstabilized constant (`Special == n1`, or asymmetric map `n1 :> 1 @@ n2 :> 2`) must fail closed.
    let unstab_tla = r#"---- MODULE UnstabConst ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2
VARIABLE x
Weight == n1 :> 1 @@ n2 :> 2
Init == x \in Node
Next == Weight[x] <= 2 /\ x' \in Node
Inv == x \in Node
====
"#;
    let unstab_model = load_model("UnstabConst", unstab_tla, cfg);
    assert!(unstab_model.subgroup_symmetry_certificate(&swap).is_none());
}

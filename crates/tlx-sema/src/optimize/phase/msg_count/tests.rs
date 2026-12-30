use tlx_front::cfg::parse_cfg;

use crate::hir::{Expr, ExprKind, OpRef, RootSymbol};
use crate::optimize::lean::projection_lean;
use crate::optimize::phase::spec::{CheckSpec, ProofCertKind, SymGroup, TemporalFairness, TemporalSpec};
use crate::optimize::phase::{
    message_count_projection_with_spec, message_count_temporal_projection_with_spec,
    symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle,
    temporal_symmetry_msg_count_projection_certificate_with_typed_groups_and_layout_with_oracle,
};
use crate::Program;

fn verify_cert(label: &str, prog: &Program, cfg: &tlx_front::cfg::Config, kind: ProofCertKind, text: &str, theorems: &[&str]) {
    let standalone = projection_lean(prog, cfg, Some("message-count-projection"), &[], None, Some((kind, text)), None, false);
    tlx_testkit::lean::verify_standalone_if_available(label, &standalone, theorems);
}

fn load(module_name: &str, src: &str, cfg_src: &str) -> (Program, tlx_front::cfg::Config) {
    let dir = tlx_testkit::TempDir::new("msg-count-unit");
    let path = dir.write(&format!("{module_name}.tla"), src);
    let mut prog = Program::load(&path, &[]).expect("load spec");
    prog.resolve_all_root();
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    (prog, cfg)
}

fn def_ref(prog: &Program, name: &str) -> Expr {
    let Some(RootSymbol::Def(id)) = prog.lookup_resolved_root(name) else { panic!("missing def {name}") };
    Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, prog.defs[id.idx()].span)
}

const CONSENSUS_SPEC: &str = r#"---- MODULE Consensus ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc, Values
VARIABLES pc, sent, rcvd
vars == <<pc, sent, rcvd>>

Init ==
    /\ pc = [p \in Proc |-> "init"]
    /\ sent = {}
    /\ rcvd = [p \in Proc |-> {}]

Send(p) ==
    /\ pc[p] = "init"
    /\ \E v \in Values :
        /\ sent' = sent \cup {[val |-> v, sndr |-> p]}
        /\ pc' = [pc EXCEPT ![p] = "sent"]
        /\ UNCHANGED rcvd

Receive(p) ==
    /\ \E msg \in sent \ rcvd[p] :
        /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {msg}]
        /\ UNCHANGED <<pc, sent>>

Decide(p) ==
    /\ pc[p] = "sent"
    /\ \E v \in Values :
        /\ Cardinality({m \in rcvd[p] : m.val = v}) >= 2
        /\ pc' = [pc EXCEPT ![p] = "done"]
        /\ UNCHANGED <<sent, rcvd>>

Next == \E p \in Proc : Send(p) \/ Receive(p) \/ Decide(p)

Inv ==
    /\ \A p \in Proc : rcvd[p] \subseteq sent
    /\ \A p \in Proc : pc[p] \in {"init", "sent", "done"}

AllDecided == \A p \in Proc : pc[p] = "done"
====
"#;

const CONSENSUS_CFG: &str = "CONSTANTS Proc = {p1, p2, p3}\nValues = {v1, v2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn standalone_safety_and_symmetry_certs_emit() {
    let (prog, cfg) = load("Consensus", CONSENSUS_SPEC, CONSENSUS_CFG);
    let init = def_ref(&prog, "Init");
    let next = def_ref(&prog, "Next");
    let inv = [def_ref(&prog, "Inv")];
    let spec = CheckSpec::invariants_only(&inv);

    let proj = message_count_projection_with_spec(&prog, &cfg, &init, &next, spec).expect("should project rcvd");
    assert_eq!(proj.certificate.kind, ProofCertKind::MessageCount);
    assert!(proj.certificate.contains("namespace TlxOptimization.GeneratedMessageCount"));
    assert!(proj.fields.iter().any(|f| f.contains("rcvd") && f.contains("sndr")));
    verify_cert("msg-count-safety", &prog, &cfg, proj.certificate.kind, &proj.certificate.lean, &["optimization_correct"]);

    let groups = [SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()]), SymGroup::model(vec!["v1".into(), "v2".into()])];
    let sym = symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &prog, &cfg, &init, &next, spec, &groups, &proj.view, None,
    )
    .expect("should compose message-count x symmetry");
    assert_eq!(sym.kind, ProofCertKind::MessageCountSymmetry);
    assert!(sym.certificate.contains("namespace TlxOptimization.GeneratedMessageCountSymmetry"));
    verify_cert("msg-count-sym", &prog, &cfg, sym.kind, &sym.certificate, &["optimization_correct", "orbit_key_equivalent"]);
}

#[test]
fn standalone_temporal_and_temporal_symmetry_certs_emit() {
    let (prog, cfg) = load("Consensus", CONSENSUS_SPEC, CONSENSUS_CFG);
    let init = def_ref(&prog, "Init");
    let next = def_ref(&prog, "Next");
    let vars = def_ref(&prog, "vars");
    let inv = [def_ref(&prog, "Inv")];
    let all_decided = [def_ref(&prog, "AllDecided")];
    let angle_next = Expr::new(crate::hir::ExprKind::AngleAction { action: next.clone(), sub: vars }, init.span);
    let fair = [TemporalFairness { strong: false, step: &angle_next, enabled_pred: None }];
    let temporal = TemporalSpec { state_atoms: &all_decided, action_atoms: &[], fairness: &fair };
    let spec = CheckSpec::invariants_only(&inv);

    let proj =
        message_count_temporal_projection_with_spec(&prog, &cfg, &init, &next, spec, temporal).expect("should project temporal rcvd");
    assert_eq!(proj.certificate.kind, ProofCertKind::MessageCountTemporal);
    assert!(proj.certificate.contains("theorem reduced_lasso_lifts"));
    verify_cert(
        "msg-count-temporal",
        &prog,
        &cfg,
        proj.certificate.kind,
        &proj.certificate.lean,
        &["optimization_correct", "temporal_optimization_correct", "reduced_lasso_lifts"],
    );

    let groups = [SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()]), SymGroup::model(vec!["v1".into(), "v2".into()])];
    let sym = temporal_symmetry_msg_count_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &prog, &cfg, &init, &next, spec, temporal, &groups, &proj.view, None,
    )
    .expect("should compose temporal message-count x symmetry");
    assert_eq!(sym.kind, ProofCertKind::MessageCountTemporalSymmetry);
    assert!(sym.certificate.contains("namespace TlxOptimization.GeneratedMessageCountTemporalSymmetry"));
    assert!(sym.certificate.contains("theorem quotient_lasso_lifts"));
    verify_cert(
        "msg-count-temporal-sym",
        &prog,
        &cfg,
        sym.kind,
        &sym.certificate,
        &["optimization_correct", "temporal_optimization_correct", "quotient_lasso_lifts"],
    );
}

#[test]
fn refuses_sender_filtered_receive_invariant_and_shrinking_pool() {
    // 1. Receive filtering `msg.sndr /= p` breaks sender anonymity.
    let bad_receive = CONSENSUS_SPEC.replace(r"/\ \E msg \in sent \ rcvd[p] :", r"/\ \E msg \in sent \ rcvd[p] : msg.sndr /= p /\");
    let (prog, cfg) = load("Consensus", &bad_receive, CONSENSUS_CFG);
    let (init, next, inv) = (def_ref(&prog, "Init"), def_ref(&prog, "Next"), [def_ref(&prog, "Inv")]);
    assert!(
        message_count_projection_with_spec(&prog, &cfg, &init, &next, CheckSpec::invariants_only(&inv)).is_none(),
        "must refuse sender-filtered Receive"
    );

    // 2. Invariant inspecting `m.sndr` inside `rcvd[p]`.
    let bad_inv = CONSENSUS_SPEC
        .replace(r#"/\ \A p \in Proc : pc[p] \in {"init", "sent", "done"}"#, r#"/\ \A p \in Proc : \A m \in rcvd[p] : m.sndr = p"#);
    let (prog, cfg) = load("Consensus", &bad_inv, CONSENSUS_CFG);
    let (init, next, inv) = (def_ref(&prog, "Init"), def_ref(&prog, "Next"), [def_ref(&prog, "Inv")]);
    assert!(
        message_count_projection_with_spec(&prog, &cfg, &init, &next, CheckSpec::invariants_only(&inv)).is_none(),
        "must refuse invariant inspecting hidden sndr field"
    );

    // 3. Global pool shrinking via `sent' = sent \ {m}`.
    let bad_pool = CONSENSUS_SPEC.replace(
        r"Next == \E p \in Proc : Send(p) \/ Receive(p) \/ Decide(p)",
        "Drop == \\E m \\in sent : sent' = sent \\ {m} /\\ UNCHANGED <<pc, rcvd>>\nNext == Drop \\/ (\\E p \\in Proc : Send(p) \\/ Receive(p) \\/ Decide(p))",
    );
    let (prog, cfg) = load("Consensus", &bad_pool, CONSENSUS_CFG);
    let (init, next, inv) = (def_ref(&prog, "Init"), def_ref(&prog, "Next"), [def_ref(&prog, "Inv")]);
    assert!(
        message_count_projection_with_spec(&prog, &cfg, &init, &next, CheckSpec::invariants_only(&inv)).is_none(),
        "must refuse shrinking global pool"
    );
}

#[test]
fn syntactic_perturbations_tuple_two_tags_zero_based_and_scalar_buffer() {
    // 1. Tuple `<<kind, val, sndr>>` with 2 observed tags, 0..2 indices, `msg \in sent /\ ~(msg \in rcvd[p])`,
    //    and an `Int` scalarset group on `0..2`.
    let tuple_spec = r#"---- MODULE TupleTwoTags ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc, Values
VARIABLES pc, sent, rcvd

Init ==
    /\ pc = [p \in Proc |-> "init"]
    /\ sent = {}
    /\ rcvd = [p \in Proc |-> {}]

Send(p) ==
    /\ pc[p] = "init"
    /\ \E k \in {"A", "B"} :
       \E v \in Values :
        /\ sent' = sent \cup {<<k, v, p>>}
        /\ pc' = [pc EXCEPT ![p] = "sent"]
        /\ UNCHANGED rcvd

Receive(p) ==
    /\ \E msg \in sent :
        /\ ~(msg \in rcvd[p])
        /\ rcvd' = [rcvd EXCEPT ![p] = @ \cup {msg}]
        /\ UNCHANGED <<pc, sent>>

Decide(p) ==
    /\ pc[p] = "sent"
    /\ \E v \in Values :
        /\ Cardinality({m \in rcvd[p] : m[1] = "A" /\ m[2] = v}) >= 2
        /\ pc' = [pc EXCEPT ![p] = "done"]
        /\ UNCHANGED <<sent, rcvd>>

Next == \E p \in Proc : Send(p) \/ Receive(p) \/ Decide(p)
Inv == (\A p \in Proc : rcvd[p] \subseteq sent) /\ (\A p \in Proc : pc[p] \in {"init", "sent", "done"})
====
"#;
    let tuple_cfg = "CONSTANTS Proc = {0, 1, 2}\nValues = {v1, v2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (prog, cfg) = load("TupleTwoTags", tuple_spec, tuple_cfg);
    let (init, next, inv) = (def_ref(&prog, "Init"), def_ref(&prog, "Next"), [def_ref(&prog, "Inv")]);
    let spec = CheckSpec::invariants_only(&inv);
    let proj = message_count_projection_with_spec(&prog, &cfg, &init, &next, spec).expect("should project tuple 2-tag rcvd");
    assert_eq!(proj.certificate.kind, ProofCertKind::MessageCount);
    assert!(proj.fields.iter().any(|f| f.contains("rcvd") && f.contains("[3]")));

    let groups = [SymGroup::int(vec![0, 1, 2]), SymGroup::model(vec!["v1".into(), "v2".into()])];
    let sym = symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &prog, &cfg, &init, &next, spec, &groups, &proj.view, None,
    )
    .expect("should compose tuple 2-tag message-count x Int+Model symmetry");
    assert_eq!(sym.kind, ProofCertKind::MessageCountSymmetry);
    assert!(sym.certificate.contains("theorem sorts_valid"));
    verify_cert(
        "msg-count-tuple-int-sym",
        &prog,
        &cfg,
        sym.kind,
        &sym.certificate,
        &["sorts_valid", "optimization_correct", "orbit_key_equivalent"],
    );

    // 2. Scalar (unindexed) `SUBSET Elem` buffer.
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
    let scalar_cfg = "CONSTANTS Senders = {s1, s2, s3}\nValues = {v1, v2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (sprog, scfg) = load("ScalarBuf", scalar_spec, scalar_cfg);
    let (sinit, snext, sinv) = (def_ref(&sprog, "Init"), def_ref(&sprog, "Next"), [def_ref(&sprog, "Inv")]);
    let sproj = message_count_projection_with_spec(&sprog, &scfg, &sinit, &snext, CheckSpec::invariants_only(&sinv))
        .expect("should project scalar inbox");
    assert_eq!(sproj.certificate.kind, ProofCertKind::MessageCount);
    verify_cert("msg-count-scalar", &sprog, &scfg, sproj.certificate.kind, &sproj.certificate.lean, &["optimization_correct"]);
}

#[test]
fn rejects_binder_dependent_point_update_and_accepts_independent_index_control() {
    let routes_spec = r#"---- MODULE Routes ----
EXTENDS Naturals, FiniteSets
CONSTANTS Proc, Values
VARIABLES sent, rcvd, route

Init ==
    /\ sent = {[val |-> v, sndr |-> p] : v \in Values, p \in Proc}
    /\ rcvd = [p \in Proc |-> {}]
    /\ route = [p \in Proc |-> p]

MultiDeliver ==
    \E m \in sent :
        /\ rcvd' = [j \in DOMAIN rcvd |-> IF j = route[j] THEN rcvd[route[j]] \cup {m} ELSE rcvd[j]]
        /\ UNCHANGED <<sent, route>>

Next == MultiDeliver
Inv == \A p \in Proc : rcvd[p] \subseteq sent
====
"#;
    let cfg = "CONSTANTS Proc = {p1, p2}\nValues = {v1, v2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (prog, cfg_parsed) = load("Routes", routes_spec, cfg);
    let (init, next, inv) = (def_ref(&prog, "Init"), def_ref(&prog, "Next"), [def_ref(&prog, "Inv")]);
    assert!(
        message_count_projection_with_spec(&prog, &cfg_parsed, &init, &next, CheckSpec::invariants_only(&inv)).is_none(),
        "must refuse binder-dependent index `j = route[j]` in FnConstruct point update"
    );

    // Positive control: independent index `p` with binder `j` referenced in `then` (`rcvd[j] \cup {m}`).
    let indep_spec = CONSENSUS_SPEC.replace(
        r"rcvd' = [rcvd EXCEPT ![p] = @ \cup {msg}]",
        r"rcvd' = [j \in DOMAIN rcvd |-> IF j = p THEN rcvd[j] \cup {msg} ELSE rcvd[j]]",
    );
    let (iprog, icfg) = load("Consensus", &indep_spec, CONSENSUS_CFG);
    let (iinit, inext, iinv) = (def_ref(&iprog, "Init"), def_ref(&iprog, "Next"), [def_ref(&iprog, "Inv")]);
    let proj = message_count_projection_with_spec(&iprog, &icfg, &iinit, &inext, CheckSpec::invariants_only(&iinv))
        .expect("independent-index FnConstruct point update should project");
    assert_eq!(proj.certificate.kind, ProofCertKind::MessageCount);
}

#[test]
fn rejects_state_dependent_enabled_const_pool() {
    let pool_spec = r#"---- MODULE Pool ----
EXTENDS Naturals, FiniteSets
CONSTANTS Senders
VARIABLES rcvd

AllMsgs == {[val |-> 1, sndr |-> s] : s \in Senders}
HasB == [val |-> 1, sndr |-> "s2"] \in rcvd
DynPool == IF ENABLED(HasB /\ UNCHANGED rcvd) THEN AllMsgs ELSE {[val |-> 1, sndr |-> "s1"]}

Init == rcvd = {}
Next ==
    \/ (\E m \in AllMsgs : rcvd = {} /\ rcvd' = rcvd \cup {m})
    \/ (\E m \in DynPool : rcvd /= {} /\ rcvd' = rcvd \cup {m})
Inv == Cardinality(rcvd) < 2
====
"#;
    let cfg = "CONSTANT Senders = {\"s1\", \"s2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (prog, cfg_parsed) = load("Pool", pool_spec, cfg);
    let (init, next, inv) = (def_ref(&prog, "Init"), def_ref(&prog, "Next"), [def_ref(&prog, "Inv")]);
    assert!(
        message_count_projection_with_spec(&prog, &cfg_parsed, &init, &next, CheckSpec::invariants_only(&inv)).is_none(),
        "must refuse ENABLED-dependent dynamic pool expression"
    );
}

#[test]
fn composed_temporal_preserves_computed_fairness_subscript_and_nested_unchanged() {
    // 1. Computed fairness subscript `WF_<<Cardinality(rcvd[p1])>>(Next)` with fixed `p1` (symmetry on `Values`).
    let fair_spec = CONSENSUS_SPEC.replace(
        "AllDecided == \\A p \\in Proc : pc[p] = \"done\"",
        "AllDecided == \\A p \\in Proc : pc[p] = \"done\"\nCardSub == <<Cardinality(rcvd[p1])>>",
    );
    let fair_cfg = "CONSTANTS Proc = {p1, p2, p3}\np1 = p1\nValues = {v1, v2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (prog, cfg) = load("Consensus", &fair_spec.replace("CONSTANTS Proc, Values", "CONSTANTS Proc, p1, Values"), fair_cfg);
    let init = def_ref(&prog, "Init");
    let next = def_ref(&prog, "Next");
    let sub = def_ref(&prog, "CardSub");
    let inv = [def_ref(&prog, "Inv")];
    let all_decided = [def_ref(&prog, "AllDecided")];
    let angle_next = Expr::new(crate::hir::ExprKind::AngleAction { action: next.clone(), sub }, init.span);
    let action_atoms = [angle_next.clone()];
    let fair = [TemporalFairness { strong: false, step: &angle_next, enabled_pred: None }];
    let temporal = TemporalSpec { state_atoms: &all_decided, action_atoms: &action_atoms, fairness: &fair };
    let spec = CheckSpec::invariants_only(&inv);

    let proj = message_count_temporal_projection_with_spec(&prog, &cfg, &init, &next, spec, temporal)
        .expect("should project computed fairness subscript");
    let groups = [SymGroup::model(vec!["v1".into(), "v2".into()])];
    let sym = temporal_symmetry_msg_count_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &prog, &cfg, &init, &next, spec, temporal, &groups, &proj.view, None,
    )
    .expect("should compose temporal symmetry with computed fairness subscript");
    assert!(
        sym.certificate.contains("def fairSubMentionsBuf (k : Fin FairCount) : Bool :=\n  match k.val with\n  | 0 => false"),
        "computed Cardinality subscript must have fairSubMentionsBuf = false"
    );
    assert!(
        !sym.certificate
            .contains("def fairSubForm (k : Fin FairCount) : Form GroupCount VarId :=\n  match k.val with\n  | 0 => Form.truth false"),
        "computed Cardinality subscript must NOT collapse fairSubForm to Form.truth false:\n{}",
        sym.certificate.lines().filter(|l| l.contains("fairSubForm") || l.contains("actionAtomForm")).collect::<Vec<_>>().join("\n")
    );
    assert!(
        sym.certificate.contains("(ActionAtomSpec.angle FairActionSpec.wholeNext false "),
        "actionAtomForm must keep subMentionsBuf = false for computed Cardinality subscript"
    );
    verify_cert(
        "msg-count-computed-fair-sub",
        &prog,
        &cfg,
        sym.kind,
        &sym.certificate,
        &["optimization_correct", "temporal_optimization_correct", "quotient_lasso_lifts"],
    );

    // 2. Nested `UNCHANGED <<<<sent, rcvd>>>>` must emit the exact same `stepForm` as flat `UNCHANGED <<sent, rcvd>>`.
    let nested_spec = CONSENSUS_SPEC.replace("UNCHANGED <<sent, rcvd>>", "UNCHANGED <<<<sent, rcvd>>>>");
    let (fprog, fcfg) = load("Consensus", CONSENSUS_SPEC, CONSENSUS_CFG);
    let (nprog, ncfg) = load("Consensus", &nested_spec, CONSENSUS_CFG);
    let groups_both = [SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()]), SymGroup::model(vec!["v1".into(), "v2".into()])];
    let flat_proj = message_count_projection_with_spec(
        &fprog,
        &fcfg,
        &def_ref(&fprog, "Init"),
        &def_ref(&fprog, "Next"),
        CheckSpec::invariants_only(&[def_ref(&fprog, "Inv")]),
    )
    .unwrap();
    let flat_sym = symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &fprog,
        &fcfg,
        &def_ref(&fprog, "Init"),
        &def_ref(&fprog, "Next"),
        CheckSpec::invariants_only(&[def_ref(&fprog, "Inv")]),
        &groups_both,
        &flat_proj.view,
        None,
    )
    .unwrap();
    let nested_proj = message_count_projection_with_spec(
        &nprog,
        &ncfg,
        &def_ref(&nprog, "Init"),
        &def_ref(&nprog, "Next"),
        CheckSpec::invariants_only(&[def_ref(&nprog, "Inv")]),
    )
    .unwrap();
    let nested_sym = symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
        &nprog,
        &ncfg,
        &def_ref(&nprog, "Init"),
        &def_ref(&nprog, "Next"),
        CheckSpec::invariants_only(&[def_ref(&nprog, "Inv")]),
        &groups_both,
        &nested_proj.view,
        None,
    )
    .unwrap();
    let extract_step_form = |cert: &str| -> String {
        cert.lines()
            .skip_while(|l| !l.starts_with("def stepForm "))
            .take_while(|l| !l.starts_with("def obsForm "))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert_eq!(
        extract_step_form(&nested_sym.certificate),
        extract_step_form(&flat_sym.certificate),
        "nested UNCHANGED <<<<sent, rcvd>>>> must preserve retained sent' = sent identically to flat UNCHANGED <<sent, rcvd>>"
    );
}

#[test]
fn rejects_nested_cartesian_product_and_accepts_flat_ternary_product() {
    let nested_pair_spec = r#"---- MODULE Pair ----
EXTENDS Naturals, FiniteSets
VARIABLES rcvd
Pool == ({1, 2} \X {1, 2}) \X {0}
Init == rcvd = {}
Next == \E m \in Pool \ rcvd : rcvd' = rcvd \cup {m}
Inv == Cardinality({m \in rcvd : m[2] = 0}) < 2
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (nprog, ncfg) = load("Pair", nested_pair_spec, cfg);
    assert!(
        message_count_projection_with_spec(
            &nprog,
            &ncfg,
            &def_ref(&nprog, "Init"),
            &def_ref(&nprog, "Next"),
            CheckSpec::invariants_only(&[def_ref(&nprog, "Inv")]),
        )
        .is_none(),
        "nested Cartesian product `({{1, 2}} \\X {{1, 2}}) \\X {{0}}` must be refused (non-atomic tuple slot)"
    );

    // Positive flat n-ary product control: `{1, 2} \X {1, 2} \X {0}` has 3 atomic slots.
    let flat_spec = r#"---- MODULE FlatTriple ----
EXTENDS Naturals, FiniteSets
VARIABLES rcvd
Pool == {1, 2} \X {1, 2} \X {0}
Init == rcvd = {}
Next == \E m \in Pool \ rcvd : rcvd' = rcvd \cup {m}
Inv == Cardinality({m \in rcvd : m[3] = 0}) <= 4
====
"#;
    let (fprog, fcfg) = load("FlatTriple", flat_spec, cfg);
    let proj = message_count_projection_with_spec(
        &fprog,
        &fcfg,
        &def_ref(&fprog, "Init"),
        &def_ref(&fprog, "Next"),
        CheckSpec::invariants_only(&[def_ref(&fprog, "Inv")]),
    )
    .expect("flat ternary Cartesian product `{1, 2} \\X {1, 2} \\X {0}` must certify");
    verify_cert("msg-count-flat-triple", &fprog, &fcfg, proj.certificate.kind, &proj.certificate.lean, &["optimization_correct"]);
}

#[test]
fn rejects_out_of_domain_indexed_updates_and_accepts_guarded_control() {
    let sentinel_fn_spec = r#"---- MODULE Sentinel ----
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
    let sentinel_except_spec =
        sentinel_fn_spec.replace("rcvd' = [j \\in Proc |-> IF j = i THEN {} ELSE rcvd[j]]", "rcvd' = [rcvd EXCEPT ![i] = {}]");
    let cfg = "CONSTANT Proc = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

    for (label, src) in [("FnConstruct", sentinel_fn_spec), ("EXCEPT", sentinel_except_spec.as_str())] {
        let (prog, c) = load("Sentinel", src, cfg);
        assert!(
            message_count_projection_with_spec(
                &prog,
                &c,
                &def_ref(&prog, "Init"),
                &def_ref(&prog, "Next"),
                CheckSpec::invariants_only(&[def_ref(&prog, "TypeOK")]),
            )
            .is_none(),
            "out-of-domain indexed {label} update (`i \\in 0..2` vs `Proc = {{1, 2}}`) must be refused"
        );
    }

    // Positive control: adding explicit `i \in Proc` (or `i \in DOMAIN rcvd`) proves target membership.
    for (label, guard, body) in [
        ("FnConstruct + i \\in Proc", "i \\in Proc", "[j \\in Proc |-> IF j = i THEN {} ELSE rcvd[j]]"),
        ("EXCEPT + i \\in DOMAIN rcvd", "i \\in DOMAIN rcvd", "[rcvd EXCEPT ![i] = {}]"),
    ] {
        let guarded_spec = sentinel_fn_spec
            .replace("/\\ last' = i", &format!("/\\ {guard}\n        /\\ last' = i"))
            .replace("[j \\in Proc |-> IF j = i THEN {} ELSE rcvd[j]]", body);
        let (prog, c) = load("Sentinel", &guarded_spec, cfg);
        let proj = message_count_projection_with_spec(
            &prog,
            &c,
            &def_ref(&prog, "Init"),
            &def_ref(&prog, "Next"),
            CheckSpec::invariants_only(&[def_ref(&prog, "TypeOK")]),
        )
        .unwrap_or_else(|| panic!("guarded in-domain indexed update ({label}) must certify"));
        verify_cert(
            &format!("msg-count-guarded-{}", label.len()),
            &prog,
            &c,
            proj.certificate.kind,
            &proj.certificate.lean,
            &["optimization_correct"],
        );
    }
}

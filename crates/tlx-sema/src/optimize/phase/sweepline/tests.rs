//! Unit tests for sweep-line progress synthesis, symmetry invariance,
//! projection filtering, syntactic perturbation invariance, and negative refusals.

use super::*;
use crate::hir::{ExprKind, OpRef, RootSymbol};
use crate::optimize::SymGroup;
use tlx_front::cfg::parse_cfg;

fn synth(name: &str, spec: &str, cfg_src: &str, sym: &SweepLineSymContext, filter: &SweepLineFilter) -> Option<SweepLinePlan> {
    let dir = tlx_testkit::TempDir::new(name);
    let path = dir.write(&format!("{name}.tla"), spec);
    let mut program = Program::load(&path, &[]).expect("load spec");
    program.resolve_all_root();
    let cfg = parse_cfg(cfg_src).expect("parse cfg");
    let mut resolve = |op: &str| {
        let Some(RootSymbol::Def(id)) = program.lookup_root(op) else {
            panic!("missing operator {op}");
        };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, program.defs[id.idx()].span)
    };
    let init = resolve("Init");
    let next = resolve("Next");
    let invs: Vec<Expr> = cfg.invariants.iter().map(|i| resolve(i)).collect();
    let constraints: Vec<Expr> = cfg.constraints.iter().map(|c| resolve(c)).collect();
    let check = CheckSpec { invariants: &invs, init_props: &[], constraints: &constraints, action_constraints: &[], action_props: &[] };
    synthesize_progress_plan(&program, &cfg, &init, &next, &[], check, sym, filter, None)
}

#[test]
fn synthesizes_scalar_record_map_set_and_func_dom_terms() {
    let spec = r#"---- MODULE AllShapes ----
EXTENDS Naturals, FiniteSets, Bags
CONSTANTS Nodes
VARIABLES clk, rec, grid, durable, msgs, bag

Init ==
  /\ clk = 0
  /\ rec = [epoch |-> 0, mode |-> "a"]
  /\ grid = [i \in Nodes |-> [j \in Nodes |-> 0]]
  /\ durable = [i \in Nodes |-> [term |-> 0, flag |-> FALSE]]
  /\ msgs = {}
  /\ bag = EmptyBag

Step ==
  \E i, j \in Nodes :
    /\ clk' = clk + 1
    /\ rec' = [rec EXCEPT !.epoch = @ + 1, !.mode = "b"]
    /\ grid' = [grid EXCEPT ![i][j] = @ + 1]
    /\ durable' = [durable EXCEPT ![i].term = @ + 1]
    /\ msgs' = msgs \cup {i}
    /\ bag' = bag (+) SetToBag({i})

Next == Step
Inv == clk >= 0
====
"#;
    let cfg = "CONSTANTS Nodes = {n1, n2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let plan = synth("AllShapes", spec, cfg, &SweepLineSymContext::default(), &SweepLineFilter::default())
        .expect("should synthesize all progress shapes");
    assert_eq!(plan.cert_kind, ProofCertKind::SweepLine);
    assert!(plan.progress.terms.contains(&ProgressTerm::ScalarVar { var: VarId(0) }), "{:?}", plan.progress.terms);
    assert!(
        plan.progress.terms.contains(&ProgressTerm::RecordField { var: VarId(1), field: Arc::from("epoch") }),
        "{:?}",
        plan.progress.terms
    );
    assert!(plan.progress.terms.contains(&ProgressTerm::MapSum { var: VarId(2), depth: 2 }), "{:?}", plan.progress.terms);
    assert!(
        plan.progress.terms.contains(&ProgressTerm::MapRecordFieldSum { var: VarId(3), field: Arc::from("term"), depth: 1 }),
        "{:?}",
        plan.progress.terms
    );
    assert!(plan.progress.terms.contains(&ProgressTerm::SetCard { var: VarId(4), map_depth: 0 }), "{:?}", plan.progress.terms);
    assert!(plan.progress.terms.contains(&ProgressTerm::FuncDomCard { var: VarId(5) }), "{:?}", plan.progress.terms);
    assert!(plan.certificate.contains("namespace TlxOptimization.GeneratedSweepLine"));
    assert!(!plan.certificate.contains("sorry"));
}

#[test]
fn guarded_monotone_and_if_max_clock_synthesizes() {
    let spec = r#"---- MODULE LamportClock ----
EXTENDS Naturals
CONSTANTS Nodes
VARIABLES clk, msgs

Init ==
  /\ clk = [i \in Nodes |-> 0]
  /\ msgs = {}

Send(i) ==
  /\ clk[i] < 3
  /\ clk' = [clk EXCEPT ![i] = @ + 1]
  /\ msgs' = msgs \cup {clk[i] + 1}

Recv(i) ==
  /\ \E m \in msgs :
       clk' = [clk EXCEPT ![i] = IF m > clk[i] THEN m ELSE clk[i]]
  /\ UNCHANGED msgs

Next == \E i \in Nodes : Send(i) \/ Recv(i)
Inv == \A i \in Nodes : clk[i] >= 0
====
"#;
    let cfg = "CONSTANTS Nodes = {n1, n2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let plan = synth("LamportClock", spec, cfg, &SweepLineSymContext::default(), &SweepLineFilter::default())
        .expect("Lamport clock IF-max and set union must synthesize");
    assert!(plan.progress.terms.contains(&ProgressTerm::MapSum { var: VarId(0), depth: 1 }), "{:?}", plan.progress.terms);
    assert!(plan.progress.terms.contains(&ProgressTerm::SetCard { var: VarId(1), map_depth: 0 }), "{:?}", plan.progress.terms);
    assert!(plan.certificate.contains(".guardedGe"), "expected GuardedGe op in cert");
}

#[test]
fn syntactic_perturbations_produce_identical_progress_terms() {
    let base_a = r#"---- MODULE PerturbA ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = {}
Next ==
  /\ x < 3
  /\ x' = x + 1
  /\ s' = s \cup {x}
Inv == x \in 0..3
====
"#;
    let base_b = r#"---- MODULE PerturbB ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 1 /\ s = {}
Next ==
  /\ x < 4
  /\ x' = 1 + x
  /\ s' = {x} \cup s
Inv == x \in 1..4
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let a = synth("PerturbA", base_a, cfg, &SweepLineSymContext::default(), &SweepLineFilter::default()).expect("PerturbA");
    let b = synth("PerturbB", base_b, cfg, &SweepLineSymContext::default(), &SweepLineFilter::default()).expect("PerturbB");
    assert_eq!(a.progress.terms, b.progress.terms);
    assert_eq!(a.progress.descriptions, b.progress.descriptions);
}

#[test]
fn excludes_decrementing_constant_and_negative_init_variables() {
    let spec = r#"---- MODULE Refusals ----
EXTENDS Integers
VARIABLES dec, steady, neg

Init == dec = 2 /\ steady = 0 /\ neg = -1

Next ==
  \/ (dec > 0 /\ dec' = dec - 1 /\ UNCHANGED <<steady, neg>>)
  \/ (neg < 5 /\ neg' = neg + 1 /\ UNCHANGED <<dec, steady>>)

Inv == steady = 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let plan = synth("Refusals", spec, cfg, &SweepLineSymContext::default(), &SweepLineFilter::default());
    assert!(plan.is_none(), "decrementing, constant, and negative-init variables must all be excluded");
}

#[test]
fn asymmetric_map_key_accepted_without_symmetry_and_refused_with_symmetry() {
    let spec = r#"---- MODULE AsymKey ----
EXTENDS Naturals
CONSTANTS Nodes, n1, n2
VARIABLES term

Init == term = [i \in Nodes |-> 0]

Step ==
  \/ (term[n1] < 2 /\ term' = [term EXCEPT ![n1] = @ + 1])
  \/ (term[n2] > 0 /\ term' = [term EXCEPT ![n2] = @ - 1])
  \/ (term[n2] < 2 /\ term' = [term EXCEPT ![n2] = @ + 1])

Next == Step
Inv == \A i \in Nodes : term[i] >= 0
====
"#;
    let cfg = "CONSTANTS Nodes = {n1, n2}\n  n1 = n1\n  n2 = n2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let no_sym = synth("AsymKey", spec, cfg, &SweepLineSymContext::default(), &SweepLineFilter::default())
        .expect("single monotone key term[n1] must be accepted without symmetry");
    assert!(matches!(no_sym.progress.terms.as_slice(), [ProgressTerm::MapKey { var: VarId(0), .. }]), "{:?}", no_sym.progress.terms);

    let sym = SweepLineSymContext { groups: vec![SymGroup::model(vec!["n1".into(), "n2".into()])], ..SweepLineSymContext::default() };
    let with_sym = synth("AsymKey", spec, cfg, &sym, &SweepLineFilter::default());
    assert!(with_sym.is_none(), "asymmetric single-key term[n1] must be refused under Permutations(Nodes)");
}

#[test]
fn view_filter_restricts_terms_to_retained_variables_and_fields() {
    let spec = r#"---- MODULE ViewFiltered ----
EXTENDS Naturals
CONSTANTS Nodes
VARIABLES hidden, visible, recmap

Init ==
  /\ hidden = 0
  /\ visible = 0
  /\ recmap = [i \in Nodes |-> [term |-> 0, dead |-> 0]]

Next ==
  \E i \in Nodes :
    /\ hidden < 2
    /\ hidden' = hidden + 1
    /\ visible' = visible + 1
    /\ recmap' = [recmap EXCEPT ![i].term = @ + 1, ![i].dead = @ + 1]

Inv == visible >= 0
====
"#;
    let cfg = "CONSTANTS Nodes = {n1, n2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mut filter = SweepLineFilter {
        allowed_vars: Some([VarId(1)].into_iter().collect()),
        allowed_map_fields: [((VarId(2), Arc::from("term"), 1), vec![vec![MapDomainGuard::FullDomain]])].into_iter().collect(),
        ..SweepLineFilter::default()
    };
    let plan = synth("ViewFiltered", spec, cfg, &SweepLineSymContext::default(), &filter).expect("retained terms");
    assert_eq!(
        plan.progress.terms,
        vec![
            ProgressTerm::ScalarVar { var: VarId(1) },
            ProgressTerm::MapRecordFieldSum { var: VarId(2), field: Arc::from("term"), depth: 1 },
        ]
    );

    filter.allowed_vars = Some(BTreeSet::new());
    filter.allowed_map_fields.clear();
    assert!(synth("ViewFiltered", spec, cfg, &SweepLineSymContext::default(), &filter).is_none());

    // Exercise `SweepLineFilter::from_view` across scalar records (`Record` & `Except`),
    // 1D/2D `FnConstruct` map-of-records views, and subset-domain refusal.
    let view_spec = r#"---- MODULE ViewFactor ----
EXTENDS Naturals
CONSTANTS Nodes
VARIABLES rec, m1, m2

Init ==
  /\ rec = [epoch |-> 0, dead |-> 0]
  /\ m1 = [i \in Nodes |-> [term |-> 0, dead |-> 0]]
  /\ m2 = [i \in Nodes |-> [j \in Nodes |-> [cnt |-> 0, dead |-> 0]]]

Next ==
  \E i, j \in Nodes :
    /\ rec.epoch < 2
    /\ rec' = [rec EXCEPT !.epoch = @ + 1, !.dead = @ + 1]
    /\ m1' = [m1 EXCEPT ![i].term = @ + 1, ![i].dead = @ + 1]
    /\ m2' = [m2 EXCEPT ![i][j].cnt = @ + 1, ![i][j].dead = @ + 1]

ViewRecord ==
  <<[epoch |-> rec.epoch],
    [i \in Nodes |-> [term |-> m1[i].term]],
    [i \in Nodes |-> [j \in Nodes |-> [cnt |-> m2[i][j].cnt]]]>>

ViewExcept ==
  <<[rec EXCEPT !.dead = 0],
    [i \in DOMAIN m1 |-> [m1[i] EXCEPT !.dead = 0]],
    [i \in DOMAIN m2 |-> [j \in DOMAIN m2[i] |-> [m2[i][j] EXCEPT !.dead = 0]]]>>

ViewSubset ==
  [i \in {"n1"} |-> [term |-> m1[i].term]]

Inv == rec.epoch >= 0
====
"#;
    let view_cfg = "CONSTANTS Nodes = {\"n1\", \"n2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let dir = tlx_testkit::TempDir::new("ViewFactor");
    let path = dir.write("ViewFactor.tla", view_spec);
    let mut program = Program::load(&path, &[]).expect("load ViewFactor");
    program.resolve_all_root();
    let cfg_parsed = parse_cfg(view_cfg).expect("parse cfg");
    let def_body = |op: &str| {
        let Some(RootSymbol::Def(id)) = program.lookup_resolved_root(op) else { panic!("missing {op}") };
        match &program.defs[id.idx()].kind {
            crate::hir::DefKind::Op(body) => body.clone(),
            _ => panic!("expected op {op}"),
        }
    };
    let resolve_call = |op: &str| {
        let Some(RootSymbol::Def(id)) = program.lookup_resolved_root(op) else { panic!("missing {op}") };
        Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, program.defs[id.idx()].span)
    };
    let init = resolve_call("Init");
    let next = resolve_call("Next");
    let invs = vec![resolve_call("Inv")];
    let check = CheckSpec { invariants: &invs, init_props: &[], constraints: &[], action_constraints: &[], action_props: &[] };
    let expected = vec![
        ProgressTerm::RecordField { var: VarId(0), field: Arc::from("epoch") },
        ProgressTerm::MapRecordFieldSum { var: VarId(1), field: Arc::from("term"), depth: 1 },
        ProgressTerm::MapRecordFieldSum { var: VarId(2), field: Arc::from("cnt"), depth: 2 },
    ];
    for view_name in ["ViewRecord", "ViewExcept"] {
        let vf = SweepLineFilter::from_view(Some(&def_body(view_name)), false);
        let p = synthesize_progress_plan(&program, &cfg_parsed, &init, &next, &[], check, &SweepLineSymContext::default(), &vf, None)
            .unwrap_or_else(|| panic!("{view_name} must synthesize retained fields"));
        assert_eq!(p.progress.terms, expected, "{view_name}");
    }
    let subset_vf = SweepLineFilter::from_view(Some(&def_body("ViewSubset")), false);
    assert!(
        synthesize_progress_plan(&program, &cfg_parsed, &init, &next, &[], check, &SweepLineSymContext::default(), &subset_vf, None)
            .is_none(),
        "subset-domain FnConstruct VIEW must refuse MapRecordFieldSum"
    );
}

#[test]
fn residual_state_accounts_for_unselected_set_nat_and_func_range_slots() {
    // `Pending`: `epoch` is selected (`NCount = 1`), `pending` shrinks so it is unselected
    // and MUST be accounted for in `DCount = 1` so equal-progress states remain distinct.
    let pending_spec = r#"---- MODULE Pending ----
EXTENDS Naturals
VARIABLES epoch, pending
Init == epoch = 0 /\ pending = {1}
Step ==
  \/ (epoch < 2 /\ epoch' = epoch + 1 /\ pending' = pending)
  \/ (epoch = 2 /\ pending = {1} /\ epoch' = epoch /\ pending' = {})
Next == Step
Inv == epoch = 2 => pending /= {}
====
"#;
    let pending_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let plan = synth("Pending", pending_spec, pending_cfg, &SweepLineSymContext::default(), &SweepLineFilter::default())
        .expect("Pending must synthesize epoch");
    assert!(plan.certificate.contains("abbrev NCount : Nat := 1\n"), "{}", plan.certificate);
    assert!(plan.certificate.contains("abbrev SCount : Nat := 0\n"), "{}", plan.certificate);
    assert!(plan.certificate.contains("abbrev FCount : Nat := 0\n"), "{}", plan.certificate);
    assert!(plan.certificate.contains("abbrev DCount : Nat := 1\n"), "{}", plan.certificate);

    // `MonotoneConsensus`: 2 unselected `volatileTerm` Nat slots must yield `DCount = 2`.
    let consensus_spec = include_str!("../../../../../../proofs/sweepline/MonotoneConsensus.tla");
    let consensus_cfg = include_str!("../../../../../../proofs/sweepline/MonotoneConsensus.cfg");
    let consensus = synth("MonotoneConsensus", consensus_spec, consensus_cfg, &SweepLineSymContext::default(), &SweepLineFilter::default())
        .expect("MonotoneConsensus");
    assert!(consensus.certificate.contains("abbrev DCount : Nat := 2\n"), "{}", consensus.certificate);

    // `MonotoneBag`: `ledger` (`FuncDomCard`) projects to its domain in `doms`, so its
    // range multiplicities must still be retained in `DCount = 1`.
    let bag_spec = include_str!("../../../../../../proofs/sweepline/MonotoneBag.tla");
    let bag_cfg = include_str!("../../../../../../proofs/sweepline/MonotoneBag.cfg");
    let bag = synth("MonotoneBag", bag_spec, bag_cfg, &SweepLineSymContext::default(), &SweepLineFilter::default()).expect("MonotoneBag");
    assert!(bag.certificate.contains("abbrev FCount : Nat := 1\n"), "{}", bag.certificate);
    assert!(bag.certificate.contains("abbrev DCount : Nat := 1\n"), "{}", bag.certificate);
}

#[test]
fn refuses_transitive_tlcget_level_constraint_and_allows_pure_tlc_extension() {
    let level_spec = r#"---- MODULE LevelOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next ==
  \/ (x = 0 /\ x' = x + 1)
  \/ (x = 0 /\ x' = x + 4)
  \/ (x \in {1, 2, 4, 5, 6} /\ x' = x + 1)
  \/ (x = 3 /\ x' = x + 2)
Helper == TLCGet("level") <= 5
Bound == Helper
Inv == x < 7
====
"#;
    let unbounded_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert!(
        synth("LevelOrder", level_spec, unbounded_cfg, &SweepLineSymContext::default(), &SweepLineFilter::default()).is_some(),
        "without TLCGet(\"level\") constraint, additive LevelOrder must synthesize x"
    );
    let level_cfg = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Inv\n";
    assert!(
        synth("LevelOrder", level_spec, level_cfg, &SweepLineSymContext::default(), &SweepLineFilter::default()).is_none(),
        "transitive TLCGet(\"level\") inside CONSTRAINT must refuse sweep-line"
    );

    // `TLCGet("level")` hidden inside a `LET` definition in a CONSTRAINT or INVARIANT
    // must also be caught by the shared iterative transitive purity walker.
    let let_level_spec = r#"---- MODULE LetLevelOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
LetBound == LET L == TLCGet("level") IN L <= 3
LetInv == LET Ok == TLCGet("level") < 10 IN x < 5 /\ Ok
PureInv == x < 5
====
"#;
    assert!(
        synth(
            "LetLevelOrder",
            let_level_spec,
            "INIT Init\nNEXT Next\nCONSTRAINT LetBound\nINVARIANT PureInv\n",
            &SweepLineSymContext::default(),
            &SweepLineFilter::default()
        )
        .is_none(),
        "TLCGet(\"level\") inside LET in CONSTRAINT must refuse sweep-line"
    );
    assert!(
        synth(
            "LetLevelOrder",
            let_level_spec,
            "INIT Init\nNEXT Next\nINVARIANT LetInv\n",
            &SweepLineSymContext::default(),
            &SweepLineFilter::default()
        )
        .is_none(),
        "TLCGet(\"level\") inside LET in INVARIANT must refuse sweep-line"
    );

    let pure_tlc_spec = r#"---- MODULE PureTlc ----
EXTENDS Naturals, TLC
CONSTANTS Keys
VARIABLE f
Init == f = [k \in {} |-> 0]
Next == \E k \in Keys : f' = f @@ (k :> 1)
Inv == TRUE
====
"#;
    let pure_tlc_cfg = "CONSTANTS Keys = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let plan = synth("PureTlc", pure_tlc_spec, pure_tlc_cfg, &SweepLineSymContext::default(), &SweepLineFilter::default())
        .expect("pure spec extending TLC (`:>`, `@@`) must remain eligible");
    assert_eq!(plan.progress.terms, vec![ProgressTerm::FuncDomCard { var: VarId(0) }]);
}

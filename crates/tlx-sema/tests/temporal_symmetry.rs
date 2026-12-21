//! Emerson–Sistla equivariant temporal symmetry certificate tests.
//!
//! Covers full-product (`GeneratedTemporalSymmetry`) and constant-stabilizing
//! subgroup (`GeneratedTemporalSubgroupSymmetry`) certification across `Model`,
//! opaque `Str`, and sort-separated `Int` scalarsets, syntactic perturbations,
//! `.cfg` zero-arity value overrides, `CONSTRAINT`/`ACTION_CONSTRAINT`,
//! negative soundness rejections, and Lean 4 + `proofs/check_generated.py --negative`
//! kernel verification.

use tlx_front::cfg::{parse_cfg, Config};
use tlx_sema::{
    builtins::Builtin as B,
    hir::{DefId, Expr, ExprKind, OpRef, Span, VarId},
    optimize::{
        projection_lean, temporal_subgroup_symmetry_certificate_with_spec_and_layout, temporal_symmetry_certificate_with_spec,
        temporal_symmetry_certificate_with_typed_groups_and_layout, CheckSpec, SymGroup, SymSubgroup, TemporalFairness, TemporalSpec,
    },
    Program,
};

const RULES_LEAN: &str = include_str!("../src/optimize/Rules.lean");

fn load(name: &str, tla: &str, cfg_src: &str) -> (Program, Config) {
    let dir = tlx_testkit::TempDir::with_spec(name, tla, cfg_src);
    let mut program = Program::load(&dir.join(format!("{name}.tla")), &[]).unwrap();
    program.resolve_all_root();
    let cfg = parse_cfg(cfg_src).unwrap();
    (program, cfg)
}

fn def_call(program: &Program, name: &str) -> Expr {
    let idx = program.defs.iter().position(|d| &*d.name == name).unwrap_or_else(|| panic!("missing def {name}"));
    Expr::new(ExprKind::Apply { op: OpRef::Def(DefId(idx as u32)), args: vec![] }, program.defs[idx].span)
}

fn var_expr(program: &Program, name: &str) -> Expr {
    let idx = program.vars.iter().position(|v| &*v.name == name).unwrap_or_else(|| panic!("missing var {name}"));
    Expr::new(ExprKind::Var(VarId(idx as u32)), program.vars[idx].span)
}

fn angle_action(action: Expr, sub: Expr) -> Expr {
    let span = action.span;
    Expr::new(ExprKind::AngleAction { action, sub }, span)
}

fn enabled_expr(inner: Expr) -> Expr {
    let span = inner.span;
    Expr::new(ExprKind::Builtin { op: B::Enabled, args: vec![inner] }, span)
}

fn assert_temporal_markers(cert: &str, namespace: &str) {
    for needle in [
        format!("namespace TlxOptimization.{namespace}\n"),
        "theorem certificate :".to_string(),
        "theorem optimization_correct :".to_string(),
        "theorem specification_correct :".to_string(),
        "theorem counterexample_lifts".to_string(),
        "theorem deadlock_preserved".to_string(),
        "theorem orbit_key_equivalent".to_string(),
        "theorem trace_projects".to_string(),
        "theorem quotient_trace_lifts".to_string(),
        "theorem temporal_optimization_correct".to_string(),
        "theorem quotient_lasso_lifts".to_string(),
        "theorem orbit_finite".to_string(),
        "#print axioms temporal_optimization_correct".to_string(),
        "#print axioms quotient_lasso_lifts".to_string(),
        "#print axioms orbit_finite".to_string(),
    ] {
        assert!(cert.contains(&needle), "missing `{needle}` in {namespace}");
    }
    assert!(!cert.contains("sorry"), "{namespace} must not contain sorry");
}

fn verify_lean_if_available(label: &str, cert: &str, extra_theorems: &[&str]) {
    let standalone = format!("{RULES_LEAN}\n{cert}");
    let mut theorems = vec![
        "certificate",
        "optimization_correct",
        "specification_correct",
        "counterexample_lifts",
        "deadlock_preserved",
        "orbit_key_equivalent",
        "trace_projects",
        "quotient_trace_lifts",
        "temporal_optimization_correct",
        "quotient_lasso_lifts",
        "orbit_finite",
    ];
    theorems.extend_from_slice(extra_theorems);
    tlx_testkit::lean::verify_standalone_if_available(label, &standalone, &theorems);
}

fn fixture_model_constrained_temporal() -> (Program, Config, String) {
    let tla = r#"---- MODULE TemporalModelConstrained ----
EXTENDS Naturals
CONSTANTS Proc, Val, Limit
VARIABLES pc, val, round
NoVal == "default_none"
Init ==
  /\ pc = [p \in Proc |-> "idle"]
  /\ val = [p \in Proc |-> NoVal]
  /\ round = 0
vars == <<pc, val, round>>
Step(p, v) ==
  /\ pc[p] = "idle"
  /\ round < Limit
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ val' = [val EXCEPT ![p] = v]
  /\ round' = round + 1
Reset ==
  /\ \A p \in Proc : pc[p] = "done"
  /\ pc' = [p \in Proc |-> "idle"]
  /\ val' = [p \in Proc |-> NoVal]
  /\ round' = 0
Next == (\E p \in Proc, v \in Val : Step(p, v)) \/ Reset
Inv == round <= Limit /\ \A p \in Proc : pc[p] \in {"idle", "done"}
InitProp == round = 0
StateLimit == round <= Limit
ActLimit == round' <= Limit
ActProp == [][round' <= Limit]_vars
AllDone == \A p \in Proc : pc[p] = "done"
SomeDone == \E p \in Proc : pc[p] = "done"
StepAny == \E p \in Proc, v \in Val : Step(p, v)
====
"#;
    let cfg_src = "\
CONSTANTS
  Proc = {p1, p2, p3}
  Val = {v1, v2}
  Limit = 3
  NoVal = NoVal
INIT Init
NEXT Next
INVARIANT Inv
CONSTRAINT StateLimit
ACTION_CONSTRAINT ActLimit
";
    let (p, cfg) = load("TemporalModelConstrained", tla, cfg_src);
    let init = def_call(&p, "Init");
    let next = def_call(&p, "Next");
    let vars = def_call(&p, "vars");
    let invs = [def_call(&p, "Inv")];
    let init_props = [def_call(&p, "InitProp")];
    let constraints = [def_call(&p, "StateLimit")];
    let action_constraints = [def_call(&p, "ActLimit")];
    let action_props = [Expr::new(
        ExprKind::BoxAction {
            action: Expr::new(
                ExprKind::Builtin {
                    op: B::Le,
                    args: vec![
                        Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![var_expr(&p, "round")] }, Span::default()),
                        Expr::new(ExprKind::Num(3), Span::default()),
                    ],
                },
                Span::default(),
            ),
            sub: vars.clone(),
        },
        Span::default(),
    )];
    let spec = CheckSpec {
        invariants: &invs,
        init_props: &init_props,
        constraints: &constraints,
        action_constraints: &action_constraints,
        action_props: &action_props,
    };

    let wf_step = angle_action(def_call(&p, "StepAny"), vars.clone());
    let sf_step = angle_action(def_call(&p, "Reset"), vars.clone());
    let sf_enabled = enabled_expr(sf_step.clone());
    let state_atoms = [def_call(&p, "AllDone"), def_call(&p, "SomeDone"), enabled_expr(wf_step.clone())];
    let action_atoms = [wf_step.clone(), sf_step.clone()];
    let fairness = [
        TemporalFairness { strong: false, step: &wf_step, enabled_pred: None },
        TemporalFairness { strong: true, step: &sf_step, enabled_pred: Some(&sf_enabled) },
    ];
    let temporal = TemporalSpec { state_atoms: &state_atoms, action_atoms: &action_atoms, fairness: &fairness };
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()]), SymGroup::model(vec!["v1".into(), "v2".into()])];
    let certified = temporal_symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, spec, temporal, &groups)
        .expect("constrained Model temporal symmetry with .cfg override should certify");
    assert!(certified.var_layouts.is_none());
    (p, cfg, certified.certificate)
}

fn fixture_str_temporal() -> String {
    let tla = r#"---- MODULE TemporalStr ----
CONSTANTS Proc
VARIABLES pc
Init == pc = [p \in Proc |-> "idle"]
Step(p) == pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "done"]
Next == (\E p \in Proc : Step(p)) \/ ((\A p \in Proc : pc[p] = "done") /\ pc' = [q \in Proc |-> "idle"])
Inv == \A p \in Proc : pc[p] \in {"idle", "done"}
AllDone == \A p \in Proc : pc[p] = "done"
AnyStep == \E p \in Proc : Step(p)
====
"#;
    let cfg_src = "CONSTANTS Proc = {\"p1\", \"p2\", \"p3\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("TemporalStr", tla, cfg_src);
    let init = def_call(&p, "Init");
    let next = def_call(&p, "Next");
    let invs = [def_call(&p, "Inv")];
    let pc_var = Expr::new(ExprKind::Var(tlx_sema::hir::VarId(0)), Span::default());
    let wf_step = angle_action(def_call(&p, "AnyStep"), pc_var);
    let state_atoms = [def_call(&p, "AllDone")];
    let action_atoms = [wf_step.clone()];
    let fairness = [TemporalFairness { strong: false, step: &wf_step, enabled_pred: None }];
    let certified = temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(&invs),
        TemporalSpec { state_atoms: &state_atoms, action_atoms: &action_atoms, fairness: &fairness },
        &[SymGroup::str(vec!["p1".into(), "p2".into(), "p3".into()])],
    )
    .expect("opaque Str temporal symmetry should certify");
    assert!(certified.var_layouts.is_none());
    certified.certificate
}

fn fixture_int_scalarset_temporal() -> (String, Vec<tlx_sema::optimize::ScalarsetLayout>) {
    let tla = r#"---- MODULE TemporalIntScalarset ----
EXTENDS Naturals
CONSTANTS Proc, Limit
VARIABLES owner, count, ts
Init == owner \in Proc /\ count = [p \in Proc |-> 0] /\ ts = 0
vars == <<owner, count, ts>>
Step(p) ==
  /\ ts < Limit
  /\ count[p] < Limit
  /\ owner' = p
  /\ count' = [count EXCEPT ![p] = @ + 1]
  /\ ts' = ts + 1
Reset ==
  /\ ts = Limit
  /\ owner' \in Proc
  /\ count' = [p \in Proc |-> 0]
  /\ ts' = 0
Next == (\E p \in Proc : Step(p)) \/ Reset
Inv == owner \in Proc /\ ts <= Limit
Done == ts = Limit
StepAny == \E p \in Proc : Step(p)
====
"#;
    let cfg_src = "CONSTANTS Proc = {1, 2, 3}\n Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("TemporalIntScalarset", tla, cfg_src);
    let init = def_call(&p, "Init");
    let next = def_call(&p, "Next");
    let vars = def_call(&p, "vars");
    let invs = [def_call(&p, "Inv")];
    let wf_step = angle_action(def_call(&p, "StepAny"), vars);
    let wf_en = enabled_expr(wf_step.clone());
    let state_atoms = [def_call(&p, "Done")];
    let action_atoms = [wf_step.clone()];
    let fairness = [TemporalFairness { strong: false, step: &wf_step, enabled_pred: Some(&wf_en) }];
    let certified = temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(&invs),
        TemporalSpec { state_atoms: &state_atoms, action_atoms: &action_atoms, fairness: &fairness },
        &[SymGroup::int(vec![1, 2, 3])],
    )
    .expect("sort-separated Int scalarset temporal symmetry should certify");
    let layouts = certified.var_layouts.expect("Int temporal symmetry must emit var_layouts");
    (certified.certificate, layouts)
}

fn fixture_ring_subgroup_temporal_with_gens(generators: Vec<Vec<Vec<usize>>>) -> String {
    let tla = r#"---- MODULE TemporalRingSubgroup ----
EXTENDS Naturals
CONSTANTS Node, n1, n2, n3, n4
VARIABLES cur, visited
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == cur \in Node /\ visited = {cur}
vars == <<cur, visited>>
Move(m) ==
  /\ {cur, m} \in Edges
  /\ cur' = m
  /\ visited' = visited \cup {m}
Reset ==
  /\ visited = Node
  /\ cur' \in Node
  /\ visited' = {cur'}
Next == (\E m \in Node : Move(m)) \/ Reset
Inv == cur \in Node /\ visited \subseteq Node
AllVisited == visited = Node
MoveAny == \E m \in Node : Move(m)
====
"#;
    let cfg_src = "CONSTANTS Node = {n1, n2, n3, n4}\n n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("TemporalRingSubgroup", tla, cfg_src);
    let init = def_call(&p, "Init");
    let next = def_call(&p, "Next");
    let vars = def_call(&p, "vars");
    let invs = [def_call(&p, "Inv")];
    let wf_step = angle_action(def_call(&p, "MoveAny"), vars.clone());
    let sf_step = angle_action(def_call(&p, "Reset"), vars);
    let sf_en = enabled_expr(sf_step.clone());
    let state_atoms = [def_call(&p, "AllVisited")];
    let action_atoms = [wf_step.clone()];
    let fairness = [
        TemporalFairness { strong: false, step: &wf_step, enabled_pred: None },
        TemporalFairness { strong: true, step: &sf_step, enabled_pred: Some(&sf_en) },
    ];
    let sub = SymSubgroup { groups: vec![SymGroup::model(vec!["n1".into(), "n2".into(), "n3".into(), "n4".into()])], generators };
    let certified = temporal_subgroup_symmetry_certificate_with_spec_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(&invs),
        TemporalSpec { state_atoms: &state_atoms, action_atoms: &action_atoms, fairness: &fairness },
        &sub,
    )
    .expect("ring subgroup temporal symmetry should certify");
    assert!(certified.var_layouts.is_none());
    certified.certificate
}

fn fixture_ring_subgroup_temporal() -> String {
    fixture_ring_subgroup_temporal_with_gens(vec![vec![vec![1, 2, 3, 0]], vec![vec![3, 2, 1, 0]]])
}

fn fixture_rotation_only_ring_subgroup_temporal() -> String {
    fixture_ring_subgroup_temporal_with_gens(vec![vec![vec![1, 2, 3, 0]]])
}

fn fixture_coupled_int_subgroup_temporal() -> (String, Vec<tlx_sema::optimize::ScalarsetLayout>) {
    let tla = r#"---- MODULE TemporalCoupledIntSubgroup ----
EXTENDS Naturals
CONSTANTS Client, Key, c1, c2, c3
VARIABLES active, locked
Primary == {<<c1, 1>>, <<c2, 2>>, <<c3, 3>>}
Init == active = {} /\ locked = {}
vars == <<active, locked>>
Acquire(c, k) ==
  /\ <<c, k>> \in Primary
  /\ c \notin active
  /\ active' = active \cup {c}
  /\ locked' = locked \cup {k}
Release ==
  /\ active = Client
  /\ active' = {}
  /\ locked' = {}
Next == (\E c \in Client, k \in Key : Acquire(c, k)) \/ Release
Inv == active \subseteq Client /\ locked \subseteq Key
AllActive == active = Client
AcquireAny == \E c \in Client, k \in Key : Acquire(c, k)
====
"#;
    let cfg_src = "\
CONSTANTS
  Client = {c1, c2, c3}
  Key = {1, 2, 3}
  c1 = c1
  c2 = c2
  c3 = c3
INIT Init
NEXT Next
INVARIANT Inv
";
    let (p, cfg) = load("TemporalCoupledIntSubgroup", tla, cfg_src);
    let init = def_call(&p, "Init");
    let next = def_call(&p, "Next");
    let vars = def_call(&p, "vars");
    let invs = [def_call(&p, "Inv")];
    let wf_step = angle_action(def_call(&p, "AcquireAny"), vars);
    let state_atoms = [def_call(&p, "AllActive")];
    let action_atoms = [wf_step.clone()];
    let fairness = [TemporalFairness { strong: false, step: &wf_step, enabled_pred: None }];
    let coupled_s3 = SymSubgroup {
        groups: vec![SymGroup::model(vec!["c1".into(), "c2".into(), "c3".into()]), SymGroup::int(vec![1, 2, 3])],
        generators: vec![vec![vec![1, 0, 2], vec![1, 0, 2]], vec![vec![1, 2, 0], vec![1, 2, 0]]],
    };
    let certified = temporal_subgroup_symmetry_certificate_with_spec_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        CheckSpec::invariants_only(&invs),
        TemporalSpec { state_atoms: &state_atoms, action_atoms: &action_atoms, fairness: &fairness },
        &coupled_s3,
    )
    .expect("coupled Model x Int subgroup temporal symmetry should certify");
    let layouts = certified.var_layouts.expect("coupled Int subgroup must emit var_layouts");
    (certified.certificate, layouts)
}

#[test]
fn certifies_model_str_int_and_subgroup_temporal_specs() {
    let (p, cfg, model_cert) = fixture_model_constrained_temporal();
    assert_temporal_markers(&model_cert, "GeneratedTemporalSymmetry");
    assert!(model_cert.contains("def constrainedAfter := (model sem).constrainedReduced"));
    assert!(model_cert.contains("def defSubstAppliedCanonical"));
    assert!(model_cert.contains("FairEnabledForm.graphStep"));
    assert!(model_cert.contains("FairEnabledForm.rawAction"));
    assert!(model_cert.contains("StateAtomForm.enabled"));
    let lean_doc = projection_lean(
        &p,
        &cfg,
        Some("keyed-symmetry"),
        &[],
        None,
        Some((tlx_sema::optimize::ProofCertKind::TemporalSymmetry, &model_cert)),
        None,
        false,
    );
    assert!(lean_doc.contains("TemporalSymCertificate"));

    let str_cert = fixture_str_temporal();
    assert_temporal_markers(&str_cert, "GeneratedTemporalSymmetry");

    let (int_cert, int_layouts) = fixture_int_scalarset_temporal();
    assert_temporal_markers(&int_cert, "GeneratedTemporalSymmetry");
    assert!(int_cert.contains("theorem sorts_valid"));
    assert!(int_layouts[0].has_int_key(), "owner should carry IntKey");
    assert!(int_layouts[1].has_int_key(), "count domain should carry IntKey");
    assert!(!int_layouts[2].has_int_key(), "ts must stay Plain");

    let ring_cert = fixture_ring_subgroup_temporal();
    assert_temporal_markers(&ring_cert, "GeneratedTemporalSubgroupSymmetry");
    assert!(ring_cert.contains("theorem generators_valid"));
    assert!(ring_cert.contains("theorem generated_subgroup_sound"));

    let (coupled_cert, coupled_layouts) = fixture_coupled_int_subgroup_temporal();
    assert_temporal_markers(&coupled_cert, "GeneratedTemporalSubgroupSymmetry");
    assert!(coupled_cert.contains("theorem sorts_valid"));
    assert!(coupled_cert.contains("theorem generators_valid"));
    assert!(!coupled_layouts[0].has_int_key(), "active holds Model values");
    assert!(coupled_layouts[1].has_int_key(), "locked holds IntKey values");

    // When `lean` is available locally, verify representative certificates end-to-end.
    verify_lean_if_available(
        "temporal-model-constrained",
        &model_cert,
        &[
            "constrained_certificate",
            "constrained_optimization_correct",
            "constrained_init_counterexample_lifts",
            "constrained_step_counterexample_lifts",
            "admitted_deadlock_preserved",
            "def_subst_bindings_match",
            "def_subst_sound",
            "def_subst_constrained_sound",
            "certificate_with_overrides",
        ],
    );
    verify_lean_if_available("temporal-int-scalarset", &int_cert, &["sorts_valid"]);
    verify_lean_if_available("temporal-ring-subgroup", &ring_cert, &["generators_valid", "generated_subgroup_sound"]);
    verify_lean_if_available(
        "temporal-coupled-int-subgroup",
        &coupled_cert,
        &["generators_valid", "generated_subgroup_sound", "sorts_valid"],
    );
}

#[test]
fn syntactic_perturbation_invariance_binders_var_order_operands_and_helpers() {
    // Variant A: 2 binders, original variable/operand order, helper operator indirection.
    let tla_a = r#"---- MODULE PerturbA ----
CONSTANTS Proc
VARIABLES a, b
Init == a \in Proc /\ b \in Proc
vars == <<a, b>>
SwapHelper(p, q) == p # q /\ a = p /\ b = q /\ a' = q /\ b' = p
Next == \E p, q \in Proc : SwapHelper(p, q)
Inv == a \in Proc /\ b \in Proc
PropAtom == a = b \/ a # b
FairStep == \E p, q \in Proc : SwapHelper(p, q)
====
"#;
    // Variant B: 3 binders, swapped variable declaration order, flipped operands, inlined body.
    let tla_b = r#"---- MODULE PerturbB ----
CONSTANTS Proc
VARIABLES b, a
Init == b \in Proc /\ a \in Proc
vars == <<b, a>>
Next == \E r, q, p \in Proc : q # p /\ b = q /\ a = p /\ b' = p /\ a' = q /\ r \in Proc
Inv == b \in Proc /\ a \in Proc
PropAtom == b # a \/ b = a
FairStep == \E r, q, p \in Proc : (r \in Proc /\ q # p) /\ (b = q /\ a = p) /\ (b' = p /\ a' = q)
====
"#;
    let cfg_src = "CONSTANTS Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let groups = [vec!["p1".into(), "p2".into(), "p3".into()]];
    for (name, tla) in [("PerturbA", tla_a), ("PerturbB", tla_b)] {
        let (p, cfg) = load(name, tla, cfg_src);
        let init = def_call(&p, "Init");
        let next = def_call(&p, "Next");
        let vars = def_call(&p, "vars");
        let invs = [def_call(&p, "Inv")];
        let step = angle_action(def_call(&p, "FairStep"), vars);
        let state_atoms = [def_call(&p, "PropAtom")];
        let action_atoms = [step.clone()];
        let fairness = [TemporalFairness { strong: false, step: &step, enabled_pred: None }];
        let cert = temporal_symmetry_certificate_with_spec(
            &p,
            &cfg,
            &init,
            &next,
            CheckSpec::invariants_only(&invs),
            TemporalSpec { state_atoms: &state_atoms, action_atoms: &action_atoms, fairness: &fairness },
            &groups,
        )
        .unwrap_or_else(|| panic!("{name} should certify under syntactic perturbation"));
        assert_temporal_markers(&cert, "GeneratedTemporalSymmetry");
    }
}

#[test]
fn rejects_asymmetric_state_action_fairness_and_invalid_group_cases() {
    let tla = r#"---- MODULE TemporalNeg ----
EXTENDS Naturals
CONSTANTS Proc, p1
VARIABLES pc, x
Init == pc = [p \in Proc |-> "idle"] /\ x = 0
vars == <<pc, x>>
Step(p) == pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "done"] /\ x' = x
Next == (\E p \in Proc : Step(p)) \/ ((\A p \in Proc : pc[p] = "done") /\ pc' = [q \in Proc |-> "idle"] /\ x' = x)
Inv == \A p \in Proc : pc[p] \in {"idle", "done"} /\ x \in 0..2
SymState == \A p \in Proc : pc[p] = "done"
AsymState == pc[p1] = "done"
SymStep == \E p \in Proc : Step(p)
AsymStep == Step(p1)
AsymAction == pc'[p1] # pc[p1]
InfEnabled == x' \in Nat /\ UNCHANGED pc
UnboundSubEnabled == \E p \in Proc : pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "done"]
====
"#;
    let cfg_src = "CONSTANTS Proc = {p1, p2, p3}\n p1 = p1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("TemporalNeg", tla, cfg_src);
    let init = def_call(&p, "Init");
    let next = def_call(&p, "Next");
    let vars = def_call(&p, "vars");
    let invs = [def_call(&p, "Inv")];
    let check = CheckSpec::invariants_only(&invs);
    let groups = [SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()])];

    let sym_state = def_call(&p, "SymState");
    let asym_state = def_call(&p, "AsymState");
    let sym_step = angle_action(def_call(&p, "SymStep"), vars.clone());
    let asym_step = angle_action(def_call(&p, "AsymStep"), vars.clone());
    let asym_action = def_call(&p, "AsymAction");
    let inf_enabled = enabled_expr(angle_action(def_call(&p, "InfEnabled"), vars.clone()));
    let unbound_sub_enabled = enabled_expr(angle_action(def_call(&p, "UnboundSubEnabled"), vars));

    // Control: symmetric temporal spec MUST certify.
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec {
            state_atoms: std::slice::from_ref(&sym_state),
            action_atoms: std::slice::from_ref(&sym_step),
            fairness: &[TemporalFairness { strong: false, step: &sym_step, enabled_pred: None }],
        },
        &groups,
    )
    .is_some());

    // 1. Asymmetric temporal state atom `<> (pc[p1] = "done")` MUST fail closed.
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec { state_atoms: std::slice::from_ref(&asym_state), action_atoms: &[], fairness: &[] },
        &groups,
    )
    .is_none());

    // 2. Asymmetric temporal action atom `pc'[p1] # pc[p1]` MUST fail closed.
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec { state_atoms: &[], action_atoms: &[asym_action], fairness: &[] },
        &groups,
    )
    .is_none());

    // 3. Non-equivariant per-element fairness `WF_vars(Step(p1))` MUST fail closed.
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec {
            state_atoms: std::slice::from_ref(&sym_state),
            action_atoms: &[],
            fairness: &[TemporalFairness { strong: false, step: &asym_step, enabled_pred: None }],
        },
        &groups,
    )
    .is_none());

    // 4. Non-equivariant `enabled_pred` on otherwise equivariant fairness MUST fail closed.
    let asym_en = enabled_expr(asym_step);
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec {
            state_atoms: &[],
            action_atoms: &[],
            fairness: &[TemporalFairness { strong: false, step: &sym_step, enabled_pred: Some(&asym_en) }],
        },
        &groups,
    )
    .is_none());
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec {
            state_atoms: &[],
            action_atoms: &[],
            fairness: &[TemporalFairness { strong: false, step: &sym_step, enabled_pred: Some(&asym_state) }],
        },
        &groups,
    )
    .is_none());

    // 5. Unenumerable `ENABLED(x' \in Nat /\ ...)` MUST fail closed.
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec { state_atoms: std::slice::from_ref(&inf_enabled), action_atoms: &[], fairness: &[] },
        &groups,
    )
    .is_none());
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec {
            state_atoms: &[],
            action_atoms: &[],
            fairness: &[TemporalFairness { strong: false, step: &sym_step, enabled_pred: Some(&inf_enabled) }],
        },
        &groups,
    )
    .is_none());

    // 5b. `ENABLED(<<A>>_vars)` where `A` leaves a subscripted variable (`x'`) unbound MUST fail closed.
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec { state_atoms: std::slice::from_ref(&unbound_sub_enabled), action_atoms: &[], fairness: &[] },
        &groups,
    )
    .is_none());

    // 6. Empty groups and unused group in product MUST fail closed.
    let sym_temporal = TemporalSpec { state_atoms: std::slice::from_ref(&sym_state), action_atoms: &[], fairness: &[] };
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, check, sym_temporal, &[]).is_none());
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        sym_temporal,
        &[SymGroup::model(vec!["p1".into(), "p2".into(), "p3".into()]), SymGroup::model(vec!["u1".into(), "u2".into()])],
    )
    .is_none());
}

#[test]
fn rejects_cross_sort_int_temporal_atoms_and_broken_subgroup_generators() {
    let tla = r#"---- MODULE TemporalIntNeg ----
EXTENDS Naturals
CONSTANTS Proc, Limit
VARIABLES owner, ts
Init == owner \in Proc /\ ts = 0
vars == <<owner, ts>>
Step(p) == ts < Limit /\ owner' = p /\ ts' = ts + 1
Next == \E p \in Proc : Step(p)
Inv == owner \in Proc /\ ts <= Limit
BadStateEq == owner = 1
BadStateOrd == owner < ts
BadFairStep == \E p \in Proc : Step(p) /\ owner' = ts
====
"#;
    let cfg_src = "CONSTANTS Proc = {1, 2, 3}\n Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p, cfg) = load("TemporalIntNeg", tla, cfg_src);
    let init = def_call(&p, "Init");
    let next = def_call(&p, "Next");
    let vars = def_call(&p, "vars");
    let invs = [def_call(&p, "Inv")];
    let check = CheckSpec::invariants_only(&invs);
    let groups = [SymGroup::int(vec![1, 2, 3])];

    for bad_state in [def_call(&p, "BadStateEq"), def_call(&p, "BadStateOrd")] {
        assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
            &p,
            &cfg,
            &init,
            &next,
            check,
            TemporalSpec { state_atoms: &[bad_state], action_atoms: &[], fairness: &[] },
            &groups,
        )
        .is_none());
    }
    let bad_fair = angle_action(def_call(&p, "BadFairStep"), vars);
    assert!(temporal_symmetry_certificate_with_typed_groups_and_layout(
        &p,
        &cfg,
        &init,
        &next,
        check,
        TemporalSpec {
            state_atoms: &[],
            action_atoms: &[],
            fairness: &[TemporalFairness { strong: false, step: &bad_fair, enabled_pred: None }],
        },
        &groups,
    )
    .is_none());

    // Non-automorphic generator `(n1 n2)` on undirected 4-ring MUST fail closed.
    let ring_tla = r#"---- MODULE BadRingTemporal ----
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == cur \in Node
Next == \E m \in Node : {cur, m} \in Edges /\ cur' = m
Inv == cur \in Node
AllValid == cur \in Node
====
"#;
    let ring_cfg = "CONSTANTS Node = {n1, n2, n3, n4}\n n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (pr, cfgr) = load("BadRingTemporal", ring_tla, ring_cfg);
    let bad_sub = SymSubgroup {
        groups: vec![SymGroup::model(vec!["n1".into(), "n2".into(), "n3".into(), "n4".into()])],
        generators: vec![vec![vec![1, 0, 2, 3]]],
    };
    assert!(temporal_subgroup_symmetry_certificate_with_spec_and_layout(
        &pr,
        &cfgr,
        &def_call(&pr, "Init"),
        &def_call(&pr, "Next"),
        CheckSpec::invariants_only(&[def_call(&pr, "Inv")]),
        TemporalSpec { state_atoms: &[def_call(&pr, "AllValid")], action_atoms: &[], fairness: &[] },
        &bad_sub,
    )
    .is_none());
}

#[test]
fn rotation_only_ring_four_state_cover_discharges_lasso_premise() {
    let cert = fixture_rotation_only_ring_subgroup_temporal();
    assert_temporal_markers(&cert, "GeneratedTemporalSubgroupSymmetry");
    assert!(cert.contains("generatedOrbitQuotient generators generators_valid"));
    assert!(cert.contains("GeneratedOrbit generators s t"));

    // Prove in Lean 4 that the 4-element rotation subgroup Z_4 (a proper subgroup of
    // the 8-element D_4 constant stabilizer of `Edges`) discharges `quotient_lasso_lifts`
    // with a 4-state orbit cover (`j ≤ 4`) and keeps `(n2, {n1, n2})` distinct from
    // `(n1, {n1, n2})`.
    let harness = r#"
namespace TlxOptimization.GeneratedTemporalSubgroupSymmetry
open TlxOptimization EquivRule SubgroupSymRule TemporalSymRule
noncomputable section

def z4Elems : List (FinPerm groupSizes) := [
  FinPerm.ofTables [[0, 1, 2, 3]] [[0, 1, 2, 3]],
  FinPerm.ofTables [[1, 2, 3, 0]] [[3, 0, 1, 2]],
  FinPerm.ofTables [[2, 3, 0, 1]] [[2, 3, 0, 1]],
  FinPerm.ofTables [[3, 0, 1, 2]] [[1, 2, 3, 0]]
]

theorem z4_closed : isClosedGroup generators z4Elems = true := by decide
theorem z4_valid : z4Elems.all FinPerm.isValid = true := by decide

theorem z4_four_state_lasso_lifts {A : Type} [HasNatAtom A] (sem : Semantics A)
    (lasso : QuotientLasso (model sem).toTemporalSystem)
    (hfair : (model sem).toTemporalSystem.QuotientFairTrace lasso.trace lasso.labels)
    (c0 : State VarId groupSizes A) (hc0 : project sem c0 = lasso.cycleEntry) :
    ∃ (cl : ConcreteLasso (State VarId groupSizes A)) (i j : Nat),
      i < j ∧
      j ≤ 4 ∧
      cl.prefixLen = lasso.pref.length + i * lasso.cyc.length ∧
      cl.cycleLen = (j - i) * lasso.cyc.length ∧
      (model sem).toTemporalSystem.ConcreteFairTrace cl.trace ∧
      (∀ n, project sem (cl.trace n) = lasso.trace n) ∧
      (∀ φ, (model sem).toTemporalSystem.evalConcreteLtl φ cl.trace 0 ↔
        (model sem).toTemporalSystem.evalQuotientLtl φ lasso.trace lasso.labels 0) := by
  let cover := closedGroupOrbitCover z4Elems z4_valid c0
  have hcover : ∀ s', project sem s' = lasso.cycleEntry → s' ∈ cover := by
    intro s' hs'
    have horb : GeneratedOrbit generators c0 s' :=
      (orbit_key_equivalent sem c0 s').mp (hc0.trans hs'.symm)
    exact closedGroupOrbitCover_covers z4_closed z4_valid c0 s' horb
  obtain ⟨cl, i, j, hij, hj_le, hp, hc, hcf, hpr, hltl⟩ :=
    quotient_lasso_lifts sem lasso hfair cover hcover
  have hlen : cover.length = 4 := (closedGroupOrbitCover_length z4Elems z4_valid c0).trans rfl
  rw [hlen] at hj_le
  exact ⟨cl, i, j, hij, hj_le, hp, hc, hcf, hpr, hltl⟩

theorem z4_keeps_reflected_ring_states_distinct {A : Type} [HasNatAtom A] (sem : Semantics A) :
    let k0 : Key groupSizes := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let k1 : Key groupSizes := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
    let pair : Val groupSizes A := mkVal (A := A) (.set [.key k0, .key k1])
    let s1 : State VarId groupSizes A := fun v => if v.val = 0 then mkVal (A := A) (.key k0) else pair
    let s2 : State VarId groupSizes A := fun v => if v.val = 0 then mkVal (A := A) (.key k1) else pair
    project sem s1 ≠ project sem s2 := by
  intro k0 k1 pair s1 s2 heq
  have horb : GeneratedOrbit generators s1 s2 := (orbit_key_equivalent sem s1 s2).mp heq
  rcases horb with ⟨p, hmem, hren⟩
  obtain ⟨e, he, hv, rfl⟩ := generatedMem_in_closedGroup z4_closed hmem
  have hcur : renameVal (e.toGroupPerm hv) (mkVal (A := A) (.key k0)) = mkVal (A := A) (.key k1) := by
    have := congrFun hren ⟨0, by decide⟩
    simpa [renameState, s1, s2] using this
  have hvis : renameVal (e.toGroupPerm hv) pair = pair := by
    have := congrFun hren ⟨1, by decide⟩
    simpa [renameState, s1, s2] using this
  have hk0 : e.apply k0 = k1 := by
    rw [renameVal_mk] at hcur
    have hval : ValEq (A := A) (renameRaw (e.toGroupPerm hv) (.key k0)) (.key k1) := Quotient.exact hcur
    exact hval
  have hk1_mem : e.apply k1 = k0 ∨ e.apply k1 = k1 := by
    dsimp only [pair] at hvis
    rw [renameVal_mk] at hvis
    have hval : ValEq (A := A) (renameRaw (e.toGroupPerm hv) (.set [.key k0, .key k1])) (.set [.key k0, .key k1]) :=
      Quotient.exact hvis
    rcases hval.1 (.key (e.apply k1)) (by simp [renameRaw, renameRawList, GroupPerm.toFun, FinPerm.toGroupPerm, FinPerm.apply]) with
      ⟨y, hy, hyEq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact Or.inl hyEq
    · exact Or.inr hyEq
  simp only [z4Elems, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact absurd hk0 (by decide)
  · rcases hk1_mem with h | h <;> exact absurd h (by decide)
  · exact absurd hk0 (by decide)
  · exact absurd hk0 (by decide)

#print axioms z4_closed
#print axioms z4_valid
#print axioms z4_four_state_lasso_lifts
#print axioms z4_keeps_reflected_ring_states_distinct
end
end TlxOptimization.GeneratedTemporalSubgroupSymmetry
"#;
    let standalone = format!("{RULES_LEAN}\n{cert}\n{harness}");
    tlx_testkit::lean::verify_standalone_if_available(
        "temporal-z4-ring-cover",
        &standalone,
        &[
            "generators_valid",
            "generated_subgroup_sound",
            "orbit_key_equivalent",
            "temporal_optimization_correct",
            "quotient_lasso_lifts",
            "z4_closed",
            "z4_valid",
            "z4_four_state_lasso_lifts",
            "z4_keeps_reflected_ring_states_distinct",
        ],
    );
}

#[test]
#[ignore = "requires lean on PATH; audits generated temporal certificates with proofs/check_generated.py --negative"]
fn verify_temporal_certificates_with_check_generated_negative() {
    let (_, _, model_cert) = fixture_model_constrained_temporal();
    let str_cert = fixture_str_temporal();
    let (int_cert, _) = fixture_int_scalarset_temporal();
    let ring_cert = fixture_ring_subgroup_temporal();
    let rot_ring_cert = fixture_rotation_only_ring_subgroup_temporal();
    let (coupled_cert, _) = fixture_coupled_int_subgroup_temporal();

    let dir = tlx_testkit::TempDir::new("lean-temporal-audit");
    let mut paths = Vec::new();
    for (name, cert) in [
        ("TemporalModelConstrained", model_cert),
        ("TemporalStr", str_cert),
        ("TemporalIntScalarset", int_cert),
        ("TemporalRingSubgroup", ring_cert),
        ("TemporalRotRingSubgroup", rot_ring_cert),
        ("TemporalCoupledIntSubgroup", coupled_cert),
    ] {
        let path = dir.write(&format!("{name}.lean"), &format!("{RULES_LEAN}\n{cert}"));
        paths.push(path);
    }

    let script = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../proofs/check_generated.py");
    let out = std::process::Command::new("python3")
        .arg(&script)
        .args(["--lean", "lean", "--negative"])
        .args(&paths)
        .output()
        .expect("run check_generated.py");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "check_generated.py --negative failed ({}):\n{stdout}{stderr}", out.status);
}

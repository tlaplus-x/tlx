//! Tests for `DefId`-scoped `SymGroup::int_def` normalization, `IntKey` vs `PlainInt`
//! coexistence, uniform-filter cardinality `CHOOSE` witness discharge, and Lean 4
//! verification of generated safety and temporal certificates.

use tlx_front::cfg::{parse_cfg, Config};
use tlx_sema::{
    hir::{DefId, Expr, ExprKind, OpRef},
    optimize::{
        symmetry_certificate_with_typed_groups_and_layout, temporal_symmetry_certificate_with_typed_groups_and_layout, CheckSpec,
        ScalarsetLayout, SymGroup, SymGroupKind, TemporalFairness, TemporalSpec,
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

fn angle_action(action: Expr, sub: Expr) -> Expr {
    let span = action.span;
    Expr::new(ExprKind::AngleAction { action, sub }, span)
}

fn verify_safety_lean(label: &str, cert: &str) {
    assert!(!cert.contains("sorry"), "{label} must not contain sorry");
    let standalone = format!("{RULES_LEAN}\n{cert}");
    tlx_testkit::lean::verify_standalone_if_available(
        label,
        &standalone,
        &[
            "sorts_valid",
            "orbit_key_equivalent",
            "certificate",
            "optimization_correct",
            "specification_correct",
            "counterexample_lifts",
            "deadlock_preserved",
        ],
    );
}

fn verify_temporal_lean(label: &str, cert: &str) {
    assert!(!cert.contains("sorry"), "{label} must not contain sorry");
    let standalone = format!("{RULES_LEAN}\n{cert}");
    tlx_testkit::lean::verify_standalone_if_available(
        label,
        &standalone,
        &[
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
        ],
    );
}

#[test]
fn def_scoped_int_domains_coexist_with_plain_int_intervals_and_verify_lean() {
    let cases = [
        ("DefIntOneBased", "Actors", "1..N", vec![1, 2, 3]),
        ("DefIntZeroBased", "Nodes", "0..(N - 1)", vec![0, 1, 2]),
        ("DefIntShifted", "Replicas", "10..(10 + N - 1)", vec![10, 11, 12]),
        ("DefIntSetLit", "Workers", "{7, 8, 9}", vec![7, 8, 9]),
    ];
    for (mod_name, dom_name, dom_rhs, keys) in cases {
        let tla = format!(
            "---- MODULE {mod_name} ----\n\
             EXTENDS Naturals\n\
             CONSTANT N\n\
             VARIABLES st, cnt\n\
             {dom_name} == {dom_rhs}\n\
             Init == st = [a \\in {dom_name} |-> \"idle\"] /\\ cnt \\in 1..N\n\
             Next ==\n\
               \\/ \\E a \\in {dom_name} : st[a] = \"idle\" /\\ st' = [st EXCEPT ![a] = \"done\"] /\\ UNCHANGED cnt\n\
               \\/ cnt < N /\\ cnt' = cnt + 1 /\\ UNCHANGED st\n\
               \\/ UNCHANGED <<st, cnt>>\n\
             Inv == st \\in [{dom_name} -> {{\"idle\", \"done\"}}] /\\ cnt \\in 1..N\n\
             ====\n"
        );
        let cfg_src = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (prog, cfg) = load(mod_name, &tla, cfg_src);
        let init = def_call(&prog, "Init");
        let next = def_call(&prog, "Next");
        let invs = vec![def_call(&prog, "Inv")];
        let groups = vec![SymGroup::int_def(dom_name, keys)];
        let cert = symmetry_certificate_with_typed_groups_and_layout(&prog, &cfg, &init, &next, CheckSpec::invariants_only(&invs), &groups)
            .unwrap_or_else(|| panic!("{mod_name} should certify"));
        assert!(cert.certificate.contains("GeneratedEquivSymmetry"));
        assert_eq!(
            cert.var_layouts,
            Some(vec![
                ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey(0)), range: Box::new(ScalarsetLayout::Plain) },
                ScalarsetLayout::Plain
            ])
        );
        if mod_name == "DefIntOneBased" {
            verify_safety_lean("def_int_coexist", &cert.certificate);
        }
    }
}

#[test]
fn def_scoped_int_source_def_negative_mutations_fail_closed() {
    let base_tla = r#"---- MODULE DefIntNeg ----
EXTENDS Naturals
CONSTANT N
VARIABLES st, cnt
Proc == 1..N
Init == st = [p \in Proc |-> 0] /\ cnt = 0
Next == \E p \in Proc : st[p] = 0 /\ st' = [st EXCEPT ![p] = 1] /\ UNCHANGED cnt
Inv == st \in [Proc -> 0..1] /\ cnt = 0
====
"#;
    let base_cfg = "CONSTANT N = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (prog, cfg) = load("DefIntNeg", base_tla, base_cfg);
    let init = def_call(&prog, "Init");
    let next = def_call(&prog, "Next");
    let invs = vec![def_call(&prog, "Inv")];
    let spec = CheckSpec::invariants_only(&invs);

    // Sanity: exact keys certify.
    assert!(symmetry_certificate_with_typed_groups_and_layout(
        &prog,
        &cfg,
        &init,
        &next,
        spec,
        &[SymGroup::int_def("Proc", vec![1, 2, 3])]
    )
    .is_some());

    // 1. Mismatched keys (missing/extra/shifted) fail closed.
    for bad_keys in [vec![1, 2], vec![1, 2, 3, 4], vec![0, 1, 2]] {
        assert!(
            symmetry_certificate_with_typed_groups_and_layout(&prog, &cfg, &init, &next, spec, &[SymGroup::int_def("Proc", bad_keys)])
                .is_none(),
            "mismatched source_def keys must fail closed"
        );
    }

    // 2. Non-Int group with source_def fails closed.
    let bad_kind = SymGroup { kind: SymGroupKind::Model, keys: vec!["p1".into(), "p2".into()], source_def: Some("Proc".into()) };
    assert!(symmetry_certificate_with_typed_groups_and_layout(&prog, &cfg, &init, &next, spec, &[bad_kind]).is_none());

    // 3. Duplicate source_def across two groups fails closed.
    let dup = vec![SymGroup::int_def("Proc", vec![1, 2, 3]), SymGroup::int_def("Proc", vec![1, 2, 3])];
    assert!(symmetry_certificate_with_typed_groups_and_layout(&prog, &cfg, &init, &next, spec, &dup).is_none());

    // 4. `.cfg`-overridden source_def (`Proc = {1, 2, 3}`) fails closed for `source_def`.
    let override_cfg = "CONSTANTS N = 3\n  Proc = {1, 2, 3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (oprog, ocfg) = load("DefIntNeg", base_tla, override_cfg);
    let oinvs = vec![def_call(&oprog, "Inv")];
    assert!(symmetry_certificate_with_typed_groups_and_layout(
        &oprog,
        &ocfg,
        &def_call(&oprog, "Init"),
        &def_call(&oprog, "Next"),
        CheckSpec::invariants_only(&oinvs),
        &[SymGroup::int_def("Proc", vec![1, 2, 3])],
    )
    .is_none());

    // 5. Process IDs used in `<`, `-`, `%`, or mixed with `PlainInt` fail closed.
    let broken_nexts = [
        r#"\E i, j \in Proc : i < j /\ st[i] = 0 /\ st' = [st EXCEPT ![i] = 1] /\ UNCHANGED cnt"#,
        r#"\E i \in Proc : st[i] = 0 /\ cnt' = i /\ UNCHANGED st"#,
        r#"\E i \in Proc : st[i] = 0 /\ st' = [st EXCEPT ![(i % N) + 1] = 1] /\ UNCHANGED cnt"#,
        r#"\E i \in Proc : st[i] = 0 /\ cnt' = i - 1 /\ UNCHANGED st"#,
    ];
    for (idx, bad_next) in broken_nexts.iter().enumerate() {
        let mut_tla = base_tla.replace(r#"\E p \in Proc : st[p] = 0 /\ st' = [st EXCEPT ![p] = 1] /\ UNCHANGED cnt"#, bad_next);
        let (mprog, mcfg) = load("DefIntNeg", &mut_tla, base_cfg);
        let minvs = vec![def_call(&mprog, "Inv")];
        assert!(
            symmetry_certificate_with_typed_groups_and_layout(
                &mprog,
                &mcfg,
                &def_call(&mprog, "Init"),
                &def_call(&mprog, "Next"),
                CheckSpec::invariants_only(&minvs),
                &[SymGroup::int_def("Proc", vec![1, 2, 3])],
            )
            .is_none(),
            "asymmetric Int mutation #{idx} must fail closed"
        );
    }
}

#[test]
fn uniform_filter_cardinality_choose_perturbations_certify_temporal_and_verify_lean() {
    let base_tla = r#"---- MODULE UniformChooseLive ----
EXTENDS Integers, FiniteSets
CONSTANTS N, T, Values, Bottom
VARIABLES pc, v, dValue, rcvd
Actors == 1..N
vars == <<pc, v, dValue, rcvd>>
Msg == [type: {"Proposed", "Decision"}, value: Values, sndr: Actors]
Init ==
  /\ pc = [i \in Actors |-> "DECIDE"]
  /\ v \in [Actors -> Values]
  /\ dValue = [i \in Actors |-> Bottom]
  /\ rcvd = [i \in Actors |-> {}]
AddMsg(i) ==
  /\ pc[i] = "DECIDE"
  /\ \E m \in Msg : m \notin rcvd[i] /\ rcvd' = [rcvd EXCEPT ![i] = rcvd[i] \cup {m}]
  /\ UNCHANGED <<pc, v, dValue>>
CoreStep(i) ==
  /\ pc[i] = "DECIDE"
  /\ CARD_GUARD
  /\ IF UNIF_GUARD
     THEN /\ dValue' = [dValue EXCEPT ![i] = CHOOSE_UNIF]
          /\ pc' = [pc EXCEPT ![i] = "DONE"]
          /\ UNCHANGED v
     ELSE /\ IF \E tv \in Values : Cardinality({m \in rcvd[i] : m.type = "Proposed" /\ m.value = tv}) >= N - 2 * T
             THEN /\ v' = [v EXCEPT ![i] = CHOOSE tv \in Values : Cardinality({m \in rcvd[i] : m.type = "Proposed" /\ m.value = tv}) >= N - 2 * T]
                  /\ UNCHANGED dValue
             ELSE UNCHANGED <<v, dValue>>
          /\ pc' = [pc EXCEPT ![i] = "CALL"]
  /\ UNCHANGED rcvd
Next == \E i \in Actors : AddMsg(i) \/ CoreStep(i) \/ UNCHANGED vars
FairAct == \E i \in Actors : AddMsg(i) \/ CoreStep(i)
Inv == pc \in [Actors -> {"DECIDE", "DONE", "CALL"}] /\ v \in [Actors -> Values] /\ dValue \in [Actors -> {Bottom} \cup Values]
DonePred == \A i \in Actors : pc[i] = "DONE" \/ pc[i] = "CALL"
====
"#;
    let cfg_src = "CONSTANTS\n  N = 4\n  T = 1\n  Values = {v1, v2}\n  Bottom = Bottom\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

    let positive_variants = [
        (
            "canonical",
            r#"Cardinality({m \in rcvd[i] : m.type = "Proposed"}) >= N - T"#,
            r#"\E tv \in Values : \A m \in rcvd[i] : m.type = "Proposed" => m.value = tv"#,
            r#"CHOOSE tv \in Values : Cardinality({m \in rcvd[i] : m.type = "Proposed" /\ m.value = tv}) >= N - T"#,
        ),
        (
            "flipped_ineq_and_eq_reordered_conj",
            r#"N - T <= Cardinality({m \in rcvd[i] : m.type = "Proposed"})"#,
            r#"\E u \in Values : \A x \in {m \in rcvd[i] : m.type = "Proposed"} : u = x.value"#,
            r#"CHOOSE w \in Values : N - T <= Cardinality({m \in rcvd[i] : w = m.value /\ m.type = "Proposed"})"#,
        ),
        (
            "strict_gt_zero_bound",
            r#"Cardinality({m \in rcvd[i] : m.type = "Proposed"}) > 0"#,
            r#"\E tv \in Values : \A m \in rcvd[i] : m.type = "Proposed" => m.value = tv"#,
            r#"CHOOSE tv \in Values : Cardinality({m \in rcvd[i] : m.type = "Proposed" /\ m.value = tv}) > 0"#,
        ),
    ];

    for (label, card_g, unif_g, choose_e) in positive_variants {
        let tla = base_tla.replace("CARD_GUARD", card_g).replace("UNIF_GUARD", unif_g).replace("CHOOSE_UNIF", choose_e);
        let (prog, cfg) = load("UniformChooseLive", &tla, cfg_src);
        let init = def_call(&prog, "Init");
        let next = def_call(&prog, "Next");
        let invs = vec![def_call(&prog, "Inv")];
        let vars = def_call(&prog, "vars");
        let fair = def_call(&prog, "FairAct");
        let step_angle = angle_action(fair, vars);
        let fairness = [TemporalFairness { strong: false, step: &step_angle, enabled_pred: None }];
        let state_atoms = [def_call(&prog, "DonePred")];
        let action_atoms = [step_angle.clone()];
        let temporal = TemporalSpec { state_atoms: &state_atoms, action_atoms: &action_atoms, fairness: &fairness };
        let groups = vec![SymGroup::int_def("Actors", vec![1, 2, 3, 4])];
        let cert = temporal_symmetry_certificate_with_typed_groups_and_layout(
            &prog,
            &cfg,
            &init,
            &next,
            CheckSpec::invariants_only(&invs),
            temporal,
            &groups,
        )
        .unwrap_or_else(|| panic!("variant `{label}` should certify temporal symmetry"));
        assert!(cert.certificate.contains("GeneratedTemporalSymmetry"));
        if label == "canonical" {
            verify_temporal_lean("uniform_choose_live", &cert.certificate);
        }
    }

    // Negative soundness mutations: each MUST return None!
    let negative_variants = [
        (
            "threshold_can_be_zero",
            r#"Cardinality({m \in rcvd[i] : m.type = "Proposed"}) >= 0"#,
            r#"\E tv \in Values : \A m \in rcvd[i] : m.type = "Proposed" => m.value = tv"#,
            r#"CHOOSE tv \in Values : Cardinality({m \in rcvd[i] : m.type = "Proposed" /\ m.value = tv}) >= 0"#,
        ),
        (
            "uniformity_wrong_predicate",
            r#"Cardinality({m \in rcvd[i] : m.type = "Proposed"}) >= N - T"#,
            r#"\E tv \in Values : \A m \in rcvd[i] : m.type = "Decision" => m.value = tv"#,
            r#"CHOOSE tv \in Values : Cardinality({m \in rcvd[i] : m.type = "Proposed" /\ m.value = tv}) >= N - T"#,
        ),
        (
            "card_guard_omits_predicate",
            r#"Cardinality(rcvd[i]) >= N - T"#,
            r#"\E tv \in Values : \A m \in rcvd[i] : m.type = "Proposed" => m.value = tv"#,
            r#"CHOOSE tv \in Values : Cardinality({m \in rcvd[i] : m.type = "Proposed" /\ m.value = tv}) >= N - T"#,
        ),
    ];

    for (label, card_g, unif_g, choose_e) in negative_variants {
        let tla = base_tla.replace("CARD_GUARD", card_g).replace("UNIF_GUARD", unif_g).replace("CHOOSE_UNIF", choose_e);
        let (prog, cfg) = load("UniformChooseLive", &tla, cfg_src);
        let init = def_call(&prog, "Init");
        let next = def_call(&prog, "Next");
        let invs = vec![def_call(&prog, "Inv")];
        let groups = vec![SymGroup::int_def("Actors", vec![1, 2, 3, 4])];
        assert!(
            symmetry_certificate_with_typed_groups_and_layout(&prog, &cfg, &init, &next, CheckSpec::invariants_only(&invs), &groups)
                .is_none(),
            "negative mutation `{label}` must fail closed"
        );
    }
}

#[test]
fn phase_bound_and_dead_branch_totality_certifies_f1_and_rejects_f2() {
    let tla = r#"---- MODULE PhaseDeadBranch ----
EXTENDS Naturals
CONSTANTS N, F
VARIABLES nSnt0, nSnt0F, nSnt1F, nFaulty, pc, nRcvd0
Proc == 1..N
Init ==
  /\ pc \in [Proc -> {"V0", "V1"}]
  /\ nSnt0 = 0 /\ nSnt0F = 0 /\ nSnt1F = 0 /\ nFaulty = 0
  /\ nRcvd0 = [i \in Proc |-> 0]
Faulty(i) ==
  /\ nFaulty < F
  /\ pc[i] # "BYZ"
  /\ pc' = [pc EXCEPT ![i] = "BYZ"]
  /\ nFaulty' = nFaulty + 1
  /\ IF pc[i] = "V0" THEN nSnt0F' = nSnt0F + 1 ELSE nSnt0F' = nSnt0F
  /\ IF pc[i] = "V1" THEN nSnt0F' = nSnt1F + 1 ELSE nSnt1F' = nSnt1F
  /\ UNCHANGED <<nSnt0, nRcvd0>>
Propose(i) ==
  /\ pc[i] = "V0"
  /\ pc' = [pc EXCEPT ![i] = "S0"]
  /\ nSnt0' = nSnt0 + 1
  /\ UNCHANGED <<nSnt0F, nSnt1F, nFaulty, nRcvd0>>
Receive(i) ==
  /\ nRcvd0[i] < nSnt0 + nSnt0F
  /\ nRcvd0' = [nRcvd0 EXCEPT ![i] = nRcvd0[i] + 1]
  /\ UNCHANGED <<nSnt0, nSnt0F, nSnt1F, nFaulty, pc>>
Next == \E i \in Proc : Faulty(i) \/ Propose(i) \/ Receive(i) \/ UNCHANGED <<nSnt0, nSnt0F, nSnt1F, nFaulty, pc, nRcvd0>>
Inv == pc \in [Proc -> {"V0", "V1", "S0", "BYZ"}] /\ nFaulty \in 0..F
====
"#;
    let groups = vec![SymGroup::int_def("Proc", vec![1, 2, 3])];
    // F = 1: `nFaulty = 0 => nSnt0F = 0`, so the `pc[i] = "V1"` branch (`0 = 1`) is dead; certifies!
    let cfg_f1 = "CONSTANTS N = 3 F = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p1, c1) = load("PhaseDeadBranch", tla, cfg_f1);
    let inv1 = vec![def_call(&p1, "Inv")];
    assert!(symmetry_certificate_with_typed_groups_and_layout(
        &p1,
        &c1,
        &def_call(&p1, "Init"),
        &def_call(&p1, "Next"),
        CheckSpec::invariants_only(&inv1),
        &groups,
    )
    .is_some());

    // F = 2: `nFaulty = 1 => nSnt0F \in 0..1`, so `pc[i] = "V1"` can reach unassigned `nSnt1F'`; MUST refuse!
    let cfg_f2 = "CONSTANTS N = 3 F = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (p2, c2) = load("PhaseDeadBranch", tla, cfg_f2);
    let inv2 = vec![def_call(&p2, "Inv")];
    assert!(symmetry_certificate_with_typed_groups_and_layout(
        &p2,
        &c2,
        &def_call(&p2, "Init"),
        &def_call(&p2, "Next"),
        CheckSpec::invariants_only(&inv2),
        &groups,
    )
    .is_none());
}

//! Integration tests for composing well-founded tau-confluence action
//! prioritization with certified full-product and constant-stabilizing subgroup
//! symmetry (`ConfluenceSymCertificate.lean` / `GeneratedConfluenceSymmetry`).

use std::path::PathBuf;

use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
use tlx_eval::{Interp, InterpModel};
use tlx_front::cfg::parse_cfg;
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_sema::hir::{Expr, ExprKind, OpRef};
use tlx_sema::optimize::{confluence_symmetry_certificate, projection_lean, CheckSpec, ProofCertKind, SymGroup};
use tlx_sema::Program;

const COMPOSED_THEOREMS: &[&str] = &[
    "generators_valid",
    "generated_subgroup_sound",
    "symmetry_certificate",
    "certificate",
    "quotient_confluence_certificate",
    "optimization_correct",
    "specification_correct",
    "counterexample_lifts",
    "deadlock_preserved",
    "orbit_key_equivalent",
];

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

fn explore_counts(model: &InterpModel) -> (Outcome, u64, u64) {
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let res = explore(model, &opts);
    (res.outcome, res.stats.generated, res.stats.distinct)
}

fn verify_composed_lean(label: &str, model: &InterpModel) {
    let (kind, cert) = model.projection_certificate_with_kind().expect("expected composed Lean certificate");
    assert_eq!(kind, ProofCertKind::ConfluenceSymmetry);
    assert!(cert.contains("namespace TlxOptimization.GeneratedConfluenceSymmetry"));
    assert!(!cert.contains("sorry"));
    let standalone = projection_lean(
        &model.ip.prog,
        &model.ip.cfg,
        Some("tau-confluence-prioritization"),
        &[],
        model.view_expr(),
        Some((kind, cert)),
        model.ordered_projection(),
        model.mathematical_counter_arithmetic(),
    );
    tlx_testkit::lean::verify_standalone_if_available(label, &standalone, COMPOSED_THEOREMS);
}

#[test]
fn staged_pipeline_composes_confluence_with_full_product_symmetry() {
    let tla = std::fs::read_to_string(repo_root().join("proofs/confluence/StagedPipeline.tla")).unwrap();
    let cfg = std::fs::read_to_string(repo_root().join("proofs/confluence/StagedPipeline.cfg")).unwrap();

    let plain = load_model("StagedPlain", &tla, &cfg);
    let (plain_out, plain_gen, plain_dist) = explore_counts(&plain);
    assert!(matches!(plain_out, Outcome::Ok));

    let mut sym_only = load_model("StagedSymOnly", &tla, &cfg);
    let sym_res = autosym::apply_reductions(&mut sym_only, &ReductionOptions { noproject: true, ..Default::default() }).unwrap();
    assert!(matches!(sym_res.kind, ReductionKind::Applied { ref pipeline, symmetry: Some(_) } if pipeline.primary_projection().is_none()));
    let (sym_out, sym_gen, sym_dist) = explore_counts(&sym_only);
    assert!(matches!(sym_out, Outcome::Ok));

    let mut composed = load_model("StagedComposed", &tla, &cfg);
    let comp_res = autosym::apply_reductions(&mut composed, &ReductionOptions { optimize: true, ..Default::default() }).unwrap();
    match comp_res.kind {
        ReductionKind::Applied { pipeline, symmetry: Some(s) } => {
            let p = pipeline.primary_projection().expect("expected tau-confluence stage");
            assert_eq!(p.rule, "tau-confluence-prioritization");
            assert_eq!(s.group, "Permutations(Workers)");
        }
        other => panic!("expected composed confluence x symmetry, got {other:?}"),
    }
    assert!(composed.tau_action_count() > 0);
    let (comp_out, comp_gen, comp_dist) = explore_counts(&composed);
    assert!(matches!(comp_out, Outcome::Ok));
    assert!(comp_dist < sym_dist && sym_dist < plain_dist, "distinct: comp={comp_dist}, sym={sym_dist}, plain={plain_dist}");
    assert!(comp_gen < sym_gen && sym_gen < plain_gen, "generated: comp={comp_gen}, sym={sym_gen}, plain={plain_gen}");

    verify_composed_lean("staged-pipeline-composed", &composed);

    // Negative mutation: breaking tauGuardId symmetry must be rejected by Lean.
    let cert = composed.projection_certificate().unwrap();
    let start = cert.find("def tauGuardId ").expect("expected tauGuardId definition");
    let end = cert[start..].find("def tauGuardForms ").expect("expected tauGuardForms after tauGuardId") + start;
    let bad_guard = format!("{}def tauGuardId (i : Fin TauCount) : Nat :=\n  i.val\n{}", &cert[..start], &cert[end..]);
    assert_ne!(bad_guard, cert, "expected tauGuardId table to mutate");
    let standalone = projection_lean(
        &composed.ip.prog,
        &composed.ip.cfg,
        Some("tau-confluence-prioritization"),
        &[],
        None,
        Some((ProofCertKind::ConfluenceSymmetry, &bad_guard)),
        None,
        false,
    );
    tlx_testkit::lean::verify_mutation_rejected_if_available("staged-pipeline-asym-tau", &standalone);
}

#[test]
fn confluence_subgroup_composes_and_lifts_counterexample() {
    let tla = std::fs::read_to_string(repo_root().join("proofs/symmetry/ConfluenceSubgroup.tla")).unwrap();
    let cfg = std::fs::read_to_string(repo_root().join("proofs/symmetry/ConfluenceSubgroup.cfg")).unwrap();

    let plain = load_model("ConfSubPlain", &tla, &cfg);
    let (_, plain_gen, plain_dist) = explore_counts(&plain);

    let mut sym_only = load_model("ConfSubSymOnly", &tla, &cfg);
    let sym_res = autosym::apply_reductions(&mut sym_only, &ReductionOptions { noproject: true, ..Default::default() }).unwrap();
    assert!(matches!(sym_res.kind, ReductionKind::Applied { ref pipeline, symmetry: Some(_) } if pipeline.primary_projection().is_none()));
    let (_, sym_gen, sym_dist) = explore_counts(&sym_only);

    let mut composed = load_model("ConfSubComposed", &tla, &cfg);
    let comp_res = autosym::apply_reductions(&mut composed, &ReductionOptions { optimize: true, ..Default::default() }).unwrap();
    match comp_res.kind {
        ReductionKind::Applied { pipeline, symmetry: Some(s) } => {
            let p = pipeline.primary_projection().expect("expected tau-confluence stage");
            assert_eq!(p.rule, "tau-confluence-prioritization");
            assert!(s.group.contains("Aut("), "expected subgroup symmetry, got {}", s.group);
        }
        other => panic!("expected composed confluence x subgroup symmetry, got {other:?}"),
    }
    let (comp_out, comp_gen, comp_dist) = explore_counts(&composed);
    assert!(matches!(comp_out, Outcome::Ok));
    assert!(comp_dist < sym_dist && sym_dist < plain_dist, "distinct: comp={comp_dist}, sym={sym_dist}, plain={plain_dist}");
    assert!(comp_gen < sym_gen && sym_gen < plain_gen, "generated: comp={comp_gen}, sym={sym_gen}, plain={plain_gen}");

    verify_composed_lean("confluence-subgroup-composed", &composed);

    // Inject a safety violation (`shared < 2`) and verify counterexample lifting
    // replays step-by-step on the concrete unreduced transition system.
    let bad_tla = tla.replace("Safety == shared < 3", "Safety == shared < 2");
    assert_ne!(bad_tla, tla);
    let concrete = load_model("ConfSubBugConcrete", &bad_tla, &cfg);
    let mut buggy = load_model("ConfSubBugComposed", &bad_tla, &cfg);
    let bug_res = autosym::apply_reductions(&mut buggy, &ReductionOptions { optimize: true, ..Default::default() }).unwrap();
    assert!(matches!(bug_res.kind, ReductionKind::Applied { ref pipeline, symmetry: Some(_) } if pipeline.primary_projection().is_some()));

    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let res = explore(&buggy, &opts);
    assert!(matches!(res.outcome, Outcome::InvariantViolated(_)), "expected invariant violation, got {:?}", res.outcome);
    let trace = &res.trace;
    assert!(trace.len() >= 2, "expected multi-step counterexample trace");

    // Verify step-by-step validity on the unreduced concrete model.
    let mut inits = Vec::new();
    concrete.init_states(&mut |s| inits.push(s)).expect("concrete initial states");
    assert!(inits.iter().any(|s| s.vals == trace[0].state.vals), "trace start is not a concrete initial state");
    for pair in trace.windows(2) {
        let mut nexts = Vec::new();
        concrete
            .successors(&pair[0].state, &mut |u, a| {
                nexts.push((u, a));
                true
            })
            .expect("concrete successors");
        assert!(nexts.iter().any(|(u, _)| u.vals == pair[1].state.vals), "lifted counterexample transition is not a valid concrete step");
    }
    let last = &trace.last().unwrap().state;
    assert!(
        concrete.check_invariants(last).expect("check concrete invariants").is_some(),
        "final lifted state must violate a concrete invariant"
    );
}

const SLUSH_RING_TLA: &str = include_str!("../../tlx-cli/tests/fixtures/confluence_sym/SlushRing.tla");
const SLUSH_RING_CFG: &str = include_str!("../../tlx-cli/tests/fixtures/confluence_sym/SlushRing.cfg");

#[test]
fn slush_like_coupled_three_sort_ring_composes_and_verifies_lean() {
    let tla = SLUSH_RING_TLA;

    let plain = load_model("SlushRingPlain", tla, SLUSH_RING_CFG);
    let (plain_out, plain_gen, plain_dist) = explore_counts(&plain);
    assert!(matches!(plain_out, Outcome::Ok));

    let mut composed = load_model("SlushRingComp", tla, SLUSH_RING_CFG);
    let comp_res = autosym::apply_reductions(&mut composed, &ReductionOptions { optimize: true, ..Default::default() }).unwrap();
    match comp_res.kind {
        ReductionKind::Applied { pipeline, symmetry: Some(s) } => {
            let p = pipeline.primary_projection().expect("expected tau-confluence stage");
            assert_eq!(p.rule, "tau-confluence-prioritization");
            assert!(s.group.contains("Aut("), "expected 3-sort ring/color subgroup, got {}", s.group);
        }
        other => panic!("expected composed 3-sort ring x confluence, got {other:?}"),
    }
    let (comp_out, comp_gen, comp_dist) = explore_counts(&composed);
    assert!(matches!(comp_out, Outcome::Ok));
    assert!(comp_dist < plain_dist && comp_gen < plain_gen, "comp=({comp_gen},{comp_dist}), plain=({plain_gen},{plain_dist})");
    verify_composed_lean("slush-ring-composed", &composed);
}

#[test]
fn syntactic_perturbation_invariance_composes_and_verifies_lean() {
    // 1. 2 workers, 1-based counter arithmetic (`1..3`), reversed inequality (`1 < quota[w]`),
    //    and helper-parameterized tau operator `Step(w, k)`.
    let tla_helper_1based = r#"---- MODULE PerturbOne ----
EXTENDS Naturals
CONSTANTS Workers
VARIABLES pc, quota, shared

Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ quota = [w \in Workers |-> 3]
  /\ shared = 0

Step(w, delta) ==
  /\ pc[w] = "prep"
  /\ 1 < quota[w]
  /\ quota' = [quota EXCEPT ![w] = quota[w] - delta]
  /\ pc' = [pc EXCEPT ![w] = IF quota[w] - delta = 1 THEN "ready" ELSE "prep"]
  /\ UNCHANGED shared

Commit(w) ==
  /\ pc[w] = "ready"
  /\ shared' = (shared + 1) % 2
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ quota' = [quota EXCEPT ![w] = 3]

Next == \E w \in Workers : Step(w, 1) \/ Commit(w)

TypeOK ==
  /\ pc \in [Workers -> {"prep", "ready"}]
  /\ quota \in [Workers -> Nat]
  /\ shared \in 0..1

Safety == shared < 2
====
"#;

    // 2. 0-based counter (`0..2`), standard inequality (`quota[w] > 0`), direct Prep/Drain.
    let tla_0based = r#"---- MODULE PerturbZero ----
EXTENDS Naturals
CONSTANTS Workers
VARIABLES pc, quota, shared

Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ quota = [w \in Workers |-> 2]
  /\ shared = 0

Step(w, delta) ==
  /\ pc[w] = "prep"
  /\ quota[w] > 0
  /\ quota' = [quota EXCEPT ![w] = quota[w] - delta]
  /\ pc' = [pc EXCEPT ![w] = IF quota[w] - delta = 0 THEN "ready" ELSE "prep"]
  /\ UNCHANGED shared

Commit(w) ==
  /\ pc[w] = "ready"
  /\ shared' = (shared + 1) % 2
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ quota' = [quota EXCEPT ![w] = 2]

Next == \E w \in Workers : Step(w, 1) \/ Commit(w)

TypeOK ==
  /\ pc \in [Workers -> {"prep", "ready"}]
  /\ quota \in [Workers -> Nat]
  /\ shared \in 0..1

Safety == shared < 2
====
"#;

    for (label, tla, cfg) in [
        (
            "perturb-2w-1based-rev-helper",
            tla_helper_1based,
            "CONSTANTS\n  Workers = {w1, w2}\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  Safety\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "perturb-3w-1based-rev-helper",
            tla_helper_1based,
            "CONSTANTS\n  Workers = {w1, w2, w3}\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  Safety\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "perturb-2w-0based",
            tla_0based,
            "CONSTANTS\n  Workers = {w1, w2}\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  Safety\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "perturb-3w-0based",
            tla_0based,
            "CONSTANTS\n  Workers = {w1, w2, w3}\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  Safety\nCHECK_DEADLOCK FALSE\n",
        ),
    ] {
        let plain = load_model(label, tla, cfg);
        let (_, _, plain_dist) = explore_counts(&plain);

        let mut composed = load_model(label, tla, cfg);
        let res = autosym::apply_reductions(&mut composed, &ReductionOptions { optimize: true, ..Default::default() }).unwrap();
        match res.kind {
            ReductionKind::Applied { pipeline, symmetry: Some(s) } => {
                let p = pipeline.primary_projection().expect("expected tau-confluence stage");
                assert_eq!(p.rule, "tau-confluence-prioritization", "{label}");
                assert_eq!(s.group, "Permutations(Workers)", "{label}");
            }
            other => panic!("{label}: expected composed confluence x symmetry, got {other:?}"),
        }
        let (out, _, comp_dist) = explore_counts(&composed);
        assert!(matches!(out, Outcome::Ok), "{label}");
        assert!(comp_dist < plain_dist, "{label}: {comp_dist} vs {plain_dist}");
        verify_composed_lean(label, &composed);
    }
}

#[test]
fn asymmetric_tau_prioritization_fails_closed_in_certificate_builder() {
    let tla = r#"---- MODULE AsymTau ----
EXTENDS Naturals
CONSTANTS Workers
VARIABLES pc, shared
Init == pc = [w \in Workers |-> "prep"] /\ shared = 0
Prep(w) == pc[w] = "prep" /\ pc' = [pc EXCEPT ![w] = "ready"] /\ UNCHANGED shared
Commit(w) == pc[w] = "ready" /\ shared' = (shared + 1) % 2 /\ pc' = [pc EXCEPT ![w] = "prep"]
Next == \E w \in Workers : Prep(w) \/ Commit(w)
Inv == shared < 2
====
"#;
    let cfg = "CONSTANTS\n  Workers = {w1, w2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mut model = load_model("AsymTau", tla, cfg);
    assert!(model.apply_confluence().is_some());
    assert_eq!(model.tau_action_count(), 2);

    let prog = &model.ip.prog;
    let next_id = model.ip.root_def("Next").expect("missing Next");
    let next_expr = Expr::new(ExprKind::Apply { op: OpRef::Def(next_id), args: vec![] }, prog.defs[next_id.idx()].span);
    let inv_id = model.ip.root_def("Inv").expect("missing Inv");
    let inv_expr = Expr::new(ExprKind::Apply { op: OpRef::Def(inv_id), args: vec![] }, prog.defs[inv_id.idx()].span);

    let inputs = model.confluence_action_inputs().expect("action inputs");
    let groups = [SymGroup::model(vec!["w1".into(), "w2".into()])];

    // Symmetric `tau_count = 2` certifies cleanly.
    let ok = confluence_symmetry_certificate(
        prog,
        &model.ip.cfg,
        model.init_expr(),
        &next_expr,
        &inputs,
        2,
        CheckSpec::invariants_only(std::slice::from_ref(&inv_expr)),
        &groups,
        None,
    );
    assert!(ok.is_some(), "symmetric tau_count=2 must certify");

    // Asymmetric `tau_count = 1` (prioritizing only w1's Prep under Permutations({w1, w2}))
    // MUST fail closed (`None`).
    let bad = confluence_symmetry_certificate(
        prog,
        &model.ip.cfg,
        model.init_expr(),
        &next_expr,
        &inputs,
        1,
        CheckSpec::invariants_only(std::slice::from_ref(&inv_expr)),
        &groups,
        None,
    );
    assert!(bad.is_none(), "asymmetric tau_count=1 must fail closed");
}

#[test]
fn unequal_phase_domains_exclude_padded_indices_from_init_and_witnesses() {
    let tla = r#"---- MODULE UnequalPhases ----
EXTENDS Naturals

CONSTANTS Workers
VARIABLES pc, quota, shared, mode

Init ==
  /\ pc = [w \in Workers |-> "prep"]
  /\ quota = [w \in Workers |-> 2]
  /\ mode = "a"
  /\ shared = 0

Prep(w) ==
  /\ pc[w] = "prep"
  /\ pc' = [pc EXCEPT ![w] = "ready"]
  /\ UNCHANGED <<quota, shared, mode>>

Drain(w) ==
  /\ pc[w] = "ready"
  /\ quota[w] > 0
  /\ quota' = [quota EXCEPT ![w] = quota[w] - 1]
  /\ UNCHANGED <<pc, shared, mode>>

Commit(w) ==
  /\ pc[w] = "ready"
  /\ quota[w] = 0
  /\ mode' = IF mode = "a" THEN "b" ELSE IF mode = "b" THEN "c" ELSE "a"
  /\ shared' = (shared + 1) % 3
  /\ pc' = [pc EXCEPT ![w] = "prep"]
  /\ quota' = [quota EXCEPT ![w] = 2]

Next == \E w \in Workers : Prep(w) \/ Drain(w) \/ Commit(w)

TypeOK ==
  /\ pc \in [Workers -> {"prep", "ready"}]
  /\ quota \in [Workers -> Nat]
  /\ shared \in 0..2

Safety == shared < 3 /\ mode \in {"a", "b", "c"}
====
"#;
    let cfg = "CONSTANTS\n  Workers = {w1, w2, w3}\nINIT Init\nNEXT Next\nINVARIANTS\n  TypeOK\n  Safety\nCHECK_DEADLOCK TRUE\n";
    let dl_opts = Options { workers: 1, check_deadlock: true, ..Options::default() };

    let plain = load_model("UnequalPlain", tla, cfg);
    let plain_res = explore(&plain, &dl_opts);
    assert!(matches!(plain_res.outcome, Outcome::Ok), "plain search must be deadlock-free: {:?}", plain_res.outcome);

    let mut composed = load_model("UnequalComp", tla, cfg);
    let res = autosym::apply_reductions(&mut composed, &ReductionOptions { optimize: true, ..Default::default() }).unwrap();
    match res.kind {
        ReductionKind::Applied { pipeline, symmetry: Some(s) } => {
            let p = pipeline.primary_projection().expect("expected tau-confluence stage");
            assert_eq!(p.rule, "tau-confluence-prioritization");
            assert_eq!(s.group, "Permutations(Workers)");
        }
        other => panic!("expected composed confluence x symmetry, got {other:?}"),
    }
    let comp_res = explore(&composed, &dl_opts);
    assert!(matches!(comp_res.outcome, Outcome::Ok), "composed search must be deadlock-free: {:?}", comp_res.outcome);
    assert!(comp_res.stats.distinct < plain_res.stats.distinct);

    let cert = composed.projection_certificate().expect("expected composed certificate");
    assert!(cert.contains("def phaseAtomId (i : Fin PCount) (ph : Fin PhaseCount) : Option Nat :="));
    assert!(cert.contains("theorem phase_slots_valid : phaseSlotsValidOk slotSpec phaseAtomId = true := by decide"));
    let pa_start = cert.find("def phaseAtomId").expect("phaseAtomId block");
    let pa_end = cert[pa_start..].find("def initForm").expect("initForm after phaseAtomId");
    let phase_atom_block = &cert[pa_start..pa_start + pa_end];
    assert!(
        !phase_atom_block.contains("| 0, 2 =>"),
        "2-phase worker slot 0 must not assign an atom to padded index 2:\n{phase_atom_block}"
    );

    // Verify both standard composed theorems AND that the padded witness state
    // (worker phase slots set to padded index 2) is rejected by both
    // `(before sem).initial` and `(model sem).toSlotModel.actGuard`.
    let mut standalone = projection_lean(
        &composed.ip.prog,
        &composed.ip.cfg,
        Some("tau-confluence-prioritization"),
        &[],
        composed.view_expr(),
        Some((ProofCertKind::ConfluenceSymmetry, cert)),
        composed.ordered_projection(),
        composed.mathematical_counter_arithmetic(),
    );
    standalone.push_str(
        "\nnamespace TlxOptimization.GeneratedConfluenceSymmetry\n\
         open TlxOptimization EquivRule ConfluenceSymRule\n\
         noncomputable section PaddedWitnessCheck\n\
         variable {A : Type} [HasNatAtom A] (sem : Semantics A)\n\
         def paddedWitness : SlotState groupSizes A PCount PhaseCount DCount NCount SCount :=\n\
         \x20 (fun i => if i.val < 3 then ⟨2, by decide⟩ else ⟨0, by decide⟩,\n\
         \x20  fun _ => Val.err,\n\
         \x20  fun k => if k.val < 3 then 2 else 0,\n\
         \x20  fun _ => SetVal.empty)\n\
         theorem padded_witness_not_initial : ¬ (before sem).initial (paddedWitness (A := A)) := by\n\
         \x20 rintro ⟨hvalid, _⟩\n\
         \x20 have h0 := hvalid ⟨0, by decide⟩\n\
         \x20 simp [model, paddedWitness, phaseAtomId] at h0\n\
         theorem padded_witness_not_act_witness (a : Fin ActCount) (ms) :\n\
         \x20 ¬ (model sem).toSlotModel.actGuard a (paddedWitness (A := A), []) ms := by\n\
         \x20 rintro ⟨hvalid, _⟩\n\
         \x20 have h0 := hvalid ⟨0, by decide⟩\n\
         \x20 simp [model, paddedWitness, phaseAtomId] at h0\n\
         #print axioms padded_witness_not_initial\n\
         #print axioms padded_witness_not_act_witness\n\
         end PaddedWitnessCheck\n\
         end TlxOptimization.GeneratedConfluenceSymmetry\n",
    );
    let mut expected: Vec<&str> = COMPOSED_THEOREMS.to_vec();
    expected.extend(["padded_witness_not_initial", "padded_witness_not_act_witness"]);
    tlx_testkit::lean::verify_standalone_if_available("unequal-phase-padded-witness", &standalone, &expected);
}

#[test]
fn constrained_set_clock_composes_declared_and_int_scalarset_and_verifies_lean() {
    let tla = std::fs::read_to_string(repo_root().join("proofs/confluence/ConstrainedSetClock.tla")).unwrap();
    let decl_cfg = std::fs::read_to_string(repo_root().join("proofs/confluence/ConstrainedSetClock.cfg")).unwrap();
    let int_1_cfg = "CONSTANTS\n  Proc = {1, 2, 3}\n  MaxClock = 1\nINIT Init\nNEXT Next\nCONSTRAINT ClockConstraint\nACTION_CONSTRAINT StepConstraint\nPROPERTY StepProp\nINVARIANTS\n  TypeOK\n  ClockBounded\nCHECK_DEADLOCK FALSE\n";
    let int_0_cfg = "CONSTANTS\n  Proc = {0, 1, 2}\n  MaxClock = 1\nINIT Init\nNEXT Next\nCONSTRAINT ClockConstraint\nACTION_CONSTRAINT StepConstraint\nPROPERTY StepProp\nINVARIANTS\n  TypeOK\n  ClockBounded\nCHECK_DEADLOCK FALSE\n";

    let int_10_cfg = "CONSTANTS\n  Proc = {10, 11, 12}\n  MaxClock = 1\nINIT Init\nNEXT Next\nCONSTRAINT ClockConstraint\nACTION_CONSTRAINT StepConstraint\nPROPERTY StepProp\nINVARIANTS\n  TypeOK\n  ClockBounded\nCHECK_DEADLOCK FALSE\n";

    let mut expected_counts = None;
    let mut models_to_verify = Vec::new();
    for (tag, cfg, is_int) in [
        ("csc-decl", decl_cfg.as_str(), false),
        ("csc-int-1", int_1_cfg, true),
        ("csc-int-0", int_0_cfg, true),
        ("csc-int-10", int_10_cfg, true),
    ] {
        let mut model = load_model(tag, &tla, cfg);
        let res = autosym::apply_reductions(&mut model, &ReductionOptions { optimize: true, ..Default::default() }).unwrap();
        match res.kind {
            ReductionKind::Applied { pipeline, symmetry: Some(s) } => {
                let p = pipeline.primary_projection().unwrap_or_else(|| panic!("{tag}: expected tau-confluence stage"));
                assert_eq!(p.rule, "tau-confluence-prioritization", "{tag}");
                assert!(s.group.contains("Proc"), "{tag}: unexpected group {}", s.group);
            }
            other => panic!("{tag}: expected composed confluence x symmetry, got {other:?}; notes={:?}", res.report.stats_lines),
        }
        let (out, gen, dist) = explore_counts(&model);
        assert!(matches!(out, Outcome::Ok), "{tag}: {out:?}");
        if let Some(prev) = expected_counts {
            assert_eq!((gen, dist), prev, "{tag}: counts must match");
        } else {
            expected_counts = Some((gen, dist));
        }
        // Verify Lean on declared SYMMETRY (`csc-decl`) and 0-based Int scalarset (`csc-int-0`,
        // which exercises `lowered_consts` + `sorts_valid` + `ConstrainedSystem`).
        if matches!(tag, "csc-decl" | "csc-int-0") {
            models_to_verify.push((tag, is_int, model));
        } else {
            let (kind, cert) = model.projection_certificate_with_kind().expect("expected composed Lean certificate");
            assert_eq!(kind, ProofCertKind::ConfluenceSymmetry, "{tag}");
            assert!(cert.contains("theorem sorts_valid :"), "{tag}");
            assert!(!cert.contains("sorry"), "{tag}");
        }
    }
    for (tag, is_int, model) in models_to_verify {
        let (kind, cert) = model.projection_certificate_with_kind().expect("expected composed Lean certificate");
        assert_eq!(kind, ProofCertKind::ConfluenceSymmetry, "{tag}");
        assert!(cert.contains("theorem constrained_optimization_correct"), "{tag}");
        assert!(cert.contains("theorem symmetry_constrained_certificate"), "{tag}");
        if is_int {
            assert!(cert.contains("theorem sorts_valid :"), "{tag}");
        }
        let standalone = projection_lean(
            &model.ip.prog,
            &model.ip.cfg,
            Some("tau-confluence-prioritization"),
            &[],
            model.view_expr(),
            Some((kind, cert)),
            model.ordered_projection(),
            model.mathematical_counter_arithmetic(),
        );
        let mut thms: Vec<&str> = vec![
            "generators_valid",
            "generated_subgroup_sound",
            "symmetry_constrained_certificate",
            "constrained_certificate",
            "quotient_confluence_certificate",
            "constrained_optimization_correct",
            "constrained_init_counterexample_lifts",
            "constrained_step_counterexample_lifts",
            "admitted_deadlock_preserved",
            "orbit_key_equivalent",
        ];
        if is_int {
            thms.push("sorts_valid");
        }
        tlx_testkit::lean::verify_standalone_if_available(tag, &standalone, &thms);
    }
}

//! End-to-end runtime, parity, counterexample-lifting, and soundness tests for:
//! - Part A: Keyed functional-dependency `CHOOSE` symmetry (`GeneratedKeyedChooseSymmetry`)
//! - Part B: Sequential `tau-confluence-prioritization` × certified symmetry (`GeneratedConfluenceSymmetry`).

use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
use tlx_eval::model::symcheck;
use tlx_eval::{Interp, InterpModel};
use tlx_runtime::{explore, Model, Options, Outcome, TraceStep};
use tlx_sema::Program;

fn load(name: &str, src: &str, cfg: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::new("tlxt228-eval");
    let path = dir.write(&format!("{name}.tla"), src);
    let prog = Program::load(&path, &[]).unwrap_or_else(|es| panic!("{es:?}"));
    let parsed = tlx_front::cfg::parse_cfg(cfg).unwrap();
    Interp::new(prog, parsed).and_then(InterpModel::new).unwrap_or_else(|e| panic!("{}", e.message))
}

fn run_bfs(model: &InterpModel) -> (Outcome, Vec<TraceStep<tlx_eval::model::State>>, u64, u64) {
    let opts = Options { workers: 1, ..Options::default() };
    let rep = explore(model, &opts);
    (rep.outcome, rep.trace, rep.stats.distinct, rep.stats.generated)
}

/// Replay a concrete error trace on an unreduced model to prove counterexample
/// lifting preserves real concrete reachability and the invariant violation.
fn verify_trace_on_concrete(plain: &InterpModel, trace: &[TraceStep<tlx_eval::model::State>]) {
    assert!(!trace.is_empty(), "counterexample trace must be non-empty");
    let mut inits = Vec::new();
    plain
        .init_states_until(&mut |s| {
            inits.push(s.vals);
            true
        })
        .unwrap();
    assert!(inits.iter().any(|v| *v == trace[0].state.vals), "trace initial state is not a concrete Init state");
    for win in trace.windows(2) {
        let mut found = false;
        plain
            .successors(&win[0].state, &mut |t, _| {
                if t.vals == win[1].state.vals {
                    found = true;
                    return false;
                }
                true
            })
            .unwrap();
        assert!(found, "trace step is not a valid concrete Next transition");
    }
    let last = &trace.last().unwrap().state;
    assert!(Model::check_invariants(plain, last).unwrap().is_some(), "final trace state does not violate any concrete invariant");
}

fn unwrap_applied(out: autosym::ReductionOutcome) -> (Option<autosym::ProjectionApplied>, Option<autosym::Applied>) {
    match out.kind {
        ReductionKind::Applied { projection, symmetry } => (projection, symmetry),
        other => panic!("expected ReductionKind::Applied, got {other:?}"),
    }
}

#[test]
fn keyed_fd_choose_runtime_reduction_and_counterexample_lifting() {
    let spec = include_str!("../../../proofs/symmetry/KeyedFdChoose.tla");
    let cfg = include_str!("../../../proofs/symmetry/KeyedFdChoose.cfg");

    let plain = load("KeyedFdChoose", spec, cfg);
    let (plain_out, _, plain_distinct, _) = run_bfs(&plain);
    assert_eq!(plain_out, Outcome::Ok);

    let mut reduced = load("KeyedFdChoose", spec, cfg);
    let (_, sym) =
        unwrap_applied(autosym::apply_reductions(&mut reduced, &ReductionOptions::default()).expect("autosym cross-check must pass"));
    let sym = sym.expect("KeyedFdChoose must install automatic symmetry");
    assert_eq!(sym.group, "Permutations(RM) x Permutations(Acceptor)");
    assert!(
        reduced.projection_certificate().is_some_and(|c| c.contains("GeneratedKeyedChooseSymmetry")),
        "expected GeneratedKeyedChooseSymmetry certificate"
    );

    let (red_out, _, red_distinct, _) = run_bfs(&reduced);
    assert_eq!(red_out, Outcome::Ok);
    assert!(red_distinct * 6 < plain_distinct, "expected >6x symmetry reduction: plain={plain_distinct}, reduced={red_distinct}");

    // Counterexample lifting: add a violated safety invariant and verify the
    // lifted trace replays cleanly on the unreduced concrete model.
    let buggy_spec = spec.replace(
        "Consistent ==\n    \\A m1, m2 \\in msgs :\n        (m1.type = \"phase2a\" /\\ m2.type = \"phase2a\" /\\ m1.ins = m2.ins /\\ m1.bal = m2.bal) => m1.val = m2.val",
        "Consistent ==\n    ~\\E m \\in msgs : m.type = \"phase2a\"",
    );
    let plain_buggy = load("KeyedFdChoose", &buggy_spec, cfg);
    let mut red_buggy = load("KeyedFdChoose", &buggy_spec, cfg);
    let (_, sym_buggy) = unwrap_applied(autosym::apply_reductions(&mut red_buggy, &ReductionOptions::default()).expect("cross-check"));
    assert_eq!(sym_buggy.expect("buggy invariant must still certify").group, "Permutations(RM) x Permutations(Acceptor)");
    let (bug_out, trace, _, _) = run_bfs(&red_buggy);
    assert!(matches!(bug_out, Outcome::InvariantViolated(_)), "expected invariant counterexample, got {bug_out:?}");
    verify_trace_on_concrete(&plain_buggy, &trace);
}

#[test]
fn confluence_x_full_product_symmetry_composes_and_reduces() {
    let spec = include_str!("../../../proofs/confluence/StagedPipeline.tla");
    let cfg = include_str!("../../../proofs/confluence/StagedPipeline.cfg");

    let plain = load("StagedPipeline", spec, cfg);
    let (plain_out, _, plain_distinct, plain_gen) = run_bfs(&plain);
    assert_eq!(plain_out, Outcome::Ok);

    // Symmetry-only baseline (`noproject: true`).
    let mut sym_only = load("StagedPipeline", spec, cfg);
    let (_, sym_base) = unwrap_applied(
        autosym::apply_reductions(&mut sym_only, &ReductionOptions { noproject: true, ..ReductionOptions::default() }).unwrap(),
    );
    assert_eq!(sym_base.unwrap().group, "Permutations(Workers)");
    let (_, _, sym_distinct, sym_gen) = run_bfs(&sym_only);

    // Composed: tau-confluence-prioritization + Permutations(Workers).
    let mut composed = load("StagedPipeline", spec, cfg);
    let (proj, sym) = unwrap_applied(
        autosym::apply_reductions(&mut composed, &ReductionOptions { optimize: true, ..ReductionOptions::default() })
            .expect("cross-check must pass"),
    );
    let proj = proj.expect("StagedPipeline must apply confluence");
    assert_eq!(proj.rule, "tau-confluence-prioritization");
    assert!(!proj.omitted.is_empty());
    let sym = sym.expect("StagedPipeline must compose confluence with Permutations(Workers)");
    assert_eq!(sym.group, "Permutations(Workers)");
    assert!(
        composed.projection_certificate().is_some_and(|c| c.contains("GeneratedConfluenceSymmetry")),
        "expected GeneratedConfluenceSymmetry certificate"
    );

    let (comp_out, _, comp_distinct, comp_gen) = run_bfs(&composed);
    assert_eq!(comp_out, Outcome::Ok);
    assert!(comp_distinct < sym_distinct, "composed distinct ({comp_distinct}) must beat sym-only ({sym_distinct})");
    assert!(comp_gen < sym_gen, "composed generated ({comp_gen}) must beat sym-only ({sym_gen})");
    assert!(comp_distinct < plain_distinct && comp_gen < plain_gen);
}

#[test]
fn confluence_x_coupled_subgroup_symmetry_composes_and_lifts_counterexample() {
    let spec = include_str!("../../../proofs/symmetry/ConfluenceSubgroup.tla");
    let cfg = include_str!("../../../proofs/symmetry/ConfluenceSubgroup.cfg");

    // Symmetry-only baseline (`noproject: true`).
    let mut sym_only = load("ConfluenceSubgroup", spec, cfg);
    let (_, sym_base) = unwrap_applied(
        autosym::apply_reductions(&mut sym_only, &ReductionOptions { noproject: true, ..ReductionOptions::default() }).unwrap(),
    );
    assert!(sym_base.unwrap().group.starts_with("Aut("));
    let (_, _, sym_distinct, sym_gen) = run_bfs(&sym_only);

    // Composed: tau-confluence-prioritization + coupled subgroup symmetry (default mode!).
    let mut composed = load("ConfluenceSubgroup", spec, cfg);
    let (proj, sym) =
        unwrap_applied(autosym::apply_reductions(&mut composed, &ReductionOptions::default()).expect("cross-check must pass"));
    let proj = proj.expect("ConfluenceSubgroup must apply confluence in default mode");
    assert_eq!(proj.rule, "tau-confluence-prioritization");
    assert_eq!(composed.tau_action_count(), 3);
    let sym = sym.expect("ConfluenceSubgroup must compose confluence with coupled subgroup");
    assert!(sym.group.starts_with("Aut("), "got {}", sym.group);
    assert!(
        composed.projection_certificate().is_some_and(|c| c.contains("GeneratedConfluenceSymmetry")),
        "expected GeneratedConfluenceSymmetry certificate"
    );

    let (comp_out, _, comp_distinct, comp_gen) = run_bfs(&composed);
    assert_eq!(comp_out, Outcome::Ok);
    assert!(comp_distinct < sym_distinct, "composed distinct ({comp_distinct}) must beat sym-only ({sym_distinct})");
    assert!(comp_gen < sym_gen, "composed generated ({comp_gen}) must beat sym-only ({sym_gen})");

    // Counterexample lifting on composed Confluence × Subgroup symmetry.
    let buggy_spec = spec.replace("Safety == shared < 3", "Safety == shared < 2");
    let plain_buggy = load("ConfluenceSubgroup", &buggy_spec, cfg);
    let mut comp_buggy = load("ConfluenceSubgroup", &buggy_spec, cfg);
    let (proj_b, sym_b) = unwrap_applied(autosym::apply_reductions(&mut comp_buggy, &ReductionOptions::default()).unwrap());
    assert!(proj_b.is_some() && sym_b.is_some());
    let (bug_out, trace, _, _) = run_bfs(&comp_buggy);
    assert!(matches!(bug_out, Outcome::InvariantViolated(_)), "expected invariant counterexample, got {bug_out:?}");
    verify_trace_on_concrete(&plain_buggy, &trace);
}

#[test]
fn asymmetric_tau_prioritization_does_not_compose_with_full_symmetry() {
    // Spec where only `l1` has a local `tau` step while `l2`, `l3` do not:
    // `Permutations(Loop)` MUST NOT compose with asymmetric tau prioritization!
    let spec = r#"---- MODULE AsymTau ----
EXTENDS Naturals
CONSTANTS Loop, l1
VARIABLES pc, shared
Init ==
    /\ pc = [l \in Loop |-> "start"]
    /\ shared = 0
PrepOnlyL1 ==
    /\ pc[l1] = "start"
    /\ pc' = [pc EXCEPT ![l1] = "ready"]
    /\ UNCHANGED shared
StepOther(l) ==
    /\ pc[l] = "start"
    /\ pc' = [pc EXCEPT ![l] = "ready"]
    /\ shared' = (shared + 1) % 3
Commit(l) ==
    /\ pc[l] = "ready"
    /\ shared' = (shared + 1) % 3
    /\ pc' = [pc EXCEPT ![l] = "start"]
Next ==
    \/ PrepOnlyL1
    \/ (\E l \in Loop \ {l1} : StepOther(l))
    \/ (\E l \in Loop : Commit(l))
TypeOK == pc \in [Loop -> {"start", "ready"}] /\ shared \in 0..2
Safety == shared < 3
====
"#;
    let cfg = "CONSTANTS\n  Loop = {l1, l2, l3}\n  l1 = l1\nINIT Init\nNEXT Next\nINVARIANTS TypeOK Safety\nCHECK_DEADLOCK FALSE\n";

    let mut m = load("AsymTau", spec, cfg);
    assert!(m.apply_confluence().is_some(), "PrepOnlyL1 should qualify for standalone confluence");
    assert_eq!(m.tau_action_count(), 1);

    let full_loop = vec![tlx_sema::optimize::SymGroup::model(vec!["l1".into(), "l2".into(), "l3".into()])];
    assert!(
        m.symmetry_certificate(&full_loop).is_none(),
        "asymmetric tau prioritization (only l1) must NOT certify with Permutations(Loop)"
    );

    let mv = |s: &str| tlx_value::SymAtom::Model(tlx_value::Sym::new(s));
    let swap_l1_l2 = vec![std::collections::HashMap::from([
        (mv("l1"), tlx_value::Value::ModelValue(tlx_value::Sym::new("l2"))),
        (mv("l2"), tlx_value::Value::ModelValue(tlx_value::Sym::new("l1"))),
    ])];
    let rep = symcheck::check_perms(&m, swap_l1_l2, &symcheck::Bounds::default()).unwrap();
    assert!(rep.witness.is_some(), "symcheck must reject swapping tau-prioritized l1 with non-tau l2");

    // Even when `Init`/`Next` are fully symmetric under `Permutations(Workers)`,
    // claiming an asymmetric subset `tau_count = 1` (instead of all 3) MUST fail closed!
    let sym_spec = include_str!("../../../proofs/confluence/StagedPipeline.tla");
    let sym_cfg = include_str!("../../../proofs/confluence/StagedPipeline.cfg");
    let dir = tlx_testkit::TempDir::new("tlxt228-asym-direct");
    let path = dir.write("StagedPipeline.tla", sym_spec);
    let mut prog = Program::load(&path, &[]).unwrap();
    prog.resolve_all_root();
    let parsed = tlx_front::cfg::parse_cfg(sym_cfg).unwrap();
    let mut root_expr = |root: &str| {
        let Some(tlx_sema::hir::RootSymbol::Def(id)) = prog.lookup_root(root) else { panic!("missing {root}") };
        tlx_sema::hir::Expr::new(
            tlx_sema::hir::ExprKind::Apply { op: tlx_sema::hir::OpRef::Def(id), args: vec![] },
            prog.defs[id.idx()].span,
        )
    };
    let init = root_expr("Init");
    let next = root_expr("Next");
    let invs = [root_expr("TypeOK"), root_expr("Safety")];
    let workers = vec![tlx_sema::optimize::SymGroup::model(vec!["w1".into(), "w2".into(), "w3".into()])];
    // Build a manual 2-action asymmetric list where only w1's Prep is listed as tau (tau_count=1).
    let sym_m = load("StagedPipeline", sym_spec, sym_cfg);
    let dummy_inputs: Vec<_> = sym_m
        .actions()
        .iter()
        .enumerate()
        .map(|(i, a)| tlx_sema::optimize::ConfluenceActionInput { name: format!("act{i}"), expr: a.expr.clone(), bindings: Vec::new() })
        .collect();
    assert!(
        tlx_sema::optimize::confluence_symmetry_certificate(
            &prog,
            &parsed,
            &init,
            &next,
            &dummy_inputs,
            1,
            tlx_sema::optimize::CheckSpec::invariants_only(&invs),
            &workers,
            None,
        )
        .is_none(),
        "asymmetric tau_count=1 must fail closed under Permutations(Workers)"
    );
}

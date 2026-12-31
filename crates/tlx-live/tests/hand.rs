//! Hand-made liveness scenarios.

use crate::common::*;
use tlx_live::{check_lasso, Fairness, Graph, Lasso, Ltl};

fn violated(g: &Graph, prop: &Ltl, fair: &[Fairness]) -> Lasso {
    let l = check_lasso(g, prop, fair).expect("not exhausted").expect_err("expected a violation");
    if let Some(err) = lasso_error(g, prop, fair, &l) {
        panic!("invalid counterexample {l:?}: {err}");
    }
    l
}

fn holds(g: &Graph, prop: &Ltl, fair: &[Fairness]) {
    if let Err(l) = check_lasso(g, prop, fair).expect("not exhausted") {
        panic!("unexpected counterexample {l:?}");
    }
    assert!(brute_force(g, prop, fair, 6).is_none());
}

// State atoms: 0 = p, 1 = ENABLED A. Action atom 0 = A.
// 0 --A--> 1, p holds in 1.
fn eventually_graph() -> Graph {
    graph(&[0], &[0b10, 0b01], &[(0, 1, 0b1)], true)
}

#[test]
fn eventually_violated_by_stuttering() {
    let g = eventually_graph();
    let l = violated(&g, &eventually(st(0)), &[]);
    assert!(l.prefix.is_empty());
    assert_eq!(l.cycle.len(), 1);
    assert_eq!(l.cycle[0].0, 0);
}

#[test]
fn eventually_holds_under_weak_fairness() {
    let g = eventually_graph();
    holds(&g, &eventually(st(0)), &[wf(1, 0)]);
    // Fairness of an unrelated action does not help.
    violated(&g, &eventually(st(0)), &[wf(2, 1)]);
}

#[test]
fn partial_frontier_has_no_fair_stuttering_behavior() {
    // At 0 the progress action is enabled. Its target has not been expanded.
    let g = graph(&[0], &[0b10, 0], &[(0, 0, 0), (0, 1, 1)], false);
    let property = eventually(st(0));
    let fair = [wf(1, 0)];
    assert!(tlx_live::check_lasso_csr(&tlx_live::Csr::from_graph(&g), &property, &fair).expect("not exhausted").is_ok());
    // As soon as the target is expanded and admits stuttering without fairness
    // obligations, the same property has a real lasso.
    let closed = graph(&[0], &[0b10, 0], &[(0, 1, 1)], true);
    violated(&closed, &property, &fair);
}

#[test]
fn trivial_properties() {
    let g = eventually_graph();
    holds(&g, &Ltl::True, &[]);
    violated(&g, &Ltl::False, &[]);
    holds(&g, &always(Ltl::True), &[]);
    violated(&g, &eventually(Ltl::False), &[]);
}

// Two states toggling: 0 --A--> 1 --B--> 0; p in 1. Atoms: state 0 = p,
// 1 = ENABLED A (in 0), 2 = ENABLED B (in 1); action 0 = A, 1 = B.
fn toggle_graph() -> Graph {
    graph(&[0], &[0b010, 0b101], &[(0, 1, 0b01), (1, 0, 0b10)], true)
}

#[test]
fn infinitely_often() {
    let g = toggle_graph();
    let p = always(eventually(st(0)));
    violated(&g, &p, &[]);
    violated(&g, &p, &[wf(2, 1)]);
    holds(&g, &p, &[wf(1, 0)]);
    holds(&g, &p, &[wf(1, 0), wf(2, 1)]);
    // Infinitely often not p needs B to be fair as well.
    let np = always(eventually(not(st(0))));
    violated(&g, &np, &[wf(1, 0)]);
    holds(&g, &np, &[wf(1, 0), wf(2, 1)]);
}

#[test]
fn eventually_always() {
    let g = toggle_graph();
    let p = eventually(always(st(0)));
    let l = violated(&g, &p, &[wf(1, 0), wf(2, 1)]);
    assert!(l.cycle.iter().any(|x| x.0 == 0) && l.cycle.iter().any(|x| x.0 == 1));
    // Without the B edge back, the behavior stays in 1 forever.
    let g2 = graph(&[0], &[0b010, 0b001], &[(0, 1, 0b01)], true);
    holds(&g2, &p, &[wf(1, 0)]);
    violated(&g2, &p, &[]);
}

#[test]
fn leads_to_property() {
    // 0 (p) --A--> 1 --B--> 2 (q); 2 --C--> 0. State atoms: 0 = p, 1 = q,
    // 2 = ENABLED A, 3 = ENABLED B, 4 = ENABLED C. Actions 0 = A, 1 = B, 2 = C.
    let g = graph(&[0], &[0b00101, 0b01000, 0b10010], &[(0, 1, 0b001), (1, 2, 0b010), (2, 0, 0b100)], true);
    let prop = leads_to(st(0), st(1));
    violated(&g, &prop, &[]);
    violated(&g, &prop, &[wf(2, 0)]);
    holds(&g, &prop, &[wf(2, 0), wf(3, 1)]);
    holds(&g, &prop, &[wf(2, 0), wf(3, 1), wf(4, 2)]);
    // q ~> p needs C.
    let back = leads_to(st(1), st(0));
    violated(&g, &back, &[wf(2, 0), wf(3, 1)]);
    holds(&g, &back, &[wf(2, 0), wf(3, 1), wf(4, 2)]);
}

#[test]
fn weak_vs_strong_fairness() {
    // 0 <-B-> 1 toggles; A (only enabled in 0) leads to 2 where q holds.
    // State atoms: 0 = q, 1 = ENABLED A, 2 = ENABLED B. Actions 0 = A, 1 = B.
    let g = graph(&[0], &[0b110, 0b100, 0b001], &[(0, 1, 0b10), (1, 0, 0b10), (0, 2, 0b01)], true);
    let prop = eventually(st(0));
    let l = violated(&g, &prop, &[wf(1, 0), wf(2, 1)]);
    let states: Vec<u32> = l.cycle.iter().map(|x| x.0).collect();
    assert!(states.contains(&0) && states.contains(&1));
    holds(&g, &prop, &[sf(1, 0), wf(2, 1)]);
    // SF alone: staying in 1 forever (A disabled) is fair.
    violated(&g, &prop, &[sf(1, 0)]);
}

#[test]
fn strong_fairness_refinement_nested() {
    // SCC {0,1,2}: 0 -> 1 -> 2 -> 0 via B; SF(A) with A enabled only in 0 and
    // never taken inside; removing 0 leaves {1,2} with no cycle except stuttering.
    // A leads out to 3 where q holds. State atoms: 0 = q, 1 = ENABLED A.
    let g = graph(&[0], &[0b10, 0b00, 0b00, 0b01], &[(0, 1, 0b10), (1, 2, 0b10), (2, 0, 0b10), (0, 3, 0b01)], true);
    let prop = eventually(st(0));
    // With stuttering, staying in 1 forever is still a fair violation.
    let l = violated(&g, &prop, &[sf(1, 0)]);
    assert!(l.cycle.iter().all(|x| x.0 != 0));
    // Without stuttering edges in 1 and 2, the only cycles pass through 0.
    let mut g2 = g.clone();
    g2.edges[1].pop();
    g2.edges[2].pop();
    holds(&g2, &prop, &[sf(1, 0), wf(1, 0)]);
    holds(&g2, &prop, &[sf(1, 0)]);
    violated(&g2, &prop, &[wf(1, 0)]);
}

#[test]
fn action_atoms_in_property() {
    // One state with an A self-loop and a stuttering self-loop.
    // State atom 0 = ENABLED A, action atom 0 = A.
    let g = graph(&[0], &[0b1], &[(0, 0, 0b1)], true);
    let prop = always(eventually(act(0)));
    let l = violated(&g, &prop, &[]);
    assert!(l.cycle.iter().all(|&x| x == (0, 1)));
    holds(&g, &prop, &[wf(0, 0)]);
    // <>[]~A: violated by taking A forever, also mixed cycles.
    let p2 = eventually(always(not(act(0))));
    let l = violated(&g, &p2, &[]);
    assert!(l.cycle.iter().any(|&(_, e)| e == 0));
    // [](A => <>~A) is violated only by A forever.
    let p3 = always(or(vec![not(act(0)), eventually(not(act(0)))]));
    let l = violated(&g, &p3, &[]);
    assert!(l.cycle.iter().all(|&(_, e)| e == 0));
}

#[test]
fn parallel_edges_with_different_bits() {
    // Two edges 0 -> 1 with action bits {0} and {1}; 1 -> 0 with {0}.
    let g = graph(&[0], &[0, 0], &[(0, 1, 0b01), (0, 1, 0b10), (1, 0, 0b01)], false);
    let prop = always(not(act(1)));
    let l = violated(&g, &prop, &[]);
    let used: Vec<_> = l.prefix.iter().chain(&l.cycle).filter(|x| x.0 == 0).collect();
    assert!(used.iter().any(|x| x.1 == 1));
    violated(&g, &always(act(0)), &[]);
    holds(&g, &always(or(vec![act(0), act(1)])), &[]);
    // []<>Action(1) fails: one can always take the {0} edge.
    let l = violated(&g, &always(eventually(act(1))), &[]);
    assert!(l.cycle.iter().all(|x| !(x.0 == 0 && x.1 == 1)));
    // With "enabled" only in 0, SF forces the {1} step but WF does not.
    let mut g2 = g.clone();
    g2.state_bits[0] = tlx_live::Bits::from_u64(1);
    holds(&g2, &always(eventually(act(1))), &[sf(0, 1)]);
    violated(&g2, &always(eventually(act(1))), &[wf(0, 1)]);
}

#[test]
fn multiple_initial_states_and_unreachable() {
    // 2 is unreachable and is the only bad place.
    let g = graph(&[0, 1], &[0b1, 0b1, 0b0], &[(0, 1, 0), (2, 2, 0)], true);
    holds(&g, &always(st(0)), &[]);
    let g2 = graph(&[0, 2], &[0b1, 0b1, 0b0], &[(0, 1, 0)], true);
    let l = violated(&g2, &always(st(0)), &[]);
    assert_eq!(l.prefix.first().map_or(l.cycle[0].0, |x| x.0), 2);
}

#[test]
fn large_atom_indices() {
    let mut g = eventually_graph();
    g.state_bits[1].set(200, true);
    g.edges[0][0].1.set(130, true);
    g.state_bits[0].set(77, true);
    holds(&g, &eventually(st(200)), &[wf(77, 130)]);
    violated(&g, &eventually(st(200)), &[]);
}

#[test]
fn referenced_atoms_tracks_negated_simplification() {
    // FALSE ~> State(0): negated <>(FALSE /\ []~State(0)) simplifies to <>FALSE.
    let dead_leads_to = leads_to(Ltl::False, st(0));
    assert_eq!(tlx_live::referenced_atoms([&dead_leads_to], &[]).unwrap(), (vec![], vec![]));

    // [](<>State(0) \/ TRUE): reversed disjunct order still eliminates State(0).
    let dead_disj = always(or(vec![eventually(st(0)), Ltl::True]));
    assert_eq!(tlx_live::referenced_atoms([&dead_disj], &[]).unwrap(), (vec![], vec![]));

    // <>(FALSE /\ []Action(0)): negated [](TRUE \/ <>~Action(0)) simplifies to []TRUE.
    let dead_action = eventually(and(vec![Ltl::False, always(act(0))]));
    assert_eq!(tlx_live::referenced_atoms([&dead_action], &[]).unwrap(), (vec![], vec![]));

    // State(0) ~> TRUE: negated <>(State(0) /\ []FALSE) does NOT collapse []FALSE,
    // so TLC retains and evaluates State(0).
    let live_leads_to = leads_to(st(0), Ltl::True);
    assert_eq!(tlx_live::referenced_atoms([&live_leads_to], &[]).unwrap(), (vec![0], vec![]));

    // Fairness atoms stay live even when a property simplifies completely (e.g. TRUE \/ State(0)).
    let taut = or(vec![Ltl::True, st(0)]);
    let fair = [wf(3, 1), sf(2, 4)];
    assert_eq!(tlx_live::referenced_atoms([&taut], &fair).unwrap(), (vec![2, 3], vec![1, 4]));

    // Multiple properties combine only their surviving atoms, deduplicated and sorted.
    let mixed = [dead_leads_to, leads_to(st(5), act(2)), live_leads_to];
    assert_eq!(tlx_live::referenced_atoms(&mixed, &[wf(3, 1)]).unwrap(), (vec![0, 3, 5], vec![1, 2]));
}

#[test]
fn referenced_and_scheduled_checks_prune_unreachable_tableau_subformulas() {
    let implies = |a: Ltl, b: Ltl| or(vec![not(a), b]);
    let case0 = st(0);

    // <>((<>FALSE ~> (([](State(0)) => FALSE) => FALSE)) ~> FALSE):
    // Negated simplified is []<>([]([]TRUE \/ <>[](State(0))) /\ []TRUE).
    // In TBGraph, []TRUE is already in the particle so <>[](State(0)) never splits.
    let double_neg_box = implies(implies(always(case0.clone()), Ltl::False), Ltl::False);
    let nested_prop = eventually(leads_to(leads_to(eventually(Ltl::False), double_neg_box), Ltl::False));
    assert_eq!(tlx_live::referenced_atoms([&nested_prop], &[]).unwrap(), (vec![], vec![]));
    assert!(tlx_live::schedule_checks([&nested_prop], &[]).unwrap().tableau.is_empty());

    // Under fairness, SF puts `~enabled` in `check_state` and `taken` in
    // `check_action`, while WF puts `~enabled \/ taken` in `check_action`.
    let fair = [wf(2, 1), sf(3, 4)];
    assert_eq!(tlx_live::referenced_atoms([&nested_prop], &fair).unwrap(), (vec![2, 3], vec![1, 4]));
    let fair_checks = tlx_live::schedule_checks([&nested_prop], &fair).unwrap();
    assert_eq!(fair_checks.check_state, vec![tlx_live::CheckExpr::Not(Box::new(tlx_live::CheckExpr::State(3)))]);
    assert_eq!(
        fair_checks.check_action,
        vec![
            tlx_live::CheckExpr::Or(vec![
                tlx_live::CheckExpr::Not(Box::new(tlx_live::CheckExpr::State(2))),
                tlx_live::CheckExpr::Action(1),
            ]),
            tlx_live::CheckExpr::Action(4),
        ]
    );
    assert!(fair_checks.tableau.is_empty());

    // ~([]TRUE /\ []([]TRUE \/ <>State(0))): subsumed inside [].
    let conj_subsumed = not(and(vec![always(Ltl::True), always(or(vec![always(Ltl::True), eventually(case0.clone())]))]));
    assert_eq!(tlx_live::referenced_atoms([&conj_subsumed], &[]).unwrap(), (vec![], vec![]));
    assert!(tlx_live::schedule_checks([&conj_subsumed], &[]).unwrap().tableau.is_empty());

    // ~([]TRUE /\ ([]TRUE \/ State(0))): top-level DNF splits out []TRUE /\ State(0),
    // so State(0) IS reachable in the second branch.
    let top_dnf_split = not(and(vec![always(Ltl::True), or(vec![always(Ltl::True), case0.clone()])]));
    assert_eq!(tlx_live::referenced_atoms([&top_dnf_split], &[]).unwrap(), (vec![0], vec![]));
    assert_eq!(tlx_live::schedule_checks([&top_dnf_split], &[]).unwrap().tableau, tlx_live::StateCheckTrie::from_particles([[(0, true)]]));

    // ~([]FALSE /\ []State(0)): FALSE precedes State(0) in every particle.
    let false_before = not(and(vec![always(Ltl::False), always(case0.clone())]));
    assert_eq!(tlx_live::referenced_atoms([&false_before], &[]).unwrap(), (vec![], vec![]));
    assert!(tlx_live::schedule_checks([&false_before], &[]).unwrap().tableau.is_empty());

    // ~([]State(0) /\ []FALSE): State(0) precedes FALSE in every particle.
    let atom_before_false = not(and(vec![always(case0.clone()), always(Ltl::False)]));
    assert_eq!(tlx_live::referenced_atoms([&atom_before_false], &[]).unwrap(), (vec![0], vec![]));
    assert_eq!(
        tlx_live::schedule_checks([&atom_before_false], &[]).unwrap().tableau,
        tlx_live::StateCheckTrie::from_particles([[(0, true)]])
    );

    // <>((<>FALSE ~> []State(0)) ~> TRUE): FALSE precedes State(0) in every particle containing it.
    let passing_nested = eventually(leads_to(leads_to(eventually(Ltl::False), always(case0.clone())), Ltl::True));
    assert_eq!(tlx_live::referenced_atoms([&passing_nested], &[]).unwrap(), (vec![], vec![]));
    assert!(tlx_live::schedule_checks([&passing_nested], &[]).unwrap().tableau.is_empty());

    // <>((<>TRUE ~> []State(0)) ~> FALSE): State(0) is required and stays live.
    let required_nested = eventually(leads_to(leads_to(eventually(Ltl::True), always(case0.clone())), Ltl::False));
    assert_eq!(tlx_live::referenced_atoms([&required_nested], &[]).unwrap(), (vec![0], vec![]));
    let req_checks = tlx_live::schedule_checks([&required_nested], &[]).unwrap();
    assert!(req_checks.referenced_states.contains(&0));
    assert!(!req_checks.tableau.is_empty());

    // ~([]FALSE /\ []TRUE /\ State(0)): 3-conjunct balanced tree places FALSE before State(0),
    // yet the unpruned formula is NOT a tautology under TLC's simplify().
    let three_conj = not(and(vec![always(Ltl::False), always(Ltl::True), case0]));
    assert!(!tlx_live::is_tautology([&three_conj]));
    assert_eq!(tlx_live::referenced_atoms([&three_conj], &[]).unwrap(), (vec![], vec![]));
    assert!(tlx_live::schedule_checks([&three_conj], &[]).unwrap().tableau.is_empty());

    // ~(State(0) /\ []FALSE /\ []TRUE /\ []TRUE /\ State(1)): balanced makeBinary places
    // State(0) before FALSE and State(1) after FALSE. Pruning State(1) must preserve the
    // ordered initial check on State(0) and omit State(1) from both initial and tableau checks.
    let ordered_five = not(and(vec![st(0), always(Ltl::False), always(Ltl::True), always(Ltl::True), st(1)]));
    assert_eq!(tlx_live::referenced_atoms([&ordered_five], &[]).unwrap(), (vec![0], vec![]));
    assert_eq!(tlx_live::schedule_checks([&ordered_five], &[]).unwrap().tableau, tlx_live::StateCheckTrie::from_particles([[(0, true)]]));
    assert_eq!(tlx_live::tableau_initial_checks([&ordered_five], &[]).unwrap(), tlx_live::StateCheckTrie::from_particles([[(0, true)]]));
}

#[test]
fn state_check_trie_short_circuits_deep_nested_and_preserves_static_tbgraph() {
    let implies = |a: Ltl, b: Ltl| or(vec![not(a), b]);

    // `VerifyNode3`: `[](st(0) => [](st(1) => st(2)))`: static `TBGraph` has a
    // non-initial node `[st(1), ~st(2)]`, so when `st(0) = false` and `st(1) = true`,
    // `st(2)` MUST still be evaluated (whereas initial checks stop at `st(0)`).
    let verify_node3 = always(implies(st(0), always(implies(st(1), st(2)))));
    let vn_checks = tlx_live::schedule_checks([&verify_node3], &[]).unwrap();
    let mut vn_reached = Vec::new();
    vn_checks
        .tableau
        .eval(|atom, pos| -> Result<bool, ()> {
            vn_reached.push(atom);
            Ok((atom == 1) == pos)
        })
        .unwrap();
    assert!(vn_reached.contains(&2), "static TBGraph non-initial node must evaluate st(2): {vn_reached:?}");

    let vn_init = tlx_live::tableau_initial_checks([&verify_node3], &[]).unwrap();
    let mut vn_init_reached = Vec::new();
    vn_init
        .eval(|atom, pos| -> Result<bool, ()> {
            vn_init_reached.push(atom);
            Ok((atom == 1) == pos)
        })
        .unwrap();
    assert!(!vn_init_reached.contains(&2), "initial checks must not evaluate st(2) when st(0) is false: {vn_init_reached:?}");

    // Deep nested leads-to over 3..=6 quantified values with fresh atom IDs
    // per occurrence (matching `tlx-eval`'s `Builder::state_atom`), including
    // 3-level `([]<>P ~> Q) ~> Q` over 3, 4, 5, and 6 values: when outer `Z`
    // holds, every particle starts with `~Z` and MUST short-circuit before
    // touching any inner atom.
    for n in 3u32..=6 {
        let outer_z = 3 * n;
        let three_level = leads_to(
            and((0..n).map(|i| leads_to(leads_to(always(eventually(st(3 * i))), st(3 * i + 1)), st(3 * i + 2))).collect()),
            st(outer_z),
        );
        assert!(tlx_live::check_size(&three_level, &[]).is_ok());
        assert!(!tlx_live::reports_early(&three_level, &[]), "3-level n={n} has sticky []~Z and no accepting sink");
        let checks = tlx_live::schedule_checks([&three_level], &[]).unwrap();
        assert!(checks.check_state.is_empty());
        let mut evaluated = Vec::new();
        checks
            .tableau
            .eval(|atom, pos| -> Result<bool, ()> {
                evaluated.push(atom);
                assert_eq!(atom, outer_z, "3-level n={n} must short-circuit at ~Z before touching {atom}");
                Ok(pos)
            })
            .unwrap();
        assert_eq!(evaluated, vec![outer_z], "3-level n={n} should only evaluate Z once");
    }

    // Wide conjunction of 32 independent `<>p_i` under negation has an
    // accepting sink and must be decided without building 2^32 particles.
    let wide_sink = not(and((0u32..32).map(|i| eventually(st(i))).collect()));
    assert!(tlx_live::reports_early(&wide_sink, &[]));

    // Additional nested shapes with shared `Q` (atom 0):
    let q = st(0);
    let nested_cases = [
        // `(\A i \in 1..=3 : <>P_i ~> Q) ~> Q`
        leads_to(and((1..=3).map(|i| leads_to(eventually(st(i)), q.clone())).collect()), q.clone()),
        // `(\A i \in 1..=3 : []<>P_i ~> Q) ~> Q`
        leads_to(and((1..=3).map(|i| leads_to(always(eventually(st(i))), q.clone())).collect()), q.clone()),
        // `(\A i \in 1..=3 : ([]<>P_i ~> Q) ~> Q) ~> Q`
        leads_to(and((1..=3).map(|i| leads_to(leads_to(always(eventually(st(i))), q.clone()), q.clone())).collect()), q.clone()),
        // `(\A i \in 1..=6 : <>P_i ~> Q) ~> Q`
        leads_to(and((1..=6).map(|i| leads_to(eventually(st(i)), q.clone())).collect()), q.clone()),
        // `((<>[]<>[]<>P ~> Q) ~> FALSE) ~> Q`
        leads_to(leads_to(leads_to(eventually(always(eventually(always(eventually(st(1)))))), q.clone()), Ltl::False), q.clone()),
    ];
    for (idx, prop) in nested_cases.iter().enumerate() {
        let checks = tlx_live::schedule_checks([prop], &[]).unwrap();
        assert!(checks.check_state.is_empty(), "case {idx} should have no unconditional check_state");
        let mut evaluated = Vec::new();
        checks
            .tableau
            .eval(|atom, pos| -> Result<bool, ()> {
                evaluated.push(atom);
                assert_eq!(atom, 0, "case {idx} must short-circuit at ~Q before touching P atom {atom}");
                Ok(pos)
            })
            .unwrap();
        assert_eq!(evaluated, vec![0], "case {idx} should only evaluate Q once");
    }

    // Mixed non-independent disjunction with entailed `[]<>` obligations:
    // `~<>([](A \/ []B) /\ []<>P /\ []<>Q)` — when A (0) and B (1) are false,
    // EVERY static `TBGraph` node stops at A or B, so neither P (2) nor Q (3)
    // may be evaluated (and an erroring P must NOT be triggered!).
    let mixed_or_even =
        not(eventually(and(vec![always(or(vec![st(0), always(st(1))])), always(eventually(st(2))), always(eventually(st(3)))])));
    let mixed_checks = tlx_live::schedule_checks([&mixed_or_even], &[]).unwrap();
    assert_eq!(mixed_checks.referenced_states, vec![0, 1, 2, 3]);
    let mut reached_ab_false = Vec::new();
    mixed_checks
        .tableau
        .eval(|atom, pos| -> Result<bool, u32> {
            reached_ab_false.push(atom);
            if atom == 2 {
                return Err(2);
            }
            let holds = atom == 3;
            Ok(holds == pos)
        })
        .expect("P (atom 2) must stay guarded by A/B when A=false and B=false");
    reached_ab_false.sort_unstable();
    reached_ab_false.dedup();
    assert_eq!(reached_ab_false, vec![0, 1], "must touch only {{0, 1}} when A and B are false");
    // When A (atom 0) is true, P (atom 2) IS reached and errors.
    let err_a_true = mixed_checks.tableau.eval(|atom, pos| -> Result<bool, u32> {
        if atom == 2 {
            return Err(2);
        }
        let holds = atom == 0 || atom == 3;
        Ok(holds == pos)
    });
    assert_eq!(err_a_true, Err(2), "P must be reached when guard A holds");

    // Complementary independent `Even`s and `[]FALSE` preceding independent `Even`s:
    let comp_evens = not(and(vec![always(st(0)), eventually(not(st(0))), eventually(st(1))]));
    let comp_checks = tlx_live::schedule_checks([&comp_evens], &[]).unwrap();
    assert_eq!(comp_checks.referenced_states, vec![0, 1]);

    // Guard-order regressions on factored conjunctions:
    // 1. `~<>([]A /\ <>D /\ <>Q /\ <>R /\ P)` — in the 5-term balanced binary
    //    tree, `A` (0) precedes `P` (4), so when A=false only `{0}` is touched
    //    and throwing `P` must NOT fire.
    let five_term = not(eventually(and(vec![always(st(0)), eventually(st(1)), eventually(st(2)), eventually(st(3)), st(4)])));
    let five_checks = tlx_live::schedule_checks([&five_term], &[]).unwrap();
    let mut five_reached = Vec::new();
    five_checks
        .tableau
        .eval(|atom, pos| -> Result<bool, u32> {
            five_reached.push(atom);
            if atom == 4 {
                return Err(4);
            }
            let holds = atom == 1;
            Ok(holds == pos)
        })
        .expect("A=false must guard P in 5-term balanced tree");
    assert_eq!(five_reached, vec![0]);

    // 2. `~<>([](A /\ []D) /\ <>[]P /\ <>Q)` — step-1 successor has checks
    //    `[D, P, A]`, so when D (1) holds and A (0) is false, throwing `P` (2)
    //    MUST be reached and return `Err(2)`.
    let nested_box = not(eventually(and(vec![always(and(vec![st(0), always(st(1))])), eventually(always(st(2))), eventually(st(3))])));
    let nested_box_checks = tlx_live::schedule_checks([&nested_box], &[]).unwrap();
    let mut nested_reached = Vec::new();
    let nested_res = nested_box_checks.tableau.eval(|atom, pos| -> Result<bool, u32> {
        nested_reached.push(atom);
        if atom == 2 {
            return Err(2);
        }
        let holds = atom == 1;
        Ok(holds == pos)
    });
    assert_eq!(nested_res, Err(2), "D=true must reach P before A in [D, P, A]");
    assert!(nested_reached.contains(&1) && nested_reached.contains(&2));
}

#[test]
#[cfg_attr(miri, ignore)]
fn irreducible_exponential_tableau_check_rejects_cleanly() {
    // Exhausts the 64 MiB row budget by design, so Miri's interpreter would
    // spend tens of minutes emulating the rejected exploration; native runs
    // cover the full exponential rejection.
    // Irreducible exponential `T::Or` formula (`<>( /\_{i=0..22} (p_i \/ q_i) )`)
    // exceeds the hard startup safety limit and returns `Err(LiveLimitError)`
    // cleanly rather than falling back to unguarded singleton checks.
    let irreducible = always(or((0..22).map(|i| and(vec![not(st(2 * i)), not(st(2 * i + 1))])).collect()));
    assert_eq!(tlx_live::schedule_checks([&irreducible], &[]), Err(tlx_live::LiveLimitError));
}

#[test]
fn check_size_enforces_action_form_rules_on_spec_and_property_formulas() {
    let wrong = "Temporal formulas containing actions must be of forms <>[]A or []<>A.";
    let fair_sf = sf(0, 0).to_ltl();
    let fair_wf = wf(0, 0).to_ltl();

    // Non-PEM action formulas rejected by `check_size` (including negated spec assumptions).
    for (name, prop) in [
        ("sf_leads_to_state", leads_to(fair_sf.clone(), st(1))),
        ("wf_leads_to_state", leads_to(fair_wf.clone(), st(1))),
        ("double_box_action", always(always(act(0)))),
        ("eventually_action", eventually(act(0))),
        ("boxed_sf", always(fair_sf.clone())),
        ("spec_assumption_eventually_action", not(and(vec![eventually(act(0))]))),
    ] {
        let err = tlx_live::check_size(&prop, &[]).expect_err(&format!("{name} must fail check_size"));
        assert_eq!(err, wrong, "{name}");
    }

    // Valid PEM action properties, fairness formulas, and tautologies pass `check_size`.
    for (name, prop) in [
        ("ae_action", always(eventually(act(0)))),
        ("ea_action", eventually(always(act(0)))),
        ("bare_sf", fair_sf),
        ("boxed_wf", always(fair_wf)),
        ("tautology_over_invalid_action", or(vec![Ltl::True, eventually(act(0))])),
        ("spec_assumption_false_and_invalid_action", not(and(vec![Ltl::False, eventually(act(0))]))),
    ] {
        assert!(tlx_live::check_size(&prop, &[]).is_ok(), "{name} must pass check_size");
    }
}

#[test]
fn spoke_node_obligations_preserved_across_backtracking_in_all_apis() {
    use tlx_live::{
        check_concrete, check_lasso_csr_stats, check_size, check_trace, eval_lasso, schedule_checks, schedule_solution_checks, Bits,
        CheckStats, Csr, Event, Expand, Expansion, Succ, TraceState,
    };

    // 3-state spoke graph (`x \in {0, 1, 2}`):
    //   Next == (x = 0 /\ x' \in {1, 2}) \/ (x # 0 /\ x' = 0), plus stutters at all 3 states.
    // State atoms:
    //   atom 0: x # 1  (true at states 0, 2; false at state 1)
    //   atom 1: x # 2  (true at states 0, 1; false at state 2)
    //   atoms 2..(2 + 2*k): ENABLED A(i), ENABLED B(i) (true in all 3 states)
    // Action atoms:
    //   atoms 0..(2*k): A(i), B(i) (never taken on any edge)
    // Prop == <>[](x # 1) \/ <>[](x # 2) \/ \E i \in 0..k : [](WF_x(A(i)) /\ WF_x(B(i)))
    // Negated: []<>(x = 1) /\ []<>(x = 2) /\ \A i : (<>[]~WF(A(i)) \/ <>[]~WF(B(i)))
    // Any violating cycle must visit BOTH spoke states 1 and 2 infinitely often.
    struct GraphExpand<'a>(&'a Graph);
    impl Expand for GraphExpand<'_> {
        type Error = ();
        fn expand(&mut self, from: u32, idx: u32) -> Result<Expansion, ()> {
            let s = self.0.edges[from as usize][idx as usize].0;
            Ok(expansion(self.0, s))
        }
    }
    fn expansion(g: &Graph, s: u32) -> Expansion {
        let succ = g.edges[s as usize]
            .iter()
            .enumerate()
            .map(|(i, (t, b))| Succ { node: *t, idx: i as u32, bits: g.state_bits[*t as usize].clone(), step: b.clone(), label: i as u32 })
            .collect();
        Expansion { conc: s, bits: g.state_bits[s as usize].clone(), succ }
    }

    let make_prop = |k: u32| {
        let mut disj = vec![eventually(always(st(0))), eventually(always(st(1)))];
        for i in 0..k {
            let a_en = 2 + 2 * i;
            let b_en = 2 + 2 * i + 1;
            let a_act = 2 * i;
            let b_act = 2 * i + 1;
            disj.push(always(and(vec![wf(a_en, a_act).to_ltl(), wf(b_en, b_act).to_ltl()])));
        }
        or(disj)
    };

    let make_graph = |k: u32, reversed: bool| {
        let wf_mask: u64 = ((1u64 << (2 * k)) - 1) << 2;
        let none = Bits::new();
        let s0_edges = if reversed {
            vec![(2, none.clone()), (1, none.clone()), (0, none.clone())]
        } else {
            vec![(1, none.clone()), (2, none.clone()), (0, none.clone())]
        };
        Graph {
            init: vec![0],
            state_bits: vec![Bits::from_u64(0b11 | wf_mask), Bits::from_u64(0b10 | wf_mask), Bits::from_u64(0b01 | wf_mask)],
            edges: vec![s0_edges, vec![(0, none.clone()), (1, none.clone())], vec![(0, none.clone()), (2, none)]],
        }
    };

    let verify_cycle = |label: &str, g: &Graph, prop: &Ltl, prefix: &[(u32, u32)], cycle: &[(u32, u32)]| {
        assert!(!cycle.is_empty(), "{label}: cycle must be non-empty");
        assert!(cycle.iter().any(|&(s, _)| s == 1), "{label}: cycle {cycle:?} must visit spoke state 1");
        assert!(cycle.iter().any(|&(s, _)| s == 2), "{label}: cycle {cycle:?} must visit spoke state 2");
        let states: Vec<&Bits> = prefix.iter().chain(cycle).map(|&(s, _)| &g.state_bits[s as usize]).collect();
        let steps: Vec<&Bits> = prefix.iter().chain(cycle).map(|&(s, e)| &g.edges[s as usize][e as usize].1).collect();
        assert!(!eval_lasso(prop, &states, &steps, prefix.len()), "{label}: eval_lasso must confirm cycle {cycle:?} violates prop");
    };

    for k in [6u32, 7] {
        let prop = make_prop(k);
        assert!(check_size(&prop, &[]).is_ok());
        assert!(schedule_checks([&prop], &[]).is_ok());
        assert!(schedule_solution_checks([&prop], &[]).is_ok());

        for reversed in [false, true] {
            let g = make_graph(k, reversed);
            let csr = Csr::from_graph(&g);

            // 1. Recorded-graph API (`check_lasso_csr_stats`: 64 parts at k=6, 1 compact part at k=7).
            let mut stats = CheckStats::default();
            let rec = check_lasso_csr_stats(&csr, &prop, &[], 1, &mut |_, _, _| true, &mut stats)
                .expect("recorded check must stay within budget")
                .expect_err("recorded check must report violation");
            if k == 7 {
                assert_eq!(stats.parts, 1, "k=7 must use compact single-part PemExpr search");
            }
            verify_cycle(&format!("recorded k={k} rev={reversed}"), &g, &prop, &rec.prefix, &rec.cycle);

            // 2. Concrete VIEW/SYMMETRY API (`check_concrete`).
            let order: [u32; 3] = if reversed { [0, 2, 1] } else { [0, 1, 2] };
            let mut events = vec![Event::Init { node: 0, conc: 0, bits: g.state_bits[0].clone() }];
            for s in order {
                events.push(Event::Next { node: s, exp: expansion(&g, s) });
            }
            let conc = check_concrete(&events, &mut GraphExpand(&g), &prop, &[])
                .expect("no expansion errors")
                .expect_err("concrete check must report violation");
            let c_prefix: Vec<(u32, u32)> = conc.prefix.iter().map(|s| (s.node, s.label)).collect();
            let c_cycle: Vec<(u32, u32)> = conc.cycle.iter().map(|s| (s.node, s.label)).collect();
            verify_cycle(&format!("concrete k={k} rev={reversed}"), &g, &prop, &c_prefix, &c_cycle);

            // 3. Simulation trace API (`check_trace` on `0,1,0,2,0` and `0,2,0,1,0`).
            let seq: [u32; 5] = if reversed { [0, 2, 0, 1, 0] } else { [0, 1, 0, 2, 0] };
            let trace: Vec<TraceState> = seq
                .iter()
                .enumerate()
                .map(|(i, &s)| {
                    let edge_idx = if i == 0 {
                        0
                    } else {
                        let prev_s = seq[i - 1];
                        g.edges[prev_s as usize].iter().position(|(t, _)| *t == s).unwrap() as u32
                    };
                    TraceState {
                        node: s,
                        conc: i as u32,
                        bits: g.state_bits[s as usize].clone(),
                        stutter: Bits::new(),
                        step: Bits::new(),
                        label: edge_idx,
                    }
                })
                .collect();
            let tr = check_trace(&trace, &prop, &[]).expect("trace check stays within budget").expect("trace check must report violation");
            let map_step = |step: &tlx_live::CStep| -> (u32, u32) {
                let s = step.node;
                let edge =
                    if step.label == u32::MAX { g.edges[s as usize].iter().position(|(t, _)| *t == s).unwrap() as u32 } else { step.label };
                (s, edge)
            };
            let t_prefix: Vec<(u32, u32)> = tr.prefix.iter().map(map_step).collect();
            let t_cycle: Vec<(u32, u32)> = tr.cycle.iter().map(map_step).collect();
            verify_cycle(&format!("trace k={k} rev={reversed}"), &g, &prop, &t_prefix, &t_cycle);
        }
    }

    // 4. Separate weak-fairness disabling spokes: WF(0) disabled ONLY at state 1,
    //    WF(1) disabled ONLY at state 2 (neither action is ever taken). A fair cycle
    //    violating `FALSE` must visit both spoke states 1 and 2 in either edge order.
    let fair = [wf(0, 0), wf(1, 1)];
    for reversed in [false, true] {
        let none = Bits::new();
        let s0_edges = if reversed {
            vec![(2, none.clone()), (1, none.clone()), (0, none.clone())]
        } else {
            vec![(1, none.clone()), (2, none.clone()), (0, none.clone())]
        };
        let g = Graph {
            init: vec![0],
            // state 0: both WF(0) and WF(1) enabled (bits 0b11)
            // state 1: WF(0) disabled, WF(1) enabled (bits 0b10)
            // state 2: WF(0) enabled, WF(1) disabled (bits 0b01)
            state_bits: vec![Bits::from_u64(0b11), Bits::from_u64(0b10), Bits::from_u64(0b01)],
            edges: vec![s0_edges, vec![(0, none.clone()), (1, none.clone())], vec![(0, none.clone()), (2, none)]],
        };
        let l = violated(&g, &Ltl::False, &fair);
        assert!(l.cycle.iter().any(|&(s, _)| s == 1), "WF spoke rev={reversed}: cycle {:?} missing state 1", l.cycle);
        assert!(l.cycle.iter().any(|&(s, _)| s == 2), "WF spoke rev={reversed}: cycle {:?} missing state 2", l.cycle);
    }
}

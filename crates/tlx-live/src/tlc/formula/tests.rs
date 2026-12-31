use super::*;
use crate::tlc::schedule::schedule_solution_checks;

fn al(f: Ltl) -> Ltl {
    Ltl::Always(Box::new(f))
}

fn ev(f: Ltl) -> Ltl {
    Ltl::Eventually(Box::new(f))
}

fn not(f: Ltl) -> Ltl {
    Ltl::Not(Box::new(f))
}

fn wf(en: u32, taken: u32) -> Ltl {
    Fairness { strong: false, enabled: en, taken }.to_ltl()
}

fn sf(en: u32, taken: u32) -> Ltl {
    Fairness { strong: true, enabled: en, taken }.to_ltl()
}

#[test]
fn boxed_weak_fairness_simplifies_to_tableau_free_pem() {
    let base = wf(0, 0);
    let boxed = al(base.clone());
    let nested = al(boxed.clone());
    let want_body = F::And(vec![F::Lit { action: false, atom: 0, pos: true }, F::Lit { action: true, atom: 0, pos: false }]);
    let want_simplified = F::Even(Box::new(F::All(Box::new(want_body.clone()))));

    let want_action_check = CheckExpr::And(vec![CheckExpr::State(0), CheckExpr::Not(Box::new(CheckExpr::Action(0)))]);
    for prop in [&base, &boxed, &nested] {
        assert_eq!(F::nnf(prop, true).simplify(), want_simplified);
        let sols = solutions(prop, &[]).unwrap();
        assert_eq!(sols.len(), 1);
        assert!(sols[0].tf.is_none());
        assert_eq!(sols[0].pem, PemExpr::Leaf(PemLeaf::Ea(want_body.clone())));
        let checks = schedule_checks([prop], &[]).unwrap();
        assert!(checks.check_state.is_empty());
        assert_eq!(checks.check_action, vec![want_action_check.clone()]);
        assert!(checks.tableau.is_empty());
        assert!(tableau_initial_checks([prop], &[]).unwrap().is_empty());
        assert!(!super::super::reports_early(prop, &[]));
        assert_eq!(referenced_atoms([prop], &[]).unwrap(), (vec![0], vec![0]));
    }

    // Conjunction of boxed WFs shares one tableau-free solution with a 2-way Or PemExpr.
    let conj = Ltl::And(vec![al(wf(0, 0)), al(wf(1, 1))]);
    let sols = solutions(&conj, &[]).unwrap();
    assert_eq!(sols.len(), 1);
    assert!(sols[0].tf.is_none());
    assert!(matches!(&sols[0].pem, PemExpr::Or(xs) if xs.len() == 2));
    let conj_checks = schedule_checks([&conj], &[]).unwrap();
    assert!(conj_checks.check_state.is_empty());
    assert_eq!(
        conj_checks.check_action,
        vec![want_action_check.clone(), CheckExpr::And(vec![CheckExpr::State(1), CheckExpr::Not(Box::new(CheckExpr::Action(1)))]),]
    );
    assert!(conj_checks.tableau.is_empty());
    assert!(tableau_initial_checks([&conj], &[]).unwrap().is_empty());

    // Implication `P => [](WF)` keeps only `P` in the tableau, not `WF`'s ENABLED atom.
    let guarded = Ltl::Or(vec![not(Ltl::State(2)), al(wf(0, 0))]);
    let sols = solutions(&guarded, &[]).unwrap();
    assert_eq!(sols.len(), 1);
    assert_eq!(sols[0].tf, Some(F::Lit { action: false, atom: 2, pos: true }));
    assert_eq!(sols[0].pem, PemExpr::Leaf(PemLeaf::Ea(want_body)));
    let guarded_checks = schedule_checks([&guarded], &[]).unwrap();
    assert!(guarded_checks.check_state.is_empty());
    assert_eq!(guarded_checks.check_action, vec![want_action_check]);
    assert_eq!(guarded_checks.tableau, StateCheckTrie::from_particles([[(2, true)]]));
    assert_eq!(tableau_initial_checks([&guarded], &[]).unwrap(), StateCheckTrie::from_particles([[(2, true)]]));

    // Boxed SF still produces a tableau containing `en`.
    let boxed_sf = al(sf(0, 0));
    let sf_sols = solutions(&boxed_sf, &[]).unwrap();
    assert_eq!(sf_sols.len(), 1);
    assert!(sf_sols[0].tf.is_some());
    let sf_checks = schedule_checks([&boxed_sf], &[]).unwrap();
    assert!(sf_checks.check_state.is_empty());
    assert_eq!(sf_checks.tableau, StateCheckTrie::from_particles([[(0, true)]]));
    assert!(!tableau_initial_checks([&boxed_sf], &[]).unwrap().is_empty());
}

#[test]
fn schedule_checks_distinguishes_guarded_box_from_beta_eventually_box() {
    let leads_to = |a: Ltl, b: Ltl| al(Ltl::Or(vec![not(a), ev(b)]));
    let b = Ltl::State(0);
    let q = Ltl::State(1);

    // `[]b ~> Q`: every particle containing `~Q` checks `(b, true)` first.
    let box_leads = leads_to(al(b.clone()), q.clone());
    let checks = schedule_checks([&box_leads], &[]).unwrap();
    assert!(checks.check_state.is_empty());
    assert_eq!(checks.tableau, StateCheckTrie::from_particles([[(0, true), (1, false)]]));

    // `[]b => <>Q`: same ordered particle `[(b, true), (Q, false)]`.
    let box_imp_ev = Ltl::Or(vec![not(al(b.clone())), ev(q.clone())]);
    let imp_checks = schedule_checks([&box_imp_ev], &[]).unwrap();
    assert!(imp_checks.check_state.is_empty());
    assert_eq!(imp_checks.tableau, StateCheckTrie::from_particles([[(0, true), (1, false)]]));

    // `<>[]b ~> Q`: beta expansion of `<>[]b` creates a particle `[(Q, false)]`
    // unguarded by `b`, so `Q` MUST be evaluated even when `b = FALSE`.
    let ev_box_leads = leads_to(ev(al(b.clone())), q.clone());
    let ev_checks = schedule_checks([&ev_box_leads], &[]).unwrap();
    assert!(ev_checks.check_state.is_empty());
    let mut seen = Vec::new();
    ev_checks
        .tableau
        .eval(|atom, pos| -> Result<bool, ()> {
            seen.push((atom, pos));
            Ok(false)
        })
        .unwrap();
    assert!(seen.contains(&(1, false)), "Q must be evaluated when b=FALSE: {seen:?}");

    // `[]<>b => []<>Q`: pure PEM (`[]<>b /\ <>[]~Q`), both atoms in `check_state`.
    let pem_imp = Ltl::Or(vec![not(al(ev(b))), al(ev(q))]);
    let pem_checks = schedule_checks([&pem_imp], &[]).unwrap();
    assert_eq!(pem_checks.check_state, vec![CheckExpr::State(0), CheckExpr::Not(Box::new(CheckExpr::State(1)))]);
    assert!(pem_checks.check_action.is_empty());
    assert!(pem_checks.tableau.is_empty());
}

#[test]
fn check_expr_collect_guard_actions_keeps_tail_atoms_maskable() {
    let collect = |expr: &CheckExpr| {
        let mut out = Vec::new();
        expr.collect_guard_actions(&mut out);
        out
    };
    let not_expr = |e: CheckExpr| CheckExpr::Not(Box::new(e));

    // Standalone action literals and WF / ~WF keep their action atom in tail position.
    assert!(collect(&CheckExpr::Action(0)).is_empty());
    assert!(collect(&not_expr(CheckExpr::Action(0))).is_empty());
    assert!(collect(&CheckExpr::Or(vec![not_expr(CheckExpr::State(0)), CheckExpr::Action(0)])).is_empty());
    assert!(collect(&CheckExpr::And(vec![CheckExpr::State(0), not_expr(CheckExpr::Action(0))])).is_empty());

    // Non-tail action atoms in disjunctions, tableau particles, nested junctions, and negations are guards.
    assert_eq!(collect(&CheckExpr::Or(vec![CheckExpr::Action(0), CheckExpr::Action(1)])), vec![0]);
    assert_eq!(collect(&CheckExpr::And(vec![CheckExpr::State(0), CheckExpr::Action(1), CheckExpr::Action(2)])), vec![1]);
    assert_eq!(
        collect(&CheckExpr::Or(vec![CheckExpr::And(vec![CheckExpr::State(0), CheckExpr::Action(1)]), CheckExpr::Action(2)])),
        vec![1]
    );
    assert_eq!(collect(&CheckExpr::And(vec![not_expr(CheckExpr::Action(3)), CheckExpr::State(0)])), vec![3]);
}

#[test]
fn empty_junction_simplification_and_schedule_checks() {
    assert_eq!(F::And(vec![]).simplify(), F::Bool(true));
    assert_eq!(F::Or(vec![]).simplify(), F::Bool(false));
    assert_eq!(F::nnf(&Ltl::Or(vec![]), false).simplify(), F::Bool(false));
    assert_eq!(F::nnf(&Ltl::And(vec![]), true).simplify(), F::Bool(false));
    assert_eq!(F::nnf(&Ltl::And(vec![]), false).simplify(), F::Bool(true));
    assert_eq!(F::nnf(&Ltl::Or(vec![]), true).simplify(), F::Bool(true));

    // `(\E q \in {} : ...) ~> Q` with an empty disjunction on the LHS must
    // simplify its negated property to `<>FALSE`, pruning `Q` completely.
    let prop = al(Ltl::Or(vec![not(Ltl::Or(vec![])), Ltl::Eventually(Box::new(Ltl::State(0)))]));
    let checks = schedule_checks([&prop], &[]).unwrap();
    assert!(checks.referenced_states.is_empty());
    assert!(checks.referenced_actions.is_empty());
    assert!(checks.check_state.is_empty());
    assert!(checks.check_action.is_empty());
    assert!(checks.tableau.is_empty());
}

#[test]
fn check_size_rejects_non_pem_action_forms_and_keeps_pems_and_tautologies() {
    let leads_to = |a: Ltl, b: Ltl| al(Ltl::Or(vec![not(a), ev(b)]));
    let p = Ltl::State(0);
    let a = Ltl::Action(0);
    let b = Ltl::Action(1);

    // Invalid non-PEM action forms (rejected with TLC's exact classifyExpr error).
    let invalid = [
        ("ev_act", ev(a.clone())),
        ("box_box_act", al(al(a.clone()))),
        ("sf_leadsto", leads_to(sf(0, 0), p.clone())),
        ("wf_leadsto", leads_to(wf(0, 0), p.clone())),
        ("ev_sf", ev(sf(0, 0))),
        ("box_sf", al(sf(0, 0))),
        ("ev_box_act_and_ev_p", ev(Ltl::And(vec![al(a.clone()), ev(p.clone())]))),
        ("ae_p_and_ev_act", al(ev(Ltl::And(vec![p.clone(), ev(a.clone())])))),
        // Negated `~([]<>A \/ []<>[]P)` merges into `[]<>(A \/ []P)` in `merge_ae_or`.
        ("merged_ae_act_and_temp", not(Ltl::Or(vec![al(ev(a.clone())), al(ev(al(p.clone())))]))),
        // Non-distributive modalities (`[]` over `\/`, `<>` over `/\`) stay rejected.
        ("box_or_wf", al(Ltl::Or(vec![wf(0, 0), wf(1, 1)]))),
        ("ev_and_ea_act", ev(Ltl::And(vec![ev(al(a.clone())), ev(al(b.clone()))]))),
        // Distributive groups whose resulting obligations remain unsupported stay rejected.
        ("ev_or_wf", ev(Ltl::Or(vec![wf(0, 0), wf(1, 1)]))),
        ("box_wf_and_sf", al(Ltl::And(vec![wf(0, 0), sf(1, 1)]))),
        ("box_wf_and_box_act", al(Ltl::And(vec![wf(0, 0), al(a.clone())]))),
        ("box_wf_and_ea_act", al(Ltl::And(vec![wf(0, 0), ev(al(a.clone()))]))),
        ("ev_ea_p_or_bare_act", ev(Ltl::Or(vec![ev(al(p.clone())), a.clone()]))),
        ("ev_ea_p_or_wf", ev(Ltl::Or(vec![ev(al(p.clone())), wf(0, 0)]))),
        ("box_wf_and_imp_wf", al(Ltl::And(vec![wf(0, 0), Ltl::Or(vec![not(p.clone()), wf(1, 1)])]))),
        ("ae_or_ev_acts", al(ev(Ltl::Or(vec![ev(a.clone()), ev(b.clone())])))),
        ("ea_and_ae_acts", ev(al(Ltl::And(vec![al(ev(a.clone())), al(ev(b.clone()))])))),
        ("ev_box_wf_group_or_ea_act", ev(Ltl::Or(vec![al(Ltl::And(vec![wf(0, 0), wf(1, 1)])), ev(al(a.clone()))]))),
    ];
    for (name, prop) in invalid {
        let err = check_size(&prop, &[]).expect_err(&format!("{name} must be rejected"));
        assert_eq!(err, WRONG_ACTION_FORM_ERR, "{name}");
    }

    // Valid PEM action forms, supported distributive groups, and tautologies pass `check_size`.
    let valid = [
        ("ae_act", al(ev(a.clone()))),
        ("ea_act", ev(al(a.clone()))),
        ("wf", wf(0, 0)),
        ("box_wf", al(wf(0, 0))),
        ("sf", sf(0, 0)),
        ("ae_act_or_ae_p", Ltl::Or(vec![al(ev(a.clone())), al(ev(p.clone()))])),
        ("ae_act_or_ae_box_p", Ltl::Or(vec![al(ev(a.clone())), al(ev(al(p.clone())))])),
        ("taut_false_imp", Ltl::Or(vec![not(Ltl::False), ev(a.clone())])),
        ("taut_true_or", Ltl::Or(vec![Ltl::True, ev(a.clone())])),
        ("box_and_wf_pair", al(Ltl::And(vec![wf(0, 0), wf(1, 1)]))),
        ("box_and_wf_triple", al(Ltl::And(vec![wf(0, 0), wf(1, 1), wf(2, 2)]))),
        ("box_and_nested_wf", al(Ltl::And(vec![al(Ltl::And(vec![wf(0, 0), wf(1, 1)])), wf(2, 2)]))),
        ("box_and_ev_acts", al(Ltl::And(vec![ev(a.clone()), ev(b.clone())]))),
        ("box_and_wf_state", al(Ltl::And(vec![wf(0, 0), p.clone()]))),
        ("box_and_state_wf", al(Ltl::And(vec![p.clone(), wf(0, 0)]))),
        ("box_and_wf_ea_state", al(Ltl::And(vec![wf(0, 0), ev(al(p.clone()))]))),
        ("ev_or_ea_state_ea_act", ev(Ltl::Or(vec![ev(al(p.clone())), ev(al(a.clone()))]))),
        ("ev_or_box_acts", ev(Ltl::Or(vec![al(a.clone()), al(b.clone())]))),
        ("ev_or_state_ea_act", ev(Ltl::Or(vec![p.clone(), ev(al(a.clone()))]))),
        ("box_and_wf_imp_false", Ltl::Or(vec![not(al(Ltl::And(vec![wf(0, 0), wf(1, 1)]))), Ltl::False])),
    ];
    for (name, prop) in valid {
        assert!(check_size(&prop, &[]).is_ok(), "{name} must pass check_size");
    }

    // DNF size overflow runs before action-form validation without materializing DNF.
    let huge_sf: Vec<Fairness> = (0..32).map(|i| Fairness { strong: true, enabled: i, taken: i }).collect();
    let err = check_size(&ev(a.clone()), &huge_sf).expect_err("DNF overflow must be rejected");
    assert!(err.contains("disjunctive normal form"), "unexpected error: {err}");

    let err_group = check_size(&al(Ltl::Or(vec![wf(0, 0), wf(1, 1)])), &huge_sf).expect_err("DNF overflow precedes invalid group");
    assert!(err_group.contains("disjunctive normal form"), "unexpected error: {err_group}");

    // 32-way disjunction of grouped WF pairs negates to a 32-way Cartesian product
    // of 2-element `Or`s after distribution, hitting `check_dnf_size` in `O(|F|)`.
    let huge_grouped = Ltl::Or((0..32).map(|i| al(Ltl::And(vec![wf(2 * i, 2 * i), wf(2 * i + 1, 2 * i + 1)]))).collect());
    let err_dist = check_size(&huge_grouped, &[]).expect_err("distributed DNF overflow must be rejected");
    assert!(err_dist.contains("disjunctive normal form"), "unexpected error: {err_dist}");
}

#[test]
fn distributive_groups_match_explicit_distribution_across_all_consumers() {
    let p = Ltl::State(5);
    let q = Ltl::State(6);
    let a = Ltl::Action(3);
    let b = Ltl::Action(4);

    let pairs: &[(&str, Ltl, Ltl)] = &[
        ("wf_pair", al(Ltl::And(vec![wf(0, 0), wf(1, 1)])), Ltl::And(vec![al(wf(0, 0)), al(wf(1, 1))])),
        ("wf_triple", al(Ltl::And(vec![wf(0, 0), wf(1, 1), wf(2, 2)])), Ltl::And(vec![al(wf(0, 0)), al(wf(1, 1)), al(wf(2, 2))])),
        (
            "nested_box_wf",
            al(Ltl::And(vec![al(Ltl::And(vec![wf(0, 0), wf(1, 1)])), wf(2, 2)])),
            Ltl::And(vec![al(wf(0, 0)), al(wf(1, 1)), al(wf(2, 2))]),
        ),
        ("wf_and_state_order_wf_first", al(Ltl::And(vec![wf(0, 0), p.clone()])), Ltl::And(vec![al(wf(0, 0)), al(p.clone())])),
        ("wf_and_state_order_state_first", al(Ltl::And(vec![p.clone(), wf(0, 0)])), Ltl::And(vec![al(p.clone()), al(wf(0, 0))])),
        ("wf_and_ea_state", al(Ltl::And(vec![wf(0, 0), ev(al(p.clone()))])), Ltl::And(vec![al(wf(0, 0)), al(ev(al(p.clone())))])),
        (
            "wf_and_ev_act_or_act_prop_body",
            al(Ltl::And(vec![wf(0, 0), ev(Ltl::Or(vec![a.clone(), b.clone()]))])),
            Ltl::And(vec![al(wf(0, 0)), al(ev(Ltl::Or(vec![a.clone(), b.clone()])))]),
        ),
        (
            "dual_ea_state_or_ea_act",
            ev(Ltl::Or(vec![ev(al(p.clone())), ev(al(a.clone()))])),
            Ltl::Or(vec![ev(ev(al(p.clone()))), ev(ev(al(a.clone())))]),
        ),
        ("dual_box_acts", ev(Ltl::Or(vec![al(a.clone()), al(b.clone())])), Ltl::Or(vec![ev(al(a.clone())), ev(al(b.clone()))])),
        ("dual_state_or_ea_act", ev(Ltl::Or(vec![p.clone(), ev(al(a.clone()))])), Ltl::Or(vec![ev(p.clone()), ev(ev(al(a.clone())))])),
        (
            "antecedent_wf_pair_imp_false",
            Ltl::Or(vec![not(al(Ltl::And(vec![wf(0, 0), wf(1, 1)]))), Ltl::False]),
            Ltl::Or(vec![not(Ltl::And(vec![al(wf(0, 0)), al(wf(1, 1))])), Ltl::False]),
        ),
        (
            "guarded_implication_wf_pair",
            Ltl::Or(vec![not(p.clone()), al(Ltl::And(vec![wf(0, 0), wf(1, 1)]))]),
            Ltl::Or(vec![not(p.clone()), Ltl::And(vec![al(wf(0, 0)), al(wf(1, 1))])]),
        ),
        (
            "box_wf_and_box_state_group_keeps_inner_state_group",
            al(Ltl::And(vec![al(Ltl::And(vec![p.clone(), q.clone()])), wf(0, 0)])),
            Ltl::And(vec![al(Ltl::And(vec![p.clone(), q.clone()])), al(wf(0, 0))]),
        ),
    ];

    for (name, grouped, distributed) in pairs {
        assert!(check_size(grouped, &[]).is_ok(), "{name}: grouped check_size failed");
        assert!(check_size(distributed, &[]).is_ok(), "{name}: distributed check_size failed");
        assert_eq!(F::nnf(grouped, true).simplify(), F::nnf(distributed, true).simplify(), "{name}: simplified F");
        assert_eq!(schedule_checks([grouped], &[]).unwrap(), schedule_checks([distributed], &[]).unwrap(), "{name}: schedule_checks");
        assert_eq!(
            schedule_solution_checks([grouped], &[]).unwrap(),
            schedule_solution_checks([distributed], &[]).unwrap(),
            "{name}: schedule_solution_checks"
        );
        assert_eq!(
            tableau_initial_checks([grouped], &[]).unwrap(),
            tableau_initial_checks([distributed], &[]).unwrap(),
            "{name}: tableau_initial_checks"
        );
        assert_eq!(referenced_atoms([grouped], &[]).unwrap(), referenced_atoms([distributed], &[]).unwrap(), "{name}: referenced_atoms");
        assert_eq!(super::super::reports_early(grouped, &[]), super::super::reports_early(distributed, &[]), "{name}: reports_early");
        assert_eq!(has_cycle_conditions(grouped), has_cycle_conditions(distributed), "{name}: has_cycle_conditions");
        assert_eq!(count_branches([grouped]), count_branches([distributed]), "{name}: count_branches");
        let g_sols = solutions(grouped, &[]).unwrap();
        let d_sols = solutions(distributed, &[]).unwrap();
        assert_eq!(g_sols.len(), d_sols.len(), "{name}: solution count");
        for (gs, ds) in g_sols.iter().zip(&d_sols) {
            assert_eq!(gs.tf, ds.tf, "{name}: solution tf");
            assert_eq!(gs.pem, ds.pem, "{name}: compact pem");
        }
    }
}

#[test]
fn action_free_and_propositional_cycle_bodies_stay_intact() {
    let p = Ltl::State(0);
    let q = Ltl::State(1);
    let a = Ltl::Action(0);
    let b = Ltl::Action(1);

    // State-only `[](<>p /\ <>q)` must NOT distribute (stays single `Even(Or([All(~p), All(~q)]))`).
    let state_box_and = al(Ltl::And(vec![ev(p.clone()), ev(q.clone())]));
    assert_eq!(
        F::nnf(&state_box_and, true).simplify(),
        F::Even(Box::new(F::Or(vec![
            F::All(Box::new(F::Lit { action: false, atom: 0, pos: false })),
            F::All(Box::new(F::Lit { action: false, atom: 1, pos: false })),
        ])))
    );

    // State-only `<>([]p \/ []q)` must NOT distribute (stays single `All(And([Even(~p), Even(~q)]))`).
    let state_ev_or = ev(Ltl::Or(vec![al(p.clone()), al(q.clone())]));
    assert_eq!(
        F::nnf(&state_ev_or, true).simplify(),
        F::All(Box::new(F::And(vec![
            F::Even(Box::new(F::Lit { action: false, atom: 0, pos: false })),
            F::Even(Box::new(F::Lit { action: false, atom: 1, pos: false })),
        ])))
    );

    // Pure propositional cycle bodies `WF` (`[]<>(~en \/ taken)`), `~WF` (`<>[] (en /\ ~taken)`),
    // `[]<>(A \/ B)`, and `<>[] (A /\ B)` stay intact as single PEMs.
    let wf_pos = F::nnf(&wf(0, 0), false).simplify();
    assert!(is_pem(&wf_pos), "WF positive form must remain a PEM: {wf_pos:?}");
    let wf_neg = F::nnf(&wf(0, 0), true).simplify();
    assert!(is_pem(&wf_neg), "WF negated form must remain a PEM: {wf_neg:?}");
    let ae_disj = F::nnf(&al(ev(Ltl::Or(vec![a.clone(), b.clone()]))), false).simplify();
    assert!(is_pem(&ae_disj), "[]<>(A \\/ B) must remain a PEM: {ae_disj:?}");
    let ea_conj = F::nnf(&ev(al(Ltl::And(vec![a, b]))), false).simplify();
    assert!(is_pem(&ea_conj), "<>[](A /\\ B) must remain a PEM: {ea_conj:?}");
}

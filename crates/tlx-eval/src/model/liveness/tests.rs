use super::*;

fn fixture(action: &str) -> (Arc<Interp>, LiveSpec) {
    let dir = tlx_testkit::TempDir::new("live-cache");
    let body = format!("EXTENDS Naturals\nVARIABLE x\nA == {action}\nAtom == <<A>>_x\nOther == <<x' = 2>>_x\n");
    let path = dir.write("M.tla", &tlx_testkit::module("M", &body));
    let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let Some(RootSymbol::Def(d)) = prog.lookup_root("Atom") else { panic!("missing Atom") };
    let DefKind::Op(expr) = &prog.defs[d.idx()].kind else { panic!("not an operator") };
    let atom = Atom { expr: expr.clone(), env: Env::default() };
    let ip = Interp::new(prog, Default::default()).unwrap();
    let mut live = LiveSpec::default();
    live.action_atoms.push(atom);
    live.check_action.push(tlx_live::CheckExpr::Action(0));
    live.from_steps.push(FromSteps::Bounded);
    (ip, live)
}

fn other(ip: &Interp) -> Expr {
    let def = ip.prog.defs.iter().find(|d| d.name.as_ref() == "Other").unwrap();
    let DefKind::Op(expr) = &def.kind else { panic!("not an operator") };
    expr.clone()
}

fn edge(live: &LiveSpec, ip: &Arc<Interp>, s: i64, t: i64) -> Vec<u64> {
    live.action_bits(ip, &[Value::Int(s)], &[Value::Int(t)], 1).unwrap()
}

#[test]
fn steps_same_address_replacement() {
    let (ip, mut live) = fixture("x' = 1");
    assert_eq!(edge(&live, &ip, 0, 1), [1]);
    let address = &live as *const LiveSpec;
    let mut replacement = LiveSpec::default();
    replacement.action_atoms.push(Atom { expr: other(&ip), env: Env::default() });
    replacement.check_action.push(tlx_live::CheckExpr::Action(0));
    replacement.from_steps.push(FromSteps::Bounded);
    live = replacement;
    assert_eq!(&live as *const LiveSpec, address);
    assert_eq!(edge(&live, &ip, 0, 1), [0]);
    assert_eq!(edge(&live, &ip, 0, 2), [1]);
}

#[test]
fn steps_changed_atom_count() {
    let (ip, mut live) = fixture("x' = 1");
    assert_eq!(edge(&live, &ip, 0, 1), [1]);
    let atom = live.action_atoms[0].clone();
    live.action_atoms.push(atom);
    live.check_action.push(tlx_live::CheckExpr::Action(1));
    live.from_steps.push(FromSteps::Bounded);
    assert_eq!(edge(&live, &ip, 0, 1), [3]);
    live.action_atoms.truncate(1);
    live.check_action.truncate(1);
    assert_eq!(edge(&live, &ip, 0, 1), [1]);
}

#[test]
fn steps_replaced_atom_same_count() {
    let (ip, mut live) = fixture("x' = 1");
    assert_eq!(edge(&live, &ip, 0, 1), [1]);
    live.action_atoms[0].expr = other(&ip);
    assert_eq!(edge(&live, &ip, 0, 1), [0]);
    assert_eq!(edge(&live, &ip, 0, 2), [1]);
}

#[test]
fn steps_repeated_spec_hits_cache_and_clone_resets_it() {
    let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let (ip, mut live) = fixture("x' = 1");
    assert_eq!(edge(&live, &ip, 0, 1), [1]);
    let cached = STEPS.with(|steps| match &steps.borrow().atoms[0] {
        AngleSteps::Steps(set, _) => set.clone(),
        _ => panic!("not enumerated"),
    });
    assert_eq!(edge(&live, &ip, 0, 2), [0]);
    STEPS.with(|steps| {
        let steps = steps.borrow();
        let AngleSteps::Steps(set, _) = &steps.atoms[0] else { panic!("not enumerated") };
        assert!(Arc::ptr_eq(set, &cached));
    });
    live = live.clone();
    assert_eq!(edge(&live, &ip, 0, 1), [1]);
    STEPS.with(|steps| {
        let steps = steps.borrow();
        let AngleSteps::Steps(set, _) = &steps.atoms[0] else { panic!("not enumerated") };
        assert!(!Arc::ptr_eq(set, &cached));
    });
}

#[test]
fn steps_bounded_fallback_and_policy_mutation() {
    let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let (ip, mut live) = fixture(r"x' \in 1..65");
    for s in 0..i64::from(STEPS_OVER) {
        assert_eq!(edge(&live, &ip, s, 65), [1]);
        assert_eq!(edge(&live, &ip, s, 66), [0]);
    }
    STEPS.with(|steps| {
        let steps = steps.borrow();
        assert_eq!(steps.over, [STEPS_OVER]);
        assert_eq!(steps.off, [true]);
    });
    live.from_steps[0] = FromSteps::Covered;
    assert_eq!(edge(&live, &ip, 7, 65), [1]);
    STEPS.with(|steps| {
        let steps = steps.borrow();
        assert_eq!(steps.over, [0]);
        assert_eq!(steps.off, [false]);
        assert!(matches!(steps.atoms[0], AngleSteps::Steps(..)));
    });
}

#[test]
fn steps_failed_enumeration_preserves_direct_evaluation() {
    let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let (ip, live) = fixture("x' = x'");
    assert_eq!(edge(&live, &ip, 0, 1), [1]);
    assert_eq!(edge(&live, &ip, 0, 0), [0]);
    assert_eq!(edge(&live, &ip, 1, 2), [1]);
    STEPS.with(|steps| {
        let steps = steps.borrow();
        assert_eq!(steps.off, [true]);
        assert!(matches!(steps.atoms[0], AngleSteps::Eval));
    });
}

#[test]
fn steps_sequential_models_clear_failed_enumeration() {
    let mut model = fixture("x' = x'");
    assert_eq!(edge(&model.1, &model.0, 0, 1), [1]);
    model = fixture("x' = 2");
    assert_eq!(edge(&model.1, &model.0, 0, 1), [0]);
    assert_eq!(edge(&model.1, &model.0, 0, 2), [1]);
    STEPS.with(|steps| assert_eq!(steps.borrow().off, [false]));
}

#[test]
fn steps_state_enabled_observes_atom_mutation() {
    let (ip, mut live) = fixture("x' = 1");
    let enabled = Expr::new(ExprKind::Builtin { op: B::Enabled, args: vec![live.action_atoms[0].expr.clone()] }, Span::default());
    live.state_atoms.push(StateAtom::Pred(Atom { expr: enabled, env: Env::default() }));
    live.enabled_steps.push(Some(0));
    live.check_state.push(tlx_live::CheckExpr::State(0));
    assert_eq!(live.state_bits(&ip, &[Value::Int(2)], 1, &[]).unwrap(), [1]);
    live.action_atoms[0].expr = other(&ip);
    assert_eq!(live.state_bits(&ip, &[Value::Int(2)], 1, &[]).unwrap(), [0]);
}

#[test]
fn steps_changed_interpreter_invalidates_same_spec() {
    let (ip, live) = fixture("x' = 1");
    assert_eq!(edge(&live, &ip, 0, 1), [1]);
    let (ip2, _) = fixture("x' = 2");
    assert_eq!(edge(&live, &ip2, 0, 1), [0]);
    assert_eq!(edge(&live, &ip2, 0, 2), [1]);
}

#[test]
fn steps_cache_tracks_bfs_level() {
    let dir = tlx_testkit::TempDir::new("live-level");
    let body = "EXTENDS Naturals, TLC\nVARIABLE x\nA == x' = TLCGet(\"level\")\nAtom == <<A>>_x\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let Some(RootSymbol::Def(d)) = prog.lookup_root("Atom") else { panic!("missing Atom") };
    let DefKind::Op(expr) = &prog.defs[d.idx()].kind else { panic!("not an operator") };
    let atom = Atom { expr: expr.clone(), env: Env::default() };
    let ip = Interp::new(prog, Default::default()).unwrap();
    let mut live = LiveSpec::default();
    live.action_atoms.push(atom.clone());
    live.check_action.push(tlx_live::CheckExpr::Action(0));
    live.from_steps.push(FromSteps::Bounded);
    let enabled = Expr::new(ExprKind::Builtin { op: B::Enabled, args: vec![atom.expr] }, Span::default());
    live.state_atoms.push(StateAtom::Pred(Atom { expr: enabled, env: Env::default() }));
    live.enabled_steps.push(Some(0));
    live.check_state.push(tlx_live::CheckExpr::State(0));

    // Same state `x = 1`, different BFS levels: at level 1, A steps to x' = 1 (no change);
    // at level 2, A steps to x' = 2 (changes x).
    assert_eq!(live.action_bits(&ip, &[Value::Int(1)], &[Value::Int(2)], 1).unwrap(), [0]);
    assert_eq!(live.state_bits(&ip, &[Value::Int(1)], 1, &[]).unwrap(), [0]);
    assert_eq!(live.action_bits(&ip, &[Value::Int(1)], &[Value::Int(2)], 2).unwrap(), [1]);
    assert_eq!(live.state_bits(&ip, &[Value::Int(1)], 2, &[]).unwrap(), [1]);
}

#[test]
fn prune_unreferenced_atoms_compacts_and_keeps_transitive_actions() {
    let (ip, mut live) = fixture("x' = 1");
    let a0 = live.action_atoms[0].clone();
    let a1 = Atom { expr: other(&ip), env: Env::default() };
    let a2 = a0.clone();
    // Actions: 0 (dead), 1 (kept transitively via state 1 EnabledVia), 2 (kept via enabled_steps of state 2 + fairness).
    live.action_atoms.push(a1);
    live.action_atoms.push(a2);
    live.from_steps.push(FromSteps::Covered);
    live.from_steps.push(FromSteps::Bounded);

    let dummy = Atom { expr: Expr::new(ExprKind::Bool(true), Span::default()), env: Env::default() };
    // States: 0 (dead), 1 (live EnabledVia(1)), 2 (live Pred with enabled_steps=Some(2)).
    live.state_atoms.push(StateAtom::Pred(dummy.clone()));
    live.state_atoms.push(StateAtom::EnabledVia(1, dummy.clone()));
    live.state_atoms.push(StateAtom::Pred(dummy));
    live.enabled_steps = vec![None, None, Some(2)];
    live.fairness.push(Fair { strong: false, enabled: 2, taken: 2 });

    let prop = Ltl::And(vec![Ltl::State(1), Ltl::Or(vec![Ltl::True, Ltl::State(0), Ltl::Action(0)])]);
    live.props.push(("P".into(), prop.clone()));
    live.alone.push(prop);

    // Prime thread-local STEPS cache before pruning so we verify generation rotation.
    live.check_action = vec![tlx_live::CheckExpr::Action(0), tlx_live::CheckExpr::Action(1), tlx_live::CheckExpr::Action(2)];
    assert_eq!(edge(&live, &ip, 0, 1), [0b101]);
    live.check_action.clear();
    let gen_actions = live.action_atoms.generation.clone();
    let gen_from = live.from_steps.generation.clone();

    // Only state 1 and state 2 are marked directly; action 1 must survive via EnabledVia(1)
    // and action 2 via enabled_steps[2] == Some(2).
    live.prune_unreferenced_atoms(&[1, 2], &[]);
    live.check_action = vec![tlx_live::CheckExpr::Action(0), tlx_live::CheckExpr::Action(1)];

    assert!(!Arc::ptr_eq(&gen_actions, &live.action_atoms.generation));
    assert!(!Arc::ptr_eq(&gen_from, &live.from_steps.generation));
    assert_eq!(live.state_atoms.len(), 2);
    assert_eq!(live.action_atoms.len(), 2);
    assert_eq!(&*live.from_steps, &[FromSteps::Covered, FromSteps::Bounded]);
    assert!(matches!(live.state_atoms[0], StateAtom::EnabledVia(0, _)));
    assert_eq!(live.enabled_steps, vec![None, Some(1)]);
    assert_eq!((live.fairness[0].enabled, live.fairness[0].taken), (1, 1));
    // Live atoms compact to 0..2; pruned state/action 0 move to tail index 2
    // without altering formula structure.
    let expected_ltl = Ltl::And(vec![Ltl::State(0), Ltl::Or(vec![Ltl::True, Ltl::State(2), Ltl::Action(2)])]);
    assert_eq!(live.props[0].1, expected_ltl);
    assert_eq!(live.alone[0], expected_ltl);
    // After compaction: action 0 is `Other` (`x' = 2`), action 1 is `Atom` (`x' = 1`).
    assert_eq!(edge(&live, &ip, 0, 1), [0b10]);
    assert_eq!(edge(&live, &ip, 0, 2), [0b01]);
}

#[test]
fn action_equiv_builds_single_action_atom_and_const_eval_error_marks_eval() {
    let dir = tlx_testkit::TempDir::new("live-equiv-unit");
    let body = "EXTENDS Integers\n\
        VARIABLE x\n\
        Init == x \\in {}\n\
        Next == UNCHANGED x\n\
        PropOk == []<>(LET d == 0 IN ((CASE FALSE -> FALSE) <=> (x' = x)))\n\
        PropErr == (1 \\div 0 = 0) ~> (x = 0)\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let cfg_ok = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nPROPERTY PropOk\n").unwrap();
    let prog_ok = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip_ok = Interp::new(prog_ok, cfg_ok).unwrap();
    let model_ok = crate::model::InterpModel::new(ip_ok).unwrap();
    assert_eq!(model_ok.live.state_atoms.len(), 0);
    assert_eq!(model_ok.live.action_atoms.len(), 1);

    let cfg_err = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nPROPERTY PropErr\n").unwrap();
    let prog_err = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip_err = Interp::new(prog_err, cfg_err).unwrap();
    let err = match crate::model::InterpModel::new(ip_err) {
        Ok(_) => panic!("expected startup division-by-zero error"),
        Err(err) => err,
    };
    assert_eq!(err.config, Some(ConfigErrorKind::Eval));
    assert_eq!(err.kind, tlx_runtime::ErrorKind::DivisionByZero);
}

#[test]
fn eval_particles_short_circuits_and_memoizes_inline_and_heap() {
    for total in [4usize, 70usize] {
        let mut live = LiveSpec::default();
        let dummy = Atom { expr: Expr::new(ExprKind::Bool(true), Span::default()), env: Env::default() };
        for _ in 0..total {
            live.state_atoms.push(StateAtom::Pred(dummy.clone()));
        }
        let last = (total - 1) as u32;
        let guard = (total - 2) as u32;
        let pem = 0u32;
        live.check_state = vec![tlx_live::CheckExpr::State(pem)];
        live.tableau = tlx_live::StateCheckTrie::from_particles([[(guard, true), (last, false)], [(guard, false), (pem, true)]]);

        let mut calls = vec![0usize; total];
        let mut memo = tlx_live::AtomMemo::new(live.state_atoms.len());
        let bits = live
            .eval_state_bits_in(&mut memo, |i| -> Result<bool, ()> {
                calls[i] += 1;
                if i == last as usize {
                    panic!("trailing atom {last} must be short-circuited when guard {guard} is false");
                }
                Ok(i == pem as usize)
            })
            .unwrap();
        assert_eq!(calls[pem as usize], 1, "check_state atom reused across particles (total={total})");
        assert_eq!(calls[guard as usize], 1, "shared tableau atom evaluated once per state (total={total})");
        assert_eq!(calls[last as usize], 0);
        assert_eq!(bits[0] & 1, 1);
        assert_eq!((bits[guard as usize / 64] >> (guard as usize % 64)) & 1, 0);
        assert_eq!((bits[last as usize / 64] >> (last as usize % 64)) & 1, 0);
    }
}

#[test]
fn angle_action_atom_short_circuits_stuttering_and_preserves_sub_errors() {
    let dir = tlx_testkit::TempDir::new("live-angle-order");
    let body = "EXTENDS Sequences\n\
        VARIABLE x\n\
        AngleCase == <<CASE x = 1 -> FALSE>>_x\n\
        BoxCase == [CASE x = 1 -> FALSE]_x\n\
        BrokenSubSrc == <<FALSE>>_(Head(<<>>))\n\
        BrokenSubDst == <<FALSE>>_(IF x = 1 THEN 1 ELSE Head(<<>>))\n\
        BrokenSubSteps == <<x' = 2>>_(IF x = 1 THEN 1 ELSE Head(<<>>))\n\
        TypeErrSub == <<FALSE>>_x\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip = Interp::new(prog, Default::default()).unwrap();
    let def_expr = |name: &str| {
        let def = ip.prog.defs.iter().find(|d| d.name.as_ref() == name).unwrap();
        let DefKind::Op(expr) = &def.kind else { panic!("not an op") };
        expr.clone()
    };

    // 1. Stuttering step short-circuits `A` without poisoning `Steps::off`,
    //    while a changed step evaluates `A` (and fails when `CASE` has no true arm).
    let mut live = LiveSpec::default();
    live.action_atoms.push(Atom { expr: def_expr("AngleCase"), env: Env::default() });
    live.check_action.push(tlx_live::CheckExpr::Action(0));
    live.from_steps.push(FromSteps::Bounded);
    assert_eq!(live.action_bits(&ip, &[Value::Int(0)], &[Value::Int(0)], 1).unwrap(), [0]);
    STEPS.with(|steps| assert_eq!(steps.borrow().off, [false], "stuttering step must not enumerate A or poison cache"));
    assert_eq!(live.action_bits(&ip, &[Value::Int(1)], &[Value::Int(0)], 1).unwrap(), [0]);
    let err = live.action_bits(&ip, &[Value::Int(0)], &[Value::Int(1)], 1).unwrap_err();
    assert!(err.to_string().contains("CASE"), "unexpected error: {err}");

    // 2. Direct `eval_action_atom` preserves `[A]_v` order (`A` before `v' = v`).
    let mut box_live = LiveSpec::default();
    box_live.action_atoms.push(Atom { expr: def_expr("BoxCase"), env: Env::default() });
    let err = box_live.eval_action_atom(&ip, 0, &[Value::Int(0)], &[Value::Int(0)], 1).unwrap_err();
    assert!(err.to_string().contains("CASE"), "BoxAction must still evaluate A first: {err}");

    // 3. `Steps` must not swallow subscript errors on `s`, on `t`, or in `eq_tlc`,
    //    even when `A` has 0 steps (`FALSE`) or `t` is not in `succ`.
    for (name, s, t, needle) in [
        ("BrokenSubSrc", Value::Int(0), Value::Int(0), "Head"),
        ("BrokenSubSrc", Value::Int(0), Value::Int(1), "Head"),
        ("BrokenSubDst", Value::Int(1), Value::Int(0), "Head"),
        ("BrokenSubSteps", Value::Int(1), Value::Int(0), "Head"),
        ("TypeErrSub", Value::set_from(vec![Value::Int(1)]).unwrap(), Value::str("a"), "equality"),
    ] {
        let mut spec = LiveSpec::default();
        spec.action_atoms.push(Atom { expr: def_expr(name), env: Env::default() });
        spec.check_action.push(tlx_live::CheckExpr::Action(0));
        spec.from_steps.push(FromSteps::Bounded);
        let err = spec.action_bits(&ip, std::slice::from_ref(&s), std::slice::from_ref(&t), 1).unwrap_err();
        assert!(err.to_string().contains(needle), "{name} ({s} -> {t}): expected {needle}, got {err}");
    }

    // 4. `ENABLED <<FALSE>>_(Head(<<>>))` falls back from `Steps::enabled` to direct
    //    `ENABLED` evaluation (which enumerates `FALSE` first and returns `false`),
    //    while `action_bits` on the same spec still reports the `Head(<<>>)` error.
    let mut en_spec = LiveSpec::default();
    let angle = def_expr("BrokenSubSrc");
    let enabled = Expr::new(ExprKind::Builtin { op: B::Enabled, args: vec![angle.clone()] }, Span::default());
    en_spec.action_atoms.push(Atom { expr: angle, env: Env::default() });
    en_spec.check_action.push(tlx_live::CheckExpr::Action(0));
    en_spec.from_steps.push(FromSteps::Bounded);
    en_spec.state_atoms.push(StateAtom::Pred(Atom { expr: enabled, env: Env::default() }));
    en_spec.enabled_steps.push(Some(0));
    en_spec.check_state.push(tlx_live::CheckExpr::State(0));
    assert_eq!(en_spec.state_bits(&ip, &[Value::Int(0)], 1, &[]).unwrap(), [0]);
    let err = en_spec.action_bits(&ip, &[Value::Int(0)], &[Value::Int(0)], 1).unwrap_err();
    assert!(err.to_string().contains("Head"), "unexpected error: {err}");

    // 5. `action_masks`-skipped edges (`mask = Some(&[0])`) still validate `v`
    //    and `eq_tlc(v, v')` (surfacing subscript errors) while skipping `A`.
    let mut masked_err = LiveSpec::default();
    masked_err.action_atoms.push(Atom { expr: def_expr("AngleCase"), env: Env::default() });
    masked_err.check_action.push(tlx_live::CheckExpr::Action(0));
    // Valid comparable changed step (0 -> 1): `AngleCase` would fail if `A` ran,
    // so masked `Ok([0])` proves `A` is still skipped when `sub` succeeds.
    assert_eq!(masked_err.action_bits_only(&ip, &[Value::Int(0)], &[Value::Int(1)], 1, Some(&[0])).unwrap(), [0]);
    // Incomparable values on masked edge must surface `eq_tlc` error.
    let s_set = Value::set_from(vec![Value::Int(1)]).unwrap();
    let t_str = Value::str("a");
    let err = masked_err.action_bits_only(&ip, std::slice::from_ref(&s_set), std::slice::from_ref(&t_str), 1, Some(&[0])).unwrap_err();
    assert!(err.to_string().contains("equality"), "masked incomparable sub must fail: {err}");
    // Non-variable broken subscript on masked edge must surface `Head` error.
    let mut masked_head = LiveSpec::default();
    masked_head.action_atoms.push(Atom { expr: def_expr("BrokenSubDst"), env: Env::default() });
    masked_head.check_action.push(tlx_live::CheckExpr::Action(0));
    let err = masked_head.action_bits_only(&ip, &[Value::Int(1)], &[Value::Int(0)], 1, Some(&[0])).unwrap_err();
    assert!(err.to_string().contains("Head"), "masked broken sub must fail: {err}");
}

#[test]
fn live_spec_remaps_check_trie_after_pruning_and_preserves_static_tbgraph() {
    let dir = tlx_testkit::TempDir::new("live-trie-remap");
    let body = "EXTENDS Integers, Sequences\n\
        VARIABLE x\n\
        Init == x = 1\n\
        Next == x' = 1\n\
        P == Head(<<>>) = x\n\
        Q == x >= 0\n\
        PropPrune == (FALSE ~> (x = 99)) /\\ ((\\A q \\in {1, 2, 3} : <>P ~> Q) ~> Q)\n\
        PropStaticNode == [](x = 0 => [](x = 1 => P))\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));

    // Pruned leading atom (`x = 99` in `FALSE ~> (x = 99)`) shifts all surviving
    // state-atom indices down; remapped `StateCheckTrie` must remain in bounds
    // and short-circuit `P` at `~Q`.
    let cfg_prune = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nPROPERTY PropPrune\n").unwrap();
    let prog_prune = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip_prune = Interp::new(prog_prune, cfg_prune).unwrap();
    let model_prune = crate::model::InterpModel::new(ip_prune).unwrap();
    assert!(model_prune.live.tableau.all_atoms_lt(model_prune.live.state_atoms.len()));
    model_prune.live.eval_tableau(&model_prune.ip, &[Value::Int(1)], 1).expect("remapped trie must short-circuit P");

    // Static non-initial `TBGraph` node `[x = 1, ~P]` must still be checked and fail.
    let cfg_static = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nPROPERTY PropStaticNode\n").unwrap();
    let prog_static = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip_static = Interp::new(prog_static, cfg_static).unwrap();
    let model_static = crate::model::InterpModel::new(ip_static).unwrap();
    let err = model_static.live.eval_tableau(&model_static.ip, &[Value::Int(1)], 1).unwrap_err();
    assert!(err.to_string().contains("Head"), "expected Head error on static non-initial node, got {err}");
}

#[test]
fn live_spec_remaps_check_action_after_pruning_leading_dead_action_atom() {
    let dir = tlx_testkit::TempDir::new("live-action-remap");
    let body = "EXTENDS Integers, Sequences\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = x\n\
        Bad == Head(<<>>)\n\
        Prop == (FALSE ~> <>(<<x' = 1>>_x)) /\\ WF_Bad(FALSE)\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let cfg = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nPROPERTY Prop\n").unwrap();
    let prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip = Interp::new(prog, cfg).unwrap();
    let model = crate::model::InterpModel::new(ip).unwrap();
    // Dead leading action atom `<<x' = 1>>_x` is pruned; surviving `WF_Bad(FALSE)`
    // remaps to state 0 / action 0 and short-circuits `Bad` cleanly.
    assert_eq!(model.live.state_atoms.len(), 1);
    assert_eq!(model.live.action_atoms.len(), 1);
    assert_eq!(
        model.live.check_action,
        vec![tlx_live::CheckExpr::And(vec![
            tlx_live::CheckExpr::State(0),
            tlx_live::CheckExpr::Not(Box::new(tlx_live::CheckExpr::Action(0))),
        ])]
    );
    let mut memo = tlx_runtime::SourceMemo::default();
    let step = model.live.action_bits_in(&model.ip, &mut memo.state, &[Value::Int(0)], &[Value::Int(0)], 1, None).unwrap();
    assert_eq!(step, [0]);
    assert_eq!(memo.state.get(0), Some(false));
    let sbits = model.live.state_bits_in(&model.ip, &mut memo, &[Value::Int(0)], 1, &[&step]).unwrap();
    assert_eq!(sbits, [0]);
}

#[test]
fn atom_memo_inline_and_heap_round_trip() {
    let mut memo = tlx_live::AtomMemo::default();
    memo.set(0, true);
    memo.set(5, false);
    memo.set(63, true);
    assert_eq!(memo.get(0), Some(true));
    assert_eq!(memo.get(5), Some(false));
    assert_eq!(memo.get(63), Some(true));
    assert_eq!(memo.get(1), None);
    assert_eq!(memo.to_bits(64), vec![(1u64 << 0) | (1u64 << 63)]);
    // Overwriting true -> false clears the bit.
    memo.set(0, false);
    assert_eq!(memo.get(0), Some(false));
    assert_eq!(memo.to_bits(64), vec![1u64 << 63]);
    // Promoting inline -> heap preserves cached entries.
    memo.ensure(130);
    assert_eq!(memo.get(0), Some(false));
    assert_eq!(memo.get(5), Some(false));
    assert_eq!(memo.get(63), Some(true));
    assert_eq!(memo.get(64), None);
    memo.set(129, true);
    assert_eq!(memo.to_bits(130), vec![1u64 << 63, 0, 1u64 << 1]);
    memo.clear();
    assert_eq!(memo.get(63), None);
    assert_eq!(memo.get(129), None);
    assert_eq!(memo.to_bits(130), vec![0, 0, 0]);
}

#[test]
fn label_actions_excludes_guard_actions_and_keeps_standalone_wf_masked() {
    let dir = tlx_testkit::TempDir::new("live-label-guards");
    let body = "EXTENDS Integers, Sequences\n\
        VARIABLE x\n\
        Init == x = 0\n\
        A == x' = 1 - x\n\
        B == x = 0 /\\ x' = 1\n\
        Next == A \\/ B\n\
        PropGuard == ~([]<>(<<A>>_x) \\/ []<>(<<Head(<<>>) = x'>>_x))\n\
        PropWf == WF_x(A)\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));

    // Merged `[]<>` disjunction uses `<<A>>_x` as a non-tail short-circuit guard:
    // `label_actions` must exclude it from `action_masks.decided`.
    let cfg_guard = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nPROPERTY PropGuard\n").unwrap();
    let prog_guard = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip_guard = Interp::new(prog_guard, cfg_guard).unwrap();
    let model_guard = crate::model::InterpModel::new(ip_guard).unwrap();
    assert!(model_guard.live.action_masks.is_none(), "guard action <<A>>_x must not be masked");

    // Standalone `WF_x(A)` has `<<A>>_x` only in tail position: `label_actions`
    // retains the mask decision and standalone WF fast path.
    let cfg_wf = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nPROPERTY PropWf\n").unwrap();
    let prog_wf = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip_wf = Interp::new(prog_wf, cfg_wf).unwrap();
    let model_wf = crate::model::InterpModel::new(ip_wf).unwrap();
    let masks = model_wf.live.action_masks.as_ref().expect("standalone WF action must remain masked");
    assert_eq!(masks.decided, vec![1u64], "standalone WF <<A>>_x should stay decided in action_masks");
}

#[test]
fn steps_from_distinguishes_extensionally_equal_domain_witnesses_and_evicts_on_shrink_and_drop() {
    let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    struct ResetPressure;
    impl Drop for ResetPressure {
        fn drop(&mut self) {
            tlx_runtime::cache_mem::reset_pressure();
        }
    }
    let _reset = ResetPressure;
    tlx_runtime::cache_mem::reset_pressure();

    let dir = tlx_testkit::TempDir::new("live-steps-witness");
    // `ToString(DOMAIN x)` observes the domain witness: `<<1, 2>>` has domain
    // `1..2` (`"1..2"`), while `[i \in {1, 2} |-> i]` has domain `{1, 2}` (`"{1, 2}"`).
    // Adding an independent disjunct `B` ensures `A` is a strict subaction of `Next`
    // (`next_steps[0] == false`, `from_steps[0] != No`) so `STEPS` handles `<<A>>_v`.
    let body = "EXTENDS Integers, TLC\n\
        VARIABLES x, out\n\
        Init == x = <<1, 2>> /\\ out = \"\"\n\
        A == out' = ToString(DOMAIN x) /\\ UNCHANGED x\n\
        B == out' = \"other\" /\\ UNCHANGED x\n\
        Next == A \\/ B\n\
        Spec == Init /\\ [][Next]_<<x, out>> /\\ WF_<<x, out>>(A)\n\
        Prop == <> (out = \"1..2\")\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let cfg = tlx_front::cfg::parse_cfg("SPECIFICATION Spec\nPROPERTY Prop\n").unwrap();
    let prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let mut ip = Interp::new(prog, cfg).unwrap();
    Arc::get_mut(&mut ip).unwrap().set_paranoid(false);
    let model = crate::model::InterpModel::new(ip).unwrap();
    assert!(!model.live.next_steps.first().copied().unwrap_or(false), "A must route through STEPS, not step_atom");
    assert_ne!(model.live.from_steps.first().copied().unwrap_or_default(), FromSteps::No, "A must use STEPS enumeration");

    let tuple_val = Value::tuple(vec![Value::Int(1), Value::Int(2)]);
    let fcn_val = Value::Fcn(Arc::from([(Value::Int(1), Value::Int(1)), (Value::Int(2), Value::Int(2))]), tlx_value::FcnDom::Enumerated);
    assert_eq!(tuple_val, fcn_val, "Tuple and Enumerated Fcn must be extensionally equal");
    assert!(!tuple_val.exact_eq(&fcn_val), "Tuple and Enumerated Fcn must differ in exact_eq");

    let s_tuple = [tuple_val.clone(), Value::str("")];
    let s_fcn = [fcn_val.clone(), Value::str("")];
    let t_tuple_str = [tuple_val, Value::str("1..2")];
    let t_fcn_str = [fcn_val, Value::str("{1, 2}")];

    // Evaluating on `s_tuple` populates `STEPS` for `s_tuple`; immediately evaluating
    // on extensionally equal `s_fcn` must invalidate `STEPS` and recompute for `s_fcn`.
    let b1 = model.live.action_bits(&model.ip, &s_tuple, &t_tuple_str, 0).unwrap();
    assert_eq!(b1[0] & 1, 1, "A holds for Tuple -> \"1..2\"");
    assert!(model.live.steps_cache_active(&model.ip));

    let b2 = model.live.action_bits(&model.ip, &s_fcn, &t_tuple_str, 0).unwrap();
    assert_eq!(b2[0] & 1, 0, "STEPS must not conflate Fcn with Tuple source state");

    let b3 = model.live.action_bits(&model.ip, &s_fcn, &t_fcn_str, 0).unwrap();
    assert_eq!(b3[0] & 1, 1, "A holds for Fcn -> \"{{1, 2}}\"");

    // Stage 1 memory pressure (`cache_mem::shrink`) clears `STEPS` on next access.
    assert!(tlx_runtime::cache_mem::shrink());
    STEPS.with(|steps| {
        let mut st = steps.borrow_mut();
        st.sync_epoch_and_liveness();
        assert!(st.spec.is_none() && st.src.is_empty(), "STEPS must clear on cache_mem epoch advance");
    });

    // Repopulate and verify `Drop for Interp` evicts `STEPS`.
    let _ = model.live.action_bits(&model.ip, &s_tuple, &t_tuple_str, 0).unwrap();
    assert!(model.live.steps_cache_active(&model.ip));
    drop(model);
    STEPS.with(|steps| {
        let st = steps.borrow();
        assert!(st.spec.is_none() && st.src.is_empty(), "Drop for Interp must evict STEPS");
    });
}

#[test]
fn recursive_temporal_constant_guard_resolves_past_depth_64_and_rejects_divergence() {
    let dir = tlx_testkit::TempDir::new("live-rec-temporal-depth");
    let body = "EXTENDS Naturals\n\
        VARIABLE x\n\
        RECURSIVE ap_2(_)\n\
        ap_2(n) == IF n = 0 THEN <>(x = TRUE) ELSE ap_2(n - 1)\n\
        RECURSIVE ap_let(_)\n\
        ap_let(n) == LET m == n IN IF m = 0 THEN <>(x = TRUE) ELSE ap_let(m - 1)\n\
        RECURSIVE div(_)\n\
        div(n) == IF n < 0 THEN <>(x = TRUE) ELSE div(n + 1)\n\
        Spec == x = TRUE /\\ [][x' = ~x]_x /\\ WF_x(x' = ~x)\n\
        Prop64 == ap_2(64)\n\
        Prop150 == ap_2(150)\n\
        PropLet80 == ap_let(80)\n\
        PropDiv == div(0)\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));

    for prop in ["Prop64", "Prop150", "PropLet80"] {
        let cfg = tlx_front::cfg::parse_cfg(&format!("SPECIFICATION Spec\nPROPERTY {prop}\n")).unwrap();
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        let model = crate::model::InterpModel::new(ip).unwrap_or_else(|e| panic!("{prop} must succeed: {e}"));
        assert_eq!(model.live.props.len(), 1, "{prop}");
        assert!(
            matches!(model.live.alone.as_slice(), [Ltl::Eventually(inner)] if matches!(**inner, Ltl::State(_))),
            "{prop} must reduce to <>(x = TRUE), got {:?}",
            model.live.alone
        );
    }

    // Genuinely divergent temporal recursion must still fail cleanly with stack overflow.
    let cfg_div = tlx_front::cfg::parse_cfg("SPECIFICATION Spec\nPROPERTY PropDiv\n").unwrap();
    let prog_div = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip_div = Interp::new(prog_div, cfg_div).unwrap();
    let err = match crate::model::InterpModel::new(ip_div) {
        Ok(_) => panic!("PropDiv must fail with stack overflow"),
        Err(e) => e,
    };
    assert!(err.to_string().contains("stack overflow"), "unexpected PropDiv error: {err}");
}

#[test]
fn liveness_folds_empty_const_quants_if_and_let_and_preserves_nonfolding_boundaries() {
    let dir = tlx_testkit::TempDir::new("live-const-fold");
    let body = "EXTENDS Integers, Sequences\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == UNCHANGED x\n\
        E == {}\n\
        Wrap(S) == \\E q \\in S : x = q\n\
        Bad == Head(<<>>) = x\n\
        PropEmptyExists == (\\E q \\in {} : x = q) ~> Bad\n\
        PropEmptyExistsDef == (\\E q \\in E : x = q) ~> Bad\n\
        PropEmptyExistsTemp == (\\E q \\in {} : <>(x = q)) ~> Bad\n\
        PropMultiLeft == (\\E q \\in {}, r \\in {1} : x = q + r) ~> Bad\n\
        PropMultiRight == (\\E q \\in {1}, r \\in {} : x = q + r) ~> Bad\n\
        PropStreamEmpty == (\\E q \\in (SUBSET {1}) \\ {{}, {1}} : x \\in q) ~> Bad\n\
        PropConstIf == (IF 1 = 2 THEN x = 1 ELSE FALSE) ~> Bad\n\
        PropShortIf == (IF (1 = 1 \\/ x = 1) THEN FALSE ELSE x = 1) ~> Bad\n\
        PropShortIfAction == ~[]<>(LET d == 0 IN (IF (1 = 1 \\/ <<x' = 1>>_x) THEN FALSE ELSE (Head(<<>>) = x')))\n\
        PropLetUnused == (LET D == x = 1 IN FALSE) ~> Bad\n\
        PropLetEmpty == (LET S == {} IN \\E q \\in S : x = q) ~> Bad\n\
        PropTautExists == (\\E q \\in {} : x = q) => <>Bad\n\
        PropTautForallOr == (\\A q \\in {} : x = q) \\/ <>Bad\n\
        PropTautForallImp == <>Bad => (\\A q \\in {} : x = q)\n\
        PropNonEmpty == (\\E q \\in 1..50 : x = q) ~> (x = 0)\n\
        PropWrap == Wrap({}) ~> Bad\n\
        PropAndCompound == ((\\E q \\in {} : x = q) /\\ (x = 0)) ~> Bad\n\
        PropStateBound == (\\E q \\in {}, r \\in {x} : x = r) ~> Bad\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));

    let load_model = |prop: &str| {
        let cfg = tlx_front::cfg::parse_cfg(&format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n")).unwrap();
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        crate::model::InterpModel::new(ip)
    };

    for prop in [
        "PropEmptyExists",
        "PropEmptyExistsDef",
        "PropEmptyExistsTemp",
        "PropMultiLeft",
        "PropMultiRight",
        "PropStreamEmpty",
        "PropConstIf",
        "PropShortIf",
        "PropShortIfAction",
        "PropLetUnused",
        "PropLetEmpty",
    ] {
        let model = load_model(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert!(model.live.state_atoms.is_empty(), "{prop}: expected all dead state atoms pruned");
        assert!(model.live.action_atoms.is_empty(), "{prop}: expected no action atoms");
        assert!(!tlx_live::is_tautology(model.live.alone.iter()), "{prop}: ~> is not a tautology");
    }

    for prop in ["PropTautExists", "PropTautForallOr", "PropTautForallImp"] {
        let model = load_model(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert!(model.live.state_atoms.is_empty(), "{prop}: expected all dead state atoms pruned");
        assert!(
            tlx_live::is_tautology(model.live.props.iter().map(|(_, f)| f)),
            "{prop}: must be detected as a tautology by tlx_live::is_tautology"
        );
    }

    // Non-empty non-temporal quantifier stays a single StateAtom in O(1) (CODE-15).
    let non_empty = load_model("PropNonEmpty").unwrap();
    assert_eq!(non_empty.live.state_atoms.len(), 2, "PropNonEmpty must keep 1 LHS + 1 RHS state atom");

    // Non-folding TLC boundaries keep both LHS and RHS state atoms alive.
    for prop in ["PropWrap", "PropAndCompound", "PropStateBound"] {
        let model = load_model(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert_eq!(model.live.state_atoms.len(), 2, "{prop}: must keep both LHS and RHS state atoms");
    }
}

#[test]
fn speculative_liveness_probes_skip_effectful_guards_and_bounds_while_folding_pure() {
    let dir = tlx_testkit::TempDir::new("live-effect-guard");
    let marker = dir.path().join("marker");
    let marker_lit = marker.to_string_lossy().replace('\\', "\\\\").replace('"', "\\\"");
    let body = format!(
        "EXTENDS Integers, Sequences, TLC, IOUtils\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == UNCHANGED x\n\
        Bad == Head(<<>>) = x\n\
        Monitor == FALSE\n\
        RunMarker(want) == IOExec(<<\"sh\", \"-c\", \"echo ran >> {marker_lit}\">>).exitValue = want\n\
        PropIoIf == <>(IF IOExec(<<\"sh\", \"-c\", \"echo ran >> {marker_lit}\">>).exitValue = 0 /\\ x = 0 THEN x = 0 ELSE FALSE)\n\
        PropIoIfOp == <>(IF RunMarker(0) /\\ x = 0 THEN x = 0 ELSE FALSE)\n\
        PropIoIfNested == <>(x = 0 /\\ (IF RunMarker(0) /\\ x = 0 THEN x = 0 ELSE FALSE))\n\
        PropIoQuant == (\\E q \\in (IF RunMarker(0) THEN {{x}} ELSE {{}}) : x = q) ~> (x = 0)\n\
        PropRegIf == <>(IF TLCSet(1, 0) THEN TLCGet(1) = x ELSE FALSE)\n\
        PropRegQuant == (\\E q \\in (IF TLCSet(1, 0) THEN {{}} ELSE {{1}}) : x = q) \\/ <>(TLCGet(1) = x)\n\
        PropPureShortIf == (IF (1 = 1 \\/ x = 1) THEN FALSE ELSE x = 1) ~> Bad\n\
        PropPureEmptyQuant == (\\E q \\in {{}} : x = q) ~> Bad\n\
        PropPureEnabledIf == (IF Monitor /\\ ENABLED Next THEN x = 1 ELSE FALSE) => <>(x = 0)\n\
        PropPureEnabledQuant == (\\E q \\in (IF Monitor /\\ ENABLED Next THEN {{1}} ELSE {{}}) : x = q) => <>(x = 0)\n\
        PropPureActionIf == ~[]<>(LET d == 0 IN (IF (1 = 1 \\/ <<x' = 1>>_x) THEN FALSE ELSE (Head(<<>>) = x')))\n"
    );
    let path = dir.write("M.tla", &tlx_testkit::module("M", &body));

    let load_model = |prop: &str| {
        let cfg = tlx_front::cfg::parse_cfg(&format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n")).unwrap();
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        assert!(ip.program_has_effects, "{prop}: module must have program_has_effects = true");
        crate::model::InterpModel::new(ip).unwrap_or_else(|e| panic!("{prop} must build: {e}"))
    };

    // 1. Effectful `IF` (direct, via operator, and nested) and `\E` bounds must never run `IOExec` during startup.
    let m_io_if = load_model("PropIoIf");
    assert_eq!(m_io_if.live.state_atoms.len(), 1);
    assert!(!marker.exists(), "PropIoIf startup must not run IOExec");
    let _ = load_model("PropIoIfOp");
    assert!(!marker.exists(), "PropIoIfOp startup must not run IOExec");
    let _ = load_model("PropIoIfNested");
    assert!(!marker.exists(), "PropIoIfNested startup must not run IOExec");
    let m_io_quant = load_model("PropIoQuant");
    assert_eq!(m_io_quant.live.state_atoms.len(), 2);
    assert!(!marker.exists(), "PropIoQuant startup must not run IOExec");

    // Evaluating the retained `PropIoIf` state atom once runs `IOExec` exactly once.
    let bits = m_io_if.live.state_bits(&m_io_if.ip, &[Value::Int(0)], 1, &[]).unwrap();
    assert_eq!(bits, [1]);
    let lines = std::fs::read_to_string(&marker).unwrap();
    assert_eq!(lines.lines().count(), 1, "retained PropIoIf atom must run IOExec once, got: {lines:?}");

    // 2. Effectful `TLCSet` in `IF` guard or `\E` bound must stay un-folded so register writes persist.
    let m_reg_if = load_model("PropRegIf");
    assert_eq!(m_reg_if.live.state_atoms.len(), 1);
    assert_eq!(m_reg_if.live.state_bits(&m_reg_if.ip, &[Value::Int(0)], 1, &[]).unwrap(), [1]);

    let m_reg_quant = load_model("PropRegQuant");
    assert_eq!(m_reg_quant.live.state_atoms.len(), 2, "effectful quant bound must not fold away TLCSet");

    // 3. Pure short-circuiting `IF` (including `ENABLED` and action guards) and
    //    empty `\E` in the same effectful module still fold and prune dead atoms.
    for prop in ["PropPureShortIf", "PropPureEmptyQuant", "PropPureActionIf"] {
        let m = load_model(prop);
        assert!(m.live.state_atoms.is_empty(), "{prop}: pure sibling in effectful module must still fold");
        assert!(m.live.action_atoms.is_empty(), "{prop}: pure sibling in effectful module must prune actions");
    }
    for prop in ["PropPureEnabledIf", "PropPureEnabledQuant"] {
        let m = load_model(prop);
        assert!(m.live.state_atoms.is_empty(), "{prop}: pure ENABLED short-circuit must still fold");
        assert!(
            tlx_live::is_tautology(m.live.props.iter().map(|(_, f)| f)),
            "{prop}: pure ENABLED short-circuit must remain a tautology despite unrelated effectful defs"
        );
    }
}

#[test]
fn liveness_builder_unwraps_param_const_collapses_action_compounds_rejects_case_and_caps_quants() {
    let dir = tlx_testkit::TempDir::new("live-param-action-case-cap");
    let body = "EXTENDS Integers, Sequences\n\
        CONSTANT C(_)\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == UNCHANGED x\n\
        AlwaysOf(P) == []P\n\
        AlwaysAct(A) == []<>A\n\
        Leads(P, Q) == P ~> Q\n\
        Apply(Op(_), arg) == Op(arg)\n\
        Apply2(Op(_, _), a, b) == Op(a, b)\n\
        WrapUnary(F(_)) == []F(0)\n\
        EvEq(k) == <>(x = k)\n\
        TemporalOp(P) == []<>P\n\
        WrapLet(P) == LET Q == []P IN Q\n\
        WrapLetAct(A) == LET Q == A IN []<>Q\n\
        PropAlwaysOf == AlwaysOf(<>(x = 0))\n\
        PropAlwaysAct == AlwaysAct(x' = x)\n\
        PropLeadsFold == Leads(\\E q \\in {} : x = q, Head(<<>>) = x)\n\
        PropLeadsConst == Leads(\\E q \\in {} : 1 = q, Head(<<>>) = x)\n\
        PropApplyParam == Apply(AlwaysOf, <>(x = 0))\n\
        PropApplyLambda == Apply(LAMBDA p : []<>p, x' = x)\n\
        PropApplyBuiltin == Apply2(~>, \\E q \\in {} : x = q, Head(<<>>) = x)\n\
        PropWrapUnary == WrapUnary(EvEq)\n\
        PropWrapUnaryLambda == WrapUnary(LAMBDA k : <>(x = k))\n\
        PropConstOpState == C(x = 0)\n\
        PropConstOpAct == C(x' = x)\n\
        PropWrapLet == WrapLet(<>(x = 0))\n\
        PropWrapLetAct == WrapLetAct(x' = x)\n\
        PropActOr == []<>(LET d == 0 IN ((1 \\div x' = 1) \\/ TRUE))\n\
        PropActAnd == []<>(LET d == 0 IN ((1 \\div x' = 1) /\\ FALSE))\n\
        PropActImp == []<>(LET d == 0 IN ((1 \\div x' = 1) => TRUE))\n\
        PropActEmptyQ == []<>(LET d == 0 IN ((1 \\div x' = 1) /\\ (\\E q \\in {} : x = q)))\n\
        PropActIfErr == []<>(LET d == 0 IN (IF x' = 1 THEN (1 \\div 0 = 1) ELSE TRUE))\n\
        PropTempCase == []<>(CASE x = 0 -> <>(x = 1) [] OTHER -> TRUE)\n\
        PropTempCaseGuard == []<>(CASE <>(x = 0) -> TRUE [] OTHER -> TRUE)\n\
        PropTempCaseOther == []<>(CASE x = 0 -> TRUE [] OTHER -> <>(x = 1))\n\
        PropActCase == []<>(LET d == 0 IN (CASE x' = 0 -> TRUE [] OTHER -> TRUE))\n\
        PropHugeForall == \\A S \\in SUBSET (1..25) : <>(x \\in S)\n\
        PropHugeExists == \\E S \\in SUBSET (1..25) : <>(x \\in S)\n\
        SpecHugeFair == Init /\\ [][Next]_x /\\ (\\A S \\in SUBSET (1..25) : WF_x(Next))\n";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));

    let load = |cfg_text: &str| {
        let cfg = tlx_front::cfg::parse_cfg(cfg_text).unwrap();
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        crate::model::InterpModel::new(ip)
    };
    let load_prop = |prop: &str| load(&format!("CONSTANT C <- TemporalOp\nINIT Init\nNEXT Next\nPROPERTY {prop}\n"));

    // 1. Parameterized temporal operators: 0-ary call-by-name `LazyValue` thunks dispatch
    //    by syntactic level (temporal > 2 rejected; state/action <= 2 kept as monolithic atoms;
    //    constant == 0 folded), while `arity >= 1` higher-order temporal operators expand.
    for prop in ["PropAlwaysOf", "PropApplyParam", "PropWrapLet"] {
        let err = match load_prop(prop) {
            Ok(_) => panic!("{prop} must be rejected as a temporal 0-ary LazyValue"),
            Err(e) => e,
        };
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{prop}: unexpected error: {err}");
    }
    for prop in ["PropConstOpState", "PropWrapUnary", "PropWrapUnaryLambda"] {
        let m = load_prop(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert_eq!(m.live.state_atoms.len(), 1, "{prop}: expected 1 state atom");
        assert!(m.live.action_atoms.is_empty(), "{prop}: expected 0 action atoms");
    }
    for prop in ["PropAlwaysAct", "PropApplyLambda", "PropConstOpAct", "PropWrapLetAct"] {
        let m = load_prop(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert!(m.live.state_atoms.is_empty(), "{prop}: expected 0 state atoms");
        assert_eq!(m.live.action_atoms.len(), 1, "{prop}: expected 1 action atom");
    }
    for prop in ["PropLeadsFold", "PropApplyBuiltin"] {
        let m = load_prop(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert_eq!(m.live.state_atoms.len(), 2, "{prop}: level-1 LazyValue LHS must stay a StateAtom");
        assert!(m.live.action_atoms.is_empty(), "{prop}: expected 0 action atoms");
    }
    let m_const = load_prop("PropLeadsConst").expect("PropLeadsConst must fold constant-level LHS");
    assert!(m_const.live.state_atoms.is_empty(), "PropLeadsConst: level-0 LazyValue LHS must fold and prune RHS");
    assert!(m_const.live.action_atoms.is_empty(), "PropLeadsConst: expected 0 action atoms");

    // 2. Level-2 action compounds collapse to a single monolithic `ActionAtom` (never simplified to True/False).
    for prop in ["PropActOr", "PropActAnd", "PropActImp", "PropActEmptyQ", "PropActCase"] {
        let m = load_prop(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert!(m.live.state_atoms.is_empty(), "{prop}: expected 0 state atoms");
        assert_eq!(m.live.action_atoms.len(), 1, "{prop}: must stay 1 monolithic ActionAtom");
    }
    let err_if = match load_prop("PropActIfErr") {
        Ok(_) => panic!("PropActIfErr must fail at startup"),
        Err(e) => e,
    };
    assert_eq!(err_if.config, Some(ConfigErrorKind::Eval));
    assert_eq!(err_if.kind, tlx_runtime::ErrorKind::DivisionByZero);

    // 3. Temporal `CASE` fails deterministically at startup.
    for prop in ["PropTempCase", "PropTempCaseGuard", "PropTempCaseOther"] {
        let err = match load_prop(prop) {
            Ok(_) => panic!("{prop} must fail at startup"),
            Err(e) => e,
        };
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{prop}: unexpected error: {err}");
    }

    // 4. Huge temporal quantifiers hit `MAX_LIVE_QUANT_BINDINGS` in < 1s without OOM.
    for (label, cfg_text) in [
        ("PropHugeForall", "CONSTANT C <- TemporalOp\nINIT Init\nNEXT Next\nPROPERTY PropHugeForall\n"),
        ("PropHugeExists", "CONSTANT C <- TemporalOp\nINIT Init\nNEXT Next\nPROPERTY PropHugeExists\n"),
        ("SpecHugeFair", "CONSTANT C <- TemporalOp\nSPECIFICATION SpecHugeFair\nPROPERTY PropConstOpState\n"),
    ] {
        let start = std::time::Instant::now();
        let err = match load(cfg_text) {
            Ok(_) => panic!("{label} must hit quantifier unrolling cap"),
            Err(e) => e,
        };
        assert!(start.elapsed() < std::time::Duration::from_secs(1), "{label} took {:?}", start.elapsed());
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{label}: unexpected error: {err}");
    }
}

#[test]
fn configured_fairness_dag_invariant_and_exponential_expansion_bounds() {
    let dir = tlx_testkit::TempDir::new("live-r1-regressions");

    // 1. Direct `.cfg` configured temporal assumption (`CONSTANT C <- Fair`) must route
    //    to `spec_temporal` / `live.fairness`, matching its inlined fairness equivalent.
    let fair_tla = "EXTENDS Integers\n\
        CONSTANT C(_)\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = 1 - x\n\
        Fair(A) == WF_x(A /\\ Next)\n\
        SpecCfg == Init /\\ [][Next]_x /\\ C(x = 0)\n\
        SpecInline == Init /\\ [][Next]_x /\\ WF_x((x = 0) /\\ Next)\n\
        Prop == <>(x = 1)\n";
    let fair_path = dir.write("Fair.tla", &tlx_testkit::module("Fair", fair_tla));
    let load_fair = |cfg_text: &str| {
        let cfg = tlx_front::cfg::parse_cfg(cfg_text).unwrap();
        let prog = tlx_sema::Program::load(&fair_path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        crate::model::InterpModel::new(ip).unwrap()
    };
    let m_cfg = load_fair("CONSTANT C <- Fair\nSPECIFICATION SpecCfg\nPROPERTY Prop\n");
    let m_inline = load_fair("CONSTANT C <- Fair\nSPECIFICATION SpecInline\nPROPERTY Prop\n");
    assert_eq!(m_cfg.live.fairness.len(), 1, "configured C(x = 0) must produce 1 fairness constraint");
    assert_eq!(m_cfg.live.fairness.len(), m_inline.live.fairness.len());
    // Init must evaluate cleanly without trying to evaluate fairness as a state value.
    let mut inits = Vec::new();
    m_cfg
        .init_states_until(&mut |s| {
            inits.push(s);
            true
        })
        .expect("configured fairness must not enter Init");
    assert_eq!(inits.len(), 1);

    // 2. Shared 0-ary DAG (`B0..B16`) must memoize in `LevelWalker` and classify `[]B16`
    //    as a state invariant (`0` liveness props, `0` action atoms), NOT an action atom;
    //    unmemoizable exponential parameterized query (`P0..P17`) must fail explicitly
    //    instead of silently misclassifying as an action atom.
    let mut dag_body = String::from("EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nB0 == x = 0\n");
    for i in 1..=16 {
        dag_body.push_str(&format!("B{i} == B{} /\\ B{}\n", i - 1, i - 1));
    }
    dag_body.push_str("Big == []B16\nP0(v) == v = 0\n");
    for i in 1..=17 {
        dag_body.push_str(&format!("P{i}(v) == P{}(v) /\\ P{}(v)\n", i - 1, i - 1));
    }
    dag_body.push_str("BigParam == []P17(x)\n");
    let dag_path = dir.write("Dag.tla", &tlx_testkit::module("Dag", &dag_body));
    let load_dag = |prop: &str| {
        let cfg = tlx_front::cfg::parse_cfg(&format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n")).unwrap();
        let prog = tlx_sema::Program::load(&dag_path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        crate::model::InterpModel::new(ip)
    };
    let m_big = load_dag("Big").expect("Big == []B16 must build cleanly");
    assert_eq!(m_big.invariants.len(), 1, "[]B16 must classify as a state invariant");
    assert!(m_big.live.props.is_empty(), "[]B16 must not become a liveness property");
    assert!(m_big.live.action_atoms.is_empty(), "[]B16 must not become an action atom");

    let start_param = std::time::Instant::now();
    let err_param = match load_dag("BigParam") {
        Ok(_) => panic!("BigParam must fail explicitly when level analysis hits budget"),
        Err(e) => e,
    };
    assert!(start_param.elapsed() < std::time::Duration::from_secs(1), "BigParam took {:?}", start_param.elapsed());
    assert!(err_param.to_string().contains("cannot handle the temporal formula"), "unexpected BigParam error: {err_param}");

    // Sibling calls to the same parameterized operator with different arguments
    // must never alias in `LevelWalker`'s `clean_pairs` (`CODE-11`).
    let alias_tla = "EXTENDS Integers\n\
        VARIABLE x\n\
        Init == x = 0\n\
        Next == x' = 1 - x\n\
        Id(a) == a\n\
        Id1(F(_)) == F(1)\n\
        StateOp(k) == x = k\n\
        TempOp(k) == <>(x = k)\n\
        PropActSibling == []<>(LET d == 0 IN (Id(x = 0) /\\ Id(x' = x)))\n\
        PropTempSibling == Id(x = 0) \\/ Id(<>(x = 1))\n\
        PropTempHoSibling == Id1(StateOp) \\/ Id1(TempOp)\n";
    let alias_path = dir.write("Alias.tla", &tlx_testkit::module("Alias", alias_tla));
    let load_alias = |prop: &str| {
        let cfg = tlx_front::cfg::parse_cfg(&format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n")).unwrap();
        let prog = tlx_sema::Program::load(&alias_path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        crate::model::InterpModel::new(ip)
    };
    let m_act_sib = load_alias("PropActSibling").unwrap();
    assert_eq!(m_act_sib.live.action_atoms.len(), 1, "Id(x = 0) /\\ Id(x' = x) must be an ActionAtom, not StateAtom");
    assert!(m_act_sib.live.state_atoms.is_empty());
    let err_temp_sib = match load_alias("PropTempSibling") {
        Ok(_) => panic!("Id(x = 0) \\/ Id(<>(x = 1)) must reject temporal LazyValue"),
        Err(e) => e,
    };
    assert!(err_temp_sib.to_string().contains("cannot handle the temporal formula"), "unexpected error: {err_temp_sib}");
    let m_temp_ho = load_alias("PropTempHoSibling").unwrap();
    assert_eq!(m_temp_ho.live.props.len(), 1, "Id1(StateOp) \\/ Id1(TempOp) must be temporal");
    assert_eq!(m_temp_ho.live.state_atoms.len(), 2);

    // 3. Exponential temporal DAG duplication must hit `MAX_LIVE_FORMULA_NODES`
    //    in < 1s without OOM, and temporal `<=>` (`E20`) rejects immediately.
    let nest = |depth: usize, op: &str, leaf: &str| {
        let mut s = leaf.to_string();
        for _ in 0..depth {
            s = format!("{op}({s})");
        }
        s
    };
    let mut dup_body = format!(
        "EXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n\
         DA(p) == p /\\ p\n\
         D0 == <>(x = 0)\n\
         SpecDup25 == Init /\\ [][Next]_x /\\ {}\n\
         E0 == <>(x = 0)\n",
        nest(25, "DA", "WF_x(Next)"),
    );
    for i in 1..=25 {
        dup_body.push_str(&format!("D{i} == D{} \\/ D{}\n", i - 1, i - 1));
    }
    dup_body.push_str("DupSmall == <>D4\nDup25 == <>D25\n");
    for i in 1..=20 {
        dup_body.push_str(&format!("E{i} == E{} <=> E{}\n", i - 1, i - 1));
    }
    let dup_path = dir.write("Dup.tla", &tlx_testkit::module("Dup", &dup_body));
    let load_dup = |cfg_text: &str| {
        let cfg = tlx_front::cfg::parse_cfg(cfg_text).unwrap();
        let prog = tlx_sema::Program::load(&dup_path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        crate::model::InterpModel::new(ip)
    };
    let m_small = load_dup("INIT Init\nNEXT Next\nPROPERTY DupSmall\n").expect("DupSmall must build");
    assert_eq!(m_small.live.props.len(), 1);

    for (label, cfg_text) in [
        ("Dup25", "INIT Init\nNEXT Next\nPROPERTY Dup25\n"),
        ("SpecDup25", "SPECIFICATION SpecDup25\nPROPERTY DupSmall\n"),
        ("Equiv20", "INIT Init\nNEXT Next\nPROPERTY E20\n"),
    ] {
        let start = std::time::Instant::now();
        let err = match load_dup(cfg_text) {
            Ok(_) => panic!("{label} must fail on formula-node budget"),
            Err(e) => e,
        };
        assert!(start.elapsed() < std::time::Duration::from_secs(1), "{label} took {:?}", start.elapsed());
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{label}: unexpected error: {err}");
    }
}

#[test]
fn split_spec_handles_configured_mixed_ops_conjunct_order_and_zero_ary_dags() {
    let dir = tlx_testkit::TempDir::new("live-r2-split-spec");
    let nest = |depth: usize, op: &str, leaf: &str| {
        let mut s = leaf.to_string();
        for _ in 0..depth {
            s = format!("{op}({s})");
        }
        s
    };
    let mut body = format!(
        "EXTENDS Naturals\n\
         CONSTANT C(_)\n\
         VARIABLE x\n\
         Init == x \\in {{0, 1}}\n\
         Next == UNCHANGED x\n\
         Inv == x = 0\n\
         Base == Init /\\ [][Next]_x\n\
         Pick(p) == p /\\ WF_x(Next)\n\
         PickLet(p) == LET Start == x = p IN Start /\\ WF_x(Next)\n\
         PickChain(p) == LET A == x = p B == A /\\ x \\in {{0, 1}} IN B /\\ WF_x(Next)\n\
         PickParamLet(p) == LET F(z) == x = z /\\ z = p IN F(0) /\\ WF_x(Next)\n\
         FairLet(p) == LET A == x = p /\\ Next IN WF_x(A)\n\
         FairFnLet(p) == LET r[i \\in 0..p] == IF i = 0 THEN 0 ELSE r[i - 1] IN WF_x(x = r[p] /\\ Next)\n\
         PickFnLet(p) == LET r[i \\in 0..p] == IF i = 0 THEN 0 ELSE r[i - 1] IN (x = r[p]) /\\ WF_x(Next)\n\
         DA(p) == p /\\ p\n\
         Inline == Base /\\ Pick(x = 0)\n\
         Cfg == Base /\\ C(x = 0)\n\
         DirectLet == Base /\\ PickLet(0)\n\
         DirectChain == Base /\\ PickChain(0)\n\
         DirectParamLet == Base /\\ PickParamLet(0)\n\
         CfgZero == Base /\\ C(0)\n\
         DirectFairLet == Base /\\ FairLet(0)\n\
         DirectFairFnLet == Base /\\ FairFnLet(0)\n\
         DirectPickFnLet == Base /\\ PickFnLet(0)\n\
         Order8A == Base /\\ {} /\\ Pick(x = 0)\n\
         Order8B == Base /\\ Pick(x = 0) /\\ {}\n\
         Order9A == Base /\\ {} /\\ Pick(x = 0)\n\
         Order9B == Base /\\ Pick(x = 0) /\\ {}\n\
         Order25A == Base /\\ {} /\\ Pick(x = 0)\n\
         Order25B == Base /\\ Pick(x = 0) /\\ {}\n\
         Prop == <>(x = 0)\n\
         F0 == WF_x(Next)\n",
        nest(8, "DA", "WF_x(Next)"),
        nest(8, "DA", "WF_x(Next)"),
        nest(9, "DA", "WF_x(Next)"),
        nest(9, "DA", "WF_x(Next)"),
        nest(25, "DA", "WF_x(Next)"),
        nest(25, "DA", "WF_x(Next)"),
    );
    for i in 1..=25 {
        body.push_str(&format!("F{i} == F{} /\\ F{}\n", i - 1, i - 1));
    }
    body.push_str("SpecF10 == Base /\\ F10\nSpecF25 == Base /\\ F25\n");
    body.push_str("PickUnusedLet(p) == LET U0 == x = p\n");
    for i in 1..200 {
        body.push_str(&format!("  U{i} == U{} /\\ x = p\n", i - 1));
    }
    body.push_str("IN (x = p) /\\ WF_x(Next)\n");
    body.push_str(&format!(
        "DirectUnusedLet == Base /\\ PickUnusedLet(0)\nBurstUnusedLet == Base /\\ {}\n",
        nest(8, "DA", "PickUnusedLet(0)")
    ));
    let path = dir.write("Split.tla", &tlx_testkit::module("Split", &body));

    let load = |cfg_text: &str| {
        let cfg = tlx_front::cfg::parse_cfg(cfg_text).unwrap();
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        crate::model::InterpModel::new(ip)
    };
    let count_inits = |m: &crate::model::InterpModel| {
        let mut count = 0usize;
        m.init_states_until(&mut |s| {
            assert_eq!(s.vals[0], Value::Int(0), "initial state must satisfy Pick(x = 0)");
            count += 1;
            true
        })
        .unwrap();
        count
    };

    // 1. Configured `C <- Pick` preserves initial-state restriction in both safety-only and liveness configs.
    for (spec_name, extra_cfg, expect_fair) in [
        ("Inline", "INVARIANT Inv\n", 0),
        ("Cfg", "INVARIANT Inv\n", 0),
        ("Inline", "INVARIANT Inv\nPROPERTY Prop\n", 1),
        ("Cfg", "INVARIANT Inv\nPROPERTY Prop\n", 1),
    ] {
        let m = load(&format!("CONSTANT C <- Pick\nSPECIFICATION {spec_name}\n{extra_cfg}")).unwrap();
        assert_eq!(count_inits(&m), 1, "{spec_name} ({extra_cfg:?}) must yield 1 initial state");
        assert_eq!(m.live.fairness.len(), expect_fair, "{spec_name} ({extra_cfg:?}) fairness count");
    }

    // 2. Varying wrapper count (8, 9) and conjunct order preserves `Pick(x = 0)` initial restriction.
    for spec_name in ["Order8A", "Order8B", "Order9A", "Order9B"] {
        let m = load(&format!("CONSTANT C <- Pick\nSPECIFICATION {spec_name}\nINVARIANT Inv\n")).unwrap();
        assert_eq!(count_inits(&m), 1, "{spec_name} must preserve Pick(x = 0) initial restriction");
    }

    // 3. Oversized parameterized wrappers (`Order25A`, `Order25B`) and 0-ary temporal DAG (`SpecF25`)
    //    fail explicitly at startup in < 1s (both safety-only and liveness), while `SpecF10` builds cleanly.
    let m_f10 = load("CONSTANT C <- Pick\nSPECIFICATION SpecF10\nINVARIANT Inv\n").expect("SpecF10 must build");
    assert_eq!(m_f10.invariants.len(), 1);

    for (label, cfg_text) in [
        ("Order25A", "CONSTANT C <- Pick\nSPECIFICATION Order25A\nINVARIANT Inv\n"),
        ("Order25B", "CONSTANT C <- Pick\nSPECIFICATION Order25B\nINVARIANT Inv\n"),
        ("SpecF25_safety", "CONSTANT C <- Pick\nSPECIFICATION SpecF25\nINVARIANT Inv\n"),
        ("SpecF25_live", "CONSTANT C <- Pick\nSPECIFICATION SpecF25\nPROPERTY Prop\n"),
    ] {
        let start = std::time::Instant::now();
        let err = match load(cfg_text) {
            Ok(_) => panic!("{label} must fail explicitly on split_spec budget"),
            Err(e) => e,
        };
        assert!(start.elapsed() < std::time::Duration::from_secs(1), "{label} took {:?}", start.elapsed());
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{label}: unexpected error: {err}");
    }

    // 4. Capturing LET definitions inside mixed operators preserve initial-state restrictions
    //    (direct & configured, chained & parameterized LET), pure temporal LET wrappers (including
    //    recursive LET functions) remain valid, and non-lowerable mixed recursive LET functions
    //    fail explicitly before exploration.
    for (label, cfg_text, expect_fair) in [
        ("DirectLet_safety", "CONSTANT C <- PickLet\nSPECIFICATION DirectLet\nINVARIANT Inv\n", 0),
        ("DirectLet_live", "CONSTANT C <- PickLet\nSPECIFICATION DirectLet\nINVARIANT Inv\nPROPERTY Prop\n", 1),
        ("CfgLet_safety", "CONSTANT C <- PickLet\nSPECIFICATION CfgZero\nINVARIANT Inv\n", 0),
        ("CfgLet_live", "CONSTANT C <- PickLet\nSPECIFICATION CfgZero\nINVARIANT Inv\nPROPERTY Prop\n", 1),
        ("DirectChain_safety", "CONSTANT C <- PickChain\nSPECIFICATION DirectChain\nINVARIANT Inv\n", 0),
        ("CfgChain_live", "CONSTANT C <- PickChain\nSPECIFICATION CfgZero\nINVARIANT Inv\nPROPERTY Prop\n", 1),
        ("DirectParamLet_safety", "CONSTANT C <- PickParamLet\nSPECIFICATION DirectParamLet\nINVARIANT Inv\n", 0),
        ("CfgParamLet_live", "CONSTANT C <- PickParamLet\nSPECIFICATION CfgZero\nINVARIANT Inv\nPROPERTY Prop\n", 1),
    ] {
        let m = load(cfg_text).unwrap_or_else(|e| panic!("{label}: unexpected error: {e}"));
        assert_eq!(count_inits(&m), 1, "{label} must yield 1 initial state satisfying x = 0");
        assert_eq!(m.live.fairness.len(), expect_fair, "{label} fairness count");
    }

    for (label, cfg_text) in [
        ("DirectFairLet", "CONSTANT C <- FairLet\nSPECIFICATION DirectFairLet\nPROPERTY Prop\n"),
        ("CfgFairLet", "CONSTANT C <- FairLet\nSPECIFICATION CfgZero\nPROPERTY Prop\n"),
        ("DirectFairFnLet", "CONSTANT C <- FairFnLet\nSPECIFICATION DirectFairFnLet\nPROPERTY Prop\n"),
        ("CfgFairFnLet", "CONSTANT C <- FairFnLet\nSPECIFICATION CfgZero\nPROPERTY Prop\n"),
    ] {
        let m = load(cfg_text).unwrap_or_else(|e| panic!("{label}: pure temporal LET wrapper must build: {e}"));
        assert_eq!(m.live.fairness.len(), 1, "{label} must preserve its fairness assumption");
    }

    for (label, cfg_text) in [
        ("DirectPickFnLet_safety", "CONSTANT C <- PickFnLet\nSPECIFICATION DirectPickFnLet\nINVARIANT Inv\n"),
        ("DirectPickFnLet_live", "CONSTANT C <- PickFnLet\nSPECIFICATION DirectPickFnLet\nINVARIANT Inv\nPROPERTY Prop\n"),
        ("CfgPickFnLet_safety", "CONSTANT C <- PickFnLet\nSPECIFICATION CfgZero\nINVARIANT Inv\n"),
        ("CfgPickFnLet_live", "CONSTANT C <- PickFnLet\nSPECIFICATION CfgZero\nINVARIANT Inv\nPROPERTY Prop\n"),
    ] {
        let err = match load(cfg_text) {
            Ok(_) => panic!("{label} must fail explicitly instead of dropping initial restriction"),
            Err(e) => e,
        };
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{label}: unexpected error: {err}");
    }

    // 5. Large unused capturing LET blocks charge `SplitBudget` linearly (single call passes,
    //    burst exceeding budget fails explicitly in < 1s).
    let m_unused =
        load("CONSTANT C <- PickLet\nSPECIFICATION DirectUnusedLet\nINVARIANT Inv\n").expect("DirectUnusedLet control must build");
    assert_eq!(count_inits(&m_unused), 1, "DirectUnusedLet must yield 1 initial state");
    let start = std::time::Instant::now();
    let err = match load("CONSTANT C <- PickLet\nSPECIFICATION BurstUnusedLet\nINVARIANT Inv\n") {
        Ok(_) => panic!("BurstUnusedLet must fail explicitly on split_spec budget"),
        Err(e) => e,
    };
    assert!(start.elapsed() < std::time::Duration::from_secs(1), "BurstUnusedLet took {:?}", start.elapsed());
    assert!(err.to_string().contains("cannot handle the temporal formula"), "BurstUnusedLet: unexpected error: {err}");
}

#[test]
fn temporal_equiv_action_forms_and_discarded_assumption_rollback() {
    let dir = tlx_testkit::TempDir::new("live-equiv-action-forms");
    let mut dup25 = String::from("<>(x = 1)");
    for _ in 0..25 {
        dup25 = format!("D({dup25})");
    }
    let body = format!(
        "EXTENDS Integers, Sequences\n\
         VARIABLES x, y\n\
         Init == x = 0 /\\ y = 0\n\
         Next == UNCHANGED <<x, y>>\n\
         D(p) == p \\/ p\n\
         Op(P, Q) == P <=> Q\n\
         PropTempEquiv == [](x = 0) <=> [](x = 0)\n\
         PropTempEquivOp == Op([](x = 0), FALSE)\n\
         PropTempEquivFalseImp == FALSE => ([](x = 0) <=> <>(x = 0))\n\
         PropStateEquiv == [](x = 0 <=> y = 0)\n\
         PropActEquiv == []<>(LET d == 0 IN (x' = x <=> y' = y))\n\
         PropSfLeadsTo == SF_FALSE(x = 0) ~> (x = 0)\n\
         PropBoxBoxAct == []([]([x' = x]_x))\n\
         PropEvAngle == <><<x' = x>>_x\n\
         PropBoxSf == [](SF_x(x' = x))\n\
         PropBareSf == SF_x(x' = x)\n\
         PropBoxWf == [](WF_x(x' = x))\n\
         PropTautInvalidAct == FALSE => <><<x' = x>>_x\n\
         PropTaut == <>(x = 0 \\/ TRUE)\n\
         PropPlainAct == []<>(LET d == 0 IN x' = x)\n\
         SpecFalseImpEquiv == Init /\\ [][Next]_<<x, y>> /\\ (FALSE => ([](x = 0) <=> <>(x = 0)))\n\
         SpecFalseImpDiv0 == Init /\\ [][Next]_<<x, y>> /\\ (FALSE => (1 \\div 0 = 0 /\\ <>(x = 0)))\n\
         SpecFalseImpDup25 == Init /\\ [][Next]_<<x, y>> /\\ (FALSE => {dup25})\n\
         SpecFalseImpWf == Init /\\ [][Next]_<<x, y>> /\\ (FALSE => WF_x(Next)) /\\ (FALSE => <>(x = 0))\n\
         SpecEvAngle == Init /\\ [][Next]_<<x, y>> /\\ <><<x' = x>>_x\n\
         SpecDnfOverflow == Init /\\ [][Next]_<<x, y>> /\\ (\\A i \\in 1..6 : \\A j \\in 1..6 : SF_x(Next))\n"
    );
    let path = dir.write("M.tla", &tlx_testkit::module("M", &body));
    let load = |cfg_text: &str| {
        let cfg = tlx_front::cfg::parse_cfg(cfg_text).unwrap();
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let ip = Interp::new(prog, cfg).unwrap();
        crate::model::InterpModel::new(ip)
    };

    // 1. Temporal `<=>` (direct, operator-wrapped, under `FALSE =>`, and in `SPECIFICATION`) fails with ConfigErrorKind::Eval.
    for (label, cfg) in [
        ("PropTempEquiv", "INIT Init\nNEXT Next\nPROPERTY PropTempEquiv\n"),
        ("PropTempEquivOp", "INIT Init\nNEXT Next\nPROPERTY PropTempEquivOp\n"),
        ("PropTempEquivFalseImp", "INIT Init\nNEXT Next\nPROPERTY PropTempEquivFalseImp\n"),
        ("SpecFalseImpEquiv", "SPECIFICATION SpecFalseImpEquiv\nPROPERTY PropPlainAct\n"),
    ] {
        let err = match load(cfg) {
            Ok(_) => panic!("{label} must fail at startup"),
            Err(e) => e,
        };
        assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{label}");
        assert!(err.to_string().contains("TLC cannot handle the temporal formula"), "{label}: {err}");
    }

    // 2. Discarded `FALSE => ...` assumption checks constant errors & monotonic budgets,
    //    and rolls back all atom/fairness/from_steps tables on success (`CODE-12`, `CODE-15`).
    let err_div0 = match load("SPECIFICATION SpecFalseImpDiv0\nPROPERTY PropPlainAct\n") {
        Ok(_) => panic!("SpecFalseImpDiv0 must fail at startup"),
        Err(e) => e,
    };
    assert_eq!(err_div0.config, Some(ConfigErrorKind::Eval));
    assert_eq!(err_div0.kind, tlx_runtime::ErrorKind::DivisionByZero);

    let err_dup = match load("SPECIFICATION SpecFalseImpDup25\nPROPERTY PropPlainAct\n") {
        Ok(_) => panic!("SpecFalseImpDup25 must hit formula_nodes budget"),
        Err(e) => e,
    };
    assert_eq!(err_dup.config, Some(ConfigErrorKind::Eval));
    assert!(err_dup.to_string().contains("cannot handle the temporal formula"), "{err_dup}");

    let m_wf_rollback = load("SPECIFICATION SpecFalseImpWf\nPROPERTY PropPlainAct\n").expect("SpecFalseImpWf must build");
    assert!(m_wf_rollback.live.fairness.is_empty(), "FALSE => WF must not retain fairness");
    assert!(m_wf_rollback.live.state_atoms.is_empty(), "FALSE => WF must roll back state atoms");
    assert!(m_wf_rollback.live.enabled_steps.is_empty(), "FALSE => WF must roll back enabled_steps");
    assert_eq!(m_wf_rollback.live.action_atoms.len(), 1, "only PropPlainAct's action atom should remain");
    assert_eq!(
        m_wf_rollback.live.from_steps.first().copied().unwrap_or_default(),
        FromSteps::No,
        "FALSE => WF must roll back from_steps so subsequent non-angle actions do not inherit Covered/Bounded"
    );

    // 3. Non-PEM action formulas (in PROPERTY or SPECIFICATION) fail with ConfigErrorKind::Eval.
    for (label, cfg) in [
        ("PropSfLeadsTo", "INIT Init\nNEXT Next\nPROPERTY PropSfLeadsTo\n"),
        ("PropBoxBoxAct", "INIT Init\nNEXT Next\nPROPERTY PropBoxBoxAct\n"),
        ("PropEvAngle", "INIT Init\nNEXT Next\nPROPERTY PropEvAngle\n"),
        ("PropBoxSf", "INIT Init\nNEXT Next\nPROPERTY PropBoxSf\n"),
        ("SpecEvAngleTautProp", "SPECIFICATION SpecEvAngle\nPROPERTY PropTaut\n"),
    ] {
        let err = match load(cfg) {
            Ok(_) => panic!("{label} must fail at startup"),
            Err(e) => e,
        };
        assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{label}");
        assert!(err.to_string().contains("Temporal formulas containing actions must be of forms <>[]A or []<>A."), "{label}: {err}");
    }

    // 4. DNF overflow also attaches ConfigErrorKind::Eval (exit 75 instead of 150).
    let err_dnf = match load("SPECIFICATION SpecDnfOverflow\nPROPERTY PropPlainAct\n") {
        Ok(_) => panic!("SpecDnfOverflow must fail at startup"),
        Err(e) => e,
    };
    assert_eq!(err_dnf.config, Some(ConfigErrorKind::Eval));
    assert!(err_dnf.to_string().contains("disjunctive normal form"), "{err_dnf}");

    // 5. Negative controls: SpecEvAngle with no PROPERTY, valid PEMs, non-temporal `<=>`, and tautology.
    let m_no_prop = load("SPECIFICATION SpecEvAngle\n").expect("SpecEvAngle without PROPERTY must succeed");
    assert!(m_no_prop.live.is_empty());
    for prop in ["PropStateEquiv", "PropActEquiv", "PropBareSf", "PropBoxWf"] {
        load(&format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n")).unwrap_or_else(|e| panic!("{prop} must succeed: {e}"));
    }
    let m_taut = load("INIT Init\nNEXT Next\nPROPERTY PropTautInvalidAct\n").expect("tautology over invalid action must build");
    assert!(tlx_live::is_tautology(m_taut.live.props.iter().map(|(_, f)| f)));
}

#[test]
fn steps_declines_unhashable_lazy_values_and_preserves_eq_tlc_order_and_effects() {
    let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tlx_testkit::TempDir::new("live-steps-lazy-eq");
    let body = "\
EXTENDS Naturals, TLC
VARIABLES f, x
ActSubsetNat == <<f' = SUBSET Nat /\\ x' = 1>>_x
ActLazyFcn == <<f' = [n \\in Nat |-> n] /\\ x' = 1>>_x
ActBigSubset == <<f' = SUBSET (1..31) /\\ x' = 1>>_x
ActIntOnly == <<x' = 1>>_f
ActIntThenStr == <<(x' = 1) \\/ (x' = \"a\")>>_f
ActStrThenInt == <<(x' = \"a\") \\/ (x' = 1)>>_f
ActDiscardedOrB == <<(x' = 1 /\\ f = 1) \\/ (x' = \"a\" /\\ f' = 1)>>_f
ActDiscardedEmpty == <<x' = 1 /\\ f = 1>>_f
ActDiscardedSetEmpty == <<x' = {1} /\\ f = 1>>_f
ActEmptyRecSet == <<x' \\in [a : 1..f]>>_f
ActEmptyProduct == <<x' \\in (1..f) \\X {0}>>_f
ActEmptyFcnSet == <<x' \\in [1..2 -> {}]>>_f
ActEmptyRecSetOrB == <<(x' \\in [a : 1..f]) \\/ (x' = \"a\" /\\ f' = 1)>>_f
ActEmptyProductOrB == <<(x' \\in (1..f) \\X {0}) \\/ (x' = \"a\" /\\ f' = 1)>>_f
ActEmptyFcnSetOrB == <<(x' \\in [1..2 -> {}]) \\/ (x' = \"a\" /\\ f' = 1)>>_f
ActEffect == <<TLCSet(1, TLCGet(1) + 1) /\\ x' = 1>>_x
InitReg == TLCSet(1, 0)
ReadReg == TLCGet(1)
";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip = Interp::new(prog, Default::default()).unwrap();
    let build_live = |def_name: &str| -> LiveSpec {
        let d = ip.root_def(def_name).unwrap();
        let DefKind::Op(expr) = &ip.prog.defs[d.idx()].kind else { panic!("not op") };
        let mut live = LiveSpec::default();
        live.action_atoms.push(Atom { expr: expr.clone(), env: Env::default() });
        live.check_action.push(tlx_live::CheckExpr::Action(0));
        live.from_steps.push(FromSteps::Bounded);
        live
    };

    // 1. Non-hash-ready partial successors (`SUBSET Nat`, `[n \in Nat |-> n]`, `SUBSET (1..31)`)
    //    must decline STEPS caching without panicking.
    for def_name in ["ActSubsetNat", "ActLazyFcn", "ActBigSubset"] {
        let live = build_live(def_name);
        let s = [Value::Int(0), Value::Int(0)];
        let t = [Value::Int(0), Value::Int(1)];
        let res = live.action_bits(&ip, &s, &t, 1);
        assert!(res.is_err(), "{def_name} comparing Int with lazy value must raise EvalError, not panic");
        STEPS.with(|steps| assert!(matches!(steps.borrow().atoms[0], AngleSteps::Eval), "{def_name} must decline STEPS caching"));
    }

    // 2. `StepSet::contains` must raise string-vs-int comparison error on `"a" = 1`,
    //    and preserve enumeration order when `(x' = 1) \/ (x' = "a")` precedes `"a"`.
    let live_int = build_live("ActIntOnly");
    let err = live_int
        .action_bits(&ip, &[Value::Int(0), Value::Int(0)], &[Value::Int(1), Value::str("a")], 1)
        .expect_err("x' = 1 on x = \"a\" must raise type error");
    assert!(err.to_string().contains("equality") || err.to_string().contains("compare"), "{err}");

    let live_int_str = build_live("ActIntThenStr");
    let err = live_int_str
        .action_bits(&ip, &[Value::Int(0), Value::Int(0)], &[Value::Int(1), Value::str("a")], 1)
        .expect_err("(x' = 1) \\/ (x' = \"a\") on x = \"a\" must fail on first disjunct");
    assert!(err.to_string().contains("equality") || err.to_string().contains("compare"), "{err}");

    let live_str_int = build_live("ActStrThenInt");
    let bits = live_str_int
        .action_bits(&ip, &[Value::Int(0), Value::Int(0)], &[Value::Int(1), Value::str("a")], 1)
        .expect("(x' = \"a\") \\/ (x' = 1) on x = \"a\" must short-circuit on first disjunct");
    assert_eq!(bits, [1]);

    // 2b. Branches discarded by a trailing filter (`f = 1` at `f = 0`) and empty
    //     structured/interval membership domains must still preserve target shape/type
    //     errors, both standalone and when followed by a surviving disjunct.
    for def_name in [
        "ActDiscardedOrB",
        "ActDiscardedEmpty",
        "ActDiscardedSetEmpty",
        "ActEmptyRecSet",
        "ActEmptyProduct",
        "ActEmptyFcnSet",
        "ActEmptyRecSetOrB",
        "ActEmptyProductOrB",
        "ActEmptyFcnSetOrB",
    ] {
        let live_disc = build_live(def_name);
        let err = live_disc
            .action_bits(&ip, &[Value::Int(0), Value::str("a")], &[Value::Int(1), Value::str("a")], 1)
            .expect_err(&format!("{def_name} must raise membership/comparison error on incompatible target"));
        assert!(!err.to_string().is_empty(), "{def_name}: {err}");
    }

    // 3. Effectful atoms (`TLCSet`) must bypass STEPS caching so every evaluation executes.
    let live_eff = build_live("ActEffect");
    let def_expr = |name: &str| {
        let d = ip.root_def(name).unwrap();
        let DefKind::Op(expr) = &ip.prog.defs[d.idx()].kind else { panic!("not op") };
        expr
    };
    ip.eval(def_expr("InitReg"), &Env::default(), &Ctx::NONE).unwrap();
    assert_eq!(live_eff.action_bits(&ip, &[Value::Int(0), Value::Int(0)], &[Value::Int(0), Value::Int(1)], 1).unwrap(), [1]);
    assert_eq!(live_eff.action_bits(&ip, &[Value::Int(0), Value::Int(0)], &[Value::Int(0), Value::Int(1)], 1).unwrap(), [1]);
    let count = ip.eval(def_expr("ReadReg"), &Env::default(), &Ctx::NONE).unwrap();
    assert_eq!(count, Value::Int(2), "STEPS must not suppress repeated TLCSet side effects");
}

#[test]
fn paranoid_state_bits_bypasses_enabled_via_derivation() {
    let dir = tlx_testkit::TempDir::new("live-paranoid-enabled-via");
    let body = "\
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Prop == <>(x = 1)
";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let load = |paranoid: bool| {
        let cfg = tlx_front::cfg::parse_cfg("SPECIFICATION Spec\nPROPERTY Prop\n").unwrap();
        let prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let mut ip = Interp::new(prog, cfg).unwrap();
        Arc::get_mut(&mut ip).unwrap().set_paranoid(paranoid);
        crate::model::InterpModel::new(ip).unwrap()
    };
    let fast = load(false);
    let paranoid = load(true);
    let f = fast.live.fairness[0];
    assert!(matches!(fast.live.state_atoms[f.enabled as usize], StateAtom::EnabledVia(..)));
    // With empty `out`, non-paranoid derives `0` from `out`, while paranoid evaluates `ENABLED <<Next>>_x` directly (`1`).
    let fast_bits = fast.live.state_bits(&fast.ip, &[Value::Int(0)], 1, &[]).unwrap();
    let paranoid_bits = paranoid.live.state_bits(&paranoid.ip, &[Value::Int(0)], 1, &[]).unwrap();
    assert_eq!((fast_bits[f.enabled as usize / 64] >> (f.enabled % 64)) & 1, 0);
    assert_eq!((paranoid_bits[f.enabled as usize / 64] >> (f.enabled % 64)) & 1, 1);
}

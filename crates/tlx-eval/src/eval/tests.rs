use super::context::StateRef;
use super::*;
use crate::env::{DeferPurity, ThunkMemo};

#[test]
fn same_rep_preserves_function_domain_witness() {
    use tlx_value::FcnDom;
    let pairs: Arc<[(Value, Value)]> = vec![(Value::Int(0), Value::Int(7))].into();
    let enumerated = Value::Fcn(pairs.clone(), FcnDom::Enumerated);
    let interval = Value::Fcn(pairs, FcnDom::Interval);
    assert!(same_rep(&enumerated, &enumerated.clone()));
    assert!(same_rep(&interval, &interval.clone()));
    assert!(!same_rep(&enumerated, &interval));
    assert!(!same_rep(&interval, &enumerated));
}

fn interpreter() -> (Arc<Interp>, LocalId, Expr) {
    let dir = tlx_testkit::TempDir::new("binding");
    let path = dir.write("Binding.tla", "---- MODULE Binding ----\nId(arg) == arg\nCall == Id(42)\n====\n");
    let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let Some(RootSymbol::Def(def)) = prog.lookup_root("Id") else { panic!("Id") };
    let param = prog.defs[def.idx()].params[0];
    let Some(RootSymbol::Def(call)) = prog.lookup_root("Call") else { panic!("Call") };
    let DefKind::Op(body) = &prog.defs[call.idx()].kind else { panic!("body") };
    let ExprKind::Apply { args, .. } = &*body.kind else { panic!("apply") };
    let argument = args[0].clone();
    let ip = Interp::new(prog, Default::default()).unwrap();
    (ip, param, argument)
}

#[test]
fn synthesized_by_name_arguments_are_owned() {
    let (ip, param, _) = interpreter();
    let args = vec![Expr::new(ExprKind::Num(42), Span::default())];
    let bound = ip.bind_params(&[param], &args, &Env::default(), &Ctx::NONE, Env::default(), true, false, false).unwrap();
    assert!(matches!(bound.lookup(param), Some(Binding::Thunk(_))));
    drop(args);
    let local = Expr::new(ExprKind::Local(param), Span::default());
    assert_eq!(ip.eval(&local, &bound, &Ctx::NONE).unwrap(), Value::Int(42));
}

#[test]
fn program_arguments_do_not_clone_shared_expressions() {
    let (ip, param, argument) = interpreter();
    let before = Arc::strong_count(&argument.kind);
    let bound =
        ip.bind_params(&[param], std::slice::from_ref(&argument), &Env::default(), &Ctx::NONE, Env::default(), true, false, false).unwrap();
    assert!(matches!(bound.lookup(param), Some(Binding::Name(..))));
    assert_eq!(Arc::strong_count(&argument.kind), before);
    let cloned = bound.clone();
    drop(argument);
    let local = Expr::new(ExprKind::Local(param), Span::default());
    assert_eq!(ip.eval(&local, &cloned, &Ctx::NONE).unwrap(), Value::Int(42));
}

#[test]
fn rewritten_and_foreign_arguments_use_owned_thunks() {
    let (ip, param, mut argument) = interpreter();
    argument.kind = Arc::new(ExprKind::Num(43));
    let rewritten = ip.bind_by_name(&argument, &Env::default());
    assert!(matches!(rewritten, Binding::Thunk(_)));
    let (foreign, _, foreign_argument) = interpreter();
    let foreign_bound = ip.bind_by_name(&foreign_argument, &Env::default());
    assert!(matches!(foreign_bound, Binding::Thunk(_)));
    drop((argument, foreign, foreign_argument));
    for (binding, expected) in [(rewritten, 43), (foreign_bound, 42)] {
        let bound = Env::default().bind(param, binding);
        let local = Expr::new(ExprKind::Local(param), Span::default());
        assert_eq!(ip.eval(&local, &bound, &Ctx::NONE).unwrap(), Value::Int(expected));
    }
}

#[test]
fn state_arguments_cache_unprimed_reads_and_keep_the_primed_expression() {
    let (ip, param, _) = interpreter();
    let args = [Expr::new(ExprKind::Var(VarId(0)), Span::default())];
    let state = [Value::Int(42)];
    let next = [Some(Value::Int(43))];
    let cx = Ctx::state(&state, 0);
    let bound = ip.bind_params(&[param], &args, &Env::default(), &cx, Env::default(), true, true, false).unwrap();
    let Some(Binding::Thunk(thunk)) = bound.lookup(param) else { panic!("cached expression") };
    assert!(thunk.memo.as_ref().unwrap().get(false).is_none());
    let local = Expr::new(ExprKind::Local(param), Span::default());
    assert_eq!(ip.eval(&local, &bound, &cx).unwrap(), Value::Int(42));
    assert_eq!(thunk.memo.as_ref().and_then(|m| m.get(false)).and_then(|r| r.as_ref().ok()), Some(&Value::Int(42)));
    assert_eq!(thunk.memo.as_ref().and_then(|m| m.get(true)).and_then(|r| r.as_ref().ok()), Some(&Value::Int(42)));
    let primed = Ctx::action(&state, &next, 0).primed();
    assert_ne!(primed.state_frame_id(), cx.state_frame_id());
    assert_eq!(ip.eval(&local, &bound, &primed).unwrap(), Value::Int(43));
}

#[test]
fn deferred_argument_errors_are_owned_and_mode_isolated() {
    let (ip, param, _) = interpreter();
    let args = vec![Expr::new(ExprKind::Local(LocalId(0)), Span::default())];

    // Strict (!keep_lazy) deferred error populates mode 0 without poisoning or
    // populating mode 1 (keep_lazy).
    let strict_bound = ip.bind_params(&[param], &args, &Env::default(), &Ctx::NONE, Env::default(), false, true, false).unwrap();
    let Some(Binding::Thunk(strict_thunk)) = strict_bound.lookup(param) else { panic!("owned thunk") };
    assert!(strict_thunk.is_poisoned_in(false), "strict deferred error must poison mode 0");
    assert!(strict_thunk.has_err_in(false), "strict deferred error must populate mode 0");
    assert!(strict_bound.has_poisoned_thunk_in(false), "frame must set mode 0 poison bit");
    assert!(!strict_thunk.is_poisoned_in(true), "strict deferred error must not poison keep_lazy mode");
    assert!(!strict_thunk.has_err_in(true), "strict deferred error must not leak into keep_lazy mode");
    assert!(!strict_bound.has_poisoned_thunk_in(true), "frame must not set mode 1 poison bit");
    assert!(strict_thunk.memo.as_ref().unwrap().get(true).is_none());

    // KeepLazy binds non-trivial arguments lazily as an unforced call-by-need
    // thunk: both slots start empty, reading under `keep_lazy = true` populates
    // mode 1 without poisoning or populating mode 0 (strict), and reading under
    // strict mode populates mode 0 independently.
    let lazy_bound = ip.bind_params(&[param], &args, &Env::default(), &Ctx::NONE.lazy(true), Env::default(), false, true, false).unwrap();
    let Some(Binding::Thunk(lazy_thunk)) = lazy_bound.lookup(param) else { panic!("owned thunk") };
    assert!(!lazy_thunk.is_poisoned_in(true), "unforced keep_lazy thunk must not poison mode 1 before read");
    assert!(!lazy_thunk.has_err_in(true), "unforced keep_lazy thunk must leave mode 1 empty before read");
    assert!(!lazy_bound.has_poisoned_thunk_in(true), "unforced keep_lazy frame must not set mode 1 poison bit");
    assert!(lazy_thunk.memo.as_ref().unwrap().get(true).is_none());
    assert!(lazy_thunk.memo.as_ref().unwrap().get(false).is_none());
    let local = Expr::new(ExprKind::Local(param), Span::default());
    assert!(ip.eval(&local, &lazy_bound, &Ctx::NONE.lazy(true)).is_err());
    assert!(lazy_thunk.is_poisoned_in(true), "keep_lazy read error must poison mode 1");
    assert!(lazy_thunk.has_err_in(true), "keep_lazy read error must populate mode 1");
    assert!(!lazy_thunk.is_poisoned_in(false), "keep_lazy read error must not poison strict mode");
    assert!(!lazy_thunk.has_err_in(false), "keep_lazy read error must not leak into strict mode");
    assert!(lazy_thunk.memo.as_ref().unwrap().get(false).is_none());

    // Primed and shifted contexts attach a frame-stamped memo cell isolated to
    // their own monotonic `state_frame_id` for state-reading expressions, and
    // wildcard frame `0` only for constant-level expressions.
    let state_dir = tlx_testkit::TempDir::new("binding_var");
    let state_path = state_dir.write("BindingVar.tla", "---- MODULE BindingVar ----\nVARIABLE x\nId(arg) == arg\n====\n");
    let mut state_prog = tlx_sema::Program::load(&state_path, &[]).unwrap();
    let Some(RootSymbol::Def(state_def)) = state_prog.lookup_root("Id") else { panic!("Id") };
    let state_param = state_prog.defs[state_def.idx()].params[0];
    let state_ip = Interp::new(state_prog, Default::default()).unwrap();
    let var_args = vec![Expr::new(ExprKind::Var(VarId(0)), Span::default())];
    let state_a = [Value::Int(1)];
    let next_a = [None];
    let next_b = [Some(Value::Int(2))];
    let shifted_origin = StateOrigin { s0: StateRef::Partial(&next_a), level: 0, shifted: true };
    for cx in [Ctx::action(&state_a, &next_a, 0).primed(), Ctx::action_origin(shifted_origin, &next_a)] {
        // State-dependent expression gets `owner_frame_id == cx.state_frame_id`.
        let frame_bound =
            state_ip.bind_params(&[state_param], &var_args, &Env::default(), &cx, Env::default(), false, true, false).unwrap();
        let Some(Binding::Thunk(t)) = frame_bound.lookup(state_param) else { panic!("owned thunk") };
        let memo = t.memo.as_ref().expect("primed/shifted state expr gets frame-stamped memo");
        assert_eq!(memo.owner_frame_id(), cx.state_frame_id());
        assert!(memo.matches_frame(cx.state_frame_id()));
        let other = Ctx::action(&state_a, &next_b, 0).primed();
        assert!(!memo.matches_frame(other.state_frame_id()), "frame-stamped memo must not match a different frame");
        let local = Expr::new(ExprKind::Local(state_param), Span::default());
        assert_eq!(state_ip.eval(&local, &frame_bound, &other).unwrap(), Value::Int(2));
    }

    // Cross-mode ThunkMemo semantics (TLC `LazyValue.getCachedValue` +
    // `EvalControl.semanticallyEquivalent`):
    // - A `LazyFcn` resolved in mode 1 (`keep_lazy = true`) must never leak
    //   into mode 0 (strict).
    // - A concrete non-lazy value (`!v.has_lazy_callable()`) resolved in mode 1
    //   is reused by subsequent mode 0 reads and clears mode 0 poison.
    // - Mode 0 Ok satisfies mode 1 and clears a pending mode 1 poison bit.
    let lazy_fcn_val = ip
        .eval(
            &Expr::new(
                ExprKind::FnConstruct {
                    bounds: vec![Bound {
                        vars: BoundVars::Many(vec![param]),
                        set: Expr::new(ExprKind::SetEnum(vec![Expr::new(ExprKind::Num(1), Span::default())]), Span::default()),
                    }],
                    body: Expr::new(ExprKind::Local(param), Span::default()),
                },
                Span::default(),
            ),
            &Env::default(),
            &Ctx::NONE.lazy(true),
        )
        .unwrap();
    assert!(lazy_fcn_val.has_lazy_callable(), "KeepLazy FnConstruct yields a LazyFcn");
    let lazy_callable = ThunkMemo::new(0);
    let _ = lazy_callable.get_or_init(true, || Ok(lazy_fcn_val.clone()));
    assert!(lazy_callable.get(true).and_then(|r| r.as_ref().ok()).is_some());
    assert!(lazy_callable.get(false).is_none(), "keep_lazy LazyFcn must never leak into strict mode");

    let lazy_concrete = ThunkMemo::from_err(0, false, EvalError::new("strict fail"), DeferPurity::Constant);
    assert!(lazy_concrete.is_poisoned_in(false));
    let _ = lazy_concrete.get_or_init(true, || Ok(Value::Int(7)));
    assert_eq!(lazy_concrete.get(true).and_then(|r| r.as_ref().ok()), Some(&Value::Int(7)));
    assert_eq!(
        lazy_concrete.get(false).and_then(|r| r.as_ref().ok()),
        Some(&Value::Int(7)),
        "concrete non-lazy value resolved under keep_lazy must satisfy subsequent strict reads (TLC LazyValue)"
    );
    assert!(!lazy_concrete.is_poisoned_in(false), "concrete keep_lazy Ok must clear strict poison");

    let pending_lazy = ThunkMemo::poisoned_pending(0, true, DeferPurity::Constant);
    assert!(pending_lazy.is_poisoned_in(true));
    assert!(!pending_lazy.is_poisoned_in(false));
    let _ = pending_lazy.get_or_init(false, || Ok(Value::Int(9)));
    assert_eq!(pending_lazy.get(true).and_then(|r| r.as_ref().ok()), Some(&Value::Int(9)));
    assert!(!pending_lazy.is_poisoned_in(true), "strict Ok must clear pending keep_lazy poison");

    drop(args);
    let local = Expr::new(ExprKind::Local(param), Span::default());
    assert!(ip.eval(&local, &strict_bound, &Ctx::NONE).is_err());
    assert!(ip.eval(&local, &lazy_bound, &Ctx::NONE.lazy(true)).is_err());
}

#[test]
fn active_frame_thunk_memo_shares_within_frame_and_isolates_branches_and_primes() {
    let (ip, param, _) = interpreter();
    let args = [Expr::new(ExprKind::Var(VarId(0)), Span::default())];
    let state = [Value::Int(42)];
    let next1 = [Some(Value::Int(10))];
    let next2 = [Some(Value::Int(20))];

    // Binding in an action context produces an active-frame memo.
    let bind_cx = Ctx::action(&state, &next1, 0);
    let bound = ip.bind_params(&[param], &args, &Env::default(), &bind_cx, Env::default(), true, false, false).unwrap();
    let Some(Binding::Thunk(thunk)) = bound.lookup(param) else { panic!("active-frame thunk") };
    let memo = thunk.memo.as_ref().expect("active-frame memo");
    assert!(memo.is_active_frame());

    // After an unrelated assignment advances `state_frame_id`, reads in the
    // new active frame share across `keep_lazy -> strict` for concrete values.
    let later_cx = Ctx::action(&state, &next1, 0);
    assert_ne!(later_cx.state_frame_id(), bind_cx.state_frame_id());
    let local = Expr::new(ExprKind::Local(param), Span::default());
    assert_eq!(ip.eval(&local, &bound, &later_cx.lazy(true)).unwrap(), Value::Int(42));
    assert_eq!(memo.get_active(later_cx.state_frame_id(), false).and_then(Result::ok), Some(Value::Int(42)));
    assert_eq!(ip.eval(&local, &bound, &later_cx).unwrap(), Value::Int(42));

    // Primed reads bypass and do not clobber the active unprimed frame slot.
    let primed_cx = later_cx.primed();
    assert_eq!(ip.eval(&local, &bound, &primed_cx).unwrap(), Value::Int(10));
    assert_eq!(memo.get_active(later_cx.state_frame_id(), false).and_then(Result::ok), Some(Value::Int(42)));

    // An independent branch (new `state_frame_id`) does not observe the
    // earlier branch's cached entry, and re-stamps cleanly for its own frame.
    let branch_cx = Ctx::action(&state, &next2, 0);
    assert_ne!(branch_cx.state_frame_id(), later_cx.state_frame_id());
    assert!(memo.get_active(branch_cx.state_frame_id(), false).is_none());
    assert_eq!(ip.eval(&local, &bound, &branch_cx.lazy(true)).unwrap(), Value::Int(42));
    assert_eq!(memo.get_active(branch_cx.state_frame_id(), false).and_then(Result::ok), Some(Value::Int(42)));
    assert!(memo.get_active(later_cx.state_frame_id(), false).is_none());

    // A `LazyFcn` stored under `keep_lazy = true` in an active-frame memo
    // still never leaks into strict (`keep_lazy = false`) reads.
    let lazy_fcn = ip
        .eval(
            &Expr::new(
                ExprKind::FnConstruct {
                    bounds: vec![Bound {
                        vars: BoundVars::Many(vec![LocalId(0)]),
                        set: Expr::new(ExprKind::SetEnum(vec![Expr::new(ExprKind::Num(1), Span::default())]), Span::default()),
                    }],
                    body: Expr::new(ExprKind::Num(1), Span::default()),
                },
                Span::default(),
            ),
            &Env::default(),
            &Ctx::NONE.lazy(true),
        )
        .unwrap();
    let active_lazy = ThunkMemo::active_frame();
    let _ = active_lazy.store_active(99, true, Ok(lazy_fcn));
    assert!(active_lazy.get_active(99, true).and_then(Result::ok).is_some());
    assert!(active_lazy.get_active(99, false).is_none(), "active-frame keep_lazy LazyFcn must never leak into strict mode");
}

#[test]
fn program_has_effects_distinguishes_pure_extended_modules_from_volatile_uses() {
    let dir = tlx_testkit::TempDir::new("prog_effects");
    let pure_path = dir.write(
        "PureExt.tla",
        "---- MODULE PureExt ----\n\
         EXTENDS Naturals, Sequences, FiniteSets, TLC\n\
         F == (1 :> 2) @@ (2 :> 3)\n\
         VariantGetOrElse(tag, v, d) == IF v.tag = tag THEN v.value ELSE d\n\
         V == VariantGetOrElse(\"Tag\", [tag |-> \"Tag\", value |-> 1], 0)\n\
         ====\n",
    );
    let pure_prog = tlx_sema::Program::load(&pure_path, &[]).unwrap();
    let pure_ip = Interp::new(pure_prog, Default::default()).unwrap();
    assert!(!pure_ip.program_has_effects, "extending TLC without calling volatile builtins must stay effect-free");

    let eff_path = dir.write(
        "EffLazy.tla",
        "---- MODULE EffLazy ----\n\
         EXTENDS Naturals, TLC\n\
         Hidden == [k \\in {1} |-> TLCSet(1, k)]\n\
         ====\n",
    );
    let eff_prog = tlx_sema::Program::load(&eff_path, &[]).unwrap();
    let eff_ip = Interp::new(eff_prog, Default::default()).unwrap();
    assert!(eff_ip.program_has_effects, "referencing TLCSet inside a LazyFcn must mark program_has_effects");
}

#[test]
fn env_scope_preserves_poisoned_detection_across_shadowed_lets_and_env_switches() {
    let dir = tlx_testkit::TempDir::new("env_scope_poison");
    let path = dir.write(
        "EnvScopePoison.tla",
        "---- MODULE EnvScopePoison ----\n\
         EXTENDS Naturals\n\
         Use(z) == z\n\
         ShadowCase ==\n\
             LET RECURSIVE Outer(_)\n\
                 Outer(x) ==\n\
                     LET a == x\n\
                     IN Use(<< IF FALSE THEN Outer(0) ELSE 0, a >>)\n\
             IN Outer(1)\n\
         CrossEnvCase ==\n\
             LET RECURSIVE Outer(_, _, _)\n\
                 Outer(flag, x, y) ==\n\
                     LET a == IF flag = 0 THEN << x, y >> ELSE x\n\
                     IN IF flag = 0 THEN Use(a)\n\
                        ELSE Outer(0, 0, a)\n\
             IN Outer(1, 1, 0)\n\
         ====\n",
    );
    let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let lookup = |prog: &mut tlx_sema::Program, name: &str| match prog.lookup_root(name) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("missing {name}"),
    };
    let shadow_root = lookup(&mut prog, "ShadowCase");
    let cross_root = lookup(&mut prog, "CrossEnvCase");
    let ip = Interp::new(prog, Default::default()).unwrap();

    // 1. CleanLetsShadow: `Outer(x)` defines `LET a == x` and passes
    //    `<< IF FALSE THEN Outer(0) ELSE 0, a >>` to `Use`. With `x` bound to
    //    a poisoned thunk, walking `Outer(0)` must NOT leak `a` into
    //    `clean_lets` and hide `x` in the sibling `a`.
    let DefKind::Op(shadow_body) = &ip.prog.defs[shadow_root.idx()].kind else { panic!("Op") };
    let ExprKind::Let { defs: outer_defs, .. } = &*shadow_body.kind else { panic!("Let") };
    let outer_def = &ip.prog.defs[outer_defs[0].idx()];
    let x_local = outer_def.params[0];
    let DefKind::Op(outer_body) = &outer_def.kind else { panic!("Outer Op") };
    let ExprKind::Let { body: use_call, .. } = &*outer_body.kind else { panic!("inner Let") };
    let ExprKind::Apply { args: use_args, .. } = &*use_call.kind else { panic!("Use Apply") };
    let poisoned = Binding::Thunk(Arc::new(Thunk {
        expr: Expr::new(ExprKind::Local(LocalId(0)), Span::default()),
        env: Env::default(),
        memo: Some(ThunkMemo::from_err(0, false, EvalError::new("boom"), DeferPurity::Constant)),
    }));
    let env_shadow = Env::default().bind(x_local, poisoned.clone());
    let deferred = ip.pre_defer_poisoned_arg(&use_args[0], &env_shadow, &Ctx::NONE);
    assert!(
        matches!(deferred, Some(Binding::Thunk(ref t)) if t.is_poisoned_in(false)),
        "CleanLetsShadow must still detect poisoned `x` in sibling `a` after walking shadowed `Outer(0)`"
    );

    // 2. SeenDefsCrossEnv: `Outer(flag, x, y)` defines `LET a == IF flag = 0 THEN << x, y >> ELSE x`.
    //    In `env2` (`flag = 0, x = 0, y = Name(a, env1)` where `env1` binds
    //    `x` to a poisoned thunk), active `seen_lets` for `a` in `env2` must
    //    NOT skip inspecting `a` in `env1`.
    let DefKind::Op(cross_body) = &ip.prog.defs[cross_root.idx()].kind else { panic!("Op") };
    let ExprKind::Let { defs: cross_defs, .. } = &*cross_body.kind else { panic!("Let") };
    let cross_outer = &ip.prog.defs[cross_defs[0].idx()];
    let (flag_l, x_l, y_l) = (cross_outer.params[0], cross_outer.params[1], cross_outer.params[2]);
    let DefKind::Op(cross_outer_body) = &cross_outer.kind else { panic!("Outer Op") };
    let ExprKind::Let { body: if_expr, .. } = &*cross_outer_body.kind else { panic!("inner Let") };
    let ExprKind::If { then, .. } = &*if_expr.kind else { panic!("If") };
    let ExprKind::Apply { args: then_args, .. } = &*then.kind else { panic!("Use(a)") };
    let a_expr = &then_args[0];
    let env1 = Env::default().bind_val(flag_l, Value::Int(1)).bind(x_l, poisoned).bind_val(y_l, Value::Int(0));
    let env2 = Env::default().bind_val(flag_l, Value::Int(0)).bind_val(x_l, Value::Int(0)).bind(y_l, ip.bind_by_name(a_expr, &env1));
    let deferred_cross = ip.pre_defer_poisoned_arg(a_expr, &env2, &Ctx::NONE);
    assert!(
        matches!(deferred_cross, Some(Binding::Thunk(ref t)) if t.is_poisoned_in(false)),
        "SeenDefsCrossEnv must detect poisoned `x` inside `a` in captured `env1` even while `a` is active in `env2`"
    );
}

#[test]
fn state_memo_caches_the_value_per_definition() {
    let memo = StateMemo::default();
    let evals = std::cell::Cell::new(0);
    let value = |v: i64| {
        evals.set(evals.get() + 1);
        Value::Int(v)
    };
    let (d0, d1) = (DefId(0), DefId(1));
    assert_eq!(memo.get_or_eval(d0, || Ok(value(7))).unwrap(), Value::Int(7));
    assert_eq!(memo.get_or_eval(d0, || Ok(value(8))).unwrap(), Value::Int(7));
    assert_eq!(evals.get(), 1, "a known definition must not be re-evaluated");
    assert_eq!(memo.get_or_eval(d1, || Ok(value(9))).unwrap(), Value::Int(9));
    assert_eq!(evals.get(), 2, "the memo is keyed by definition, not one value");
}

#[test]
fn def_cache_over_shares_one_memo_and_reports_missing_primed() {
    let memo = std::rc::Rc::new(StateMemo::default());
    let (d, other) = (DefId(3), DefId(4));
    let mut first = DefCache::over(memo.clone(), None);
    first.seed(d, false, Value::Int(1));
    // A second cache over the same state sees the seeded value: the memo is
    // the state's, not the context's.
    let second = DefCache::over(memo, None);
    assert!(second.knows(d, false));
    assert!(!second.knows(other, false));
    assert!(!second.knows(d, true), "no primed memo was handed out");
}

#[test]
fn def_cache_unprimed_does_not_memoize_primed_values() {
    let (d, other) = (DefId(0), DefId(1));
    let mut cache = DefCache::unprimed();
    cache.seed(d, false, Value::Int(1));
    assert!(cache.knows(d, false));
    assert!(!cache.knows(d, true), "a partial next state has no primed memo");
    // A primed seed turns the primed memo on for this cache only.
    cache.seed(d, true, Value::Int(2));
    assert!(cache.knows(d, true));
    assert!(!cache.knows(other, true));
}

#[test]
fn def_cache_seed_keeps_the_first_value() {
    let d = DefId(0);
    let mut cache = DefCache::unprimed();
    cache.seed(d, false, Value::Int(1));
    cache.seed(d, false, Value::Int(2));
    assert_eq!(cache.current().get_or_eval(d, || unreachable!()).unwrap(), Value::Int(1));
}

#[test]
fn def_cache_from_source_defers_the_lookup_and_shares_it() {
    struct Shared<'a> {
        lookups: &'a std::cell::Cell<u32>,
        memo: std::rc::Rc<StateMemo>,
    }
    impl MemoSource for Shared<'_> {
        fn memo(&self, _next: bool) -> std::rc::Rc<StateMemo> {
            self.lookups.set(self.lookups.get() + 1);
            self.memo.clone()
        }
    }
    let d = DefId(0);
    let lookups = std::cell::Cell::new(0);
    let memo = std::rc::Rc::new(StateMemo::default());
    let source = || Shared { lookups: &lookups, memo: memo.clone() };
    let mut first = DefCache::from_source(Box::new(source()), false);
    assert_eq!(lookups.get(), 0, "a context that reads no definition does not look the memo up");
    first.seed(d, false, Value::Int(1));
    assert_eq!(lookups.get(), 1);
    // The second cache starts from the same source, so it shares the state's
    // memo instead of getting a fresh one.
    let second = DefCache::from_source(Box::new(source()), true);
    assert_eq!(lookups.get(), 1, "still deferred");
    assert!(second.knows(d, false));
    assert_eq!(lookups.get(), 2);
}

#[test]
fn for_each_binding_streams_first_variable_fastest() {
    let dir = tlx_testkit::TempDir::new("stream_order");
    let path = dir.write(
        "StreamOrder.tla",
        "---- MODULE StreamOrder ----\n\
         EXTENDS Naturals\n\
         Big == \\E x, y \\in SUBSET (1..31) : TRUE\n\
         Mixed == \\E x \\in SUBSET (1..2), y \\in {10, 20} : TRUE\n\
         ====\n",
    );
    let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let quant_bounds = |prog: &mut tlx_sema::Program, name: &str| -> (Vec<Bound>, LocalId, LocalId) {
        let Some(RootSymbol::Def(def)) = prog.lookup_root(name) else { panic!("{name}") };
        let DefKind::Op(body) = &prog.defs[def.idx()].kind else { panic!("body") };
        let ExprKind::Quant { bounds, .. } = &*body.kind else { panic!("quant") };
        let mut locals = Vec::new();
        for b in bounds {
            if let BoundVars::Many(ls) = &b.vars {
                locals.extend_from_slice(ls);
            }
        }
        (bounds.clone(), locals[0], locals[1])
    };
    let (big_bounds, bx, by) = quant_bounds(&mut prog, "Big");
    let (mix_bounds, mx, my) = quant_bounds(&mut prog, "Mixed");
    let ip = Interp::new(prog, Default::default()).unwrap();

    // First 5 bindings of `x, y \in SUBSET (1..31)`: `x` varies fastest.
    let mut seen = Vec::new();
    let completed = ip
        .for_each_binding(&big_bounds, &Env::default(), &Ctx::NONE, &mut |env| {
            let x = ip.read_local(bx, env, &Ctx::NONE)?.to_string();
            let y = ip.read_local(by, env, &Ctx::NONE)?.to_string();
            seen.push((x, y));
            Ok(seen.len() < 5)
        })
        .unwrap();
    assert!(!completed, "visitor stopped after 5 bindings");
    assert_eq!(
        seen,
        vec![
            ("{}".into(), "{}".into()),
            ("{1}".into(), "{}".into()),
            ("{2}".into(), "{}".into()),
            ("{3}".into(), "{}".into()),
            ("{4}".into(), "{}".into()),
        ]
    );

    // Exhaustive mixed `x \in SUBSET (1..2), y \in {10, 20}`: first variable fastest.
    let mut mixed = Vec::new();
    let completed = ip
        .for_each_binding(&mix_bounds, &Env::default(), &Ctx::NONE, &mut |env| {
            let x = ip.read_local(mx, env, &Ctx::NONE)?.to_string();
            let y = ip.read_local(my, env, &Ctx::NONE)?.to_string();
            mixed.push((x, y));
            Ok(true)
        })
        .unwrap();
    assert!(completed);
    assert_eq!(
        mixed,
        vec![
            ("{}".into(), "10".into()),
            ("{1}".into(), "10".into()),
            ("{2}".into(), "10".into()),
            ("{1, 2}".into(), "10".into()),
            ("{}".into(), "20".into()),
            ("{1}".into(), "20".into()),
            ("{2}".into(), "20".into()),
            ("{1, 2}".into(), "20".into()),
        ]
    );
}

#[test]
fn three_binder_bindings_reuse_the_frame_in_place_and_detach() {
    let dir = tlx_testkit::TempDir::new("flat_order");
    let path = dir.write(
        "FlatOrder.tla",
        "---- MODULE FlatOrder ----\n\
         EXTENDS Naturals\n\
         Three == \\A i, j, k \\in {1, 2} : TRUE\n\
         ====\n",
    );
    let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let Some(RootSymbol::Def(def)) = prog.lookup_root("Three") else { panic!("Three") };
    let DefKind::Op(body) = &prog.defs[def.idx()].kind else { panic!("body") };
    let ExprKind::Quant { bounds, .. } = &*body.kind else { panic!("quant") };
    let bounds = bounds.clone();
    let ip = Interp::new(prog, Default::default()).unwrap();

    // A closure that reads the bindings but keeps nothing: every tuple is
    // evaluated in the same flat frame (`Env::id` is its innermost frame).
    let mut ids = Vec::new();
    let mut order = Vec::new();
    let completed = ip
        .for_each_binding(&bounds, &Env::default(), &Ctx::NONE, &mut |env| {
            ids.push(env.id());
            let mut triple = Vec::new();
            for b in &bounds {
                for l in b.vars.locals() {
                    triple.push(ip.read_local(*l, env, &Ctx::NONE)?.to_string());
                }
            }
            order.push(triple.join(","));
            Ok(true)
        })
        .unwrap();
    assert!(completed);
    assert_eq!(order, vec!["1,1,1", "2,1,1", "1,2,1", "2,2,1", "1,1,2", "2,1,2", "1,2,2", "2,2,2"]);
    assert!(ids.windows(2).all(|w| w[0] == w[1]), "an unretained binding reuses its frame");

    // A closure that keeps the environments forces the frame to detach: each
    // visit keeps its own values, so the reused frame is never overwritten.
    let mut envs = Vec::new();
    ip.for_each_binding(&bounds, &Env::default(), &Ctx::NONE, &mut |env| {
        envs.push(env.clone());
        Ok(true)
    })
    .unwrap();
    let kept: Vec<String> = envs
        .iter()
        .map(|env| {
            let mut triple = Vec::new();
            for b in &bounds {
                for l in b.vars.locals() {
                    triple.push(ip.read_local(*l, env, &Ctx::NONE).unwrap().to_string());
                }
            }
            triple.join(",")
        })
        .collect();
    assert_eq!(kept, order);
}

#[test]
fn three_binder_outer_guard_is_not_evaluated_before_the_inner_binder_short_circuits() {
    let dir = tlx_testkit::TempDir::new("guard_order");
    let path = dir.write(
        "GuardOrder.tla",
        "---- MODULE GuardOrder ----\n\
         EXTENDS Naturals\n\
         S == 1..3\n\
         \\* `i # i` is false for every value of the innermost binder, so the\n\
         \\* erroring conjunct about the outer binder `j` must never be reached.\n\
         NotPremature ==\n\
             \\A i, j, k \\in S :\n\
                 /\\ i # i\n\
                 /\\ j \\div (j - j) = 0\n\
                 /\\ k > 0\n\
                 => TRUE\n\
         \\* The same conjunct errors as soon as an evaluation reaches it.\n\
         Reached ==\n\
             \\A i, j, k \\in S :\n\
                 /\\ i = i\n\
                 /\\ j \\div (j - j) = 0\n\
                 /\\ k > 0\n\
                 => TRUE\n\
         \\* `j > 1` is false for the first outer value and true afterwards: a\n\
         \\* cached false must not be reused for the later outer values, where\n\
         \\* the erroring conjunct is reached.\n\
         StaleGuard ==\n\
             \\A i, j, k \\in S :\n\
                 /\\ i > 0\n\
                 /\\ j > 1\n\
                 /\\ k \\div (k - k) = 0\n\
                 => TRUE\n\
         \\* A streamed domain (`SUBSET`) reports no odometer position, so the\n\
         \\* guarded evaluation must fall back to uncached conjuncts.\n\
         Streamed ==\n\
             \\A i, j, k \\in SUBSET (1..2) :\n\
                 /\\ i \\subseteq i\n\
                 /\\ j \\subseteq j\n\
                 /\\ k \\subseteq k\n\
                 => i = i\n\
         ====\n",
    );
    let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let body_of = |prog: &mut tlx_sema::Program, name: &str| -> Expr {
        let Some(RootSymbol::Def(def)) = prog.lookup_root(name) else { panic!("{name}") };
        let DefKind::Op(body) = &prog.defs[def.idx()].kind else { panic!("body") };
        body.clone()
    };
    let not_premature = body_of(&mut prog, "NotPremature");
    let reached = body_of(&mut prog, "Reached");
    let stale = body_of(&mut prog, "StaleGuard");
    let streamed = body_of(&mut prog, "Streamed");
    let ip = Interp::new(prog, Default::default()).unwrap();
    assert_eq!(ip.eval(&not_premature, &Env::default(), &Ctx::NONE).unwrap(), Value::Bool(true));
    assert_eq!(ip.eval(&streamed, &Env::default(), &Ctx::NONE).unwrap(), Value::Bool(true));
    for (name, body) in [("Reached", &reached), ("StaleGuard", &stale)] {
        let err = ip.eval(body, &Env::default(), &Ctx::NONE).expect_err("{name} errors when its guard is reached");
        assert!(err.to_string().contains("\\div"), "{name}: unexpected error: {err}");
    }
}

#[test]
fn paranoid_mode_evaluates_arena_expressions_via_eval_tree() {
    let dir = tlx_testkit::TempDir::new("paranoid_oracle");
    let path = dir.write(
        "ParanoidOracle.tla",
        "---- MODULE ParanoidOracle ----\n\
         EXTENDS Naturals\n\
         Filter == {x \\in 1..5 : x % 2 = 0}\n\
         LazyFilter == {x \\in SUBSET {1, 2} : 1 \\in x}\n\
         Fcn == [x \\in 1..3 |-> x * x]\n\
         LazyFcn == [x \\in SUBSET {1} |-> x = {1}]\n\
         Quant == \\A x \\in 1..3, y \\in 1..2 : y > 0 => x + y > 1\n\
         Except == [[k \\in {1} |-> 2] EXCEPT ![1] = LET a == @ IN a + 5]\n\
         ====\n",
    );
    let load = |paranoid: bool| -> (Arc<Interp>, Vec<Expr>) {
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let bodies = ["Filter", "LazyFilter", "Fcn", "LazyFcn", "Quant", "Except"]
            .into_iter()
            .map(|name| {
                let Some(RootSymbol::Def(def)) = prog.lookup_root(name) else { panic!("{name}") };
                let DefKind::Op(body) = &prog.defs[def.idx()].kind else { panic!("body") };
                body.clone()
            })
            .collect();
        let mut ip = Interp::new(prog, Default::default()).unwrap();
        Arc::get_mut(&mut ip).expect("unique Interp").paranoid = paranoid;
        (ip, bodies)
    };
    let (ip_code, code_bodies) = load(false);
    let (ip_tree, tree_bodies) = load(true);
    let env = Env::default();
    for (e_code, e_tree) in code_bodies.iter().zip(&tree_bodies) {
        assert!(ip_code.prog.expr_id(e_code).is_some());
        assert!(ip_tree.prog.expr_id(e_tree).is_some());
        let v_code = ip_code.eval(e_code, &env, &Ctx::NONE).unwrap();
        let v_tree = ip_tree.eval(e_tree, &env, &Ctx::NONE).unwrap();
        assert!(tlx_value::order::eq_tlc(&v_code, &v_tree).unwrap());
        let c_code = ip_code.eval_cow(e_code, &env, &Ctx::NONE).unwrap();
        let c_tree = ip_tree.eval_cow(e_tree, &env, &Ctx::NONE).unwrap();
        assert!(tlx_value::order::eq_tlc(&c_code, &c_tree).unwrap());
    }
    assert!(ip_tree.eval_bool(&tree_bodies[4], &env, &Ctx::NONE).unwrap());
    assert!(ip_code.codes.iter().any(|s| s.get().is_some()), "normal mode compiles arena expressions");
    assert!(ip_tree.codes.iter().all(|s| s.get().is_none()), "paranoid mode must bypass code.rs and run eval_tree");
}

#[test]
fn ho_recursive_classification_and_lambda_effect_cache_invariants() {
    let dir = tlx_testkit::TempDir::new("ho_rec_cache");
    let path = dir.write(
        "HoRecCache.tla",
        "---- MODULE HoRecCache ----\n\
         EXTENDS Naturals, TLC\n\
         RECURSIVE Fold(_, _, _)\n\
         Fold(Op(_, _), v, S) ==\n\
             IF S = {} THEN v\n\
             ELSE LET w == CHOOSE x \\in S : TRUE\n\
                  IN Fold(Op, Op(v, w), S \\ {w})\n\
         MyFold(Op(_, _), v, S) ==\n\
             LET RECURSIVE Loop(_, _)\n\
                 Loop(acc, rem) ==\n\
                     IF rem = {} THEN acc\n\
                     ELSE LET w == CHOOSE x \\in rem : TRUE\n\
                          IN Loop(Op(acc, w), rem \\ {w})\n\
             IN Loop(v, S)\n\
         ApplyOnce(Op(_, _), x, y) == Op(x, y)\n\
         RECURSIVE Fact(_)\n\
         Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)\n\
         FirstOrderLet(n) ==\n\
             LET RECURSIVE Down(_)\n\
                 Down(k) == IF k = 0 THEN 0 ELSE Down(k - 1)\n\
             IN Down(n)\n\
         PureLam(x, y) == Fold(LAMBDA a, b : a + b, x, {y})\n\
         EffLam(x, y) == Fold(LAMBDA a, b : IF TLCSet(1, b) THEN a + b ELSE 0, x, {y})\n\
         ====\n",
    );
    let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let def_id = |prog: &mut tlx_sema::Program, name: &str| match prog.lookup_root(name) {
        Some(RootSymbol::Def(d)) => d,
        _ => panic!("missing {name}"),
    };
    let fold_d = def_id(&mut prog, "Fold");
    let my_fold_d = def_id(&mut prog, "MyFold");
    let apply_once_d = def_id(&mut prog, "ApplyOnce");
    let fact_d = def_id(&mut prog, "Fact");
    let fo_let_d = def_id(&mut prog, "FirstOrderLet");
    let pure_lam_d = def_id(&mut prog, "PureLam");
    let eff_lam_d = def_id(&mut prog, "EffLam");
    let ip = Interp::new(prog, Default::default()).unwrap();

    // `Fold` and `MyFold`'s inner `LET RECURSIVE Loop` are higher-order recursive.
    assert!(ip.def_ho_recursive[fold_d.idx()], "Fold must be def_ho_recursive");
    let DefKind::Op(my_fold_body) = &ip.prog.defs[my_fold_d.idx()].kind else { panic!("MyFold Op") };
    let ExprKind::Let { defs: my_fold_lets, .. } = &*my_fold_body.kind else { panic!("MyFold Let") };
    assert!(ip.def_ho_recursive[my_fold_lets[0].idx()], "LET RECURSIVE Loop inside MyFold must be def_ho_recursive");

    // Non-recursive HO, first-order recursive, and first-order LET recursive stay false.
    assert!(!ip.def_ho_recursive[apply_once_d.idx()], "non-recursive HO def must not be def_ho_recursive");
    assert!(!ip.def_ho_recursive[fact_d.idx()], "first-order recursive Fact must not be def_ho_recursive");
    let DefKind::Op(fo_let_body) = &ip.prog.defs[fo_let_d.idx()].kind else { panic!("FirstOrderLet Op") };
    let ExprKind::Let { defs: fo_lets, .. } = &*fo_let_body.kind else { panic!("FirstOrderLet Let") };
    assert!(!ip.def_ho_recursive[fo_lets[0].idx()], "first-order LET RECURSIVE Down must not be def_ho_recursive");

    // `ThunkMemo::effect_free` is non-poisoned and marked proven effect-free;
    // `ThunkMemo::new` is not marked proven effect-free.
    let ef = ThunkMemo::effect_free(0, DeferPurity::Constant);
    assert!(ef.is_proven_effect_free());
    assert_eq!(ef.poisoned_mask(), 0);
    assert!(!ThunkMemo::new(0).is_proven_effect_free());
    assert!(ThunkMemo::from_err(0, false, EvalError::new("e"), DeferPurity::Constant).is_proven_effect_free());
    assert!(ThunkMemo::poisoned_pending(0, true, DeferPurity::Constant).is_proven_effect_free());

    // `OpVal::Lambda` effect_cache populates `Constant` for pure lambdas and
    // `Impure` for effectful lambdas on top-level scans.
    let extract_lambda = |d: DefId| -> OpVal {
        let DefKind::Op(body) = &ip.prog.defs[d.idx()].kind else { panic!("Op") };
        let ExprKind::Apply { args, .. } = &*body.kind else { panic!("Apply") };
        ip.op_val(&args[0], &Env::default()).unwrap()
    };
    let pure_op = extract_lambda(pure_lam_d);
    let eff_op = extract_lambda(eff_lam_d);
    let op_param = ip.prog.defs[fold_d.idx()].params[0];
    let op_call = Expr::new(
        ExprKind::Apply {
            op: OpRef::Param(op_param),
            args: vec![Expr::new(ExprKind::Num(0), Span::default()), Expr::new(ExprKind::Num(1), Span::default())],
        },
        Span::default(),
    );

    let env_pure = Env::default().bind(op_param, Binding::Op(pure_op.clone()));
    assert_eq!(ip.expr_purity_in(&op_call, &env_pure, &Ctx::NONE), DeferPurity::Constant);
    let OpVal::Lambda(pure_lam) = &pure_op else { panic!("Lambda") };
    assert_eq!(pure_lam.cached_purity(false), Some(DeferPurity::Constant));

    let env_eff = Env::default().bind(op_param, Binding::Op(eff_op.clone()));
    assert_eq!(ip.expr_purity_in(&op_call, &env_eff, &Ctx::NONE), DeferPurity::Impure);
    let OpVal::Lambda(eff_lam) = &eff_op else { panic!("Lambda") };
    assert_eq!(eff_lam.cached_purity(false), Some(DeferPurity::Impure));
}

#[test]
fn bind_fn_args_rejects_arity_and_type_mismatches() {
    use tlx_runtime::ErrorKind;

    let (ip, _, _) = interpreter();
    let dummy_set = || Expr::new(ExprKind::SetEnum(Vec::new()), Span::default());
    let (l0, l1, l2) = (LocalId(0), LocalId(1), LocalId(2));
    let env = Env::default();

    // Multi-var `Many` bounds expecting 2 arguments:
    let bounds_many = vec![Bound { vars: BoundVars::Many(vec![l0, l1]), set: dummy_set() }];
    let short = Value::tuple(vec![Value::Int(1)]);
    let long = Value::tuple(vec![Value::Int(1), Value::Int(2), Value::Int(3)]);
    for bad in [&short, &long, &Value::Int(42)] {
        let err = ip.bind_fn_args(&bounds_many, bad, &env).unwrap_err();
        assert_eq!(err.kind, ErrorKind::FunctionDomain, "expected FunctionDomain for {bad}, got: {err:?}");
    }
    let ok = ip.bind_fn_args(&bounds_many, &Value::tuple(vec![Value::Int(10), Value::Int(20)]), &env).unwrap();
    assert_eq!(ip.read_local(l0, &ok, &Ctx::NONE).unwrap(), Value::Int(10));
    assert_eq!(ip.read_local(l1, &ok, &Ctx::NONE).unwrap(), Value::Int(20));

    // Mixed `Tuple` + `Many` bounds expecting 2 top-level slots (no OOB panic on short tuple):
    let bounds_mixed =
        vec![Bound { vars: BoundVars::Tuple(vec![l0, l1]), set: dummy_set() }, Bound { vars: BoundVars::Many(vec![l2]), set: dummy_set() }];
    assert_eq!(ip.bind_fn_args(&bounds_mixed, &short, &env).unwrap_err().kind, ErrorKind::FunctionDomain);
    assert_eq!(ip.bind_fn_args(&bounds_mixed, &long, &env).unwrap_err().kind, ErrorKind::FunctionDomain);
    // Right top-level arity (2), wrong inner tuple arity (3 != 2):
    let bad_inner = Value::tuple(vec![Value::tuple(vec![Value::Int(1), Value::Int(2), Value::Int(3)]), Value::Int(9)]);
    assert!(ip.bind_fn_args(&bounds_mixed, &bad_inner, &env).is_err());
    let good = Value::tuple(vec![Value::tuple(vec![Value::Int(1), Value::Int(2)]), Value::Int(9)]);
    let ok = ip.bind_fn_args(&bounds_mixed, &good, &env).unwrap();
    assert_eq!(ip.read_local(l0, &ok, &Ctx::NONE).unwrap(), Value::Int(1));
    assert_eq!(ip.read_local(l1, &ok, &Ctx::NONE).unwrap(), Value::Int(2));
    assert_eq!(ip.read_local(l2, &ok, &Ctx::NONE).unwrap(), Value::Int(9));
}

// ------------------------------------------------------------------
// `Ctx` representation accessors and the `Snap` round trip.

#[test]
fn ctx_var_reads_follow_the_context_shape() {
    let s0 = [Value::Int(10), Value::Int(11)];
    let partial = [Some(Value::Int(20)), None];
    let next = [Some(Value::Int(20)), Some(Value::Int(21))];
    let (x, y) = (VarId(0), VarId(1));

    // Constant context: no state, so no variable value.
    assert_eq!(Ctx::NONE.var_value(x), None);
    assert_eq!(Ctx::NONE.full_unprimed_var(x), None);

    // State context: every variable reads the complete current state.
    let state = Ctx::state(&s0, 3);
    assert_eq!(state.var_value(x), Some(&Value::Int(10)));
    assert_eq!(state.var_value(y), Some(&Value::Int(11)));
    assert_eq!(state.full_unprimed_var(y), Some(&Value::Int(11)));

    // Action context: unprimed reads use `s0`, primed reads use `s1`.
    let action = Ctx::action(&s0, &next, 3);
    assert_eq!(action.var_value(x), Some(&Value::Int(10)));
    assert_eq!(action.full_unprimed_var(x), Some(&Value::Int(10)));
    let primed = action.primed();
    assert_eq!(primed.var_value(x), Some(&Value::Int(20)));
    assert_eq!(primed.full_unprimed_var(x), None);

    // Init: reads the partial initial state, so an unassigned slot is `None`.
    let init = Ctx::init(&partial);
    assert_eq!(init.var_value(x), Some(&Value::Int(20)));
    assert_eq!(init.var_value(y), None);
    assert_eq!(init.full_unprimed_var(x), None);

    // Shifted partial current state: assigned slots read, missing ones stay
    // missing (they must not fall back to `s1`).
    let origin = StateOrigin { s0: StateRef::Partial(&partial), level: 3, shifted: true };
    let shifted = Ctx::action_origin(origin, &next);
    assert_eq!(shifted.var_value(x), Some(&Value::Int(20)));
    assert_eq!(shifted.var_value(y), None);
    assert_eq!(shifted.full_unprimed_var(x), None);
}

#[test]
fn ctx_memo_and_level_predicates() {
    let s0 = [Value::Int(0)];
    let next = [Some(Value::Int(1))];
    let state = Ctx::state(&s0, 4);
    let action = Ctx::action(&s0, &next, 4);
    assert!(Ctx::NONE.can_memo_unprimed_env());
    assert!(Ctx::NONE.can_read_fixed_let());
    assert!(state.can_memo_unprimed_env());
    assert!(state.can_read_fixed_let());
    assert!(action.can_memo_unprimed_env());
    assert!(action.can_read_fixed_let());
    assert!(!action.primed().can_memo_unprimed_env(), "a primed context does not reuse outer environment memos");
    assert!(!action.primed().can_read_fixed_let(), "a primed context does not reuse unprimed fixed LET values");
    let origin = StateOrigin { s0: StateRef::Partial(&next), level: 4, shifted: true };
    let shifted = Ctx::action_origin(origin, &next);
    assert!(!shifted.can_memo_unprimed_env(), "a shifted context does not reuse outer environment memos");
    assert!(!shifted.can_read_fixed_let(), "a shifted context does not reuse unshifted fixed LET values");

    let init = Ctx::init(&next);
    let init_framed = Ctx::init_in_frame(&next, 42);
    assert!(!init.can_memo_unprimed_env(), "partial Init must not reuse unkeyed LetFrame caches");
    assert!(!init_framed.can_memo_unprimed_env(), "framed Init must not reuse unkeyed LetFrame caches");
    assert!(init.can_read_fixed_let(), "unshifted Init preserves fixed compiler-owned LetCell::Owned bindings");
    assert!(init_framed.can_read_fixed_let());

    assert_eq!(init.tlc_level(), 0);
    assert_eq!(action.tlc_level(), 4);
    assert_eq!(action.primed().tlc_level(), 5);
}

#[test]
fn snap_round_trips_the_context_valuation() {
    let partial = [Some(Value::Int(7)), None];
    let next = [Some(Value::Int(8))];
    let cache = DefCache::default();
    let cache = Box::leak(Box::new(cache));

    // A shifted action context over a partial current state, primed and
    // under KeepLazy, with a definition memo.
    let origin = StateOrigin { s0: StateRef::Partial(&partial), level: 2, shifted: true };
    let cx = Ctx::action_origin(origin, &next).primed().lazy(true).with_cache(cache);
    let snap = Snap::of(&cx);
    let back = snap.ctx();
    let Some(StateRef::Partial(s0)) = back.s0() else { panic!("partial current state") };
    assert_eq!(s0[0].as_ref(), Some(&Value::Int(7)));
    assert!(s0[1].is_none());
    assert_eq!(back.var_value(VarId(0)), Some(&Value::Int(8)), "primed reads use the next state");
    assert!(back.is_primed());
    assert!(!back.is_init());
    assert!(back.keep_lazy());
    assert!(!back.can_memo_unprimed_env(), "shifted survives the snapshot");
    assert!(!back.can_read_fixed_let(), "primed/shifted survives the snapshot");
    assert_eq!(back.tlc_level(), 3);
    assert_eq!(back.state_frame_id(), cx.state_frame_id(), "the frame identity survives");
    assert!(back.state_memo().is_none(), "the snapshot clears the definition cache");

    // An Init context round-trips as Init and traces its partial state.
    let init_snap = Snap::of(&Ctx::init(&partial));
    let init = init_snap.ctx();
    assert!(init.is_init());
    assert!(!init.is_primed());
    assert!(!init.can_memo_unprimed_env(), "Init policy survives the snapshot");
    assert!(init.can_read_fixed_let());
    assert_eq!(init.tlc_level(), 0);
    assert_eq!(init.trace_state().and_then(|s| s.get(0)), Some(&Value::Int(7)));
    assert_eq!(init.trace_state().and_then(|s| s.get(1)), None);
}

#[test]
fn partial_state_diagnostics_do_not_depend_on_the_context_shape() {
    let dir = tlx_testkit::TempDir::new("partial_diag");
    let path = dir.write("PartialDiag.tla", "---- MODULE PartialDiag ----\nVARIABLE x, y\n====\n");
    let prog = tlx_sema::Program::load(&path, &[]).unwrap();
    let ip = Interp::new(prog, Default::default()).unwrap();
    let (x, y) = (VarId(0), VarId(1));
    let x_assigned = [Some(Value::Int(1)), None];
    let y_assigned = [None, Some(Value::Int(2))];
    let next = [Some(Value::Int(1)), Some(Value::Int(2))];
    let shifted_origin = StateOrigin { s0: StateRef::Partial(&x_assigned), level: 0, shifted: true };
    let shifted = Ctx::action_origin(shifted_origin, &next);

    let read = |cx: &Ctx, v: VarId| ip.read_var(v, cx, Span::default()).unwrap_err().to_string();
    let undefined = |name: &str| format!("In evaluation, the identifier {name} is either undefined or not an operator.");
    let primed_undefined = |name: &str| format!("In evaluation, the identifier {name}' is either undefined or not an operator.");
    // Both partial Init states report the variable that has no value, whichever
    // slot of the target state it is.
    assert_eq!(read(&Ctx::init(&x_assigned), y), undefined("y"));
    assert_eq!(read(&Ctx::init(&y_assigned), x), undefined("x"));
    // A shifted partial current state reports the same way.
    assert_eq!(read(&shifted, y), undefined("y"));
    // Under a prime (partial next state) the name is primed.
    assert_eq!(read(&Ctx::action(&[Value::Int(1), Value::Int(2)], &x_assigned, 0).primed(), y), primed_undefined("y"));

    let trace = Expr::new(ExprKind::Builtin { op: tlx_sema::builtins::Builtin::Trace, args: vec![] }, Span::default());
    let traced = |cx: &Ctx| ip.eval(&trace, &Env::default(), cx).unwrap_err().to_string();
    let missing =
        |name: &str| format!("In evaluating TLCExt!Trace, the state is not completely specified yet (variable {name} undefined).");
    assert_eq!(traced(&Ctx::init(&x_assigned)), missing("y"));
    assert_eq!(traced(&Ctx::init(&y_assigned)), missing("x"));
    assert_eq!(traced(&shifted), missing("y"));
}

#[test]
fn keep_lazy_operator_args_defer_forcing_and_share_forwarded_thunks() {
    let dir = tlx_testkit::TempDir::new("keep_lazy_op_args");
    let path = dir.write(
        "KeepLazyOpArgs.tla",
        "---- MODULE KeepLazyOpArgs ----\n\
         EXTENDS Integers, Sequences\n\
         Variant(tag, val) == [k \\in {tag} |-> val]\n\
         VariantGetUnsafe(tag, v) == v[tag]\n\
         VariantGetOrElse(tag, v, default) == IF tag \\in DOMAIN v THEN v[tag] ELSE default\n\
         V == VariantGetOrElse(\"A\", Variant(\"B\", CASE FALSE -> <<1>>), <<1, 2, 3>>)\n\
         Mk(i, v) == [t \\in {i} |-> v]\n\
         Id(z) == z\n\
         MkShared(s) == [t \\in {Id(s)} |-> Len(s)]\n\
         MkUnused(a, s) == [t \\in {a} |-> Len(s)]\n\
         OuterShared(s) == MkShared(s)[<<1, 2, 3>>]\n\
         ApplyHO(Op(_, _), i, v) == Op(i, v)\n\
         Row7 == VariantGetUnsafe(\"A\", Variant(\"A\", V))\n\
         Row8 == Mk(1, V)[1]\n\
         Row8Lam == ApplyHO(LAMBDA i, v : [t \\in {i} |-> v], 1, V)[1]\n\
         Shared == MkShared(V)[<<1, 2, 3>>]\n\
         OuterSharedCall == OuterShared(V)\n\
         Unused == MkUnused(1, V)[1]\n\
         MemoCheckNonTrivial == Mk(1, V)\n\
         MemoCheckAtomic == Mk(1, 2)\n\
         PartialF == [k \\in {1, 2} |-> CASE k = 1 -> 10]\n\
         UsePartial(f) == << f[1], Mk(1, f)[1] >>\n\
         PartialLeakCheck == UsePartial(PartialF)\n\
         Get(g) == [u \\in {g[1]} |-> 0]\n\
         Outer(s, f) == << f[1], Get([t \\in {1} |-> s])[<<1, 2, 3>>], Len(s) >>\n\
         DetachSharedProbe == Outer(V, PartialF)\n\
         DetachSharedControl == Outer(V, <<10>>)\n\
         OuterNested(f) ==\n\
             LET Inner(s) == << f[1], Get([t \\in {1} |-> s])[<<1, 2, 3>>], Len(s) >>\n\
             IN Inner(IF f[1] = 6 THEN V ELSE <<>>)\n\
         DetachNestedProbe == OuterNested([k \\in Int |-> k + 5])\n\
         DetachNestedControl == OuterNested([k \\in {1} |-> 6])\n\
         ====\n",
    );
    for paranoid in [false, true] {
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let lookup = |prog: &mut tlx_sema::Program, name: &str| -> (DefId, Expr) {
            let Some(RootSymbol::Def(d)) = prog.lookup_root(name) else { panic!("missing {name}") };
            let DefKind::Op(body) = &prog.defs[d.idx()].kind else { panic!("expected Op {name}") };
            (d, body.clone())
        };
        let (mk_d, _) = lookup(&mut prog, "Mk");
        let (_, row7) = lookup(&mut prog, "Row7");
        let (_, row8) = lookup(&mut prog, "Row8");
        let (_, row8_lam) = lookup(&mut prog, "Row8Lam");
        let (_, shared) = lookup(&mut prog, "Shared");
        let (_, outer_shared) = lookup(&mut prog, "OuterSharedCall");
        let (_, unused) = lookup(&mut prog, "Unused");
        let (_, memo_nontrivial) = lookup(&mut prog, "MemoCheckNonTrivial");
        let (_, memo_atomic) = lookup(&mut prog, "MemoCheckAtomic");
        let (_, partial_leak) = lookup(&mut prog, "PartialLeakCheck");
        let (_, detach_probe) = lookup(&mut prog, "DetachSharedProbe");
        let (_, detach_control) = lookup(&mut prog, "DetachSharedControl");
        let (_, nested_probe) = lookup(&mut prog, "DetachNestedProbe");
        let (_, nested_control) = lookup(&mut prog, "DetachNestedControl");

        let mut ip = Interp::new(prog, Default::default()).unwrap();
        Arc::get_mut(&mut ip).expect("unique Interp").paranoid = paranoid;
        let weak_ip = Arc::downgrade(&ip);
        let env = Env::default();

        // Operator memo gate under KeepLazy = true rejects non-trivial arguments
        // (`V`) while still permitting atomic/resolved arguments (`1, 2`).
        let ExprKind::Apply { args: nt_args, .. } = &*memo_nontrivial.kind else { panic!("apply") };
        let ExprKind::Apply { args: at_args, .. } = &*memo_atomic.kind else { panic!("apply") };
        assert!(!ip.memo_args_safe(mk_d, nt_args, &env, &Ctx::NONE.lazy(true)));
        assert!(ip.memo_args_safe(mk_d, at_args, &env, &Ctx::NONE.lazy(true)));

        // Rows 7, 8, LAMBDA wrapper, unused-in-domain, and forwarded partial
        // LazyFcn must all fail strictly on evaluation.
        assert!(ip.eval(&row7, &env, &Ctx::NONE).is_err(), "paranoid={paranoid}: Row7 must fail");
        assert!(ip.eval(&row8, &env, &Ctx::NONE).is_err(), "paranoid={paranoid}: Row8 must fail");
        assert!(ip.eval(&row8_lam, &env, &Ctx::NONE).is_err(), "paranoid={paranoid}: Row8Lam must fail");
        assert!(ip.eval(&unused, &env, &Ctx::NONE).is_err(), "paranoid={paranoid}: Unused must fail");
        assert!(ip.eval(&partial_leak, &env, &Ctx::NONE).is_err(), "paranoid={paranoid}: PartialLeakCheck must fail");

        // Shared domain-and-body parameter forwarding reuses concrete slot 1 -> 0.
        assert_eq!(ip.eval(&shared, &env, &Ctx::NONE).unwrap(), Value::Int(3), "paranoid={paranoid}: Shared");
        assert_eq!(ip.eval(&outer_shared, &env, &Ctx::NONE).unwrap(), Value::Int(3), "paranoid={paranoid}: OuterShared");

        // Detaching/reattaching an enclosing lazy argument must preserve shared
        // ThunkMemo identity for both sibling thunks (`DetachSharedProbe`) and
        // thunks whose own captured env holds a lazy callable (`DetachNestedProbe`),
        // without retaining `Arc<Interp>` on teardown.
        let expected_detach = Value::tuple(vec![Value::Int(10), Value::Int(0), Value::Int(3)]);
        assert_eq!(ip.eval(&detach_control, &env, &Ctx::NONE).unwrap(), expected_detach, "paranoid={paranoid}: DetachSharedControl");
        assert_eq!(ip.eval(&detach_probe, &env, &Ctx::NONE).unwrap(), expected_detach, "paranoid={paranoid}: DetachSharedProbe");
        let expected_nested = Value::tuple(vec![Value::Int(6), Value::Int(0), Value::Int(3)]);
        assert_eq!(ip.eval(&nested_control, &env, &Ctx::NONE).unwrap(), expected_nested, "paranoid={paranoid}: DetachNestedControl");
        assert_eq!(ip.eval(&nested_probe, &env, &Ctx::NONE).unwrap(), expected_nested, "paranoid={paranoid}: DetachNestedProbe");

        drop(ip);
        assert_eq!(weak_ip.strong_count(), 0, "paranoid={paranoid}: shared ThunkMemo must not retain Arc<Interp>");
    }
}

#[test]
fn let_cell_get_in_enforces_context_and_frame_identity() {
    use crate::env::{LetCell, LetFrameBlock, LetScope};

    let s0 = [Value::Int(10)];
    let partial = [Some(Value::Int(20))];
    let state_cx = Ctx::state(&s0, 0);
    let action_cx = Ctx::action(&s0, &partial, 0);
    let primed_cx = action_cx.primed();
    let shifted_cx = Ctx::action_origin(StateOrigin { s0: StateRef::Partial(&partial), level: 0, shifted: true }, &partial);
    let init_a = Ctx::init(&partial);
    let init_b = Ctx::init(&partial);
    assert_ne!(init_a.state_frame_id(), init_b.state_frame_id());

    let owned = LetCell::with_value(Value::Int(99));
    assert!(owned.get_in(&Ctx::NONE).is_some());
    assert!(owned.get_in(&state_cx).is_some());
    assert!(owned.get_in(&action_cx).is_some());
    assert!(owned.get_in(&init_a).is_some(), "unshifted Init keeps LetCell::Owned");
    assert!(owned.get_in(&primed_cx).is_none(), "primed bypasses LetCell::Owned");
    assert!(owned.get_in(&shifted_cx).is_none(), "shifted bypasses LetCell::Owned");

    let unprimed_block = Arc::new(LetFrameBlock::new(LetScope::UnprimedEnv, 1));
    let unprimed_cell = LetCell::Frame(Arc::downgrade(&unprimed_block), 0);
    assert!(unprimed_cell.get_in(&Ctx::NONE).is_some());
    assert!(unprimed_cell.get_in(&state_cx).is_some());
    assert!(unprimed_cell.get_in(&action_cx).is_some());
    assert!(unprimed_cell.get_in(&init_a).is_none(), "Init rejects UnprimedEnv LetCell::Frame");
    assert!(unprimed_cell.get_in(&primed_cx).is_none());
    assert!(unprimed_cell.get_in(&shifted_cx).is_none());
    drop(unprimed_block);
    assert!(unprimed_cell.get_in(&state_cx).is_none(), "dropped LetFrame invalidates weak Frame cell");

    let init_block = Arc::new(LetFrameBlock::single_strict(LetScope::ExactFrame(init_a.state_frame_id()), Value::Int(7)));
    let init_cell = LetCell::Frame(Arc::downgrade(&init_block), 0);
    assert!(init_cell.get_in(&init_a).is_some(), "ExactFrame matches its own Init frame");
    assert!(init_cell.get_in(&init_a.lazy(true)).is_some(), "ExactFrame preserves KeepLazy within its frame");
    assert!(init_cell.get_in(&init_b).is_none(), "ExactFrame rejects a different Init frame");
    assert!(init_cell.get_in(&state_cx).is_none(), "ExactFrame rejects an unrelated state frame");
    drop(init_block);
    assert!(init_cell.get_in(&init_a).is_none(), "dropped ExactFrame invalidates weak Frame cell");

    let primed_block = Arc::new(LetFrameBlock::single_strict(LetScope::ExactFrame(primed_cx.state_frame_id()), Value::Int(8)));
    let primed_cell = LetCell::Frame(Arc::downgrade(&primed_block), 0);
    assert!(primed_cell.get_in(&primed_cx).is_some(), "ExactFrame matches its own primed frame");
    assert!(primed_cell.get_in(&action_cx).is_none(), "ExactFrame rejects unprimed action frame");

    let const_block = Arc::new(LetFrameBlock::single_strict(LetScope::ExactFrame(0), Value::Int(9)));
    let const_cell = LetCell::Frame(Arc::downgrade(&const_block), 0);
    assert!(const_cell.get_in(&Ctx::NONE).is_some(), "ExactFrame(0) matches Ctx::NONE");
    assert!(const_cell.get_in(&init_a).is_none(), "ExactFrame(0) never matches Init");
}

#[test]
fn init_let_isolates_frame_caches_and_preserves_owned_and_recursive_memo() {
    use crate::env::{let_cache_key, LetCell};

    let dir = tlx_testkit::TempDir::new("init_let_cache");
    let path = dir.write(
        "InitLetCache.tla",
        "---- MODULE InitLetCache ----\n\
         EXTENDS Integers\n\
         VARIABLES x, y\n\
         InitStrict == LET C == x IN /\\ x \\in {0, 1} /\\ y = C\n\
         InitLazy == LET C == [k \\in {1, 2} |-> IF k = 1 THEN x ELSE 1 \\div 0] IN /\\ x \\in {0, 1} /\\ y = C[1]\n\
         InitRec ==\n\
             LET g[n \\in 0..24] == IF n = 0 THEN x ELSE g[n - 1] + g[n - 1]\n\
             IN /\\ x \\in {1, 2} /\\ y = g[24]\n\
         StrictProbe == LET C == x + 10 IN C\n\
         LazyProbe == LET C == [k \\in {1, 2} |-> IF k = 1 THEN x + 10 ELSE 1 \\div 0] IN C[1]\n\
         ====\n",
    );

    let find_let = |prog: &mut tlx_sema::Program, def_name: &str| -> (DefId, DefId) {
        let Some(RootSymbol::Def(root)) = prog.lookup_root(def_name) else { panic!("missing {def_name}") };
        let DefKind::Op(body) = &prog.defs[root.idx()].kind else { panic!("expected Op {def_name}") };
        let ExprKind::Let { defs, .. } = &*body.kind else { panic!("expected Let in {def_name}") };
        (root, defs[0])
    };

    for paranoid in [false, true] {
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let (_, strict_c) = find_let(&mut prog, "StrictProbe");
        let (_, lazy_c) = find_let(&mut prog, "LazyProbe");
        let Some(RootSymbol::Def(init_strict)) = prog.lookup_root("InitStrict") else { panic!() };
        let Some(RootSymbol::Def(init_lazy)) = prog.lookup_root("InitLazy") else { panic!() };
        let Some(RootSymbol::Def(init_rec)) = prog.lookup_root("InitRec") else { panic!() };

        let mut ip = Interp::new(prog, Default::default()).unwrap();
        Arc::get_mut(&mut ip).expect("unique Interp").paranoid = paranoid;
        let weak_ip = Arc::downgrade(&ip);
        assert!(ip.is_let_cacheable(strict_c));
        assert!(ip.is_let_cacheable(lazy_c));

        // An outer Init `LetFrame` opened at `cx_entry` is neither read nor
        // populated at later `Init` frames (`cx0`, `cx1`) after `s1` mutates,
        // in strict (`call_def_cached`) or `KeepLazy` (`call_def_keep_lazy`) mode.
        let s_empty = [None, None];
        let cx_entry = Ctx::init(&s_empty);
        let (frame_env, _frame) = ip.let_env(&[strict_c, lazy_c], &Env::default(), &cx_entry);
        let s_x0 = [Some(Value::Int(0)), None];
        let s_x1 = [Some(Value::Int(1)), None];
        let cx0 = Ctx::init(&s_x0);
        let cx1 = Ctx::init(&s_x1);

        assert_eq!(ip.call_def(strict_c, &frame_env, &cx0, Span::default()).unwrap(), Value::Int(10));
        assert_eq!(ip.call_def(strict_c, &frame_env, &cx1, Span::default()).unwrap(), Value::Int(11));
        let Some(Binding::LetCache(strict_cell)) = frame_env.lookup(let_cache_key(strict_c)) else { panic!() };
        assert!(strict_cell.get().unwrap().get().is_none(), "Init must not publish into an earlier LetFrame strict slot");

        let f0 = ip.call_def(lazy_c, &frame_env, &cx0.lazy(true), Span::default()).unwrap();
        let f1 = ip.call_def(lazy_c, &frame_env, &cx1.lazy(true), Span::default()).unwrap();
        assert_eq!(tlx_value::ops::apply(&f0, &Value::Int(1)).unwrap(), Value::Int(10));
        assert_eq!(tlx_value::ops::apply(&f1, &Value::Int(1)).unwrap(), Value::Int(11));
        let Some(Binding::LetCache(lazy_cell)) = frame_env.lookup(let_cache_key(lazy_c)) else { panic!() };
        assert!(lazy_cell.get().unwrap().get_lazy().is_none(), "Init must not publish into an earlier LetFrame lazy slot");

        // Within the exact same Init `state_frame_id` (`cx0`), a fresh local
        // `LetFrame` DOES populate and share while remaining isolated from `cx1`.
        let (same_env, _same_frame) = ip.let_env(&[strict_c], &Env::default(), &cx0);
        assert_eq!(ip.call_def(strict_c, &same_env, &cx0, Span::default()).unwrap(), Value::Int(10));
        let Some(Binding::LetCache(same_cell)) = same_env.lookup(let_cache_key(strict_c)) else { panic!() };
        assert_eq!(same_cell.get().unwrap().get(), Some(&Value::Int(10)), "same-frame Init LET shares within its valuation");
        assert_eq!(ip.call_def(strict_c, &same_env, &cx1, Span::default()).unwrap(), Value::Int(11));

        // Precomputed `LetCell::Owned` IS honored in unshifted Init (strict & KeepLazy)
        // and bypassed under primed/shifted contexts.
        let owned_env = Env::default().bind(let_cache_key(strict_c), Binding::LetCache(LetCell::with_value(Value::Int(77))));
        assert_eq!(ip.call_def(strict_c, &owned_env, &cx0, Span::default()).unwrap(), Value::Int(77));
        assert_eq!(ip.call_def(strict_c, &owned_env, &cx0.lazy(true), Span::default()).unwrap(), Value::Int(77));
        let act_s0 = [Value::Int(5), Value::Int(0)];
        let act_s1 = [Some(Value::Int(6)), Some(Value::Int(0))];
        assert_eq!(ip.call_def(strict_c, &owned_env, &Ctx::action(&act_s0, &act_s1, 0).primed(), Span::default()).unwrap(), Value::Int(16));

        // Stable `Ctx::state` uses `LetScope::UnprimedEnv` and shares across `LetFrame`.
        let stable_cx = Ctx::state(&act_s0, 0);
        let (stable_env, _stable_frame) = ip.let_env(&[strict_c], &Env::default(), &stable_cx);
        assert_eq!(ip.call_def(strict_c, &stable_env, &stable_cx, Span::default()).unwrap(), Value::Int(15));
        let Some(Binding::LetCache(stable_cell)) = stable_env.lookup(let_cache_key(strict_c)) else { panic!() };
        assert_eq!(stable_cell.get().unwrap().get(), Some(&Value::Int(15)));

        // Full `Enumerator` Init runs for strict, KeepLazy partial function, and
        // O(N) memoized recursive LET function (2^24 scale confirms linear memoization).
        let enum_init = |def: DefId| -> Vec<Vec<Value>> {
            let DefKind::Op(body) = &ip.prog.defs[def.idx()].kind else { panic!() };
            let mut out = Vec::new();
            {
                let mut emit = |s: &[Option<Value>]| {
                    out.push(s.iter().map(|v| v.clone().unwrap()).collect());
                    Ok(true)
                };
                let mut en = crate::enumerate::Enumerator::new(&ip, None, &mut emit);
                en.run(body, &Env::default()).unwrap();
            }
            out
        };
        assert_eq!(
            enum_init(init_strict),
            vec![vec![Value::Int(0), Value::Int(0)], vec![Value::Int(1), Value::Int(1)]],
            "paranoid={paranoid}: InitStrict"
        );
        assert_eq!(
            enum_init(init_lazy),
            vec![vec![Value::Int(0), Value::Int(0)], vec![Value::Int(1), Value::Int(1)]],
            "paranoid={paranoid}: InitLazy"
        );
        assert_eq!(
            enum_init(init_rec),
            vec![vec![Value::Int(1), Value::Int(1 << 24)], vec![Value::Int(2), Value::Int(2 << 24)]],
            "paranoid={paranoid}: InitRec"
        );

        drop(frame_env);
        drop(_frame);
        drop(same_env);
        drop(_same_frame);
        drop(stable_env);
        drop(_stable_frame);
        drop(owned_env);
        drop(f0);
        drop(f1);
        drop(ip);
        assert_eq!(weak_ip.strong_count(), 0, "paranoid={paranoid}: Init LET caches must not retain Arc<Interp>");
    }
}

#[test]
fn init_expression_local_let_stays_linear_under_recursive_operator() {
    let dir = tlx_testkit::TempDir::new("init_let_linear_fold");
    let path = dir.write(
        "InitLetLinearFold.tla",
        "---- MODULE InitLetLinearFold ----\n\
         EXTENDS Naturals\n\
         VARIABLES x, y\n\
         RECURSIVE Stats(_)\n\
         Stats(i) ==\n\
             IF i = 0 THEN [total |-> 0, squares |-> 0]\n\
             ELSE LET prev == Stats(i - 1)\n\
                  IN [total |-> prev.total + x[i], squares |-> prev.squares + x[i] * x[i]]\n\
         Init == x = [j \\in 1..32 |-> j] /\\ y = Stats(32)\n\
         InitBranch == x \\in {[j \\in 1..32 |-> j], [j \\in 1..32 |-> 2 * j]} /\\ y = Stats(32)\n\
         NextPrimed == x' = [j \\in 1..32 |-> j] /\\ y' = Stats(32)'\n\
         ====\n",
    );

    let rec = |total: i64, squares: i64| {
        Value::record(vec![(tlx_value::Sym::new("total"), Value::Int(total)), (tlx_value::Sym::new("squares"), Value::Int(squares))])
    };

    for paranoid in [false, true] {
        let mut prog = tlx_sema::Program::load(&path, &[]).unwrap();
        let Some(RootSymbol::Def(init_def)) = prog.lookup_root("Init") else { panic!() };
        let Some(RootSymbol::Def(branch_def)) = prog.lookup_root("InitBranch") else { panic!() };
        let Some(RootSymbol::Def(primed_def)) = prog.lookup_root("NextPrimed") else { panic!() };

        let mut ip = Interp::new(prog, Default::default()).unwrap();
        Arc::get_mut(&mut ip).expect("unique Interp").paranoid = paranoid;

        let run_init = |def: DefId, fuel: Option<u64>| -> Vec<Value> {
            let DefKind::Op(body) = &ip.prog.defs[def.idx()].kind else { panic!() };
            let mut ys = Vec::new();
            let mut exec = || {
                let mut emit = |s: &[Option<Value>]| {
                    ys.push(s[1].clone().unwrap());
                    Ok(true)
                };
                let mut en = crate::enumerate::Enumerator::new(&ip, None, &mut emit);
                en.run(body, &Env::default())
            };
            match fuel {
                Some(limit) => ip.with_eval_fuel(limit, exec).expect("must stay linear within fuel budget"),
                None => exec().expect("unfueled execution"),
            };
            ys
        };

        let want_one = vec![rec(528, 11440)];
        let want_two = vec![rec(528, 11440), rec(1056, 45760)];

        // Bounded fuel exercises `eval_tree` (`eval.rs:412`): without same-frame
        // LET sharing, `Stats(32)` takes O(2^32) and exhausts any small budget.
        assert_eq!(run_init(init_def, Some(5_000)), want_one, "paranoid={paranoid}: fueled Stats(32)");
        assert_eq!(run_init(init_def, None), want_one, "paranoid={paranoid}: fast-path Stats(32)");
        assert_eq!(run_init(branch_def, Some(10_000)), want_two, "paranoid={paranoid}: branching fueled Stats(32)");

        // Primed expression-local `LET` also shares within its primed `state_frame_id`.
        let DefKind::Op(primed_body) = &ip.prog.defs[primed_def.idx()].kind else { panic!() };
        let s0 = vec![Value::Int(0), Value::Int(0)];
        let mut primed_ys = Vec::new();
        ip.with_eval_fuel(5_000, || {
            let mut emit = |s: &[Option<Value>]| {
                primed_ys.push(s[1].clone().unwrap());
                Ok(true)
            };
            let mut en = crate::enumerate::Enumerator::new(&ip, Some(StateOrigin::full(&s0, 0)), &mut emit);
            en.run(primed_body, &Env::default())
        })
        .expect("primed Stats(32)' must stay linear within fuel budget");
        assert_eq!(primed_ys, want_one, "paranoid={paranoid}: primed Stats(32)'");
    }
}

use super::*;
use crate::builtins::Builtin as B;

fn e(kind: ExprKind) -> Expr {
    Expr::new(kind, Span::default())
}

fn var(id: u32) -> Expr {
    e(ExprKind::Var(VarId(id)))
}

fn local(id: u32) -> Expr {
    e(ExprKind::Local(LocalId(id)))
}

fn num(n: i128) -> Expr {
    e(ExprKind::Num(n))
}

fn quant(bound: u32, body: Expr) -> Expr {
    let bound = Bound { vars: BoundVars::Many(vec![LocalId(bound)]), set: num(1) };
    e(ExprKind::Quant { kind: QuantKind::Forall, bounds: vec![bound], body })
}

#[test]
fn ordinary_unchanged_accepts_variable_frames_only() {
    assert!(ordinary_unchanged(&var(0)));
    assert!(ordinary_unchanged(&e(ExprKind::Tuple(vec![var(0), e(ExprKind::Tuple(vec![var(1)]))]))));
    assert!(!ordinary_unchanged(&num(1)));
    assert!(!ordinary_unchanged(&e(ExprKind::Tuple(vec![var(0), num(1)]))));
    assert!(!ordinary_unchanged(&e(ExprKind::FnApp { func: var(0), args: vec![] })));

    let nested = e(ExprKind::Tuple(vec![var(0), e(ExprKind::Tuple(vec![var(1), var(2)]))]));
    let mut all_vars = Vec::new();
    collect_unchanged_vars(&nested, &mut all_vars);
    assert_eq!(all_vars, vec![VarId(0), VarId(1), VarId(2)]);
    let mut kept = Vec::new();
    assert!(collect_unchanged_excluding(&nested, &mut |v| v == VarId(1), &mut kept).is_some());
    assert_eq!(kept.len(), 2);
    assert!(matches!(&*kept[0].kind, ExprKind::Var(VarId(0))));
    assert!(matches!(&*kept[1].kind, ExprKind::Var(VarId(2))));
    assert!(collect_unchanged_excluding(&e(ExprKind::Tuple(vec![var(0), num(1)])), &mut |_| false, &mut kept).is_none());
    assert_eq!(kept.len(), 2);
}

#[test]
fn mentions_var_follows_children_and_distinguishes_selection() {
    let expr = e(ExprKind::FnApp { func: var(0), args: vec![local(1), num(2)] });
    assert!(mentions_any_var(&expr));
    assert!(!mentions_any_var(&e(ExprKind::Tuple(vec![local(1), num(2)]))));
    assert!(mentions_var(&expr, VarId(0)));
    assert!(!mentions_var(&expr, VarId(1)));
    assert!(mentions_var_where(&expr, &mut |v| v == VarId(0)));
    assert!(mentions_vars(&expr, &[VarId(3), VarId(0)]));
    assert!(!mentions_vars(&expr, &[VarId(2)]));
    assert!(!mentions_local(&expr, LocalId(0)));
    assert!(mentions_local(&expr, LocalId(1)));
    let wrapped = e(ExprKind::Builtin { op: B::TLCEval, args: vec![e(ExprKind::Builtin { op: B::TLCEval, args: vec![var(0)] })] });
    assert!(matches!(&*unwrap_tlc_eval(&wrapped).kind, ExprKind::Var(VarId(0))));
    assert!(!mentions_prime_or_unchanged(&expr));
    assert!(mentions_prime_or_unchanged(&e(ExprKind::Builtin { op: B::Prime, args: vec![var(0)] })));
    assert!(mentions_prime_or_unchanged(&e(ExprKind::Builtin { op: B::Unchanged, args: vec![var(0)] })));

    let unch_pair = e(ExprKind::Builtin { op: B::Unchanged, args: vec![e(ExprKind::Tuple(vec![var(0), var(2)]))] });
    assert!(is_ordinary_unchanged_of(&unch_pair, VarId(0)));
    assert!(is_ordinary_unchanged_of(&unch_pair, VarId(2)));
    assert!(!is_ordinary_unchanged_of(&unch_pair, VarId(1)));
    let unch_computed = e(ExprKind::Builtin { op: B::Unchanged, args: vec![e(ExprKind::Tuple(vec![var(0), num(1)]))] });
    assert!(!is_ordinary_unchanged_of(&unch_computed, VarId(0)));
    assert!(!is_ordinary_unchanged_of(&var(0), VarId(0)));

    let primed_fn = e(ExprKind::Builtin { op: B::Prime, args: vec![e(ExprKind::FnApp { func: var(0), args: vec![var(1)] })] });
    assert!(!mentions_primed_var(&expr, false, VarId(0)));
    assert!(mentions_primed_var(&expr, true, VarId(0)));
    assert!(mentions_primed_var(&primed_fn, false, VarId(0)));
    assert!(mentions_primed_var(&primed_fn, false, VarId(1)));
    assert!(!mentions_primed_var(&primed_fn, false, VarId(2)));
    assert!(mentions_primed_var(&unch_pair, false, VarId(2)));
    assert!(!mentions_primed_var(&unch_pair, false, VarId(1)));
}

#[test]
fn mentions_var_sees_nested_binders() {
    let expr = quant(4, e(ExprKind::Tuple(vec![local(4), e(ExprKind::Builtin { op: B::Prime, args: vec![var(6)] })])));
    assert!(mentions_var(&expr, VarId(6)));
    assert!(!mentions_var(&expr, VarId(5)));
}

#[test]
fn max_local_counts_unused_binder_declarations() {
    assert_eq!(max_local(&num(0)), 0);
    assert_eq!(max_local(&local(7)), 7);
    assert_eq!(max_local(&e(ExprKind::Tuple(vec![local(2), local(5)]))), 5);
    // The binder body does not mention local 9, but a fresh hole above the
    // reported maximum must still not capture it.
    assert_eq!(max_local(&quant(9, num(0))), 9);

    let lambda = e(ExprKind::Lambda { params: vec![LocalId(3)], body: local(1) });
    assert_eq!(max_local(&lambda), 3);

    let choose = e(ExprKind::Choose { vars: BoundVars::Tuple(vec![LocalId(8)]), set: None, body: num(0) });
    assert_eq!(max_local(&choose), 8);
}

#[test]
fn expr_structurally_eq_covers_scalar_container_and_builtin_arms() {
    assert!(expr_structurally_eq(&var(0), &var(0)));
    assert!(!expr_structurally_eq(&var(0), &var(1)));

    let set = e(ExprKind::SetEnum(vec![num(1), e(ExprKind::SetEnum(vec![num(2)]))]));
    assert!(expr_structurally_eq(&set, &set));
    assert!(!expr_structurally_eq(&set, &e(ExprKind::SetEnum(vec![num(1)]))));

    let sum = |a: i128, b: i128| e(ExprKind::Builtin { op: B::Plus, args: vec![num(a), num(b)] });
    assert!(expr_structurally_eq(&sum(1, 2), &sum(1, 2)));
    assert!(!expr_structurally_eq(&sum(1, 2), &sum(2, 1)));
    assert!(!expr_structurally_eq(&sum(1, 2), &e(ExprKind::Builtin { op: B::Minus, args: vec![num(1), num(2)] })));

    let field = |f: &str| e(ExprKind::Field { record: e(ExprKind::Tuple(vec![num(0)])), field: f.into() });
    assert!(expr_structurally_eq(&field("a"), &field("a")));
    assert!(!expr_structurally_eq(&field("a"), &field("b")));

    let app = |arg: Expr| e(ExprKind::FnApp { func: var(0), args: vec![arg] });
    assert!(expr_structurally_eq(&app(num(1)), &app(num(1))));
    assert!(!expr_structurally_eq(&app(num(1)), &app(num(2))));
    assert!(!expr_structurally_eq(&e(ExprKind::Tuple(vec![num(1)])), &e(ExprKind::SetEnum(vec![num(1)]))));
}

#[test]
fn expr_alpha_eq_matches_renamed_fn_binders_and_respects_free_locals() {
    let fn1 = e(ExprKind::FnConstruct {
        bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(1)]), set: var(0) }],
        body: e(ExprKind::FnApp { func: var(1), args: vec![local(1)] }),
    });
    let fn2 = e(ExprKind::FnConstruct {
        bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(9)]), set: var(0) }],
        body: e(ExprKind::FnApp { func: var(1), args: vec![local(9)] }),
    });
    assert!(expr_alpha_eq(&fn1, &fn2));
    assert!(!expr_alpha_eq(&local(1), &local(9)));
    assert!(expr_alpha_eq_with_locals(&local(1), &local(9), &[(LocalId(1), LocalId(9))]));
}

#[test]
fn prime_context_distinguishes_state_dependent_defs_and_raw_fold_params() {
    let prime = |inner: Expr| e(ExprKind::Builtin { op: B::Prime, args: vec![inner] });
    let apply_w = e(ExprKind::Apply { op: OpRef::Def(DefId(0)), args: vec![] });
    let idx = local(1);
    let w_app = e(ExprKind::FnApp { func: apply_w.clone(), args: vec![idx.clone()] });
    let w_prime_app = e(ExprKind::FnApp { func: prime(apply_w.clone()), args: vec![idx.clone()] });
    let param_app = e(ExprKind::FnApp { func: local(2), args: vec![idx.clone()] });
    let param_prime_app = e(ExprKind::FnApp { func: prime(local(2)), args: vec![idx.clone()] });
    let r = local(3);

    // `expr_alpha_eq` must not equate primed and unprimed operator applications.
    assert!(!expr_alpha_eq(&w_app, &w_prime_app));
    assert!(expr_alpha_eq(&w_prime_app, &w_prime_app));
    assert!(!expr_alpha_eq(&e(ExprKind::At), &prime(e(ExprKind::At))));

    // `classify_extrema_ite` must reject mismatched primes on both defs (`Weights'[x]`)
    // and operator parameters (`f'[x]`), while accepting identically primed operands.
    let ge_w = e(ExprKind::Builtin { op: B::Ge, args: vec![w_app.clone(), r.clone()] });
    assert!(classify_extrema_ite(&ge_w, &w_prime_app, &r).is_none());
    let ge_wp = e(ExprKind::Builtin { op: B::Ge, args: vec![w_prime_app.clone(), r.clone()] });
    assert_eq!(classify_extrema_ite(&ge_wp, &w_prime_app, &r).map(|(k, _, _)| k), Some(ExtremaKind::Max));

    let ge_p = e(ExprKind::Builtin { op: B::Ge, args: vec![param_app.clone(), r.clone()] });
    assert!(classify_extrema_ite(&ge_p, &param_prime_app, &r).is_none());
    let ge_pp = e(ExprKind::Builtin { op: B::Ge, args: vec![param_prime_app.clone(), r.clone()] });
    assert_eq!(classify_extrema_ite(&ge_pp, &param_prime_app, &r).map(|(k, _, _)| k), Some(ExtremaKind::Max));
}

#[test]
fn def_is_recursive_detects_direct_mutual_fn_bound_and_let_cycles() {
    let tla = r#"---- MODULE RecCheck ----
EXTENDS Naturals
VARIABLE x
Leaf == 1
RECURSIVE Direct(_)
Direct(n) == IF n = 0 THEN 0 ELSE Direct(n - 1)
RECURSIVE MutA(_), MutB(_)
MutA(n) == IF n = 0 THEN 0 ELSE MutB(n - 1)
MutB(n) == MutA(n)
RECURSIVE ViaLet(_)
ViaLet(n) == LET Helper == ViaLet(0) IN IF n = 0 THEN 0 ELSE Helper
FnBound[a \in {Leaf}] == a
RecFn[a \in {0}] == RecFn[0]
Init == x = Leaf
Next == x' = x
====
"#;
    let dir = tlx_testkit::TempDir::with_spec("rec-check", tla, "INIT Init\nNEXT Next\n");
    let mut p = Program::load(&dir.join("RecCheck.tla"), &[]).unwrap();
    p.resolve_all_root();
    let def_id = |name: &str| {
        let Some(RootSymbol::Def(id)) = p.lookup_resolved_root(name) else { panic!("missing {name}") };
        id
    };
    assert!(!def_is_recursive(&p, def_id("Leaf")));
    assert!(!def_is_recursive(&p, def_id("FnBound")));
    assert!(def_is_recursive(&p, def_id("Direct")));
    assert!(def_is_recursive(&p, def_id("MutA")));
    assert!(def_is_recursive(&p, def_id("MutB")));
    assert!(def_is_recursive(&p, def_id("ViaLet")));
    assert!(def_is_recursive(&p, def_id("RecFn")));
}

#[test]
fn local_walkers_cover_op_ref_params_and_all_binder_scopes() {
    let op_arg = e(ExprKind::OpArg(OpRef::Param(LocalId(11))));
    let op_apply = e(ExprKind::Apply { op: OpRef::Param(LocalId(12)), args: vec![local(13)] });

    assert!(mentions_local(&op_arg, LocalId(11)));
    assert!(!mentions_local(&op_arg, LocalId(12)));
    assert!(mentions_any_local(&op_arg));
    assert_eq!(max_local(&op_arg), 11);
    assert!(mentions_free_local(&op_arg, Some(LocalId(11))));
    assert!(mentions_free_local(&op_arg, None));

    assert!(mentions_local(&op_apply, LocalId(12)));
    assert!(mentions_local(&op_apply, LocalId(13)));
    assert!(!mentions_local(&op_apply, LocalId(11)));
    assert!(mentions_any_local(&op_apply));
    assert_eq!(max_local(&op_apply), 13);
    assert!(mentions_free_local(&op_apply, Some(LocalId(12))));
    assert!(mentions_free_local(&op_apply, Some(LocalId(13))));

    // Lambda shadows its operator parameter in both OpArg and Apply positions.
    let lam_op_arg = e(ExprKind::Lambda { params: vec![LocalId(11)], body: op_arg.clone() });
    assert!(mentions_local(&lam_op_arg, LocalId(11)));
    assert!(!mentions_free_local(&lam_op_arg, Some(LocalId(11))));
    assert!(!mentions_free_local(&lam_op_arg, None));
    assert_eq!(max_local(&lam_op_arg), 11);

    let lam_apply = e(ExprKind::Lambda { params: vec![LocalId(12)], body: op_apply.clone() });
    assert!(!mentions_free_local(&lam_apply, Some(LocalId(12))));
    assert!(mentions_free_local(&lam_apply, Some(LocalId(13))));
    assert!(mentions_free_local(&lam_apply, None));

    // QuantUnbounded and TemporalQuant shadow their bound locals and contribute to max_local.
    let qu_bound = e(ExprKind::QuantUnbounded { kind: QuantKind::Forall, vars: vec![LocalId(21)], body: local(21) });
    assert!(!mentions_free_local(&qu_bound, Some(LocalId(21))));
    assert!(!mentions_free_local(&qu_bound, None));
    assert_eq!(max_local(&qu_bound), 21);

    let qu_free = e(ExprKind::QuantUnbounded { kind: QuantKind::Exists, vars: vec![LocalId(22)], body: local(21) });
    assert!(mentions_free_local(&qu_free, Some(LocalId(21))));
    assert!(!mentions_free_local(&qu_free, Some(LocalId(22))));
    assert_eq!(max_local(&qu_free), 22);

    let tq_bound = e(ExprKind::TemporalQuant { kind: QuantKind::Exists, vars: vec![LocalId(31)], body: op_arg.clone() });
    assert!(mentions_free_local(&tq_bound, Some(LocalId(11))));
    assert!(!mentions_free_local(&tq_bound, Some(LocalId(31))));
    assert_eq!(max_local(&tq_bound), 31);

    let tq_shadowed = e(ExprKind::TemporalQuant { kind: QuantKind::Forall, vars: vec![LocalId(11)], body: op_arg.clone() });
    assert!(!mentions_free_local(&tq_shadowed, Some(LocalId(11))));
    assert!(!mentions_free_local(&tq_shadowed, None));

    // Sequential bounds in Quant / SetMap / FnConstruct: first bound's set is outside its own scope,
    // while the second bound's set sees the first bound's local.
    let seq_quant = e(ExprKind::Quant {
        kind: QuantKind::Forall,
        bounds: vec![
            Bound { vars: BoundVars::Many(vec![LocalId(40)]), set: local(40) },
            Bound { vars: BoundVars::Many(vec![LocalId(41)]), set: local(40) },
        ],
        body: e(ExprKind::Tuple(vec![local(40), local(41)])),
    });
    assert!(mentions_free_local(&seq_quant, Some(LocalId(40))));
    assert!(!mentions_free_local(&seq_quant, Some(LocalId(41))));
    assert_eq!(max_local(&seq_quant), 41);

    let seq_closed = e(ExprKind::Quant {
        kind: QuantKind::Forall,
        bounds: vec![
            Bound { vars: BoundVars::Many(vec![LocalId(40)]), set: num(1) },
            Bound { vars: BoundVars::Many(vec![LocalId(41)]), set: local(40) },
        ],
        body: e(ExprKind::Tuple(vec![local(40), local(41)])),
    });
    assert!(!mentions_free_local(&seq_closed, Some(LocalId(40))));
    assert!(!mentions_free_local(&seq_closed, None));

    // Branch::max_local scans bound declarations, bound sets, and terms uniformly.
    let branch =
        super::super::Branch { bounds: vec![Bound { vars: BoundVars::Many(vec![LocalId(50)]), set: op_arg }], terms: vec![op_apply] };
    assert_eq!(branch.max_local(), 50);

    // flatten_conjuncts flattens arbitrarily nested And trees left-to-right.
    let nested_and = e(ExprKind::And(vec![
        e(ExprKind::And(vec![num(1), num(2)])),
        num(3),
        e(ExprKind::And(vec![num(4), e(ExprKind::And(vec![num(5)]))])),
    ]));
    let mut flat = Vec::new();
    flatten_conjuncts(&nested_and, &mut flat);
    let vals: Vec<i128> = flat
        .iter()
        .map(|x| match &*x.kind {
            ExprKind::Num(n) => *n,
            other => panic!("expected Num, got {other:?}"),
        })
        .collect();
    assert_eq!(vals, vec![1, 2, 3, 4, 5]);
}

#[test]
fn expr_alpha_eq_with_bindings_handles_nested_choose_sentinel_locals_and_budget() {
    let sentinel = LocalId(u32::MAX - 1);
    let mk_choose = |v: LocalId, set: Expr, body: Expr| e(ExprKind::Choose { vars: BoundVars::Many(vec![v]), set: Some(set), body });

    // Nested Choose with distinct binder IDs (including `u32::MAX - 1`) must compare
    // alpha-equivalent without sentinel collision.
    let a = mk_choose(
        LocalId(1),
        var(0),
        mk_choose(LocalId(2), local(1), e(ExprKind::Tuple(vec![local(1), local(2), e(ExprKind::Local(sentinel))]))),
    );
    let b = mk_choose(
        LocalId(10),
        var(0),
        mk_choose(LocalId(20), local(10), e(ExprKind::Tuple(vec![local(10), local(20), e(ExprKind::Local(sentinel))]))),
    );
    assert!(expr_alpha_eq_with_bindings(&a, &b, &[], None));

    // Confusing a free `LocalId(u32::MAX - 1)` with a Choose-bound variable MUST fail.
    let collision_a = mk_choose(LocalId(1), var(0), e(ExprKind::Local(sentinel)));
    let collision_b = mk_choose(LocalId(2), var(0), local(2));
    assert!(!expr_alpha_eq_with_bindings(&collision_a, &collision_b, &[], None));

    // Binding `LocalId(u32::MAX - 1)` itself in an outer Choose with an inner Choose also works.
    let bound_sentinel_a = mk_choose(sentinel, var(0), mk_choose(LocalId(2), e(ExprKind::Local(sentinel)), local(2)));
    let bound_sentinel_b = mk_choose(LocalId(7), var(0), mk_choose(LocalId(8), local(7), local(8)));
    assert!(expr_alpha_eq_with_bindings(&bound_sentinel_a, &bound_sentinel_b, &[], None));

    // Fold annotations distinguish fold-marked Choose nodes from plain Choose nodes and
    // check superset alpha-equivalence.
    let plain = mk_choose(LocalId(1), var(0), local(1));
    let folded = mk_choose(LocalId(2), var(0), local(2));
    let mut fold_vars: HashMap<LocalId, Option<Expr>> = HashMap::new();
    fold_vars.insert(LocalId(2), Some(var(1)));
    assert!(!expr_alpha_eq_with_bindings(&plain, &folded, &[], Some(&fold_vars)));
    fold_vars.insert(LocalId(1), Some(var(1)));
    assert!(expr_alpha_eq_with_bindings(&plain, &folded, &[], Some(&fold_vars)));
    fold_vars.insert(LocalId(1), Some(var(2)));
    assert!(!expr_alpha_eq_with_bindings(&plain, &folded, &[], Some(&fold_vars)));

    // Exhausted step budget fails closed (`false`).
    assert!(!expr_alpha_eq_with_bindings_budget(&a, &b, &[], None, 2));
    assert!(expr_alpha_eq_with_bindings_budget(&a, &b, &[], None, 64));
}

#[test]
fn bounded_subst_helpers_enforce_depth_limit_and_nested_except_at_scoping() {
    // Deep tree (> 256 levels) fails closed in both `try_subst_local` and `try_subst_at_bounded`.
    let mut deep_local = local(1);
    let mut deep_at = e(ExprKind::At);
    for _ in 0..(MAX_SUBST_DEPTH + 4) {
        deep_local = e(ExprKind::Tuple(vec![deep_local]));
        deep_at = e(ExprKind::Tuple(vec![deep_at]));
    }
    assert!(try_subst_local(&deep_local, LocalId(1), &num(9)).is_none());
    assert!(try_subst_at_bounded(&deep_at, &num(9), MAX_SUBST_DEPTH).is_none());

    // Shallow substitution preserves binder shadowing and `e.labeled`.
    let mut labeled_loc = local(1);
    labeled_loc.labeled = true;
    let shadowed_tree = e(ExprKind::Tuple(vec![labeled_loc, e(ExprKind::Lambda { params: vec![LocalId(1)], body: local(1) })]));
    let rewritten = try_subst_local(&shadowed_tree, LocalId(1), &num(42)).expect("within depth bound");
    let ExprKind::Tuple(items) = &*rewritten.kind else { panic!("expected Tuple") };
    assert!(matches!(&*items[0].kind, ExprKind::Num(42)));
    assert!(items[0].labeled, "outer labeled flag must be preserved");
    let ExprKind::Lambda { body, .. } = &*items[1].kind else { panic!("expected Lambda") };
    assert!(matches!(&*body.kind, ExprKind::Local(LocalId(1))), "shadowed local must stay untouched");

    // Nested `EXCEPT`: outer `@` in `base` and `ExceptKey::Index` is rewritten,
    // while inner update RHS `@` stays bound to the inner `EXCEPT`.
    let nested_except = e(ExprKind::Tuple(vec![
        e(ExprKind::At),
        e(ExprKind::Except {
            base: e(ExprKind::At),
            updates: vec![(
                vec![ExceptKey::Field("f".into()), ExceptKey::Index(vec![e(ExprKind::At)])],
                e(ExprKind::Builtin { op: B::Plus, args: vec![e(ExprKind::At), num(1)] }),
            )],
        }),
    ]));
    let repl = var(7);
    let subst_at = try_subst_at_bounded(&nested_except, &repl, MAX_SUBST_DEPTH).expect("within depth bound");
    let ExprKind::Tuple(parts) = &*subst_at.kind else { panic!("expected Tuple") };
    assert!(matches!(&*parts[0].kind, ExprKind::Var(VarId(7))));
    let ExprKind::Except { base, updates } = &*parts[1].kind else { panic!("expected Except") };
    assert!(matches!(&*base.kind, ExprKind::Var(VarId(7))), "nested Except.base must rewrite outer @");
    let (path, rhs) = &updates[0];
    assert!(matches!(&path[0], ExceptKey::Field(f) if f.as_ref() == "f"));
    let ExceptKey::Index(idx_args) = &path[1] else { panic!("expected ExceptKey::Index") };
    assert!(matches!(&*idx_args[0].kind, ExprKind::Var(VarId(7))), "nested ExceptKey::Index must rewrite outer @");
    let ExprKind::Builtin { op: B::Plus, args } = &*rhs.kind else { panic!("expected Plus") };
    assert!(matches!(&*args[0].kind, ExprKind::At), "nested Except RHS must preserve inner @");
}

#[test]
fn expr_alpha_eq_covers_bignum_fairness_instvar_and_let() {
    let big_a = e(ExprKind::BigNum("123456789012345678901234567890".into()));
    let big_b = e(ExprKind::BigNum("987654321098765432109876543210".into()));
    assert!(expr_alpha_eq(&big_a, &big_a));
    assert!(!expr_alpha_eq(&big_a, &big_b));
    assert!(expr_structurally_eq(&big_a, &big_a));
    assert!(!expr_structurally_eq(&big_a, &big_b));
    let dec = e(ExprKind::Decimal("3.14".into()));
    assert!(expr_structurally_eq(&dec, &dec));
    assert!(!expr_structurally_eq(&dec, &e(ExprKind::Decimal("2.71".into()))));

    let wf = e(ExprKind::Fairness { kind: FairnessKind::Weak, sub: var(0), action: var(1), enabled: None });
    let sf = e(ExprKind::Fairness { kind: FairnessKind::Strong, sub: var(0), action: var(1), enabled: None });
    assert!(expr_alpha_eq(&wf, &wf));
    assert!(!expr_alpha_eq(&wf, &sf));

    let iv0 = e(ExprKind::InstVar { slot: 0, subst: var(0) });
    let iv1 = e(ExprKind::InstVar { slot: 1, subst: var(0) });
    assert!(expr_alpha_eq(&iv0, &iv0));
    assert!(!expr_alpha_eq(&iv0, &iv1));

    let let_a = e(ExprKind::Let { defs: vec![DefId(3)], body: var(0) });
    let let_b = e(ExprKind::Let { defs: vec![DefId(4)], body: var(0) });
    assert!(expr_alpha_eq(&let_a, &let_a));
    assert!(!expr_alpha_eq(&let_a, &let_b));
    // Non-identity outer binder renaming fails closed on `Let` because `DefId` bodies may capture outer locals.
    assert!(!expr_alpha_eq_with_bindings(&let_a, &let_a, &[(LocalId(1), LocalId(2))], None));
}

fn field(rec: Expr, name: &str) -> Expr {
    e(ExprKind::Field { record: rec, field: name.into() })
}

fn index(func: Expr, args: Vec<Expr>) -> Expr {
    e(ExprKind::FnApp { func, args })
}

fn prime(inner: Expr) -> Expr {
    e(ExprKind::Builtin { op: B::Prime, args: vec![inner] })
}

fn tlc_eval(inner: Expr) -> Expr {
    e(ExprKind::Builtin { op: B::TLCEval, args: vec![inner] })
}

fn str_lit(s: &str) -> Expr {
    e(ExprKind::Str(s.into()))
}

#[test]
fn peel_projection_spine_orders_scalar_field_map_record_and_multi_index_paths() {
    let scalar = var(0);
    let p_scalar = peel_projection_spine(&scalar, ProjectionPolicy::TLCEVAL_UNPRIMED).expect("scalar");
    assert_eq!(p_scalar.root, VarId(0));
    assert!(!p_scalar.root_primed);
    assert!(p_scalar.steps.is_empty());

    let fld = field(var(1), "mode");
    let p_fld = peel_projection_spine(&fld, ProjectionPolicy::strict_unprimed(4)).expect("field");
    assert_eq!(p_fld.root, VarId(1));
    assert!(!p_fld.root_primed);
    assert_eq!(p_fld.steps.len(), 1);
    assert!(matches!(p_fld.steps[0], ProjStep::Field(f) if f.as_ref() == "mode"));
    assert_eq!(p_fld.steps[0].field_or_str_key().map(|s| s.as_ref()), Some("mode"));

    // String-key spelling `v["mode"]` stays `ProjStep::Index`, while `field_or_str_key` extracts it
    // strictly (rejecting `TLCEval`-wrapped string keys, multi-arg subscripts, and non-string keys).
    let str_idx = index(var(1), vec![str_lit("mode")]);
    let p_str = peel_projection_spine(&str_idx, ProjectionPolicy::strict_unprimed(4)).expect("str index");
    assert_eq!(p_str.root, VarId(1));
    assert!(matches!(p_str.steps.as_slice(), [ProjStep::Index([a])] if matches!(&*a.kind, ExprKind::Str(s) if s.as_ref() == "mode")));
    assert_eq!(p_str.steps[0].field_or_str_key().map(|s| s.as_ref()), Some("mode"));

    let wrapped_str_idx = index(var(1), vec![tlc_eval(str_lit("mode"))]);
    let p_wrapped_str = peel_projection_spine(&wrapped_str_idx, ProjectionPolicy::TLCEVAL_UNPRIMED).expect("wrapped str index");
    assert!(p_wrapped_str.steps[0].field_or_str_key().is_none());

    // Map-of-record: `v[k].f` -> `[Index([k]), Field("f")]` (root-outward).
    let map_rec = field(index(var(2), vec![local(10)]), "buf");
    let p_mr = peel_projection_spine(&map_rec, ProjectionPolicy::strict_unprimed(4)).expect("map-of-record");
    assert_eq!(p_mr.root, VarId(2));
    assert!(matches!(
        p_mr.steps.as_slice(),
        [ProjStep::Index([k]), ProjStep::Field(f)]
            if matches!(&*k.kind, ExprKind::Local(LocalId(10))) && f.as_ref() == "buf"
    ));

    // Record-of-map: `v.a[k]` -> `[Field("a"), Index([k])]`.
    let rec_map = index(field(var(2), "arr"), vec![num(1)]);
    let p_rm = peel_projection_spine(&rec_map, ProjectionPolicy::strict_unprimed(4)).expect("record-of-map");
    assert!(matches!(
        p_rm.steps.as_slice(),
        [ProjStep::Field(f), ProjStep::Index([k])] if f.as_ref() == "arr" && matches!(&*k.kind, ExprKind::Num(1))
    ));

    // Two-index and three-index reads preserve exact root-outward key order.
    let two_idx = index(index(var(3), vec![num(1)]), vec![num(2)]);
    let p2 = peel_projection_spine(&two_idx, ProjectionPolicy::TLCEVAL_UNPRIMED).expect("2-index");
    assert_eq!(p2.root, VarId(3));
    assert!(matches!(
        p2.steps.as_slice(),
        [ProjStep::Index([a]), ProjStep::Index([b])]
            if matches!(&*a.kind, ExprKind::Num(1)) && matches!(&*b.kind, ExprKind::Num(2))
    ));

    let three_idx = index(index(index(var(4), vec![num(1)]), vec![num(2)]), vec![num(3)]);
    let p3 = peel_projection_spine(&three_idx, ProjectionPolicy::TLCEVAL_UNPRIMED).expect("3-index");
    assert_eq!(p3.root, VarId(4));
    assert!(matches!(
        p3.steps.as_slice(),
        [ProjStep::Index([a]), ProjStep::Index([b]), ProjStep::Index([c])]
            if matches!(&*a.kind, ExprKind::Num(1))
                && matches!(&*b.kind, ExprKind::Num(2))
                && matches!(&*c.kind, ExprKind::Num(3))
    ));

    // Multi-arg index slice is borrowed verbatim without collapsing or evaluating.
    let multi_arg = field(index(var(5), vec![num(1), local(2)]), "tag");
    let p_ma = peel_projection_spine(&multi_arg, ProjectionPolicy::TLCEVAL_UNPRIMED).expect("multi-arg");
    assert!(matches!(
        p_ma.steps.as_slice(),
        [ProjStep::Index(args), ProjStep::Field(f)] if args.len() == 2 && f.as_ref() == "tag"
    ));
    assert!(p_ma.steps[0].field_or_str_key().is_none());

    // `ProjStep::from_except_key` preserves structural variants faithfully.
    let ek_field = ExceptKey::Field("x".into());
    let ek_idx = ExceptKey::Index(vec![num(7), num(8)]);
    assert!(matches!(ProjStep::from_except_key(&ek_field), ProjStep::Field(f) if f.as_ref() == "x"));
    assert!(matches!(ProjStep::from_except_key(&ek_idx), ProjStep::Index(xs) if xs.len() == 2));
}

#[test]
fn peel_projection_spine_distinguishes_primed_root_primed_key_and_double_prime() {
    let primed_scalar = prime(var(0));
    let primed_field = field(prime(var(0)), "f");
    let primed_map_rec = field(index(prime(var(0)), vec![local(1)]), "f");
    let primed_key_only = field(index(var(0), vec![prime(var(2))]), "f");
    let primed_root_and_key = index(prime(var(0)), vec![prime(var(2))]);

    // Primed roots require `RootPrimePolicy::Allow`.
    for expr in [&primed_scalar, &primed_field, &primed_map_rec, &primed_root_and_key] {
        assert!(peel_projection_spine(expr, ProjectionPolicy::TLCEVAL_UNPRIMED).is_none());
        assert!(peel_projection_spine(expr, ProjectionPolicy::strict_unprimed(4)).is_none());
        let p = peel_projection_spine(expr, ProjectionPolicy::strict_allow_root_prime(4)).expect("allow root prime");
        assert_eq!(p.root, VarId(0));
        assert!(p.root_primed);
    }

    // A primed index argument (`v[k'].f`) does NOT prime the root variable.
    let pk = peel_projection_spine(&primed_key_only, ProjectionPolicy::strict_unprimed(4)).expect("primed key under forbid");
    assert_eq!(pk.root, VarId(0));
    assert!(!pk.root_primed);
    assert!(matches!(
        pk.steps.as_slice(),
        [ProjStep::Index([arg]), ProjStep::Field(f)]
            if matches!(&*arg.kind, ExprKind::Builtin { op: B::Prime, args } if args.len() == 1)
                && f.as_ref() == "f"
    ));

    // Outer primes, mid-spine primes, double primes, and malformed-arity primes are rejected under ALL policies.
    let outer_field_prime = prime(field(var(0), "f"));
    let outer_map_prime = prime(index(var(0), vec![local(1)]));
    let mid_spine_prime = field(prime(index(var(0), vec![local(1)])), "f");
    let double_prime_root = prime(prime(var(0)));
    let double_prime_field = field(prime(prime(var(0))), "f");
    let double_prime_map = index(prime(prime(var(0))), vec![local(1)]);
    let bad_arity_prime = e(ExprKind::Builtin { op: B::Prime, args: vec![var(0), var(1)] });

    for bad in [
        &outer_field_prime,
        &outer_map_prime,
        &mid_spine_prime,
        &double_prime_root,
        &double_prime_field,
        &double_prime_map,
        &bad_arity_prime,
    ] {
        for policy in [
            ProjectionPolicy::TLCEVAL_UNPRIMED,
            ProjectionPolicy::TLCEVAL_ALLOW_ROOT_PRIME,
            ProjectionPolicy::strict_unprimed(8),
            ProjectionPolicy::strict_allow_root_prime(8),
        ] {
            assert!(peel_projection_spine(bad, policy).is_none(), "must reject {bad:?} under {policy:?}");
        }
    }
}

#[test]
fn peel_projection_spine_enforces_wrapper_policy_and_rejects_computed_roots() {
    let wrapped_var = tlc_eval(var(0));
    let wrapped_outer = tlc_eval(field(var(0), "f"));
    let wrapped_inner = field(tlc_eval(var(0)), "f");
    let wrapped_mid = field(index(tlc_eval(index(var(0), vec![num(1)])), vec![num(2)]), "f");
    let wrapped_primed_root = index(tlc_eval(prime(tlc_eval(var(0)))), vec![num(1)]);

    for unprimed in [&wrapped_var, &wrapped_outer, &wrapped_inner, &wrapped_mid] {
        assert!(peel_projection_spine(unprimed, ProjectionPolicy::strict_unprimed(8)).is_none());
        assert!(peel_projection_spine(unprimed, ProjectionPolicy::strict_allow_root_prime(8)).is_none());
        let p = peel_projection_spine(unprimed, ProjectionPolicy::TLCEVAL_UNPRIMED).expect("strip TLCEval");
        assert_eq!(p.root, VarId(0));
        assert!(!p.root_primed);
    }
    assert!(peel_projection_spine(&wrapped_primed_root, ProjectionPolicy::strict_allow_root_prime(8)).is_none());
    assert!(peel_projection_spine(&wrapped_primed_root, ProjectionPolicy::TLCEVAL_UNPRIMED).is_none());
    let wp = peel_projection_spine(&wrapped_primed_root, ProjectionPolicy::TLCEVAL_ALLOW_ROOT_PRIME).expect("strip TLCEval + prime");
    assert_eq!(wp.root, VarId(0));
    assert!(wp.root_primed);
    assert_eq!(wp.steps.len(), 1);

    // Non-unary `TLCEval` is never treated as a transparent wrapper.
    let bad_tlc_eval = e(ExprKind::Builtin { op: B::TLCEval, args: vec![var(0), num(1)] });
    assert!(peel_projection_spine(&bad_tlc_eval, ProjectionPolicy::TLCEVAL_ALLOW_ROOT_PRIME).is_none());

    // Computed or non-variable roots are rejected under every policy.
    let computed_roots = [
        local(0),
        field(local(0), "f"),
        index(e(ExprKind::Const(ConstId(0))), vec![num(1)]),
        field(e(ExprKind::Record(vec![("f".into(), num(1))])), "f"),
        field(e(ExprKind::Apply { op: OpRef::Def(DefId(0)), args: vec![] }), "f"),
        index(e(ExprKind::If { cond: e(ExprKind::Bool(true)), then: var(0), els: var(1) }), vec![num(1)]),
        field(e(ExprKind::At), "f"),
        index(prime(local(0)), vec![num(1)]),
    ];
    for expr in &computed_roots {
        assert!(peel_projection_spine(expr, ProjectionPolicy::TLCEVAL_ALLOW_ROOT_PRIME).is_none());
        assert!(peel_projection_spine(expr, ProjectionPolicy::strict_allow_root_prime(8)).is_none());
    }
}

#[test]
fn peel_projection_spine_enforces_exact_step_depth_boundaries() {
    let build_chain = |base: Expr, depth: usize| -> Expr {
        let mut cur = base;
        for i in 0..depth {
            if i % 2 == 0 {
                cur = index(cur, vec![num(i as i128)]);
            } else {
                cur = field(cur, &format!("f{i}"));
            }
        }
        cur
    };

    // Exact default boundary: 63 steps accepted, 64 steps rejected (matching historical 64-iteration loop).
    let at_63 = build_chain(var(0), MAX_PROJECTION_STEPS);
    let p63: ProjectionPath<'_> = peel_projection_spine(&at_63, ProjectionPolicy::TLCEVAL_UNPRIMED).expect("63 steps accepted");
    assert_eq!(p63.root, VarId(0));
    assert!(!p63.root_primed);
    assert_eq!(p63.steps.len(), MAX_PROJECTION_STEPS);
    assert!(matches!(p63.steps[0], ProjStep::Index([a]) if matches!(&*a.kind, ExprKind::Num(0))));
    assert!(matches!(p63.steps[MAX_PROJECTION_STEPS - 1], ProjStep::Index([a]) if matches!(&*a.kind, ExprKind::Num(62))));

    let at_63_primed = build_chain(prime(var(0)), MAX_PROJECTION_STEPS);
    let p63p = peel_projection_spine(&at_63_primed, ProjectionPolicy::TLCEVAL_ALLOW_ROOT_PRIME).expect("63 primed steps accepted");
    assert!(p63p.root_primed);
    assert_eq!(p63p.steps.len(), MAX_PROJECTION_STEPS);

    let at_64 = build_chain(var(0), MAX_PROJECTION_STEPS + 1);
    let at_64_primed = build_chain(prime(var(0)), MAX_PROJECTION_STEPS + 1);
    assert!(peel_projection_spine(&at_64, ProjectionPolicy::TLCEVAL_UNPRIMED).is_none());
    assert!(peel_projection_spine(&at_64_primed, ProjectionPolicy::TLCEVAL_ALLOW_ROOT_PRIME).is_none());

    // Exact small caller-specific boundaries (`max_steps = 0, 1, 2`).
    for max_steps in [0usize, 1, 2] {
        let exact = build_chain(var(0), max_steps);
        let over = build_chain(var(0), max_steps + 1);
        let policy = ProjectionPolicy { wrappers: WrapperPolicy::Strict, root_prime: RootPrimePolicy::Forbid, max_steps };
        assert_eq!(peel_projection_spine(&exact, policy).map(|p| p.steps.len()), Some(max_steps));
        assert!(peel_projection_spine(&over, policy).is_none());
    }
}

//! `TLX_PARANOID=1` reference-oracle canary (docs/development-standards.md
//! CODE-19).
//!
//! The interpreter has two evaluation routings. Normally `eval` installs and
//! runs the `code.rs` fast path and a `{x \in S : P}` set filter compiles the
//! `seqfilter` / `subsetfilter` plans; under `TLX_PARANOID=1` the same
//! expressions must route through the plain `eval_tree` walker and the
//! unpruned reference enumeration, so compiled execution is cross-checked
//! against the reference semantics rather than against another fast path.
//!
//! The probes read existing state only (`Interp::compiled_code_count`,
//! `Interp::has_compiled_code`, `CustomSet::diagnostic_routes`): no counter
//! or branch was added to a non-paranoid hot path.

use std::sync::Arc;

use tlx_eval::env::Env;
use tlx_eval::eval::Ctx;
use tlx_eval::Interp;
use tlx_sema::hir::{DefId, DefKind, Expr, ExprKind, OpRef};
use tlx_sema::Program;
use tlx_value::lazy::LazySet;
use tlx_value::Value;

const SPEC: &str = "\
EXTENDS Naturals, Sequences, FiniteSets, TLC\nArena == 1 + 2 * 3
SeqFilter == {x \\in [1..2 -> 1..3] : x[1] + x[2] = 4}
SubsetFilter == {E \\in SUBSET {1, 2} : 1 \\in E}
ExistsSubset == \\E E \\in SUBSET (1..15) : 1 \\in E /\\ Cardinality(E) > 100
";

/// The id of the zero-ary definition `name`.
fn def_id(ip: &Interp, name: &str) -> DefId {
    let i = ip.prog.defs.iter().position(|d| &*d.name == name).unwrap_or_else(|| panic!("{name} not defined"));
    DefId(u32::try_from(i).expect("definition index"))
}

/// The body of the zero-ary definition `name`.
fn body<'a>(ip: &'a Arc<Interp>, name: &str) -> &'a Expr {
    let DefKind::Op(e) = &ip.prog.defs[def_id(ip, name).idx()].kind else { panic!("{name} is not an operator") };
    e
}

/// Evaluate the zero-ary definition `name`.
fn eval(ip: &Arc<Interp>, name: &str) -> Value {
    let e = Expr::new(ExprKind::Apply { op: OpRef::Def(def_id(ip, name)), args: vec![] }, Default::default());
    ip.eval(&e, &Env::default(), &Ctx::NONE).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The evaluator fast-path plans a lazy set installed while enumerating.
fn routes(value: &Value) -> &'static [&'static str] {
    match value {
        Value::LazySet(l) => match &**l {
            LazySet::Custom(c) => c.diagnostic_routes(),
            _ => &[],
        },
        _ => &[],
    }
}

/// Force the lazy set to enumerate, then return its elements.
fn enumerate(value: &Value) -> Vec<Value> {
    match value {
        Value::LazySet(l) => match &**l {
            LazySet::Custom(c) => c.enumerate().expect("finite").expect("enumerable"),
            _ => panic!("expected a lazy set filter"),
        },
        _ => panic!("expected a lazy set filter"),
    }
}

#[test]
fn paranoid_routing_uses_the_reference_oracle() {
    let dir = tlx_testkit::TempDir::new("paranoid-oracle");
    let path = dir.write("ParanoidOracle.tla", &tlx_testkit::module("ParanoidOracle", SPEC));
    let load = |paranoid: bool| -> Arc<Interp> {
        let prog = Program::load(&path, &[]).expect("load spec");
        let mut ip = Interp::new(prog, Default::default()).expect("interp");
        // Set the mode explicitly: the process TLX_PARANOID knob must not
        // decide which side of this comparison is the normal-mode control.
        Arc::get_mut(&mut ip).expect("unique Interp").set_paranoid(paranoid);
        ip
    };
    let fast = load(false);
    let reference = load(true);

    // Arena expressions: normal evaluation installs `code.rs`, the reference
    // routing never does.
    assert!(!fast.is_paranoid());
    assert_eq!(eval(&fast, "Arena"), Value::Int(7));
    assert!(fast.has_compiled_code(body(&fast, "Arena")), "normal mode must compile the evaluated expression");
    assert!(fast.compiled_code_count() > 0, "normal mode must install fast-path code");

    assert!(reference.is_paranoid());
    assert_eq!(eval(&reference, "Arena"), Value::Int(7));
    assert!(!reference.has_compiled_code(body(&reference, "Arena")), "paranoid mode must bypass code.rs");
    assert_eq!(reference.compiled_code_count(), 0, "paranoid mode must leave the code cache empty");

    // Sequence set filter: the normal routing installs `seqfilter`; the
    // reference routing keeps the unpruned enumeration and yields the same
    // elements.
    let fast_seq = eval(&fast, "SeqFilter");
    let ref_seq = eval(&reference, "SeqFilter");
    let fast_seq_elems = enumerate(&fast_seq);
    let ref_seq_elems = enumerate(&ref_seq);
    assert_eq!(fast_seq_elems, ref_seq_elems, "seqfilter and reference enumeration must agree");
    assert_eq!(routes(&fast_seq), &["seqfilter"][..], "normal mode must install the seqfilter plan");
    assert!(routes(&ref_seq).is_empty(), "paranoid mode must not install the seqfilter plan");

    // Subset set filter: same contract for `subsetfilter`.
    let fast_sub = eval(&fast, "SubsetFilter");
    let ref_sub = eval(&reference, "SubsetFilter");
    let fast_sub_elems = enumerate(&fast_sub);
    let ref_sub_elems = enumerate(&ref_sub);
    assert_eq!(fast_sub_elems, ref_sub_elems, "subsetfilter and reference enumeration must agree");
    assert_eq!(routes(&fast_sub), &["subsetfilter"][..], "normal mode must install the subsetfilter plan");
    assert!(routes(&ref_sub).is_empty(), "paranoid mode must not install the subsetfilter plan");

    // Existential quantifier through `Interp::eval`: this is the tree
    // quantifier path (`for_each_binding`), so it checks the `eval_tree`
    // routing and the empty code cache, not the action-enumeration pruning
    // decision (covered separately below).
    assert!(!fast.is_reference_eval());
    assert_eq!(eval(&fast, "ExistsSubset"), Value::Bool(false));
    assert!(reference.without_effects(|| reference.is_reference_eval()), "the cross-check must be the reference evaluation");
    assert_eq!(reference.without_effects(|| eval(&reference, "ExistsSubset")), Value::Bool(false));
    assert_eq!(reference.compiled_code_count(), 0, "the reference routing must not compile code.rs");
}

/// A streamed powerset in an *action* binder, which is where
/// `enumerate::binders` decides whether to install `ExistsSubsetPlan`.
/// `Interp::eval` uses the tree quantifier path and never reaches that
/// decision, so this canary enumerates real successors in both modes and
/// checks the shared decision (`prunes_powerset_binder`) as well as the
/// preserved successor values.
#[test]
fn paranoid_routing_reaches_the_action_powerset_pruning_decision() {
    let dir = tlx_testkit::TempDir::new("paranoid-action");
    let src = tlx_testkit::module(
        "ParanoidAction",
        "EXTENDS Naturals, FiniteSets, TLC\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == \\E E \\in SUBSET (1..15) : 1 \\in E /\\ Cardinality(E) = 2 /\\ x' = x\n",
    );
    let path = dir.write("ParanoidAction.tla", &src);
    let cfg = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").expect("cfg");
    let mut ip = Interp::new(Program::load(&path, &[]).expect("load spec"), cfg).expect("interp");
    Arc::get_mut(&mut ip).expect("unique interpreter").set_paranoid(false);
    let model = tlx_eval::InterpModel::new(ip).expect("model");

    let next = body(&model.ip, "Next");
    let ExprKind::Quant { kind: tlx_sema::hir::QuantKind::Exists, bounds, body } = &*next.kind else {
        panic!("Next is not an existential: {:?}", next.kind);
    };
    let bound = &bounds[0];
    assert!(
        model.ip.prunes_powerset_binder(bound, body, &Env::default()),
        "normal action enumeration must install the powerset pruning plan"
    );
    assert!(
        !model.ip.without_effects(|| model.ip.prunes_powerset_binder(bound, body, &Env::default())),
        "reference evaluation must not install the powerset pruning plan"
    );
    // Direct `ip.set_paranoid(true)` (without `without_effects`) must also disable `exists_subset`.
    let cfg_p = tlx_front::cfg::parse_cfg("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").expect("cfg");
    let mut ip_p = Interp::new(Program::load(&path, &[]).expect("load spec"), cfg_p).expect("interp");
    Arc::get_mut(&mut ip_p).expect("unique interpreter").set_paranoid(true);
    let paranoid_model = tlx_eval::InterpModel::new(ip_p).expect("paranoid model");
    let p_next = self::body(&paranoid_model.ip, "Next");
    let ExprKind::Quant { kind: tlx_sema::hir::QuantKind::Exists, bounds: p_bounds, body: p_body } = &*p_next.kind else {
        panic!("paranoid Next is not an existential");
    };
    assert!(
        !paranoid_model.ip.prunes_powerset_binder(&p_bounds[0], p_body, &Env::default()),
        "set_paranoid(true) must disable exists_subset directly without without_effects"
    );

    let mut init = Vec::new();
    model
        .init_states_until(&mut |s| {
            init.push(s);
            false
        })
        .expect("initial state");
    let state = init.pop().expect("one initial state");
    let actions = model.actions().len();
    assert!(actions > 0, "the model has a next-state action");
    let mut normal = Vec::new();
    for i in 0..actions {
        model
            .successors_of(&state, i, &mut |s, _| {
                normal.push(s.vals.to_vec());
                true
            })
            .expect("normal successors");
    }
    let mut reference = Vec::new();
    model.ip.without_effects(|| {
        for i in 0..actions {
            model
                .successors_of(&state, i, &mut |s, _| {
                    reference.push(s.vals.to_vec());
                    true
                })
                .expect("reference successors");
        }
    });
    normal.sort();
    reference.sort();
    assert!(!normal.is_empty(), "the powerset has solutions, so the pruning decision is reached");
    assert_eq!(normal, reference, "pruning must preserve the enumerated successors");
}

/// Differential normal (`code.rs`) vs. paranoid (`eval_tree`) check across
/// nested `ENABLED` under `(Op(a))'`, `A \cdot B` (`Compose`), action
/// backtracking, and primed/action nested folds so `ThunkMemo` frame isolation
/// never diverges from the reference oracle.
#[test]
fn paranoid_and_normal_agree_on_frame_isolated_enabled_compose_and_primed_folds() {
    let dir = tlx_testkit::TempDir::new("paranoid-frame-iso");
    let src = tlx_testkit::module(
        "ParanoidFrameIso",
        r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x, y

RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE e \in S : TRUE
         IN ApaFoldSet(Op, Op(v, w), S \ {w})

OuterPrimed(a) == ENABLED (x' \in {1, 2} /\ (a = 2)')
NestedEnabled == ENABLED (x' = 0 /\ (OuterPrimed(x))')
PopulatedPrimedEnabled ==
    ENABLED (x' = 0 /\ (ApaFoldSet(
        LAMBDA acc, k : IF k = 1 THEN x ELSE (acc = 0 /\ ENABLED (x' \in {1, 2} /\ (acc = 2)')),
        0, 1..2) = TRUE)')

CheckMid(a) == (x' \in {1, 2}) \cdot (a = 2 /\ x' = 3)
ComposeIso == ENABLED CheckMid(x)
PopulatedComposeShifted ==
    ENABLED (x' = 3 /\ (ApaFoldSet(
        LAMBDA acc, k : IF k = 1 THEN x ELSE (acc = 0 /\ ENABLED ((x' \in {1, 2}) \cdot (acc = 2 /\ x' = 3))),
        0, 1..2) = TRUE))

GuardDiv(e) == ENABLED (x' \in {0, 1} /\ x' > 0 /\ e = 1)
BacktrackIso == GuardDiv(1 \div x')

PrimedFoldOk == (ApaFoldSet(LAMBDA acc, k : IF k = 3 THEN x + 10 ELSE acc + (1 \div 0), 0, 1..3))'
ActionFoldOk == ApaFoldSet(LAMBDA acc, k : IF k = 3 THEN (IF UNCHANGED y THEN x' + 10 ELSE 0) ELSE acc + (1 \div 0), 0, 1..3)

F0(a, b) == 1 \div 0
F1(a, b) == IF ApaFoldSet(F0, 0, 1..3) = 0 THEN a ELSE a
F2(a, b) == IF ApaFoldSet(F1, 0, 1..3) = 0 THEN a ELSE a
PrimedFoldErr == (ApaFoldSet(F2, 0, 1..3))'
"#,
    );
    let path = dir.write("ParanoidFrameIso.tla", &src);
    let load = |paranoid: bool| -> Arc<Interp> {
        let prog = Program::load(&path, &[]).expect("load spec");
        let mut ip = Interp::new(prog, Default::default()).expect("interp");
        Arc::get_mut(&mut ip).expect("unique Interp").set_paranoid(paranoid);
        ip
    };
    let fast = load(false);
    let reference = load(true);

    let s0 = [Value::Int(0), Value::Int(5)];
    let s1 = [Some(Value::Int(1)), Some(Value::Int(5))];
    let init_s1 = [Some(Value::Int(0)), Some(Value::Int(5))];

    let eval_in = |ip: &Arc<Interp>, name: &str, cx: &Ctx| {
        let e = Expr::new(ExprKind::Apply { op: OpRef::Def(def_id(ip, name)), args: vec![] }, Default::default());
        ip.eval(&e, &Env::default(), cx)
    };

    for (name, use_init, expected) in [
        ("NestedEnabled", true, Value::Bool(true)),
        ("PopulatedPrimedEnabled", true, Value::Bool(true)),
        ("ComposeIso", true, Value::Bool(true)),
        ("PopulatedComposeShifted", true, Value::Bool(true)),
        ("BacktrackIso", false, Value::Bool(true)),
        ("PrimedFoldOk", false, Value::Int(11)),
        ("ActionFoldOk", false, Value::Int(11)),
    ] {
        let cx_fast = if use_init { Ctx::init(&init_s1) } else { Ctx::action(&s0, &s1, 0) };
        let cx_ref = if use_init { Ctx::init(&init_s1) } else { Ctx::action(&s0, &s1, 0) };
        let vf = eval_in(&fast, name, &cx_fast).unwrap_or_else(|e| panic!("{name} fast: {e}"));
        let vr = eval_in(&reference, name, &cx_ref).unwrap_or_else(|e| panic!("{name} ref: {e}"));
        assert_eq!(vf, expected, "{name} fast");
        assert_eq!(vr, expected, "{name} ref");
    }

    let ef = eval_in(&fast, "PrimedFoldErr", &Ctx::action(&s0, &s1, 0)).expect_err("fast must err");
    let er = eval_in(&reference, "PrimedFoldErr", &Ctx::action(&s0, &s1, 0)).expect_err("ref must err");
    assert!(ef.to_string().contains("\\div"));
    assert!(er.to_string().contains("\\div"));
    assert_eq!(reference.compiled_code_count(), 0, "paranoid mode must stay on eval_tree");
}

/// Direct `ip.set_paranoid(true)` must disable `leading_test_filter` in
/// `enumerate/binders.rs` and both `LiveSpec::step_atom` and `STEPS` caching
/// in `model/liveness.rs`, while preserving identical successors and atom bits.
#[test]
fn set_paranoid_directly_disables_leading_test_filter_and_liveness_steps_fast_paths() {
    let dir = tlx_testkit::TempDir::new("paranoid-enum-live");
    let src = tlx_testkit::module(
        "ParanoidEnumLive",
        "EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Step == \\E i \\in 1..5 : i > 3 /\\ x' = i\n\
         Next == Step \\/ x' = 0\n\
         Spec == Init /\\ [][Next]_x /\\ WF_x(Next) /\\ WF_x(Step)\n\
         Prop == <> (x = 4)\n",
    );
    let path = dir.write("ParanoidEnumLive.tla", &src);
    let load_model = |paranoid: bool| {
        let cfg = tlx_front::cfg::parse_cfg("SPECIFICATION Spec\nPROPERTY Prop\n").expect("cfg");
        let mut ip = Interp::new(Program::load(&path, &[]).expect("load"), cfg).expect("interp");
        Arc::get_mut(&mut ip).expect("unique").set_paranoid(paranoid);
        tlx_eval::InterpModel::new(ip).expect("model")
    };
    let fast = load_model(false);
    let paranoid = load_model(true);

    // 1. `leading_test_filter`: active in normal mode, disabled directly under `set_paranoid(true)`.
    let s0 = [Value::Int(0)];
    fn extract_quant(ip: &Arc<Interp>) -> (&tlx_sema::hir::Bound, &Expr) {
        let ExprKind::Quant { bounds, body, .. } = &*self::body(ip, "Step").kind else {
            panic!("Step is not existential");
        };
        (&bounds[0], body)
    }
    let (fb, fbody) = extract_quant(&fast.ip);
    let (pb, pbody) = extract_quant(&paranoid.ip);
    assert!(fast.ip.uses_leading_test_filter(&s0, 0, fb, fbody, &Env::default()), "normal mode must enable leading_test_filter");
    assert!(
        !paranoid.ip.uses_leading_test_filter(&s0, 0, pb, pbody, &Env::default()),
        "set_paranoid(true) must disable leading_test_filter directly"
    );

    // Both produce identical successors.
    let mut f_succ = Vec::new();
    let mut p_succ = Vec::new();
    let st0 = tlx_eval::model::State::new(Arc::from(s0.as_slice()), 0, 0);
    for i in 0..fast.actions().len() {
        fast.successors_of(&st0, i, &mut |s, _| {
            f_succ.push(s.vals.to_vec());
            true
        })
        .unwrap();
    }
    for i in 0..paranoid.actions().len() {
        paranoid
            .successors_of(&st0, i, &mut |s, _| {
                p_succ.push(s.vals.to_vec());
                true
            })
            .unwrap();
    }
    assert_eq!(f_succ, p_succ);

    // 2. Liveness `step_atom` & `STEPS` fast paths: active in normal mode, disabled under `set_paranoid(true)`.
    let s1 = [Value::Int(4)];
    let next_step_idx = fast.live.next_steps.iter().position(|&b| b).expect("WF_x(Next) installs next_steps atom");
    assert_eq!(fast.live.step_atom(&fast.ip, next_step_idx, &s0, &s1, 0), Some(true));
    assert_eq!(
        paranoid.live.step_atom(&paranoid.ip, next_step_idx, &s0, &s1, 0),
        None,
        "set_paranoid(true) must disable LiveSpec::step_atom"
    );

    let fast_act = fast.live.action_bits(&fast.ip, &s0, &s1, 0).unwrap();
    assert!(fast.live.steps_cache_active(&fast.ip), "normal mode must populate STEPS");
    let paranoid_act = paranoid.live.action_bits(&paranoid.ip, &s0, &s1, 0).unwrap();
    assert!(!paranoid.live.steps_cache_active(&paranoid.ip), "set_paranoid(true) must bypass STEPS in action_bits");
    assert_eq!(fast_act, paranoid_act, "normal and paranoid action_bits must agree");

    let fast_st = fast.live.state_bits(&fast.ip, &s0, 0, &[fast_act.as_slice()]).unwrap();
    let paranoid_st = paranoid.live.state_bits(&paranoid.ip, &s0, 0, &[paranoid_act.as_slice()]).unwrap();
    assert!(!paranoid.live.steps_cache_active(&paranoid.ip), "set_paranoid(true) must bypass STEPS in state_bits");
    assert_eq!(fast_st, paranoid_st, "normal and paranoid state_bits must agree");
}

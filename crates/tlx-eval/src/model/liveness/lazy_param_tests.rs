use tlx_runtime::explore::{explore, Options, Outcome};
use tlx_runtime::liveness::{check as check_liveness, LiveResult};
use tlx_runtime::mem::RssGuard;
use tlx_value::Value;

use crate::error::ConfigErrorKind;
use crate::interp::Interp;
use crate::model::InterpModel;

fn load_model(path: &std::path::Path, cfg_src: &str) -> crate::error::EResult<InterpModel> {
    let cfg = tlx_front::cfg::parse_cfg(cfg_src).unwrap();
    let prog = tlx_sema::Program::load(path, &[]).unwrap();
    let ip = Interp::new(prog, cfg)?;
    InterpModel::new(ip)
}

fn check_model(path: &std::path::Path, cfg_src: &str) -> Outcome {
    let m = load_model(path, cfg_src).unwrap_or_else(|e| panic!("model must build for `{cfg_src}`: {e}"));
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    explore(&m, &opts).outcome
}

#[test]
fn lazy_param_reproducers_and_positive_negative_matrix() {
    let dir = tlx_testkit::TempDir::new("live-lazy-param-matrix");
    let body = "\
EXTENDS Integers, Sequences
CONSTANT C(_)
VARIABLE v
Init == v = 0
InitBad == v \\in {0, 2}
Next == v' = 1 - v
AlwaysOf(P) == []P
AlwaysAct(A) == []<>A
Leads(P, Q) == P ~> Q
Apply(Op(_), arg) == Op(arg)
WrapUnary(F(_)) == []F(0)
EvEq(k) == <>(v = k)
TempOpState(P) == []<>P
Wrap3(P, Q, k) == (k > 0) => (P ~> Q)
OuterBox(P) == AlwaysOf(P)
OuterLeads(P, Q) == Leads(P, Q)
IfWrap(Cond, P) == IF Cond THEN P ELSE []<>(v = 0)
L(p) == v
OpLetVal(P(_)) == LET Q == P(1) IN FALSE
OpEqLet(P(_)) == (LET Q == P(1) IN 1) = 2
OpUsedAnd(P(_)) == P(1) /\\ FALSE
OpLetUsed(P(_)) == LET Q == P(1) IN Q = 0 /\\ FALSE
OpLetX == LET Q == v IN FALSE

PropAlwaysOfTemp == AlwaysOf(<>(v = 0))
PropAlwaysOfState == AlwaysOf(v \\in {0, 1})
PropAlwaysAct == AlwaysAct(v' = 1 - v)
PropAlwaysOfBoxAct == AlwaysOf([v' = v]_v)
PropAlwaysOfBoxActOk == AlwaysOf([v' = 1 - v]_v)
PropLeadsStateEmptyQ == Leads(\\E q \\in {} : v = q, Head(<<>>) = v)
PropLeadsConstEmptyQ == Leads(\\E q \\in {} : 1 = q, Head(<<>>) = v)
PropLeadsConstFalse == Leads(FALSE, Head(<<>>) = v)
PropLeadsQuantBool == \\A b \\in {FALSE} : Leads(b, Head(<<>>) = v)
PropLeadsIfState == Leads(IF TRUE THEN FALSE ELSE v = 0, Head(<<>>) = v)
PropLeadsLetState == Leads(LET Q == v IN FALSE, Head(<<>>) = v)
PropWrapUnaryDef == WrapUnary(EvEq)
PropWrapUnaryLambda == WrapUnary(LAMBDA k : <>(v = k))
PropLet0Temp == LET F == <>(v = 0) IN []F
PropCfgConstUnary == []C(0)
PropCfgConstState == C(v = 0)
PropApplyLambdaAct == Apply(LAMBDA p : []<>p, v' = 1 - v)
PropApplyLambdaTemp == Apply(LAMBDA p : []p, <>(v = 0))
PropWrap3True == Wrap3(\\E q \\in {} : v = q, Head(<<>>) = v, 1)
PropWrap3False == Wrap3(\\E q \\in {} : v = q, Head(<<>>) = v, 0)
PropWrap3FalseTemp == Wrap3(<>(v = 0), v = 0, 0)
PropChainedBoxTemp == OuterBox(<>(v = 0))
PropChainedLeadsState == OuterLeads(\\E q \\in {} : v = q, Head(<<>>) = v)
PropChainedLeadsConst == OuterLeads(\\E q \\in {} : 1 = q, Head(<<>>) = v)
PropIfLazyTemp == IfWrap(TRUE, <>(v = 0))
PropLeadsOpLetVal == Leads(OpLetVal(L), Head(<<>>) = v)
PropLeadsOpEqLet == Leads(OpEqLet(L), Head(<<>>) = v)
PropLeadsOpUsedAnd == Leads(OpUsedAnd(L), Head(<<>>) = v)
PropLeadsOpLetUsed == Leads(OpLetUsed(L), Head(<<>>) = v)
PropLeadsOpLetX == Leads(OpLetX, Head(<<>>) = v)
";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));

    // 1. Temporal 0-ary LazyValue arguments are rejected at startup (TLC error 2213).
    for prop in ["PropAlwaysOfTemp", "PropApplyLambdaTemp", "PropWrap3FalseTemp", "PropChainedBoxTemp", "PropIfLazyTemp"] {
        let err = match load_model(&path, &format!("CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY {prop}\n")) {
            Ok(_) => panic!("{prop} must be rejected at startup"),
            Err(e) => e,
        };
        assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{prop}: {err}");
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{prop}: unexpected error: {err}");
    }

    // 2. State-level 0-ary LazyValue under `[]` becomes a checked invariant named `P` (TLC parity).
    let ok_inv = check_model(&path, "CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY PropAlwaysOfState\n");
    assert!(matches!(ok_inv, Outcome::Ok), "AlwaysOf(v \\in {{0, 1}}) on Init must succeed: {ok_inv:?}");
    let bad_inv = check_model(&path, "CONSTANT C <- EvEq\nINIT InitBad\nNEXT Next\nPROPERTY PropAlwaysOfState\n");
    match bad_inv {
        Outcome::InvariantViolated(name) => assert_eq!(name, "P", "invariant name must match TLC formal param"),
        other => panic!("AlwaysOf(v \\in {{0, 1}}) on InitBad must violate invariant P, got {other:?}"),
    }

    // 3. Action-level 0-ary LazyValue: accepted under `[]<>`, rejected under `[]`.
    let m_act = load_model(&path, "CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY PropAlwaysAct\n").unwrap();
    assert_eq!(m_act.live.action_atoms.len(), 1);
    assert!(m_act.live.state_atoms.is_empty());
    for prop in ["PropAlwaysOfBoxAct", "PropAlwaysOfBoxActOk"] {
        let err = match load_model(&path, &format!("CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY {prop}\n")) {
            Ok(_) => panic!("{prop} must be rejected"),
            Err(e) => e,
        };
        assert!(
            err.to_string().contains("Temporal formulas containing actions must be of forms <>[]A or []<>A."),
            "{prop}: unexpected error: {err}"
        );
    }

    // 4. Level-1 LazyValue arguments stay monolithic StateAtoms (no empty-quant/IF/LET folding),
    //    so runtime liveness atom evaluation reaches `Head(<<>>)` and fails on the initial state.
    for prop in
        ["PropLeadsStateEmptyQ", "PropLeadsIfState", "PropLeadsLetState", "PropWrap3True", "PropChainedLeadsState", "PropLeadsOpLetX"]
    {
        let m = load_model(&path, &format!("CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY {prop}\n"))
            .unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert_eq!(m.live.state_atoms.len(), 2, "{prop}: must retain both StateAtoms");
        let err = m
            .live
            .state_bits(&m.ip, &[Value::Int(0)], 1, &[])
            .expect_err(&format!("{prop}: expected Head(<<>>) runtime error on initial state"));
        assert!(err.to_string().contains("Head"), "{prop}: expected Head(<<>>) runtime error, got {err}");
    }
    for prop in ["PropLeadsOpUsedAnd", "PropLeadsOpLetUsed"] {
        let m = load_model(&path, &format!("CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY {prop}\n"))
            .unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert_eq!(m.live.state_atoms.len(), 2, "{prop}: used HO arg must keep LHS as StateAtom");
    }

    // 5. Level-0 LazyValue arguments evaluate in `Ctx::NONE` and fold `FALSE ~> Q` to `TRUE`.
    for prop in [
        "PropLeadsConstEmptyQ",
        "PropLeadsConstFalse",
        "PropLeadsQuantBool",
        "PropChainedLeadsConst",
        "PropLeadsOpLetVal",
        "PropLeadsOpEqLet",
    ] {
        let m = load_model(&path, &format!("CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY {prop}\n"))
            .unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert!(m.live.state_atoms.is_empty(), "{prop}: level-0 LHS must fold and prune RHS");
        let outcome = check_model(&path, &format!("CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY {prop}\n"));
        assert!(matches!(outcome, Outcome::Ok), "{prop}: expected Ok, got {outcome:?}");
    }

    // 6. `Wrap3(..., 0)` has constant FALSE antecedent => tautology (matches TLC).
    let m_taut = load_model(&path, "CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY PropWrap3False\n").unwrap();
    assert!(tlx_live::is_tautology(m_taut.live.props.iter().map(|(_, f)| f)), "Wrap3(..., 0) must be a tautology");

    // 7. Genuine `arity >= 1` higher-order temporal operators, 0-ary LET temporal defs,
    //    and `.cfg` `CONSTANT C <- Op` bindings continue to expand cleanly.
    for (prop, cfg_const) in [
        ("PropWrapUnaryDef", "EvEq"),
        ("PropWrapUnaryLambda", "EvEq"),
        ("PropLet0Temp", "EvEq"),
        ("PropCfgConstUnary", "EvEq"),
        ("PropCfgConstState", "TempOpState"),
    ] {
        let m = load_model(&path, &format!("CONSTANT C <- {cfg_const}\nINIT Init\nNEXT Next\nPROPERTY {prop}\n"))
            .unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert_eq!(m.live.state_atoms.len(), 1, "{prop}: expected 1 state atom");
        assert!(m.live.action_atoms.is_empty(), "{prop}: expected 0 action atoms");
    }
    let m_lam = load_model(&path, "CONSTANT C <- EvEq\nINIT Init\nNEXT Next\nPROPERTY PropApplyLambdaAct\n").unwrap();
    assert_eq!(m_lam.live.action_atoms.len(), 1);
    assert!(m_lam.live.state_atoms.is_empty());
}

#[test]
fn lazy_param_constant_subformula_and_spec_assumption_parity() {
    let dir = tlx_testkit::TempDir::new("live-lazy-const-sub-spec");
    let body = "\
EXTENDS Integers
VARIABLE v
Init == v = 0
InitEmpty == v \\in {}
Next == v' = 1 - v
Id(P) == P
AlwaysOf(P) == []P
Leads(P, Q) == P ~> Q
WrapAnd(P) == (P /\\ (v = 0)) ~> (v = 0)
CondFair(P) == P => WF_v(Next)

PropLazyStateDiv0 == Leads((1 \\div 0 = 0) /\\ (v = 0), v = 0)
PropWrapAndStateDiv0 == WrapAnd((1 \\div 0 = 0) /\\ (v = 0))
PropDirectStateDiv0 == ((1 \\div 0 = 0) /\\ (v = 0)) ~> (v = 0)
PropLazyConstDiv0 == Leads(1 \\div 0 = 0, v = 0)
PropWrapAndConstDiv0 == WrapAnd(1 \\div 0 = 0)

SpecIdWF == Init /\\ [][Next]_v /\\ Id(WF_v(Next))
SpecAlwaysOfTemp == Init /\\ [][Next]_v /\\ AlwaysOf(<>(v = 0))
SpecAlwaysOfWF == Init /\\ [][Next]_v /\\ AlwaysOf(WF_v(Next))
SpecTrueImpIdWF == Init /\\ [][Next]_v /\\ (TRUE => Id(WF_v(Next)))
SpecForallIdWF == Init /\\ [][Next]_v /\\ (\\A k \\in {1} : Id(WF_v(Next)))
SpecFalseImpAlwaysOf == Init /\\ [][Next]_v /\\ (FALSE => AlwaysOf(<>(v = 0)))
SpecCondFairState == Init /\\ [][Next]_v /\\ CondFair(\\E q \\in {} : v = q)
SpecCondFairConst == Init /\\ [][Next]_v /\\ CondFair(\\E q \\in {} : 1 = q)
PropGoal == []<>(v = 1)
";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));

    // 1. Constant subformulas inside a level-1 LazyValue thunk do NOT fail at startup,
    //    while direct propositional children and level-0 LazyValue thunks DO fail at startup.
    for prop in ["PropLazyStateDiv0", "PropWrapAndStateDiv0"] {
        let outcome = check_model(&path, &format!("INIT InitEmpty\nNEXT Next\nPROPERTY {prop}\n"));
        assert!(matches!(outcome, Outcome::Ok), "{prop} on empty Init must not fail at startup: {outcome:?}");
    }
    for prop in ["PropDirectStateDiv0", "PropLazyConstDiv0", "PropWrapAndConstDiv0"] {
        let err = match load_model(&path, &format!("INIT InitEmpty\nNEXT Next\nPROPERTY {prop}\n")) {
            Ok(_) => panic!("{prop} must fail at startup with DivisionByZero"),
            Err(e) => e,
        };
        assert_eq!(err.kind, tlx_runtime::ErrorKind::DivisionByZero, "{prop}: unexpected error: {err}");
    }

    // 2. SPECIFICATION assumptions: top-level `Id(WF_v(Next))` unwraps (SpecProcessor),
    //    while temporal LazyValue arguments under `[]`, `=>`, or `\A` are rejected (astToLive).
    let m_id_wf = load_model(&path, "SPECIFICATION SpecIdWF\nPROPERTY PropGoal\n").unwrap();
    assert_eq!(m_id_wf.live.fairness.len(), 1, "top-level Id(WF_v(Next)) must produce 1 fairness constraint");

    for spec in ["SpecAlwaysOfTemp", "SpecAlwaysOfWF", "SpecTrueImpIdWF", "SpecForallIdWF", "SpecFalseImpAlwaysOf"] {
        let err = match load_model(&path, &format!("SPECIFICATION {spec}\nPROPERTY PropGoal\n")) {
            Ok(_) => panic!("{spec} must reject temporal LazyValue"),
            Err(e) => e,
        };
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{spec}: unexpected error: {err}");
    }

    // 3. `CondFair(\E q \in {} : v = q)` does not constant-fold its level-1 LazyValue antecedent,
    //    whereas `CondFair(\E q \in {} : 1 = q)` folds FALSE => WF and drops fairness.
    let m_cond_state = load_model(&path, "SPECIFICATION SpecCondFairState\nPROPERTY PropGoal\n").unwrap();
    assert!(m_cond_state.live.fairness.is_empty(), "state-level antecedent keeps implication as assumption formula");
    assert!(m_cond_state.live.state_atoms.len() >= 2, "state-level LazyValue antecedent must stay a StateAtom");
    let m_cond_const = load_model(&path, "SPECIFICATION SpecCondFairConst\nPROPERTY PropGoal\n").unwrap();
    assert!(m_cond_const.live.fairness.is_empty(), "level-0 FALSE antecedent drops fairness");
    assert_eq!(m_cond_const.live.state_atoms.len(), 1, "level-0 FALSE antecedent must not add a StateAtom");
}

#[test]
fn top_level_property_forwarding_and_mixed_safety_liveness_parity() {
    let dir = tlx_testkit::TempDir::new("live-lazy-forwarding-mixed");
    let body = "\
EXTENDS Integers, Sequences
VARIABLE v
Init == v = 0
Next == v' = 1 - v
Id(P) == P
AndWrap(P, Q) == P /\\ Q
Mixed(P) == [](v >= 0) /\\ []P
Both(P) == [](v >= 0) /\\ P
MixedLeads(P, Q) == [](v >= 0) /\\ (P ~> Q)
OuterQuant(P) == \\A k \\in {0, 1} : []P

PropIdEv == Id(<>(v = 0))
PropIdWF == Id(WF_v(Next))
PropIdNested == Id(Id(<>(v = 0)))
PropAndWrap == AndWrap(<>(v = 0), <>(v = 1))
PropMixedTemp == Mixed(<>(v = 0))
PropBothTemp == Both(<>(v = 0))
PropMixedLeadsState == MixedLeads(\\E q \\in {} : v = q, Head(<<>>) = v)
PropMixedLeadsConst == MixedLeads(\\E q \\in {} : 1 = q, Head(<<>>) = v)
PropForallMixed == \\A k \\in {0, 1} : Mixed(<>(v = k))
PropForallBoth == \\A k \\in {0, 1} : Both(<>(v = k))
PropForallId == \\A k \\in {0, 1} : Id(<>(v = k))
PropOuterQuantBoxP == OuterQuant(<>(v = 0))
PropForallMixedLeadsState == \\A k \\in {0} : MixedLeads(\\E q \\in {} : v = q + k, Head(<<>>) = v)
PropForallMixedLeadsConst == \\A k \\in {0} : MixedLeads(\\E q \\in {} : 1 = q + k, Head(<<>>) = v)
PropForallMixedHuge == \\A S \\in SUBSET (1..25) : Mixed(<>(v \\in S))
";
    let path = dir.write("M.tla", &tlx_testkit::module("M", body));
    let load_prop = |prop: &str| load_model(&path, &format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n"));

    // 1. Top-level PROPERTY forwarding (`Id(P) == P`, `AndWrap(P, Q) == P /\ Q`, `Both(P) == [](v >= 0) /\ P`)
    //    unwraps `P` during `SpecProcessor.processConfigProps` before `Liveness.astToLive`.
    for (prop, expected_invs, expected_live) in [
        ("PropIdEv", 0, 1),
        ("PropIdWF", 0, 1),
        ("PropIdNested", 0, 1),
        ("PropAndWrap", 0, 2),
        ("PropBothTemp", 1, 1),
        ("PropForallBoth", 1, 1),
        ("PropForallId", 0, 1),
    ] {
        let m = load_prop(prop).unwrap_or_else(|e| panic!("{prop} must build cleanly: {e}"));
        assert_eq!(m.invariants.len(), expected_invs, "{prop}: invariant count");
        assert_eq!(m.live.props.len(), expected_live, "{prop}: liveness part count");
    }

    // 2. Mixed safety + nested liveness preserves the `LazyValue` binding for `[]P`
    //    (including under `\A`) so temporal arguments are rejected with TLC error 2213.
    for prop in ["PropMixedTemp", "PropForallMixed", "PropOuterQuantBoxP"] {
        let err = match load_prop(prop) {
            Ok(_) => panic!("{prop} must reject nested temporal LazyValue"),
            Err(e) => e,
        };
        assert_eq!(err.config, Some(ConfigErrorKind::Eval), "{prop}: {err}");
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{prop}: unexpected error: {err}");
    }

    // 3. Mixed safety + `P ~> Q` preserves level-1 vs level-0 LazyValue dispatch
    //    both directly and inside enclosing `\A` quantifiers.
    for prop in ["PropMixedLeadsState", "PropForallMixedLeadsState"] {
        let m = load_prop(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert_eq!(m.invariants.len(), 1, "{prop}: safety conjunct stays invariant");
        assert_eq!(m.live.state_atoms.len(), 2, "{prop}: level-1 LazyValue LHS stays StateAtom");
        let err = m.live.state_bits(&m.ip, &[Value::Int(0)], 1, &[]).expect_err(&format!("{prop}: expected Head(<<>>) runtime error"));
        assert!(err.to_string().contains("Head"), "{prop}: unexpected error: {err}");
    }
    for prop in ["PropMixedLeadsConst", "PropForallMixedLeadsConst"] {
        let m = load_prop(prop).unwrap_or_else(|e| panic!("{prop} must build: {e}"));
        assert_eq!(m.invariants.len(), 1, "{prop}: safety conjunct stays invariant");
        assert!(m.live.state_atoms.is_empty(), "{prop}: level-0 LazyValue LHS must fold and prune RHS");
    }

    // 4. Scoped quantifier unrolling stays bounded by `MAX_LIVE_QUANT_BINDINGS` (CODE-15).
    let start = std::time::Instant::now();
    let err = match load_prop("PropForallMixedHuge") {
        Ok(_) => panic!("PropForallMixedHuge must hit quantifier unrolling cap"),
        Err(e) => e,
    };
    assert!(start.elapsed() < std::time::Duration::from_secs(1), "took {:?}", start.elapsed());
    assert!(err.to_string().contains("cannot handle the temporal formula"), "unexpected error: {err}");
}

#[test]
fn mixed_spec_preserves_lazy_bindings_and_scoped_materialize_is_linear() {
    let dir = tlx_testkit::TempDir::new("live-mixed-spec-and-linear-env");
    let spec_body = "\
EXTENDS Integers, Sequences
VARIABLE v
Init == v = 0
Next == v' = 1 - v
Base == Init /\\ [][Next]_v
Inv == v = 0
InvOk == v >= 0
Goal == <>(v = 0)
Goal1 == <>(v = 1)
Id(Q) == Q
OnlyBoxParam(P) == []P
Inner(Q) == [][Next]_v /\\ []Q
WithFairness(P) == Init /\\ [][Next]_v /\\ []P
WithTopFair(P) == Init /\\ [][Next]_v /\\ P
WithLeads(P, Q) == Init /\\ [][Next]_v /\\ (P ~> Q)
WithTopBox(N) == Init /\\ N
WithBoxParam(A) == Init /\\ []A /\\ WF_v(Next)
WithBoxEvParam(P) == Init /\\ [][Next]_v /\\ []<>P
WrapLet(P) == Base /\\ [](LET Q == P IN Q)
WrapLabel(P) == Base /\\ [](L :: P)
Outer(P) == Init /\\ Inner(P)
WithNestedTop(P) == Init /\\ [][Next]_v /\\ Id(P)

SpecWithFairness == WithFairness(<>(v = 0))
SpecOuter == Outer(<>(v = 0))
SpecWithBoxParam == WithBoxParam([Next]_v)
SpecOnlyBoxParam == Init /\\ [][Next]_v /\\ OnlyBoxParam(<>(v = 0))
SpecWithBoxState == Init /\\ [][Next]_v /\\ [](v >= 0)
SpecWithBoxEvParam == WithBoxEvParam(<>(v = 0))
SpecBoxLet == Base /\\ [](LET TypeOK == v \\in {0, 1} IN TypeOK)
SpecWrapLet == WrapLet(v \\in {0, 1})
SpecWrapLetTemp == WrapLet(<>(v = 1))
SpecBoxLabel == Base /\\ [](L :: (v \\in {0, 1}))
SpecWrapLabel == WrapLabel(v \\in {0, 1})
SpecWrapLabelTemp == WrapLabel(<>(v = 1))
SpecWithTopFair == WithTopFair(WF_v(Next))
SpecWithNestedTop == WithNestedTop(WF_v(Next))
SpecWithTopBox == WithTopBox([][Next]_v)
SpecWithLeadsState == WithLeads(\\E q \\in {} : v = q, Head(<<>>) = v)
SpecWithLeadsConst == WithLeads(\\E q \\in {} : 1 = q, Head(<<>>) = v)
";
    let spec_path = dir.write("SpecMix.tla", &tlx_testkit::module("SpecMix", spec_body));
    let load_spec = |spec: &str| load_model(&spec_path, &format!("SPECIFICATION {spec}\nPROPERTY Goal\n"));

    // 1. Mixed and safety-only SPECIFICATION operators validate `[]arg` static
    //    level at startup for SANY `OpApplNode` operands (matching TLC
    //    `SpecProcessor.processConfigSpec`), even without `PROPERTY` and even
    //    when an `INVARIANT` is configured.
    for (label, cfg_text) in [
        ("SpecWithFairness+Goal", "SPECIFICATION SpecWithFairness\nPROPERTY Goal\n"),
        ("SpecWithFairness_safety", "SPECIFICATION SpecWithFairness\n"),
        ("SpecOuter+Goal", "SPECIFICATION SpecOuter\nPROPERTY Goal\n"),
        ("SpecOuter_safety", "SPECIFICATION SpecOuter\n"),
        ("SpecWithBoxParam+Goal", "SPECIFICATION SpecWithBoxParam\nPROPERTY Goal\n"),
        ("SpecWithBoxParam_safety", "SPECIFICATION SpecWithBoxParam\n"),
        ("SpecWithBoxParam+Inv", "SPECIFICATION SpecWithBoxParam\nINVARIANT Inv\n"),
        ("SpecOnlyBoxParam_safety", "SPECIFICATION SpecOnlyBoxParam\n"),
        ("SpecWithBoxState_safety", "SPECIFICATION SpecWithBoxState\n"),
        ("SpecWithBoxEvParam+Goal", "SPECIFICATION SpecWithBoxEvParam\nPROPERTY Goal\n"),
        ("SpecWrapLetTemp+Goal1", "SPECIFICATION SpecWrapLetTemp\nPROPERTY Goal1\n"),
        ("SpecWrapLabelTemp+Goal1", "SPECIFICATION SpecWrapLabelTemp\nPROPERTY Goal1\n"),
    ] {
        let err = match load_model(&spec_path, cfg_text) {
            Ok(_) => panic!("{label} must reject invalid SPECIFICATION at startup"),
            Err(e) => e,
        };
        assert!(err.to_string().contains("cannot handle the temporal formula"), "{label}: unexpected error: {err}");
    }

    // 2. Direct top-level forwarding in mixed SPECIFICATION operators stays valid
    //    and safety-only runs stay free of runtime liveness work.
    for (spec, expected_fair) in [("SpecWithTopFair", 1), ("SpecWithNestedTop", 1), ("SpecWithTopBox", 0)] {
        let m_live = load_spec(spec).unwrap_or_else(|e| panic!("{spec} (+Goal) must build cleanly: {e}"));
        assert_eq!(m_live.live.fairness.len(), expected_fair, "{spec}: fairness count");

        let m_safe = load_model(&spec_path, &format!("SPECIFICATION {spec}\nINVARIANT InvOk\n"))
            .unwrap_or_else(|e| panic!("{spec} (safety) must build cleanly: {e}"));
        assert!(m_safe.live.is_empty(), "{spec} (safety): must not schedule runtime liveness work");
        assert!(m_safe.live.fairness.is_empty(), "{spec} (safety): fairness must stay empty");
        assert!(m_safe.live.state_atoms.is_empty(), "{spec} (safety): state atoms must stay empty");
        assert!(m_safe.live.action_atoms.is_empty(), "{spec} (safety): action atoms must stay empty");
    }
    // Non-`OpApplNode` operands under `[]` (`LET ... IN ...`, `L :: ...`) and
    // static level > 1 operands (`[]<>P`) skip `processConfigSpec`'s `OPC_box`
    // rejection: safety-only runs succeed with zero liveness work, while
    // `+ PROPERTY Goal1` reports the genuine stuttering violation on state-level
    // LET/label forms (and rejects temporal `P` above).
    for spec in ["SpecBoxLet", "SpecWrapLet", "SpecBoxLabel", "SpecWrapLabel"] {
        let safe_cfg = format!("SPECIFICATION {spec}\n");
        let m_safe = load_model(&spec_path, &safe_cfg).unwrap_or_else(|e| panic!("{spec} (safety) must build: {e}"));
        assert!(m_safe.live.is_empty(), "{spec} (safety) must stay free of liveness work");
        assert!(matches!(check_model(&spec_path, &safe_cfg), Outcome::Ok), "{spec} (safety) must succeed");

        let live_cfg = format!("SPECIFICATION {spec}\nPROPERTY Goal1\n");
        let m_live = load_model(&spec_path, &live_cfg).unwrap_or_else(|e| panic!("{spec} (+Goal1) must build: {e}"));
        let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
        let report = explore(&m_live, &opts);
        assert!(matches!(report.outcome, Outcome::Ok), "{spec} (+Goal1) BFS must complete: {:?}", report.outcome);
        let LiveResult::Violated(v) = check_liveness(
            &m_live,
            &m_live.liveness_input(),
            &m_live,
            1,
            report.stats.distinct as usize,
            report.live_graph,
            RssGuard::new(usize::MAX, 0),
            None,
        ) else {
            panic!("{spec} (+Goal1) must report LiveResult::Violated(Goal1)");
        };
        assert_eq!(v.names, vec!["Goal1".to_string()], "{spec} (+Goal1): wrong violated property");
    }
    for spec in ["SpecWithBoxEvParam", "SpecWrapLetTemp", "SpecWrapLabelTemp"] {
        let safe_cfg = format!("SPECIFICATION {spec}\n");
        let m_safe = load_model(&spec_path, &safe_cfg).unwrap_or_else(|e| panic!("{spec} (safety) must build: {e}"));
        assert!(m_safe.live.is_empty(), "{spec} (safety) must stay free of liveness work");
    }

    // 3. Mixed SPECIFICATION `P ~> Q` preserves level-1 vs level-0 LazyValue dispatch.
    let m_leads_state = load_spec("SpecWithLeadsState").expect("SpecWithLeadsState must build");
    assert_eq!(m_leads_state.live.state_atoms.len(), 3, "level-1 P ~> Q retains P, Q, and Goal atoms");
    let err_head = m_leads_state
        .live
        .eval_state_atom(&m_leads_state.ip, 1, &[Value::Int(0)], 1)
        .expect_err("SpecWithLeadsState must keep Q = Head(<<>>) = v as a state atom");
    assert!(err_head.to_string().contains("Head"), "SpecWithLeadsState: unexpected error: {err_head}");
    let m_leads_const = load_spec("SpecWithLeadsConst").expect("SpecWithLeadsConst must build");
    assert_eq!(m_leads_const.live.state_atoms.len(), 1, "level-0 FALSE ~> Q folds away Q, leaving only Goal atom");

    // 4. Deep multi-argument operator chains inside `\A` materialize in linear time/memory
    //    (memoized per concrete quantifier binding) while isolating distinct quantifier values.
    let mut chain = String::from(
        "EXTENDS Integers\nVARIABLE v\nInit == v = 0\nNext == v' = 1 - v\n\
         W0(a, b, c, d) == (v = a) ~> (v = b)\n",
    );
    for i in 1..=12 {
        chain.push_str(&format!("W{i}(a, b, c, d) == W{}(a, b, c, d)\n", i - 1));
    }
    chain.push_str("Prop == \\A k \\in 0..1 : W12(k, 1 - k, 0, 1)\n");
    let chain_path = dir.write("Chain.tla", &tlx_testkit::module("Chain", &chain));
    let start = std::time::Instant::now();
    let m_chain = load_model(&chain_path, "INIT Init\nNEXT Next\nPROPERTY Prop\n").expect("W12 must build cleanly");
    assert!(start.elapsed() < std::time::Duration::from_secs(1), "W12 took {:?}", start.elapsed());
    assert_eq!(m_chain.live.state_atoms.len(), 4, "expected 4 state atoms (2 per k in 0..1)");
    // On v = 0: k = 0 yields (true, false), k = 1 yields (false, true) => bitmask 0b1001.
    // On v = 1: k = 0 yields (false, true), k = 1 yields (true, false) => bitmask 0b0110.
    let bits_v0 = m_chain.live.state_bits(&m_chain.ip, &[Value::Int(0)], 1, &[]).unwrap();
    let bits_v1 = m_chain.live.state_bits(&m_chain.ip, &[Value::Int(1)], 1, &[]).unwrap();
    assert_eq!(bits_v0, [0b1001], "k = 0 and k = 1 bindings must remain isolated at v = 0");
    assert_eq!(bits_v1, [0b0110], "k = 0 and k = 1 bindings must remain isolated at v = 1");
}

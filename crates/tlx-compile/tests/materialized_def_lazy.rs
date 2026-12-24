//! Regression and differential tests for lazy-set preservation across 0-ary
//! and materialized definitions (`crates/tlx-compile/src/lower/sets/lazy.rs`).
//!
//! Covers:
//! 1. Zero-region, zero-boxed-node, zero-interpreter-node native lowering for
//!    `INSTANCE` refinement action properties (`[][V!Next]_V!vars`) comparing
//!    and updating materialized 0-ary function-of-sets definitions (`votes' =
//!    [votes EXCEPT ![a] = votes[a] \cup {<<b, v>>}]` and `@ \cup ...`).
//! 2. Negative witness-preservation tests ensuring 0-ary definitions returning
//!    `Value::Interval` (`1..n`) or non-reducible `LazySet` (`SUBSET S`) are
//!    NOT normalized into `Shape::Set` in exact contexts where `ToString`,
//!    function-domain witnesses, or lazy enumeration multiplicity observe them,
//!    plus O(1) termination on recursive 0-ary definition cycles.
//! 3. Syntactic-perturbation invariance (chained 0-ary aliases, `@` vs
//!    explicit self-index, 2-tuple vs 3-tuple / record vote payloads, `INSTANCE
//!    ... WITH`, primed 0-ary / `LET` definitions, and non-materialized action
//!    contexts) and full multi-backend parity (`-interp`, IR, JIT, C, and
//!    `TLX_PARANOID=1`).

use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::support::backends;
use tlx_compile::cgen::CGen;
use tlx_compile::coverage::Coverage;
use tlx_compile::enc::{self, EncModel, Prerun, PrerunBudget};
use tlx_compile::ir::ExprKind;
use tlx_compile::lower::Lowerer;
use tlx_compile::types::Typing;
use tlx_compile::verify;
use tlx_eval::InterpModel;
use tlx_layout::{Layout, Shape};
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_sema::hir::DefId;
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, spec};

fn load_spec(main_src: &str, extra: &[&str], cfg: &str) -> Arc<InterpModel> {
    Arc::new(spec::try_load_with(main_src, extra, cfg).unwrap_or_else(|e| panic!("failed to load spec: {e}\n{main_src}")))
}

fn speculate_layout_and_defs(base: &Arc<InterpModel>, no_materialize: bool) -> (Arc<Layout>, Vec<(DefId, Shape)>) {
    let hints = enc::hints(base);
    let defs = if no_materialize { Vec::new() } else { enc::materialize_candidates(base) };
    let budget = PrerunBudget { states: 200, time: Duration::from_secs(5), walk_depth: 20, settle: 0, workers: 1 };
    let pre = enc::prerun_shapes(base, budget, &hints, &defs, &|p: Prerun| (p.shapes, Vec::new()), None)
        .expect("prerun effects")
        .expect("prerun ok");
    let def_shapes: Vec<(DefId, Shape)> = defs.into_iter().zip(pre.defs).filter_map(|(d, s)| s.map(|s| (d, s))).collect();
    (Arc::new(Layout::new(pre.shapes)), def_shapes)
}

/// Lower every action, invariant, and action property of `base` under
/// `(layout, def_shapes)`, verify IR, run C codegen planning, and assert
/// zero boxed nodes, zero interpreter nodes, and zero host regions.
fn assert_zero_boxed_interp_and_regions(base: &Arc<InterpModel>, layout: &Arc<Layout>, def_shapes: &[(DefId, Shape)], label: &str) {
    let ip = base.ip.clone();
    let mut lw = Lowerer::with_typing(&ip, Typing::with_defs(layout.clone(), def_shapes));
    let init = lw.lower_init(base.init_expr()).unwrap_or_else(|e| panic!("{label}: Init not lowered: {}", e.0));
    let actions: Vec<_> = base
        .actions()
        .iter()
        .map(|a| Some(lw.lower_action(a).unwrap_or_else(|e| panic!("{label}: action {} not lowered: {}", a.name, e.0))))
        .collect();
    let invariants: Vec<_> = base.invariant_exprs().iter().zip(base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
    let aprops: Vec<_> =
        base.action_property_exprs().iter().zip(base.action_property_names()).map(|(e, n)| lw.lower_trans_pred(n, e)).collect();
    let typing = lw.into_typing();
    let verified = verify::Program::new(&typing, Some(&init), &actions, &invariants, &aprops).expect("valid lowered IR");

    for a in actions.iter().flatten() {
        let cov = Coverage::of_stmt(&a.body);
        assert!(cov.fully_typed(), "{label}: action {} has boxed={} interp={}:\n{a:#?}", a.name, cov.boxed, cov.interp);
    }
    for p in &invariants {
        let mut cov = Coverage::default();
        cov.expr(&p.body);
        assert!(cov.fully_typed(), "{label}: invariant {} has boxed={} interp={}:\n{p:#?}", p.name, cov.boxed, cov.interp);
    }
    for p in &aprops {
        let mut cov = Coverage::default();
        cov.expr(&p.body);
        assert!(cov.fully_typed(), "{label}: action property {} has boxed={} interp={}:\n{p:#?}", p.name, cov.boxed, cov.interp);
    }

    let refops = tlx_compile::exec::refops::RefOpTable::of(&verified);
    let plan = tlx_compile::native_plan::build_plan(&verified, refops.as_deref(), None);
    let _src = CGen::new(&verified).with_refops(refops).library(&plan, base.action_names(), base.invariant_names()).expect("C library");
    assert!(plan.native.init, "{label}: Init not native");
    assert!(plan.native.actions.iter().all(|&ok| ok), "{label}: actions not all native: {:?}", plan.native.actions);
    assert!(plan.native.invariants.iter().all(|&ok| ok), "{label}: invariants not all native: {:?}", plan.native.invariants);
    assert!(
        plan.native.action_properties.iter().all(|&ok| ok),
        "{label}: action properties not all native: {:?}",
        plan.native.action_properties
    );
    assert_eq!(
        plan.native.mixed, 0,
        "{label}: expected 0 host regions, got mixed={} (actions={:?}, invariants={:?}, aprops={:?})",
        plan.native.mixed, plan.native.mixed_actions, plan.native.mixed_invariants, plan.native.mixed_action_properties
    );
}

/// Run `base` end-to-end through `-interp` and every compiled backend
/// (`ir`, `c`, `jit`) in both normal and `TLX_PARANOID=1` modes.
fn assert_explore_all_backends_and_paranoid(
    base: &Arc<InterpModel>,
    layout: &Arc<Layout>,
    def_shapes: &[(DefId, Shape)],
    label: &str,
    expected_outcome: Option<&Outcome>,
) {
    base.ip.set_compatibility(true);
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(base.as_ref(), &opts);
    if let Some(want) = expected_outcome {
        assert_eq!(&interp.outcome, want, "{label}: unexpected interpreter outcome");
    }
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(base.clone(), layout.clone(), def_shapes.to_vec(), &settings);
            let compiled = explore(&model, &opts);
            assert_eq!(compiled.outcome, interp.outcome, "{label}: {backend} (paranoid={paranoid}) outcome mismatch");
            assert_eq!(compiled.stats.distinct, interp.stats.distinct, "{label}: {backend} (paranoid={paranoid}) distinct mismatch");
            assert_eq!(compiled.stats.generated, interp.stats.generated, "{label}: {backend} (paranoid={paranoid}) generated mismatch");
            assert_eq!(compiled.stats.depth, interp.stats.depth, "{label}: {backend} (paranoid={paranoid}) depth mismatch");
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Zero-region INSTANCE refinement action property with materialized `votes`
// ---------------------------------------------------------------------------

const VOTING_ABS: &str = r#"---- MODULE VotingAbs ----
EXTENDS Naturals
CONSTANTS Acceptor, Ballot, Value
VARIABLE votes

Init == votes = [a \in Acceptor |-> {}]

VoteForExplicit(a, b, v) ==
    /\ votes' = [votes EXCEPT ![a] = votes[a] \cup {<<b, v>>}]
    /\ votes'[a] = votes[a] \cup {<<b, v>>}

VoteForAt(a, b, v) ==
    /\ votes' = [votes EXCEPT ![a] = @ \cup {<<b, v>>}]

Next ==
    \E a \in Acceptor, b \in Ballot, v \in Value :
        VoteForExplicit(a, b, v) \/ VoteForAt(a, b, v)

Inv == \A a \in Acceptor : \A p \in votes[a] : p[1] \in Ballot /\ p[2] \in Value
vars == <<votes>>
Spec == Init /\ [][Next]_vars
===="#;

#[test]
fn instance_refinement_materialized_votes_lowers_with_zero_regions() {
    let main_src = module(
        "PaxosLikeRefinement",
        r#"EXTENDS Naturals
CONSTANTS Acceptor, Ballot, Value
VARIABLE msgs

Init == msgs = {}

Send1a(b) ==
    /\ [type |-> "1a", bal |-> b] \notin msgs
    /\ msgs' = msgs \cup {[type |-> "1a", bal |-> b]}

Send2a(a, b, v) ==
    /\ [type |-> "1a", bal |-> b] \in msgs
    /\ [type |-> "2a", acc |-> a, bal |-> b, val |-> v] \notin msgs
    /\ msgs' = msgs \cup {[type |-> "2a", acc |-> a, bal |-> b, val |-> v]}

Next ==
    \/ \E b \in Ballot : Send1a(b)
    \/ \E a \in Acceptor, b \in Ballot, v \in Value : Send2a(a, b, v)

votes ==
    [a \in Acceptor |->
        {<<m.bal, m.val>> : m \in {m \in msgs : m.type = "2a" /\ m.acc = a}}]

V == INSTANCE VotingAbs

Inv == V!Inv /\ (\A a \in Acceptor : [votes EXCEPT ![a] = votes[a] \cup {<<1, "v1">>}] # votes \/ <<1, "v1">> \in votes[a])
RefinementStep == [][V!Next]_V!vars
Spec == Init /\ [][Next]_msgs
"#,
    );
    let cfg = "CONSTANTS Acceptor = {a1, a2} Ballot = {1, 2} Value = {\"v1\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY RefinementStep\nCHECK_DEADLOCK FALSE\n";
    let base = load_spec(&main_src, &[VOTING_ABS], cfg);
    let (layout, def_shapes) = speculate_layout_and_defs(&base, false);

    assert!(
        def_shapes.iter().any(|(d, _)| &*base.ip.prog.defs[d.idx()].name == "votes"),
        "expected `votes` to be materialized, got def_shapes={:?}",
        def_shapes.iter().map(|(d, s)| (&*base.ip.prog.defs[d.idx()].name, s)).collect::<Vec<_>>()
    );

    assert_zero_boxed_interp_and_regions(&base, &layout, &def_shapes, "instance refinement materialized votes");
    assert_explore_all_backends_and_paranoid(&base, &layout, &def_shapes, "instance refinement materialized votes", Some(&Outcome::Ok));

    // Also verify the exact same refinement spec detects a real refinement
    // violation identically across all backends and TLX_PARANOID=1.
    let bad_src = module(
        "PaxosLikeRefinementViolation",
        r#"EXTENDS Naturals
CONSTANTS Acceptor, Ballot, Value
VARIABLE msgs

Init == msgs = {}

SendTwoVotes ==
    /\ msgs = {}
    /\ msgs' = {
        [type |-> "2a", acc |-> "a1", bal |-> 1, val |-> "v1"],
        [type |-> "2a", acc |-> "a2", bal |-> 1, val |-> "v1"]
       }

Next == SendTwoVotes \/ UNCHANGED msgs

votes ==
    [a \in Acceptor |->
        {<<m.bal, m.val>> : m \in {m \in msgs : m.type = "2a" /\ m.acc = a}}]

V == INSTANCE VotingAbs WITH Acceptor <- Acceptor, Ballot <- Ballot, Value <- Value, votes <- votes
RefinementStep == [][V!Next]_V!vars
"#,
    );
    let bad_cfg = "CONSTANTS Acceptor = {\"a1\", \"a2\"} Ballot = {1} Value = {\"v1\"}\nINIT Init\nNEXT Next\nPROPERTY RefinementStep\nCHECK_DEADLOCK FALSE\n";
    let bad_base = load_spec(&bad_src, &[VOTING_ABS], bad_cfg);
    let (bad_layout, bad_defs) = speculate_layout_and_defs(&bad_base, false);
    assert_zero_boxed_interp_and_regions(&bad_base, &bad_layout, &bad_defs, "instance refinement violation");
    assert_explore_all_backends_and_paranoid(
        &bad_base,
        &bad_layout,
        &bad_defs,
        "instance refinement violation",
        Some(&Outcome::ActionPropertyViolated("RefinementStep".into())),
    );
}

// ---------------------------------------------------------------------------
// 2. Syntactic perturbations: chained aliases, WITH, 3-tuples, non-materialized
// ---------------------------------------------------------------------------

const VOTING_TRIPLE: &str = r#"---- MODULE VotingTriple ----
EXTENDS Naturals
CONSTANTS Acceptor, Ballot, Value
VARIABLE ballots

Init == ballots = [a \in Acceptor |-> {}]

VoteTriple(a, b, v) ==
    /\ ballots' = [ballots EXCEPT ![a] = ballots[a] \cup {<<b, v, a>>}]
    /\ ballots' = [ballots EXCEPT ![a] = @ \cup {<<b, v, a>>}]

Next == \E a \in Acceptor, b \in Ballot, v \in Value : VoteTriple(a, b, v)
vars == <<ballots>>
===="#;

#[test]
fn syntactic_perturbations_chained_aliases_and_non_materialized_actions_lower_natively() {
    // Chained 0-ary aliases (Alias2 == Alias1 == rawVotes), explicit INSTANCE
    // WITH substitution, 3-tuple vote payloads, LET-cached 0-ary def (both
    // unprimed and primed), checked both with materialization AND without.
    let chained_src = module(
        "ChainedAliasRefinement",
        r#"EXTENDS Naturals
CONSTANTS Acceptor, Ballot, Value
VARIABLE msgs

Init == msgs = {}

Send(a, b, v) ==
    /\ [acc |-> a, bal |-> b, val |-> v] \notin msgs
    /\ msgs' = msgs \cup {[acc |-> a, bal |-> b, val |-> v]}

Next == \E a \in Acceptor, b \in Ballot, v \in Value : Send(a, b, v)

rawVotes ==
    [a \in Acceptor |-> {<<m.bal, m.val, m.acc>> : m \in {m \in msgs : m.acc = a}}]
Alias1 == rawVotes
Alias2 == Alias1

VT == INSTANCE VotingTriple WITH ballots <- Alias2

Inv ==
    LET localVotes == Alias2 IN
    \A a \in Acceptor :
        localVotes[a] = Alias1[a]
        /\ [localVotes EXCEPT ![a] = localVotes[a] \cup {<<1, "v1", a>>}][a] = Alias2[a] \cup {<<1, "v1", a>>}

RefinementProp == [][VT!Next]_VT!vars
PrimedLetProp ==
    [][
        LET lv == Alias2 IN
        \E a \in Acceptor, b \in Ballot, v \in Value :
            lv' = [lv EXCEPT ![a] = lv[a] \cup {<<b, v, a>>}]
    ]_Alias2
"#,
    );
    let chained_cfg = "CONSTANTS Acceptor = {a1, a2} Ballot = {1, 2} Value = {\"v1\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTIES RefinementProp PrimedLetProp\nCHECK_DEADLOCK FALSE\n";
    let chained_base = load_spec(&chained_src, &[VOTING_TRIPLE], chained_cfg);

    for no_mat in [false, true] {
        let (layout, def_shapes) = speculate_layout_and_defs(&chained_base, no_mat);
        let label = if no_mat { "chained aliases (non-materialized)" } else { "chained aliases (materialized)" };
        assert_zero_boxed_interp_and_regions(&chained_base, &layout, &def_shapes, label);
        assert_explore_all_backends_and_paranoid(&chained_base, &layout, &def_shapes, label, Some(&Outcome::Ok));
    }

    // Non-materialized 0-ary definitions used directly inside Next actions:
    // state-var alias, chained EXCEPT helper, set helper, and FnConstruct helper.
    let action_src = module(
        "NonMaterializedActionZeroAry",
        r#"EXTENDS Naturals
CONSTANTS Acceptor, Val
VARIABLES f, s, msgs

HelperF == f
HelperF2 == HelperF
HelperSet == s
HelperExcept == [HelperF EXCEPT !["a1"] = HelperF["a1"] \cup {1}]
HelperConstruct == [a \in Acceptor |-> {m.val : m \in {m \in msgs : m.acc = a}}]

Init ==
    /\ f = [a \in Acceptor |-> {}]
    /\ s = {}
    /\ msgs = {}

UpdateDirect ==
    \E a \in Acceptor, v \in Val :
        /\ v \notin HelperF2[a]
        /\ f' = [HelperF2 EXCEPT ![a] = HelperF2[a] \cup {v}]
        /\ s' = HelperSet \cup {v}
        /\ msgs' = msgs \cup {[acc |-> a, val |-> v]}

UpdateViaExceptHelper ==
    \E v \in Val :
        /\ v \notin HelperExcept["a2"]
        /\ f' = [HelperExcept EXCEPT !["a2"] = HelperExcept["a2"] \cup {v}]
        /\ s' = HelperSet \cup {v}
        /\ msgs' = msgs

UpdateViaConstructHelper ==
    \E a \in Acceptor, v \in Val :
        /\ v \notin HelperConstruct[a]
        /\ f' = [HelperConstruct EXCEPT ![a] = HelperConstruct[a] \cup {v}]
        /\ s' = HelperSet \cup {v}
        /\ msgs' = msgs \cup {[acc |-> a, val |-> v]}

Next == UpdateDirect \/ UpdateViaExceptHelper \/ UpdateViaConstructHelper
Inv == \A a \in Acceptor : HelperF2[a] \subseteq Val /\ HelperSet \subseteq Val
"#,
    );
    let action_cfg = "CONSTANTS Acceptor = {\"a1\", \"a2\"} Val = {1, 2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let action_base = load_spec(&action_src, &[], action_cfg);
    let (action_layout, action_defs) = speculate_layout_and_defs(&action_base, false);
    assert_zero_boxed_interp_and_regions(&action_base, &action_layout, &action_defs, "non-materialized action 0-ary helpers");
    assert_explore_all_backends_and_paranoid(
        &action_base,
        &action_layout,
        &action_defs,
        "non-materialized action 0-ary helpers",
        Some(&Outcome::Ok),
    );
}

// ---------------------------------------------------------------------------
// 3. Negative witness-preservation tests (`Value::Interval` and `LazySet`)
// ---------------------------------------------------------------------------

#[test]
fn zero_ary_interval_and_lazy_set_defs_preserve_exact_witnesses() {
    // 0-ary constant and state-level definitions returning `Value::Interval`
    // (`1..2`, `1..n`) or non-reducible `LazySet` (`SUBSET {1}`, `SUBSET s`)
    // MUST NOT be prematurely normalized into `Shape::Set` inside `EXCEPT`
    // where `ToString`, function-domain witnesses, or lazy enumeration
    // multiplicity observe the distinction.
    let witness_src = module(
        "ZeroAryWitnessPreservation",
        r#"EXTENDS Naturals, FiniteSets, TLC
VARIABLES f, g, n, s, pick

BadConstInterval == 1..2
BadDynInterval == 1..n
BadConstLazy == SUBSET {1}
BadStateLazy == SUBSET s
BadAliasInterval == BadDynInterval
BadAliasLazy == BadStateLazy

Init ==
    /\ f = [k \in 1..2 |-> {1, 2}]
    /\ g = [k \in 1..2 |-> {{}, {1}}]
    /\ n = 2
    /\ s = {1}
    /\ pick = {}

Next ==
    /\ n' = IF n = 2 THEN 3 ELSE 2
    /\ s' = IF s = {1} THEN {1, 2} ELSE {1}
    /\ f' = f
    /\ g' = g
    /\ pick' \in (([g EXCEPT ![1] = BadConstLazy])[1] \cup (SUBSET {2}))

InvIntervalWitness ==
    /\ ToString(([f EXCEPT ![1] = BadConstInterval])[1]) = "1..2"
    /\ ToString(([f EXCEPT ![1] = BadAliasInterval])[1]) = IF n = 2 THEN "1..2" ELSE "1..3"
    /\ ToString(DOMAIN [x \in ([f EXCEPT ![1] = BadAliasInterval])[1] |-> x]) = IF n = 2 THEN "1..2" ELSE "1..3"

InvLazyWitness ==
    /\ IsFiniteSet({q \in ([g EXCEPT ![1] = BadConstLazy])[1] : 1 \div 0 = 0})
    /\ IsFiniteSet({q \in ([g EXCEPT ![1] = BadAliasLazy])[1] : 1 \div 0 = 0})

PropWitness ==
    [][
        /\ ToString(([f EXCEPT ![1] = BadAliasInterval'])[1]) = IF n' = 2 THEN "1..2" ELSE "1..3"
        /\ IsFiniteSet({q \in ([g EXCEPT ![1] = BadAliasLazy'])[1] : 1 \div 0 = 0})
    ]_<<f, g, n, s, pick>>
"#,
    );
    let witness_cfg = "INIT Init\nNEXT Next\nINVARIANTS InvIntervalWitness InvLazyWitness\nPROPERTY PropWitness\nCHECK_DEADLOCK FALSE\n";
    let base = load_spec(&witness_src, &[], witness_cfg);
    let (layout, def_shapes) = speculate_layout_and_defs(&base, false);

    // Lazy-set 0-ary definitions must never be materialized into a fixed shape,
    // and any materialized interval definition must carry `SetWitness::Interval`
    // (never `SetWitness::Enumerated`).
    for bad_lazy in ["BadConstLazy", "BadStateLazy", "BadAliasLazy"] {
        assert!(
            !def_shapes.iter().any(|(d, _)| &*base.ip.prog.defs[d.idx()].name == bad_lazy),
            "{bad_lazy} must not be materialized into a fixed shape"
        );
    }
    for interval_def in ["BadConstInterval", "BadDynInterval", "BadAliasInterval"] {
        if let Some((_, shape)) = def_shapes.iter().find(|(d, _)| &*base.ip.prog.defs[d.idx()].name == interval_def) {
            assert!(
                matches!(shape, tlx_layout::Shape::Set { witness: tlx_layout::SetWitness::Interval, .. }),
                "{interval_def} must keep SetWitness::Interval, got {shape:?}"
            );
        }
    }

    assert_explore_all_backends_and_paranoid(&base, &layout, &def_shapes, "zero-ary witness preservation", Some(&Outcome::Ok));
    // Verify lazy `\cup` multiplicity was preserved (each state enumerates
    // `(SUBSET {1}) \cup (SUBSET {2})` with 4 items including duplicate `{}`,
    // not 3 deduplicated items).
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp_stats = explore(base.as_ref(), &opts).stats;
    assert_eq!(interp_stats.generated, 1 + interp_stats.distinct * 4, "expected duplicate lazy-union multiplicity");

    // Also test a function-domain comparability error that ONLY fires when
    // `1..2` keeps its `Value::Interval` witness (enumerated `{1, 2}` vs
    // interval `1..2` on `[x \in S |-> x]["non_int"]`): both interpreter and
    // compiled backends must agree on the exact error outcome.
    let dom_err_src = module(
        "ZeroAryIntervalDomainError",
        r#"EXTENDS Naturals
VARIABLES f, n
BadInterval == 1..n
Init == f = [k \in 1..1 |-> {1, 2}] /\ n = 2
Next == UNCHANGED <<f, n>>
Inv == ([x \in ([f EXCEPT ![1] = BadInterval])[1] |-> x]["k"]) = 1
"#,
    );
    let dom_err_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let err_base = load_spec(&dom_err_src, &[], dom_err_cfg);
    let (err_layout, err_defs) = speculate_layout_and_defs(&err_base, false);
    assert_explore_all_backends_and_paranoid(&err_base, &err_layout, &err_defs, "zero-ary interval domain error", None);
    let interp_res = explore(err_base.as_ref(), &Options { workers: 1, check_deadlock: false, ..Options::default() });
    assert!(matches!(interp_res.outcome, Outcome::Error(_)), "expected domain error, got {:?}", interp_res.outcome);
}

#[test]
fn recursive_zero_ary_cycle_terminates_cleanly_during_lowering() {
    // Direct, mutual, and branching 0-ary recursive definitions inside EXCEPT
    // must terminate in O(1) during lazy-preservation analysis (never looping
    // or blowing up exponentially) and leave the expression safely delegated.
    let cycle_src = module(
        "ZeroAryRecursiveCycle",
        r#"EXTENDS Naturals
VARIABLES f, flag

RECURSIVE Loop
Loop == Loop

RECURSIVE Ping, Pong
Ping == IF flag = 0 THEN Pong ELSE Pong
Pong == IF flag = 1 THEN Ping ELSE Ping

Init == f = [k \in 1..1 |-> {1}] /\ flag = 0
Next == UNCHANGED <<f, flag>>

InvDirect == (flag = 1) => ([f EXCEPT ![1] = Loop] = f)
InvMutual == (flag = 1) => ([f EXCEPT ![1] = Ping] = f)
InvFnApp == (flag = 1) => ([f EXCEPT ![1] = Loop[1] \cup {1}] = f)
"#,
    );
    let cycle_cfg = "INIT Init\nNEXT Next\nINVARIANTS InvDirect InvMutual InvFnApp\nCHECK_DEADLOCK FALSE\n";
    let base = load_spec(&cycle_src, &[], cycle_cfg);
    let (layout, def_shapes) = speculate_layout_and_defs(&base, false);

    // Lowering must finish quickly and produce valid IR.
    let ip = base.ip.clone();
    let mut lw = Lowerer::with_typing(&ip, Typing::with_defs(layout.clone(), &def_shapes));
    let init = lw.lower_init(base.init_expr()).expect("Init lowers");
    let actions: Vec<_> = base.actions().iter().map(|a| lw.lower_action(a).ok()).collect();
    let invariants: Vec<_> = base.invariant_exprs().iter().zip(base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
    let typing = lw.into_typing();
    verify::Program::new(&typing, Some(&init), &actions, &invariants, &[]).expect("valid lowered IR");

    assert_explore_all_backends_and_paranoid(&base, &layout, &def_shapes, "recursive zero-ary cycle", Some(&Outcome::Ok));
}

// ---------------------------------------------------------------------------
// 4. Guarded fallible `def_sid` materialization, transactional probes, and
//    depth-bounded nested fold unrolling
// ---------------------------------------------------------------------------

fn def_id_by_name(base: &InterpModel, name: &str) -> DefId {
    let idx = base.ip.prog.defs.iter().position(|d| &*d.name == name).unwrap_or_else(|| panic!("definition `{name}` not found"));
    DefId(idx as u32)
}

fn contains_div(e: &tlx_compile::ir::Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::IntBin(tlx_compile::ir::IntOp::DivFloor | tlx_compile::ir::IntOp::DivNat, _, _));
    if !found {
        e.for_each_child(&mut |c| found |= contains_div(c));
    }
    found
}

fn root_lets_contain_div(mut e: &tlx_compile::ir::Expr) -> bool {
    while let ExprKind::Let { value, body, .. } = &*e.kind {
        if contains_div(value) {
            return true;
        }
        e = body;
    }
    false
}

#[test]
fn guarded_fallible_materialized_def_stays_native_without_root_hoist_bailout() {
    // Pre-run visits only `x \in {1, 2}` (`HelperRec == [q |-> 10 \div x]`
    // inferred as a record shape, and `Helper == 10 \div x` registered as
    // `Shape::Int { lo: 5, hi: 10 }`), then full exploration reaches `x = 0`.
    // Every short-circuiting / conditional guard must keep fallible `def_sid`
    // helpers inline rather than hoisting `10 \div x` to predicate root,
    // yielding zero `Fail` bailouts on `x = 0` and full native execution across
    // closure/JIT/C.
    let src = module(
        "GuardedFallibleMaterialize",
        r#"EXTENDS Integers
VARIABLES x, y

Helper == 10 \div x
HelperRec == [q |-> 10 \div x]
TotalHelper == x + 5
TotalRec == [q |-> x + 5]
OpThunk(a) == IF x = 0 THEN TRUE ELSE (a >= 5 /\ a <= 10)

Init == x = 1 /\ y = 5
Next ==
    \/ (x = 1 /\ x' = 2 /\ y' = 5)
    \/ (x = 2 /\ x' = 0 /\ y' = 5)
    \/ (x = 0 /\ UNCHANGED <<x, y>>)

InvOr == (x = 0) \/ (Helper >= 5 /\ HelperRec.q >= 5)
InvIf == IF x = 0 THEN TRUE ELSE (Helper >= 5 /\ HelperRec.q >= 5)
InvImplies == (x # 0) => (Helper >= 5 /\ HelperRec.q >= 5)
InvCase == CASE x = 0 -> TRUE [] OTHER -> (Helper >= 5 /\ HelperRec.q >= 5)
InvAnd == ~((x # 0) /\ (Helper < 5 \/ HelperRec.q < 5))
InvIfInto == (IF x = 0 THEN y ELSE Helper) = (IF x = 0 THEN 5 ELSE 10 \div x)
InvCaseInto == (CASE x = 0 -> y [] OTHER -> Helper) = (IF x = 0 THEN 5 ELSE 10 \div x)
InvMemberIf == y \in (IF x = 0 THEN {5} ELSE {Helper, 5})
InvThunk == OpThunk(Helper)
InvQuant == \A k \in 1..x : Helper >= 5 /\ HelperRec.q >= 5
InvTotalGuarded == (x = 0) \/ (TotalHelper >= 5 /\ TotalRec.q <= 10)
PropPrimed == [][(x' = 0) \/ (Helper' >= 5 /\ HelperRec'.q >= 5)]_<<x, y>>
"#,
    );
    let cfg = "\
INIT Init
NEXT Next
INVARIANTS InvOr InvIf InvImplies InvCase InvAnd InvIfInto InvCaseInto InvMemberIf InvThunk InvQuant InvTotalGuarded
PROPERTY PropPrimed
CHECK_DEADLOCK FALSE
";
    let base = load_spec(&src, &[], cfg);

    // Confirm a bounded pre-run over `{x = 1, x = 2}` actually infers
    // `HelperRec` and `TotalRec` as materialized container shapes.
    let hints = enc::hints(&base);
    let defs = enc::materialize_candidates(&base);
    let pre = enc::prerun_shapes(
        &base,
        PrerunBudget { states: 2, time: Duration::from_secs(5), walk_depth: 0, settle: 0, workers: 1 },
        &hints,
        &defs,
        &|p: Prerun| (p.shapes, Vec::new()),
        None,
    )
    .expect("prerun effects")
    .expect("prerun ok");
    let prerun_defs: Vec<(DefId, Shape)> = defs.into_iter().zip(pre.defs).filter_map(|(d, s)| s.map(|s| (d, s))).collect();
    let helper_id = def_id_by_name(&base, "Helper");
    let helper_rec_id = def_id_by_name(&base, "HelperRec");
    let total_id = def_id_by_name(&base, "TotalHelper");
    let total_rec_id = def_id_by_name(&base, "TotalRec");
    let helper_rec_shape = prerun_defs
        .iter()
        .find_map(|(d, s)| (*d == helper_rec_id).then(|| s.clone()))
        .unwrap_or_else(|| panic!("expected prerun to infer HelperRec, got {prerun_defs:?}"));
    let total_rec_shape = prerun_defs
        .iter()
        .find_map(|(d, s)| (*d == total_rec_id).then(|| s.clone()))
        .unwrap_or_else(|| panic!("expected prerun to infer TotalRec, got {prerun_defs:?}"));

    // Widen `x` to cover `0..2` while retaining `Helper: Int[5..10]`,
    // `HelperRec`, `TotalHelper: Int[5..7]`, and `TotalRec` in `def_shapes`.
    let shapes = vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 5, hi: 10 }];
    let layout = Arc::new(Layout::new(shapes.clone()));
    let def_shapes = vec![
        (helper_id, Shape::Int { lo: 5, hi: 10 }),
        (helper_rec_id, helper_rec_shape.clone()),
        (total_id, Shape::Int { lo: 5, hi: 7 }),
        (total_rec_id, total_rec_shape.clone()),
    ];

    // All invariants and action properties must stay 100% native with 0 host
    // regions, 0 boxed nodes, and 0 interpreter nodes.
    assert_zero_boxed_interp_and_regions(&base, &layout, &def_shapes, "guarded fallible def_sid");

    // Verify `TotalHelper` / `TotalRec` STILL materialize (`Let` at predicate
    // root) while `Helper` / `HelperRec` (`10 \div x`) are NEVER hoisted into
    // any predicate-root `Let` binding.
    let mut lw = Lowerer::with_typing(&base.ip, Typing::with_defs(layout.clone(), &def_shapes));
    for (e, n) in base.invariant_exprs().iter().zip(base.invariant_names()) {
        let p = lw.lower_pred(n, e);
        if n == "InvTotalGuarded" {
            assert!(
                matches!(&*p.body.kind, ExprKind::Let { .. }),
                "total guarded def_sid `TotalHelper`/`TotalRec` should still materialize at root: {:#?}",
                p.body
            );
        } else {
            assert!(
                !root_lets_contain_div(&p.body),
                "fallible guarded def_sid `Helper`/`HelperRec` must not hoist to root of {n}: {:#?}",
                p.body
            );
        }
    }

    // Differential harness across closure IR and native C on ALL reachable
    // states (including `x = 0`): assert 0 `Fail` bailouts and 0 unsupported!
    let h = Harness::with_defs(&src, cfg, shapes, &def_shapes);
    assert!(h.not_native().is_empty(), "expected all native, got {:?}", h.not_native());
    let rep = h.run_reachable(100);
    rep.assert_ok("guarded fallible def_sid reachable");
    let (ir, native) = rep.totals();
    assert_eq!(ir.bailout, 0, "expected 0 IR Fail bailouts on x=0: {}", rep.render());
    assert_eq!(native.bailout, 0, "expected 0 native Fail bailouts on x=0: {}", rep.render());
    assert_eq!(ir.unsupported, 0, "expected 0 IR unsupported: {}", rep.render());
    assert_eq!(native.unsupported, 0, "expected 0 native unsupported: {}", rep.render());
    assert!(ir.agree > 0 && native.agree > 0, "expected checks to run: {}", rep.render());

    // End-to-end exploration across `-interp`, closure IR, Cranelift JIT, C,
    // and `TLX_PARANOID=1`.
    assert_explore_all_backends_and_paranoid(&base, &layout, &def_shapes, "guarded fallible def_sid", Some(&Outcome::Ok));
}

#[test]
fn empty_domain_mapped_set_union_and_select_seq_do_not_hoist_fallible_helpers() {
    // Regression for empty-domain `{Bucket : i \in S}` membership probes
    // (`mapped_images_comparable`), `UNION {Bucket : i \in S}` (inferred and
    // destination-typed `big_union_set_map`), and `SelectSeq` over an empty
    // sequence: `Bucket == {10 \div x}` inferred as an enumerated bitset on
    // `x \in {1, 2}` must NOT hoist to predicate root when `S = {}` / `seq = <<>>`
    // at `x = 0`, keeping 0 `Fail` bailouts and 100% native execution.
    let src = module(
        "EmptyDomainMappedUnion",
        r#"EXTENDS Integers, Sequences, FiniteSets
VARIABLES x, y, S, seq

Bucket == {10 \div x}

Init == x = 1 /\ y = {7} /\ S = {1} /\ seq = <<10>>
Next ==
    \/ (x = 1 /\ x' = 2 /\ y' = {7} /\ S' = {1} /\ seq' = <<5>>)
    \/ (x = 2 /\ x' = 0 /\ y' = {7} /\ S' = {} /\ seq' = <<>>)
    \/ (x = 0 /\ UNCHANGED <<x, y, S, seq>>)

InvNotInMapSet == y \notin {Bucket : i \in S}
InvNotInMapSeq == y \notin {Bucket : i \in 1..Len(seq)}
InvUnionInferred == Cardinality(UNION {Bucket : i \in S}) <= 1
InvUnionDest == (UNION {Bucket : i \in S}) = (IF x = 0 THEN {} ELSE {10 \div x})
InvSelectSeq == SelectSeq(seq, LAMBDA e: e \in Bucket) = seq
"#,
    );
    let cfg = "\
INIT Init
NEXT Next
INVARIANTS InvNotInMapSet InvNotInMapSeq InvUnionInferred InvUnionDest InvSelectSeq
CHECK_DEADLOCK FALSE
";
    let base = load_spec(&src, &[], cfg);

    // Bounded pre-run over `{x = 1, x = 2}` infers `Bucket` as an enumerated
    // bitset `Shape::Set`.
    let hints = enc::hints(&base);
    let defs = enc::materialize_candidates(&base);
    let pre = enc::prerun_shapes(
        &base,
        PrerunBudget { states: 2, time: Duration::from_secs(5), walk_depth: 0, settle: 0, workers: 1 },
        &hints,
        &defs,
        &|p: Prerun| (p.shapes, Vec::new()),
        None,
    )
    .expect("prerun effects")
    .expect("prerun ok");
    let prerun_defs: Vec<(DefId, Shape)> = defs.into_iter().zip(pre.defs).filter_map(|(d, s)| s.map(|s| (d, s))).collect();
    let bucket_id = def_id_by_name(&base, "Bucket");
    let bucket_shape = prerun_defs
        .iter()
        .find_map(|(d, s)| (*d == bucket_id).then(|| s.clone()))
        .unwrap_or_else(|| panic!("expected prerun to infer Bucket bitset shape, got {prerun_defs:?}"));
    assert!(
        matches!(bucket_shape, Shape::Set { witness: tlx_layout::SetWitness::Enumerated, .. }),
        "expected enumerated bitset for Bucket, got {bucket_shape:?}"
    );

    let shapes = vec![
        Shape::Int { lo: 0, hi: 2 },
        Shape::Set { elem: Box::new(Shape::Int { lo: 5, hi: 10 }), max_card: 6, witness: tlx_layout::SetWitness::Enumerated },
        Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 1 }), max_card: 1, witness: tlx_layout::SetWitness::Enumerated },
        Shape::Seq { elem: Box::new(Shape::Int { lo: 5, hi: 10 }), max_len: 1 },
    ];
    let layout = Arc::new(Layout::new(shapes.clone()));
    let def_shapes = vec![(bucket_id, bucket_shape.clone())];

    assert_zero_boxed_interp_and_regions(&base, &layout, &def_shapes, "empty-domain mapped set / union / SelectSeq");

    let mut lw = Lowerer::with_typing(&base.ip, Typing::with_defs(layout.clone(), &def_shapes));
    for (e, n) in base.invariant_exprs().iter().zip(base.invariant_names()) {
        let p = lw.lower_pred(n, e);
        assert!(!root_lets_contain_div(&p.body), "fallible `Bucket` must not hoist to predicate root of {n}: {:#?}", p.body);
    }

    let h = Harness::with_defs(&src, cfg, shapes, &def_shapes);
    assert!(h.not_native().is_empty(), "expected all native, got {:?}", h.not_native());
    let rep = h.run_reachable(100);
    rep.assert_ok("empty-domain mapped set / union / SelectSeq reachable");
    let (ir, native) = rep.totals();
    assert_eq!(ir.bailout, 0, "expected 0 IR Fail bailouts on x=0: {}", rep.render());
    assert_eq!(native.bailout, 0, "expected 0 native Fail bailouts on x=0: {}", rep.render());
    assert_eq!(ir.unsupported, 0, "expected 0 IR unsupported: {}", rep.render());
    assert_eq!(native.unsupported, 0, "expected 0 native unsupported: {}", rep.render());
    assert!(ir.agree > 0 && native.agree > 0, "expected checks to run: {}", rep.render());

    assert_explore_all_backends_and_paranoid(
        &base,
        &layout,
        &def_shapes,
        "empty-domain mapped set / union / SelectSeq",
        Some(&Outcome::Ok),
    );
}

#[test]
fn declined_speculative_probes_rollback_mat_and_expr_unwind() {
    // Part A: Declined `MapThenFoldSet` (unboxed `Ty::Int` probe and >64 elems)
    // and declined `CHOOSE f \in [1..n -> S] : IsInjective(f)` (`cap > 64`)
    // referencing a fallible `def_sid` helper inside both static-FALSE and
    // runtime-FALSE guards must not leak `Bad` into `Frame::mat`.
    let src = module(
        "DeclinedSpeculativeProbes",
        r#"EXTENDS Integers, Sequences, Folds, Functions
VARIABLE x

Bad == 10 \div x
BadZero == 10 \div 0
Add(a, b) == a + b
MinChoose(S) == CHOOSE e \in S : TRUE

Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = 0)

InvFoldInt ==
    IF FALSE THEN MapThenFoldSet(Add, 0, LAMBDA i: BadZero + i, MinChoose, 1..3) = 0
    ELSE IF x = 0 THEN TRUE
    ELSE MapThenFoldSet(Add, 0, LAMBDA i: Bad + i, MinChoose, 1..3) > 0

InvFoldOverCap ==
    IF x = 0 THEN TRUE
    ELSE MapThenFoldSet(Add, 0, LAMBDA i: Bad + i, MinChoose, 1..70) > 0

InvChooseOverCap ==
    IF FALSE THEN (CHOOSE f \in [1..2 -> (1..70)] : IsInjective(f))[1] = BadZero
    ELSE IF x = 0 THEN TRUE
    ELSE (CHOOSE f \in [1..2 -> (1..70)] : IsInjective(f))[1] + Bad > 0
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS InvFoldInt InvFoldOverCap InvChooseOverCap\nCHECK_DEADLOCK FALSE\n";
    let base = load_spec(&src, &[], cfg);
    let bad_id = def_id_by_name(&base, "Bad");
    let bad_zero_id = def_id_by_name(&base, "BadZero");
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1 }]));
    let def_shapes = vec![(bad_id, Shape::Int { lo: 1, hi: 10 }), (bad_zero_id, Shape::Int { lo: 1, hi: 10 })];

    let mut lw = Lowerer::with_typing(&base.ip, Typing::with_defs(layout.clone(), &def_shapes));
    for (e, n) in base.invariant_exprs().iter().zip(base.invariant_names()) {
        let p = lw.lower_pred(n, e);
        assert!(
            !matches!(&*p.body.kind, ExprKind::Let { .. }),
            "declined speculative probe must not retain Bad/BadZero in root mat of {n}: {:#?}",
            p.body
        );
    }
    assert_explore_all_backends_and_paranoid(&base, &layout, &def_shapes, "declined speculative probes", Some(&Outcome::Ok));

    // Part B: Speculative `quant_expr_plain` unroll exceeding `EXPR_CALL_BUDGET`
    // under an outer quantifier binder (`LBind::Ir`) must restore `FrameMark`
    // and clear `expr_unwind`, returning `plain` cleanly with zero
    // `debug_assert!(!self.expr_unwind)` panic.
    let unwind_src = module(
        "QuantUnrollBudgetRollback",
        r#"EXTENDS Integers
VARIABLE x

B0(a, b) == a + b
B1(a, b) == B0(a, b) + B0(a, b)
B2(a, b) == B1(a, b) + B1(a, b)
B3(a, b) == B2(a, b) + B2(a, b)
B4(a, b) == B3(a, b) + B3(a, b)
B5(a, b) == B4(a, b) + B4(a, b)
B6(a, b) == B5(a, b) + B5(a, b)
B7(a, b) == B6(a, b) + B6(a, b)
B8(a, b) == B7(a, b) + B7(a, b)
B9(a, b) == B8(a, b) + B8(a, b)

Check(k) == \A i \in 1..8 : \A j \in 1..i : B9(k, j) >= 0

Init == x = 1
Next == x' = x
Inv == \A k \in {x} : Check(k)
"#,
    );
    let unwind_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let unwind_base = load_spec(&unwind_src, &[], unwind_cfg);
    let unwind_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 1, hi: 2 }]));

    let mut lw = Lowerer::with_typing(&unwind_base.ip, Typing::new(unwind_layout.clone()));
    let invs: Vec<_> = unwind_base.invariant_exprs().iter().zip(unwind_base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
    let typing = lw.into_typing();
    verify::Program::new(&typing, None, &[], &invs, &[]).expect("valid IR after rolled-back quant unroll");
    assert_explore_all_backends_and_paranoid(&unwind_base, &unwind_layout, &[], "quant unroll budget rollback", Some(&Outcome::Ok));
}

#[test]
fn three_deep_nested_folds_compile_and_check_within_bound() {
    // 3-deep nested `FoldSeq`, `FoldFunction`, and `MapThenFoldSet` over
    // 40-element sequences/functions must stay bounded (no 40^3 unroll hang),
    // compile and check well under 2s, and agree across all tiers + paranoid.
    let src = module(
        "NestedFoldBounds",
        r#"EXTENDS Integers, Sequences, SequencesExt, Functions, Folds
VARIABLES s, f

Seq40 == [i \in 1..40 |-> 1]
Fcn40 == [i \in 1..40 |-> 1]
MinChoose(S) == CHOOSE e \in S : TRUE

Init == s = Seq40 /\ f = Fcn40
Next == UNCHANGED <<s, f>>

InvNestedFoldSeq ==
    FoldSeq(
        LAMBDA a, acc1:
            acc1 + FoldSeq(
                LAMBDA b, acc2:
                    acc2 + FoldSeq(LAMBDA c, acc3: acc3 + c, 0, s),
                0,
                s),
        0,
        s) = 64000

InvNestedFoldFunction ==
    FoldFunction(
        LAMBDA a, acc1:
            acc1 + FoldFunction(
                LAMBDA b, acc2:
                    acc2 + FoldFunction(LAMBDA c, acc3: acc3 + c, 0, f),
                0,
                f),
        0,
        f) = 64000

InvNestedMixed ==
    MapThenFoldSet(
        LAMBDA a, acc1: acc1 + a,
        0,
        LAMBDA i:
            FoldFunction(
                LAMBDA b, acc2:
                    acc2 + FoldSeq(LAMBDA c, acc3: acc3 + c, 0, s),
                0,
                f),
        MinChoose,
        1..Len(s)) = 64000
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS InvNestedFoldSeq InvNestedFoldFunction InvNestedMixed\nCHECK_DEADLOCK FALSE\n";
    let base = load_spec(&src, &[], cfg);
    let (layout, def_shapes) = speculate_layout_and_defs(&base, false);

    let start = Instant::now();
    let mut lw = Lowerer::with_typing(&base.ip, Typing::with_defs(layout.clone(), &def_shapes));
    let init = lw.lower_init(base.init_expr()).expect("Init lowers");
    let actions: Vec<_> = base.actions().iter().map(|a| lw.lower_action(a).ok()).collect();
    let invariants: Vec<_> = base.invariant_exprs().iter().zip(base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
    let typing = lw.into_typing();
    verify::Program::new(&typing, Some(&init), &actions, &invariants, &[]).expect("valid IR for nested folds");
    let lower_elapsed = start.elapsed();
    assert!(lower_elapsed < Duration::from_secs(2), "3-deep 40-element nested folds took {lower_elapsed:?} to lower (expected < 2s)");

    // Verify full execution across `-interp`, closure IR, JIT, C, and
    // `TLX_PARANOID=1` agrees on `Outcome::Ok`.
    assert_explore_all_backends_and_paranoid(&base, &layout, &def_shapes, "3-deep nested folds", Some(&Outcome::Ok));
}

#[test]
fn except_guards_prevent_hoisting_fallible_0ary_defs_and_root_blocks_volatile_and_strings() {
    use tlx_layout::Shape;

    // 1. Fallible 0-ary `def_sid` (`Bad == <<1 \div x>>`) inside conditional EXCEPT
    //    across Sequence (`seq_except`), Dense Map (`map_except`), Sorted Map
    //    (`sorted_map_except`), Dynamic Fixed-Domain Function (`except_at` `Sel::Index`),
    //    Product-Domain Function (`except_product`), Union of Records (`except_union`),
    //    and Nested (`[f EXCEPT ![present][absent] = Bad[1]]`).
    //    When the key is absent at `x = 0`, `Bad` must NOT be hoisted to predicate root.
    let except_src = module(
        "ExceptGuardedMat",
        r#"EXTENDS Integers, Sequences, TLC
VARIABLES x, s, dm, sm, fcn, pfcn, u, nested
Bad == <<1 \div x>>

Init ==
    /\ x = 1
    /\ s = <<1>>
    /\ dm = (1 :> 1)
    /\ sm = (1 :> 1)
    /\ fcn = [i \in 1..2 |-> 1]
    /\ pfcn = [p \in {1, 2} \X {1, 2} |-> 1]
    /\ u = [a |-> 1]
    /\ nested = [k |-> <<1>>]

Next ==
    \/ /\ x = 1
       /\ x' = 0
       /\ s' = <<>>
       /\ dm' = (2 :> 1)
       /\ sm' = (2000 :> 1)
       /\ fcn' = fcn
       /\ pfcn' = pfcn
       /\ u' = [b |-> 2]
       /\ nested' = [k |-> <<>>]
    \/ /\ x = 0
       /\ UNCHANGED <<x, s, dm, sm, fcn, pfcn, u, nested>>

InvSeq == [s EXCEPT ![1] = Bad[1]] = s
InvDenseMap == [dm EXCEPT ![1] = Bad[1]] = dm
InvSortedMap == [sm EXCEPT ![1] = Bad[1]] = sm
InvFcnDyn == [fcn EXCEPT ![x] = Bad[1]] = fcn
InvProduct == [pfcn EXCEPT ![x, 1] = Bad[1]] = pfcn
InvUnion == [u EXCEPT !.a = Bad[1]] = u
InvNested == [nested EXCEPT !.k[1] = Bad[1]] = nested
"#,
    );
    let except_cfg = "INIT Init\nNEXT Next\n\
INVARIANTS InvSeq InvDenseMap InvSortedMap InvFcnDyn InvProduct InvUnion InvNested\n\
CHECK_DEADLOCK FALSE\n";
    let base = load_spec(&except_src, &[], except_cfg);
    let (_, mut def_shapes) = speculate_layout_and_defs(&base, false);
    let bad_def = DefId(base.ip.prog.defs.iter().position(|d| &*d.name == "Bad").expect("Bad def") as u32);
    // Ensure `Bad` is explicitly registered in `def_sid` with a concrete tuple shape
    // (as happens when a pre-run only visits `x = 1` before BFS reaches `x = 0`).
    let bad_shape = Shape::Tuple(vec![Shape::Int { lo: 1, hi: 1 }].into());
    if !def_shapes.iter().any(|(d, _)| *d == bad_def) {
        def_shapes.push((bad_def, bad_shape));
    }
    // Build a layout matching all shapes (`Seq`, dense `Map`, sorted `Map`,
    // fixed `Fcn`, product `Fcn`, `Union` of records, nested record-of-seq).
    let (layout, _) = speculate_layout_and_defs(&base, true);
    assert_explore_all_backends_and_paranoid(&base, &layout, &def_shapes, "conditional EXCEPT guarded materialization", Some(&Outcome::Ok));

    // Also test `Shape::Ref` (`ref_except_path`) with `Bad` in `def_sid`.
    let store = tlx_layout::store::StoreRef::new(1 << 16);
    let ref_layout = Arc::new(Layout::new(vec![
        Shape::Int { lo: 0, hi: 1 },
        Shape::Ref(store.clone()),
        Shape::Ref(store.clone()),
        Shape::Ref(store.clone()),
        Shape::Ref(store.clone()),
        Shape::Ref(store.clone()),
        Shape::Ref(store.clone()),
        Shape::Ref(store),
    ]));
    assert_explore_all_backends_and_paranoid(
        &base,
        &ref_layout,
        &def_shapes,
        "Shape::Ref EXCEPT guarded materialization",
        Some(&Outcome::Ok),
    );

    // Negative control: when the key IS present at `x = 0`, `Bad[1]` must still run and error.
    let present_src = module(
        "ExceptPresentErrors",
        r#"EXTENDS Integers, Sequences
VARIABLES x, s
Bad == <<1 \div x>>
Init == x = 1 /\ s = <<1>>
Next == x' = 0 /\ s' = <<1>>
Inv == [s EXCEPT ![1] = Bad[1]] = s
"#,
    );
    let present_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let present_base = load_spec(&present_src, &[], present_cfg);
    let present_bad = DefId(present_base.ip.prog.defs.iter().position(|d| &*d.name == "Bad").expect("Bad def") as u32);
    let present_layout =
        Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1 }, Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 1 }), max_len: 1 }]));
    let present_defs = vec![(present_bad, Shape::Tuple(vec![Shape::Int { lo: 1, hi: 1 }].into()))];
    let rep = explore(present_base.as_ref(), &Options { workers: 1, check_deadlock: false, ..Options::default() });
    assert!(matches!(rep.outcome, Outcome::Error(_)), "expected div-by-zero when key is present, got {:?}", rep.outcome);
    assert_explore_all_backends_and_paranoid(
        &present_base,
        &present_layout,
        &present_defs,
        "present EXCEPT still errors",
        Some(&rep.outcome),
    );

    // 2. Volatile (`TLCSet`) and string-creating (`ToString`) 0-ary `def_sid`s
    //    must NEVER be hoisted/deduplicated even at predicate root (`in_guarded_branch == false`).
    let vol_src = module(
        "RootVolatileAndStringMat",
        r#"EXTENDS Integers, SequencesExt, TLC
VARIABLE x
Vol == IF TLCSet(1, TLCGet(1) + 1) THEN TLCGet(1) ELSE 0
StrDef == ToString(x + 71001)
Init == TLCSet(1, 0) /\ x = 1
Next == x' = x
InvVolRootDistinct == (Vol + 1) = Vol
InvVolCount ==
    /\ TLCSet(1, 0)
    /\ Vol = 1
    /\ Vol = 2
    /\ TLCGet(1) = 2
InvStrRoot == SetToSeq({ToString(x + 72002), StrDef})[1] = ToString(x + 72002)
"#,
    );
    let vol_cfg = "INIT Init\nNEXT Next\nINVARIANTS InvVolRootDistinct InvVolCount InvStrRoot\nCHECK_DEADLOCK FALSE\n";
    let vol_base = load_spec(&vol_src, &[], vol_cfg);
    let vol_def = DefId(vol_base.ip.prog.defs.iter().position(|d| &*d.name == "Vol").expect("Vol def") as u32);
    let str_def = DefId(vol_base.ip.prog.defs.iter().position(|d| &*d.name == "StrDef").expect("StrDef def") as u32);
    let vol_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 1, hi: 1 }]));
    let vol_defs =
        vec![(vol_def, Shape::Int { lo: 0, hi: 100 }), (str_def, Shape::Atom(vec![tlx_value::Value::str("placeholder")].into()))];

    // Confirm `Lowerer::lower_pred` does NOT hoist `Vol` or `StrDef` into root `Let` bindings
    // (a root `Let` around `InvVolRootDistinct` or `InvStrRoot` would deduplicate or reorder them).
    let mut lw = Lowerer::with_typing(&vol_base.ip, Typing::with_defs(vol_layout.clone(), &vol_defs));
    for (e, n) in vol_base.invariant_exprs().iter().zip(vol_base.invariant_names()) {
        let pred = lw.lower_pred(n, e);
        assert!(
            !matches!(&*pred.body.kind, ExprKind::Let { .. }),
            "{n}: volatile/string-creating 0-ary def must not be hoisted to root Let: {:?}",
            pred.body
        );
    }

    assert_explore_all_backends_and_paranoid(
        &vol_base,
        &vol_layout,
        &vol_defs,
        "root volatile and string-creating def materialization",
        Some(&Outcome::Ok),
    );
}

#[test]
fn nested_except_evaluates_all_keys_eagerly_once_while_guarding_rhs() {
    use tlx_layout::Shape;

    // 1. Exact nested-key error regression: `Key == Head(q)` in `[s EXCEPT ![1][Key] = 1]`
    //    must still be evaluated eagerly even when `s = <<>>` (outer key `1` absent),
    //    raising `ApplyEmptySeq` identically across `-interp`, IR, JIT, C, and `TLX_PARANOID=1`.
    let key_src = module(
        "NestedExceptEagerKey",
        r#"EXTENDS Integers, Sequences
VARIABLES s, q
Key == Head(q)
Init == s = << <<1>> >> /\ q = <<1>>
Next == s' = <<>> /\ q' = <<>>
Inv == [s EXCEPT ![1][Key] = 1] = s
"#,
    );
    let key_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let key_base = load_spec(&key_src, &[], key_cfg);
    let key_def = DefId(key_base.ip.prog.defs.iter().position(|d| &*d.name == "Key").expect("Key def") as u32);
    let int12 = Shape::Int { lo: 1, hi: 2 };
    let seq1 = Shape::Seq { elem: Box::new(int12.clone()), max_len: 1 };
    let key_layout = Arc::new(Layout::new(vec![Shape::Seq { elem: Box::new(seq1.clone()), max_len: 1 }, seq1]));
    let key_defs = vec![(key_def, int12)];
    let interp_rep = explore(key_base.as_ref(), &Options { workers: 1, check_deadlock: false, ..Options::default() });
    assert!(matches!(interp_rep.outcome, Outcome::Error(_)), "expected ApplyEmptySeq, got {:?}", interp_rep.outcome);
    assert_explore_all_backends_and_paranoid(
        &key_base,
        &key_layout,
        &key_defs,
        "nested EXCEPT eager key evaluation (def_sid)",
        Some(&interp_rep.outcome),
    );

    // 2. Eager nested-key error across all encoded container families (inline `Head(q)`
    //    under absent outer key: Seq, Dense Map, Sorted Map, Dynamic Fcn, Product Fcn,
    //    Union of Records, and statically absent Record field).
    for (label, inv_expr) in [
        ("seq nested key", "[s EXCEPT ![1][Head(q)] = 1] = s"),
        ("dense map nested key", "[dm EXCEPT ![1][Head(q)] = 1] = dm"),
        ("sorted map nested key", "[sm EXCEPT ![1][Head(q)] = 1] = sm"),
        ("dynamic fcn nested key", "[fcn EXCEPT ![x][Head(q)] = 1] = fcn"),
        ("product fcn nested key", "[pfcn EXCEPT ![x, 1][Head(q)] = 1] = pfcn"),
        ("union nested key", "[u EXCEPT !.a[Head(q)] = 1] = u"),
        ("static absent record nested key", "[rec EXCEPT !.missing[Head(q)] = 1] = rec"),
    ] {
        let src = module(
            "NestedExceptKeyFamilies",
            &format!(
                r#"EXTENDS Integers, Sequences, TLC
VARIABLES x, q, s, dm, sm, fcn, pfcn, u, rec
Init ==
    /\ x = 1
    /\ q = <<1>>
    /\ s = << <<1>> >>
    /\ dm = (1 :> <<1>>)
    /\ sm = (1 :> <<1>>)
    /\ fcn = [i \in 1..2 |-> <<1>>]
    /\ pfcn = [p \in {{1, 2}} \X {{1, 2}} |-> <<1>>]
    /\ u = [a |-> <<1>>]
    /\ rec = [a |-> <<1>>]
Next ==
    \/ /\ x = 1
       /\ x' = 0
       /\ q' = <<>>
       /\ s' = <<>>
       /\ dm' = (2 :> <<1>>)
       /\ sm' = (2000 :> <<1>>)
       /\ fcn' = fcn
       /\ pfcn' = pfcn
       /\ u' = [b |-> 2]
       /\ rec' = rec
    \/ /\ x = 0
       /\ UNCHANGED <<x, q, s, dm, sm, fcn, pfcn, u, rec>>
Inv == {inv_expr}
"#
            ),
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let base = load_spec(&src, &[], cfg);
        let (layout, _) = speculate_layout_and_defs(&base, true);
        let rep = explore(base.as_ref(), &Options { workers: 1, check_deadlock: false, ..Options::default() });
        assert!(matches!(rep.outcome, Outcome::Error(_)), "{label}: expected ApplyEmptySeq, got {:?}", rep.outcome);
        assert_explore_all_backends_and_paranoid(&base, &layout, &[], label, Some(&rep.outcome));
    }

    // 3. Combined control: valid nested key (`Key == Head(q)` with `q = <<1>>`) executes
    //    eagerly once (including volatile `TLCSet` count = 1 per update, even on a 2-arm
    //    union with an absent arm), while fallible 0-ary `def_sid` RHS (`Bad == <<1 \div x>>`
    //    at `x = 0`) remains guarded and unevaluated when the outer key is absent.
    let ctrl_src = module(
        "NestedExceptKeyAndGuardedRhs",
        r#"EXTENDS Integers, Sequences, TLC
VARIABLES x, q, s, u
Key == Head(q)
Bad == <<1 \div x>>
Init ==
    /\ x = 1
    /\ q = <<1>>
    /\ s = << <<1>> >>
    /\ u = [a |-> <<1>>]
Next ==
    \/ /\ x = 1
       /\ x' = 0
       /\ q' = <<1>>
       /\ s' = <<>>
       /\ u' = [b |-> 2]
    \/ /\ x = 0
       /\ UNCHANGED <<x, q, s, u>>
InvGuardedRhs == [s EXCEPT ![1][Key] = Bad[1]] = s
InvVolatileKeyOnce ==
    /\ TLCSet(1, 0)
    /\ [s EXCEPT ![1][IF TLCSet(1, TLCGet(1) + 1) THEN 1 ELSE 1] = Bad[1]] = s
    /\ [u EXCEPT !.a[IF TLCSet(1, TLCGet(1) + 1) THEN 1 ELSE 1] = Bad[1]] = u
    /\ TLCGet(1) = 2
"#,
    );
    let ctrl_cfg = "INIT Init\nNEXT Next\nINVARIANTS InvGuardedRhs InvVolatileKeyOnce\nCHECK_DEADLOCK FALSE\n";
    let ctrl_base = load_spec(&ctrl_src, &[], ctrl_cfg);
    let key_def = DefId(ctrl_base.ip.prog.defs.iter().position(|d| &*d.name == "Key").expect("Key def") as u32);
    let bad_def = DefId(ctrl_base.ip.prog.defs.iter().position(|d| &*d.name == "Bad").expect("Bad def") as u32);
    let (ctrl_layout, _) = speculate_layout_and_defs(&ctrl_base, true);
    let ctrl_defs = vec![(key_def, Shape::Int { lo: 1, hi: 2 }), (bad_def, Shape::Tuple(vec![Shape::Int { lo: 1, hi: 1 }].into()))];
    assert_explore_all_backends_and_paranoid(
        &ctrl_base,
        &ctrl_layout,
        &ctrl_defs,
        "nested EXCEPT eager key + guarded RHS control",
        Some(&Outcome::Ok),
    );
}

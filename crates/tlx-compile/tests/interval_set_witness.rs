//! Regression, lowering, and differential witness-preservation tests for
//! encoding `Value::Interval` in integer `Shape::Set` with `SetWitness`.
//!
//! Covers:
//! 1. Mixed interval/set function slots (`MCBoulanger`-style `unchecked = [p \in 1..N |-> {}]`
//!    updated via `IF ... THEN 1..(p-1) ELSE (1..N) \ {p}` and queried with `\`,
//!    `= {}`, `# {}`, `\in`, `\E q \in unchecked[p]`, `Cardinality`) + 0-based
//!    syntactic perturbation: 0 `Shape::Ref`/`Shape::Dyn` slots, 0 `ref_op` calls,
//!    0 host regions, and 100% parity with `InterpModel` across IR, C, JIT, and
//!    `TLX_PARANOID=1`.
//! 2. Set-of-intervals slots (`MCQuicksort`-style `U = {1..Len(seq)}` updated
//!    via `(U \ {I}) \cup {a..b, c..d}`) + 0-based / negative-bound perturbations
//!    and negative mixed `{1..2, {1}}` widening: 0 `Shape::Ref`/`Shape::Dyn` slots,
//!    0 `ref_op` calls, 0 host regions on pure interval-set specs, and 100% parity.
//! 3. Witness litmus and negative tests: `ToString(1..2)` vs `ToString({1, 2})`,
//!    `(1..3) \ {3}` (`Enumerated`), `{} \cup (1..2)` (`Interval`), `1..0` vs `{}`,
//!    `[x \in S |-> x]` EXCEPT domain-witness errors over `Interval` and `Dynamic`
//!    set variables, and huge intervals (`1..1000000`) staying `Shape::Dyn`/`Ref`.

use std::sync::Arc;
use std::time::Duration;

use crate::support::backends;
use tlx_compile::cgen::CGen;
use tlx_compile::coverage::Coverage;
use tlx_compile::enc::{self, EncModel, Prerun, PrerunBudget};
use tlx_compile::lower::Lowerer;
use tlx_compile::types::Typing;
use tlx_compile::verify;
use tlx_eval::InterpModel;
use tlx_layout::layout::has_ref;
use tlx_layout::{Layout, SetWitness, Shape};
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_sema::hir::DefId;
use tlx_testkit::{module, spec};

fn load_spec(main_src: &str, cfg: &str) -> Arc<InterpModel> {
    Arc::new(spec::try_load_with(main_src, &[], cfg).unwrap_or_else(|e| panic!("failed to load spec: {e}\n{main_src}")))
}

fn speculate_layout_and_defs(base: &Arc<InterpModel>) -> (Arc<Layout>, Vec<(DefId, Shape)>) {
    let hints = enc::hints(base);
    let defs = enc::materialize_candidates(base);
    let budget = PrerunBudget { states: 400, time: Duration::from_secs(5), walk_depth: 30, settle: 0, workers: 1 };
    let pre = enc::prerun_shapes(base, budget, &hints, &defs, &|p: Prerun| (p.shapes, Vec::new()), None)
        .expect("prerun effects")
        .expect("prerun ok");
    let def_shapes: Vec<(DefId, Shape)> = defs.into_iter().zip(pre.defs).filter_map(|(d, s)| s.map(|s| (d, s))).collect();
    (Arc::new(Layout::new(pre.shapes)), def_shapes)
}

fn shape_has_dyn(s: &Shape) -> bool {
    if matches!(s, Shape::Dyn) {
        return true;
    }
    let mut found = false;
    s.for_each_child(|c| found |= shape_has_dyn(c));
    found
}

fn assert_zero_ref_zero_regions(base: &Arc<InterpModel>, layout: &Arc<Layout>, def_shapes: &[(DefId, Shape)], label: &str) {
    for (i, s) in layout.vars.iter().enumerate() {
        assert!(!has_ref(s), "{label}: var {i} degraded to Shape::Ref: {s:?}");
        assert!(!shape_has_dyn(s), "{label}: var {i} degraded to Shape::Dyn: {s:?}");
    }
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
    let refops = tlx_compile::exec::refops::RefOpTable::of(&verified);
    assert!(refops.is_none(), "{label}: expected 0 ref_op calls");
    let plan = tlx_compile::native_plan::build_plan(&verified, refops.as_deref(), None);
    let _src = CGen::new(&verified).with_refops(refops).library(&plan, base.action_names(), base.invariant_names()).expect("C library");
    assert!(plan.native.init, "{label}: Init not native");
    assert!(plan.native.actions.iter().all(|&ok| ok), "{label}: actions not all native: {:?}", plan.native.actions);
    assert!(plan.native.invariants.iter().all(|&ok| ok), "{label}: invariants not all native: {:?}", plan.native.invariants);
    assert_eq!(
        plan.native.mixed, 0,
        "{label}: expected 0 host regions, got mixed={} (actions={:?}, invariants={:?})",
        plan.native.mixed, plan.native.mixed_actions, plan.native.mixed_invariants
    );
}

fn assert_parity_all_backends(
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
            assert_eq!(
                (compiled.stats.generated, compiled.stats.distinct, compiled.stats.depth),
                (interp.stats.generated, interp.stats.distinct, interp.stats.depth),
                "{label}: {backend} (paranoid={paranoid}) generated/distinct/depth mismatch"
            );
        }
    }
}

#[test]
fn mcboulanger_mixed_interval_set_slot_has_zero_ref_zero_regions() {
    // 1. 1-based MCBoulanger-style `unchecked` mixing `1..(p-1)` and `(1..3) \ {p}`.
    let spec_1 = module(
        "MCBoulangerStyle",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES unchecked, phase

Procs == 1..3

Init ==
    /\ unchecked = [p \in Procs |-> {}]
    /\ phase = [p \in Procs |-> 0]

SetInterval(p) ==
    /\ phase[p] = 0
    /\ unchecked' = [unchecked EXCEPT ![p] = IF p > 1 THEN 1..(p - 1) ELSE Procs \ {p}]
    /\ phase' = [phase EXCEPT ![p] = 1]

DropOne(p) ==
    /\ phase[p] = 1
    /\ unchecked[p] # {}
    /\ \E q \in unchecked[p] :
        /\ q \in unchecked[p]
        /\ unchecked' = [unchecked EXCEPT ![p] = @ \ {q}]
        /\ phase' = phase

Finish(p) ==
    /\ phase[p] = 1
    /\ unchecked[p] = {}
    /\ unchecked' = [unchecked EXCEPT ![p] = 1..0]
    /\ phase' = [phase EXCEPT ![p] = 2]

Next == \E p \in Procs : SetInterval(p) \/ DropOne(p) \/ Finish(p)

Inv == \A p \in Procs : Cardinality(unchecked[p]) <= 3 /\ ~(p \in unchecked[p])
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let base = load_spec(&spec_1, cfg);
    let (layout, def_shapes) = speculate_layout_and_defs(&base);
    assert!(
        matches!(
            &layout.vars[0],
            Shape::Tuple(es) if es.iter().all(|e| matches!(e, Shape::Set { witness: SetWitness::Dynamic, .. }))
        ) || matches!(
            &layout.vars[0],
            Shape::Fcn { range, .. } if matches!(&**range, Shape::Set { witness: SetWitness::Dynamic, .. })
        ),
        "expected unchecked range to be SetWitness::Dynamic, got {:?}",
        layout.vars[0]
    );
    assert_zero_ref_zero_regions(&base, &layout, &def_shapes, "MCBoulangerStyle");
    assert_parity_all_backends(&base, &layout, &def_shapes, "MCBoulangerStyle", Some(&Outcome::Ok));

    // 2. Syntactic perturbation: 0-based `0..2`, reversed IF arms, and helper operator.
    let spec_0 = module(
        "MCBoulangerZeroBased",
        r#"EXTENDS Integers, FiniteSets
VARIABLES unchecked, phase

Procs == 0..2
PickSet(p, flag) == IF flag THEN Procs \ {p} ELSE 0..(p - 1)

Init ==
    /\ unchecked = [p \in Procs |-> {}]
    /\ phase = [p \in Procs |-> 0]

Step(p) ==
    \/ /\ phase[p] = 0
       /\ unchecked' = [unchecked EXCEPT ![p] = PickSet(p, p = 0)]
       /\ phase' = [phase EXCEPT ![p] = 1]
    \/ /\ phase[p] = 1
       /\ unchecked[p] # {}
       /\ \E q \in unchecked[p] :
            /\ unchecked' = [unchecked EXCEPT ![p] = unchecked[p] \ {q}]
            /\ phase' = phase
    \/ /\ phase[p] = 1
       /\ unchecked[p] = {}
       /\ phase' = [phase EXCEPT ![p] = 2]
       /\ UNCHANGED unchecked

Next == \E p \in Procs : Step(p)
Inv == \A p \in Procs : Cardinality(unchecked[p]) <= 3
"#,
    );
    let base0 = load_spec(&spec_0, cfg);
    let (layout0, defs0) = speculate_layout_and_defs(&base0);
    assert_zero_ref_zero_regions(&base0, &layout0, &defs0, "MCBoulangerZeroBased");
    assert_parity_all_backends(&base0, &layout0, &defs0, "MCBoulangerZeroBased", Some(&Outcome::Ok));
}

#[test]
fn set_of_intervals_slot_has_zero_ref_zero_regions() {
    // 1. MCQuicksort-style `U = {1..Len(seq)}` updated via `(U \ {I}) \cup {a..b, c..d}`.
    let spec_qs = module(
        "SetOfIntervalsQS",
        r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES U, seq

Init ==
    /\ seq = <<3, 1, 4, 2>>
    /\ U = {1..Len(seq)}

Split ==
    \E I \in U :
        /\ Cardinality(I) > 1
        /\ \E p \in I :
            /\ \E q \in I : q > p
            /\ U' = (U \ {I}) \cup {1..p, (p + 1)..Len(seq)}
            /\ UNCHANGED seq

Drop ==
    \E I \in U :
        /\ U' = U \ {I}
        /\ UNCHANGED seq

Next == Split \/ Drop

Inv == \A I \in U : I \subseteq 1..Len(seq)
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let base = load_spec(&spec_qs, cfg);
    let (layout, def_shapes) = speculate_layout_and_defs(&base);
    assert!(
        matches!(
            &layout.vars[0],
            Shape::Set { elem, witness: SetWitness::Enumerated, .. }
                if matches!(&**elem, Shape::Set { witness: SetWitness::Interval, .. })
        ),
        "expected U to be Set(Set(Int, Interval), Enumerated), got {:?}",
        layout.vars[0]
    );
    assert_zero_ref_zero_regions(&base, &layout, &def_shapes, "SetOfIntervalsQS");
    assert_parity_all_backends(&base, &layout, &def_shapes, "SetOfIntervalsQS", Some(&Outcome::Ok));

    // 2. Syntactic perturbation: negative/shifted bounds `-2..1` with `UNION U`.
    let spec_shift = module(
        "SetOfIntervalsShifted",
        r#"EXTENDS Integers, FiniteSets
VARIABLES U

Init == U = {-2..1}

Next ==
    \/ \E I \in U :
        /\ Cardinality(I) >= 2
        /\ U' = (U \ {I}) \cup {-2..-1, 0..1}
    \/ \E I \in U : U' = U \ {I}

Inv == UNION U \subseteq -2..1
"#,
    );
    let base_s = load_spec(&spec_shift, cfg);
    let (layout_s, defs_s) = speculate_layout_and_defs(&base_s);
    assert_zero_ref_zero_regions(&base_s, &layout_s, &defs_s, "SetOfIntervalsShifted");
    assert_parity_all_backends(&base_s, &layout_s, &defs_s, "SetOfIntervalsShifted", Some(&Outcome::Ok));

    // 3. Negative mixed test: mixing `Value::Interval` and `Value::Set` inside
    //    an outer set widens the outer set to `Shape::Dyn` (never losing element
    //    witnesses) and preserves 100% parity across all backends.
    let spec_mixed = module(
        "SetOfMixedWitnesses",
        r#"EXTENDS Naturals, TLC
VARIABLES U, pc

Init == U = {1..2} /\ pc = 0

Next ==
    \/ /\ pc = 0 /\ pc' = 1 /\ U' = U \cup {{1, 3}}
    \/ /\ pc = 1 /\ pc' = 2 /\ U' = {1..2, {1, 3}}

Inv == (pc = 0 => U = {1..2}) /\ (pc >= 1 => (1..2) \in U /\ {1, 3} \in U)
"#,
    );
    let base_m = load_spec(&spec_mixed, cfg);
    let (layout_m, defs_m) = speculate_layout_and_defs(&base_m);
    assert_eq!(layout_m.vars[0], Shape::Dyn, "outer set mixing Interval and Set must widen to Dyn");
    assert_parity_all_backends(&base_m, &layout_m, &defs_m, "SetOfMixedWitnesses", Some(&Outcome::Ok));
}

#[test]
fn interval_set_witness_litmus_and_negative_bounds() {
    // 1. ToString, difference (`(1..3) \ {3}` -> Enumerated), empty-LHS union
    //    (`{} \cup (1..2)` -> Interval), empty interval `1..0` vs `{}`, and
    //    canonical state deduplication when `pc = 4` converges from both.
    let litmus = module(
        "IntervalWitnessLitmus",
        r#"EXTENDS Naturals, TLC
VARIABLES s, pc

Init == s = 1..2 /\ pc = 0

Next ==
    \/ /\ pc = 0 /\ pc' = 1 /\ s' = {1, 2}
    \/ /\ pc = 1 /\ pc' = 2 /\ s' = (1..3) \ {3}
    \/ /\ pc = 2 /\ pc' = 3 /\ s' = {} \cup (1..2)
    \/ /\ pc = 3 /\ pc' = 4 /\ s' = 1..0
    \/ /\ pc = 0 /\ pc' = 5 /\ s' = {}
    \/ /\ pc = 5 /\ pc' = 4 /\ s' = {}

Inv ==
    /\ (pc = 0 => ToString(s) = "1..2")
    /\ (pc = 1 => ToString(s) = "{1, 2}")
    /\ (pc = 2 => ToString(s) = "{1, 2}")
    /\ (pc = 3 => ToString(s) = "1..2")
    /\ (pc = 4 => s = {} /\ s = 1..0)
    /\ (pc = 5 => ToString(s) = "{}")
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let base = load_spec(&litmus, cfg);
    let (layout, defs) = speculate_layout_and_defs(&base);
    assert!(
        matches!(&layout.vars[0], Shape::Set { witness: SetWitness::Dynamic, .. }),
        "expected Dynamic witness set, got {:?}",
        layout.vars[0]
    );
    assert_parity_all_backends(&base, &layout, &defs, "IntervalWitnessLitmus", Some(&Outcome::Ok));

    // 2. `[x \in S |-> x]` over an `Interval` set variable vs `Dynamic` set
    //    variable preserves TLC's interval-domain EXCEPT error vs enumerated
    //    domain no-op.
    let fcn_err = module(
        "IntervalVarDomainErr",
        r#"EXTENDS Naturals
CONSTANT M
VARIABLES s, f, pc

Init == s = 1..2 /\ f = <<>> /\ pc = 0
Next ==
    \/ /\ pc = 0 /\ pc' = 1 /\ f' = [x \in s |-> x] /\ UNCHANGED s
    \/ /\ pc = 1 /\ pc' = 2 /\ f' = [f EXCEPT ![M] = 0] /\ UNCHANGED s
"#,
    );
    let cfg_m = "CONSTANT M = M\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let base_e = load_spec(&fcn_err, cfg_m);
    let (layout_e, defs_e) = speculate_layout_and_defs(&base_e);
    assert!(
        matches!(&layout_e.vars[0], Shape::Set { witness: SetWitness::Interval, .. }),
        "expected Interval witness set, got {:?}",
        layout_e.vars[0]
    );
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    assert!(matches!(explore(base_e.as_ref(), &opts).outcome, Outcome::Error(_)));
    assert_parity_all_backends(&base_e, &layout_e, &defs_e, "IntervalVarDomainErr", None);

    // 3. Dynamic-witness set variable fed into `[x \in s |-> x]`: fails on the
    //    `1..2` branch, succeeds on the `{1, 2}` branch.
    let dyn_ok = module(
        "DynamicVarDomainEnumOk",
        r#"EXTENDS Naturals
CONSTANT M
VARIABLES s, f, pc

Init == s = 1..2 /\ f = <<>> /\ pc = 0
Next ==
    \/ /\ pc = 0 /\ pc' = 1 /\ s' = {1, 2} /\ UNCHANGED f
    \/ /\ pc = 1 /\ pc' = 2 /\ f' = [x \in s |-> x] /\ UNCHANGED s
    \/ /\ pc = 2 /\ pc' = 3 /\ f' = [f EXCEPT ![M] = 0] /\ UNCHANGED s
"#,
    );
    let base_d = load_spec(&dyn_ok, cfg_m);
    let (layout_d, defs_d) = speculate_layout_and_defs(&base_d);
    assert!(
        matches!(&layout_d.vars[0], Shape::Set { witness: SetWitness::Dynamic, .. }),
        "expected Dynamic witness set, got {:?}",
        layout_d.vars[0]
    );
    assert_parity_all_backends(&base_d, &layout_d, &defs_d, "DynamicVarDomainEnumOk", Some(&Outcome::Ok));

    // 4. Negative bound test: huge interval `1..1000000` MUST stay `Shape::Dyn`
    //    (never expanded into a bitset) and preserve exact semantics.
    let huge = module(
        "HugeIntervalStaysDyn",
        r#"EXTENDS Naturals, TLC
VARIABLES x, pc

Init == x = 1..1000000 /\ pc = 0
Next ==
    \/ /\ pc = 0 /\ pc' = 1 /\ x' = 1..1000000
    \/ /\ pc = 1 /\ pc' = 2 /\ UNCHANGED x

Inv == 500000 \in x /\ ~(0 \in x) /\ ToString(x) = "1..1000000"
"#,
    );
    let base_h = load_spec(&huge, cfg);
    let (layout_h, defs_h) = speculate_layout_and_defs(&base_h);
    assert_eq!(layout_h.vars[0], Shape::Dyn, "1..1000000 must stay Shape::Dyn, got {:?}", layout_h.vars[0]);
    assert_parity_all_backends(&base_h, &layout_h, &defs_h, "HugeIntervalStaysDyn", Some(&Outcome::Ok));
}

#[test]
fn interval_rank_miss_and_witness_membership_preserve_semantics() {
    let cfg_inv = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    // 1. Interval rank miss inside a Union arm (`RankUnion`): `rows` has union
    //    element `{Atom(Nil), Set(Int(-2..3), max_card=3, Interval)}` while
    //    `probe = (-2)..3` has length 6. Lookup returns -1; union offset
    //    addition MUST NOT alias `-1 + 1 = 0` (`Nil`).
    let rank_union = module(
        "RankUnion",
        r#"EXTENDS Integers
CONSTANTS Nil
VARIABLES rows, probe, step

Init ==
    /\ rows = {Nil, (-2)..(-2), 3..3, (-1)..1}
    /\ probe = (-2)..3
    /\ step = 0

Next ==
    \/ /\ step = 0 /\ step' = 1 /\ probe' = (-1)..1 /\ UNCHANGED rows
    \/ /\ step = 1 /\ step' = 2 /\ probe' = (-2)..3 /\ UNCHANGED rows

Inv ==
    /\ (step = 0 => probe \notin rows)
    /\ (step = 1 => probe \in rows)
    /\ (step = 2 => probe \notin rows)
"#,
    );
    let cfg_nil = "CONSTANT Nil = Nil\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let base_u = load_spec(&rank_union, cfg_nil);
    let (layout_u, defs_u) = speculate_layout_and_defs(&base_u);
    assert_zero_ref_zero_regions(&base_u, &layout_u, &defs_u, "RankUnion");
    assert_parity_all_backends(&base_u, &layout_u, &defs_u, "RankUnion", Some(&Outcome::Ok));

    // 2. Interval rank miss inside a Product (Tuple) element: `<<1, (-2)..3>>`
    //    must NOT alias `<<0, last_interval>>` via `1 * C + (-1)`.
    let rank_prod = module(
        "RankProd",
        r#"EXTENDS Integers
VARIABLES rows, probe, step

Init ==
    /\ rows = {<<0, (-2)..(-2)>>, <<1, 3..3>>, <<0, (-1)..1>>}
    /\ probe = <<1, (-2)..3>>
    /\ step = 0

Next ==
    \/ /\ step = 0 /\ step' = 1 /\ probe' = <<0, (-1)..1>> /\ UNCHANGED rows
    \/ /\ step = 1 /\ step' = 2 /\ probe' = <<1, (-2)..3>> /\ UNCHANGED rows

Inv ==
    /\ (step = 0 => probe \notin rows)
    /\ (step = 1 => probe \in rows)
    /\ (step = 2 => probe \notin rows)
"#,
    );
    let base_p = load_spec(&rank_prod, cfg_inv);
    let (layout_p, defs_p) = speculate_layout_and_defs(&base_p);
    assert_zero_ref_zero_regions(&base_p, &layout_p, &defs_p, "RankProd");
    assert_parity_all_backends(&base_p, &layout_p, &defs_p, "RankProd", Some(&Outcome::Ok));

    // 3. Product type invariant over `Interval` and `Dynamic` sets (`member_subset`),
    //    plus `Filter`-emitting membership (`member_map_set`) and `SUBSET {y \in s : ...}`
    //    (`element_filter_source`): must verify cleanly, stay native, and match `InterpModel`.
    let interval_type = module(
        "IntervalType",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES p, s, out

Init ==
    /\ p = <<0, 1..2>>
    /\ s = 1..3
    /\ out = {}

Next ==
    \/ /\ p' = <<1, 2..4>> /\ s' = {1, 3} /\ out' = out
    \/ /\ \E sub \in SUBSET {y \in s : y > 1} :
            /\ Cardinality(sub) <= 2
            /\ out' = sub
       /\ UNCHANGED <<p, s>>

Inv ==
    /\ p \in ((0..1) \X (SUBSET (1..4)))
    /\ (2 \in {y + 1 : y \in s})
    /\ out \subseteq (1..4)
"#,
    );
    let base_t = load_spec(&interval_type, cfg_inv);
    let (layout_t, defs_t) = speculate_layout_and_defs(&base_t);
    assert_zero_ref_zero_regions(&base_t, &layout_t, &defs_t, "IntervalType");
    assert_parity_all_backends(&base_t, &layout_t, &defs_t, "IntervalType", Some(&Outcome::Ok));

    // 4. Product type invariant with `Dynamic` witness inside the tuple second
    //    component (`member_subset` stripping a 2-word Dynamic bitset).
    let dyn_type = module(
        "DynamicIntervalType",
        r#"EXTENDS Naturals
VARIABLES p, step

Init == p = <<0, 1..2>> /\ step = 0
Next ==
    \/ /\ step = 0 /\ step' = 1 /\ p' = <<1, {1, 3}>>
    \/ /\ step = 1 /\ step' = 2 /\ p' = <<0, 2..3>>

Inv == p \in ((0..1) \X (SUBSET (1..4)))
"#,
    );
    let base_dt = load_spec(&dyn_type, cfg_inv);
    let (layout_dt, defs_dt) = speculate_layout_and_defs(&base_dt);
    assert_zero_ref_zero_regions(&base_dt, &layout_dt, &defs_dt, "DynamicIntervalType");
    assert_parity_all_backends(&base_dt, &layout_dt, &defs_dt, "DynamicIntervalType", Some(&Outcome::Ok));

    // 5. `UNION` over overlapping intervals in action binders (`ActionIter`)
    //    MUST preserve TLC's lazy `UnionValue` enumeration multiplicity (29
    //    generated, 7 distinct — enumerating `2` twice per expanded state),
    //    across all three `UNION` lowering paths (`big_union_listed`,
    //    `big_union_mapped`, `big_union_of_bitsets`), while extensional
    //    consumers (`SetExt`) still evaluate accurately.
    let union_listed = module(
        "UnionOverlapListed",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES a, b, y

Init == a = 1..2 /\ b = 2..3 /\ y = 0
Next == a' = b /\ b' = a /\ y' \in UNION {a, b}
Inv == Cardinality(UNION {a, b}) = 3 /\ 2 \in UNION {a, b}
"#,
    );
    let base_ul = load_spec(&union_listed, cfg_inv);
    let (layout_ul, defs_ul) = speculate_layout_and_defs(&base_ul);
    assert_parity_all_backends(&base_ul, &layout_ul, &defs_ul, "UnionOverlapListed", Some(&Outcome::Ok));

    let union_mapped = module(
        "UnionOverlapMapped",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES f, y, k

Init == f = [i \in 1..2 |-> IF i = 1 THEN 1..2 ELSE 2..3] /\ y = 0 /\ k = 1..2
Next ==
    /\ f' = [i \in 1..2 |-> IF i = 1 THEN f[2] ELSE f[1]]
    /\ k' = k
    /\ y' \in UNION {f[i] : i \in k}
Inv == Cardinality(UNION {f[i] : i \in k}) = 3 /\ 2 \in UNION {f[i] : i \in k}
"#,
    );
    let base_um = load_spec(&union_mapped, cfg_inv);
    let (layout_um, defs_um) = speculate_layout_and_defs(&base_um);
    assert_parity_all_backends(&base_um, &layout_um, &defs_um, "UnionOverlapMapped", Some(&Outcome::Ok));

    let union_set = module(
        "UnionOverlapSetOfIntervals",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES u, y

Init == u = {1..2, 2..3} /\ y = 0
Next == u' = u /\ y' \in UNION u
Inv == Cardinality(UNION u) = 3 /\ 2 \in UNION u
"#,
    );
    let base_us = load_spec(&union_set, cfg_inv);
    let (layout_us, defs_us) = speculate_layout_and_defs(&base_us);
    assert_parity_all_backends(&base_us, &layout_us, &defs_us, "UnionOverlapSetOfIntervals", Some(&Outcome::Ok));
}

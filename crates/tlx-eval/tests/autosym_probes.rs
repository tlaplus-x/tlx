//! Integration tests for unified RAII-guarded bounded BFS probes (`probe.rs`),
//! real `Int`-scalarset `ScalarsetLayout` wiring in `probe_movement_with_layout`,
//! and syntactic-perturbation invariance of automatic symmetry, subgroup, and
//! projection-vs-symmetry selection across reordered `.cfg` constant declarations.

use std::collections::HashMap;
use std::sync::atomic::Ordering;
use std::sync::RwLock;
use std::time::Duration;

use tlx_eval::model::autosym::{self, ReductionKind, ReductionOptions};
use tlx_eval::model::symcheck::{self, Bounds};
use tlx_eval::{Interp, InterpModel};
use tlx_runtime::{explore, Options};
use tlx_sema::Program;
use tlx_value::{ScalarsetLayout, Sym, SymAtom, Value};

/// Serializes the process-global `-stats` isolation test (`write`) against
/// concurrent `explore` calls in sibling tests (`read`).
static STATS_LOCK: RwLock<()> = RwLock::new(());

fn load_model(name: &str, tla: &str, cfg: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::with_spec("autosym-probes", tla, cfg);
    let prog = Program::load(&dir.join(format!("{name}.tla")), &[]).unwrap_or_else(|es| panic!("load failed: {es:?}"));
    let parsed_cfg = tlx_front::cfg::parse_cfg(cfg).expect("parse cfg");
    let ip = Interp::new(prog, parsed_cfg).expect("interp new");
    InterpModel::new(ip).expect("model new")
}

fn explore_distinct(model: &InterpModel) -> u64 {
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    explore(model, &opts).stats.distinct
}

// ---------------------------------------------------------------------------
// 1. Scoped counter & -stats isolation across all bounded BFS probes
// ---------------------------------------------------------------------------

const COMPOSED_SPEC: &str = r#"---- MODULE ComposedProbe ----
EXTENDS Naturals, TLC
CONSTANT Proc
VARIABLE x, step
Init == x \in Proc /\ step \in {0, 1} /\ step = 0
Step1 == \E p \in Proc : x' = p /\ step' = step + 1
Step2 == x' = x /\ step' = step + 1
Next == (step < 4) /\ (Step1 \cdot Step2)
Inv == step <= 4
====
"#;

const ERROR_CONSTRAINT_SPEC: &str = r#"---- MODULE ErrProbe ----
EXTENDS Naturals
CONSTANT Proc
VARIABLE x, step
Init == x \in Proc /\ step = 0
Next == \E p \in Proc : x' = p /\ step' = step + 1
BadConstraint == IF step = 0 THEN TRUE ELSE (1 \div 0) = 0
====
"#;

#[test]
fn bounded_probes_leave_composed_states_init_rejected_and_stats_unchanged() {
    let _guard = STATS_LOCK.write().unwrap_or_else(|e| e.into_inner());
    struct DisableStatsOnDrop;
    impl Drop for DisableStatsOnDrop {
        fn drop(&mut self) {
            let _ = tlx_runtime::stats::suspend();
        }
    }
    let _disable = DisableStatsOnDrop;
    tlx_runtime::stats::enable(1);
    assert!(tlx_runtime::stats::on());

    let cfg = "CONSTANT Proc = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let model = load_model("ComposedProbe", COMPOSED_SPEC, cfg);

    // Seed counters with non-zero sentinels to verify exact restoration.
    model.ip.composed_states.store(42, Ordering::Relaxed);
    model.ip.init_rejected.store(17, Ordering::Relaxed);
    let stats_before = tlx_runtime::stats::text();
    let json_before = tlx_runtime::stats::json();
    let assert_clean = |m: &InterpModel, want_composed: u64, want_rejected: u64| {
        assert_eq!(m.ip.composed_states.load(Ordering::Relaxed), want_composed);
        assert_eq!(m.ip.init_rejected.load(Ordering::Relaxed), want_rejected);
        assert!(tlx_runtime::stats::on());
        assert_eq!(tlx_runtime::stats::text(), stats_before);
        assert_eq!(tlx_runtime::stats::json(), json_before);
    };

    let swap = HashMap::from([
        (SymAtom::Model(Sym::new("p1")), Value::ModelValue(Sym::new("p2"))),
        (SymAtom::Model(Sym::new("p2")), Value::ModelValue(Sym::new("p1"))),
    ]);
    let bounds = Bounds { states: 64, depth: 6, edges: 1000, permutations: 16, time: None };

    // 1a. `probe_movement_with_layout`: normal + early-stop (all groups move on init).
    let moved = symcheck::probe_movement_with_layout(&model, std::slice::from_ref(&vec![swap.clone()]), None, &bounds).unwrap();
    assert_eq!(moved, vec![true]);
    assert_clean(&model, 42, 17);

    // 1b. `probe_movement_with_layout`: state-cap early stop with an inert group.
    let inert_swap = HashMap::from([
        (SymAtom::Model(Sym::new("q1")), Value::ModelValue(Sym::new("q2"))),
        (SymAtom::Model(Sym::new("q2")), Value::ModelValue(Sym::new("q1"))),
    ]);
    let tight = Bounds { states: 2, depth: 4, edges: 1000, permutations: 16, time: None };
    let moved_inert = symcheck::probe_movement_with_layout(&model, &[vec![inert_swap]], None, &tight).unwrap();
    assert_eq!(moved_inert, vec![false]);
    assert_clean(&model, 42, 17);

    // 1c. `check_perms_with_layout`: full bounded check (executes `\cdot` action composition).
    let rep = symcheck::check_perms_with_layout(&model, vec![swap.clone()], None, &bounds).unwrap();
    assert!(rep.witness.is_none());
    assert!(rep.checked > 0);
    assert_clean(&model, 42, 17);

    // 1d. `check_perms_with_layout`: error path (exceeding `bounds.edges`).
    let tiny_edges = Bounds { states: 64, depth: 4, edges: 1, permutations: 16, time: None };
    let err = symcheck::check_perms_with_layout(&model, vec![swap.clone()], None, &tiny_edges);
    assert!(err.is_err(), "expected successor limit exceeded error");
    assert_clean(&model, 42, 17);

    // 1e. `probe_reduced_size`: full run leaves counters & stats unchanged.
    let probe = model.probe_reduced_size(64, 6, 1000, Duration::from_secs(5)).expect("reduced probe succeeds");
    assert!(probe.distinct > 0);
    assert_clean(&model, 42, 17);

    // 1f. Error path in `probe_movement_with_layout` and `check_perms_with_layout`
    //     when evaluating a failing `CONSTRAINT` on a successor state.
    let err_cfg = "CONSTANT Proc = {p1, p2}\nINIT Init\nNEXT Next\nCONSTRAINT BadConstraint\n";
    let err_model = load_model("ErrProbe", ERROR_CONSTRAINT_SPEC, err_cfg);
    err_model.ip.composed_states.store(99, Ordering::Relaxed);
    err_model.ip.init_rejected.store(23, Ordering::Relaxed);
    let inert_p = HashMap::from([
        (SymAtom::Model(Sym::new("z1")), Value::ModelValue(Sym::new("z2"))),
        (SymAtom::Model(Sym::new("z2")), Value::ModelValue(Sym::new("z1"))),
    ]);
    assert!(symcheck::probe_movement_with_layout(&err_model, &[vec![inert_p]], None, &bounds).is_err());
    assert_clean(&err_model, 99, 23);

    assert!(symcheck::check_perms_with_layout(&err_model, vec![swap], None, &bounds).is_err());
    assert_clean(&err_model, 99, 23);
}

// ---------------------------------------------------------------------------
// 2. Real ScalarsetLayout wiring for Int-scalarset movement probing
// ---------------------------------------------------------------------------

const INT_LAYOUT_PROBE_SPEC: &str = r#"---- MODULE IntLayoutProbe ----
EXTENDS Naturals
CONSTANTS BigInt, Prod
VARIABLES inert_map, prod_map, num
Init == /\ inert_map = [k \in BigInt |-> 0]
        /\ prod_map = [p \in Prod |-> 0]
        /\ num = 1
Next == /\ \E p \in Prod : prod_map[p] < 1 /\ prod_map' = [prod_map EXCEPT ![p] = 1]
        /\ UNCHANGED <<inert_map, num>>
Inv == /\ \A k \in BigInt : inert_map[k] = 0
       /\ \A p \in Prod : prod_map[p] <= 1
       /\ num = 1
====
"#;

#[test]
fn probe_movement_with_layout_wires_real_int_scalarset_layouts() {
    let _shared = STATS_LOCK.read().unwrap_or_else(|e| e.into_inner());
    // `BigInt` has 6 Int keys (`6! = 720`), `Prod` has 4 model values (`4! = 24`).
    // Their product `720 * 24 = 17,280 > 5,040`, so they compete!
    // `inert_map` is constant over `BigInt` (zero reduction), while `num = 1`
    // holds integer `1` at a `Plain` arithmetic position. With real layout-aware
    // probing, `BigInt` is detected as inert (leaving `num = 1` untouched) and
    // excluded so the productive `Prod` group is selected instead.
    let cfg = "CONSTANTS\n  BigInt = {1, 2, 3, 4, 5, 6}\n  Prod = {p1, p2, p3, p4}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let mut model = load_model("IntLayoutProbe", INT_LAYOUT_PROBE_SPEC, cfg);

    // Direct check of `probe_movement_with_layout` with explicit layouts:
    let int_swap = HashMap::from([(SymAtom::Int(1), Value::Int(2)), (SymAtom::Int(2), Value::Int(1))]);
    let mv_swap = HashMap::from([
        (SymAtom::Model(Sym::new("p1")), Value::ModelValue(Sym::new("p2"))),
        (SymAtom::Model(Sym::new("p2")), Value::ModelValue(Sym::new("p1"))),
    ]);
    let inert_layout = [
        ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) },
        ScalarsetLayout::Plain,
        ScalarsetLayout::Plain,
    ];
    let num_as_key_layout = [ScalarsetLayout::Plain, ScalarsetLayout::Plain, ScalarsetLayout::IntKey];
    let bounds = Bounds { states: 64, depth: 4, edges: 1000, permutations: 16, time: None };
    let moved_with_real = symcheck::probe_movement_with_layout(
        &model,
        &[vec![int_swap.clone()], vec![mv_swap.clone()]],
        Some(&[Some(&inert_layout), None]),
        &bounds,
    )
    .unwrap();
    assert_eq!(moved_with_real, vec![false, true], "inert Int map must not move even when Plain var num=1");

    let moved_when_num_keyed =
        symcheck::probe_movement_with_layout(&model, &[vec![int_swap]], Some(&[Some(&num_as_key_layout)]), &bounds).unwrap();
    assert_eq!(moved_when_num_keyed, vec![true], "IntKey at num position must detect movement");

    // End-to-end `apply_reductions` with `-noproject` must wire real Int layouts,
    // detect `BigInt` as inert, and select `Permutations(Prod)` instead of `Permutations(BigInt)`.
    let mut no_proj_model = model.clone();
    let outcome = autosym::apply_reductions(&mut no_proj_model, &ReductionOptions { noproject: true, ..ReductionOptions::default() })
        .expect("no cross-check witness");
    match outcome.kind {
        ReductionKind::Applied { pipeline, symmetry: Some(applied) } if pipeline.primary_projection().is_none() => {
            assert_eq!(applied.group, "Permutations(Prod)");
        }
        other => panic!("expected Permutations(Prod) to win over inert BigInt, got {other:?}"),
    }
    assert_eq!(explore_distinct(&no_proj_model), 5, "S_4 reduces 2^4 = 16 states to 5 orbits");

    // In default mode, `derived-state-projection` also eliminates constant `inert_map`
    // and `num` while composing with `Permutations(Prod)` for the exact same 5 orbits.
    let def_out = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("no cross-check witness");
    match def_out.kind {
        ReductionKind::Applied { symmetry: Some(applied), .. } => assert_eq!(applied.group, "Permutations(Prod)"),
        other => panic!("expected Permutations(Prod) in default mode, got {other:?}"),
    }
    assert_eq!(explore_distinct(&model), 5, "composed DerivedState + S_4 also yields 5 orbits");
}

// ---------------------------------------------------------------------------
// 3. Syntactic-perturbation invariance across reordered .cfg constants
// ---------------------------------------------------------------------------

const PRODUCT_PERTURB_SPEC: &str = r#"---- MODULE ProductPerturb ----
EXTENDS Naturals
CONSTANTS Big, Mid, Small
VARIABLES b, m, s
Init == b = [x \in Big |-> 0] /\ m = [y \in Mid |-> 0] /\ s = [z \in Small |-> 0]
Next == \/ \E x \in Big : b[x] < 1 /\ b' = [b EXCEPT ![x] = 1] /\ UNCHANGED <<m, s>>
        \/ \E y \in Mid : m[y] < 1 /\ m' = [m EXCEPT ![y] = 1] /\ UNCHANGED <<b, s>>
        \/ \E z \in Small : s[z] < 1 /\ s' = [s EXCEPT ![z] = 1] /\ UNCHANGED <<b, m>>
Inv == \A x \in Big : b[x] <= 1
====
"#;

#[test]
fn product_selection_is_invariant_under_reordered_cfg_constants() {
    let _shared = STATS_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let cfgs = [
        "CONSTANTS\n  Big = {b1, b2, b3, b4}\n  Mid = {m1, m2, m3}\n  Small = {s1, s2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        "CONSTANTS\n  Small = {s1, s2}\n  Mid = {m1, m2, m3}\n  Big = {b1, b2, b3, b4}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        "CONSTANTS\n  Mid = {m1, m2, m3}\n  Big = {b1, b2, b3, b4}\n  Small = {s1, s2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    ];
    let mut expected_distinct = None;
    let mut expected_factors: Option<Vec<String>> = None;
    for cfg in cfgs {
        let mut model = load_model("ProductPerturb", PRODUCT_PERTURB_SPEC, cfg);
        let outcome = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("no witness");
        let applied = match outcome.kind {
            ReductionKind::Applied { pipeline, symmetry: Some(a) } if pipeline.primary_projection().is_none() => a,
            other => panic!("expected applied symmetry, got {other:?}"),
        };
        let mut factors: Vec<String> = applied.group.split(" x ").map(str::to_owned).collect();
        factors.sort();
        let distinct = explore_distinct(&model);
        if let Some(ref exp_f) = expected_factors {
            assert_eq!(&factors, exp_f, "selected product factors drifted across cfg order");
            assert_eq!(distinct, expected_distinct.unwrap(), "reduced state count drifted across cfg order");
        } else {
            assert_eq!(factors, vec!["Permutations(Big)", "Permutations(Mid)", "Permutations(Small)"]);
            assert_eq!(distinct, 5 * 4 * 3);
            expected_factors = Some(factors);
            expected_distinct = Some(distinct);
        }
    }
}

const PRODUCT_COMPETING_SPEC: &str = r#"---- MODULE ProductCompeting ----
EXTENDS Naturals
CONSTANTS Big, Mid, Small
VARIABLES b, m, s
Init == b = [x \in Big |-> 0] /\ m = [y \in Mid |-> 0] /\ s = [z \in Small |-> 0]
Next == \/ \E x \in Big : b[x] < 2 /\ b' = [b EXCEPT ![x] = b[x] + 1] /\ UNCHANGED <<m, s>>
        \/ \E y \in Mid : m[y] < 1 /\ m' = [m EXCEPT ![y] = 1] /\ UNCHANGED <<b, s>>
        \/ \E z \in Small : s[z] < 1 /\ s' = [s EXCEPT ![z] = 1] /\ UNCHANGED <<b, m>>
Inv == \A x \in Big : b[x] <= 2
====
"#;

#[test]
fn competing_equal_order_factors_are_invariant_under_reordered_cfg_constants() {
    let _shared = STATS_LOCK.read().unwrap_or_else(|e| e.into_inner());
    // `Big` and `Mid` both have 5 keys (`5! = 120`), while `Small` has 2 keys
    // (`2! = 2`). `Big` and `Mid` cannot both fit under `AUTOSYM_MAX_ORDER`
    // (`120 * 120 = 14,400 > 5,040`), so they compete directly and differ in
    // reduced state count (`Big x Small` = 2,016 vs `Mid x Small` = 4,374).
    // Reordering `.cfg` declarations must select the exact same factor set and
    // explore the exact same distinct state count.
    let cfgs = [
        "CONSTANTS\n  Big = {b1, b2, b3, b4, b5}\n  Mid = {m1, m2, m3, m4, m5}\n  Small = {s1, s2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        "CONSTANTS\n  Mid = {m1, m2, m3, m4, m5}\n  Big = {b1, b2, b3, b4, b5}\n  Small = {s1, s2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        "CONSTANTS\n  Small = {s1, s2}\n  Mid = {m1, m2, m3, m4, m5}\n  Big = {b1, b2, b3, b4, b5}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    ];
    for cfg in cfgs {
        let mut model = load_model("ProductCompeting", PRODUCT_COMPETING_SPEC, cfg);
        let outcome = autosym::apply_reductions(&mut model, &ReductionOptions::default()).expect("no witness");
        let applied = match outcome.kind {
            ReductionKind::Applied { pipeline, symmetry: Some(a) } if pipeline.primary_projection().is_none() => a,
            other => panic!("expected applied symmetry, got {other:?}"),
        };
        let mut factors: Vec<String> = applied.group.split(" x ").map(str::to_owned).collect();
        factors.sort();
        assert_eq!(factors, vec!["Permutations(Big)", "Permutations(Small)"]);
        assert_eq!(explore_distinct(&model), 2016);
    }
}

const SUBGROUP_PERTURB_SPEC: &str = r#"---- MODULE SubgroupPerturb ----
EXTENDS Naturals
CONSTANTS Node, RingNext, Extra
VARIABLES active, extra
Init == active = [n \in Node |-> 0] /\ extra = [e \in Extra |-> 0]
Next == \/ \E n \in Node : active[n] = 0 /\ active[RingNext[n]] = 0
            /\ active' = [active EXCEPT ![n] = 1] /\ UNCHANGED extra
        \/ \E e \in Extra : extra[e] = 0 /\ extra' = [extra EXCEPT ![e] = 1] /\ UNCHANGED active
Inv == \A n \in Node : active[n] <= 1
====
"#;

#[test]
fn subgroup_selection_is_invariant_under_reordered_cfg_constants() {
    let _shared = STATS_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let ring_def = "RingNext <- RingNextDef";
    let tla = format!(
        "{}\n",
        SUBGROUP_PERTURB_SPEC.replace("====\n", "RingNextDef == (n1 :> n2) @@ (n2 :> n3) @@ (n3 :> n4) @@ (n4 :> n1)\n====\n")
    )
    .replace("EXTENDS Naturals", "EXTENDS Naturals, TLC")
    .replace("CONSTANTS Node, RingNext, Extra", "CONSTANTS Node, RingNext, Extra, n1, n2, n3, n4");

    let cfgs = [
        format!(
            "CONSTANTS\n  n1 = n1\n  n2 = n2\n  n3 = n3\n  n4 = n4\n  Node = {{n1, n2, n3, n4}}\n  {ring_def}\n  Extra = {{e1, e2, e3}}\nINIT Init\nNEXT Next\nINVARIANT Inv\n"
        ),
        format!(
            "CONSTANTS\n  Extra = {{e1, e2, e3}}\n  {ring_def}\n  Node = {{n1, n2, n3, n4}}\n  n4 = n4\n  n3 = n3\n  n2 = n2\n  n1 = n1\nINIT Init\nNEXT Next\nINVARIANT Inv\n"
        ),
    ];

    let mut expected_distinct = None;
    let mut expected_cert_kind = None;
    let sym_only_opts = ReductionOptions { noproject: true, ..ReductionOptions::default() };
    for cfg in &cfgs {
        let mut model = load_model("SubgroupPerturb", &tla, cfg);
        let outcome = autosym::apply_reductions(&mut model, &sym_only_opts).expect("no witness");
        let applied = match outcome.kind {
            ReductionKind::Applied { pipeline, symmetry: Some(a) } if pipeline.primary_projection().is_none() => a,
            other => panic!("expected applied subgroup symmetry, got {other:?}"),
        };
        let is_subgroup_cert = model.projection_certificate().is_some_and(|c| c.contains("GeneratedSubgroupSymmetry"));
        assert!(is_subgroup_cert, "expected subgroup certificate for {}, got {}", applied.group, applied.group);
        let distinct = explore_distinct(&model);
        if let Some(exp_d) = expected_distinct {
            assert_eq!(distinct, exp_d, "subgroup reduced state count drifted across cfg order");
            assert_eq!(Some(is_subgroup_cert), expected_cert_kind);
        } else {
            expected_distinct = Some(distinct);
            expected_cert_kind = Some(is_subgroup_cert);
        }
    }
}

const PROJ_VS_SYM_SPEC: &str = r#"---- MODULE ProjVsSymPerturb ----
EXTENDS Integers
CONSTANTS Actors, Vals
VARIABLES pc, buf, picked
Init == /\ pc = [a \in Actors |-> "idle"]
        /\ buf = [a \in Actors |-> 0]
        /\ picked = [a \in Actors |-> FALSE]
Start(a) == \E v \in Vals :
              /\ pc[a] = "idle"
              /\ (CHOOSE x \in Actors : x = a) = a
              /\ pc' = [pc EXCEPT ![a] = "busy"]
              /\ buf' = [buf EXCEPT ![a] = v]
              /\ picked' = [k \in Actors |-> k = a]
Finish(a) == /\ pc[a] = "busy"
             /\ buf[a] >= 0
             /\ pc' = [pc EXCEPT ![a] = "idle"]
             /\ UNCHANGED <<buf, picked>>
Next == \E a \in Actors : Start(a) \/ Finish(a)
Inv == /\ pc \in [Actors -> {"idle", "busy"}]
       /\ picked \in [Actors -> BOOLEAN]
       /\ \A a \in Actors : pc[a] = "busy" => buf[a] \in Vals
====
"#;

#[test]
fn projection_vs_symmetry_selection_is_invariant_under_reordered_cfg_constants() {
    let _shared = STATS_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let opts = ReductionOptions { optimize: true, ..ReductionOptions::default() };

    // Case A: 4 symmetric actors + 2 values -> uncomposable `phase-field-projection`
    // loses the bounded probe to `Permutations(Actors)` regardless of `.cfg` order.
    let sym_wins_cfgs = [
        "CONSTANTS\n  Actors = {a1, a2, a3, a4}\n  Vals = {0, 1}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        "CONSTANTS\n  Vals = {0, 1}\n  Actors = {a1, a2, a3, a4}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    ];
    let mut expected_sym_distinct = None;
    for cfg in sym_wins_cfgs {
        let mut model = load_model("ProjVsSymPerturb", PROJ_VS_SYM_SPEC, cfg);
        let outcome = autosym::apply_reductions(&mut model, &opts).expect("no witness");
        assert!(
            outcome.report.phases.iter().any(|(name, _)| *name == "projection vs symmetry probe"),
            "expected bounded projection-vs-symmetry probe to run: {:?}",
            outcome.report.phases
        );
        match outcome.kind {
            ReductionKind::Applied { pipeline, symmetry: Some(sym) } if pipeline.primary_projection().is_none() => {
                assert_eq!(sym.group, "Permutations(Actors)");
            }
            other => panic!("expected certified symmetry to beat uncomposable projection, got {other:?}"),
        }
        let distinct = explore_distinct(&model);
        if let Some(exp) = expected_sym_distinct {
            assert_eq!(distinct, exp);
        } else {
            expected_sym_distinct = Some(distinct);
        }
    }

    // Case B: 2 symmetric actors + 5 values -> `phase-field-projection` beats
    // `Permutations(Actors)` on the bounded probe regardless of `.cfg` order.
    let proj_wins_cfgs = [
        "CONSTANTS\n  Actors = {a1, a2}\n  Vals = {0, 1, 2, 3, 4}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        "CONSTANTS\n  Vals = {0, 1, 2, 3, 4}\n  Actors = {a1, a2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    ];
    let mut expected_proj_distinct = None;
    for cfg in proj_wins_cfgs {
        let mut model = load_model("ProjVsSymPerturb", PROJ_VS_SYM_SPEC, cfg);
        let outcome = autosym::apply_reductions(&mut model, &opts).expect("no witness");
        assert!(
            outcome.report.phases.iter().any(|(name, _)| *name == "projection vs symmetry probe"),
            "expected bounded projection-vs-symmetry probe to run: {:?}",
            outcome.report.phases
        );
        match outcome.kind {
            ReductionKind::Applied { pipeline, symmetry: None } => {
                let proj = pipeline.primary_projection().expect("expected phase-field-projection stage");
                assert_eq!(proj.rule, "phase-field-projection");
            }
            other => panic!("expected phase-field-projection to beat 2-actor symmetry, got {other:?}"),
        }
        let distinct = explore_distinct(&model);
        if let Some(exp) = expected_proj_distinct {
            assert_eq!(distinct, exp);
        } else {
            expected_proj_distinct = Some(distinct);
        }
    }
}

#[test]
fn default_mode_gates_optimize_only_projections_and_races_uncomposable_erasure_vs_symmetry() {
    let _shared = STATS_LOCK.read().unwrap_or_else(|e| e.into_inner());

    // 1. OptimizeOnly projections (`relative-age`, `history-summary`, `ordered-allocation`,
    //    `sequence-length`) must remain off in default mode and activate with `optimize: true`.
    let opt_only_cases: &[(&str, &str, &str, &str)] = &[
        ("Age", include_str!("../../../proofs/age/Age.tla"), include_str!("../../../proofs/age/Age.cfg"), "relative-age-projection"),
        (
            "Feedback",
            include_str!("../../../proofs/history/Feedback.tla"),
            include_str!("../../../proofs/history/Feedback.cfg"),
            "history-summary-projection",
        ),
        (
            "Nested",
            include_str!("../../../proofs/ordered/Nested.tla"),
            include_str!("../../../proofs/ordered/Nested.cfg"),
            "ordered-allocation-projection",
        ),
        (
            "SeqLen",
            r#"---- MODULE SeqLen ----
EXTENDS Naturals, Sequences
VARIABLE log
Init == log = <<>>
Grow == Len(log) < 3 /\ \E v \in {0, 1} : log' = Append(log, v)
Reset == Len(log) = 3 /\ log' = <<>>
Next == Grow \/ Reset
Inv == log \in Seq({0, 1})
====
"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            "sequence-length-projection",
        ),
    ];

    let default_no_sym = ReductionOptions { noautosymmetry: true, ..ReductionOptions::default() };
    let full_no_sym = ReductionOptions { noautosymmetry: true, optimize: true, ..ReductionOptions::default() };
    for (module, tla, cfg, rule) in opt_only_cases {
        let mut def_model = load_model(module, tla, cfg);
        let def_out = autosym::apply_reductions(&mut def_model, &default_no_sym).expect("no witness");
        match def_out.kind {
            ReductionKind::Applied { pipeline, symmetry: None } if pipeline.is_empty() => {}
            other => panic!("{module}: default mode must not apply OptimizeOnly rule {rule}, got {other:?}"),
        }

        let mut opt_model = load_model(module, tla, cfg);
        let opt_out = autosym::apply_reductions(&mut opt_model, &full_no_sym).expect("no witness");
        match opt_out.kind {
            ReductionKind::Applied { pipeline, symmetry: None } => {
                let proj = pipeline.primary_projection().expect("expected projection stage");
                assert_eq!(proj.rule, *rule, "{module}");
            }
            other => panic!("{module}: -optimize should apply {rule}, got {other:?}"),
        }
    }

    // 2. Broadened `race_projection_vs_symmetry` in default mode: an uncomposable
    //    `unobserved-state-projection` (erasing 2-valued `ghost` while `ChooseSymCertificate`
    //    proves 4-actor `Permutations(Actors)` with order 24) must lose the bounded probe to
    //    `Permutations(Actors)` instead of displacing the stronger symmetry group.
    let uncomposable_erasure = r#"---- MODULE UncomposableErasure ----
EXTENDS Integers
CONSTANT Actors
VARIABLES st, ghost
Init == st = [a \in Actors |-> 0] /\ ghost = 0
Flip(a) == /\ (CHOOSE x \in Actors : x = a) = a
           /\ st' = [st EXCEPT ![a] = 1 - @]
           /\ ghost' = 1 - ghost
Next == \E a \in Actors : Flip(a)
Inv == st \in [Actors -> {0, 1}]
====
"#;
    let erasure_cfg = "CONSTANT Actors = {a1, a2, a3, a4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mut race_model = load_model("UncomposableErasure", uncomposable_erasure, erasure_cfg);
    let race_out = autosym::apply_reductions(&mut race_model, &ReductionOptions::default()).expect("no witness");
    assert!(
        race_out.report.phases.iter().any(|(name, _)| *name == "projection vs symmetry probe"),
        "expected uncomposable unobserved-state-projection to race against symmetry: {:?}",
        race_out.report.phases
    );
    match race_out.kind {
        ReductionKind::Applied { pipeline, symmetry: Some(sym) } if pipeline.primary_projection().is_none() => {
            assert_eq!(sym.group, "Permutations(Actors)");
        }
        other => panic!("expected stronger Permutations(Actors) to beat uncomposable 2x erasure, got {other:?}"),
    }

    // 3. `DefaultSafe` declines a certified but non-merging `phase-field-projection`
    //    (zero-gain VIEW): `buf` ranges over `{0, 1}` so `phase_projection` certifies it,
    //    yet `Finish` only returns to `"idle"` when `buf = 0`, so no two reachable states
    //    merge; `-optimize` installs it while `DefaultSafe` declines it via `projection_merges`.
    let no_merge = r#"---- MODULE NoMergePhase ----
EXTENDS Integers
VARIABLES pc, buf
Init == pc = "idle" /\ buf = 0
Start == \E v \in {0, 1} : pc = "idle" /\ pc' = "busy" /\ buf' = v
Finish == pc = "busy" /\ buf = 0 /\ pc' = "idle" /\ UNCHANGED buf
Next == Start \/ Finish
Inv == pc \in {"idle", "busy"} /\ buf \in {0, 1}
====
"#;
    let nm_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let mut nm_opt = load_model("NoMergePhase", no_merge, nm_cfg);
    let nm_opt_out = autosym::apply_reductions(&mut nm_opt, &full_no_sym).expect("no witness");
    match nm_opt_out.kind {
        ReductionKind::Applied { pipeline, symmetry: None } => {
            let proj = pipeline.primary_projection().expect("expected phase-field-projection stage");
            assert_eq!(proj.rule, "phase-field-projection");
        }
        other => panic!("expected FullOptimize to certify NoMergePhase, got {other:?}"),
    }
    let mut nm_model = load_model("NoMergePhase", no_merge, nm_cfg);
    let nm_out = autosym::apply_reductions(&mut nm_model, &default_no_sym).expect("no witness");
    match nm_out.kind {
        ReductionKind::Applied { pipeline, symmetry: None } if pipeline.is_empty() => {}
        other => panic!("expected DefaultSafe to decline non-merging phase-field-projection, got {other:?}"),
    }
}

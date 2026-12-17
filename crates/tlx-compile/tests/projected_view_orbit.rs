//! End-to-end tests for direct encoded-word `ProjectedOrbit` canonicalization
//! on omitting variable-tuple `VIEW`s and `ProbeCtx` in-kernel `FpSet`
//! duplicate pre-filtering (`DedupMode`) for plain `ProjectedView` and
//! `ProjectedOrbit`.

use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_eval::model::autosym::{apply_reductions, ReductionKind, ReductionOptions};
use tlx_eval::InterpModel;
use tlx_layout::permute::AtomOrbits;
use tlx_layout::store::StoreRef;
use tlx_layout::{FcnWitness, Layout, Shape};
use tlx_runtime::fpset::{FpSet, MIN_SLOTS};
use tlx_runtime::{explore, FpConfig, Model, Options, Outcome, SuccessorEvent};
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use crate::support::{assert_dedup_matrix, backends as all_backends, native_backends, observe_shapes, DedupMatrix};

fn settings_c(paranoid: bool) -> Settings {
    Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("0".into()),
        "TLX_NATIVE_SYNC" => Some("1".into()),
        "TLX_PARANOID" if paranoid => Some("1".into()),
        _ => None,
    })
    .unwrap()
}

fn settings_ir(paranoid: bool) -> Settings {
    Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" => Some("1".into()),
        "TLX_PARANOID" if paranoid => Some("1".into()),
        _ => None,
    })
    .unwrap()
}

fn infer_layout_with_store(base: &InterpModel, store: Option<StoreRef>) -> Arc<Layout> {
    let orbits = if let Some(factors) = base.symmetry_factors() {
        AtomOrbits::from_factors(&factors)
    } else if let Some((cosets, factors)) = base.semi_factorized_symmetry() {
        AtomOrbits::from_semi_factorized(cosets, &factors)
    } else {
        AtomOrbits::from_group(base.symmetry_maps())
    };
    let mut shapes: Vec<Shape> = observe_shapes(base)
        .into_iter()
        .enumerate()
        .map(|(v, s)| {
            let l = base.scalarset_layouts().and_then(|ls| ls.get(v)).unwrap_or(&ScalarsetLayout::Plain);
            orbits.close_with_layout(&s, l)
        })
        .collect();
    if let Some(st) = store {
        for s in &mut shapes {
            if !matches!(s, Shape::Bool | Shape::Int { .. } | Shape::Atom(_)) {
                *s = Shape::Ref(st.clone());
            }
        }
    }
    Arc::new(Layout::new(shapes))
}

fn infer_layout(base: &InterpModel) -> Arc<Layout> {
    infer_layout_with_store(base, None)
}

fn assert_projected_note(model: &EncModel, expect_orbit: bool, label: &str) {
    let want =
        if expect_orbit { "view: projected variable-tuple fingerprint with orbit" } else { "view: projected variable-tuple fingerprint" };
    assert!(model.notes.iter().any(|n| n.contains(want)), "{label}: expected note containing {want:?}, got {:?}", model.notes);
    assert!(
        !model.notes.iter().any(|n| n.contains("view: fingerprints of the encoded VIEW")),
        "{label}: must not fall back to CompiledView, got {:?}",
        model.notes
    );
}

fn check_projected_model(
    label: &str,
    base: Arc<InterpModel>,
    layout: Arc<Layout>,
    expect_orbit: bool,
    want_strategy: &str,
    expect_zero_cb: bool,
) {
    assert_dedup_matrix(
        &DedupMatrix { label, check_deadlock: false, want_strategy, expect_zero_cb },
        base,
        layout,
        all_backends,
        |model, tag| assert_projected_note(model, expect_orbit, tag),
    );
}

/// Omitting tuple `VIEW` with non-contiguous, reordered, and sub-word
/// bit-packed retained variables (`<<v3, v1>>` omitting `v0, v2`, plus nested
/// tuple `<<v3, <<v1>>>>` and 0-ary def indirection), both plain `ProjectedView`
/// and certified `ProjectedOrbit`, including `TLX_VALUE_STORE=1` (`Shape::Ref`)
/// and `TLX_PARANOID=1`.
#[test]
fn omitting_reordered_bitpacked_projected_view_and_orbit() {
    let variants = [("flat_reordered", "V == <<v3, v1>>"), ("nested_reordered", "Sub == <<v1>>\nV == <<v3, Sub>>")];
    for (vlabel, view_def) in variants {
        let src = format!(
            r#"---- MODULE ReorderedBitPacked_{vlabel} ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES v0, v1, v2, v3
Init == v0 = 0 /\ v1 = FALSE /\ v2 = 0 /\ v3 = [p \in P |-> 0]
Step ==
  \E p \in P :
    /\ v3[p] < 2
    /\ v3' = [v3 EXCEPT ![p] = @ + 1]
    /\ v1' = ~v1
    /\ v0' = (v0 + 1) % 3
    /\ v2' = (v2 + 2) % 3
Next == Step \/ UNCHANGED <<v0, v1, v2, v3>>
Inv == \A p \in P : v3[p] <= 2
{view_def}
====
"#
        );
        let cfg = "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\nCHECK_DEADLOCK FALSE\n";

        // (a) Plain ProjectedView (no symmetry) with bit-packed `v1` (`Bool`) and `v3` (`Fcn`).
        let plain_base = Arc::new(tlx_testkit::spec::load(&src, cfg));
        assert!(!plain_base.has_projected_symmetry());
        let layout = infer_layout(&plain_base);
        // Verify `v1` is sub-word bit-packed in `layout` (`FieldLoc::Bits`).
        assert!(matches!(layout.var_loc(1), tlx_layout::pack::FieldLoc::Bits(_)), "{vlabel}: expected v1 bit-packed");
        check_projected_model(&format!("plain_{vlabel}"), plain_base.clone(), layout.clone(), false, "projected_view_fp_fn", true);

        // (b) Certified omitting tuple VIEW + symmetry (`ProjectedOrbit`, `SmallOrbitTable`).
        let mut sym_base = tlx_testkit::spec::load(&src, cfg);
        let outcome = apply_reductions(&mut sym_base, &ReductionOptions::default()).unwrap();
        assert!(
            matches!(outcome.kind, ReductionKind::Applied { symmetry: Some(_), .. }),
            "{vlabel}: expected certified autosym over omitting VIEW, got {:?}",
            outcome.kind
        );
        assert!(sym_base.has_projected_symmetry(), "{vlabel}: expected projected symmetry");
        let sym_base = Arc::new(sym_base);
        check_projected_model(&format!("orbit_{vlabel}"), sym_base.clone(), layout.clone(), true, "projected_small_orbit_fp_fn", true);

        // (c) Same `ProjectedOrbit` under `TLX_VALUE_STORE=1` (`Shape::Ref` for `v3`, bit-packed `v1`).
        let store = StoreRef::new(1 << 20);
        let ref_layout = infer_layout_with_store(&sym_base, Some(store));
        assert!(matches!(ref_layout.vars[3], Shape::Ref(_)), "{vlabel}: expected v3 stored as Shape::Ref");
        let interp = explore(&*sym_base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        for paranoid in [false, true] {
            for (backend, settings) in all_backends(paranoid) {
                let model = EncModel::new(sym_base.clone(), ref_layout.clone(), vec![], &settings);
                assert_projected_note(&model, true, &format!("ref_{vlabel} {backend} paranoid={paranoid}"));
                assert_eq!(model.dedup_strategy(), "none", "Shape::Ref must disable ProbeCtx dedup");
                let rep = explore(&model, &Options { workers: 2, check_deadlock: false, ..Default::default() });
                assert_eq!(rep.outcome, Outcome::Ok);
                assert_eq!(rep.stats.distinct, interp.stats.distinct, "ref_{vlabel} {backend} paranoid={paranoid}");
            }
        }
    }
}

/// Certified omitting tuple `VIEW` with:
/// - `Int` scalarset symmetry (`ScalarsetLayout::IntKey` on retained slot +
///   unpermuted `Plain` `Int` slot in the same range `1..3` + omitted slot),
/// - `Model` / `Str` factorized symmetry (`|G| <= 256` `SmallOrbitTable` and
///   `|G| > 256` `FactorSymmetry`), and
/// - explicit non-full cyclic subgroup (`C_4`) with `Shape::Ref` store pressure (`RefDigests`).
#[test]
fn projected_orbit_int_scalarset_model_str_small_large_and_explicit_ref_pressure() {
    // 2a. `Int` scalarset (`1..3`) with `ScalarsetLayout::IntKey` on `k` (var 2),
    //     unpermuted `Plain` `Int` counter `c` (var 1) in the SAME `1..3` range,
    //     and omitted `ghost` (var 0); reordered `VIEW == <<c, k>>`.
    let int_src = r#"---- MODULE IntScalarsetProj ----
EXTENDS Naturals
VARIABLES ghost, c, k
Init == ghost = 0 /\ c = 1 /\ k \in 1..3
Next ==
  \/ (c < 3 /\ c' = c + 1 /\ k' \in 1..3 /\ ghost' = (ghost + 1) % 3)
  \/ UNCHANGED <<ghost, c, k>>
Inv == c \in 1..3 /\ k \in 1..3
V == <<c, k>>
====
"#;
    let int_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\nCHECK_DEADLOCK FALSE\n";
    let mut int_base = tlx_testkit::spec::load(int_src, int_cfg);
    let swap12: HashMap<SymAtom, Value> = [(SymAtom::Int(1), Value::Int(2)), (SymAtom::Int(2), Value::Int(1))].into_iter().collect();
    let swap23: HashMap<SymAtom, Value> = [(SymAtom::Int(2), Value::Int(3)), (SymAtom::Int(3), Value::Int(2))].into_iter().collect();
    int_base
        .apply_symmetry_with_layout(
            vec![swap12.clone(), swap23.clone()],
            Some(vec![ScalarsetLayout::Plain, ScalarsetLayout::Plain, ScalarsetLayout::IntKey]),
        )
        .unwrap();
    int_base.install_view_projection();
    let int_base = Arc::new(int_base);

    // Reference oracle: identical model without `ghost` and without `VIEW` so
    // `InterpModel` applies `ScalarsetLayout::Plain` to `c` and `IntKey` to `k`.
    let ref_int_src = r#"---- MODULE IntScalarsetRef ----
EXTENDS Naturals
VARIABLES c, k
Init == c = 1 /\ k \in 1..3
Next ==
  \/ (c < 3 /\ c' = c + 1 /\ k' \in 1..3)
  \/ UNCHANGED <<c, k>>
Inv == c \in 1..3 /\ k \in 1..3
====
"#;
    let mut ref_int_base = tlx_testkit::spec::load(ref_int_src, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
    ref_int_base.apply_symmetry_with_layout(vec![swap12, swap23], Some(vec![ScalarsetLayout::Plain, ScalarsetLayout::IntKey])).unwrap();
    let ref_interp = explore(&ref_int_base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(ref_interp.outcome, Outcome::Ok);
    // `c \in 1..3` is Plain (3 distinct values), `k \in 1..3` is IntKey (1 orbit): 3 * 1 = 3 distinct states.
    assert_eq!(ref_interp.stats.distinct, 3, "IntKey reduces k to 1 orbit while keeping Plain c at 3 values");

    let int_layout = infer_layout(&int_base);
    for paranoid in [false, true] {
        for (backend, settings) in all_backends(paranoid) {
            let model = EncModel::new(int_base.clone(), int_layout.clone(), vec![], &settings);
            assert_projected_note(&model, true, &format!("int_scalarset {backend} paranoid={paranoid}"));
            let want_strat = if paranoid { "none" } else { "projected_small_orbit_fp_fn" };
            assert_eq!(model.dedup_strategy(), want_strat, "int_scalarset {backend} paranoid={paranoid}");
            let rep = explore(&model, &Options { workers: 2, check_deadlock: false, ..Default::default() });
            assert_eq!(rep.outcome, Outcome::Ok);
            assert_eq!(rep.stats.distinct, ref_interp.stats.distinct, "int_scalarset {backend} paranoid={paranoid}");
            if !paranoid && backend != "ir" {
                assert_eq!(model.emit_cb_calls(), 0, "int_scalarset {backend} zero emit_cb");
            }
        }
    }

    // Also test `Int` scalarset (`IntKey`) when retained `k` is stored as `Shape::Ref` (`TLX_VALUE_STORE=1`).
    let int_ref_layout =
        Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 1, hi: 3 }, Shape::Ref(StoreRef::new(1 << 20))]));
    for paranoid in [false, true] {
        let model = EncModel::new(int_base.clone(), int_ref_layout.clone(), vec![], &settings_c(paranoid));
        assert_projected_note(&model, true, &format!("int_scalarset_ref paranoid={paranoid}"));
        let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(rep.outcome, Outcome::Ok);
        assert_eq!(rep.stats.distinct, 3, "int_scalarset_ref paranoid={paranoid}");
    }

    // 2b. Opaque `Str` scalarset (`|G| = 6 <= 256` -> `SmallOrbitTable`) + omitting VIEW.
    let str_src = r#"---- MODULE StrProjectedOrbit ----
EXTENDS Naturals, FiniteSets
CONSTANT S
VARIABLES active, leader, ghost
Init == active = {} /\ leader = 0 /\ ghost = 0
Next ==
  \/ (\E x \in S : active' = active \cup {x} /\ leader' = (leader + 1) % 2 /\ ghost' = (ghost + 1) % 3)
  \/ UNCHANGED <<active, leader, ghost>>
Inv == Cardinality(active) <= 3
V == <<leader, active>>
====
"#;
    let str_cfg = "CONSTANT S = {\"a\", \"b\", \"c\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\nCHECK_DEADLOCK FALSE\n";
    let mut str_base = tlx_testkit::spec::load(str_src, str_cfg);
    let str_out = apply_reductions(&mut str_base, &ReductionOptions::default()).unwrap();
    assert!(
        matches!(str_out.kind, ReductionKind::Applied { symmetry: Some(_), .. }),
        "Str scalarset autosym must certify over omitting VIEW, got {:?}",
        str_out.kind
    );
    assert!(str_base.has_projected_symmetry());
    let str_base = Arc::new(str_base);
    let str_layout = infer_layout(&str_base);
    check_projected_model("str_small_orbit", str_base, str_layout, true, "projected_small_orbit_fp_fn", true);

    // 2c. Large factorized symmetry (`S_6`, `|G| = 720 > 256` -> `FactorSymmetry`) + omitting VIEW.
    let s6_src = r#"---- MODULE S6ProjectedOrbit ----
EXTENDS Naturals, FiniteSets
CONSTANT N
VARIABLES ghost, active, tag
Init == ghost = 0 /\ active = {} /\ tag = 0
Next ==
  \/ (\E n \in N : active' = active \cup {n} /\ tag' = 1 - tag /\ ghost' = (ghost + 1) % 3)
  \/ (\E n \in active : active' = active \ {n} /\ UNCHANGED <<tag, ghost>>)
  \/ UNCHANGED <<ghost, active, tag>>
Inv == Cardinality(active) <= 6
V == <<tag, active>>
====
"#;
    let s6_cfg = "CONSTANT N = {n1, n2, n3, n4, n5, n6}\nINIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\nCHECK_DEADLOCK FALSE\n";
    let mut s6_base = tlx_testkit::spec::load(s6_src, s6_cfg);
    let s6_out = apply_reductions(&mut s6_base, &ReductionOptions::default()).unwrap();
    assert!(
        matches!(s6_out.kind, ReductionKind::Applied { symmetry: Some(_), .. }),
        "S6 autosym must certify over omitting VIEW, got {:?}",
        s6_out.kind
    );
    assert!(s6_base.has_projected_symmetry());
    let s6_base = Arc::new(s6_base);
    let s6_layout = infer_layout(&s6_base);
    check_projected_model("s6_factor_sym", s6_base.clone(), s6_layout, true, "projected_factor_sym_fp_fn", true);

    // 2d. Explicit cyclic `C_4` subgroup + `Shape::Ref` + tight store pressure (`RefDigests`).
    let c4_src = r#"---- MODULE ExplicitC4ProjRef ----
EXTENDS Naturals
CONSTANTS n0, n1, n2, n3
VARIABLES ring, tok, ghost
Nodes == {n0, n1, n2, n3}
Init == ring = [x \in Nodes |-> 0] /\ tok = n0 /\ ghost = 0
Next ==
  \/ (\E x \in Nodes : ring' = [ring EXCEPT ![x] = 1 - @] /\ tok' = x /\ ghost' = (ghost + 1) % 2)
  \/ UNCHANGED <<ring, tok, ghost>>
V == <<tok, ring>>
====
"#;
    let c4_cfg = "CONSTANTS n0 = n0 n1 = n1 n2 = n2 n3 = n3\nINIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n";
    let mut c4_base = tlx_testkit::spec::load(c4_src, c4_cfg);
    let rot1: HashMap<SymAtom, Value> = [
        (SymAtom::Model(tlx_value::Sym::new("n0")), Value::model_value("n1")),
        (SymAtom::Model(tlx_value::Sym::new("n1")), Value::model_value("n2")),
        (SymAtom::Model(tlx_value::Sym::new("n2")), Value::model_value("n3")),
        (SymAtom::Model(tlx_value::Sym::new("n3")), Value::model_value("n0")),
    ]
    .into_iter()
    .collect();
    c4_base.apply_symmetry(vec![rot1]).unwrap();
    c4_base.install_view_projection();
    let c4_base = Arc::new(c4_base);
    let c4_interp = explore(&*c4_base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    let store = StoreRef::new(1 << 20);
    let c4_ref_layout = infer_layout_with_store(&c4_base, Some(store.clone()));
    // Mark store full to exercise `store_pressure()` -> `RefDigests` path on `ProjectedOrbit::Explicit`!
    store.mark_full();
    for paranoid in [false, true] {
        let model = EncModel::new(c4_base.clone(), c4_ref_layout.clone(), vec![], &settings_ir(paranoid));
        assert_projected_note(&model, true, &format!("c4_ref_pressure paranoid={paranoid}"));
        let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(rep.outcome, Outcome::Ok);
        assert_eq!(rep.stats.distinct, c4_interp.stats.distinct, "c4_ref_pressure paranoid={paranoid}");
    }
}

/// Certified `-optimize` `FreshAllocChoose` (`Aut(2) x Permutations(Hash)`
/// with `View == <<ledger, received>>`): confirm `ProjectedOrbit` activates
/// (instead of `CompiledView` or `Fingerprint::Values`), `ProbeCtx` dedup runs
/// with 0 `emit_cb` calls on plain layout, and `TLX_VALUE_STORE=1` +
/// `TLX_PARANOID=1` match `-interp` distinct counts and `-tlc` safety verdicts.
#[test]
fn fresh_alloc_choose_uses_projected_orbit_and_dedup() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../proofs/symmetry");
    let tla = std::fs::read_to_string(fixture.join("FreshAllocChoose.tla")).unwrap();
    let cfg = std::fs::read_to_string(fixture.join("FreshAllocChoose.cfg")).unwrap();

    // Unreduced `-tlc` safety verdict baseline.
    let tlc_base = tlx_testkit::spec::load(&tla, &cfg);
    let tlc_rep = explore(&tlc_base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(tlc_rep.outcome, Outcome::Ok, "FreshAllocChoose baseline safety verdict");

    // Certified `-optimize` model with `Aut(2) x Permutations(Hash)` + omitting `View == <<ledger, received>>`.
    let mut opt_base = tlx_testkit::spec::load(&tla, &cfg);
    let red = apply_reductions(&mut opt_base, &ReductionOptions { optimize: true, ..Default::default() }).unwrap();
    assert!(
        matches!(red.kind, ReductionKind::Applied { symmetry: Some(_), .. }),
        "FreshAllocChoose -optimize must certify symmetry, got {:?}",
        red.kind
    );
    assert!(opt_base.has_projected_symmetry(), "FreshAllocChoose must have projected symmetry");
    let opt_base = Arc::new(opt_base);
    let interp_rep = explore(&*opt_base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(interp_rep.outcome, Outcome::Ok);
    assert!(
        tlc_rep.stats.distinct >= interp_rep.stats.distinct * 2,
        "expected >= 2x reduction: unreduced={}, reduced={}",
        tlc_rep.stats.distinct,
        interp_rep.stats.distinct
    );

    // Also verify the production `driver::check` pipeline activates `ProjectedOrbit` directly.
    let (drv_model, drv_rep) =
        tlx_compile::enc::check(opt_base.clone(), &Options { workers: 1, check_deadlock: false, ..Default::default() }, 4)
            .expect("FreshAllocChoose enc::check");
    assert_projected_note(&drv_model, true, "FreshAllocChoose driver::check");
    assert_eq!(drv_rep.outcome, Outcome::Ok);
    assert_eq!(drv_rep.stats.distinct, interp_rep.stats.distinct, "FreshAllocChoose driver::check distinct");

    // Plain layout: ProjectedOrbit + SemiFactorSymmetry + ProbeCtx dedup (0 emit_cb calls).
    let plain_layout = infer_layout(&opt_base);
    check_projected_model("FreshAllocChoose", opt_base.clone(), plain_layout, true, "projected_semi_factor_sym_fp_fn", true);

    // Value-store layout (`TLX_VALUE_STORE=1`, `Shape::Ref`): ProjectedOrbit still activates!
    let ref_layout = infer_layout_with_store(&opt_base, Some(StoreRef::new(1 << 20)));
    for paranoid in [false, true] {
        for (backend, settings) in all_backends(paranoid) {
            let model = EncModel::new(opt_base.clone(), ref_layout.clone(), vec![], &settings);
            assert_projected_note(&model, true, &format!("FreshAllocChoose_ref {backend} paranoid={paranoid}"));
            assert_eq!(model.dedup_strategy(), "none", "FreshAllocChoose Shape::Ref disables dedup");
            let rep = explore(&model, &Options { workers: 2, check_deadlock: false, ..Default::default() });
            assert_eq!(rep.outcome, Outcome::Ok);
            assert_eq!(rep.stats.distinct, interp_rep.stats.distinct, "FreshAllocChoose_ref {backend} paranoid={paranoid}");
        }
    }
}

/// `ProbeCtx` `can_dedup` verification: positive proof that `SuccessorEvent::Filtered`
/// fires in-kernel for both plain `ProjectedView` (including dynamic witnesses)
/// and `ProjectedOrbit` (`SmallOrbitTable` and `FactorSymmetry`), and that dedup
/// disables cleanly for `ACTION_CONSTRAINT`, `TLX_PARANOID=1`, `Shape::Dyn`,
/// and `TLX_ESCAPE=1` (with `TLX_ESCAPE=1` preserving exact projected-orbit counts).
#[test]
fn probe_ctx_dedup_projected_view_orbit_and_disable_gates() {
    // 4a. Plain `ProjectedView` with `FcnWitness::Dynamic` on retained var `f`
    //     and omitted var `omit` -> `projected_view_fp_fn`, in-kernel filtering fires.
    let dyn_wit_src = r#"---- MODULE ProjDynWitnessDedup ----
EXTENDS Naturals
VARIABLES f, omit
Init == f = <<1, 2>> /\ omit = 0
Next == omit' = (omit + 1) % 3 /\ (f' = <<1, 2>> \/ f' = [i \in {1, 2} |-> i])
V == <<f>>
====
"#;
    let dyn_wit_base = Arc::new(tlx_testkit::spec::load(dyn_wit_src, "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n"));
    let dyn_wit_layout = Arc::new(Layout::new(vec![
        Shape::Fcn {
            dom: Arc::from([Value::Int(1), Value::Int(2)]),
            range: Box::new(Shape::Int { lo: 1, hi: 2 }),
            witness: FcnWitness::Dynamic,
            key_variants: Arc::from([]),
        },
        Shape::Int { lo: 0, hi: 2 },
    ]));
    for (backend, settings) in native_backends(false) {
        let model = EncModel::new(dyn_wit_base.clone(), dyn_wit_layout.clone(), vec![], &settings);
        assert_projected_note(&model, false, &format!("dyn_wit {backend}"));
        assert_eq!(model.dedup_strategy(), "projected_view_fp_fn", "dyn_wit {backend}");
        let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(rep.outcome, Outcome::Ok);
        assert_eq!(rep.stats.distinct, 1, "dyn_wit {backend}: dynamic witnesses must hash identically");
        assert_eq!(model.emit_cb_calls(), 0, "dyn_wit {backend}: zero emit_cb");

        // Direct `successors_pipelined_dedup` proof: after inserting the init state's fp,
        // ALL successors (even with different `omit'` and different witness) are pre-filtered!
        let mut init_st = None;
        model.init_states(&mut |st| init_st = Some(st)).unwrap();
        let s0 = init_st.unwrap();
        let seen = FpSet::with_config(FpConfig::fixed(MIN_SLOTS));
        assert!(seen.try_insert(model.fingerprint(&s0)).unwrap());
        let (mut emitted, mut filtered) = (0u64, 0u64);
        model
            .successors_pipelined_dedup(&s0, true, Some(seen.probe()), &mut |ev| {
                match ev {
                    SuccessorEvent::Emit(_, _) => emitted += 1,
                    SuccessorEvent::Filtered { count, .. } => filtered += count,
                    SuccessorEvent::Flush => {}
                }
                true
            })
            .unwrap();
        assert_eq!(emitted, 0, "dyn_wit {backend}: all projected-duplicate successors must be filtered");
        assert_eq!(filtered, 2, "dyn_wit {backend}: both witness-equivalent successors must count as filtered");
    }

    // 4b. Direct `successors_pipelined_dedup` proof on `ProjectedOrbit` (`SmallOrbitTable`).
    let orb_src = r#"---- MODULE ProjOrbitFilterProof ----
EXTENDS Naturals, FiniteSets
CONSTANT P
VARIABLES s, ghost
Init == (\E p \in P : s = {p}) /\ ghost = 0
Next == \E p \in P : s' = {p} /\ ghost' = (ghost + 1) % 3
V == <<s>>
====
"#;
    let orb_cfg = "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n";
    let mut orb_base = tlx_testkit::spec::load(orb_src, orb_cfg);
    apply_reductions(&mut orb_base, &ReductionOptions::default()).unwrap();
    assert!(orb_base.has_projected_symmetry());
    let orb_base = Arc::new(orb_base);
    let orb_layout = infer_layout(&orb_base);
    for (backend, settings) in native_backends(false) {
        let model = EncModel::new(orb_base.clone(), orb_layout.clone(), vec![], &settings);
        assert_eq!(model.dedup_strategy(), "projected_small_orbit_fp_fn", "orb_filter {backend}");
        let mut init_st = None;
        model.init_states(&mut |st| init_st = Some(st)).unwrap();
        let s0 = init_st.unwrap();
        let seen = FpSet::with_config(FpConfig::fixed(MIN_SLOTS));
        assert!(seen.try_insert(model.fingerprint(&s0)).unwrap());
        let (mut emitted, mut filtered) = (0u64, 0u64);
        model
            .successors_pipelined_dedup(&s0, true, Some(seen.probe()), &mut |ev| {
                match ev {
                    SuccessorEvent::Emit(_, _) => emitted += 1,
                    SuccessorEvent::Filtered { count, .. } => filtered += count,
                    SuccessorEvent::Flush => {}
                }
                true
            })
            .unwrap();
        assert_eq!(emitted, 0, "orb_filter {backend}: all 3 symmetric images must be pre-filtered");
        assert_eq!(filtered, 3, "orb_filter {backend}: exact filtered count");
        assert_eq!(model.emit_cb_calls(), 0, "orb_filter {backend}: 0 emit_cb");
    }

    // 4c. Disable gates: `ACTION_CONSTRAINT`, `TLX_PARANOID=1`, `Shape::Dyn`, and `TLX_ESCAPE=1`.
    let ac_src = r#"---- MODULE ProjActionConstraint ----
EXTENDS Naturals
VARIABLES x, omit
Init == x = 0 /\ omit = 0
Next == x' = (x + 1) % 3 /\ omit' = (omit + 1) % 2
AC == x' /= x
V == <<x>>
====
"#;
    let ac_base = Arc::new(tlx_testkit::spec::load(ac_src, "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\nVIEW V\nCHECK_DEADLOCK FALSE\n"));
    let ac_layout = infer_layout(&ac_base);
    let ac_model = EncModel::new(ac_base, ac_layout, vec![], &settings_c(false));
    assert_projected_note(&ac_model, false, "action_constraint");
    assert_eq!(ac_model.dedup_strategy(), "none", "ACTION_CONSTRAINT must disable ProbeCtx dedup");

    // `CONSTRAINT` on an uncertified plain `ProjectedView` can distinguish two
    // states with the same projected VIEW: a successor outside the constraint
    // must still reach `Worker::add_successor` so invariants are checked on it
    // (both in default mode and in `-tlc` compatibility mode).
    let cst_src = r#"---- MODULE ProjStateConstraintInv ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = x /\ y' = 1
C == y = 0
Inv == y = 0
V == <<x>>
====
"#;
    let cst_cfg = "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\nVIEW V\nCHECK_DEADLOCK FALSE\n";
    for compat in [false, true] {
        let mut cst_base = tlx_testkit::spec::load(cst_src, cst_cfg);
        cst_base.compatibility = compat;
        let cst_base = Arc::new(cst_base);
        let cst_interp = explore(&*cst_base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(cst_interp.outcome, Outcome::InvariantViolated("Inv".into()), "compat={compat} interp");
        assert_eq!((cst_interp.stats.generated, cst_interp.stats.distinct), (2, 1), "compat={compat} interp counts");

        let cst_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 1 }, Shape::Int { lo: 0, hi: 1 }]));
        for paranoid in [false, true] {
            for (backend, settings) in all_backends(paranoid) {
                let model = EncModel::new(cst_base.clone(), cst_layout.clone(), vec![], &settings);
                assert_projected_note(&model, false, &format!("state_constraint compat={compat} {backend} paranoid={paranoid}"));
                assert_eq!(
                    model.dedup_strategy(),
                    "none",
                    "state CONSTRAINT on uncertified ProjectedView must disable ProbeCtx dedup (compat={compat} {backend})"
                );
                let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
                assert_eq!(
                    rep.outcome,
                    Outcome::InvariantViolated("Inv".into()),
                    "compat={compat} {backend} paranoid={paranoid} must report Inv violation on out-of-constraint successor"
                );
                assert_eq!(
                    (rep.stats.generated, rep.stats.distinct),
                    (cst_interp.stats.generated, cst_interp.stats.distinct),
                    "compat={compat} {backend} paranoid={paranoid} counts"
                );
            }
        }
    }

    // `Shape::Dyn` in a retained variable disables `ProbeCtx` dedup cleanly.
    let dyn_base = Arc::new(tlx_testkit::spec::load(ac_src, "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n"));
    let dyn_layout = Arc::new(Layout::new(vec![Shape::Dyn, Shape::Int { lo: 0, hi: 1 }]));
    let dyn_model = EncModel::new(dyn_base, dyn_layout, vec![], &settings_c(false));
    assert_projected_note(&dyn_model, false, "retained_dyn");
    assert_eq!(dyn_model.dedup_strategy(), "none", "Shape::Dyn in retained var must disable ProbeCtx dedup");

    // `TLX_ESCAPE=1` with `has_projected_symmetry()` falls back cleanly to `Fingerprint::Values`
    // and disables dedup while preserving exact projected-orbit distinct counts.
    let esc_settings = Settings::from_lookup(|k| match k {
        "TLX_ESCAPE" | "TLX_NO_NATIVE" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    let esc_model = EncModel::new(orb_base.clone(), orb_layout, vec![], &esc_settings);
    assert_eq!(esc_model.dedup_strategy(), "none", "TLX_ESCAPE=1 must disable dedup");
    let esc_rep = explore(&esc_model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    let orb_interp = explore(&*orb_base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(esc_rep.outcome, Outcome::Ok);
    assert_eq!(esc_rep.stats.distinct, orb_interp.stats.distinct, "TLX_ESCAPE=1 projected orbit must match interp");
}

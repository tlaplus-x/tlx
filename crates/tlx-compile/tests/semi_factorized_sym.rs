//! Integration & property tests for `SymmetryEngine::SemiFactorized`
//! (`H x prod_g Sym(K_g)`):
//! - coupled `Aut(A, B; order 2) x Sym(K)` (`|K| = 3, 4, 5`),
//! - cyclic `C_4 x Sym(K)` and dihedral `D_4 x Sym(K1) x Sym(K2)` (3+ sorts, multiple full factors),
//! - syntactic perturbations (reversed constant declarations, `Str` and position-typed `Int` scalarset
//!   full factors, with and without omitting tuple `VIEW`),
//! - `ProbeCtx` dedup (`semi_factor_sym_fp_fn` / `projected_semi_factor_sym_fp_fn`, `0 emit_cb` calls)
//!   and `|H| > 16` dedup disable gate,
//! - `Shape::Ref` (including `store.mark_full()` pressure), `Shape::Dyn`, `SymView`, and `TLX_PARANOID=1`.

use std::collections::HashMap;
use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_eval::InterpModel;
use tlx_layout::permute::AtomOrbits;
use tlx_layout::store::StoreRef;
use tlx_layout::{Layout, Shape};
use tlx_runtime::{explore, Options, Outcome};
use tlx_value::{ScalarsetLayout, Sym, SymAtom, Value};

use crate::support::{assert_dedup_matrix, backends, observe_shapes, DedupMatrix};

fn infer_layout(base: &InterpModel, store: Option<StoreRef>) -> Arc<Layout> {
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
            if !matches!(s, Shape::Bool | Shape::Atom(_) | Shape::Int { .. }) {
                *s = Shape::Ref(st.clone());
            }
        }
    }
    Arc::new(Layout::new(shapes))
}

fn perm_from_pairs(pairs: &[(SymAtom, Value)]) -> HashMap<SymAtom, Value> {
    pairs.iter().filter(|(k, v)| k.to_value() != *v).map(|(k, v)| (*k, v.clone())).collect()
}

fn full_sym_gens(atoms: &[SymAtom]) -> Vec<HashMap<SymAtom, Value>> {
    atoms.windows(2).map(|w| perm_from_pairs(&[(w[0], w[1].to_value()), (w[1], w[0].to_value())])).collect()
}

fn cycle_gen(atoms: &[SymAtom]) -> HashMap<SymAtom, Value> {
    let n = atoms.len();
    let pairs: Vec<(SymAtom, Value)> = (0..n).map(|i| (atoms[i], atoms[(i + 1) % n].to_value())).collect();
    perm_from_pairs(&pairs)
}

fn reflect_gen(atoms: &[SymAtom]) -> HashMap<SymAtom, Value> {
    let n = atoms.len();
    let pairs: Vec<(SymAtom, Value)> = (0..n).map(|i| (atoms[i], atoms[(n - 1 - i) % n].to_value())).collect();
    perm_from_pairs(&pairs)
}

/// Coupled `Aut(A, B; order 2) x Sym(K)` across `|K| = 3, 4, 5`, reversed
/// constant declarations, and with/without omitting tuple `VIEW`:
/// verify `SymmetryEngine::SemiFactorized` activates with `ProbeCtx` dedup
/// (`0 emit_cb` calls) and matches `InterpModel` across all backends and `TLX_PARANOID=1`.
#[test]
fn coupled_aut2_times_sym_k_full_and_projected_view() {
    for (k_len, reversed, with_view) in [(3, false, false), (4, false, true), (4, true, true), (5, false, false)] {
        let k_names: Vec<String> = (1..=k_len).map(|i| format!("k{i}")).collect();
        let k_decl = if reversed {
            let mut r = k_names.clone();
            r.reverse();
            format!("{{{}}}", r.join(", "))
        } else {
            format!("{{{}}}", k_names.join(", "))
        };
        let a_decl = if reversed { "{a2, a1}" } else { "{a1, a2}" };
        let b_decl = if reversed { "{b2, b1}" } else { "{b1, b2}" };
        let src = r#"---- MODULE CoupledSemi ----
EXTENDS Integers, TLC
CONSTANTS A, B, K, a1, a2, b1, b2
VARIABLES owner, slot, log
Pair == (a1 :> b1) @@ (a2 :> b2)
V == <<owner, slot>>
Init == owner = a1 /\ slot = [k \in K |-> b1] /\ log = 0
Next ==
  \/ \E a \in A, k \in K : owner' = a /\ slot' = [slot EXCEPT ![k] = Pair[a]] /\ log' = (log + 1) % 2
  \/ \E k \in K : owner' = owner /\ slot' = [slot EXCEPT ![k] = b1] /\ log' = log
====
"#;
        let view_line = if with_view { "VIEW V\n" } else { "" };
        let cfg = format!(
            "CONSTANTS A = {a_decl} B = {b_decl} K = {k_decl} a1 = a1 a2 = a2 b1 = b1 b2 = b2\nINIT Init\nNEXT Next\n{view_line}CHECK_DEADLOCK FALSE\n"
        );
        let mut base = tlx_testkit::spec::load(src, &cfg);
        let a = [SymAtom::Model(Sym::new("a1")), SymAtom::Model(Sym::new("a2"))];
        let b = [SymAtom::Model(Sym::new("b1")), SymAtom::Model(Sym::new("b2"))];
        let ks: Vec<SymAtom> = k_names.iter().map(|n| SymAtom::Model(Sym::new(n))).collect();
        let aut2 = perm_from_pairs(&[(a[0], a[1].to_value()), (a[1], a[0].to_value()), (b[0], b[1].to_value()), (b[1], b[0].to_value())]);
        let mut gens = vec![aut2];
        gens.extend(full_sym_gens(&ks));
        base.apply_symmetry(gens).unwrap();
        if with_view {
            base.install_view_projection();
        }
        assert!(base.semi_factorized_symmetry().is_some(), "Aut(2) x S_{k_len} must be SemiFactorized");
        let base = Arc::new(base);
        let layout = infer_layout(&base, None);
        let want_strategy = if with_view { "projected_semi_factor_sym_fp_fn" } else { "semi_factor_sym_fp_fn" };
        let label = format!("aut2_k{k_len}_rev{reversed}_view{with_view}");
        assert_dedup_matrix(
            &DedupMatrix { label: &label, check_deadlock: false, want_strategy, expect_zero_cb: true },
            base,
            layout,
            backends,
            |_, _| {},
        );
    }
}

/// Cyclic `C_4 x Sym(K)` and dihedral `D_4 x Sym(K1) x Sym(K2)` (3+ sorts,
/// multiple full factors including `Str` scalarsets), plus `SymView` (compiled
/// non-tuple `VIEW`), `Shape::Ref` under `store.mark_full()`, and `Shape::Dyn`.
#[test]
fn cyclic_dihedral_multi_factor_ref_pressure_dyn_and_sym_view() {
    // 1. D_4 x Sym(K1: Model) x Sym(K2: Str) (order 8 * 6 * 6 = 288)
    let src = r#"---- MODULE DihedralMulti ----
EXTENDS Integers
CONSTANTS R, K1, K2, r0, r1, r2, r3
VARIABLES ring, mset, smap, aux
V == <<ring, mset, smap>>
CompV == <<ring, aux + 1>>
Init == ring = r0 /\ mset = {} /\ smap = [s \in K2 |-> r0] /\ aux = 0
Next ==
  \/ \E r \in R, k \in K1 : ring' = r /\ mset' = {k} /\ smap' = smap /\ aux' = (aux + 1) % 2
  \/ \E s \in K2, r \in R : ring' = ring /\ mset' = mset /\ smap' = [smap EXCEPT ![s] = r] /\ aux' = aux
====
"#;
    let cfg_plain = "CONSTANTS R = {r0, r1, r2, r3} K1 = {k1, k2, k3} K2 = {\"s1\", \"s2\", \"s3\"} r0 = r0 r1 = r1 r2 = r2 r3 = r3\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let ring: Vec<SymAtom> = (0..4).map(|i| SymAtom::Model(Sym::new(&format!("r{i}")))).collect();
    let k1: Vec<SymAtom> = (1..=3).map(|i| SymAtom::Model(Sym::new(&format!("k{i}")))).collect();
    let k2: Vec<SymAtom> = (1..=3).map(|i| SymAtom::Str(Sym::new(&format!("s{i}")))).collect();

    let mut d4_gens = vec![cycle_gen(&ring), reflect_gen(&ring)];
    d4_gens.extend(full_sym_gens(&k1));
    d4_gens.extend(full_sym_gens(&k2));

    // 1a. Full-state D_4 x S_3(Model) x S_3(Str) with ProbeCtx dedup + paranoid.
    let mut base_d4 = tlx_testkit::spec::load(src, cfg_plain);
    base_d4.apply_symmetry(d4_gens.clone()).unwrap();
    assert!(base_d4.semi_factorized_symmetry().is_some());
    let base_d4 = Arc::new(base_d4);
    let layout_d4 = infer_layout(&base_d4, None);
    assert_dedup_matrix(
        &DedupMatrix { label: "d4_multi_full", check_deadlock: false, want_strategy: "semi_factor_sym_fp_fn", expect_zero_cb: true },
        base_d4.clone(),
        layout_d4,
        backends,
        |_, _| {},
    );

    // 1b. Value-store (`Shape::Ref`) with `store.mark_full()` pressure AND `Shape::Dyn`.
    let interp_d4 = explore(&*base_d4, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    let store = StoreRef::new(1 << 20);
    let ref_layout = infer_layout(&base_d4, Some(store.clone()));
    store.mark_full();
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(base_d4.clone(), ref_layout.clone(), vec![], &settings);
            assert_eq!(model.dedup_strategy(), "none", "Shape::Ref disables ProbeCtx dedup");
            let rep = explore(&model, &Options { workers: 2, check_deadlock: false, ..Default::default() });
            assert_eq!(rep.outcome, Outcome::Ok);
            assert_eq!(rep.stats.distinct, interp_d4.stats.distinct, "d4_ref_pressure {backend} paranoid={paranoid}");
        }
    }

    let dyn_layout = Arc::new(Layout::new(vec![Shape::Dyn; 4]));
    for paranoid in [false, true] {
        let ir = Settings::from_lookup(|k| match k {
            "TLX_NO_NATIVE" => Some("1".into()),
            "TLX_PARANOID" if paranoid => Some("1".into()),
            _ => None,
        })
        .unwrap();
        let model = EncModel::new(base_d4.clone(), dyn_layout.clone(), vec![], &ir);
        assert_eq!(model.dedup_strategy(), "none", "Shape::Dyn disables ProbeCtx dedup");
        let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(rep.outcome, Outcome::Ok);
        assert_eq!(rep.stats.distinct, interp_d4.stats.distinct, "d4_dyn paranoid={paranoid}");
    }

    // 2. C_4 x Sym(K1) with compiled non-tuple VIEW (`SymView` path) + `TLX_PARANOID=1`.
    let mut c4_gens = vec![cycle_gen(&ring)];
    c4_gens.extend(full_sym_gens(&k1));
    let cfg_compv = format!("{cfg_plain}VIEW CompV\n");
    let mut base_symview = tlx_testkit::spec::load(src, &cfg_compv);
    base_symview.apply_symmetry(c4_gens).unwrap();
    assert!(base_symview.semi_factorized_symmetry().is_some());
    let base_symview = Arc::new(base_symview);
    let interp_sv = explore(&*base_symview, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    let sv_layout = infer_layout(&base_symview, None);
    let view_def = base_symview
        .ip
        .prog
        .defs
        .iter()
        .enumerate()
        .find_map(|(i, d)| (&*d.name == "CompV").then_some(tlx_sema::hir::DefId(i as u32)))
        .unwrap();
    let view_shape = Shape::Tuple(Arc::from([sv_layout.vars[0].clone(), Shape::Int { lo: 1, hi: 2 }]));
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(base_symview.clone(), sv_layout.clone(), vec![(view_def, view_shape.clone())], &settings);
            assert!(
                model.notes.iter().any(|n| n.contains("symmetry: least state on encodings")),
                "c4_symview {backend} paranoid={paranoid}: expected SymView note, got {:?}",
                model.notes
            );
            let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
            assert_eq!(rep.outcome, Outcome::Ok);
            assert_eq!(rep.stats.distinct, interp_sv.stats.distinct, "c4_symview {backend} paranoid={paranoid}");
        }
    }
}

/// Position-typed `Int` scalarset full factor combined with `Aut(2)` subgroup
/// (with omitting tuple `VIEW`), plus `|H| > 16` (`C_17 x S_3`) verifying
/// `SemiFactorized` still works while disabling `ProbeCtx` dedup cleanly.
#[test]
fn int_scalarset_semi_factorized_and_large_coset_dedup_gate() {
    // 1. Aut(2) on ModelValue + Int scalarset {1, 2, 3} with omitting tuple VIEW.
    let src = r#"---- MODULE IntSemi ----
EXTENDS Integers, TLC
CONSTANTS A, B, a1, a2, b1, b2
VARIABLES owner, slot, plain_cnt
Pair == (a1 :> b1) @@ (a2 :> b2)
V == <<owner, slot>>
Init == owner = a1 /\ slot = 1 /\ plain_cnt = 3
Next ==
  \/ \E a \in A, k \in 1..3 : owner' = a /\ slot' = k /\ plain_cnt' = plain_cnt
  \/ owner' = owner /\ slot' = slot /\ plain_cnt' = IF plain_cnt = 3 THEN 2 ELSE 3
====
"#;
    let cfg = "CONSTANTS A = {a1, a2} B = {b1, b2} a1 = a1 a2 = a2 b1 = b1 b2 = b2\nINIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n";
    let mut base = tlx_testkit::spec::load(src, cfg);
    let a = [SymAtom::Model(Sym::new("a1")), SymAtom::Model(Sym::new("a2"))];
    let b = [SymAtom::Model(Sym::new("b1")), SymAtom::Model(Sym::new("b2"))];
    let ints = [SymAtom::Int(1), SymAtom::Int(2), SymAtom::Int(3)];
    let aut2 = perm_from_pairs(&[(a[0], a[1].to_value()), (a[1], a[0].to_value()), (b[0], b[1].to_value()), (b[1], b[0].to_value())]);
    let mut gens = vec![aut2];
    gens.extend(full_sym_gens(&ints));
    let var_layouts = vec![ScalarsetLayout::Plain, ScalarsetLayout::IntKey, ScalarsetLayout::Plain];
    base.apply_symmetry_with_layout(gens, Some(var_layouts)).unwrap();
    base.install_view_projection();
    assert!(base.semi_factorized_symmetry().is_some());
    let base = Arc::new(base);
    let layout = infer_layout(&base, None);
    assert_dedup_matrix(
        &DedupMatrix {
            label: "int_scalarset_semi",
            check_deadlock: false,
            want_strategy: "projected_semi_factor_sym_fp_fn",
            expect_zero_cb: true,
        },
        base,
        layout,
        backends,
        |_, _| {},
    );

    // 2. C_17 x S_3 (|H| = 17 > 16): SemiFactorized executes cleanly, `dedup_strategy == "none"`.
    let ring_names: Vec<String> = (0..17).map(|i| format!("r{i}")).collect();
    let ring_decl = format!("{{{}}}", ring_names.join(", "));
    let c17_src = r#"---- MODULE BigCosetSemi ----
CONSTANTS R, K, r0
VARIABLES r, k
Init == r = r0 /\ k \in K
Next == r' \in R /\ k' \in K
====
"#;
    let c17_cfg = format!("CONSTANTS R = {ring_decl} K = {{k1, k2, k3}} r0 = r0\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
    let mut c17_base = tlx_testkit::spec::load(c17_src, &c17_cfg);
    let ring17: Vec<SymAtom> = ring_names.iter().map(|n| SymAtom::Model(Sym::new(n))).collect();
    let k3: Vec<SymAtom> = (1..=3).map(|i| SymAtom::Model(Sym::new(&format!("k{i}")))).collect();
    let mut c17_gens = vec![cycle_gen(&ring17)];
    c17_gens.extend(full_sym_gens(&k3));
    c17_base.apply_symmetry(c17_gens).unwrap();
    assert!(c17_base.semi_factorized_symmetry().is_some());
    let c17_base = Arc::new(c17_base);
    let c17_interp = explore(&*c17_base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(c17_interp.stats.distinct, 1, "C_17 x S_3 is transitive on R x K");
    let c17_layout = infer_layout(&c17_base, None);
    for (backend, settings) in backends(false) {
        let model = EncModel::new(c17_base.clone(), c17_layout.clone(), vec![], &settings);
        assert_eq!(model.dedup_strategy(), "none", "|H| = 17 > 16 must disable ProbeCtx dedup ({backend})");
        let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(rep.outcome, Outcome::Ok);
        assert_eq!(rep.stats.distinct, c17_interp.stats.distinct, "c17_s3 {backend}");
    }
}

#[test]
fn mutually_recursive_let_operators_lower_without_exponential_blowup() {
    // Regression test for `set_mode.rs` mutual-recursion cycle breaking:
    // mutually recursive `RECURSIVE` operators with `LET` bindings (matching
    // `MCNano`'s `BalanceAt <-> ValueOfSendBlock` call graph) must lower
    // cleanly without exponential demand recursion and match interpreter counts.
    let src = r#"---- MODULE MutualRecLet ----
EXTENDS Integers
VARIABLES n, acc
RECURSIVE F(_), G(_)
F(x) ==
    LET a == IF x <= 0 THEN 0 ELSE G(x - 1)
        b == IF x <= 1 THEN 1 ELSE G(x - 2)
        c == IF x <= 2 THEN 2 ELSE F(x - 1)
    IN a + b + c
G(x) ==
    LET u == IF x <= 0 THEN 1 ELSE F(x - 1)
        v == IF x <= 1 THEN 0 ELSE G(x - 1)
    IN u + v
Init == n = 0 /\ acc = 0
Next ==
    /\ n < 4
    /\ n' = n + 1
    /\ acc' = F(n) + G(n)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let base = Arc::new(tlx_testkit::spec::load(src, cfg));
    let interp = explore(&*base, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(interp.outcome, Outcome::Ok);
    assert_eq!(interp.stats.distinct, 5);
    let layout = infer_layout(&base, None);
    let (_, settings) = &backends(false)[0];
    let model = EncModel::new(base, layout, vec![], settings);
    let rep = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
    assert_eq!(rep.outcome, Outcome::Ok);
    assert_eq!(rep.stats.distinct, interp.stats.distinct);
}

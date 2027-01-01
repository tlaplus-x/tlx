//! Focused unit tests for consolidated automatic and declared symmetry
//! installation and `TLX_SYMMETRY_PARANOID` claim construction on `InterpModel`.

use std::collections::HashMap;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::Ordering as AtomicOrdering;
use std::sync::Arc;

use tlx_base::knobs::Env as KnobEnv;
use tlx_runtime::{ActionMasks, Model};
use tlx_sema::hir::{Expr, ExprKind, Span, VarId};
use tlx_sema::Program;
use tlx_value::{ScalarsetLayout, Sym, SymAtom, Value};

use super::{Group, Perm, SymLayoutSpec};
use crate::interp::Interp;
use crate::model::{FpMode, InterpModel, ProofCertKind, State, SymmetryCertificate, WarningKind};

fn load_model(tag: &str, name: &str, tla: &str, cfg: &str) -> InterpModel {
    let dir = tlx_testkit::TempDir::with_spec(tag, tla, cfg);
    let prog = Program::load(&dir.join(format!("{name}.tla")), &[]).unwrap();
    let ip = Interp::new(prog, tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
    InterpModel::new(ip).unwrap()
}

fn mv(s: &str) -> SymAtom {
    SymAtom::Model(Sym::new(s))
}

fn swap_atoms(a: SymAtom, b: SymAtom) -> Perm {
    HashMap::from([(a, b.to_value()), (b, a.to_value())])
}

fn seed_live_shortcuts(m: &mut InterpModel) {
    m.live.action_masks = Some(ActionMasks::new(vec![1], vec![vec![1]]));
    m.live.next_steps = vec![true];
}

fn first_init_state(m: &InterpModel) -> State {
    let mut init_states = Vec::new();
    m.init_states_while(&mut |s| {
        init_states.push(s);
        false
    })
    .unwrap();
    init_states.pop().expect("at least one initial state")
}

fn with_paranoid_env<R>(val: Option<&str>, f: impl FnOnce(KnobEnv<'_>) -> R) -> R {
    let lookup = |name: &str| (name == "TLX_SYMMETRY_PARANOID").then(|| val.map(str::to_owned)).flatten();
    f(KnobEnv::lookup(&lookup))
}

const DECLARED_PRODUCT: &str = r#"---- MODULE DeclInstall ----
EXTENDS TLC, Naturals
CONSTANTS TxId, Key
VARIABLES tx, key
Sym == Permutations(TxId)
Init == tx = [t \in TxId |-> 0] /\ key = [k \in Key |-> 0]
Next == \/ \E t \in TxId : tx[t] < 1 /\ tx' = [tx EXCEPT ![t] = 1] /\ UNCHANGED key
        \/ \E k \in Key : key[k] < 1 /\ key' = [key EXCEPT ![k] = 1] /\ UNCHANGED tx
Inv == (\A t \in TxId : tx[t] <= 1) /\ (\A k \in Key : key[k] <= 1)
====
"#;

#[test]
fn automatic_and_declared_reordered_generators_2_and_3_keys_fingerprints_and_pipelines() {
    let plain_cfg = "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2, k3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let decl_cfg =
        "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2, k3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let t = [mv("t1"), mv("t2")];
    let k = [mv("k1"), mv("k2"), mv("k3")];
    let g_t = swap_atoms(t[0], t[1]);
    let g_k01 = swap_atoms(k[0], k[1]);
    let g_k12 = swap_atoms(k[1], k[2]);
    let gens_fwd = vec![g_t.clone(), g_k01.clone(), g_k12.clone()];
    let gens_rev = vec![g_k12, g_k01, g_t];

    let mk_state = |t_vals: [i64; 2], k_vals: [i64; 3]| -> Arc<[Value]> {
        let tx = Value::fcn_from_pairs(vec![(t[0].to_value(), Value::Int(t_vals[0])), (t[1].to_value(), Value::Int(t_vals[1]))]).unwrap();
        let key = Value::fcn_from_pairs(vec![
            (k[0].to_value(), Value::Int(k_vals[0])),
            (k[1].to_value(), Value::Int(k_vals[1])),
            (k[2].to_value(), Value::Int(k_vals[2])),
        ])
        .unwrap();
        Arc::from([tx, key])
    };
    let s_a = mk_state([1, 0], [1, 0, 0]);
    let s_b = mk_state([0, 1], [0, 0, 1]);
    let s_c = mk_state([1, 1], [1, 0, 0]);

    // 1. Public automatic path: reordered 2-key x 3-key generators, Plain -> Reduced transition,
    //    stale reduction pipeline cleared, identical reduced fingerprints.
    let mut auto_fwd = load_model("auto-fwd", "DeclInstall", DECLARED_PRODUCT, plain_cfg).with_fp_mode(FpMode::Plain);
    let mut auto_rev = load_model("auto-rev", "DeclInstall", DECLARED_PRODUCT, plain_cfg).with_fp_mode(FpMode::Plain);
    auto_fwd.record_symmetry_certificate(SymmetryCertificate::new(ProofCertKind::EquivSymmetry, "-- prior".into()));
    assert_eq!(auto_fwd.reduction_pipeline().len(), 1);
    auto_fwd.apply_symmetry(gens_fwd.clone()).unwrap();
    auto_rev.apply_symmetry_with_layout(gens_rev.clone(), None).unwrap();
    assert_eq!(auto_fwd.fp_mode, FpMode::Reduced);
    assert_eq!(auto_rev.fp_mode, FpMode::Reduced);
    assert!(auto_fwd.reduction_pipeline().is_empty(), "automatic install must clear stale reduction pipeline");
    assert!(auto_fwd.representative_order(), "cleared pipeline must stay conservative until cert recorded");
    assert_eq!(auto_fwd.compute_fp(&s_a, 0, None).unwrap(), auto_fwd.compute_fp(&s_b, 0, None).unwrap());
    assert_eq!(auto_fwd.compute_fp(&s_a, 0, None).unwrap(), auto_rev.compute_fp(&s_b, 0, None).unwrap());
    assert_ne!(auto_fwd.compute_fp(&s_a, 0, None).unwrap(), auto_fwd.compute_fp(&s_c, 0, None).unwrap());

    // 2. Public declared path: S_2 x S_3 augmentation records connected cert and matches automatic fps.
    let factors = vec![vec![t[0], t[1]], vec![k[0], k[1], k[2]]];
    let groups: Vec<_> = factors.iter().map(|f| crate::model::autosym::sym_group_from_atoms(f).unwrap()).collect();
    let mut decl_fwd = load_model("decl-fwd", "DeclInstall", DECLARED_PRODUCT, decl_cfg).with_fp_mode(FpMode::Plain);
    let mut decl_rev = load_model("decl-rev", "DeclInstall", DECLARED_PRODUCT, decl_cfg).with_fp_mode(FpMode::Plain);
    let cert = decl_fwd.augmented_symmetry_certificate(&groups).expect("certified S_2 x S_3 superset");
    decl_fwd.install_augmented_symmetry(factors.clone(), gens_fwd.clone(), cert.clone()).unwrap();
    decl_rev.install_augmented_symmetry_with_spec(factors.clone(), gens_rev.clone(), SymLayoutSpec::default(), cert.clone()).unwrap();
    assert_eq!(decl_fwd.fp_mode, FpMode::Reduced);
    assert!(!decl_fwd.representative_order(), "certified declared augmentation must bypass Order");
    assert!(!decl_fwd.view_projection, "without automatic projection, view_projection stays false");
    assert_eq!(decl_fwd.compute_fp(&s_a, 0, None).unwrap(), decl_rev.compute_fp(&s_b, 0, None).unwrap());
    assert_eq!(decl_fwd.compute_fp(&s_a, 0, None).unwrap(), auto_fwd.compute_fp(&s_a, 0, None).unwrap());

    // 3. Generator order and pre-publish `Claim::plain` snapshots under `TLX_SYMMETRY_PARANOID=1`.
    let mut auto_claim_m = load_model("auto-claim", "DeclInstall", DECLARED_PRODUCT, plain_cfg);
    let mut decl_claim_m = load_model("decl-claim", "DeclInstall", DECLARED_PRODUCT, decl_cfg);
    with_paranoid_env(Some("1"), |env| {
        auto_claim_m
            .install_symmetry_group(
                gens_rev.clone(),
                SymLayoutSpec::default(),
                env,
                |gs| Group::from_generators(gs.to_vec()),
                InterpModel::clear_reduction_pipeline,
            )
            .unwrap();
        decl_claim_m
            .install_symmetry_group(
                gens_fwd.clone(),
                SymLayoutSpec::default(),
                env,
                |_| Group::from_factor_sets(factors),
                |model| {
                    model.record_symmetry_certificate(cert);
                },
            )
            .unwrap();
    });
    let ac = auto_claim_m.claim.as_ref().expect("automatic claim");
    assert_eq!(ac.gens, gens_rev, "claim must preserve reordered generator order");
    assert_eq!(ac.plain.fp_mode, FpMode::Plain);
    assert!(ac.plain.group.is_empty(), "automatic plain snapshot must precede group publication");
    assert!(ac.plain.claim.is_none());

    let dc = decl_claim_m.claim.as_ref().expect("declared claim");
    assert_eq!(dc.gens, gens_fwd, "declared claim must preserve caller generator order");
    assert_eq!(dc.plain.fp_mode, FpMode::Plain);
    assert_eq!(dc.plain.symmetry_factors().unwrap().len(), 1, "declared plain snapshot must capture the pre-augmentation declared factor");
}

#[test]
fn transformed_int_view_and_identity_view_installation() {
    let spec = r#"---- MODULE ViewInstall ----
EXTENDS TLC, Naturals
CONSTANTS P, S
VARIABLES x, tag
vars == <<x, tag>>
Sym == Permutations(S)
IdView == <<tag, x>>
RecView == [count |-> tag, m |-> x]
Init == x \in [P -> {0, 1}] /\ tag \in {1, 2}
Next == UNCHANGED <<x, tag>>
====
"#;
    let id_auto_cfg = "CONSTANTS\n  P = {1, 2}\n  S = {s1, s2}\nINIT Init\nNEXT Next\nVIEW IdView\nCHECK_DEADLOCK FALSE\n";
    let id_decl_cfg = "CONSTANTS\n  P = {1, 2}\n  S = {s1, s2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nVIEW IdView\nCHECK_DEADLOCK FALSE\n";

    let int_swap = vec![swap_atoms(SymAtom::Int(1), SymAtom::Int(2))];
    let var_layouts = vec![
        ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) },
        ScalarsetLayout::Plain,
    ];
    let rec_view_layout = ScalarsetLayout::Record(Box::from([
        (Sym::new("count"), ScalarsetLayout::Plain),
        (Sym::new("m"), ScalarsetLayout::Func { dom: Box::new(ScalarsetLayout::IntKey), range: Box::new(ScalarsetLayout::Plain) }),
    ]))
    .normalize();

    let fn_10 = Value::fcn_from_pairs(vec![(Value::Int(1), Value::Int(1)), (Value::Int(2), Value::Int(0))]).unwrap();
    let fn_01 = Value::fcn_from_pairs(vec![(Value::Int(1), Value::Int(0)), (Value::Int(2), Value::Int(1))]).unwrap();
    let st_a = Arc::from([fn_10.clone(), Value::Int(2)]);
    let st_b = Arc::from([fn_01, Value::Int(2)]);
    let st_diff_tag = Arc::from([fn_10, Value::Int(1)]);

    // 1. Identity tuple VIEW on automatic and declared paths.
    let mut id_auto = load_model("id-view-auto", "ViewInstall", spec, id_auto_cfg);
    id_auto.apply_symmetry_with_spec(int_swap.clone(), SymLayoutSpec::from_var_layouts(Some(var_layouts.clone()))).unwrap();
    assert_eq!(id_auto.compute_fp(&st_a, 0, None).unwrap(), id_auto.compute_fp(&st_b, 0, None).unwrap());
    assert_ne!(id_auto.compute_fp(&st_a, 0, None).unwrap(), id_auto.compute_fp(&st_diff_tag, 0, None).unwrap());

    let mut id_decl = load_model("id-view-decl", "ViewInstall", spec, id_decl_cfg);
    let cert = SymmetryCertificate::new(ProofCertKind::EquivSymmetry, "-- id view".into());
    id_decl
        .install_augmented_symmetry_with_spec(
            vec![vec![mv("s1"), mv("s2")], vec![SymAtom::Int(1), SymAtom::Int(2)]],
            int_swap.clone(),
            SymLayoutSpec::from_var_layouts(Some(var_layouts.clone())),
            cert,
        )
        .unwrap();
    assert!(!id_decl.view_projection);
    assert_eq!(id_decl.compute_fp(&st_a, 0, None).unwrap(), id_decl.compute_fp(&st_b, 0, None).unwrap());
    assert_ne!(id_decl.compute_fp(&st_a, 0, None).unwrap(), id_decl.compute_fp(&st_diff_tag, 0, None).unwrap());

    // 2. Transformed integer VIEW with explicit `view_layout` on declared automatic-projection path
    //    enables `view_projection` via `install_augmented_symmetry_with_spec` and propagates layouts to `Claim`.
    let mut proj_decl = load_model("proj-view-decl", "ViewInstall", spec, id_decl_cfg);
    let rec_view_expr = match &proj_decl.ip.prog.defs[proj_decl.ip.root_def("RecView").unwrap().idx()].kind {
        tlx_sema::hir::DefKind::Op(body) => body.clone(),
        _ => unreachable!(),
    };
    let proj = tlx_sema::optimize::FieldProjection {
        view: rec_view_expr,
        fields: vec!["RecView".into()],
        certificate: SymmetryCertificate::new(ProofCertKind::Erasure, "-- proj".into()),
        ordered: None,
        view_layout: None,
        mathematical_counter_arithmetic: false,
    };
    proj_decl.install_automatic_projection("unobserved-state-projection", proj, false);
    let spec_layouts = SymLayoutSpec { var_layouts: Some(var_layouts.clone()), view_layout: Some(rec_view_layout.clone()) };
    let factors = vec![vec![mv("s1"), mv("s2")], vec![SymAtom::Int(1), SymAtom::Int(2)]];
    let cert_proj = SymmetryCertificate::new(ProofCertKind::ErasedEquivSymmetry, "-- composed".into());
    proj_decl.install_augmented_symmetry_with_spec(factors.clone(), int_swap.clone(), spec_layouts.clone(), cert_proj.clone()).unwrap();
    assert!(proj_decl.view_projection, "automatic projection + augmented install must enable view_projection");
    assert_eq!(proj_decl.group.view_layout(), Some(&rec_view_layout));
    assert_eq!(proj_decl.compute_fp(&st_a, 0, None).unwrap(), proj_decl.compute_fp(&st_b, 0, None).unwrap());
    assert_ne!(proj_decl.compute_fp(&st_a, 0, None).unwrap(), proj_decl.compute_fp(&st_diff_tag, 0, None).unwrap());

    // Verify `symmetry_claim` retains the normalized `var_layouts` and `view_layout` arcs.
    with_paranoid_env(Some("1"), |env| {
        let claim = proj_decl.symmetry_claim(&proj_decl.group, int_swap, 0, env).expect("claim built");
        assert_eq!(claim.view_layout.as_deref(), Some(&rec_view_layout));
        assert_eq!(claim.var_layouts.as_deref(), Some(var_layouts.as_slice()));
    });
}

#[test]
fn guards_invalid_generators_omitted_factors_and_live_invalidation_order() {
    let plain_cfg = "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let decl_cfg =
        "CONSTANTS\n  TxId = {t1, t2}\n  Key = {k1, k2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let cert = SymmetryCertificate::new(ProofCertKind::EquivSymmetry, "-- cert".into());

    // 1. Guard refusals (missing SYMMETRY, non-identity custom VIEW) leave live shortcuts intact.
    let mut no_decl = load_model("guard-no-decl", "DeclInstall", DECLARED_PRODUCT, plain_cfg);
    seed_live_shortcuts(&mut no_decl);
    let err = no_decl.install_augmented_symmetry(vec![vec![mv("t1"), mv("t2")]], vec![], cert.clone()).unwrap_err();
    assert!(err.message.contains("requires a declared SYMMETRY"), "{err}");
    assert!(no_decl.live.action_masks.is_some());
    assert!(!no_decl.live.next_steps.is_empty());

    let custom_view_spec = format!("{}\nCustomView == IF tx = tx THEN 1 ELSE 0\n", DECLARED_PRODUCT.trim_end_matches("====\n")) + "====\n";
    let custom_cfg = format!("{decl_cfg}VIEW CustomView\n");
    let mut custom_view = load_model("guard-custom-view", "DeclInstall", &custom_view_spec, &custom_cfg);
    seed_live_shortcuts(&mut custom_view);
    let err = custom_view.install_augmented_symmetry(vec![vec![mv("t1"), mv("t2")]], vec![], cert.clone()).unwrap_err();
    assert!(err.message.contains("non-bijective VIEW"), "{err}");
    assert!(custom_view.live.action_masks.is_some());
    assert!(!custom_view.live.next_steps.is_empty());

    // 2. Omitted declared factor is refused by `augmented_symmetry_certificate`.
    let decl_only = load_model("omitted-factor", "DeclInstall", DECLARED_PRODUCT, decl_cfg);
    let only_key = vec![tlx_sema::optimize::SymGroup::model(vec!["k1".into(), "k2".into()])];
    assert!(decl_only.augmented_symmetry_certificate(&only_key).is_none());

    // 3. `apply_symmetry_with_spec` panics on a model that already has a declared SYMMETRY
    //    without clearing its live shortcuts.
    let mut has_decl = load_model("guard-has-decl", "DeclInstall", DECLARED_PRODUCT, decl_cfg);
    seed_live_shortcuts(&mut has_decl);
    let panicked = catch_unwind(AssertUnwindSafe(|| {
        let _ = has_decl.apply_symmetry_with_spec(vec![swap_atoms(mv("k1"), mv("k2"))], SymLayoutSpec::default());
    }));
    assert!(panicked.is_err());
    assert!(has_decl.live.action_masks.is_some());
    assert!(!has_decl.live.next_steps.is_empty());

    // 4. Fallible group construction AFTER live invalidation DOES clear live shortcuts on error
    //    while leaving group/claim/fp_mode/reduction_pipeline untouched on both paths.
    let too_many_factors: Vec<Vec<SymAtom>> =
        (0..=usize::from(u16::MAX) + 1).map(|i| vec![SymAtom::Int((i * 2) as i32), SymAtom::Int((i * 2 + 1) as i32)]).collect();
    let mut decl_fail = load_model("fail-decl-group", "DeclInstall", DECLARED_PRODUCT, decl_cfg).with_fp_mode(FpMode::Plain);
    seed_live_shortcuts(&mut decl_fail);
    let err = decl_fail.install_augmented_symmetry(too_many_factors, vec![], cert).unwrap_err();
    assert!(err.message.contains("exceeding the limit of 65536"), "{err}");
    assert!(decl_fail.live.action_masks.is_none());
    assert!(decl_fail.live.next_steps.is_empty());
    assert_eq!(decl_fail.fp_mode, FpMode::Plain);
    assert_eq!(decl_fail.symmetry_factors().unwrap().len(), 1);
    assert!(decl_fail.reduction_pipeline().is_empty());

    let too_many_gens: Vec<Perm> =
        (0..=usize::from(u16::MAX) + 1).map(|i| swap_atoms(SymAtom::Int((i * 2) as i32), SymAtom::Int((i * 2 + 1) as i32))).collect();
    let mut auto_fail = load_model("fail-auto-group", "DeclInstall", DECLARED_PRODUCT, plain_cfg).with_fp_mode(FpMode::Plain);
    auto_fail.record_symmetry_certificate(SymmetryCertificate::new(ProofCertKind::EquivSymmetry, "-- keep".into()));
    seed_live_shortcuts(&mut auto_fail);
    let err = auto_fail.apply_symmetry_with_spec(too_many_gens, SymLayoutSpec::default()).unwrap_err();
    assert!(err.message.contains("exceeding the limit of 65536"), "{err}");
    assert!(auto_fail.live.action_masks.is_none());
    assert!(auto_fail.live.next_steps.is_empty());
    assert_eq!(auto_fail.fp_mode, FpMode::Plain);
    assert!(auto_fail.group.is_empty());
    assert_eq!(auto_fail.reduction_pipeline().len(), 1);

    // 5. Invalid (non-bijective) generator falls back to explicit group and triggers
    //    `TLX_SYMMETRY_PARANOID` mismatch when checked.
    let mut bad_gen_model = load_model("invalid-gen", "DeclInstall", DECLARED_PRODUCT, plain_cfg);
    let bad_gen = HashMap::from([(mv("t1"), Value::Int(99))]);
    with_paranoid_env(Some("1"), |env| {
        bad_gen_model
            .install_symmetry_group(
                vec![bad_gen],
                SymLayoutSpec::default(),
                env,
                |gs| Group::from_generators(gs.to_vec()),
                InterpModel::clear_reduction_pipeline,
            )
            .unwrap();
    });
    let spec = bad_gen_model.explicit_symmetry_spec().expect("non-bijective generator uses explicit group");
    assert!(!spec.bijective);
    let s0 = first_init_state(&bad_gen_model);
    let panicked = catch_unwind(AssertUnwindSafe(|| bad_gen_model.check_symmetry_claim(&s0)));
    assert!(panicked.is_err(), "check_symmetry_claim must catch non-bijective invalid generator");
}

#[test]
fn paranoid_claim_counters_and_tau_policy() {
    let tau_spec = r#"---- MODULE TauSymInstall ----
EXTENDS TLC, Naturals
CONSTANTS Proc
VARIABLES pc, shared
Sym == Permutations(Proc)
Init == pc = [p \in Proc |-> "prep"] /\ shared = 0
Prep(p) == pc[p] = "prep" /\ pc' = [pc EXCEPT ![p] = "ready"] /\ UNCHANGED shared
Commit(p) == pc[p] = "ready" /\ shared' = (shared + 1) % 2 /\ pc' = [pc EXCEPT ![p] = "prep"]
Next == \E p \in Proc : Prep(p) \/ Commit(p)
Inv == shared < 2
====
"#;
    let plain_cfg = "CONSTANTS\n  Proc = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let decl_cfg = "CONSTANTS\n  Proc = {p1, p2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let p_swap = vec![swap_atoms(mv("p1"), mv("p2"))];

    for disabled in [None, Some("0"), Some("not-a-number")] {
        let mut m = load_model("paranoid-off", "TauSymInstall", tau_spec, plain_cfg);
        with_paranoid_env(disabled, |env| {
            m.install_symmetry_group(
                p_swap.clone(),
                SymLayoutSpec::default(),
                env,
                |gs| Group::from_generators(gs.to_vec()),
                InterpModel::clear_reduction_pipeline,
            )
            .unwrap();
        });
        assert!(m.claim.is_none(), "disabled env {disabled:?} must not build a Claim");
        assert!(!m.symmetry_check_due());
    }

    let mut auto_tau = load_model("tau-auto", "TauSymInstall", tau_spec, plain_cfg);
    assert!(auto_tau.apply_confluence().is_some());
    assert_eq!(auto_tau.tau_action_count(), 2);
    with_paranoid_env(Some("3"), |env| {
        auto_tau
            .install_symmetry_group(
                p_swap.clone(),
                SymLayoutSpec::default(),
                env,
                |gs| Group::from_generators(gs.to_vec()),
                InterpModel::clear_reduction_pipeline,
            )
            .unwrap();
    });
    let due: Vec<bool> = (0..7).map(|_| auto_tau.symmetry_check_due()).collect();
    assert_eq!(due, vec![true, false, false, true, false, false, true]);
    let claim = auto_tau.claim.as_ref().unwrap();
    assert_eq!(claim.seen.load(AtomicOrdering::Relaxed), 7);
    assert_eq!(claim.every, 3);
    assert_eq!(claim.tau_count, 2, "automatic path must preserve tau_action_count in Claim");
    assert_eq!(claim.plain.tau_action_count, 0, "Claim::plain must clear tau_action_count to check full Next");

    let mut decl_tau = load_model("tau-decl", "TauSymInstall", tau_spec, decl_cfg);
    assert!(decl_tau
        .project_with_declared_symmetry(
            &std::collections::BTreeSet::new(),
            &std::collections::BTreeSet::new(),
            crate::model::ProjectionMode::DefaultSafe,
        )
        .is_some());
    assert_eq!(decl_tau.tau_action_count(), 2);
    let cert = SymmetryCertificate::new(ProofCertKind::ConfluenceSymmetry, "-- tau sym".into());
    with_paranoid_env(Some("1"), |env| {
        decl_tau
            .install_symmetry_group(
                p_swap.clone(),
                SymLayoutSpec::default(),
                env,
                |_| Group::from_factor_sets(vec![vec![mv("p1"), mv("p2")]]),
                |model| model.record_symmetry_certificate(cert.clone()),
            )
            .unwrap();
    });
    let dclaim = decl_tau.claim.as_ref().unwrap();
    assert_eq!(dclaim.tau_count, 2, "declared path must preserve merged tau_action_count in Claim");
    assert_eq!(dclaim.plain.tau_action_count, 0);

    // Symmetric tau_count=2 passes; artificially asymmetric tau_count=1 is caught, and reinstall resets `seen`.
    let s0 = first_init_state(&decl_tau);
    decl_tau.check_symmetry_claim(&s0);
    assert!(decl_tau.symmetry_check_due());
    assert_eq!(decl_tau.claim.as_ref().unwrap().seen.load(AtomicOrdering::Relaxed), 1);

    decl_tau.tau_action_count = 1;
    with_paranoid_env(Some("1"), |env| {
        decl_tau
            .install_symmetry_group(
                p_swap,
                SymLayoutSpec::default(),
                env,
                |_| Group::from_factor_sets(vec![vec![mv("p1"), mv("p2")]]),
                |model| model.record_symmetry_certificate(cert),
            )
            .unwrap();
    });
    assert_eq!(decl_tau.claim.as_ref().unwrap().seen.load(AtomicOrdering::Relaxed), 0);
    let caught = catch_unwind(AssertUnwindSafe(|| decl_tau.check_symmetry_claim(&s0)));
    assert!(caught.is_err(), "declared path must detect asymmetric tau prefix under TLX_SYMMETRY_PARANOID");
}

#[test]
fn temporal_refusal_preserves_warnings_and_temporal_acceptance_clears_them() {
    let live_spec = r#"---- MODULE TempWarnInstall ----
EXTENDS TLC, Naturals
CONSTANT Proc
VARIABLES pc, aux
Sym == Permutations(Proc)
Init == pc = [p \in Proc |-> 0] /\ aux = 0
Next == (\E p \in Proc : pc[p] = 0 /\ pc' = [pc EXCEPT ![p] = 1] /\ aux' = aux) \/ UNCHANGED <<pc, aux>>
Live == []<>(\E p \in Proc : pc[p] = 1)
====
"#;
    let live_cfg = "CONSTANT Proc = {p1, p2}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";
    let p_swap = vec![swap_atoms(mv("p1"), mv("p2"))];
    let mut live_m = load_model("temp-warn", "TempWarnInstall", live_spec, live_cfg);
    assert!(live_m.warnings.iter().any(|w| w.kind == WarningKind::LivenessSymmetry));

    let proj = tlx_sema::optimize::FieldProjection {
        view: Expr::new(ExprKind::Var(VarId(0)), Span::default()),
        fields: vec!["aux".into()],
        certificate: SymmetryCertificate::new(ProofCertKind::ErasedTemporal, "-- temp proj".into()),
        ordered: None,
        view_layout: None,
        mathematical_counter_arithmetic: false,
    };
    live_m.install_automatic_projection("unobserved-state-projection", proj, false);
    seed_live_shortcuts(&mut live_m);

    // Safety-only certificate on a temporal projected model is refused without clearing warning or live shortcuts.
    let safety_cert = SymmetryCertificate::new(ProofCertKind::ErasedEquivSymmetry, "-- safety".into());
    let err = live_m
        .install_augmented_symmetry_with_spec(vec![vec![mv("p1"), mv("p2")]], p_swap.clone(), SymLayoutSpec::default(), safety_cert)
        .unwrap_err();
    assert!(err.message.contains("liveness projection"), "{err}");
    assert!(live_m.warnings.iter().any(|w| w.kind == WarningKind::LivenessSymmetry));
    assert!(live_m.live.action_masks.is_some());
    assert!(!live_m.live.next_steps.is_empty());

    // Temporal certificate succeeds via public entrypoint, clears live shortcuts and `LivenessSymmetry` warning.
    let temporal_cert = SymmetryCertificate::new(ProofCertKind::TemporalSymmetry, "-- temporal".into());
    live_m
        .install_augmented_symmetry_with_spec(
            vec![vec![mv("p1"), mv("p2")]],
            p_swap.clone(),
            SymLayoutSpec::default(),
            temporal_cert.clone(),
        )
        .unwrap();
    assert!(live_m.live.action_masks.is_none());
    assert!(live_m.live.next_steps.is_empty());
    assert!(!live_m.warnings.iter().any(|w| w.kind == WarningKind::LivenessSymmetry));
    assert!(live_m.has_certified_temporal_symmetry());

    // Under `TLX_SYMMETRY_PARANOID=1`, `Claim::plain` also inherits cleared live shortcuts.
    seed_live_shortcuts(&mut live_m);
    with_paranoid_env(Some("1"), |env| {
        live_m
            .install_symmetry_group(
                p_swap,
                SymLayoutSpec::default(),
                env,
                |_| Group::from_factor_sets(vec![vec![mv("p1"), mv("p2")]]),
                |model| model.record_symmetry_certificate(temporal_cert),
            )
            .unwrap();
    });
    assert!(live_m.claim.as_ref().unwrap().plain.live.action_masks.is_none());
    assert!(live_m.claim.as_ref().unwrap().plain.live.next_steps.is_empty());
}

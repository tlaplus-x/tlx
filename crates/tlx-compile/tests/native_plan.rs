//! Pre-emission `NativePlan` tests (`ARCH-08`, `CODE-11`):
//!
//! 1. `build_plan` computes `NativeSet`, `RegionTable`, and call sites once
//!    without formatting C text, and both `CGen::library` (consuming
//!    `RegionCursor` in exact plan order) and `jit::library_with_plan` consume
//!    the exact same immutable `&NativePlan`.
//! 2. Passing a `NativePlan` built for one `verify::Program` to another
//!    program is rejected by `ProgramIdentity` validation before consulting
//!    address-keyed `sites`.
//! 3. Under `TLX_JIT=1` (`Jit::Only`), `EncModel` compiles and executes
//!    mixed-mode native actions/invariants (and tau-prioritized `OK_EMITTED`
//!    actions) without invoking `CGen::library` at all.

use std::sync::Arc;

use tlx_compile::cgen::{thread_library_calls, CGen};
use tlx_compile::enc::EncModel;
use tlx_compile::lower::Lowerer;
use tlx_compile::native_plan::{build_plan, Mixed};
use tlx_compile::settings::Settings;
use tlx_compile::types::Typing;
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_testkit::diff::Harness;
use tlx_testkit::module;

const MIXED_AND_TAU_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv PrefixInv\nPROPERTY Mono\n";

/// Combines:
/// - a pure native tau-like action (`Tau`) and a mixed-mode host-region action (`Fold`),
/// - a mixed-mode host-region invariant (`Inv`),
/// - a non-mixed partial-prefix invariant (`PrefixInv` with a boxed tail when mixed is off),
/// - a mixed-mode transition property (`Mono`).
const MIXED_AND_TAU: &str = r#"EXTENDS Naturals, FiniteSets
VARIABLES x, s
Init == x = 0 /\ s = {}
Tau == x < 2 /\ x' = x + 1 /\ s' = s \cup {x}
Fold == \E g \in [s -> s] : s' = {g[i] : i \in s} /\ x' = x
Next == Tau \/ Fold
Inv == Cardinality({t \in SUBSET s : x \in t \/ t = {}}) < 16
PrefixInv == x <= 2 /\ Cardinality(SUBSET s) <= 16
Mono == [][Cardinality(s') <= Cardinality(s) + 1]_<<x, s>>
"#;

#[test]
fn build_plan_consumed_immutably_by_cgen_and_jit() {
    let src = module("NativePlanShared", MIXED_AND_TAU);
    let h = Harness::new(&src, MIXED_AND_TAU_CFG);
    let ip = h.base.ip.clone();
    let mut lw = Lowerer::with_typing(&ip, Typing::new(h.layout.clone()));
    let init = lw.lower_init(h.base.init_expr()).ok();
    let actions: Vec<_> = h.base.actions().iter().map(|a| lw.lower_action(a).ok()).collect();
    let invariants: Vec<_> = h.base.invariant_exprs().iter().zip(h.base.invariant_names()).map(|(e, n)| lw.lower_pred(n, e)).collect();
    let aprops: Vec<_> =
        h.base.action_property_exprs().iter().zip(h.base.action_property_names()).map(|(e, n)| lw.lower_trans_pred(n, e)).collect();
    let typing = &lw.typing;
    let verified = tlx_compile::verify::Program::new(typing, init.as_ref(), &actions, &invariants, &aprops).expect("valid IR");

    let mixed_cfg = Mixed { oracle: &lw, force: 0, loops: true };
    let cgen_before = thread_library_calls();
    let plan = build_plan(&verified, None, Some(&mixed_cfg));
    assert_eq!(thread_library_calls(), cgen_before, "build_plan must not invoke CGen::library");
    assert!(plan.native.init, "Init should be native");
    assert_eq!(plan.native.actions, vec![true, true], "both Tau and mixed Fold should be native");
    assert_eq!(plan.native.mixed_actions, vec![false, true], "Tau is pure native, Fold is mixed");
    assert_eq!(plan.native.invariants, vec![true, true], "both invariants should be native");
    assert!(plan.native.mixed > 0 && !plan.regions.is_empty(), "expected planned host regions");
    assert_eq!(plan.regions.len(), plan.sites.len(), "each region has one planned call site");

    // 1. CGen consumes `&plan` immutably via RegionCursor in exact plan order.
    let c_src = CGen::new(&verified)
        .library(&plan, h.base.action_names(), h.base.invariant_names())
        .expect("CGen must follow immutable NativePlan");
    assert_eq!(thread_library_calls(), cgen_before + 1);
    assert!(c_src.contains("h->eval(cx, "), "generated C must emit planned host region calls");
    assert!(c_src.contains("TLX_OK_EMITTED"), "generated C must reference shared TLX_OK_EMITTED");
    assert!(!c_src.contains("ACT_OK_EMITTED"), "generated C must not emit duplicate ACT_OK_EMITTED");

    // 2. JIT consumes the exact same `&plan` immutably via RegionCursor.
    #[cfg(feature = "jit")]
    {
        let j = tlx_compile::jit::library_with_plan(&verified, &plan, None, h.base.action_names(), h.base.invariant_names())
            .expect("JIT must follow immutable NativePlan");
        assert_eq!(j.native, plan.native, "JIT NativeSet must match NativePlan");
        assert_eq!(
            (j.lib.n_regions() as usize, j.lib.regions_hash()),
            (plan.regions.len(), plan.regions.hash()),
            "JIT region table metadata must match NativePlan"
        );
    }

    // 3. Mismatched `verify::Program` is rejected before consulting `plan.sites` (`CODE-11`).
    let other_actions: Vec<_> = actions.clone();
    let other_verified = tlx_compile::verify::Program::new(typing, init.as_ref(), &other_actions, &invariants, &aprops).expect("valid IR");
    let err = CGen::new(&other_verified)
        .library(&plan, h.base.action_names(), h.base.invariant_names())
        .expect_err("CGen must reject a NativePlan from a different verified Program");
    assert!(err.contains("different verified program"), "unexpected error: {err}");
    #[cfg(feature = "jit")]
    {
        let jerr = tlx_compile::jit::library_with_plan(&other_verified, &plan, None, h.base.action_names(), h.base.invariant_names())
            .err()
            .expect("JIT must reject a NativePlan from a different verified Program");
        assert!(jerr.contains("different verified program"), "unexpected error: {jerr}");
    }
}

#[cfg(feature = "jit")]
#[test]
fn jit_only_executes_mixed_mode_without_invoking_cgen() {
    let src = module("JitOnlySkipsCGen", MIXED_AND_TAU);
    let h = Harness::new(&src, MIXED_AND_TAU_CFG);
    let opts = Options::default();
    let want = explore(&h.base, &opts);
    assert!(matches!(want.outcome, Outcome::Ok), "expected Ok: {:?}", want.outcome);

    // 1. TLX_JIT=1 (`Jit::Only`) builds and runs mixed-mode native functions
    //    without invoking `CGen::library` at all.
    let jit_settings = Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("1".into()),
        "TLX_PARANOID" => Some("1".into()),
        _ => None,
    })
    .expect("settings");
    let base_jit = Arc::new(tlx_testkit::spec::load(&src, MIXED_AND_TAU_CFG));
    let before = thread_library_calls();
    let m_jit = EncModel::new(base_jit, h.layout.clone(), Vec::new(), &jit_settings);
    let got_jit = explore(&m_jit, &opts);
    assert_eq!(thread_library_calls(), before, "TLX_JIT=1 must not invoke CGen::library (notes: {:?})", m_jit.notes);
    assert!(m_jit.notes.iter().any(|n| n.contains("mixed: ")), "expected mixed-mode native functions under TLX_JIT=1: {:?}", m_jit.notes);
    assert!(!m_jit.notes.iter().any(|n| n.contains("JIT disabled")), "JIT unexpectedly disabled: {:?}", m_jit.notes);
    assert_eq!(
        (got_jit.stats.distinct, got_jit.stats.generated, got_jit.stats.depth),
        (want.stats.distinct, want.stats.generated, want.stats.depth)
    );
    assert!(matches!(got_jit.outcome, Outcome::Ok));

    // 2. Positive control: TLX_JIT=0 (`Jit::Off`) with sync C build DOES invoke `CGen::library`.
    let c_settings = Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("0".into()),
        "TLX_NATIVE_SYNC" => Some("1".into()),
        _ => None,
    })
    .expect("settings");
    let base_c = Arc::new(tlx_testkit::spec::load(&src, MIXED_AND_TAU_CFG));
    let before_c = thread_library_calls();
    let m_c = EncModel::new(base_c, h.layout.clone(), Vec::new(), &c_settings);
    let got_c = explore(&m_c, &opts);
    assert!(thread_library_calls() > before_c, "positive control: TLX_JIT=0 must invoke CGen::library (notes: {:?})", m_c.notes);
    assert_eq!(
        (got_c.stats.distinct, got_c.stats.generated, got_c.stats.depth),
        (want.stats.distinct, want.stats.generated, want.stats.depth)
    );
}

fn jit_only_settings() -> Settings {
    Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("1".into()),
        _ => None,
    })
    .expect("settings")
}

fn jit_tier_sync_settings() -> Settings {
    Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("tier".into()),
        "TLX_NATIVE_SYNC" => Some("1".into()),
        _ => None,
    })
    .expect("settings")
}

/// Under `TLX_JIT=1` (`Jit::Only`), a model JIT failure or native-mask mismatch
/// (including builds without the `jit` feature) must return `None` with a
/// diagnostic and fall back to the IR executor without ever invoking
/// `CGen::library` or `cc`, while preserving exact interpreter parity. Tiered
/// mode (`TLX_JIT=tier`) keeps its C fallback.
#[test]
fn jit_only_model_failure_skips_cgen_with_interpreter_parity() {
    use tlx_layout::{Layout, Shape};

    let full_int = Shape::Int { lo: i64::MIN, hi: i64::MAX };
    let opts = Options::default();

    // 8,192-word state (exact `MAX_NATIVE_STACK_BYTES` limit) with a no-temp
    // scalar host guard (`Cardinality([{0, x} -> {0, x}]) > 0`) and unchanged
    // state. `Planner` charges 0 output words for the scalar region, while
    // `jit` allocates 1 stack word for the scalar output slot and exceeds
    // 8,192 words, causing a native-mask mismatch (`JIT disabled`). Under
    // `--no-default-features`, the JIT stub returns `None` (`TLX_JIT ignored`).
    let model_src = module(
        "JitOnlyModelFallback",
        r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLES buf, x
Init == buf = <<>> /\ x = 0
Step == x < 2 /\ x' = x + 1 /\ UNCHANGED buf
Stay == Cardinality([{0, x} -> {0, x}]) > 0 /\ UNCHANGED <<buf, x>>
Next == Step \/ Stay
Inv == x <= 2
"#,
    );
    let model_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let base_model = Arc::new(tlx_testkit::spec::load(&model_src, model_cfg));
    let want_model = explore(&*base_model, &opts);
    assert!(matches!(want_model.outcome, Outcome::Ok), "expected Ok: {:?}", want_model.outcome);

    // `buf` = 1 len word + 8190 elem words = 8191 words; `x` = 1 word -> 8192 words.
    let model_layout = Arc::new(Layout::new(vec![Shape::Seq { elem: Box::new(full_int.clone()), max_len: 8190 }, full_int]));
    assert_eq!(model_layout.words * 8, tlx_compile::MAX_NATIVE_STACK_BYTES);

    let before_model = thread_library_calls();
    let m_model =
        EncModel::new(Arc::new(tlx_testkit::spec::load(&model_src, model_cfg)), model_layout.clone(), Vec::new(), &jit_only_settings());
    let got_model = explore(&m_model, &opts);
    assert_eq!(thread_library_calls(), before_model, "TLX_JIT=1 model failure must not invoke CGen::library (notes: {:?})", m_model.notes);
    assert!(
        m_model.notes.iter().any(|n| n.contains("JIT disabled") || n.contains("TLX_JIT ignored")),
        "expected JIT failure diagnostic in notes: {:?}",
        m_model.notes
    );
    assert_eq!(
        (got_model.stats.distinct, got_model.stats.generated, got_model.stats.depth),
        (want_model.stats.distinct, want_model.stats.generated, want_model.stats.depth)
    );
    assert!(matches!(got_model.outcome, Outcome::Ok));

    // Tiered mode still falls back to C on the same model failure.
    let before_tier_model = thread_library_calls();
    let m_tier =
        EncModel::new(Arc::new(tlx_testkit::spec::load(&model_src, model_cfg)), model_layout, Vec::new(), &jit_tier_sync_settings());
    let got_tier = explore(&m_tier, &opts);
    assert!(thread_library_calls() > before_tier_model, "TLX_JIT=tier must retain C fallback when JIT fails (notes: {:?})", m_tier.notes);
    assert_eq!(
        (got_tier.stats.distinct, got_tier.stats.generated, got_tier.stats.depth),
        (want_model.stats.distinct, want_model.stats.generated, want_model.stats.depth)
    );
}

/// Under `TLX_JIT=1` (`Jit::Only`), a rejected `VIEW` (including builds without
/// the `jit` feature) must return `None` with a diagnostic and fall back to the
/// IR VIEW evaluator without invoking `CGen::library` or `cc`, while preserving
/// exact interpreter parity. Tiered mode (`TLX_JIT=tier`) keeps its C fallback.
#[test]
fn jit_only_view_failure_skips_cgen_with_interpreter_parity() {
    use tlx_layout::{Layout, Shape};

    let full_int = Shape::Int { lo: i64::MIN, hi: i64::MAX };
    let opts = Options::default();

    // 8,190-word model state -> 8,191-word extended VIEW layout + 1 word for
    // `encoded(Ty::Int)` = 8,192 words in `Planner` (`plan.native.actions[0] == true`),
    // while `IntOp::Pow` allocates 1 extra stack word in `jit` (8,193 > 8,192)
    // and rejects the VIEW.
    let view_src = module(
        "JitOnlyViewFallback",
        r#"EXTENDS Naturals, Sequences
VARIABLES buf, x
Init == buf = <<>> /\ x = 0
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED buf
View == ((x + 1) ^ 2) % 2
"#,
    );
    let view_cfg = "INIT Init\nNEXT Next\nVIEW View\n";
    let base_view = Arc::new(tlx_testkit::spec::load(&view_src, view_cfg));
    let want_view = explore(&*base_view, &opts);
    assert!(matches!(want_view.outcome, Outcome::Ok), "expected Ok: {:?}", want_view.outcome);
    assert_eq!(want_view.stats.distinct, 2, "VIEW must collapse x in 0..3 to 2 parity classes");

    let view_layout = Arc::new(Layout::new(vec![Shape::Seq { elem: Box::new(full_int.clone()), max_len: 8188 }, full_int.clone()]));
    assert_eq!((view_layout.words + 2) * 8, tlx_compile::MAX_NATIVE_STACK_BYTES);
    let view_def_shapes = match &*base_view.view_expr().expect("VIEW expr").kind {
        tlx_sema::hir::ExprKind::Apply { op: tlx_sema::hir::OpRef::Def(d), .. } => vec![(base_view.ip.redirect_def(*d), full_int)],
        other => panic!("unexpected VIEW HIR: {other:?}"),
    };

    let before_view = thread_library_calls();
    let m_view = EncModel::new(
        Arc::new(tlx_testkit::spec::load(&view_src, view_cfg)),
        view_layout.clone(),
        view_def_shapes.clone(),
        &jit_only_settings(),
    );
    let got_view = explore(&m_view, &opts);
    assert_eq!(thread_library_calls(), before_view, "TLX_JIT=1 VIEW failure must not invoke CGen::library (notes: {:?})", m_view.notes);
    assert!(
        m_view.notes.iter().any(|n| n.contains("JIT disabled for the VIEW") || n.contains("TLX_JIT ignored for the VIEW")),
        "expected VIEW JIT failure diagnostic in notes: {:?}",
        m_view.notes
    );
    assert!(
        m_view.notes.iter().any(|n| n.contains("view: fingerprints of the encoded VIEW (IR)")),
        "expected IR VIEW fallback note: {:?}",
        m_view.notes
    );
    assert_eq!(
        (got_view.stats.distinct, got_view.stats.generated, got_view.stats.depth),
        (want_view.stats.distinct, want_view.stats.generated, want_view.stats.depth)
    );
    assert!(matches!(got_view.outcome, Outcome::Ok));

    // Tiered mode still falls back to C for the rejected VIEW.
    let before_tier_view = thread_library_calls();
    let m_tier_view =
        EncModel::new(Arc::new(tlx_testkit::spec::load(&view_src, view_cfg)), view_layout, view_def_shapes, &jit_tier_sync_settings());
    let got_tier_view = explore(&m_tier_view, &opts);
    assert!(
        thread_library_calls() > before_tier_view,
        "TLX_JIT=tier must retain C fallback for VIEW when JIT rejects it (notes: {:?})",
        m_tier_view.notes
    );
    assert!(
        m_tier_view.notes.iter().any(|n| n.contains("view: fingerprints of the encoded VIEW (native)")),
        "TLX_JIT=tier must build a native C VIEW after JIT rejects it (notes: {:?})",
        m_tier_view.notes
    );
    assert_eq!(
        (got_tier_view.stats.distinct, got_tier_view.stats.generated, got_tier_view.stats.depth),
        (want_view.stats.distinct, want_view.stats.generated, want_view.stats.depth)
    );
}

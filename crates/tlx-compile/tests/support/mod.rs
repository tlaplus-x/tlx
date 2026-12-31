//! Shared helpers for the `tlx-compile` integration tests.

use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_eval::InterpModel;
use tlx_layout::infer::{Hints, Observer};
use tlx_layout::{Layout, Shape};
use tlx_runtime::fpset::MIN_SLOTS;
use tlx_runtime::{explore, FpConfig, Model, Options, Outcome, Report};
use tlx_testkit::diff::{expr_kinds, stmt_kinds, Harness};
use tlx_testkit::{seed, spec};

/// Compiled backend configurations (`ir`, `c`, and `jit` when enabled) for
/// normal or `TLX_PARANOID=1` exploration.
pub(crate) fn backends(paranoid: bool) -> Vec<(&'static str, Settings)> {
    let p = if paranoid { "1" } else { "0" };
    let ir = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" => Some("1".into()),
        "TLX_PARANOID" => Some(p.into()),
        _ => None,
    })
    .unwrap();
    let c = Settings::from_lookup(|k| match k {
        "TLX_JIT" => Some("0".into()),
        "TLX_NATIVE_SYNC" => Some("1".into()),
        "TLX_PARANOID" => Some(p.into()),
        _ => None,
    })
    .unwrap();
    #[cfg(feature = "jit")]
    {
        let jit = Settings::from_lookup(|k| match k {
            "TLX_JIT" => Some("only".into()),
            "TLX_PARANOID" => Some(p.into()),
            _ => None,
        })
        .unwrap();
        vec![("ir", ir), ("c", c), ("jit", jit)]
    }
    #[cfg(not(feature = "jit"))]
    {
        vec![("ir", ir), ("c", c)]
    }
}

/// Native-only backend configurations (`c`, plus `jit` when enabled).
pub(crate) fn native_backends(paranoid: bool) -> Vec<(&'static str, Settings)> {
    backends(paranoid).into_iter().filter(|(name, _)| *name != "ir").collect()
}

/// The IR node kinds of every lowered action and invariant of `h`.
pub(crate) fn all_kinds(h: &Harness) -> BTreeSet<&'static str> {
    let mut kinds = BTreeSet::new();
    for f in h.actions.iter().flatten() {
        stmt_kinds(&f.body, &mut kinds);
    }
    for p in &h.invariants {
        expr_kinds(&p.body, &mut kinds);
    }
    kinds
}

/// Assert `h` lowers natively with zero boxed (`ValOp`/`Interp`) nodes and
/// agrees with the interpreter across closure IR, generated C, and Cranelift
/// JIT on reachable and seeded random states.
pub(crate) fn assert_native_and_agree(h: &Harness, what: &str, seed: u64) {
    assert!(h.not_native().is_empty(), "{what}: not native: {:?}", h.not_native());
    let k = all_kinds(h);
    assert!(!k.contains("ValOp") && !k.contains("Interp"), "{what}: boxed IR {k:?}");
    let mut report = h.run_reachable(2_000);
    h.run_random(&mut tlx_testkit::Rng::new(seed), 200, &mut report);
    report.assert_ok(what);
    let (ir, native) = report.totals();
    assert_eq!(native.unsupported, 0, "{what}: {}", report.render());
    assert!(ir.agree > 0 && native.agree > 0, "{what}: {}", report.render());
    assert_all_tiers_agree(h, what, 2_000, false);
}

/// Assert `h` reaches native agreement and that default-mode and compatibility
/// (`-tlc`) exploration agree across the interpreter and every compiled backend,
/// including both normal and `TLX_PARANOID=1` settings.
pub(crate) fn assert_default_and_tlc_agree(name: &str, tla: &str, cfg: &str, h: &Harness, seed_val: u64) {
    assert_native_and_agree(h, name, seed(seed_val));
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let base = Arc::new(spec::load(tla, cfg));
            let model = EncModel::new(base.clone(), h.layout.clone(), vec![], &settings);
            let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
            let interp = explore(base.as_ref(), &opts);
            let compiled = explore(&model, &opts);
            assert_eq!(compiled.outcome, interp.outcome, "{name} [{backend}, paranoid={paranoid}] default outcome");
            assert_eq!(compiled.stats.distinct, interp.stats.distinct, "{name} [{backend}, paranoid={paranoid}] default distinct");
        }
    }
    assert_explore_all_backends_and_paranoid(tla, cfg, &h.layout, name);
}

/// Assert that the interpreter and every compiled backend reject `tla`/`cfg`
/// with an error containing `msg_substr` in both default and compatibility
/// modes, and that bounded reachable checking agrees across all tiers.
pub(crate) fn assert_both_error_all_backends(name: &str, tla: &str, cfg: &str, msg_substr: &str) {
    let base = Arc::new(spec::load(tla, cfg));
    let h = Harness::new(tla, cfg);
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    for compatibility in [false, true] {
        base.ip.set_compatibility(compatibility);
        let interp = explore(base.as_ref(), &opts);
        assert!(
            matches!(&interp.outcome, Outcome::Error(e) if e.message.contains(msg_substr)),
            "{name} (compat={compatibility}): expected interpreter error containing {msg_substr:?}, got {:?}",
            interp.outcome
        );
        for paranoid in [false, true] {
            for (backend, settings) in backends(paranoid) {
                let model = EncModel::new(base.clone(), h.layout.clone(), vec![], &settings);
                let compiled = explore(&model, &opts);
                assert!(
                    matches!(&compiled.outcome, Outcome::Error(e) if e.message.contains(msg_substr)),
                    "{name} (compat={compatibility}, {backend}, paranoid={paranoid}): expected error containing {msg_substr:?}, got {:?}",
                    compiled.outcome
                );
            }
        }
    }
    assert_all_tiers_agree(&h, name, 64, true);
}

/// Observe all reachable states of `base` via BFS and finalize their inferred
/// variable [`Shape`]s (without symmetry orbit closure or value-store rewrites).
pub(crate) fn observe_shapes(base: &InterpModel) -> Vec<Shape> {
    let mut obs = Observer::new(base.ip.prog.vars.len());
    let mut seen = HashSet::new();
    let mut frontier = Vec::new();
    base.init_states(&mut |s| {
        obs.observe(&s.vals);
        if seen.insert(base.fingerprint(&s)) {
            frontier.push(s);
        }
    })
    .unwrap();
    let mut idx = 0;
    while idx < frontier.len() {
        let cur = frontier[idx].clone();
        idx += 1;
        base.successors(&cur, &mut |t, _| {
            obs.observe(&t.vals);
            if seen.insert(base.fingerprint(&t)) {
                frontier.push(t);
            }
            true
        })
        .unwrap();
    }
    obs.finalize(&Hints::default())
}

/// Parameters for [`assert_dedup_matrix`].
pub(crate) struct DedupMatrix<'a> {
    pub(crate) label: &'a str,
    pub(crate) check_deadlock: bool,
    pub(crate) want_strategy: &'a str,
    pub(crate) expect_zero_cb: bool,
}

/// Explore `base` through the interpreter baseline and compare against `EncModel`
/// across `Raw64` / `Compact48`, `1` / `4` workers, all backends returned by
/// `backends_fn(false)` (asserting `want_strategy` and optional `0` `emit_cb`
/// calls on native backends), and `TLX_PARANOID=1` (`2` workers, `dedup_strategy
/// == "none"`). `check_model` runs on every constructed `EncModel`.
pub(crate) fn assert_dedup_matrix(
    cfg: &DedupMatrix<'_>,
    base: Arc<InterpModel>,
    layout: Arc<Layout>,
    backends_fn: impl Fn(bool) -> Vec<(&'static str, Settings)>,
    check_model: impl Fn(&EncModel, &str),
) {
    let interp = explore(&*base, &Options { workers: 1, check_deadlock: cfg.check_deadlock, ..Default::default() });
    assert_eq!(interp.outcome, Outcome::Ok, "{}: interp outcome", cfg.label);
    assert!(interp.stats.distinct > 0, "{}: non-empty state space", cfg.label);

    for (backend, settings) in backends_fn(false) {
        let raw64_slots = (interp.stats.distinct as usize).saturating_mul(2).max(MIN_SLOTS).next_power_of_two();
        for (tier, fp_cfg) in [("Raw64", FpConfig::fixed(raw64_slots)), ("Compact48", FpConfig::fixed(1 << 21))] {
            for workers in [1usize, 4] {
                let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
                check_model(&model, &format!("{} {backend}", cfg.label));
                assert_eq!(model.dedup_strategy(), cfg.want_strategy, "{} {backend} {tier} {workers}w strategy", cfg.label);
                let rep = explore(&model, &Options { workers, check_deadlock: cfg.check_deadlock, fp: fp_cfg, ..Default::default() });
                assert_eq!(rep.outcome, interp.outcome, "{} {backend} {tier} {workers}w outcome", cfg.label);
                assert_eq!(rep.stats.distinct, interp.stats.distinct, "{} {backend} {tier} {workers}w distinct", cfg.label);
                assert_eq!(rep.stats.generated, interp.stats.generated, "{} {backend} {tier} {workers}w generated", cfg.label);
                if cfg.expect_zero_cb && backend != "ir" {
                    assert_eq!(model.emit_cb_calls(), 0, "{} {backend} {tier} {workers}w must execute 0 emit_cb calls", cfg.label);
                }
            }
        }
    }

    // Cross-check under `TLX_PARANOID=1` (`dedup_strategy == "none"`).
    for (backend, settings) in backends_fn(true) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        check_model(&model, &format!("{} paranoid {backend}", cfg.label));
        assert_eq!(model.dedup_strategy(), "none", "{} paranoid {backend} must bypass dedup", cfg.label);
        let rep = explore(&model, &Options { workers: 2, check_deadlock: cfg.check_deadlock, ..Default::default() });
        assert_eq!(rep.outcome, interp.outcome, "{} paranoid {backend} outcome", cfg.label);
        assert_eq!(rep.stats.distinct, interp.stats.distinct, "{} paranoid {backend} distinct", cfg.label);
        assert_eq!(rep.stats.generated, interp.stats.generated, "{} paranoid {backend} generated", cfg.label);
    }
}

/// Explore `src`/`cfg` in compatibility mode (`-tlc`, single worker, deadlock
/// check disabled) through the interpreter and every compiled backend (`ir`,
/// `c`, `jit`) under both normal and `TLX_PARANOID=1` settings, asserting
/// identical outcome, distinct states, generated states, and depth, and
/// returning the interpreter [`Report`].
pub(crate) fn assert_explore_all_backends_and_paranoid(
    src: &str,
    cfg: &str,
    layout: &Arc<Layout>,
    label: &str,
) -> Report<tlx_eval::model::State> {
    let base = Arc::new(spec::load(src, cfg));
    base.ip.set_compatibility(true);
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(base.as_ref(), &opts);
    for paranoid in [false, true] {
        for (backend, settings) in backends(paranoid) {
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            let compiled = explore(&model, &opts);
            assert_eq!(compiled.outcome, interp.outcome, "{label}: {backend} (paranoid={paranoid}) outcome mismatch");
            assert_eq!(compiled.stats.distinct, interp.stats.distinct, "{label}: {backend} (paranoid={paranoid}) distinct mismatch");
            assert_eq!(compiled.stats.generated, interp.stats.generated, "{label}: {backend} (paranoid={paranoid}) generated mismatch");
            assert_eq!(compiled.stats.depth, interp.stats.depth, "{label}: {backend} (paranoid={paranoid}) depth mismatch");
        }
    }
    interp
}

/// Verify IR closure executor, generated C, and Cranelift JIT agree with the
/// interpreter on all reachable states of `h`.
pub(crate) fn assert_all_tiers_agree(h: &Harness, label: &str, max_states: usize, expect_error: bool) {
    let report = h.run_reachable(max_states);
    report.assert_ok(label);
    let (ir, native) = report.totals();
    assert_eq!(ir.wrong + native.wrong + ir.bailout + native.bailout, 0, "{label}:\n{}", report.render());
    if expect_error {
        assert!(ir.both_fail > 0 && native.both_fail + native.unsupported > 0, "{label}:\n{}", report.render());
    } else {
        assert!(ir.agree > 0 && native.agree > 0 && native.unsupported == 0, "{label}:\n{}", report.render());
    }
    #[cfg(feature = "jit")]
    if let Some(c_lib) = &h.lib {
        let verified = tlx_compile::verify::Program::new(&h.typing, h.init.as_ref(), &h.actions, &h.invariants, &h.aprops)
            .expect("verified IR for JIT");
        let jit = tlx_compile::jit::library(&verified, None, None, h.base.action_names(), h.base.invariant_names())
            .expect("Cranelift JIT builds");
        let (states, _) = h.reachable(max_states);
        for s in &states {
            let enc_s = h.encode(s).expect("state fits layout");
            for i in 0..h.invariants.len() as u32 {
                let c_rc = c_lib.invariant_raw(&enc_s, i);
                let j_rc = jit.lib.invariant_raw(&enc_s, i);
                assert_eq!(c_rc, j_rc, "{label}: C vs JIT mismatch on invariant {} for state {s:?}", h.base.invariant_names()[i as usize]);
            }
        }
    }
}

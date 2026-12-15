//! Shared helpers for the consolidated `tlx-compile` integration test binary.

use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::settings::Settings;
use tlx_layout::Layout;
#[cfg(feature = "jit")]
use tlx_runtime::Model;
use tlx_runtime::{explore, Options, Report};
use tlx_testkit::diff::Harness;
use tlx_testkit::spec;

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

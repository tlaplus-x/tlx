//! Integration tests for fused native entry points (`tlx_next_all`, `tlx_inv_all`)
//! and `<= 6`-bit pure boolean truth-table folding (`ExprKind::BoolLut`) across
//! the closure executor (`exec`), Cranelift JIT (`jit`), C codegen (`cgen`),
//! and `EncModel` (including `TLX_PARANOID=1`).

use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_compile::exec::fast;
use tlx_compile::ir::{Expr, ExprKind};
use tlx_compile::settings::Settings;
use tlx_layout::{Layout, Shape};
use tlx_native::native::{InvAllResult, NativeLib, NextAllResult, ERR, OK, UNSUPPORTED};
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_testkit::diff::Harness;
use tlx_testkit::spec::load;
use tlx_value::Value;

fn backends(paranoid: bool) -> Vec<(&'static str, Settings)> {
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

/// Build both the C `NativeLib` (from `Harness`) and the Cranelift JIT `NativeLib`
/// (when the `jit` feature is active) for `h`.
#[cfg_attr(not(feature = "jit"), allow(unused_variables))]
fn native_libs(h: &Harness) -> Vec<(&'static str, NativeLib)> {
    #[allow(unused_mut)]
    let mut libs: Vec<(&'static str, NativeLib)> = Vec::new();
    #[cfg(feature = "jit")]
    {
        let verified = tlx_compile::verify::Program::new(&h.typing, h.init.as_ref(), &h.actions, &h.invariants, &h.aprops)
            .expect("verified IR for JIT");
        let j = tlx_compile::jit::library(&verified, None, None, h.base.action_names(), h.base.invariant_names())
            .expect("JIT compilation succeeds");
        assert_eq!(j.native, h.native, "JIT and C NativeSet must match");
        libs.push(("jit", j.lib));
    }
    libs
}

fn contains_lut(e: &Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::BoolLut { .. });
    if !found {
        e.for_each_child(&mut |c| found |= contains_lut(c));
    }
    found
}

fn contains_div(e: &Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::IntBin(tlx_compile::ir::IntOp::DivFloor | tlx_compile::ir::IntOp::DivNat, _, _));
    if !found {
        e.for_each_child(&mut |c| found |= contains_div(c));
    }
    found
}

fn lut_contains_predicate(e: &Expr, pred: &dyn Fn(&Expr) -> bool) -> bool {
    if let ExprKind::BoolLut { inputs, .. } = &*e.kind {
        if inputs.iter().any(pred) {
            return true;
        }
    }
    let mut found = false;
    e.for_each_child(&mut |c| found |= lut_contains_predicate(c, pred));
    found
}

fn decode_runs(layout: &Layout, slab: &[u64], runs: &[(u32, usize)]) -> Vec<(u32, Vec<Value>)> {
    let mut out = Vec::new();
    let mut pos = 0usize;
    for &(act, end) in runs {
        while pos < end {
            let w = if layout.words == 0 { &[][..] } else { &slab[pos * layout.words..(pos + 1) * layout.words] };
            let vals = layout.decode_state(w);
            out.push((act, vals));
            pos += 1;
        }
    }
    out
}

#[test]
fn fused_next_all_multi_action_and_tau_prio_across_c_and_jit() {
    let src = r#"---- MODULE FusedMultiAction ----
EXTENDS Integers
VARIABLES a, b, c, flag
Init == a = 0 /\ b = 0 /\ c = 0 /\ flag = FALSE
A0 == a = 0 /\ a' = 1 /\ b' \in 0..1 /\ c' = c /\ flag' = TRUE
A1 == a = 1 /\ a' = 2 /\ b' = b /\ c' = (c + 1) % 3 /\ flag' = FALSE
A2 == b < 2 /\ a' = a /\ b' = b + 1 /\ c' = c /\ flag' = ~flag
A3 == c < 2 /\ a' = a /\ b' = b /\ c' = c + 1 /\ flag' = flag
A4 == flag /\ a' = 0 /\ b' = 0 /\ c' = 0 /\ flag' = FALSE
Next == A0 \/ A1 \/ A2 \/ A3 \/ A4
Inv == a \in 0..2 /\ b \in 0..2 /\ c \in 0..2
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 2 }, Shape::Bool];
    let h = Harness::with_shapes(src, cfg, shapes.clone());
    assert_eq!(h.base.action_names().len(), 5);
    assert!(h.native.actions.iter().all(|&ok| ok), "all 5 actions must be native");

    let c_lib = h.lib.as_ref().expect("C library built");
    let jit_libs = native_libs(&h);
    let all_libs: Vec<(&str, &NativeLib)> = std::iter::once(("c", c_lib)).chain(jit_libs.iter().map(|(n, l)| (*n, l))).collect();

    // State s0 = (a=0, b=0, c=0, flag=FALSE): A0 emits 2 states, A1 emits 0, A2 emits 1, A3 emits 1, A4 emits 0.
    let mut s0 = vec![0u64; h.layout.words];
    h.layout.encode_state(&[Value::Int(0), Value::Int(0), Value::Int(0), Value::Bool(false)], &mut s0).unwrap();
    // State s1 = (a=1, b=0, c=0, flag=TRUE): A0 emits 0, A1 emits 1, A2 emits 1, A3 emits 1, A4 emits 1.
    let mut s1 = vec![0u64; h.layout.words];
    h.layout.encode_state(&[Value::Int(1), Value::Int(0), Value::Int(0), Value::Bool(true)], &mut s1).unwrap();

    for (name, lib) in &all_libs {
        assert!(lib.has_next_all(), "{name} must export tlx_next_all");
        assert!(lib.has_inv_all(), "{name} must export tlx_inv_all");

        // (a) Multi-action pure native (prio = 0): A0(2), A2(1), A3(1) = 4 states total.
        let (mut slab, mut runs) = (Vec::new(), Vec::new());
        let r = lib.next_all_flat(&s0, 0, &mut slab, &mut runs);
        assert_eq!(r, NextAllResult { rc: OK, states: 4, raw_emitted: 4, failed_action: None, paused_action: None }, "{name} prio=0");
        assert_eq!(runs, vec![(0, 2), (2, 3), (3, 4)], "{name} action runs");
        let got = decode_runs(&h.layout, &slab, &runs);
        assert_eq!(
            got,
            vec![
                (0, vec![Value::Int(1), Value::Int(0), Value::Int(0), Value::Bool(true)]),
                (0, vec![Value::Int(1), Value::Int(1), Value::Int(0), Value::Bool(true)]),
                (2, vec![Value::Int(0), Value::Int(1), Value::Int(0), Value::Bool(true)]),
                (3, vec![Value::Int(0), Value::Int(0), Value::Int(1), Value::Bool(false)]),
            ],
            "{name} decoded states"
        );

        // (b1) Tau-prioritized short-circuit (prio = 1): A0 emits 2 states and stops before A1..A4.
        slab.clear();
        runs.clear();
        let r = lib.next_all_flat(&s0, 1, &mut slab, &mut runs);
        assert_eq!(
            r,
            NextAllResult { rc: OK, states: 2, raw_emitted: 2, failed_action: None, paused_action: None },
            "{name} prio=1 short-circuit"
        );
        assert_eq!(runs, vec![(0, 2)], "{name} prio=1 runs");

        // (b2) Tau-prioritized fallthrough then short-circuit (prio = 2 on s1): A0 emits 0, A1 emits 1 and stops!
        slab.clear();
        runs.clear();
        let r = lib.next_all_flat(&s1, 2, &mut slab, &mut runs);
        assert_eq!(r, NextAllResult { rc: OK, states: 1, raw_emitted: 1, failed_action: None, paused_action: None }, "{name} prio=2 on s1");
        assert_eq!(runs, vec![(1, 1)], "{name} prio=2 runs on s1");
    }

    // End-to-end EncModel multi-worker exploration (exercises EncModel::successors -> tlx_next_all
    // and check_invariants -> tlx_inv_all) with TLX_PARANOID=1 across all backends.
    let base = Arc::new(load(src, cfg));
    let layout = Arc::new(Layout::new(shapes));
    let opts = Options { workers: 2, check_deadlock: false, ..Default::default() };
    let interp = explore(&*base, &opts);
    assert_eq!(interp.outcome, Outcome::Ok);
    for (name, settings) in backends(true) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        let got = explore(&model, &opts);
        assert_eq!(got.outcome, Outcome::Ok, "{name} paranoid explore failed");
        assert_eq!(
            (got.stats.distinct, got.stats.generated, got.stats.depth),
            (interp.stats.distinct, interp.stats.generated, interp.stats.depth),
            "{name} stats mismatch"
        );
    }
}

#[test]
fn fused_next_all_partial_bailout_mid_batch_across_c_and_jit() {
    // Action 0 emits 2 states cleanly.
    // Action 1 emits 1 partial state (k = 1) and then triggers a layout-range error
    // (k = 2 -> y' = 5 outside Shape::Int { lo: 0, hi: 2 }, returning TLX_ERR in native).
    // Action 2 emits 1 state cleanly.
    let src = r#"---- MODULE PartialBailout ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A0 == x' = x /\ y' \in 1..2
A1 == x' = 1 /\ y' \in {1, 5}
A2 == x' = 2 /\ y' = 0
Next == A0 \/ A1 \/ A2
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 2 }];
    let h = Harness::with_shapes(src, cfg, shapes.clone());
    assert_eq!(h.base.action_names().len(), 3, "expected 3 actions, got {:?}", h.base.action_names());
    assert!(h.native.actions.iter().all(|&ok| ok), "all 3 actions must compile natively");

    let c_lib = h.lib.as_ref().expect("C library built");
    let jit_libs = native_libs(&h);
    let all_libs: Vec<(&str, &NativeLib)> = std::iter::once(("c", c_lib)).chain(jit_libs.iter().map(|(n, l)| (*n, l))).collect();

    let mut s0 = vec![0u64; h.layout.words];
    h.layout.encode_state(&[Value::Int(0), Value::Int(0)], &mut s0).unwrap();

    for (name, lib) in &all_libs {
        let (mut slab, mut runs) = (Vec::new(), Vec::new());
        let r = lib.next_all_flat(&s0, 0, &mut slab, &mut runs);
        assert_eq!(
            r,
            NextAllResult { rc: ERR, states: 2, raw_emitted: 3, failed_action: Some(1), paused_action: None },
            "{name} partial bailout on ERR"
        );
        // Action 0's 2 states are kept; action 1's partial state (1, 1) was discarded!
        assert_eq!(runs, vec![(0, 2)], "{name} only committed prefix 0..1 kept");
        let got = decode_runs(&h.layout, &slab, &runs);
        assert_eq!(
            got,
            vec![(0, vec![Value::Int(0), Value::Int(1)]), (0, vec![Value::Int(0), Value::Int(2)])],
            "{name} prefix 0..1 states"
        );
    }

    // End-to-end EncModel::successors partial-bailout recovery:
    // Action 1 emits 1 partial state (k = 0) and then hits `TLX_ERR` on `Len(Append(s, 2))`
    // because intermediate length 2 exceeds `Shape::Seq { max_len: 1 }`, while the interpreter
    // succeeds with `y' = 2` (which fits `Shape::Int { lo: 0, hi: 2 }`).
    let bailout_recover_src = r#"---- MODULE PartialBailoutRecover ----
EXTENDS Integers, Sequences
VARIABLES s, y
Init == s = <<1>> /\ y = 0
A0 == s' = s /\ y' \in 1..2
A1 == s' = s /\ \E k \in 0..1 : y' = IF k = 0 THEN 0 ELSE Len(Append(s, 2))
A2 == s' = s /\ y' = 2
Next == A0 \/ A1 \/ A2
====
"#;
    let rec_shapes = vec![Shape::Seq { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_len: 1 }, Shape::Int { lo: 0, hi: 2 }];
    let rec_h = Harness::with_shapes(bailout_recover_src, cfg, rec_shapes.clone());
    assert_eq!(rec_h.base.action_names().len(), 3, "expected 3 actions, got {:?}", rec_h.base.action_names());
    assert!(rec_h.native.actions.iter().all(|&ok| ok), "all 3 actions must compile natively");
    let mut rec_s0 = vec![0u64; rec_h.layout.words];
    rec_h.layout.encode_state(&[Value::tuple(vec![Value::Int(1)]), Value::Int(0)], &mut rec_s0).unwrap();

    // Confirm directly that `tlx_next_all` hits partial bailout at action 1 (after A1's partial emit y'=0!)
    // on BOTH C and JIT!
    let rec_c = rec_h.lib.as_ref().expect("C lib");
    let rec_jits = native_libs(&rec_h);
    for (name, lib) in std::iter::once(("c", rec_c)).chain(rec_jits.iter().map(|(n, l)| (*n, l))) {
        let (mut slab, mut runs) = (Vec::new(), Vec::new());
        let r = lib.next_all_flat(&rec_s0, 0, &mut slab, &mut runs);
        assert_eq!(
            r,
            NextAllResult { rc: ERR, states: 2, raw_emitted: 3, failed_action: Some(1), paused_action: None },
            "{name} must bail at action 1"
        );
        assert_eq!(runs, vec![(0, 2)], "{name} must keep A0 and drop A1 partial emit");
    }

    // Now verify EncModel::successors recovers seamlessly across C, JIT, and IR (normal & paranoid),
    // preserving exact state multiset and action IDs [0, 0, 1, 1, 2]!
    let rec_base = Arc::new(load(bailout_recover_src, cfg));
    let rec_layout = Arc::new(Layout::new(rec_shapes));
    let mut want: Vec<(u32, Vec<Value>)> = Vec::new();
    let mut init_v = None;
    rec_base
        .init_states(&mut |st| {
            init_v = Some(st);
        })
        .unwrap();
    let init_v = init_v.unwrap();
    rec_base
        .successors(&init_v, &mut |t, act| {
            want.push((act, t.vals.to_vec()));
            true
        })
        .unwrap();
    assert_eq!(want.len(), 5, "expected 2 from A0 + 2 from A1 + 1 from A2");

    for paranoid in [false, true] {
        for (name, settings) in backends(paranoid) {
            let model = EncModel::new(rec_base.clone(), rec_layout.clone(), vec![], &settings);
            let mut init_e = None;
            model
                .init_states(&mut |st| {
                    init_e = Some(st);
                })
                .unwrap();
            let init_e = init_e.unwrap();
            let mut got: Vec<(u32, Vec<Value>)> = Vec::new();
            model
                .successors(&init_e, &mut |t, act| {
                    got.push((act, model.values(&t).to_vec()));
                    true
                })
                .unwrap();
            assert_eq!(got, want, "{name} (paranoid={paranoid}) partial bailout successor/action-id mismatch");
        }
    }

    // Also verify direct `tlx_next_all` partial bailout when action 1 is statically UNSUPPORTED
    // (non-native due to streaming normalized subset enumeration `s' \subseteq ...`) across C & JIT!
    let unsup_src = r#"---- MODULE PartialUnsupported ----
EXTENDS Integers
VARIABLES x, s
Init == x = 0 /\ s = {1}
A0 == x' \in 1..2 /\ s' = s
A1 == x' = x /\ s' \subseteq {1, 2}
A2 == x' = 2 /\ s' = s
Next == A0 \/ A1 \/ A2
====
"#;
    let unsup_shapes = vec![Shape::Int { lo: 0, hi: 2 }, Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 2 }), max_card: 2 }];
    let uh = Harness::with_shapes(unsup_src, cfg, unsup_shapes);
    assert!(
        uh.native.actions[0] && !uh.native.actions[1] && uh.native.actions[2],
        "expected [true, false, true], got {:?}",
        uh.native.actions
    );
    let mut us0 = vec![0u64; uh.layout.words];
    uh.layout.encode_state(&[Value::Int(0), Value::set_from(vec![Value::Int(1)]).unwrap()], &mut us0).unwrap();
    let uc = uh.lib.as_ref().expect("C lib");
    let ujits = native_libs(&uh);
    for (name, lib) in std::iter::once(("c", uc)).chain(ujits.iter().map(|(n, l)| (*n, l))) {
        let (mut slab, mut runs) = (Vec::new(), Vec::new());
        let r = lib.next_all_flat(&us0, 0, &mut slab, &mut runs);
        assert_eq!(
            r,
            NextAllResult { rc: UNSUPPORTED, states: 2, raw_emitted: 2, failed_action: Some(1), paused_action: None },
            "{name} UNSUPPORTED bailout"
        );
        assert_eq!(runs, vec![(0, 2)], "{name} action 0 prefix preserved");
    }
}

#[test]
fn fused_inv_all_holds_violation_order_and_unsupported_across_c_and_jit() {
    // 4 pure-native invariants checked in declaration order.
    let src = r#"---- MODULE FusedInvs ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 2 /\ y' = 2
Inv0 == x >= 0
Inv1 == x < 2
Inv2 == y < 2
Inv3 == x + y < 3
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS Inv0 Inv1 Inv2 Inv3\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![Shape::Int { lo: 0, hi: 3 }, Shape::Int { lo: 0, hi: 3 }];
    let h = Harness::with_shapes(src, cfg, shapes.clone());
    assert!(h.native.invariants.iter().all(|&ok| ok));

    let c_lib = h.lib.as_ref().expect("C lib");
    let jit_libs = native_libs(&h);
    let all_libs: Vec<(&str, &NativeLib)> = std::iter::once(("c", c_lib)).chain(jit_libs.iter().map(|(n, l)| (*n, l))).collect();

    let encode = |x: i64, y: i64| {
        let mut w = vec![0u64; h.layout.words];
        h.layout.encode_state(&[Value::Int(x), Value::Int(y)], &mut w).unwrap();
        w
    };
    let s_ok = encode(1, 1); // all 4 hold
    let s_v1_v2_v3 = encode(2, 2); // Inv1, Inv2, Inv3 all violated -> must report 1!
    let s_v2_v3 = encode(1, 2); // Inv2, Inv3 violated -> must report 2!

    for (name, lib) in &all_libs {
        assert_eq!(lib.invariants_all_raw(&s_ok, 0, 4), InvAllResult::AllHold, "{name} all hold");
        assert_eq!(lib.invariants_all_raw(&s_ok, 0, 0), InvAllResult::AllHold, "{name} zero count");
        assert_eq!(
            lib.invariants_all_raw(&s_v1_v2_v3, 0, 4),
            InvAllResult::Stopped { idx: 1, status: 0 },
            "{name} first violated must be 1"
        );
        assert_eq!(
            lib.invariants_all_raw(&s_v1_v2_v3, 2, 2),
            InvAllResult::Stopped { idx: 2, status: 0 },
            "{name} start=2 violated must be 2"
        );
        assert_eq!(lib.invariants_all_raw(&s_v2_v3, 0, 4), InvAllResult::Stopped { idx: 2, status: 0 }, "{name} first violated must be 2");
    }

    // Verify EncModel reports exact first-violated invariant name matching declaration order.
    let base = Arc::new(load(src, cfg));
    let layout = Arc::new(Layout::new(shapes));
    for (name, settings) in backends(true) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        let r = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(r.outcome, Outcome::InvariantViolated("Inv1".into()), "{name} must report Inv1 first");
    }

    // Case (c): Invariant 1 returns UNSUPPORTED (non-native boxed expression that holds)
    // while Invariant 2 fails (`FALSE`).
    let unsup_inv_src = r#"---- MODULE FusedInvUnsup ----
EXTENDS Integers, TLC
VARIABLES x
Init == x = 0
Next == x' = (x + 1) % 3
Inv0 == x >= 0
Inv1 == ToString(x) /= "impossible"
Inv2 == x < 2
====
"#;
    let unsup_cfg = "INIT Init\nNEXT Next\nINVARIANTS Inv0 Inv1 Inv2\nCHECK_DEADLOCK FALSE\n";
    let uh = Harness::with_shapes(unsup_inv_src, unsup_cfg, vec![Shape::Int { lo: 0, hi: 2 }]);
    assert_eq!(uh.native.invariants[..3], [true, false, true], "Inv0 & Inv2 native, Inv1 unsupported");
    let mut uw = vec![0u64; uh.layout.words];
    uh.layout.encode_state(&[Value::Int(2)], &mut uw).unwrap();

    let uc = uh.lib.as_ref().expect("C lib");
    let ujits = native_libs(&uh);
    for (name, lib) in std::iter::once(("c", uc)).chain(ujits.iter().map(|(n, l)| (*n, l))) {
        assert_eq!(
            lib.invariants_all_raw(&uw, 0, 3),
            InvAllResult::Stopped { idx: 1, status: UNSUPPORTED },
            "{name} stops at UNSUPPORTED Inv1"
        );
        assert_eq!(lib.invariants_all_raw(&uw, 2, 1), InvAllResult::Stopped { idx: 2, status: 0 }, "{name} detects violation at Inv2");
    }

    let ubase = Arc::new(load(unsup_inv_src, unsup_cfg));
    let ulayout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }]));
    for (name, settings) in backends(true) {
        let model = EncModel::new(ubase.clone(), ulayout.clone(), vec![], &settings);
        let r = explore(&model, &Options { workers: 1, check_deadlock: false, ..Default::default() });
        assert_eq!(r.outcome, Outcome::InvariantViolated("Inv2".into()), "{name} must report Inv2 after UNSUPPORTED Inv1");
    }
}

#[test]
fn bool_lut_positive_and_syntactic_perturbation_across_exec_jit_cgen() {
    let src = r#"---- MODULE BoolLutEquiv ----
EXTENDS Integers
VARIABLES a, b, c, d, e, f
Init == a = FALSE /\ b = FALSE /\ c = FALSE /\ d = FALSE /\ e = FALSE /\ f = FALSE
Next == a' \in BOOLEAN /\ b' \in BOOLEAN /\ c' \in BOOLEAN /\ d' \in BOOLEAN /\ e' \in BOOLEAN /\ f' \in BOOLEAN

\* 5-variable canonical formula and three syntactic perturbations (De Morgan, reordered, ITE+implies).
FOrig     == (a /\ b) \/ (~a /\ c /\ (d <=> e))
FDeMorgan == ~(~(a /\ b) /\ ~(~a /\ c /\ (d <=> e)))
FReorder  == (~a /\ (e <=> d) /\ c) \/ (b /\ a)
FIteImp   == IF a THEN b ELSE (c /\ (d => e) /\ (e => d))

\* 6-variable formula exercising all 64 bits (including bit 63 when all 6 inputs are TRUE).
FSixVar   == (a /\ b /\ c) \/ (d /\ (e <=> f)) \/ (~a /\ ~d /\ f)

\* Redundant input pruning: `c` is irrelevant, leaving a 2-input LUT over (a, b).
FRedund   == (a /\ b /\ c) \/ (a /\ b /\ ~c)

\* Constant contradiction over >= 3 ops folds straight to FALSE.
FContra   == a /\ ~a /\ b /\ c
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS FOrig FDeMorgan FReorder FIteImp FSixVar FRedund FContra\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![Shape::Bool; 6];
    let h = Harness::with_shapes(src, cfg, shapes);
    assert!(h.native.invariants.iter().all(|&ok| ok), "all LUT invariants must be native");

    // Verify IR folding actually produced BoolLut with exact expected truth tables.
    let lut_mask = |idx: usize| -> (u64, usize) {
        match &*h.invariants[idx].body.kind {
            ExprKind::BoolLut { mask, inputs } => (*mask, inputs.len()),
            other => panic!("invariant {} ({}) did not fold to BoolLut: {other:?}", idx, h.invariants[idx].name),
        }
    };
    let (m_orig, k_orig) = lut_mask(0);
    let (m_demorgan, k_demorgan) = lut_mask(1);
    let (_, k_reorder) = lut_mask(2);
    let (m_ite, k_ite) = lut_mask(3);
    let (m_six, k_six) = lut_mask(4);
    let (m_redund, k_redund) = lut_mask(5);

    assert_eq!(k_orig, 5);
    assert_eq!(k_demorgan, 5);
    assert_eq!(k_reorder, 5);
    assert_eq!(k_ite, 5);
    // Identical leaf order (a, b, c, d, e) => exact same 32-bit mask!
    assert_eq!(m_orig, m_demorgan, "De Morgan rewrite must produce identical truth table mask");
    assert_eq!(m_orig, m_ite, "ITE+implies rewrite must produce identical truth table mask");
    // Independently compute expected mask for (a /\ b) \/ (~a /\ c /\ (d <=> e)):
    let mut expected_5 = 0u64;
    for bits in 0u32..32 {
        let (a, b, c, d, e) = ((bits & 1) != 0, (bits & 2) != 0, (bits & 4) != 0, (bits & 8) != 0, (bits & 16) != 0);
        if (a && b) || (!a && c && (d == e)) {
            expected_5 |= 1u64 << bits;
        }
    }
    assert_eq!(m_orig, expected_5, "5-var truth table mask mismatch");

    assert_eq!(k_six, 6);
    let mut expected_6 = 0u64;
    for bits in 0u32..64 {
        let (a, b, c, d, e, f) = ((bits & 1) != 0, (bits & 2) != 0, (bits & 4) != 0, (bits & 8) != 0, (bits & 16) != 0, (bits & 32) != 0);
        if (a && b && c) || (d && (e == f)) || (!a && !d && f) {
            expected_6 |= 1u64 << bits;
        }
    }
    assert_eq!(m_six, expected_6, "6-var truth table mask mismatch");
    assert_eq!(m_six >> 63, 1, "bit 63 of 6-var truth table must be exercised");

    assert_eq!((m_redund, k_redund), (0b1000, 2), "redundant variable c must be pruned");
    assert!(matches!(&*h.invariants[6].body.kind, ExprKind::Const(Value::Bool(false))), "contradiction must fold to Const(false)");

    // Exhaustively check all 2^6 = 64 boolean assignments across exec, C, JIT, and interpreter!
    let c_lib = h.lib.as_ref().expect("C lib");
    let jit_libs = native_libs(&h);
    let fast_preds: Vec<fast::PredProg> =
        h.invariants.iter().map(|p| h.fast.predicate(&h.typing, p).expect("exec compiles BoolLut")).collect();

    for bits in 0u32..64 {
        let vals = vec![
            Value::Bool((bits & 1) != 0),
            Value::Bool((bits & 2) != 0),
            Value::Bool((bits & 4) != 0),
            Value::Bool((bits & 8) != 0),
            Value::Bool((bits & 16) != 0),
            Value::Bool((bits & 32) != 0),
        ];
        let mut words = vec![0u64; h.layout.words];
        h.layout.encode_state(&vals, &mut words).unwrap();
        let vs = tlx_eval::model::State::new(vals.into(), 1, 0);

        for (i, fast_pred) in fast_preds.iter().enumerate() {
            let want = h.base.check_invariant(&vs, i).unwrap().is_none();
            let run = fast::Run::words(&h.base.ip, &h.typing, &h.fast, 1);
            // SAFETY: `words` was encoded by `h.layout` above.
            let got_exec = unsafe { fast::eval_pred_words(&run, fast_pred, &words) }.expect("exec eval");
            assert_eq!(got_exec, want, "exec mismatch on inv {i} bits={bits:#08b}");

            let got_c = c_lib.invariant_raw(&words, i as u32);
            assert_eq!(got_c, i32::from(want), "C mismatch on inv {i} bits={bits:#08b}");

            for (jname, jlib) in &jit_libs {
                let got_jit = jlib.invariant_raw(&words, i as u32);
                assert_eq!(got_jit, i32::from(want), "{jname} mismatch on inv {i} bits={bits:#08b}");
            }
        }
        // Perturbations 0, 1, 2, 3 must agree on every assignment.
        let v0 = c_lib.invariant_raw(&words, 0);
        for i in 1..4 {
            assert_eq!(c_lib.invariant_raw(&words, i), v0, "perturbation {i} disagreed at bits={bits:#08b}");
        }
    }
}

#[test]
fn bool_lut_negative_short_circuit_soundness_across_exec_jit_cgen() {
    let src = r#"---- MODULE BoolLutShortCircuit ----
EXTENDS Integers
VARIABLES a, b, c, x, f
Init == a = TRUE /\ b = FALSE /\ c = FALSE /\ x = 0 /\ f = [i \in 1..2 |-> i]
Next == a' \in BOOLEAN /\ b' \in BOOLEAN /\ c' \in BOOLEAN /\ x' \in 0..3 /\ f' = f

\* Negative 1: division-by-zero guarded by (x /= 0).
InvDiv    == a /\ (x /= 0) /\ ((10 \div x) > 1 \/ b \/ c)

\* Negative 2: out-of-domain function application guarded by (x \in DOMAIN f).
InvDom    == a /\ (x \in DOMAIN f) /\ (f[x] = 1 \/ b \/ c)

\* Positive+Negative hybrid: 4-var total prefix folds into BoolLut while (10 \div x > 1) stays guarded!
InvPrefix == a /\ b /\ ~c /\ (x /= 0) /\ ((10 \div x) > 1)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS InvDiv InvDom InvPrefix\nCHECK_DEADLOCK FALSE\n";
    let shapes =
        vec![Shape::Bool, Shape::Bool, Shape::Bool, Shape::Int { lo: 0, hi: 3 }, Shape::Tuple(vec![Shape::Int { lo: 1, hi: 2 }; 2].into())];
    let h = Harness::with_shapes(src, cfg, shapes.clone());
    assert!(h.native.invariants.iter().all(|&ok| ok), "all short-circuit invariants must be native");

    // Soundness IR check: division MUST NEVER appear inside any BoolLut input!
    assert!(!lut_contains_predicate(&h.invariants[0].body, &contains_div), "InvDiv pulled division into BoolLut!");
    assert!(!lut_contains_predicate(&h.invariants[2].body, &contains_div), "InvPrefix pulled division into BoolLut!");
    // And InvPrefix's total 4-input prefix MUST have folded into a BoolLut!
    assert!(contains_lut(&h.invariants[2].body), "InvPrefix total prefix should fold into BoolLut");

    let c_lib = h.lib.as_ref().expect("C lib");
    let jit_libs = native_libs(&h);
    let fast_preds: Vec<fast::PredProg> = h.invariants.iter().map(|p| h.fast.predicate(&h.typing, p).expect("exec compiles")).collect();
    let f_val = Value::fcn_from_pairs(vec![(Value::Int(1), Value::Int(1)), (Value::Int(2), Value::Int(2))]).unwrap();

    // Test every combination including x = 0 (where 10 \div x and f[x] WOULD fail if evaluated eagerly!).
    for a in [false, true] {
        for b in [false, true] {
            for c in [false, true] {
                for x in 0i64..=3 {
                    let vals = vec![Value::Bool(a), Value::Bool(b), Value::Bool(c), Value::Int(x), f_val.clone()];
                    let mut words = vec![0u64; h.layout.words];
                    h.layout.encode_state(&vals, &mut words).unwrap();
                    let vs = tlx_eval::model::State::new(vals.into(), 1, 0);

                    for (i, fast_pred) in fast_preds.iter().enumerate() {
                        let want = h.base.check_invariant(&vs, i).expect("interpreter must not error").is_none();
                        if x == 0 && a {
                            assert!(!want, "at x=0, a=TRUE invariant {i} must short-circuit to FALSE");
                        }
                        let run = fast::Run::words(&h.base.ip, &h.typing, &h.fast, 1);
                        // SAFETY: `words` was encoded by `h.layout` above.
                        let got_exec =
                            unsafe { fast::eval_pred_words(&run, fast_pred, &words) }.expect("exec must NOT error on guarded partial op");
                        assert_eq!(got_exec, want, "exec mismatch inv {i} at a={a} b={b} c={c} x={x}");

                        let got_c = c_lib.invariant_raw(&words, i as u32);
                        assert_eq!(got_c, i32::from(want), "C must NOT error on guarded partial op (inv {i}, x={x})");

                        for (jname, jlib) in &jit_libs {
                            let got_jit = jlib.invariant_raw(&words, i as u32);
                            assert_eq!(got_jit, i32::from(want), "{jname} must NOT error on guarded partial op (inv {i}, x={x})");
                        }
                    }
                }
            }
        }
    }

    // Also test overflow short-circuit guard: a /\ (x < 2147483647) /\ ((x + 1 > 0) \/ b \/ c) at x = 2147483647.
    let ovf_src = r#"---- MODULE BoolLutOverflow ----
EXTENDS Integers
VARIABLES a, b, c, x
Init == a = TRUE /\ b = FALSE /\ c = FALSE /\ x = 2147483647
Next == a' = a /\ b' = b /\ c' = c /\ x' = x
InvOvf == a /\ (x < 2147483647) /\ ((x + 1 > 0) \/ b \/ c)
====
"#;
    let ovf_cfg = "INIT Init\nNEXT Next\nINVARIANT InvOvf\nCHECK_DEADLOCK FALSE\n";
    let oh = Harness::with_shapes(ovf_src, ovf_cfg, vec![Shape::Bool, Shape::Bool, Shape::Bool, Shape::Int { lo: 0, hi: i32::MAX as i64 }]);
    assert!(oh.native.invariants[0]);
    let mut ow = vec![0u64; oh.layout.words];
    oh.layout.encode_state(&[Value::Bool(true), Value::Bool(false), Value::Bool(false), Value::Int(i32::MAX as i64)], &mut ow).unwrap();
    let ofast = oh.fast.predicate(&oh.typing, &oh.invariants[0]).expect("exec compiles");
    let orun = fast::Run::words(&oh.base.ip, &oh.typing, &oh.fast, 1);
    // SAFETY: `ow` was encoded by `oh.layout` above.
    assert!(!unsafe { fast::eval_pred_words(&orun, &ofast, &ow) }.expect("exec must not overflow"));
    assert_eq!(oh.lib.as_ref().unwrap().invariant_raw(&ow, 0), 0, "C must short-circuit to FALSE without overflow");
    for (jname, jlib) in &native_libs(&oh) {
        assert_eq!(jlib.invariant_raw(&ow, 0), 0, "{jname} must short-circuit to FALSE without overflow");
    }
}

#[test]
fn fused_single_worker_default_search_and_early_violation_counts() {
    // Pure multi-action model with pipelining enabled (`can_pipeline_successors() == true`).
    // Default search uses 1 worker (`Options::default().workers == 1`); verify
    // `tlx_next_all` actually runs on that path AND that an early invariant
    // violation preserves exact `-workers 1` generated/distinct counts.
    let ok_src = r#"---- MODULE FusedSingleWorkerOk ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A0 == x < 3 /\ x' = x + 1 /\ y' = y
A1 == y < 3 /\ x' = x /\ y' = y + 1
A2 == x > 0 /\ y > 0 /\ x' = x - 1 /\ y' = y - 1
Next == A0 \/ A1 \/ A2
Inv == x \in 0..3 /\ y \in 0..3
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![Shape::Int { lo: 0, hi: 3 }, Shape::Int { lo: 0, hi: 3 }];
    let base = Arc::new(load(ok_src, cfg));
    assert!(base.can_pipeline_successors(), "pure model must enable pipelining");
    let layout = Arc::new(Layout::new(shapes.clone()));
    let opts = Options { check_deadlock: false, ..Default::default() };
    assert_eq!(opts.workers, 1, "default worker count must be 1");
    let interp = explore(&*base, &opts);
    assert_eq!(interp.outcome, Outcome::Ok);

    for paranoid in [false, true] {
        for (name, settings) in backends(paranoid) {
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            assert!(model.can_pipeline_successors());
            let got = explore(&model, &opts);
            assert_eq!(got.outcome, Outcome::Ok, "{name} paranoid={paranoid}");
            assert_eq!(
                (got.stats.distinct, got.stats.generated, got.stats.depth),
                (interp.stats.distinct, interp.stats.generated, interp.stats.depth),
                "{name} paranoid={paranoid} stats mismatch"
            );
            if name != "ir" {
                assert!(model.fused_next_ran(), "{name} paranoid={paranoid}: default 1-worker search must invoke tlx_next_all");
            }
        }
    }

    // Early violation on default 1-worker search:
    // Action 0 emits x'=1 (ok), x'=2 (VIOLATES Inv), x'=3 (ok);
    // Action 1 emits 20 more states; Action 2 emits 5 more states.
    // Single-worker search must stop at (x=2, y=0) with exact generated count = 1 (init) + 2 = 3.
    let viol_src = r#"---- MODULE FusedSingleWorkerViol ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A0 == x = 0 /\ x' \in 1..3 /\ y' = 0
A1 == x = 0 /\ x' \in 1..20 /\ y' = 1
A2 == x = 0 /\ x' \in 1..5 /\ y' = 2
Next == A0 \/ A1 \/ A2
Inv == x /= 2
====
"#;
    let v_base = Arc::new(load(viol_src, cfg));
    assert!(v_base.can_pipeline_successors());
    let v_layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 20 }, Shape::Int { lo: 0, hi: 2 }]));
    let v_interp = explore(&*v_base, &opts);
    assert_eq!(v_interp.outcome, Outcome::InvariantViolated("Inv".into()));

    for paranoid in [false, true] {
        for (name, settings) in backends(paranoid) {
            let model = EncModel::new(v_base.clone(), v_layout.clone(), vec![], &settings);
            let got = explore(&model, &opts);
            assert_eq!(got.outcome, v_interp.outcome, "{name} paranoid={paranoid}");
            assert_eq!(
                got.stats.generated, v_interp.stats.generated,
                "{name} paranoid={paranoid}: 1-worker early violation generated count must match"
            );
            assert_eq!(
                got.stats.distinct, v_interp.stats.distinct,
                "{name} paranoid={paranoid}: 1-worker early violation distinct count must match"
            );
            assert_eq!(got.stats.depth, v_interp.stats.depth);
            assert_eq!(got.trace.len(), v_interp.trace.len());
            if name != "ir" {
                assert!(model.fused_next_ran(), "{name} paranoid={paranoid}: 1-worker violation search must invoke tlx_next_all");
            }
        }
    }
}

#[test]
fn fused_next_all_word_budget_action_boundary_and_early_stop() {
    // 17-word state (15-word Seq + 2 Ints):
    //   A0 emits 2,500 states (~42,500 words < DEFAULT_FUSED_WORD_BUDGET = 65,536).
    //   A1 emits 2,000 states with exact 2x duplicate multiplicity (~76,500 words > 65,536).
    //   A2 emits 3 states -> crosses live word budget at action boundary k = 2 and
    //      returns to per-action expansion for A2 and A3!
    //   A3 emits 2 states.
    let src = r#"---- MODULE FusedWordBudget ----
EXTENDS Integers, Sequences
VARIABLES s, x, y
Init == s = <<1, 2>> /\ x = 0 /\ y = 0
A0 == s' = s /\ y' = 0 /\ x' \in 1..2500
A1 == s' = s /\ y' = 1 /\ \E k \in 2..2001 : x' = 3000 + (k \div 2)
A2 == s' = s /\ y' = 2 /\ x' \in 1..3
A3 == s' = s /\ y' = 3 /\ x' \in 4..5
Next == A0 \/ A1 \/ A2 \/ A3
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![
        Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 10_000_000_000 }), max_len: 16 },
        Shape::Int { lo: 0, hi: 5000 },
        Shape::Int { lo: 0, hi: 3 },
    ];
    let base = Arc::new(load(src, cfg));
    assert_eq!(base.action_names().len(), 4);
    let layout = Arc::new(Layout::new(shapes));
    assert!(layout.words >= 16, "expected >= 16 words per state to cross 65,536-word budget, got {}", layout.words);

    let mut init_v = None;
    base.init_states(&mut |st| init_v = Some(st)).unwrap();
    let init_v = init_v.unwrap();
    let mut want: Vec<(u32, Vec<Value>)> = Vec::new();
    base.successors(&init_v, &mut |t, act| {
        want.push((act, t.vals.to_vec()));
        true
    })
    .unwrap();
    assert_eq!(want.len(), 2500 + 2000 + 3 + 2, "expected exact multiplicity including 2x duplicates in A1");

    for paranoid in [false, true] {
        for (name, settings) in backends(paranoid) {
            if name == "ir" {
                continue;
            }
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            let mut init_e = None;
            model.init_states(&mut |st| init_e = Some(st)).unwrap();
            let init_e = init_e.unwrap();

            // 1) Full stream: ordered action tags + exact duplicate multiplicity across budget boundary.
            let mut got: Vec<(u32, Vec<Value>)> = Vec::new();
            model
                .successors(&init_e, &mut |t, act| {
                    got.push((act, model.values(&t).to_vec()));
                    true
                })
                .unwrap();
            assert!(model.fused_next_ran(), "{name} paranoid={paranoid}: must invoke tlx_next_all");
            assert!(model.fused_budget_paused(), "{name} paranoid={paranoid}: must pause on live word budget at action boundary");
            assert_eq!(got.len(), want.len(), "{name} paranoid={paranoid}: total multiplicity mismatch");
            assert_eq!(got, want, "{name} paranoid={paranoid}: ordered (action, state) stream mismatch");

            // 2) Early-stopping consumer before, at, and after the action boundary (k = 2, idx = 4500).
            for stop_after in [1usize, 10, 2500, 4500, 4501, 4504] {
                let mut prefix: Vec<(u32, Vec<Value>)> = Vec::new();
                model
                    .successors(&init_e, &mut |t, act| {
                        prefix.push((act, model.values(&t).to_vec()));
                        prefix.len() < stop_after
                    })
                    .unwrap();
                assert_eq!(
                    prefix,
                    &want[..stop_after],
                    "{name} paranoid={paranoid}: early stop after {stop_after} must deliver exact prefix"
                );
            }
        }
    }
}

#[test]
fn fused_single_worker_early_violation_bounds_large_second_action() {
    // Regression: A0 emits 1 violating state (below budget); A1 enumerates
    // 1..1024 x 1..1024 = 1,048,576 states carrying a >= 16-word payload.
    // Fused expansion must pause partway through A1 once the live word budget
    // is reached, discard A1's partial batch, emit `SuccessorEvent::Flush` so
    // `PipeRing` checks A0's violating state BEFORE deciding whether to replay
    // A1, and halt without replaying A1 — preserving exact `-workers 1` counts
    // and strictly bounding speculative A1 emissions.
    let src = r#"---- MODULE FusedEarlyViolBigA1 ----
EXTENDS Integers, Sequences
VARIABLES s, x, y
Init == s = <<1, 2>> /\ x = 0 /\ y = 0
A0 == x = 0 /\ s' = s /\ x' = 1 /\ y' = 0
A1 == x = 0 /\ s' = s /\ x' \in 1..1024 /\ y' \in 1..1024
Next == A0 \/ A1
Inv == x /= 1
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![
        Shape::Seq { elem: Box::new(Shape::Int { lo: 0, hi: 10_000_000_000 }), max_len: 16 },
        Shape::Int { lo: 0, hi: 1024 },
        Shape::Int { lo: 0, hi: 1024 },
    ];
    let base = Arc::new(load(src, cfg));
    assert!(base.can_pipeline_successors());
    let layout = Arc::new(Layout::new(shapes));
    assert!(layout.words >= 16, "expected >= 16-word payload, got {}", layout.words);

    let opts = Options { check_deadlock: false, ..Default::default() };
    assert_eq!(opts.workers, 1);
    let interp = explore(&*base, &opts);
    assert_eq!(interp.outcome, Outcome::InvariantViolated("Inv".into()));
    assert_eq!(interp.stats.generated, 2, "1 init + 1 violating A0 state");
    assert_eq!(interp.stats.distinct, 2);

    // Small-budget (64 words => <= 4 states) and default-budget (65,536 words) checks.
    for budget in [64usize, tlx_native::native::DEFAULT_FUSED_WORD_BUDGET] {
        let max_spec_a1 = (budget.div_ceil(layout.words)) as u64;
        for paranoid in [false, true] {
            for (name, settings) in backends(paranoid) {
                if name == "ir" {
                    continue;
                }
                // (1) Single expansion with an immediate early-stopping consumer:
                //     bounded to at most `max_spec_a1` speculative A1 emits.
                let direct = EncModel::new(base.clone(), layout.clone(), vec![], &settings).with_fused_word_budget(budget);
                let mut init_e = None;
                direct.init_states(&mut |st| init_e = Some(st)).unwrap();
                let mut delivered = 0usize;
                direct
                    .successors(&init_e.unwrap(), &mut |_, act| {
                        assert_eq!(act, 0);
                        delivered += 1;
                        false
                    })
                    .unwrap();
                assert_eq!(delivered, 1);
                assert!(
                    direct.fused_discarded_emits() > 0 && direct.fused_discarded_emits() <= max_spec_a1,
                    "{name} budget={budget} paranoid={paranoid}: single expansion expected 1..={max_spec_a1} speculative A1 emits, got {}",
                    direct.fused_discarded_emits()
                );

                // (2) Full single-worker `explore` (1 search expansion + 1 trace-label
                //     replay on Init, so at most `2 * max_spec_a1` total speculative A1 emits).
                let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings).with_fused_word_budget(budget);
                let got = explore(&model, &opts);
                assert_eq!(got.outcome, Outcome::InvariantViolated("Inv".into()), "{name} budget={budget} paranoid={paranoid}");
                assert_eq!(
                    got.stats.generated, interp.stats.generated,
                    "{name} budget={budget} paranoid={paranoid}: exact 1-worker generated count"
                );
                assert_eq!(
                    got.stats.distinct, interp.stats.distinct,
                    "{name} budget={budget} paranoid={paranoid}: exact 1-worker distinct count"
                );
                assert!(model.fused_next_ran(), "{name} budget={budget} paranoid={paranoid}: must run tlx_next_all");
                assert!(model.fused_budget_paused(), "{name} budget={budget} paranoid={paranoid}: must pause partway through A1");
                assert!(
                    model.fused_discarded_emits() > 0 && model.fused_discarded_emits() <= 2 * max_spec_a1,
                    "{name} budget={budget} paranoid={paranoid}: expected 1..={} bounded speculative A1 emits, got {}",
                    2 * max_spec_a1,
                    model.fused_discarded_emits()
                );
            }
        }
    }
}

#[test]
fn interp_single_worker_drains_before_entering_second_action() {
    // Production `InterpModel` with pipelining enabled (`can_pipeline_successors() == true`):
    // A0 emits one violating successor; A1 is incomplete (leaves `x'` unassigned),
    // which increments `InterpModel::extra_generated()` iff A1 is entered.
    // Single-worker search must drain A0 at the action boundary and report the
    // violation without ever entering A1 (`extra_generated() == 0`).
    let src = r#"---- MODULE InterpSingleWorkerDrain ----
EXTENDS Integers
VARIABLES x
Init == x = 0
A0 == x = 0 /\ x' = 1
A1 == x = 0 /\ TRUE
Next == A0 \/ A1
Inv == x /= 1
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let interp = load(src, cfg);
    assert!(interp.can_pipeline_successors(), "effect-free spec must enable pipelining");
    let opts = Options { check_deadlock: false, ..Default::default() };
    assert_eq!(opts.workers, 1);

    let r = explore(&interp, &opts);
    assert_eq!(r.outcome, Outcome::InvariantViolated("Inv".into()));
    assert_eq!(r.stats.generated, 2);
    assert_eq!(r.stats.distinct, 2);
    assert_eq!(interp.extra_generated(), 0, "single-worker interpreted search must drain A0's violation before entering A1");

    // Control: when `drain_actions = false` (no flush at action boundary), A1 IS
    // entered and increments `extra_generated()` on its incomplete successor.
    let mut init_s = None;
    interp.init_states(&mut |st| init_s = Some(st)).unwrap();
    let res = interp.successors_pipelined(&init_s.unwrap(), false, &mut |_| true);
    assert!(res.is_err(), "control: entering A1 must hit incomplete-state error");
    assert_eq!(interp.extra_generated(), 1, "control: entering A1 must increment extra_generated");
}

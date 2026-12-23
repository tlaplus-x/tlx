//! Integration tests for parameterized action templates (`ActionFn::params` +
//! `ActionDispatch`) across closure, Cranelift JIT, generated C, and paranoid
//! cross-checking.

use std::sync::Arc;

use tlx_compile::enc::EncModel;
use tlx_layout::{Layout, Shape};
use tlx_runtime::{explore, Model, Options, Outcome};
use tlx_testkit::module;
use tlx_value::Value;

use crate::support::backends;

fn check_template_spec(
    name: &str,
    body: &str,
    cfg: &str,
    shapes: Vec<Shape>,
    expected_logical: usize,
    expected_templates: usize,
    paranoid: bool,
) {
    let src = module(name, body);
    let base = Arc::new(tlx_testkit::spec::load(&src, cfg));
    assert_eq!(base.actions().len(), expected_logical, "{name}: logical action count");
    let layout = Arc::new(Layout::new(shapes));
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };
    let interp = explore(&*base, &opts);
    assert_eq!(interp.outcome, Outcome::Ok, "{name}: interp outcome");

    for (label, settings) in backends(paranoid) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        assert_eq!(model.action_template_count(), expected_templates, "{name} ({label}): expected {expected_templates} compiled templates");
        let got = explore(&model, &opts);
        assert_eq!(got.outcome, Outcome::Ok, "{name} ({label}): outcome mismatch");
        assert_eq!(got.stats.distinct, interp.stats.distinct, "{name} ({label}): distinct mismatch");
        assert_eq!(got.stats.generated, interp.stats.generated, "{name} ({label}): generated mismatch");
    }
}

/// Asserts that `\E p \in 1..40000 : x < 2 /\ y' = p /\ x' = x + 1` lowers to
/// `K == 1` compiled template while exposing `40,000` logical actions with
/// exact `ActionId` attribution (`0..39,999`) across closure, JIT, and C.
pub(crate) fn assert_40000_single_template_exact_action_ids() {
    let src = module(
        "ActionTpl40k",
        "EXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == \\E p \\in 1..40000 : x < 2 /\\ y' = p /\\ x' = x + 1\n",
    );
    let base = Arc::new(tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n"));
    assert_eq!(base.actions().len(), 40_000);
    let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 40_000 }]));
    for (label, settings) in backends(false) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        assert_eq!(model.action_template_count(), 1, "{label}: expected K == 1 template for 40,000 actions");
        let mut init = Vec::new();
        model.init_states(&mut |s| init.push(s)).unwrap();
        let mut got = Vec::with_capacity(40_000);
        model
            .successors(&init[0], &mut |t, act| {
                got.push((act, model.values(&t)[1].clone()));
                true
            })
            .unwrap();
        assert_eq!(got.len(), 40_000, "{label}: successor count");
        assert!(
            got.iter().enumerate().all(|(i, (act, y))| *act == i as u32 && *y == Value::Int((i + 1) as i64)),
            "{label}: ActionId/value mismatch"
        );
    }
}

/// Disjunctive `\E p \in 1..50 : (A1(p) \/ A2(p))` interleaves logical action
/// templates (`0, 1, 0, 1, ...`) across `100` logical actions while compiling
/// only `K == 2` templates, preserving exact `ActionId` attribution (`0..99`).
#[test]
fn disjunctive_interleaved_action_templates_parity() {
    let body = r#"
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A1(p) == x = 0 /\ x' = 1 /\ y' = p
A2(p) == x = 0 /\ x' = 2 /\ y' = p + 100
Next == \E p \in 1..50 : A1(p) \/ A2(p)
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    let shapes = vec![Shape::Int { lo: 0, hi: 2 }, Shape::Int { lo: 0, hi: 200 }];
    check_template_spec("DisjTpl", body, cfg, shapes.clone(), 100, 2, true);

    // Verify exact per-action `ActionId` attribution on both fused and per-action paths.
    let src = module("DisjTplIds", body);
    let base = Arc::new(tlx_testkit::spec::load(&src, cfg));
    let layout = Arc::new(Layout::new(shapes));
    for (label, settings) in backends(false) {
        let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
        assert_eq!(model.action_template_count(), 2, "{label}: K == 2");
        let mut init = Vec::new();
        model.init_states(&mut |s| init.push(s)).unwrap();
        let mut fused = Vec::new();
        model
            .successors(&init[0], &mut |t, act| {
                let vs = model.values(&t);
                fused.push((act, vs[0].clone(), vs[1].clone()));
                true
            })
            .unwrap();
        let mut per_action = Vec::new();
        for a in 0..100u32 {
            model
                .action_successors(&init[0], a, &mut |t, act| {
                    let vs = model.values(&t);
                    per_action.push((act, vs[0].clone(), vs[1].clone()));
                    true
                })
                .unwrap();
        }
        assert_eq!(fused, per_action, "{label}: fused vs per-action ActionIds");
        assert_eq!(fused.len(), 100, "{label}: successor count");
        for p in 1..=50i64 {
            let i1 = ((p - 1) * 2) as usize;
            let i2 = i1 + 1;
            assert_eq!(fused[i1], (i1 as u32, Value::Int(1), Value::Int(p)), "{label}: A1({p})");
            assert_eq!(fused[i2], (i2 as u32, Value::Int(2), Value::Int(p + 100)), "{label}: A2({p})");
        }
    }
}

/// Mixed-mode host region inside a parameterized template (`Len(ToString(p))`)
/// compiles as `K == 1` template and agrees across closure, JIT, C, and paranoid.
#[test]
fn mixed_mode_host_region_inside_action_template_parity() {
    let body = r#"
EXTENDS Integers, Sequences, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \E p \in 1..30 : x < 1 /\ y' = Len(ToString(p)) + p /\ x' = x + 1
"#;
    check_template_spec(
        "MixedTpl",
        body,
        "INIT Init\nNEXT Next\n",
        vec![Shape::Int { lo: 0, hi: 1 }, Shape::Int { lo: 0, hi: 100 }],
        30,
        1,
        true,
    );
}

/// Multi-binder, atom (string/model-value), and multi-word composite record
/// parameters all compile into `K == 1` template and agree across all backends.
#[test]
fn multi_binder_atom_and_composite_record_templates_parity() {
    // 1. Multi-binder with Int + String atoms.
    let body_atom = r#"
EXTENDS Integers
VARIABLES x, tag, y
Init == x = 0 /\ tag = "none" /\ y = 0
Next == \E i \in 1..8, s \in {"p1", "p2", "p3"} : x = 0 /\ x' = 1 /\ tag' = s /\ y' = i
"#;
    let mut atoms = vec![Value::str("none"), Value::str("p1"), Value::str("p2"), Value::str("p3")];
    atoms.sort();
    let atom_shape = Shape::Atom(atoms.into());
    check_template_spec(
        "AtomTpl",
        body_atom,
        "INIT Init\nNEXT Next\n",
        vec![Shape::Int { lo: 0, hi: 1 }, atom_shape, Shape::Int { lo: 0, hi: 8 }],
        24,
        1,
        true,
    );

    // 2. Multi-word composite record parameter.
    let body_rec = r#"
EXTENDS Integers
VARIABLES x, y, b
Items == {[k |-> i, flag |-> (i % 2 = 0)] : i \in 1..12}
Init == x = 0 /\ y = 0 /\ b = FALSE
Next == \E r \in Items : x = 0 /\ x' = 1 /\ y' = r.k /\ b' = r.flag
"#;
    check_template_spec(
        "RecTpl",
        body_rec,
        "INIT Init\nNEXT Next\n",
        vec![Shape::Int { lo: 0, hi: 1 }, Shape::Int { lo: 0, hi: 12 }, Shape::Bool],
        12,
        1,
        true,
    );

    // 3. Nested 3-binder family (`0..3 ^ 3 = 64` logical actions -> 1 template).
    let body_3d = r#"
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \E a \in 0..3, b \in 0..3, c \in 0..3 : x = 0 /\ x' = 1 /\ y' = a * 16 + b * 4 + c
"#;
    check_template_spec(
        "ThreeBinderTpl",
        body_3d,
        "INIT Init\nNEXT Next\n",
        vec![Shape::Int { lo: 0, hi: 1 }, Shape::Int { lo: 0, hi: 64 }],
        64,
        1,
        true,
    );
}

/// Non-inert values (infinite `LazyFcn`, nested lazy values inside tuples/sets,
/// and large distinct lazy-function families) must never be forced by
/// `Value::exact_eq` during template grouping/preparation and must agree with
/// the interpreter across all backends.
#[test]
fn lazy_function_and_nested_lazy_values_never_panic() {
    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };

    let cases: &[(&str, &str, usize, usize)] = &[
        (
            "LazyFcnDirect",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nStep(f) == x = 0 /\\ x' = f[0]\nNext == \\E i \\in 1..6 : Step([n \\in Nat |-> i + n])\n",
            6,
            7,
        ),
        (
            "LazyFcnNestedTuple",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nStep(t) == x = 0 /\\ x' = t[1][0]\nNext == \\E i \\in 1..6 : Step(<<[n \\in Nat |-> i + n]>>)\n",
            6,
            7,
        ),
        (
            "LazySetInTuple",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nStep(t) == x = 0 /\\ (t[2] \\in t[1]) /\\ x' = t[2]\nNext == \\E i \\in 1..6 : Step(<<Nat, i>>)\n",
            6,
            7,
        ),
        (
            "LazyFcnLargeFamily",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nStep(f) == x = 0 /\\ x' = f[0]\nNext == \\E i \\in 1..400 : Step([n \\in Nat |-> i + n])\n",
            400,
            401,
        ),
    ];

    for &(name, body, expected_actions, expected_distinct) in cases {
        let src = module(name, body);
        let base = Arc::new(tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n"));
        assert_eq!(base.actions().len(), expected_actions, "{name}: action count");
        let interp = explore(&*base, &opts);
        assert_eq!(interp.outcome, Outcome::Ok, "{name}: interp outcome");
        assert_eq!(interp.stats.distinct, expected_distinct as u64, "{name}: interp distinct");

        let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: expected_actions as i64 }]));
        for (label, settings) in backends(expected_actions <= 16) {
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            let got = explore(&model, &opts);
            assert_eq!(got.outcome, Outcome::Ok, "{name} ({label}): outcome");
            assert_eq!(got.stats.distinct, interp.stats.distinct, "{name} ({label}): distinct");
        }
    }
}

/// Wide compact intervals (`i..(i+4095)` across 40,000 actions, both top-level
/// and nested in a tuple) must reject oversized parameter shapes directly from
/// interval bounds in bounded time/memory without expanding `40,000 * 4096`
/// elements; compact encodable intervals still compile into `K == 1` template.
#[test]
fn wide_interval_40000_bounded_preparation_and_compact_interval_template() {
    use std::time::{Duration, Instant};

    let opts = Options { workers: 1, check_deadlock: false, ..Default::default() };

    // 1. 40,000 wide intervals `i..(i+4095)` (top-level and nested in tuple):
    //    must prepare in < 2s without expanding interval elements into RAM.
    for &(name, body) in &[
        (
            "WideInterval40k",
            "EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\nStep(s) == x = 0 /\\ x' = Cardinality(s)\nNext == \\E i \\in 1..40000 : Step(i..(i+4095))\n",
        ),
        (
            "WideIntervalTuple40k",
            "EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 0\nStep(t) == x = 0 /\\ x' = Cardinality(t[1])\nNext == \\E i \\in 1..40000 : Step(<<i..(i+4095)>>)\n",
        ),
    ] {
        let src = module(name, body);
        let base = Arc::new(tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n"));
        assert_eq!(base.actions().len(), 40_000, "{name}: action count");
        let layout = Arc::new(Layout::new(vec![Shape::Int { lo: 0, hi: 5000 }]));
        let settings = tlx_compile::settings::Settings::from_lookup(|k| (k == "TLX_NO_NATIVE").then(|| "1".into())).unwrap();
        let t0 = Instant::now();
        let model = EncModel::new(base.clone(), layout, vec![], &settings);
        let prep = t0.elapsed();
        assert!(prep < Duration::from_secs(2), "{name}: EncModel::new took {:.2}s (expected < 2s)", prep.as_secs_f64());
        assert_eq!(model.action_template_count(), 0, "{name}: oversized interval family must fall back cleanly");
        let got = explore(&model, &opts);
        assert_eq!(got.outcome, Outcome::Ok, "{name}: outcome");
        assert_eq!(got.stats.distinct, 2, "{name}: distinct states");
    }

    // 2. Compact encodable intervals `i..(i+3)` compile into `K == 1` template
    //    and agree across closure, JIT, C, and paranoid.
    let compact_body = r#"
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Step(s) == x = 0 /\ x' = Cardinality(s) + (CHOOSE v \in s : \A u \in s : v <= u)
Next == \E i \in 1..20 : Step(i..(i+3))
"#;
    check_template_spec("CompactIntervalTpl", compact_body, "INIT Init\nNEXT Next\n", vec![Shape::Int { lo: 0, hi: 30 }], 20, 1, true);
}

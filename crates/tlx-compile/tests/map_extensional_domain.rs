//! Regression and differential tests for:
//! 1. Extensional `Shape::Map` domain lowering (`DOMAIN m` in `SetExt` /
//!    `ActionIter` on dense 1-word, dense multi-word, and sorted maps) and
//!    extensional `a..b` lowering in `f \in [a..b -> R]` and `DOMAIN f = a..b`
//!    with 0 boxed nodes, 0 interpreter nodes, and 0 host regions.
//! 2. Negative, boundary, and error-order parity (out-of-universe empty
//!    intervals `10..-1`, out-of-universe non-empty intervals `0..100`,
//!    non-set codomains `[0..100 -> 7]` vs `[0..n -> 7]` vs fallible range,
//!    and `SetMode::Exact` witness preservation for `DOMAIN <<1, 2>>` and
//!    `ToString(DOMAIN m)`).
//! 3. Pre-run multi-depth settlement when `Init` produces >2,000 initial
//!    states and transitions advance across 20+ depths without layout restarts
//!    or false `TLX_PRERUN_REUSE`.

use std::collections::BTreeSet;
use std::sync::Arc;
use std::time::Duration;

use crate::support::{assert_all_tiers_agree, assert_explore_all_backends_and_paranoid};
use tlx_compile::enc::{self, hints, prerun_shapes, EncModel, Prerun, PrerunBudget};
use tlx_compile::settings::Settings;
use tlx_layout::layout::MapRepr;
use tlx_layout::{FcnWitness, Layout, Shape};
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::{expr_kinds, Harness};
use tlx_testkit::{module, spec};
use tlx_value::Value;

fn inv_kinds(h: &Harness, name: &str) -> BTreeSet<&'static str> {
    let mut kinds = BTreeSet::new();
    for p in &h.invariants {
        if &*p.name == name {
            expr_kinds(&p.body, &mut kinds);
        }
    }
    kinds
}

fn assert_zero_host_regions(h: &Harness, inv_names: &[&str]) {
    assert!(
        h.not_native().is_empty(),
        "expected all actions and invariants native, got: {:?}\nlayout: {:?}\n{}",
        h.not_native(),
        h.layout,
        inv_names.iter().map(|n| h.dump(n)).collect::<Vec<_>>().join("\n")
    );
    for name in inv_names {
        let k = inv_kinds(h, name);
        assert!(
            !k.contains("ValOp") && !k.contains("Interp"),
            "invariant {name} still has boxed/interpreter nodes {k:?}:\n{}",
            h.dump(name)
        );
    }
}

/// 1-word dense `Shape::Map` (0-based, 1-based, negative-centered, and helper
/// operator domain definitions): `[a..b -> R]`, `Cardinality(DOMAIN m)`,
/// `k \in DOMAIN m`, `\A i \in DOMAIN m`, `DOMAIN m = a..b`, and `a..b = DOMAIN m`
/// all compile with 0 boxed nodes, 0 interpreter nodes, and 0 host regions.
#[test]
fn dense_map_extensional_domains_zero_regions_and_syntactic_perturbations() {
    let src = module(
        "DenseMapExtDomain",
        r#"EXTENDS Integers, FiniteSets
VARIABLES n, f0, f1, fneg, k

DomHelper(m) == 0..(2 * m)

Init ==
  /\ n \in 1..3
  /\ f0 = [i \in 0..(2 * n) |-> i - 1]
  /\ f1 = [i \in 1..n |-> i]
  /\ fneg = [i \in (-n)..n |-> i]
  /\ k = 0

Next ==
  /\ k < 2 * n
  /\ \E idx \in DOMAIN f0 :
       /\ idx = k + 1
       /\ k' = idx
       /\ f0' = [f0 EXCEPT ![k'] = k' - 1]
  /\ UNCHANGED <<n, f1, fneg>>

InvFnSet ==
  /\ f0 \in [0..(2 * n) -> (-1)..(2 * n)]
  /\ f0 \in [DomHelper(n) -> (-1)..(2 * n)]
  /\ f0 \in [LET hi == 2 * n IN 0..hi -> (-1)..(2 * n)]
  /\ f0 \in [IF k >= 0 THEN 0..(2 * n) ELSE 0..n -> (-1)..(2 * n)]
  /\ f1 \in [1..n -> 0..5]
  /\ fneg \in [(-n)..n -> (-5)..5]

InvDomainOps ==
  /\ Cardinality(DOMAIN f0) = 2 * n + 1
  /\ Cardinality(DOMAIN f1) = n
  /\ Cardinality(DOMAIN fneg) = 2 * n + 1
  /\ k \in DOMAIN f0
  /\ (2 * n + 1) \notin DOMAIN f0
  /\ (-n) \in DOMAIN fneg
  /\ \A i \in DOMAIN f0 : f0[i] >= -1
  /\ \A i \in DOMAIN f1 : f1[i] >= 1
  /\ \A i \in DOMAIN fneg : fneg[i] = i

InvDomainEq ==
  /\ DOMAIN f0 = 0..(2 * n)
  /\ (0..(2 * n)) = DOMAIN f0
  /\ DOMAIN f1 = 1..n
  /\ DOMAIN fneg = (-n)..n
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT InvFnSet\nINVARIANT InvDomainOps\nINVARIANT InvDomainEq\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![
        Shape::Int { lo: 0, hi: 6 },
        Shape::Map {
            key: Box::new(Shape::Int { lo: 0, hi: 12 }),
            range: Box::new(Shape::Int { lo: -2, hi: 12 }),
            max_card: 13,
            witness: FcnWitness::Interval,
        },
        Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 6 }),
            range: Box::new(Shape::Int { lo: 0, hi: 6 }),
            max_card: 6,
            witness: FcnWitness::Interval,
        },
        Shape::Map {
            key: Box::new(Shape::Int { lo: -6, hi: 6 }),
            range: Box::new(Shape::Int { lo: -6, hi: 6 }),
            max_card: 13,
            witness: FcnWitness::Interval,
        },
        Shape::Int { lo: 0, hi: 12 },
    ];
    for i in [1, 2, 3] {
        assert!(matches!(MapRepr::of(&shapes[i]), Some(MapRepr::Dense(_))));
    }
    let layout = Arc::new(Layout::new(shapes.clone()));
    let h = Harness::with_shapes(&src, cfg, shapes);
    assert_zero_host_regions(&h, &["InvFnSet", "InvDomainOps", "InvDomainEq"]);
    assert!(inv_kinds(&h, "InvDomainOps").contains("BitCard"), "Cardinality(DOMAIN f) should use BitCard");
    assert_all_tiers_agree(&h, "dense 1-word map extensional domains", 100, false);
    let rep = assert_explore_all_backends_and_paranoid(&src, cfg, &layout, "dense 1-word map extensional domains");
    assert_eq!(rep.outcome, Outcome::Ok);
    assert!(rep.stats.distinct >= 15);
}

/// Multi-word dense `Shape::Map` (`> 64` keys -> 2-word presence bitset) compiles
/// dynamic `[0..k -> R]`, `Cardinality(DOMAIN m)`, `i \in DOMAIN m`,
/// `\A i \in DOMAIN m`, and `DOMAIN m = 0..k` with 0 boxed/interp/host regions.
#[test]
fn multiword_dense_map_extensional_domains_zero_regions() {
    let src = module(
        "MultiwordMapExtDomain",
        r#"EXTENDS Integers, FiniteSets
VARIABLES hi, m

Init ==
  /\ hi \in {2, 68}
  /\ m = [i \in 0..hi |-> i % 5]

Next ==
  /\ hi = 2
  /\ hi' = 68
  /\ m' = [i \in 0..68 |-> i % 5]

Inv ==
  /\ m \in [0..hi -> 0..4]
  /\ Cardinality(DOMAIN m) = hi + 1
  /\ hi \in DOMAIN m
  /\ (hi + 1) \notin DOMAIN m
  /\ \A i \in DOMAIN m : m[i] >= 0 /\ m[i] <= 4
  /\ DOMAIN m = 0..hi
  /\ (0..hi) = DOMAIN m
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let map_shape = Shape::Map {
        key: Box::new(Shape::Int { lo: 0, hi: 79 }),
        range: Box::new(Shape::Int { lo: 0, hi: 7 }),
        max_card: 80,
        witness: FcnWitness::Interval,
    };
    match MapRepr::of(&map_shape) {
        Some(MapRepr::Dense(d)) => assert_eq!(d.bitset_words, 2, "expected 2-word bitset"),
        other => panic!("expected 2-word dense map, got {other:?}"),
    }
    let shapes = vec![Shape::Int { lo: 0, hi: 80 }, map_shape];
    let layout = Arc::new(Layout::new(shapes.clone()));
    let h = Harness::with_shapes(&src, cfg, shapes);
    assert_zero_host_regions(&h, &["Inv"]);
    assert!(inv_kinds(&h, "Inv").contains("BitCard"), "multi-word Cardinality(DOMAIN m) should use BitCard");
    assert_all_tiers_agree(&h, "multi-word dense map extensional domains", 20, false);
    let rep = assert_explore_all_backends_and_paranoid(&src, cfg, &layout, "multi-word dense map extensional domains");
    assert_eq!(rep.outcome, Outcome::Ok);
    assert_eq!(rep.stats.distinct, 2);
}

/// Sorted `Shape::Map` (both non-bitset key universe `0..10000` and bitset-key
/// universe forced to `MapRepr::Sorted` by a wide range): dynamic interval
/// `[a..b -> R]`, `Cardinality(DOMAIN m)`, `k \in DOMAIN m`, `\A k \in DOMAIN m`,
/// and `DOMAIN m = a..b` all compile with 0 boxed nodes and 0 host regions.
#[test]
fn sorted_map_extensional_domains_zero_regions() {
    let src = module(
        "SortedMapExtDomain",
        r#"EXTENDS Integers, FiniteSets
VARIABLES lo, hi, m

Init ==
  /\ lo = 5000
  /\ hi \in 5000..5003
  /\ m = [i \in lo..hi |-> i - 5000]

Next ==
  /\ hi < 5003
  /\ hi' = hi + 1
  /\ lo' = lo
  /\ m' = [i \in lo'..hi' |-> i - 5000]

Inv ==
  /\ m \in [lo..hi -> 0..10]
  /\ Cardinality(DOMAIN m) = hi - lo + 1
  /\ lo \in DOMAIN m
  /\ (hi + 1) \notin DOMAIN m
  /\ \A k \in DOMAIN m : m[k] >= 0 /\ m[k] <= 3
  /\ DOMAIN m = lo..hi
  /\ (lo..hi) = DOMAIN m
  /\ ~(m \in [lo..(hi + 20) -> 0..10])
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let sorted_shape = Shape::Map {
        key: Box::new(Shape::Int { lo: 0, hi: 10_000 }),
        range: Box::new(Shape::Int { lo: 0, hi: 10 }),
        max_card: 8,
        witness: FcnWitness::Interval,
    };
    assert!(matches!(MapRepr::of(&sorted_shape), Some(MapRepr::Sorted(_))));
    let shapes = vec![Shape::Int { lo: 0, hi: 10_000 }, Shape::Int { lo: 0, hi: 10_000 }, sorted_shape];
    let layout = Arc::new(Layout::new(shapes.clone()));
    let h = Harness::with_shapes(&src, cfg, shapes);
    assert_zero_host_regions(&h, &["Inv"]);
    assert_all_tiers_agree(&h, "sorted map extensional domains", 50, false);
    let rep = assert_explore_all_backends_and_paranoid(&src, cfg, &layout, "sorted map extensional domains");
    assert_eq!(rep.outcome, Outcome::Ok);
    assert_eq!(rep.stats.distinct, 4);

    // Sorted map whose key has a bitset universe (`0..2000`), forced into
    // `MapRepr::Sorted` because its 4-word tuple range exceeds `MAX_MAP_WORDS`.
    let src_wide = module(
        "SortedBitsetKeyMap",
        r#"EXTENDS Integers, FiniteSets
VARIABLES n, m

Init ==
  /\ n \in 1..3
  /\ m = [i \in 0..n |-> <<i, i + 1, i + 2, i + 3>>]

Next == UNCHANGED <<n, m>>

Inv ==
  /\ m \in [0..n -> (0..10) \X (0..10) \X (0..10) \X (0..10)]
  /\ Cardinality(DOMAIN m) = n + 1
  /\ n \in DOMAIN m
  /\ \A i \in DOMAIN m : m[i][1] = i
  /\ DOMAIN m = 0..n
"#,
    );
    let wide_range = Shape::Tuple(vec![Shape::Int { lo: 0, hi: 1_000_000_000 }; 4].into());
    let sorted_bitset_key = Shape::Map {
        key: Box::new(Shape::Int { lo: 0, hi: 2_500 }),
        range: Box::new(wide_range),
        max_card: 6,
        witness: FcnWitness::Interval,
    };
    assert!(matches!(MapRepr::of(&sorted_bitset_key), Some(MapRepr::Sorted(_))));
    let shapes_wide = vec![Shape::Int { lo: 0, hi: 10 }, sorted_bitset_key];
    let layout_wide = Arc::new(Layout::new(shapes_wide.clone()));
    let h_wide = Harness::with_shapes(&src_wide, cfg, shapes_wide);
    assert_zero_host_regions(&h_wide, &["Inv"]);
    assert_all_tiers_agree(&h_wide, "sorted map with bitset-universe key", 20, false);
    let rep_wide = assert_explore_all_backends_and_paranoid(&src_wide, cfg, &layout_wide, "sorted map with bitset-universe key");
    assert_eq!(rep_wide.outcome, Outcome::Ok);
    assert_eq!(rep_wide.stats.distinct, 3);
}

/// Negative, boundary, and witness-preservation tests:
/// - Out-of-universe empty interval (`10..-1` and dynamic `hi..lo` with `hi > lo`)
/// - Out-of-universe non-empty interval (`0..100` and dynamic `0..big`)
/// - Non-set codomain (`[0..100 -> 7]` -> FALSE vs `[0..n -> 7]` -> error vs
///   `[0..100 -> (1 \div 0)]` -> error)
/// - `SetMode::Exact` witness preservation (`ToString(DOMAIN <<1, 2>>)` and
///   `ToString(DOMAIN m)` on `Interval`-witness `Shape::Map`).
#[test]
fn map_domain_boundaries_errors_and_exact_witness_preservation() {
    let boundary_src = module(
        "MapDomainBoundary",
        r#"EXTENDS Integers, FiniteSets, TLC
VARIABLES n, big, emptyLo, emptyHi, m, seq

Init ==
  /\ n \in 0..2
  /\ big = 100
  /\ emptyLo = 10
  /\ emptyHi = -1
  /\ m = [i \in 0..(n - 1) |-> i]
  /\ seq = <<1, 2>>

Next == UNCHANGED <<n, big, emptyLo, emptyHi, m, seq>>

InvEmptyAndOutOfUniverse ==
  \* Empty intervals outside `0..4` match empty map `m` (when n = 0) and reject non-empty `m`.
  /\ (m \in [10..(-1) -> 0..5]) = (n = 0)
  /\ (m \in [emptyLo..emptyHi -> 0..5]) = (n = 0)
  /\ (DOMAIN m = 10..(-1)) = (n = 0)
  /\ (DOMAIN m = emptyLo..emptyHi) = (n = 0)
  \* Out-of-universe non-empty intervals return FALSE (not error / layout miss).
  /\ ~(m \in [0..100 -> 0..5])
  /\ ~(m \in [0..big -> 0..5])
  /\ ~(DOMAIN m = 0..100)
  /\ ~(DOMAIN m = 0..big)

InvNonSetCodomain ==
  \* Non-set codomain with mismatched domain returns FALSE (matching TLC).
  /\ ~(m \in [0..100 -> 7])
  /\ ~(m \in [0..big -> 7])
  \* Empty map against non-set codomain with empty domain returns TRUE (loop runs 0 times).
  /\ (m \in [10..(-1) -> 7]) = (n = 0)

InvExactWitness ==
  /\ ToString(DOMAIN seq) = "1..2"
  /\ ToString(DOMAIN <<1, 2>>) = "1..2"
  /\ (n = 2 => ToString(DOMAIN m) = "0..1")
"#,
    );
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT InvEmptyAndOutOfUniverse\nINVARIANT InvNonSetCodomain\nINVARIANT InvExactWitness\nCHECK_DEADLOCK FALSE\n";
    let shapes = vec![
        Shape::Int { lo: 0, hi: 4 },
        Shape::Int { lo: 0, hi: 200 },
        Shape::Int { lo: -5, hi: 20 },
        Shape::Int { lo: -5, hi: 20 },
        Shape::Map {
            key: Box::new(Shape::Int { lo: 0, hi: 4 }),
            range: Box::new(Shape::Int { lo: 0, hi: 4 }),
            max_card: 5,
            witness: FcnWitness::Interval,
        },
        Shape::Tuple(vec![Shape::Int { lo: 1, hi: 2 }; 2].into()),
    ];
    let layout = Arc::new(Layout::new(shapes.clone()));
    let cfg_native = "INIT Init\nNEXT Next\nINVARIANT InvEmptyAndOutOfUniverse\nCHECK_DEADLOCK FALSE\n";
    let h_native = Harness::with_shapes(&boundary_src, cfg_native, shapes);
    assert_zero_host_regions(&h_native, &["InvEmptyAndOutOfUniverse"]);
    assert_all_tiers_agree(&h_native, "map domain empty/out-of-universe boundaries", 20, false);
    let rep = assert_explore_all_backends_and_paranoid(&boundary_src, cfg, &layout, "map domain boundaries and exact witness");
    assert_eq!(rep.outcome, Outcome::Ok);
    assert_eq!(rep.stats.distinct, 3);

    // Non-set codomain when domain matches non-empty map MUST raise a TLA+ error.
    let err_nonset_cod = module(
        "MapNonSetCodomainErr",
        r#"EXTENDS Integers
VARIABLES n, m
Init == n = 2 /\ m = [i \in 0..n |-> i]
Next == UNCHANGED <<n, m>>
Inv == m \in [0..n -> 7]
"#,
    );
    let cfg_inv = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let err_shapes = vec![
        Shape::Int { lo: 0, hi: 4 },
        Shape::Map {
            key: Box::new(Shape::Int { lo: 0, hi: 4 }),
            range: Box::new(Shape::Int { lo: 0, hi: 4 }),
            max_card: 5,
            witness: FcnWitness::Interval,
        },
    ];
    let err_layout = Arc::new(Layout::new(err_shapes.clone()));
    let h_err = Harness::with_shapes(&err_nonset_cod, cfg_inv, err_shapes.clone());
    assert_all_tiers_agree(&h_err, "non-set codomain error", 10, true);
    let rep_err = assert_explore_all_backends_and_paranoid(&err_nonset_cod, cfg_inv, &err_layout, "non-set codomain error");
    assert!(matches!(rep_err.outcome, Outcome::Error(_)), "expected error, got {:?}", rep_err.outcome);

    // Fallible codomain expression MUST still error even when domain mismatches `0..100`.
    let err_fallible_cod = module(
        "MapFallibleCodomainErr",
        r#"EXTENDS Integers
VARIABLES n, m
Init == n = 2 /\ m = [i \in 0..n |-> i]
Next == UNCHANGED <<n, m>>
Inv == m \in [0..100 -> {1 \div 0}]
"#,
    );
    let h_div = Harness::with_shapes(&err_fallible_cod, cfg_inv, err_shapes);
    assert_all_tiers_agree(&h_div, "fallible codomain error before domain short-circuit", 10, true);
    let rep_div = assert_explore_all_backends_and_paranoid(
        &err_fallible_cod,
        cfg_inv,
        &err_layout,
        "fallible codomain error before domain short-circuit",
    );
    assert!(matches!(rep_div.outcome, Outcome::Error(_)), "expected division error, got {:?}", rep_div.outcome);

    // 32-bit interval size overflow (`0..2147483647` has 2^31 > i32::MAX elements)
    // MUST still raise TLC's overflow error rather than silently returning FALSE.
    let err_iv_overflow = module(
        "MapIntervalOverflowErr",
        r#"EXTENDS Integers
VARIABLES hi, m
Init == hi = 2147483647 /\ m = [i \in 0..2 |-> i]
Next == UNCHANGED <<hi, m>>
Inv == ~(DOMAIN m = 0..hi)
"#,
    );
    let overflow_shapes = vec![
        Shape::Int { lo: 0, hi: 2_147_483_647 },
        Shape::Map {
            key: Box::new(Shape::Int { lo: 0, hi: 4 }),
            range: Box::new(Shape::Int { lo: 0, hi: 4 }),
            max_card: 5,
            witness: FcnWitness::Interval,
        },
    ];
    let overflow_layout = Arc::new(Layout::new(overflow_shapes.clone()));
    let h_ovf = Harness::with_shapes(&err_iv_overflow, cfg_inv, overflow_shapes);
    assert_all_tiers_agree(&h_ovf, "32-bit interval size overflow parity", 10, true);
    let rep_ovf =
        assert_explore_all_backends_and_paranoid(&err_iv_overflow, cfg_inv, &overflow_layout, "32-bit interval size overflow parity");
    assert!(matches!(rep_ovf.outcome, Outcome::Error(_)), "expected interval overflow error, got {:?}", rep_ovf.outcome);
}

/// Spec with large `Init` (> 2,000 initial states) and a step counter advancing
/// across 25 transitions settles its integer range during pre-run with 0 layout
/// restarts while never falsely triggering `TLX_PRERUN_REUSE` on a sampled
/// frontier, and small explicit `PrerunBudget::states` (< 1,000) never exceed
/// `budget.states`.
#[test]
fn large_init_prerun_settles_multidepth_without_restarts_or_false_reuse() {
    let src = module(
        "LargeInitMultiDepth",
        r#"EXTENDS Naturals
VARIABLES id, step

Init == id \in 1..2500 /\ step = 0
Next == step < 25 /\ step' = step + 1 /\ UNCHANGED id
Inv == id >= 1 /\ step <= 25
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let base = Arc::new(spec::load(&src, cfg));
    let h = hints(&base);
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let layout_fn = |p: Prerun| (p.shapes, Vec::new());

    // Test both a tight budget (4,000 states: Init hits init_cap = 2,000) and a
    // larger budget (10,000 states: Init has 2,500 states < init_cap = 5,000
    // but wide enough to starve depth-25 BFS without frontier striding).
    for budget_states in [4_000usize, 10_000usize] {
        let budget = PrerunBudget { states: budget_states, time: Duration::from_secs(10), walk_depth: 0, settle: 2_000, workers: 1 };
        let pre = prerun_shapes(&base, budget, &h, &[], &layout_fn, Some(&opts)).expect("effects ok").expect("prerun ok");
        assert!(pre.report.is_none(), "sampled large-Init pre-run must never trigger TLX_PRERUN_REUSE");
        assert!(pre.states <= budget_states, "pre-run exceeded budget: {} > {}", pre.states, budget_states);
        assert!(
            pre.shapes[0].contains(&Value::Int(2500)),
            "budget={budget_states}: id shape {:?} must cover full Init range 1..2500",
            pre.shapes[0]
        );
        assert!(
            pre.shapes[1].contains(&Value::Int(25)),
            "budget={budget_states}: step shape {:?} failed to settle across 25 transitions",
            pre.shapes[1]
        );

        // Full compiled search using the pre-run layout directly must complete
        // with Outcome::Ok (0 layout misses / 0 restarts) and exact state count.
        let settings = Settings::from_lookup(|k| match k {
            "TLX_NO_NATIVE" => Some("1".into()),
            _ => None,
        })
        .unwrap();
        let model = EncModel::new(base.clone(), Arc::new(Layout::new(pre.shapes)), vec![], &settings);
        let rep = explore(&model, &opts);
        assert_eq!(rep.outcome, Outcome::Ok, "budget={budget_states}: unexpected outcome {:?}", rep.outcome);
        assert_eq!(rep.stats.distinct, 2_500 * 26, "budget={budget_states}: distinct count mismatch");
        assert_eq!(rep.stats.depth, 26, "budget={budget_states}: depth mismatch");
    }

    // End-to-end driver check with `max_restarts = 0`: no layout miss/fallback
    // occurs, so every variable stays in a typed non-Dyn shape.
    let (enc_model, enc_rep) = enc::check(base.clone(), &opts, 0).expect("enc::check ok");
    assert_eq!(enc_rep.outcome, Outcome::Ok);
    assert_eq!(enc_rep.stats.distinct, 2_500 * 26);
    assert!(
        enc_model.layout.vars.iter().all(|s| !matches!(s, Shape::Dyn)),
        "expected 0 layout restarts (no Dyn fallback), got {:?}",
        enc_model.layout.vars
    );

    // Explicit small budget (< 1,000) must respect `budget.states` strictly.
    let small_budget = PrerunBudget { states: 50, time: Duration::from_secs(10), walk_depth: 0, settle: 0, workers: 1 };
    let pre_small = prerun_shapes(&base, small_budget, &h, &[], &layout_fn, Some(&opts)).expect("effects ok").expect("small prerun ok");
    assert_eq!(pre_small.states, 50, "explicit small budget must cap at exactly 50 states");
    assert!(pre_small.report.is_none());
}

/// Faithful pre-run (`search_makes_strings` via `ToString(step)`) with more
/// shape-stable initial states than `budget.settle` and room left in
/// `budget.states` must anchor settlement at the actual `Init` boundary
/// (`depth == 1` in `tlx-runtime`) and observe fresh successors (`depth >= 2`)
/// before reporting settlement, while preserving exact BFS order.
#[test]
fn faithful_prerun_wide_init_observes_successors_before_settling() {
    let src = module(
        "FaithfulWideInit",
        r#"EXTENDS Naturals, TLC
VARIABLES id, step

Init == id \in 1..600 /\ step = 0
Next == step = 0 /\ step' = 1 /\ UNCHANGED id
Inv == ToString(step) /= ""
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let base = Arc::new(spec::load(&src, cfg));
    let h = hints(&base);
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let layout_fn = |p: Prerun| (p.shapes, Vec::new());

    // 600 initial states exceed `settle = 200` (and 3x the initial shape misses),
    // leaving 400 states of transition budget within `states = 1000`.
    let budget = PrerunBudget { states: 1_000, time: Duration::from_secs(10), walk_depth: 0, settle: 200, workers: 1 };
    let pre = prerun_shapes(&base, budget, &h, &[], &layout_fn, Some(&opts)).expect("effects ok").expect("faithful prerun ok");
    assert!(pre.report.is_none(), "settled partial faithful pre-run must not trigger reuse");
    assert!(pre.settled, "expected faithful pre-run to settle after observing successors");
    assert!(pre.states > 600 && pre.states <= 1_000, "expected pre-run to expand past 600 Init states within budget, got {}", pre.states);
    assert!(
        pre.shapes[1].contains(&Value::Int(1)),
        "faithful pre-run settled before observing successor value step = 1: {:?}",
        pre.shapes[1]
    );

    // The settled layout covers both Init and successor states with 0 misses.
    let settings = Settings::from_lookup(|k| match k {
        "TLX_NO_NATIVE" => Some("1".into()),
        _ => None,
    })
    .unwrap();
    let model = EncModel::new(base, Arc::new(Layout::new(pre.shapes)), vec![], &settings);
    let rep = explore(&model, &opts);
    assert_eq!(rep.outcome, Outcome::Ok, "unexpected outcome: {:?}", rep.outcome);
    assert_eq!(rep.stats.distinct, 1_200);
    assert_eq!(rep.stats.depth, 2);
}

//! Regression tests for `-maxSetSize` enforcement in filtered
//! `FoldFunctionOnSet` and constant Cartesian product lowering. Kept in its
//! own test binary because `tlx_value::limits::set_max_set_size` mutates
//! process-wide state.

#[allow(dead_code, reason = "isolated test binary only uses support::backends")]
mod support;

use std::sync::Arc;

use tlx_compile::enc::{self, EncModel};
use tlx_runtime::{explore, Options, Outcome};
use tlx_testkit::diff::Harness;
use tlx_testkit::{module, spec};

#[test]
fn filtered_fold_function_on_set_enforces_max_set_size() {
    tlx_value::limits::set_max_set_size(10);

    // Selecting 20 elements under `-maxSetSize 10` must fail in both
    // interpreter and compiled execution (IR executor, C, and JIT).
    let over_limit = module(
        "FilteredFoldOverMaxSetSize",
        r#"EXTENDS Naturals, Functions
VARIABLES f, hi
Init == f = [i \in 1..20 |-> i] /\ hi = 20
Next == UNCHANGED <<f, hi>>
Inv == FoldFunctionOnSet(+, 0, f, {i \in 1..20 : i <= hi}) = 210
"#,
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let h = Harness::new(&over_limit, cfg);
    let report = h.run_reachable(5);
    report.assert_ok("filtered fold >maxSetSize");
    let (ir, native) = report.totals();
    assert_eq!(ir.wrong + native.wrong, 0, "{}", report.render());
    assert!(ir.both_fail > 0 && native.both_fail + native.unsupported > 0, "{}", report.render());

    let base = Arc::new(spec::load(&over_limit, cfg));
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let interp = explore(base.as_ref(), &opts);
    let (_, compiled) = enc::check(base, &opts, 4).expect("enc::check");
    assert!(
        matches!(&interp.outcome, Outcome::Error(e) if e.message.contains("too many elements")),
        "expected interpreter maxSetSize error, got {:?}",
        interp.outcome
    );
    assert!(
        matches!(&compiled.outcome, Outcome::Error(e) if e.message.contains("too many elements")),
        "expected compiled maxSetSize error, got {:?}",
        compiled.outcome
    );

    // Selecting 10 elements under `-maxSetSize 10` still succeeds identically.
    let within_limit = module(
        "FilteredFoldWithinMaxSetSize",
        r#"EXTENDS Naturals, Functions
VARIABLES f, hi
Init == f = [i \in 1..20 |-> i] /\ hi = 10
Next == UNCHANGED <<f, hi>>
Inv == FoldFunctionOnSet(+, 0, f, {i \in 1..20 : i <= hi}) = 55
"#,
    );
    let base_ok = Arc::new(spec::load(&within_limit, cfg));
    let interp_ok = explore(base_ok.as_ref(), &opts);
    let (_, compiled_ok) = enc::check(base_ok, &opts, 4).expect("enc::check");
    assert!(matches!(interp_ok.outcome, Outcome::Ok), "expected Ok, got {:?}", interp_ok.outcome);
    assert!(matches!(compiled_ok.outcome, Outcome::Ok), "expected Ok, got {:?}", compiled_ok.outcome);

    // Dynamic `B::DotDot` into `SetMode::SetExt` (`SetToBag(1..hi)` and
    // `f \in [1..hi -> 1..20]`) under `-maxSetSize 10` must match `InterpModel`:
    // `f \in [1..hi -> 1..20]` succeeds (intervals are lazy in equality), while
    // `SetToBag(1..hi)` enforces the set bound when `hi > 10` if materialized.
    let map_dom_spec = module(
        "MapExtDomMaxSetSize",
        r#"EXTENDS Naturals, FiniteSets
VARIABLES hi, f
Init == hi = 12 /\ f = [i \in 1..12 |-> i]
Next == UNCHANGED <<hi, f>>
Inv == f \in [1..hi -> 1..20] /\ DOMAIN f = 1..hi /\ Cardinality(DOMAIN f) = hi
"#,
    );
    let base_map = Arc::new(spec::load(&map_dom_spec, cfg));
    let interp_map = explore(base_map.as_ref(), &opts);
    let (_, compiled_map) = enc::check(base_map, &opts, 4).expect("enc::check");
    assert_eq!(compiled_map.outcome, interp_map.outcome);
    assert_eq!(compiled_map.stats.distinct, interp_map.stats.distinct);
}

fn assert_const_product_max_set_size_case(mod_name: &str, label: &str, def_a: &str, init_s: &str, inv_expr: &str, expect_err: bool) {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let opts = Options { workers: 1, check_deadlock: false, ..Options::default() };
    let src = module(
        mod_name,
        &format!(
            r#"EXTENDS Integers, FiniteSets
VARIABLE s
{def_a}
Init == s = {init_s}
Next == UNCHANGED s
Inv == {inv_expr}
"#
        ),
    );
    let h = Harness::new(&src, cfg);
    let base = Arc::new(spec::load(&src, cfg));
    base.ip.set_compatibility(true);
    let interp = explore(base.as_ref(), &opts);
    if expect_err {
        assert!(
            matches!(&interp.outcome, Outcome::Error(e) if e.message.contains("too many elements")),
            "{label}: expected interpreter maxSetSize error, got {:?}",
            interp.outcome
        );
    } else {
        assert_eq!(interp.outcome, Outcome::Ok, "{label}: expected interpreter Ok");
    }
    for paranoid in [false, true] {
        for (backend, settings) in support::backends(paranoid) {
            let model = EncModel::new(base.clone(), h.layout.clone(), vec![], &settings);
            let got = explore(&model, &opts);
            if expect_err {
                assert!(
                    matches!(&got.outcome, Outcome::Error(e) if e.message.contains("too many elements")),
                    "{label} [{backend}, paranoid={paranoid}]: expected maxSetSize error, got {:?}",
                    got.outcome
                );
            } else {
                assert_eq!(got.outcome, Outcome::Ok, "{label} [{backend}, paranoid={paranoid}]: expected Ok");
                assert_eq!(got.stats.distinct, interp.stats.distinct, "{label} [{backend}, paranoid={paranoid}] distinct");
                assert_eq!(got.stats.generated, interp.stats.generated, "{label} [{backend}, paranoid={paranoid}] generated");
            }
        }
    }
}

/// Under `-maxSetSize 10`, verify constant Cartesian product materialization
/// limits across interpreter, IR, C, JIT, and `TLX_PARANOID=1` in both
/// orientations:
/// 1. Overlapping union with 16 raw elements (> 10) -> 8 distinct fails in
///    `Cardinality(A \X s)` and `Cardinality(s \X A)`.
/// 2. Within-limit union (8 raw <= 10) and streaming-exempt `SUBSET (1..3)` /
///    `SUBSET (1..4)` succeed in `Cardinality`.
/// 3. Overlapping union with 8 raw elements (<= 10) paired with a 2-element
///    partner attempts 8 * 2 = 16 product appends in `\A p \in A \X s` / `s \X A`
///    and fails with `"too many elements"`, while `Cardinality(...) = 8` succeeds.
#[test]
fn const_product_respects_max_set_size_before_dedup_both_orientations() {
    tlx_value::limits::set_max_set_size(10);

    let cases: &[(&str, &str, &str, &str, bool)] = &[
        ("cup_left_over_max", "A == (SUBSET (1..3)) \\cup (SUBSET (1..3))", "{0}", "Cardinality(A \\X s) = 8", true),
        ("cup_right_over_max", "A == (SUBSET (1..3)) \\cup (SUBSET (1..3))", "{0}", "Cardinality(s \\X A) = 8", true),
        ("cup_left_within", "A == (SUBSET {1, 2}) \\cup (SUBSET {1, 2})", "{0}", "Cardinality(A \\X s) = 4", false),
        ("cup_right_within", "A == (SUBSET {1, 2}) \\cup (SUBSET {1, 2})", "{0}", "Cardinality(s \\X A) = 4", false),
        ("subset_left_stream", "A == SUBSET (1..3)", "{0}", "Cardinality(A \\X s) = 8", false),
        ("subset_right_stream", "A == SUBSET (1..3)", "{0}", "Cardinality(s \\X A) = 8", false),
        ("subset4_left_stream", "A == SUBSET (1..4)", "{0}", "Cardinality(A \\X s) = 16", false),
        ("subset4_right_stream", "A == SUBSET (1..4)", "{0}", "Cardinality(s \\X A) = 16", false),
        ("quant_left_over_raw_prod", "A == (SUBSET {1, 2}) \\cup (SUBSET {1, 2})", "{1, 2}", "\\A p \\in A \\X s : p[2] > 0", true),
        ("quant_right_over_raw_prod", "A == (SUBSET {1, 2}) \\cup (SUBSET {1, 2})", "{1, 2}", "\\A p \\in s \\X A : p[1] > 0", true),
        ("card_left_over_raw_prod", "A == (SUBSET {1, 2}) \\cup (SUBSET {1, 2})", "{1, 2}", "Cardinality(A \\X s) = 8", false),
        ("card_right_over_raw_prod", "A == (SUBSET {1, 2}) \\cup (SUBSET {1, 2})", "{1, 2}", "Cardinality(s \\X A) = 8", false),
    ];

    for (idx, (label, def_a, init_s, inv_expr, expect_err)) in cases.iter().enumerate() {
        assert_const_product_max_set_size_case(&format!("ConstProdMax{idx}"), label, def_a, init_s, inv_expr, *expect_err);
    }
}

/// Under `-maxSetSize 10`, multi-bound `SetMap` and `UNION { ... : ... }`
/// enforce the eager `|S1| * |S2| <= maxSetSize` product bound before
/// deduplication across interpreter, IR, C, JIT, and `TLX_PARANOID=1`.
#[test]
fn multi_bound_set_map_and_big_union_enforce_max_set_size_product() {
    tlx_value::limits::set_max_set_size(10);

    let cases: &[(&str, &str, &str, &str, bool)] = &[
        // 4 * 3 = 12 > 10 appends even though distinct results are only {1}.
        ("set_map_prod_over_max", "S1 == 1..4\nS2 == 1..3", "{1}", "{1 : x \\in S1, y \\in S2 \\cup s} = {1}", true),
        ("big_union_prod_over_max", "S1 == 1..4\nS2 == 1..3", "{1}", "UNION {{1} : x \\in S1, y \\in S2 \\cup s} = {1}", true),
        ("multi_var_prod_over_max", "S1 == 1..4", "{1}", "{1 : x, y \\in S1 \\cup s} = {1}", true),
        // 2 * 5 = 10 <= 10 fits within `-maxSetSize 10`.
        ("set_map_prod_at_limit", "S1 == 1..2\nS2 == 1..5", "{1}", "{1 : x \\in S1, y \\in S2 \\cup s} = {1}", false),
        ("big_union_prod_at_limit", "S1 == 1..2\nS2 == 1..5", "{1}", "UNION {{1} : x \\in S1, y \\in S2 \\cup s} = {1}", false),
    ];

    for (idx, (label, def_a, init_s, inv_expr, expect_err)) in cases.iter().enumerate() {
        assert_const_product_max_set_size_case(&format!("MultiMapMax{idx}"), label, def_a, init_s, inv_expr, *expect_err);
    }
}

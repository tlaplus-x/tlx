//! Regression test for `-maxSetSize` enforcement in filtered
//! `FoldFunctionOnSet` lowering. Kept in its own test binary because
//! `tlx_value::limits::set_max_set_size` mutates process-wide state.

use std::sync::Arc;

use tlx_compile::enc;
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

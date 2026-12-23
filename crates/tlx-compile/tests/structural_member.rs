//! Differential and structural IR tests for set membership lowering (`RecordSet`,
//! `Product`, `FcnSet`, `Map` in `FcnSet`, `Cup`, and `SetFilter`) ensuring
//! `-compile` matches `-interp` on type/comparability errors, predicate totality,
//! and short-circuiting.

use tlx_compile::ir::{Expr, ExprKind};
use tlx_compile::lower::Lowerer;
use tlx_compile::types::Typing;
use tlx_testkit::diff::Harness;

fn check_diff(source: &str, cfg: &str, expect_error: bool) {
    let h = Harness::new(source, cfg);
    let report = h.run_reachable(10);
    report.assert_ok(source);
    let (exec, native) = report.tallies.get("invariant Inv").expect("invariant evaluated");
    assert_eq!(exec.wrong + native.wrong + exec.unsupported, 0, "{}", report.render());
    if expect_error {
        assert!(exec.both_fail > 0 && native.both_fail + native.unsupported > 0, "{}", report.render());
    } else {
        assert!(exec.agree > 0 && native.agree + native.unsupported > 0, "{}", report.render());
    }
}

#[test]
fn tuple_in_record_set_preserves_error() {
    let source = "\
---- MODULE StructuralMemberErrorBug ----
EXTENDS Naturals
VARIABLE x
Init == x = <<1>>
Next == UNCHANGED x
Inv == ~(x \\in [a : Nat])
====
";
    check_diff(source, "INIT Init\nNEXT Next\nINVARIANT Inv\n", true);
}

#[test]
fn record_in_product_preserves_error() {
    let source = "\
---- MODULE RecordInProductBug ----
EXTENDS Naturals
VARIABLE x
Init == x = [a |-> 1]
Next == UNCHANGED x
Inv == ~(x \\in (Nat \\X Nat))
====
";
    check_diff(source, "INIT Init\nNEXT Next\nINVARIANT Inv\n", true);
}

#[test]
fn record_earlier_field_error_before_name_mismatch() {
    let source = "\
---- MODULE RecordFieldOrderError ----
EXTENDS Naturals
VARIABLE x
Init == x = [a |-> \"bad\", c |-> 1]
Next == UNCHANGED x
Inv == ~(x \\in [a : Nat, b : Nat])
====
";
    check_diff(source, "INIT Init\nNEXT Next\nINVARIANT Inv\n", true);
}

#[test]
fn fcn_set_incomparable_domain_preserves_error() {
    let record_case = "\
---- MODULE FcnSetRecordDomError ----
EXTENDS Naturals
VARIABLE x
Init == x = [a |-> 1]
Next == UNCHANGED x
Inv == ~(x \\in [{1} -> Nat])
====
";
    check_diff(record_case, "INIT Init\nNEXT Next\nINVARIANT Inv\n", true);

    let tuple_case = "\
---- MODULE FcnSetTupleDomError ----
EXTENDS Naturals
VARIABLE x
Init == x = <<1>>
Next == UNCHANGED x
Inv == ~(x \\in [{\"a\"} -> Nat])
====
";
    check_diff(tuple_case, "INIT Init\nNEXT Next\nINVARIANT Inv\n", true);

    let map_case = "\
---- MODULE FcnSetMapDomError ----
EXTENDS Naturals
VARIABLE f
Init == f \\in {[k \\in {1} |-> 0], [k \\in {1, 2} |-> 0]}
Next == UNCHANGED f
Inv == ~(f \\in [{\"a\"} -> Nat])
====
";
    check_diff(map_case, "INIT Init\nNEXT Next\nINVARIANT Inv\n", true);
}

#[test]
fn cup_membership_preserves_incomparability_and_short_circuit() {
    // Untyped model value in union of incomparable sets: union itself must error.
    let incomparable = "\
---- MODULE CupIncomparableError ----
CONSTANT m
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == ~(m \\in ({x} \\cup {\"a\"}))
====
";
    check_diff(incomparable, "CONSTANT m = m\nINIT Init\nNEXT Next\nINVARIANT Inv\n", true);

    // Reducible left side matches `x = 1`; lazy right side `[a : Nat]` must not be checked.
    let short_circuit = "\
---- MODULE CupLazyShortCircuit ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == x \\in ({x} \\cup [a : Nat])
====
";
    check_diff(short_circuit, "INIT Init\nNEXT Next\nINVARIANT Inv\n", false);
}

fn has_filter_materialization(e: &Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::Filter { .. } | ExprKind::MapSet { .. } | ExprKind::Interp { .. });
    if !found {
        e.for_each_child(&mut |c| found |= has_filter_materialization(c));
    }
    found
}

fn lower_inv(source: &str, cfg: &str) -> Expr {
    let h = Harness::new(source, cfg);
    let ip = h.base.ip.clone();
    let mut lw = Lowerer::with_typing(&ip, Typing::new(h.layout.clone()));
    lw.lower_pred("Inv", &h.base.invariant_exprs()[0]).body
}

#[test]
fn set_filter_membership_gates_reducible_rewrite_on_totality() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // Total filters over finite sets and intervals keep O(1) `in_base /\ P`
    // lowering with zero `Filter`/`MapSet`/`Interp` materialization.
    let total_interval = "\
---- MODULE TotalIntervalFilterMember ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 5 /\\ x' = x + 1
Inv == (x \\in {y \\in 1..5 : y > 2}) <=> (x >= 3 /\\ x <= 5)
====
";
    let ir = lower_inv(total_interval, cfg);
    assert!(!has_filter_materialization(&ir), "total interval filter should not materialize:\n{ir:#?}");
    check_diff(total_interval, cfg, false);

    let total_large_interval = "\
---- MODULE TotalLargeIntervalFilterMember ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 5 /\\ x' = x + 1
Inv == (x \\in {y \\in 1..10000 : y > 2}) <=> (x >= 3)
====
";
    let ir = lower_inv(total_large_interval, cfg);
    assert!(!has_filter_materialization(&ir), "total large interval filter should not materialize:\n{ir:#?}");
    check_diff(total_large_interval, cfg, false);

    // Large-offset constant interval whose endpoints exceed `int_range_in`'s
    // `1 << 20` cap: a state-dependent total comparison still stays O(1),
    // while partial predicates and potentially-overflowing arithmetic on the
    // same interval must materialize and preserve runtime errors.
    let total_large_offset_interval = "\
---- MODULE TotalLargeOffsetIntervalFilterMember ----
EXTENDS Integers
VARIABLE x, cutoff
Init == x = 1700000000 /\\ cutoff = 1700000002
Next == x < 1700000004 /\\ x' = x + 1 /\\ UNCHANGED cutoff
Inv == (x \\in {y \\in 1700000000..1700086399 : y >= cutoff}) <=> (x >= cutoff /\\ x <= 1700086399)
====
";
    let ir = lower_inv(total_large_offset_interval, cfg);
    assert!(!has_filter_materialization(&ir), "total large-offset interval filter should not materialize:\n{ir:#?}");
    check_diff(total_large_offset_interval, cfg, false);

    let partial_large_offset_interval = "\
---- MODULE PartialLargeOffsetIntervalFilterMember ----
EXTENDS Integers
VARIABLE x, cutoff
Init == x = 0 /\\ cutoff = 1700000002
Next == UNCHANGED <<x, cutoff>>
Inv == x \\notin {y \\in 1700000000..1700086399 : <<1>>[2] = y /\\ y >= cutoff}
====
";
    let ir = lower_inv(partial_large_offset_interval, cfg);
    assert!(has_filter_materialization(&ir), "partial large-offset interval filter must materialize:\n{ir:#?}");
    check_diff(partial_large_offset_interval, cfg, true);

    let overflow_large_offset_interval = "\
---- MODULE OverflowLargeOffsetIntervalFilterMember ----
EXTENDS Integers
VARIABLE x, cutoff
Init == x = 0 /\\ cutoff = 1700000002
Next == UNCHANGED <<x, cutoff>>
Inv == x \\notin {y \\in 1700000000..1700086399 : y + 1000000000 > cutoff}
====
";
    let ir = lower_inv(overflow_large_offset_interval, cfg);
    assert!(has_filter_materialization(&ir), "overflowing arithmetic on large-offset interval filter must materialize:\n{ir:#?}");
    check_diff(overflow_large_offset_interval, cfg, true);

    let total_record_set = "\
---- MODULE TotalRecordSetFilterMember ----
EXTENDS Integers
VARIABLE msgs, cur, probe
Init ==
  /\\ msgs = {[term |-> 1, id |-> 1], [term |-> 2, id |-> 2]}
  /\\ cur = 2
  /\\ probe = [term |-> 2, id |-> 2]
Next == UNCHANGED <<msgs, cur, probe>>
Inv == probe \\in {m \\in msgs : m.term = cur}
====
";
    let ir = lower_inv(total_record_set, cfg);
    assert!(!has_filter_materialization(&ir), "total record-set filter should not materialize:\n{ir:#?}");
    check_diff(total_record_set, cfg, false);

    // Partial filters over reducible sets reject the `in_base /\ P` rewrite,
    // materialize the filter, and match `-interp` errors across all backends.
    let partial_singleton = "\
---- MODULE PartialSingletonFilterMember ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Inv == x \\notin {y \\in {5} : <<1>>[2] = y}
====
";
    let ir = lower_inv(partial_singleton, cfg);
    assert!(has_filter_materialization(&ir), "partial reducible filter must materialize:\n{ir:#?}");
    check_diff(partial_singleton, cfg, true);

    let partial_second_elem = "\
---- MODULE PartialSecondElemFilterMember ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == 5 \\in {y \\in {5, 6} : y = 5 \\/ <<1>>[2] = y}
====
";
    let ir = lower_inv(partial_second_elem, cfg);
    assert!(has_filter_materialization(&ir), "partial second-element filter must materialize:\n{ir:#?}");
    check_diff(partial_second_elem, cfg, true);

    // Incomparable LHS against an empty reducible filter must return FALSE
    // without raising an `x \in S` comparability error (both when the filter
    // constant-folds to `{}` and when it materializes dynamically).
    let incomparable_empty_set = "\
---- MODULE IncomparableEmptyFilterSet ----
EXTENDS Integers
VARIABLE x, n
Init == x = \"a\" /\\ n = 10
Next == UNCHANGED <<x, n>>
Inv == ~(x \\in {y \\in {5} : y > n})
====
";
    let ir = lower_inv(incomparable_empty_set, cfg);
    assert!(has_filter_materialization(&ir), "incomparable LHS over dynamic reducible filter must materialize:\n{ir:#?}");
    check_diff(incomparable_empty_set, cfg, false);

    let incomparable_empty_interval = "\
---- MODULE IncomparableEmptyFilterInterval ----
EXTENDS Integers
VARIABLE x, n
Init == x = \"a\" /\\ n = 10
Next == UNCHANGED <<x, n>>
Inv == ~(x \\in {y \\in 1..5 : y > n})
====
";
    let ir = lower_inv(incomparable_empty_interval, cfg);
    assert!(has_filter_materialization(&ir), "incomparable LHS over dynamic interval filter must materialize:\n{ir:#?}");
    check_diff(incomparable_empty_interval, cfg, false);

    // Non-reducible lazy domains (`Nat`, `A \X B`) stay lazy (`SetPredValue`)
    // and retain short-circuiting `in_base /\ P` even for partial predicates.
    let lazy_nat = "\
---- MODULE LazyNatFilterMember ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Inv == x \\notin {y \\in Nat : y > 3 /\\ <<1>>[2] = y}
====
";
    let ir = lower_inv(lazy_nat, cfg);
    assert!(!has_filter_materialization(&ir), "lazy Nat filter should short-circuit without materializing:\n{ir:#?}");
    check_diff(lazy_nat, cfg, false);

    let lazy_product = "\
---- MODULE LazyProductFilterMember ----
EXTENDS Integers
VARIABLE p
Init == p = <<1, 0>>
Next == UNCHANGED p
Inv == p \\notin {<<a, b>> \\in ({1, 2} \\X {0}) : a = 2 /\\ 1 \\div b = 1}
====
";
    let ir = lower_inv(lazy_product, cfg);
    assert!(!has_filter_materialization(&ir), "lazy product filter should short-circuit without materializing:\n{ir:#?}");
    check_diff(lazy_product, cfg, false);
}

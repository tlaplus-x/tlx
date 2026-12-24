use std::sync::atomic::{AtomicUsize, Ordering as AtomicOrdering};
use std::sync::Arc;

use super::common::*;
use super::{lazy, nat};
use tlx_value::order::{certainly_equal, cmp_tlc, eq_tlc, try_total_cmp};
use tlx_value::{ops, CustomSet, LazyFcn, LazySet, Value};

#[derive(Debug)]
struct FailingFcn(&'static str);

impl LazyFcn for FailingFcn {
    fn apply(&self, _: &Value) -> tlx_value::Result<Value> {
        Err(tlx_value::ValueError::new(format!("failing function {}", self.0)))
    }

    fn domain(&self) -> tlx_value::Result<Value> {
        Ok(ints(&[1]))
    }
}

fn failing_fcn(name: &'static str) -> Value {
    Value::LazyFcn(Arc::new(FailingFcn(name)))
}

#[derive(Debug)]
struct CountingSet(Arc<AtomicUsize>);

impl CustomSet for CountingSet {
    fn contains(&self, _: &Value) -> tlx_value::Result<bool> {
        unreachable!("comparison must enumerate the predicate")
    }

    fn enumerate(&self) -> tlx_value::Result<Option<Vec<Value>>> {
        self.0.fetch_add(1, AtomicOrdering::SeqCst);
        Ok(Some(vec![int(1)]))
    }

    fn prepare_enumerable(&self, _: &Value) -> tlx_value::Result<Option<ops::PreparedEnum>> {
        Ok(None)
    }
}

#[derive(Debug)]
struct FailingSet(Arc<AtomicUsize>);

impl CustomSet for FailingSet {
    fn contains(&self, _: &Value) -> tlx_value::Result<bool> {
        unreachable!("comparison must enumerate the predicate")
    }

    fn enumerate(&self) -> tlx_value::Result<Option<Vec<Value>>> {
        self.0.fetch_add(1, AtomicOrdering::SeqCst);
        Err(tlx_value::ValueError::new("custom predicate failed"))
    }

    fn prepare_enumerable(&self, _: &Value) -> tlx_value::Result<Option<ops::PreparedEnum>> {
        Ok(None)
    }
}

const CONTAINER_KINDS: &[&str] = &["tuple", "record", "fcn-value", "fcn-key", "set"];

fn make_container(kind: &str, child: &Value) -> Value {
    match kind {
        "tuple" => tup(vec![child.clone()]),
        "record" => rec(&[("a", child.clone())]),
        "fcn-value" => fcn(vec![(int(7), child.clone())]),
        "fcn-key" => fcn(vec![(child.clone(), int(1))]),
        "set" => set(vec![child.clone()]),
        _ => unreachable!("unknown container kind {kind}"),
    }
}

fn check_reflexive<T: PartialEq + std::fmt::Debug>(
    label: &str,
    calls: &AtomicUsize,
    left: &Value,
    distinct: &Value,
    op: impl Fn(&Value, &Value) -> tlx_value::Result<T>,
) -> tlx_value::Result<T> {
    let shared = left.clone();
    calls.store(0, AtomicOrdering::SeqCst);
    let shared_result = op(left, &shared);
    let shared_calls = calls.load(AtomicOrdering::SeqCst);
    calls.store(0, AtomicOrdering::SeqCst);
    let distinct_result = op(left, distinct);
    let distinct_calls = calls.load(AtomicOrdering::SeqCst);
    assert_eq!(shared_result, distinct_result, "{label}: shared Arc result differs from distinct allocations");
    assert_eq!(shared_calls, distinct_calls, "{label}: shared Arc effect count differs from distinct allocations");
    assert!(shared_calls > 0, "{label}: comparison skipped the lazy predicate");
    shared_result
}

#[test]
fn reflexive_arc_comparisons_force_non_inert_children() {
    use tlx_value::order::self_comparison_is_inert;

    let bad = ops::interval(0, i32::MAX as i64);
    // (name, child, eq error, cmp error, total error)
    let children: Vec<(&str, Value, bool, bool, bool)> = vec![
        ("failing-fcn", failing_fcn("A"), true, true, true),
        // Subset equality compares bases without enumerating (`SUBSET Nat = SUBSET Nat`).
        ("subset-nat", lazy(LazySet::Subset(nat())), false, true, true),
        // The total order compares intervals by i128 cardinality without the checked conversion.
        ("oversized-interval", bad, true, true, false),
    ];
    for (child_name, child, eq_error, cmp_error, total_error) in children {
        assert!(!self_comparison_is_inert(&child), "{child_name}");
        for container_name in CONTAINER_KINDS {
            let left = make_container(container_name, &child);
            let distinct = make_container(container_name, &child);
            let shared = left.clone();
            let label = format!("{container_name}/{child_name}");
            let shared_cmp = cmp_tlc(&left, &shared);
            let shared_eq = eq_tlc(&left, &shared);
            let shared_total = try_total_cmp(&left, &shared);
            assert_eq!(shared_cmp, cmp_tlc(&left, &distinct), "{label}: cmp");
            assert_eq!(shared_eq, eq_tlc(&left, &distinct), "{label}: eq");
            assert_eq!(shared_total, try_total_cmp(&left, &distinct), "{label}: total");
            assert_eq!(shared_cmp.is_err(), cmp_error, "{label}: cmp");
            assert_eq!(shared_eq.is_err(), eq_error, "{label}: eq");
            assert_eq!(shared_total.is_err(), total_error, "{label}: total");
            if !total_error {
                assert_eq!(shared_total.unwrap(), std::cmp::Ordering::Equal, "{label}: total");
            }
        }
    }
}

#[test]
fn reflexive_arc_comparisons_run_lazy_set_predicates() {
    let effect_calls = Arc::new(AtomicUsize::new(0));
    let effectful = lazy(LazySet::Custom(Box::new(CountingSet(effect_calls.clone()))));
    let error_calls = Arc::new(AtomicUsize::new(0));
    let failing = lazy(LazySet::Custom(Box::new(FailingSet(error_calls.clone()))));

    for (tag, child, calls, expect_error) in [("effectful", effectful, &effect_calls, false), ("failing", failing, &error_calls, true)] {
        for container_name in CONTAINER_KINDS {
            let left = make_container(container_name, &child);
            let distinct = make_container(container_name, &child);
            let label = format!("{container_name}/{tag}");
            let cmp = check_reflexive(&format!("{label}/cmp"), calls, &left, &distinct, cmp_tlc);
            let eq = check_reflexive(&format!("{label}/eq"), calls, &left, &distinct, eq_tlc);
            let total = check_reflexive(&format!("{label}/total"), calls, &left, &distinct, try_total_cmp);
            assert_eq!(cmp.is_err(), expect_error, "{label}: cmp");
            assert_eq!(eq.is_err(), expect_error, "{label}: eq");
            assert_eq!(total.is_err(), expect_error, "{label}: total");
        }
    }
}

#[test]
fn reflexive_arc_comparisons_preserve_left_to_right_and_domain_before_value_errors() {
    let fail_a = failing_fcn("A");
    let fail_b = failing_fcn("B");
    let ordered = [
        ("tuple", tup(vec![fail_a.clone(), fail_b.clone()])),
        ("record", rec(&[("a", fail_a.clone()), ("b", fail_b.clone())])),
        ("set", Value::Set(Arc::from(vec![fail_a.clone(), fail_b.clone()]))),
    ];
    for (label, value) in ordered {
        let shared = value.clone();
        for (op, result) in [
            ("cmp", cmp_tlc(&value, &shared).map(|_| ())),
            ("eq", eq_tlc(&value, &shared).map(|_| ())),
            ("total", try_total_cmp(&value, &shared).map(|_| ())),
        ] {
            let msg = result.unwrap_err().into_message();
            assert!(msg.contains("failing function A"), "{label}/{op} reported the wrong child first: {msg}");
        }
    }

    // For functions, domain keys are compared before mapped values.
    let shared_key_and_value = fcn(vec![(fail_a.clone(), fail_b.clone())]);
    let clone = shared_key_and_value.clone();
    for (op, result) in [
        ("cmp", cmp_tlc(&shared_key_and_value, &clone).map(|_| ())),
        ("eq", eq_tlc(&shared_key_and_value, &clone).map(|_| ())),
        ("total", try_total_cmp(&shared_key_and_value, &clone).map(|_| ())),
    ] {
        let msg = result.unwrap_err().into_message();
        assert!(msg.contains("failing function A"), "fcn {op} must compare keys before values: {msg}");
    }
    let shared_value = fcn(vec![(int(7), fail_b.clone())]);
    let clone = shared_value.clone();
    for (op, result) in [
        ("cmp", cmp_tlc(&shared_value, &clone).map(|_| ())),
        ("eq", eq_tlc(&shared_value, &clone).map(|_| ())),
        ("total", try_total_cmp(&shared_value, &clone).map(|_| ())),
    ] {
        let msg = result.unwrap_err().into_message();
        assert!(msg.contains("failing function B"), "fcn {op} must compare mapped values after inert keys: {msg}");
    }
}

#[test]
fn inert_shared_arc_containers_keep_equality_shortcuts() {
    for (label, value) in [
        ("tuple", tup(vec![int(1), int(2)])),
        ("record", rec(&[("a", int(1)), ("b", int(2))])),
        ("fcn", fcn(vec![(int(1), int(2)), (int(3), int(4))])),
        ("set", set(vec![int(1), int(2)])),
    ] {
        let shared = value.clone();
        assert_eq!(cmp_tlc(&value, &shared).unwrap(), std::cmp::Ordering::Equal, "{label}");
        assert!(eq_tlc(&value, &shared).unwrap(), "{label}");
        assert_eq!(try_total_cmp(&value, &shared).unwrap(), std::cmp::Ordering::Equal, "{label}");
        assert!(certainly_equal(&value, &shared), "{label}");
    }
    let unmaterializable = tup(vec![lazy(LazySet::Subset(nat()))]);
    assert!(!certainly_equal(&unmaterializable, &unmaterializable));
    let shared_unmaterializable = unmaterializable.clone();
    assert!(!certainly_equal(&unmaterializable, &shared_unmaterializable));
}

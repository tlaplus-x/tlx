//! Regression tests for `ops::subseteq` (lazy `IntervalValue` and `SubsetValue`
//! parity with TLC, nested powerset recursion, fuel-bounded streaming, and
//! container `isEmpty` / `elements` parity) and `ops::field` (`LazyFcn`
//! materialization vs. `Value::Record` laziness).

mod common;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use common::*;
use tlx_value::lazy::{CustomSet, LazyFcn, LazySet};
use tlx_value::{ops, Sym, Value, ValueError, ValueErrorKind};

fn lazy(l: LazySet) -> Value {
    Value::LazySet(Arc::new(l))
}

fn pow(v: &Value) -> Value {
    ops::powerset(v).unwrap()
}

#[derive(Debug)]
struct FailSecond;

impl CustomSet for FailSecond {
    fn contains(&self, v: &Value) -> tlx_value::Result<bool> {
        if *v == Value::empty_set() {
            Err(ValueError::new("probed empty set"))
        } else {
            Ok(false)
        }
    }

    fn enumerate(&self) -> tlx_value::Result<Option<Vec<Value>>> {
        let mut out = Vec::new();
        self.for_each(&mut |v| {
            out.push(v);
            Ok(true)
        })?;
        Ok(Some(out))
    }

    fn prepare_enumerable(&self, _: &Value) -> tlx_value::Result<Option<ops::PreparedEnum>> {
        Ok(None)
    }

    fn for_each(&self, f: &mut dyn FnMut(Value) -> tlx_value::Result<bool>) -> tlx_value::Result<Option<bool>> {
        if f(Value::empty_set())? {
            Err(ValueError::new("second element fails"))
        } else {
            Ok(Some(false))
        }
    }
}

/// Custom set yielding `prefix` tuples of arity `arity` before failing on the
/// next step — models a lazy multi-binder comprehension `{<<x, ...>> \in ... : P}`
/// whose predicate fails after the first matching element.
#[derive(Debug)]
struct FailAfterPrefix {
    prefix: Vec<Value>,
}

impl CustomSet for FailAfterPrefix {
    fn contains(&self, v: &Value) -> tlx_value::Result<bool> {
        Ok(self.prefix.contains(v))
    }

    fn enumerate(&self) -> tlx_value::Result<Option<Vec<Value>>> {
        Err(ValueError::new("predicate failed after prefix"))
    }

    fn prepare_enumerable(&self, _: &Value) -> tlx_value::Result<Option<ops::PreparedEnum>> {
        Ok(None)
    }

    fn for_each(&self, f: &mut dyn FnMut(Value) -> tlx_value::Result<bool>) -> tlx_value::Result<Option<bool>> {
        for v in &self.prefix {
            if !f(v.clone())? {
                return Ok(Some(false));
            }
        }
        Err(ValueError::new("predicate failed after prefix"))
    }
}

#[derive(Debug)]
struct FieldLazy {
    dom: Value,
    fail_on: Option<Sym>,
    calls: Arc<AtomicUsize>,
}

impl LazyFcn for FieldLazy {
    fn domain(&self) -> tlx_value::Result<Value> {
        Ok(self.dom.clone())
    }

    fn apply(&self, arg: &Value) -> tlx_value::Result<Value> {
        self.calls.fetch_add(1, Ordering::Relaxed);
        match (self.fail_on, arg) {
            (Some(bad), Value::Str(k)) if *k == bad => Err(ValueError::new("boom")),
            _ => Ok(int(42)),
        }
    }
}

#[test]
fn subseteq_interval_and_subset_parity() {
    let iv_zero_max = ops::interval(0, i32::MAX as i64);
    let iv_min_max = ops::interval(i32::MIN as i64, i32::MAX as i64);
    let huge = ops::interval(-2_000_000_000, 2_000_000_000);
    let shifted = ops::interval(-10, i32::MAX as i64 - 10);

    // Interval \subseteq Interval never enforces the 32-bit `IntervalValue.size()` bound.
    assert!(!ops::subseteq(&iv_zero_max, &ops::interval(0, 0)).unwrap());
    assert!(ops::subseteq(&iv_zero_max, &ops::interval(-1, i32::MAX as i64)).unwrap());
    assert!(!tlx_value::fuel::with_fuel(100, || ops::subseteq(&iv_zero_max, &ops::interval(-1, i32::MAX as i64 - 1))).unwrap());
    assert!(ops::subseteq(&iv_min_max, &iv_min_max).unwrap());
    assert!(!ops::subseteq(&iv_min_max, &set(vec![int(i32::MIN as i64)])).unwrap());
    assert!(ops::subseteq(&huge, &huge).unwrap());
    assert!(ops::subseteq(&ops::interval(1, 0), &ops::interval(5, 6)).unwrap());
    assert!(ops::subseteq(&ops::interval(i32::MAX as i64, i32::MIN as i64), &Value::empty_set()).unwrap());
    assert!(ops::subseteq(&ops::interval(1, 0), &int(42)).unwrap());
    assert!(ops::subseteq(&ops::interval(1, 0), &huge).unwrap());
    assert!(ops::subseteq(&ops::interval(1, 5), &huge).unwrap());
    assert!(ops::subseteq(&ops::interval(1, i32::MAX as i64), &ops::interval(0, i32::MAX as i64)).unwrap());
    assert!(!ops::subseteq(&shifted, &ops::interval(-10, -10)).unwrap());
    assert!(ops::subseteq(&shifted, &ops::interval(-11, i32::MAX as i64 - 10)).unwrap());
    assert!(!ops::subseteq(&shifted, &set(vec![int(-10)])).unwrap());

    // Non-set or incomparable RHS still errors on the first streamed element.
    assert!(ops::subseteq(&iv_zero_max, &set(vec![s("a")])).is_err());
    assert!(ops::subseteq(&iv_zero_max, &int(42)).is_err());

    // Fuel exhaustion cleanly stops huge interval streaming against infinite RHS.
    let fuel_err = tlx_value::fuel::with_fuel(100, || ops::subseteq(&iv_zero_max, &lazy(LazySet::Nat))).unwrap_err();
    assert_eq!(fuel_err.to_string(), tlx_value::fuel::FUEL_EXHAUSTED_MSG);

    // Direct quantifier/materialization enumeration of an overflowing interval still errors.
    assert!(err_msg(ops::for_each_element(&iv_zero_max, &mut |_| Ok(false))).contains("32bits"));
    assert!(err_msg(ops::for_each_enumerated(&iv_zero_max, &mut |_| Ok(false))).contains("32bits"));

    // `(SUBSET A) \subseteq (SUBSET B)` delegates lazily to `A \subseteq B`.
    let empty_pow = pow(&Value::empty_set());
    let singleton_empty = set(vec![Value::empty_set()]);
    assert!(ops::subseteq(&pow(&huge), &pow(&huge)).unwrap());
    assert!(!ops::subseteq(&pow(&iv_zero_max), &pow(&ops::interval(0, 0))).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&iv_zero_max), &singleton_empty)).contains("32bits"));

    let fail_set = lazy(LazySet::Custom(Box::new(FailSecond)));
    assert!(!ops::subseteq(&pow(&fail_set), &empty_pow).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&fail_set), &singleton_empty)).contains("second element fails"));

    // Multi-binder (2-tuple and 3-tuple) lazy comprehension bases short-circuit identically.
    let pair_base = lazy(LazySet::Custom(Box::new(FailAfterPrefix { prefix: vec![tup(vec![int(0), int(1)])] })));
    let triple_base = lazy(LazySet::Custom(Box::new(FailAfterPrefix { prefix: vec![tup(vec![int(0), int(1), int(2)])] })));
    assert!(!ops::subseteq(&pow(&pair_base), &empty_pow).unwrap());
    assert!(!ops::subseteq(&pow(&triple_base), &empty_pow).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&pair_base), &singleton_empty)).contains("predicate failed after prefix"));
    assert!(err_msg(ops::subseteq(&pow(&triple_base), &singleton_empty)).contains("predicate failed after prefix"));

    // Large product and incomparable union bases short-circuit on `(SUBSET A) \subseteq (SUBSET {})`,
    // while non-`SUBSET` RHS still materializes and normalizes `A` via `SubsetValue.elements()`.
    let big_prod = ops::product(vec![ops::interval(1, 1001), ops::interval(1, 1001)]).unwrap();
    assert!(!ops::subseteq(&pow(&big_prod), &empty_pow).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&big_prod), &singleton_empty)).contains("too many elements"));
    let incomp = lazy(LazySet::Cup(ints(&[1]), set(vec![s("a")])));
    assert!(!ops::subseteq(&pow(&incomp), &empty_pow).unwrap());
    assert!(ops::subseteq(&pow(&incomp), &singleton_empty).is_err());

    // Enumeration order of `A` is preserved without eager normalization: `{{2}} \cup SUBSET {1}`
    // probes `{2}` first (not `{}`), whereas `SUBSET {1} \cup {{2}}` probes `{}` first.
    let cup_two_first = lazy(LazySet::Cup(set(vec![ints(&[2])]), pow(&ints(&[1]))));
    assert!(!ops::subseteq(&pow(&cup_two_first), &pow(&fail_set)).unwrap());
    let cup_empty_first = lazy(LazySet::Cup(pow(&ints(&[1])), set(vec![ints(&[2])])));
    assert!(err_msg(ops::subseteq(&pow(&cup_empty_first), &pow(&fail_set))).contains("probed empty set"));

    // Non-enumerable LHS bases still fail on `(SUBSET A) \subseteq (SUBSET B)`.
    let nat_pow = pow(&lazy(LazySet::Nat));
    let int_pow = pow(&lazy(LazySet::Int));
    assert!(ops::subseteq(&nat_pow, &nat_pow).is_err());
    assert!(ops::subseteq(&int_pow, &int_pow).is_err());

    let t0 = Instant::now();
    assert!(ops::subseteq(&pow(&ops::interval(1, 25)), &pow(&ops::interval(1, 30))).unwrap());
    assert!(t0.elapsed() < Duration::from_millis(100));
}

/// Nested powersets delegate recursively without allocating or sizing intermediate
/// powerset layers when both operands are `SUBSET`, while non-`SUBSET` RHS still
/// falls through to `SubsetValue.elements()` (enforcing base materialization and
/// 32-bit overflow on inner powersets).
#[test]
fn subseteq_nested_powerset_and_huge_interval_containers() {
    let iv_zero_max = ops::interval(0, i32::MAX as i64);
    let empty_pow = pow(&Value::empty_set());
    let singleton_empty = set(vec![Value::empty_set()]);

    // Nested powersets over huge and >30-element bases delegate without overflow.
    assert!(!tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&pow(&pow(&iv_zero_max)), &pow(&pow(&ops::interval(0, 0))))).unwrap());
    assert!(
        tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&pow(&pow(&ops::interval(1, 40))), &pow(&pow(&ops::interval(1, 40))))).unwrap()
    );

    let nested30 = pow(&pow(&ops::interval(1, 30)));
    let nested31 = pow(&pow(&ops::interval(1, 31)));
    assert!(tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&nested30, &nested31)).unwrap());
    assert!(!tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&nested30, &empty_pow)).unwrap());
    assert!(tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&nested31, &nested31)).unwrap());
    assert!(!tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&nested31, &empty_pow)).unwrap());
    assert!(!ops::subseteq(&pow(&ops::interval(1, 31)), &singleton_empty).unwrap());
    assert!(err_msg(ops::subseteq(&nested31, &singleton_empty)).starts_with("Overflow"));

    // Eager `Value::Set` inner bases and 3-level nesting obey the same delegation rule.
    let s31 = set((1..=31).map(int).collect());
    assert!(tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&pow(&pow(&s31)), &pow(&pow(&s31)))).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&pow(&s31)), &singleton_empty)).starts_with("Overflow"));

    let deep5 = pow(&pow(&pow(&ops::interval(1, 5))));
    assert!(tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&deep5, &deep5)).unwrap());
    assert!(err_msg(ops::subseteq(&deep5, &singleton_empty)).starts_with("Overflow"));

    // Product and fallible lazy bases inside nested `SUBSET`:
    // matching `SUBSET` depth delegates lazily; mismatching depth enumerates the inner `SUBSET`.
    let big_prod = ops::product(vec![ops::interval(1, 1001), ops::interval(1, 1001)]).unwrap();
    assert!(!tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&pow(&pow(&big_prod)), &pow(&empty_pow))).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&pow(&big_prod)), &empty_pow)).contains("too many elements"));

    let fail_set = lazy(LazySet::Custom(Box::new(FailSecond)));
    assert!(!ops::subseteq(&pow(&pow(&fail_set)), &pow(&empty_pow)).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&pow(&fail_set)), &empty_pow)).contains("second element fails"));
    assert!(ops::subseteq(&pow(&pow(&lazy(LazySet::Int))), &empty_pow).is_err());

    // Lazy containers wrapping huge intervals match TLC's `elements()` vs `isEmpty()` split:
    // - `UNION {0..2147483647}` calls `IntervalValue.elements()` (no 32-bit size error).
    let union_huge = ops::big_union(&set(vec![iv_zero_max.clone()])).unwrap();
    assert!(!ops::subseteq(&union_huge, &ops::interval(0, 0)).unwrap());
    // - `Product`, `RecordSet`, `FcnSet` call `isEmpty()` left-to-right (32-bit error on huge interval
    //   unless short-circuited by an earlier empty component / empty domain).
    let prod_huge = ops::product(vec![iv_zero_max.clone(), ints(&[0])]).unwrap();
    assert!(err_msg(ops::subseteq(&prod_huge, &Value::empty_set())).contains("32bits"));
    let prod_huge_then_empty = ops::product(vec![iv_zero_max.clone(), Value::empty_set()]).unwrap();
    assert!(err_msg(ops::subseteq(&prod_huge_then_empty, &Value::empty_set())).contains("32bits"));
    let prod_empty_then_huge = ops::product(vec![Value::empty_set(), iv_zero_max.clone()]).unwrap();
    assert!(ops::subseteq(&prod_empty_then_huge, &Value::empty_set()).unwrap());
    let rcd_huge = ops::record_set(vec![(Sym::new("a"), iv_zero_max.clone())]).unwrap();
    assert!(err_msg(ops::subseteq(&rcd_huge, &Value::empty_set())).contains("32bits"));
    let fcn_range_huge = ops::fcn_set(&ints(&[1]), &iv_zero_max).unwrap();
    assert!(err_msg(ops::subseteq(&fcn_range_huge, &Value::empty_set())).contains("32bits"));
    let fcn_empty_dom_huge = ops::fcn_set(&Value::empty_set(), &iv_zero_max).unwrap();
    assert!(!ops::subseteq(&fcn_empty_dom_huge, &Value::empty_set()).unwrap());
    // - `IntervalValue.cup` calls `this.size() == 0` up front regardless of operand order.
    assert!(err_msg(ops::union(&iv_zero_max, &pow(&ints(&[0])))).contains("32bits"));
    assert!(err_msg(ops::union(&pow(&ints(&[0])), &iv_zero_max)).contains("32bits"));
}

#[test]
fn field_materializes_lazy_fcn_and_preserves_record_laziness() {
    let mk = |dom: Value, fail_on: Option<Sym>| {
        let calls = Arc::new(AtomicUsize::new(0));
        (Value::LazyFcn(Arc::new(FieldLazy { dom, fail_on, calls: calls.clone() })), calls)
    };
    // Intern `fld_a` before `fld_b` so TLC's intern-order sort places `fld_a` first.
    let (a, b) = (Sym::new("fld_a"), Sym::new("fld_b"));

    assert!(err_msg(ops::field(&mk(lazy(LazySet::StringSet), None).0, b)).contains("overridden value"));

    let ab = set(vec![Value::Str(a), Value::Str(b)]);
    let (fail_first, calls) = mk(ab.clone(), Some(a));
    assert!(ops::field_ref(&fail_first, b).unwrap().is_none());
    assert!(err_msg(ops::field(&fail_first, b)).contains("boom"));
    assert_eq!(calls.load(Ordering::Relaxed), 1);

    let (fail_second, calls) = mk(ab.clone(), Some(b));
    assert!(err_msg(ops::field(&fail_second, a)).contains("boom"));
    assert_eq!(calls.load(Ordering::Relaxed), 2);

    let (total_fcn, calls) = mk(ab, None);
    assert_eq!(ops::field(&total_fcn, b).unwrap(), int(42));
    assert_eq!(calls.load(Ordering::Relaxed), 2);
    assert_eq!(ops::field(&total_fcn, Sym::new("fld_c")).unwrap_err().kind, ValueErrorKind::FunctionDomain);

    assert_eq!(ops::field(&rec(&[("fld_a", fail_first), ("fld_b", int(42))]), b).unwrap(), int(42));
}

//! Regression tests for `ops::subseteq` (`Interval` 32-bit length bounds and
//! `SUBSET` base normalization / nested powerset recursion) and `ops::field`
//! (`LazyFcn` materialization vs. `Value::Record` laziness).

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
        Ok(None)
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
    let huge = ops::interval(-2_000_000_000, 2_000_000_000);
    assert!(err_msg(ops::subseteq(&huge, &huge)).contains("32bits"));
    assert!(err_msg(ops::subseteq(&ops::interval(0, i32::MAX as i64), &ops::interval(-1, i32::MAX as i64))).contains("32bits"));
    assert!(ops::subseteq(&ops::interval(1, 0), &huge).unwrap());
    assert!(ops::subseteq(&ops::interval(1, 5), &huge).unwrap());
    assert!(ops::subseteq(&ops::interval(1, i32::MAX as i64), &ops::interval(0, i32::MAX as i64)).unwrap());
    assert!(ops::subseteq(&pow(&huge), &pow(&huge)).is_err());

    let fail_set = lazy(LazySet::Custom(Box::new(FailSecond)));
    let empty_pow = pow(&Value::empty_set());
    assert!(err_msg(ops::subseteq(&pow(&fail_set), &empty_pow)).contains("second element fails"));
    let big_prod = ops::product(vec![ops::interval(1, 1001), ops::interval(1, 1001)]).unwrap();
    assert!(err_msg(ops::subseteq(&pow(&big_prod), &empty_pow)).contains("too many elements"));
    let incomp = lazy(LazySet::Cup(ints(&[1]), set(vec![s("a")])));
    assert!(ops::subseteq(&pow(&incomp), &empty_pow).is_err());

    // Unnormalized `{{2}} \cup SUBSET {1}` must normalize to `{}, {1}, {2}` before probing `B`.
    let unnorm = lazy(LazySet::Cup(set(vec![ints(&[2])]), pow(&ints(&[1]))));
    assert!(err_msg(ops::subseteq(&pow(&unnorm), &pow(&fail_set))).contains("probed empty set"));

    let int_pow = pow(&lazy(LazySet::Int));
    assert!(ops::subseteq(&int_pow, &int_pow).is_err());

    let t0 = Instant::now();
    assert!(ops::subseteq(&pow(&ops::interval(1, 25)), &pow(&ops::interval(1, 30))).unwrap());
    assert!(t0.elapsed() < Duration::from_millis(100));
}

/// Nested powersets over already-normalized sets or intervals recurse without
/// allocating `2^|inner|` subsets while still enforcing the 32-bit overflow
/// boundary on the inner powerset. Bounded fuel guarantees a regression fails
/// immediately rather than exhausting memory.
#[test]
fn subseteq_nested_powerset_bounded_fuel_and_overflow() {
    let nested30 = pow(&pow(&ops::interval(1, 30)));
    let nested31 = pow(&pow(&ops::interval(1, 31)));
    let empty_pow = pow(&Value::empty_set());

    assert!(tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&nested30, &nested31)).unwrap());
    assert!(!tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&nested30, &empty_pow)).unwrap());
    assert!(err_msg(ops::subseteq(&nested31, &nested31)).starts_with("Overflow"));
    assert!(err_msg(ops::subseteq(&nested31, &empty_pow)).starts_with("Overflow"));

    // Eager `Value::Set` inner bases of size 30 vs 31 obey the same boundary.
    let s30 = set((1..=30).map(int).collect());
    let s31 = set((1..=31).map(int).collect());
    assert!(tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&pow(&pow(&s30)), &pow(&pow(&s31)))).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&pow(&s31)), &pow(&pow(&s31)))).starts_with("Overflow"));

    // Three-level nesting: `2^4 = 16 < 31` succeeds under tight fuel; `2^5 = 32 >= 31` overflows.
    let deep4 = pow(&pow(&pow(&ops::interval(1, 4))));
    let deep5 = pow(&pow(&pow(&ops::interval(1, 5))));
    assert!(tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&deep4, &deep5)).unwrap());
    assert!(err_msg(ops::subseteq(&deep5, &deep5)).starts_with("Overflow"));

    // Cartesian-product lazy base of 30 elements (`(1..5) \X (1..6)`): only the
    // 30 base tuples are normalized and stored, never `2^30` subsets.
    let prod30 = ops::product(vec![ops::interval(1, 5), ops::interval(1, 6)]).unwrap();
    let prod36 = ops::product(vec![ops::interval(1, 6), ops::interval(1, 6)]).unwrap();
    assert!(!tlx_value::fuel::with_fuel(10_000, || ops::subseteq(&pow(&pow(&prod30)), &empty_pow)).unwrap());
    assert!(tlx_value::fuel::with_fuel(10_000, || ops::subseteq(&pow(&pow(&prod30)), &pow(&pow(&prod36)))).unwrap());
    assert!(err_msg(ops::subseteq(&pow(&pow(&prod36)), &empty_pow)).starts_with("Overflow"));

    // Compositional overflow (`(1..1001) \X (1..1001)` inside nested `SUBSET`)
    // fails with `Overflow` before enumerating the product.
    let big_prod = ops::product(vec![ops::interval(1, 1001), ops::interval(1, 1001)]).unwrap();
    assert!(err_msg(tlx_value::fuel::with_fuel(1_000, || ops::subseteq(&pow(&pow(&big_prod)), &empty_pow))).starts_with("Overflow"));

    // A nested powerset over a fallible lazy base still surfaces the base error,
    // and over a non-enumerable base still fails as non-enumerable.
    let fail_set = lazy(LazySet::Custom(Box::new(FailSecond)));
    assert!(err_msg(ops::subseteq(&pow(&pow(&fail_set)), &empty_pow)).contains("second element fails"));
    assert!(ops::subseteq(&pow(&pow(&lazy(LazySet::Int))), &empty_pow).is_err());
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

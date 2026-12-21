//! Lazily represented sets and functions.

use std::fmt::Debug;
use std::sync::Arc;

use crate::intern::Sym;
use crate::value::Value;

/// Sets kept symbolic until enumeration is required (tlc-semantics.md §1.5).
/// Construction functions in `ops` decide when to evaluate eagerly (e.g. a
/// `\cup` of two enumerated sets is computed immediately).
#[derive(Debug)]
pub enum LazySet {
    /// An explicit set whose elements may be incomparable. Preserve source
    /// order for membership and reducible set algebra until normalization.
    Enum(Vec<Value>),
    /// `SUBSET S`
    Subset(Value),
    /// `kSubset(k, S)` of FiniteSetsExt (TLC's KSubsetValue): the subsets of
    /// S with k elements (see `ops::ksubset`).
    KSubset(i64, Value),
    /// `[S -> T]`
    FcnSet(Value, Value),
    /// `S1 \X ... \X Sn`
    Product(Vec<Value>),
    /// `[f1 : S1, ...]`, fields sorted by `Sym` order.
    RecordSet(Vec<(Sym, Value)>),
    /// `Seq(S)` (infinite unless S is empty).
    Seq(Value),
    /// `UNION S` (enumeration may yield duplicates, like TLC's UnionValue).
    Union(Value),
    /// `S \cup T` (enumeration: S then T, may yield duplicates, like SetCupValue).
    Cup(Value, Value),
    /// `S \cap T`
    Cap(Value, Value),
    /// `S \ T`
    Diff(Value, Value),
    Nat,
    Int,
    StringSet,
    /// TLC's `Any` (module `TLC`): `v \in Any` is TRUE for every value, but it
    /// is not enumerable (TLC's `AnySet`, an opaque `UserValue`).
    Any,
    /// Evaluator-provided set (e.g. a set filter over an infinite set).
    Custom(Box<dyn CustomSet>),
}

/// A set whose membership / enumeration needs the evaluator.
pub trait CustomSet: Send + Sync + Debug {
    fn contains(&self, v: &Value) -> crate::Result<bool>;
    /// All elements in TLC enumeration order, or `Ok(None)` if infinite.
    fn enumerate(&self) -> crate::Result<Option<Vec<Value>>>;
    /// Visit the elements in the order of `enumerate` without materializing
    /// them all; `f` returns `Ok(false)` to stop. `Ok(None)` if infinite,
    /// else `Ok(Some(false))` iff `f` stopped the enumeration.
    fn for_each(&self, f: &mut dyn FnMut(Value) -> crate::Result<bool>) -> crate::Result<Option<bool>> {
        let Some(elems) = self.enumerate()? else { return Ok(None) };
        for e in elems {
            if !f(e)? {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }
    /// `IsFiniteSet` of the set (by default: whether it can be enumerated).
    fn is_finite(&self) -> crate::Result<bool> {
        Ok(self.enumerate()?.is_some())
    }
    /// Prepare this set's enumerator up front before any element is yielded
    /// (matching TLC's `SetPredValue$Enumerator.<init>`, which constructs
    /// `inVal.elements()` without evaluating the filter predicate).
    ///
    /// Returning `Ok(Some(base))` hands the prepared base enumerator back to
    /// [`CustomSet::for_each_prepared`] when traversal starts so base
    /// materialization and effects are never replayed. Returning `Ok(None)`
    /// indicates no separate prepared base is needed (traversal calls
    /// `for_each` / `enumerate`).
    fn prepare_enumerable(&self, shown: &Value) -> crate::Result<Option<crate::ops::PreparedEnum>>;
    /// Visit elements using the prepared base returned by
    /// [`CustomSet::prepare_enumerable`].
    fn for_each_prepared(
        &self,
        _base: &crate::ops::PreparedEnum,
        f: &mut dyn FnMut(Value) -> crate::Result<bool>,
    ) -> crate::Result<Option<bool>> {
        self.for_each(f)
    }
    /// Pull and return the next element using a prepared base returned by
    /// [`CustomSet::prepare_enumerable`], advancing `base` past every tested
    /// element so subsequent traversal never replays them or their effects.
    ///
    /// Returns `Ok(None)` when this custom set does not support incremental
    /// pulling (callers fall back to `enumerate`).
    fn pop_first_prepared(&self, _base: &mut crate::ops::PreparedEnum) -> crate::Result<Option<Option<Value>>> {
        Ok(None)
    }
    /// The error of an enumeration of the set when it cannot be enumerated
    /// (`enumerate` gave `None`); by default TLC's error for a quantifier
    /// over a non-enumerable set.
    fn not_enumerable(&self, shown: &Value) -> crate::ValueError {
        crate::ValueError::new(format!("TLC encountered the non-enumerable quantifier bound\n{shown}."))
    }
    /// Diagnostic: the evaluator fast-path plans this set installed while it
    /// enumerated, empty when it used the plain reference enumeration. The
    /// evaluator owns the names; the default (and every set without plans) is
    /// empty. Reads only already-computed state, and hot paths never call it
    /// (docs/development-standards.md ARCH-06 test seam).
    fn diagnostic_routes(&self) -> &'static [&'static str] {
        &[]
    }
}

/// A function computed on demand (e.g. `[n \in Nat |-> n * 2]` or a recursive
/// function definition).
pub trait LazyFcn: Send + Sync + Debug {
    fn apply(&self, arg: &Value) -> crate::Result<Value>;
    /// Apply this lazy function to `arg` under the caller's `KeepLazy` control
    /// (TLC's `FcnLambdaValue.apply(arg, control)` invoked by `OPCODE_fa`).
    ///
    /// Defaults to strict application (`keep_lazy = false`) via [`Self::apply`];
    /// evaluator-backed functions (`LambdaFcn`, `RecursiveFcn`) and wrappers
    /// (`ExceptFcn`) override this to propagate `keep_lazy` into body
    /// evaluation.
    fn apply_with_lazy(&self, arg: &Value, keep_lazy: bool) -> crate::Result<Value> {
        let _ = keep_lazy;
        self.apply(arg)
    }
    fn domain(&self) -> crate::Result<Value>;
    /// True for a function over an enumerable domain that is lazy only
    /// because it was constructed where it is applied (TLC's KeepLazy): the
    /// evaluator materializes it when it escapes such a context.
    fn kept_lazy(&self) -> bool {
        false
    }
    /// Whether materializing this function into a concrete function
    /// (normalization/fingerprinting, TLC's `toFcnRcd()`) wraps body errors
    /// in `FingerprintException`: true for a plain reducible domain, false
    /// for a non-plain domain (e.g. `SUBSET S`).
    fn materialize_in_fingerprint(&self) -> bool {
        false
    }
    /// If this lazy function is a point-update wrapper (`[base EXCEPT ![k] = v]`),
    /// return `(base, key, val)` without forcing its domain.
    fn except_parts(&self) -> Option<(&Arc<dyn LazyFcn>, &Value, &Value)> {
        None
    }
}

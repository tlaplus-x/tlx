//! Shared memo tables of equivalent host regions: two regions
//! whose results are the same function of the same memo key share one
//! memo node, so a value computed by one region (say, `Partitions(I, p,
//! seq)` in an action) is a hit for the other (the same computation in a
//! liveness transition predicate).
//!
//! Two memoizable regions are equivalent if their keys are laid out alike
//! (same input representations, same state variables read, current state
//! present in both or neither) and their expressions are the same up to a
//! consistent renaming of temps (a bijection that preserves the temps'
//! types and maps the inputs positionally), with interpreter fallbacks of
//! the same HIR node (by identity) in environments that bind the same
//! locals to equal values (`Env::same_bindings`). Memoizable regions are
//! pure, so such regions compute the same value from the same key wherever
//! they are called; errors are not memoized, so an error message (which
//! names the source position) is always the region's own.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use tlx_sema::Program;

use super::mixed::{Region, RegionCtx};
use crate::ir::{Deferred, Expr, ExprKind, Temp, Ty};

/// Per region, the region whose memo node it uses: the first of its
/// equivalence class (itself if it is not memoizable).
pub(crate) fn memo_classes(regions: &[Region], memo_ok: &[bool], s1_reads: &[Option<Vec<u32>>], prog: &Program) -> Vec<u32> {
    let mut classes: Vec<u32> = (0..regions.len() as u32).collect();
    // Candidates by a hash of what equivalence preserves; each bucket
    // holds the representatives of its classes.
    let mut buckets: HashMap<u64, Vec<u32>> = HashMap::new();
    for (rid, r) in regions.iter().enumerate() {
        if !memo_ok[rid] {
            continue;
        }
        let mut h = std::collections::hash_map::DefaultHasher::new();
        key_layout(r, &s1_reads[rid]).hash(&mut h);
        skeleton(&r.expr, &mut h);
        let reps = buckets.entry(h.finish()).or_default();
        match reps.iter().find(|&&q| equivalent(&regions[q as usize], r, &s1_reads[q as usize], &s1_reads[rid], prog)) {
            Some(&q) => classes[rid] = q,
            None => reps.push(rid as u32),
        }
    }
    classes
}

/// What lays out a region's memo key (besides its inputs' types): whether
/// it has a current state, the variables it reads, and whether it is
/// inside `ENABLED`.
fn key_layout<'a>(r: &'a Region, s1_reads: &'a Option<Vec<u32>>) -> (bool, bool, &'a Option<super::mixed::Reads>, &'a Option<Vec<u32>>) {
    (r.ctx == RegionCtx::Init, r.info.enabled, &r.info.reads, s1_reads)
}

/// Feed the node kinds and types of `e` to `h` (invariant under temp
/// renaming), and the identity of interpreter fallbacks.
fn skeleton(e: &Expr, h: &mut impl Hasher) {
    std::mem::discriminant(&*e.kind).hash(h);
    e.ty.hash(h);
    if let ExprKind::Interp { expr, .. } = &*e.kind {
        (Arc::as_ptr(&expr.kind) as usize).hash(h);
    }
    e.for_each_child(&mut |c| skeleton(c, h));
}

/// Whether `a` and `b` (expressions sharing the same `temps` table) are
/// structurally equal when free `Temp(x)` in `a` corresponds to `Temp(y)` in
/// `b` (neither appearing free on the opposite side) and every other free temp
/// maps to itself, up to alpha-renaming of inner binders (`Let`, quantifiers,
/// filters, etc.).
pub(crate) fn expr_alpha_eq(a: &Expr, b: &Expr, x: Temp, y: Temp, temps: &[Ty], prog: &Program) -> bool {
    let mut m = Renaming { ta: temps, tb: temps, ab: HashMap::new(), ba: HashMap::new(), prog, identity_free: true };
    m.with_bind(x, y, |m| m.expr(a, b))
}

/// Whether regions `a` and `b` (both memoizable) compute the same value
/// from the same memo key.
fn equivalent(a: &Region, b: &Region, a_s1: &Option<Vec<u32>>, b_s1: &Option<Vec<u32>>, prog: &Program) -> bool {
    if key_layout(a, a_s1) != key_layout(b, b_s1) || a.inputs.len() != b.inputs.len() {
        return false;
    }
    // A region that reads the next state sees the variables assigned at
    // its call site.
    if a_s1.as_ref().is_some_and(|v| !v.is_empty()) && (a.ctx != b.ctx || a.assigned != b.assigned) {
        return false;
    }
    let mut m = Renaming { ta: &a.temps, tb: &b.temps, ab: HashMap::new(), ba: HashMap::new(), prog, identity_free: false };
    a.inputs.iter().zip(&b.inputs).all(|(&x, &y)| m.bind(x, y)) && m.expr(&a.expr, &b.expr)
}

/// A bijection between the temps of two expressions, built while comparing
/// them. When `identity_free` is set, free temps outside the current mapping
/// match themselves (for comparing two subexpressions in the same scope).
struct Renaming<'a> {
    ta: &'a [Ty],
    tb: &'a [Ty],
    ab: HashMap<Temp, Temp>,
    ba: HashMap<Temp, Temp>,
    prog: &'a Program,
    identity_free: bool,
}

impl Renaming<'_> {
    /// Map `x` to `y` (a region input): consistent with the mapping so far,
    /// and of the same type.
    fn bind(&mut self, x: Temp, y: Temp) -> bool {
        match (self.ab.get(&x), self.ba.get(&y)) {
            (Some(&y2), Some(&x2)) => y2 == y && x2 == x,
            (None, None) => {
                let same = matches!((self.ta.get(x as usize), self.tb.get(y as usize)), (Some(s), Some(t)) if s == t);
                if same {
                    self.ab.insert(x, y);
                    self.ba.insert(y, x);
                }
                same
            }
            _ => false,
        }
    }

    /// Scoped binder mapping: pair `x` with `y` for the duration of `body`
    /// and restore on exit so sibling scopes may reuse temps independently.
    fn with_bind(&mut self, x: Temp, y: Temp, body: impl FnOnce(&mut Self) -> bool) -> bool {
        if self.ab.contains_key(&x) || self.ba.contains_key(&y) {
            return false;
        }
        let same = matches!((self.ta.get(x as usize), self.tb.get(y as usize)), (Some(s), Some(t)) if s == t);
        if !same {
            return false;
        }
        self.ab.insert(x, y);
        self.ba.insert(y, x);
        let ok = body(self);
        self.ab.remove(&x);
        self.ba.remove(&y);
        ok
    }

    /// A temp read: mapped by the active bijection, or identical free temp
    /// when comparing within one scope.
    fn temp(&self, x: Temp, y: Temp) -> bool {
        match (self.ab.get(&x), self.ba.get(&y)) {
            (Some(&y2), Some(&x2)) => y2 == y && x2 == x,
            (None, None) => self.identity_free && x == y,
            _ => false,
        }
    }

    fn expr(&mut self, a: &Expr, b: &Expr) -> bool {
        use ExprKind::*;
        if let Some(eq) = crate::ir::eq::same_binder_free(a, b, |x, y| self.expr(x, y)) {
            return eq;
        }
        match (&*a.kind, &*b.kind) {
            (Const(x), Const(y)) => same_constant(x, y),
            (Temp(x), Temp(y)) => self.temp(*x, *y),
            (Exists { bind: t, set: x1, body: x2 }, Exists { bind: u, set: y1, body: y2 })
            | (Forall { bind: t, set: x1, body: x2 }, Forall { bind: u, set: y1, body: y2 })
            | (Choose { bind: t, set: x1, body: x2 }, Choose { bind: u, set: y1, body: y2 })
            | (Let { temp: t, value: x1, body: x2 }, Let { temp: u, value: y1, body: y2 })
            | (Filter { bind: t, set: x1, pred: x2 }, Filter { bind: u, set: y1, pred: y2 })
            | (Collect { bind: t, set: x1, elem: x2 }, Collect { bind: u, set: y1, elem: y2 })
            | (UnionFold { bind: t, set: x1, body: x2 }, UnionFold { bind: u, set: y1, body: y2 }) => {
                self.expr(x1, y1) && self.with_bind(*t, *u, |m| m.expr(x2, y2))
            }
            (Fold { product: p, bind: t, set: x1, body: x2 }, Fold { product: q, bind: u, set: y1, body: y2 }) => {
                p == q && self.expr(x1, y1) && self.with_bind(*t, *u, |m| m.expr(x2, y2))
            }
            (IterFold { acc: a1, init: i1, bind: t, set: x1, body: x2 }, IterFold { acc: a2, init: i2, bind: u, set: y1, body: y2 }) => {
                self.expr(i1, i2) && self.expr(x1, y1) && self.with_bind(*a1, *a2, |m| m.with_bind(*t, *u, |m| m.expr(x2, y2)))
            }
            (MapSet { bind: t, set: x1, elem: x2, cond: x3 }, MapSet { bind: u, set: y1, elem: y2, cond: y3 }) => {
                self.expr(x1, y1)
                    && self.with_bind(*t, *u, |m| {
                        m.expr(x2, y2)
                            && match (x3, y3) {
                                (None, None) => true,
                                (Some(x), Some(y)) => m.expr(x, y),
                                _ => false,
                            }
                    })
            }
            (SeqFilter { bind: t, seq: x1, pred: x2, slot: w }, SeqFilter { bind: u, seq: y1, pred: y2, slot: v }) => {
                w == v && self.expr(x1, y1) && self.with_bind(*t, *u, |m| m.expr(x2, y2))
            }
            (
                MapBuild { bind: t, set: x1, rank: x2, value: x3, witness: w1 },
                MapBuild { bind: u, set: y1, rank: y2, value: y3, witness: w2 },
            )
            | (
                SortedMapBuild { bind: t, set: x1, key: x2, value: x3, witness: w1 },
                SortedMapBuild { bind: u, set: y1, key: y2, value: y3, witness: w2 },
            ) => w1 == w2 && self.expr(x1, y1) && self.with_bind(*t, *u, |m| m.expr(x2, y2) && m.expr(x3, y3)),
            (Interp { expr: x, binds: xb, deferred: xd, env: xe }, Interp { expr: y, binds: yb, deferred: yd, env: ye }) => {
                Arc::ptr_eq(&x.kind, &y.kind)
                    && x.span == y.span
                    && xb.len() == yb.len()
                    && xb.iter().zip(yb).all(|((l, x), (k, y))| l == k && self.expr(x, y))
                    && xd.len() == yd.len()
                    && xd.iter().zip(yd).all(|(x, y)| same_deferred(x, y))
                    && xe.same_bindings(ye, self.prog)
            }
            // `Enabled` (its statement tree is not compared: a region with one has no twin).
            (Enabled(_), Enabled(_)) => false,
            _ => unreachable!("same_binder_free already handled all other variants and mismatches"),
        }
    }
}

/// The same call-by-name or operator argument (by HIR node identity).
fn same_deferred(x: &Deferred, y: &Deferred) -> bool {
    match (x, y) {
        (Deferred::Thunk(l, a), Deferred::Thunk(k, b)) | (Deferred::Once(l, a), Deferred::Once(k, b)) => {
            l == k && Arc::ptr_eq(&a.kind, &b.kind)
        }
        (Deferred::Lambda(l, p, a), Deferred::Lambda(k, q, b)) => l == k && p == q && Arc::ptr_eq(&a.kind, &b.kind),
        (Deferred::OpRef(l, a), Deferred::OpRef(k, b)) => l == k && a == b,
        _ => false,
    }
}

/// Extensional equality discards lookup witnesses, including nested FcnDom.
/// Reuse the memo key's exact representation policy without forcing lazy values.
fn same_constant(x: &tlx_value::Value, y: &tlx_value::Value) -> bool {
    let (mut a, mut b) = (Vec::new(), Vec::new());
    crate::exec::memo::push_value(x, &mut a) && crate::exec::memo::push_value(y, &mut b) && a == b
}

#[cfg(test)]
mod tests {
    use super::same_constant;
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    use tlx_value::{lazy::LazyFcn, Value};

    #[derive(Debug)]
    struct Effect(Arc<AtomicUsize>);
    impl LazyFcn for Effect {
        fn domain(&self) -> tlx_value::Result<Value> {
            self.0.fetch_add(1, Ordering::Relaxed);
            Ok(Value::Interval(0, 0))
        }
        fn apply(&self, _: &Value) -> tlx_value::Result<Value> {
            self.0.fetch_add(1, Ordering::Relaxed);
            Ok(Value::Int(7))
        }
    }

    #[test]
    fn constant_equivalence_does_not_force_lazy_values() {
        let calls = Arc::new(AtomicUsize::new(0));
        let a = Value::tuple(vec![Value::LazyFcn(Arc::new(Effect(calls.clone())))]);
        let b = Value::tuple(vec![Value::LazyFcn(Arc::new(Effect(calls.clone())))]);
        assert!(!same_constant(&a, &b));
        assert_eq!(calls.load(Ordering::Relaxed), 0);
    }
}

//! Lazily evaluated values that need the interpreter: functions over
//! infinite domains, recursive function definitions, and filters over
//! infinite sets.
//!
//! Submodules separate memoization and `cache_mem` registration (`memo.rs`),
//! lazy/recursive function values (`fcn.rs`), and filtered lazy sets
//! (`filter_set.rs`).

mod fcn;
mod filter_set;
mod memo;
#[cfg(test)]
mod tests;

use std::sync::{Arc, Mutex, Weak};

use tlx_base::hash::FxMap;
use tlx_value::{ops, LazyFcn, LazySet, Sym, Value, ValueError};

use crate::error::EvalError;
use crate::interp::Interp;

pub(crate) use fcn::{ConstLazyEntry, LambdaFcn, RecursiveFcn};
pub(crate) use filter_set::lazy_filter;
use filter_set::{FilterSet, FilterSetCore};
pub(crate) use memo::LazyMemoRegistry;

pub(super) fn verr(e: EvalError) -> ValueError {
    e.into()
}

/// Interpreter ownership handle held by a [`LambdaFcn`], [`RecursiveFcn`], or
/// [`FilterSet`].
///
/// External values returned from evaluation hold `Strong(Arc<Interp>)` so a
/// caller can drop its own `Arc<Interp>` and still evaluate the returned
/// value. Copies stored inside `Interp`-owned storage (`TlcCache`, `LazyMemo`,
/// `memo::TABLE`, `main_registers`, `worker_regs`, or TLS `REGISTERS`) are
/// cloned selectively with `Weak(Weak<Interp>)` via
/// [`LazyHandleRegistry::detach_value`], leaving all unrelated external values
/// untouched while preventing strong `Interp -> storage -> lazy value ->
/// Interp` ownership cycles (`CODE-12`, `CODE-15`).
#[derive(Clone)]
pub(super) enum InterpRef {
    Strong(Arc<Interp>),
    Weak(Weak<Interp>),
}

impl InterpRef {
    pub(super) fn upgrade(&self, what: &str) -> tlx_value::Result<Arc<Interp>> {
        match self {
            Self::Strong(ip) => Ok(Arc::clone(ip)),
            Self::Weak(w) => w.upgrade().ok_or_else(|| ValueError::new(format!("{what} evaluated after its interpreter was dropped"))),
        }
    }

    pub(super) fn downgrade(&self) -> Self {
        match self {
            Self::Strong(ip) => Self::Weak(Arc::downgrade(ip)),
            Self::Weak(w) => Self::Weak(w.clone()),
        }
    }

    pub(super) fn is_strong(&self) -> bool {
        matches!(self, Self::Strong(_))
    }
}

struct PairEntry<T: ?Sized> {
    this: Weak<T>,
    counterpart: Weak<T>,
    is_detached: bool,
}

/// Weak, ABA-safe (`CODE-11`) directional counterpart cache for `Arc<T>` nodes
/// transformed by [`LazyHandleRegistry::detach_value`] /
/// [`LazyHandleRegistry::reattach_value`].
///
/// Holds zero strong references while preserving DAG sharing and `Arc::ptr_eq`
/// identity across both single transformations and repeated memo/register
/// reads so shared trees stay linear instead of expanding exponentially.
/// Pruned under `cache_mem::shrink()` (and on capacity growth) so expired
/// `Weak` handles never pin large dead `Arc<[Value]>` backing allocations.
struct PairCache<T: ?Sized>(FxMap<usize, PairEntry<T>>);

impl<T: ?Sized> Default for PairCache<T> {
    fn default() -> Self {
        Self(FxMap::default())
    }
}

impl<T: ?Sized> PairCache<T> {
    #[inline]
    fn key(arc: &Arc<T>) -> usize {
        Arc::as_ptr(arc) as *const () as usize
    }

    fn get_target(&self, arc: &Arc<T>, detach: bool) -> Option<Arc<T>> {
        let entry = self.0.get(&Self::key(arc))?;
        let live = entry.this.upgrade()?;
        if !std::ptr::eq(Arc::as_ptr(&live) as *const (), Arc::as_ptr(arc) as *const ()) {
            return None;
        }
        if entry.is_detached == detach {
            Some(live)
        } else {
            entry.counterpart.upgrade()
        }
    }

    /// Remove every entry whose own allocation OR counterpart allocation has
    /// expired (`strong_count() == 0`), releasing all dead `Weak` handles so
    /// backing `Arc<[T]>` allocations are freed immediately while keeping
    /// every live pair intact for DAG sharing.
    fn prune_dead(&mut self) -> bool {
        let before = self.0.len();
        self.0.retain(|_, e| e.this.strong_count() > 0 && e.counterpart.strong_count() > 0);
        let shrank = self.0.len() < before;
        if self.0.is_empty() && self.0.capacity() > 0 {
            self.0 = FxMap::default();
        }
        shrank
    }

    #[cfg(test)]
    fn counts(&self) -> (usize, usize) {
        let dead = self.0.values().filter(|e| e.this.strong_count() == 0 || e.counterpart.strong_count() == 0).count();
        (self.0.len(), dead)
    }

    fn record_pair(&mut self, orig: &Arc<T>, out: &Arc<T>, detach: bool, orig_is_counterpart: bool) {
        if self.0.len() >= self.0.capacity() {
            self.prune_dead();
        }
        if !orig_is_counterpart {
            return;
        }
        let (det, att) = if detach { (out, orig) } else { (orig, out) };
        let det_w = Arc::downgrade(det);
        let att_w = Arc::downgrade(att);
        self.0.insert(Self::key(det), PairEntry { this: det_w.clone(), counterpart: att_w.clone(), is_detached: true });
        self.0.insert(Self::key(att), PairEntry { this: att_w, counterpart: det_w, is_detached: false });
    }
}

#[derive(Default)]
struct HandleMaps {
    lambdas: FxMap<usize, Weak<LambdaFcn>>,
    recursives: FxMap<usize, Weak<RecursiveFcn>>,
    filter_cores: FxMap<usize, (Weak<LazySet>, Weak<FilterSetCore>)>,
    lazy_fcns: PairCache<dyn LazyFcn>,
    lazy_sets: PairCache<LazySet>,
    tuples: PairCache<[Value]>,
    sets: PairCache<[Value]>,
    records: PairCache<[(Sym, Value)]>,
    fcns: PairCache<[(Value, Value)]>,
}

/// Per-interpreter weak registry of live lazy values (`LambdaFcn`,
/// `RecursiveFcn`, `FilterSet`, and `ExceptFcn` wrappers) keyed by data
/// address with `Weak` liveness and pointer verification (`CODE-11`).
///
/// Enables selective, DAG-preserving per-value detaching (`Strong -> Weak`)
/// before storing a `Value` in `Interp`-owned caches or registers and
/// re-attaching (`Weak -> Strong`) on read without weakening unrelated
/// external values or expanding shared DAGs.
#[derive(Default)]
pub(crate) struct LazyHandleRegistry(Mutex<HandleMaps>);

enum TransformMode<'a> {
    Detach,
    Attach(&'a Arc<Interp>),
}

impl TransformMode<'_> {
    #[inline]
    fn is_detach(&self) -> bool {
        matches!(self, Self::Detach)
    }

    fn interp_ref(&self, existing: &InterpRef) -> InterpRef {
        match self {
            Self::Detach => existing.downgrade(),
            Self::Attach(ip) => InterpRef::Strong(Arc::clone(ip)),
        }
    }

    fn filter_ref(&self, weak_ip: &Weak<Interp>) -> InterpRef {
        match self {
            Self::Detach => InterpRef::Weak(weak_ip.clone()),
            Self::Attach(ip) => InterpRef::Strong(Arc::clone(ip)),
        }
    }
}

impl LazyHandleRegistry {
    fn register_lambda(&self, fcn: &Arc<LambdaFcn>) {
        let key = Arc::as_ptr(fcn) as *const () as usize;
        let mut maps = self.0.lock().unwrap_or_else(|e| e.into_inner());
        if maps.lambdas.len() >= maps.lambdas.capacity() {
            maps.lambdas.retain(|_, w| w.strong_count() > 0);
        }
        maps.lambdas.insert(key, Arc::downgrade(fcn));
    }

    fn register_recursive(&self, fcn: &Arc<RecursiveFcn>) {
        let key = Arc::as_ptr(fcn) as *const () as usize;
        let mut maps = self.0.lock().unwrap_or_else(|e| e.into_inner());
        if maps.recursives.len() >= maps.recursives.capacity() {
            maps.recursives.retain(|_, w| w.strong_count() > 0);
        }
        maps.recursives.insert(key, Arc::downgrade(fcn));
    }

    fn register_filter(&self, set: &Arc<LazySet>, core: &Arc<FilterSetCore>) {
        let key = Arc::as_ptr(set) as usize;
        let mut maps = self.0.lock().unwrap_or_else(|e| e.into_inner());
        if maps.filter_cores.len() >= maps.filter_cores.capacity() {
            maps.filter_cores.retain(|_, (ws, wc)| ws.strong_count() > 0 && wc.strong_count() > 0);
        }
        maps.filter_cores.insert(key, (Arc::downgrade(set), Arc::downgrade(core)));
    }

    /// Reclaim all expired `Weak` entries and expired counterpart references
    /// across the handle maps and every [`PairCache`], freeing dead backing
    /// `Arc<[Value]>` allocations while preserving every live pair for DAG
    /// sharing. Returns whether any expired entry was removed.
    pub(crate) fn prune_dead(&self) -> bool {
        let mut maps = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let mut shrank = false;

        let before = maps.lambdas.len();
        maps.lambdas.retain(|_, w| w.strong_count() > 0);
        shrank |= maps.lambdas.len() < before;
        if maps.lambdas.is_empty() && maps.lambdas.capacity() > 0 {
            maps.lambdas = FxMap::default();
        }

        let before = maps.recursives.len();
        maps.recursives.retain(|_, w| w.strong_count() > 0);
        shrank |= maps.recursives.len() < before;
        if maps.recursives.is_empty() && maps.recursives.capacity() > 0 {
            maps.recursives = FxMap::default();
        }

        let before = maps.filter_cores.len();
        maps.filter_cores.retain(|_, (ws, wc)| ws.strong_count() > 0 && wc.strong_count() > 0);
        shrank |= maps.filter_cores.len() < before;
        if maps.filter_cores.is_empty() && maps.filter_cores.capacity() > 0 {
            maps.filter_cores = FxMap::default();
        }

        shrank |= maps.lazy_fcns.prune_dead();
        shrank |= maps.lazy_sets.prune_dead();
        shrank |= maps.tuples.prune_dead();
        shrank |= maps.sets.prune_dead();
        shrank |= maps.records.prune_dead();
        shrank |= maps.fcns.prune_dead();
        shrank
    }

    #[cfg(test)]
    pub(crate) fn pair_cache_counts(&self) -> (usize, usize) {
        let maps = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let parts = [
            maps.lazy_fcns.counts(),
            maps.lazy_sets.counts(),
            maps.tuples.counts(),
            maps.sets.counts(),
            maps.records.counts(),
            maps.fcns.counts(),
        ];
        parts.into_iter().fold((0, 0), |(t, d), (pt, pd)| (t + pt, d + pd))
    }

    /// Return a copy of `v` whose lazy callables owned by this interpreter hold
    /// `Weak<Interp>` instead of `Arc<Interp>` so storing it in `TlcCache`,
    /// `LazyMemo`, `memo::TABLE`, or `REGISTERS` / `main_registers` /
    /// `worker_regs` cannot form a strong reference cycle. Fast-paths non-lazy
    /// values in O(1) and preserves DAG sharing across repeated sub-values.
    pub(crate) fn detach_value(&self, v: Value) -> Value {
        if !v.has_lazy_callable() {
            return v;
        }
        self.transform_value(&v, &TransformMode::Detach)
    }

    /// Re-attach `Strong(Arc<Interp>)` to any detached lazy callables inside
    /// `v` when returning a value from interpreter-owned caches or registers.
    /// Fast-paths non-lazy values in O(1) and preserves DAG sharing and
    /// `Arc::ptr_eq` identity across repeated reads.
    pub(crate) fn reattach_value(&self, ip: &Arc<Interp>, v: Value) -> Value {
        if !v.has_lazy_callable() {
            return v;
        }
        self.transform_value(&v, &TransformMode::Attach(ip))
    }

    fn transform_value(&self, v: &Value, mode: &TransformMode<'_>) -> Value {
        if !v.has_lazy_callable() {
            return v.clone();
        }
        let detach = mode.is_detach();
        match v {
            Value::Set(es) => {
                if let Some(hit) = self.0.lock().unwrap_or_else(|e| e.into_inner()).sets.get_target(es, detach) {
                    return Value::Set(hit);
                }
                let out: Arc<[Value]> = es.iter().map(|e| self.transform_value(e, mode)).collect();
                self.0.lock().unwrap_or_else(|e| e.into_inner()).sets.record_pair(es, &out, detach, true);
                Value::Set(out)
            }
            Value::Tuple(es) => {
                if let Some(hit) = self.0.lock().unwrap_or_else(|e| e.into_inner()).tuples.get_target(es, detach) {
                    return Value::Tuple(hit);
                }
                let out: Arc<[Value]> = es.iter().map(|e| self.transform_value(e, mode)).collect();
                self.0.lock().unwrap_or_else(|e| e.into_inner()).tuples.record_pair(es, &out, detach, true);
                Value::Tuple(out)
            }
            Value::Record(fs) => {
                if let Some(hit) = self.0.lock().unwrap_or_else(|e| e.into_inner()).records.get_target(fs, detach) {
                    return Value::Record(hit);
                }
                let out: Arc<[(Sym, Value)]> = fs.iter().map(|(k, e)| (*k, self.transform_value(e, mode))).collect();
                self.0.lock().unwrap_or_else(|e| e.into_inner()).records.record_pair(fs, &out, detach, true);
                Value::Record(out)
            }
            Value::Fcn(ps, d) => {
                if let Some(hit) = self.0.lock().unwrap_or_else(|e| e.into_inner()).fcns.get_target(ps, detach) {
                    return Value::Fcn(hit, *d);
                }
                let out: Arc<[(Value, Value)]> =
                    ps.iter().map(|(k, e)| (self.transform_value(k, mode), self.transform_value(e, mode))).collect();
                self.0.lock().unwrap_or_else(|e| e.into_inner()).fcns.record_pair(ps, &out, detach, true);
                Value::Fcn(out, *d)
            }
            Value::LazySet(s) => Value::LazySet(self.transform_lazy_set(s, mode)),
            Value::LazyFcn(f) => Value::LazyFcn(self.transform_lazy_fcn(f, mode)),
            _ => v.clone(),
        }
    }

    fn transform_lazy_set(&self, s: &Arc<LazySet>, mode: &TransformMode<'_>) -> Arc<LazySet> {
        let detach = mode.is_detach();
        if let Some(hit) = self.0.lock().unwrap_or_else(|e| e.into_inner()).lazy_sets.get_target(s, detach) {
            return hit;
        }
        let rebuilt = match &**s {
            LazySet::Custom(_) => {
                let key = Arc::as_ptr(s) as usize;
                let core = {
                    let maps = self.0.lock().unwrap_or_else(|e| e.into_inner());
                    maps.filter_cores.get(&key).and_then(|(ws, wc)| {
                        let live_set = ws.upgrade()?;
                        Arc::ptr_eq(&live_set, s).then(|| wc.upgrade()).flatten()
                    })
                };
                let Some(core) = core else {
                    return Arc::clone(s);
                };
                let ip_ref = mode.filter_ref(&core.weak_ip);
                let new_core = if core.base.has_lazy_callable() || core.env.has_lazy_callable() || core.snap.has_lazy_callable() {
                    let map_v = |v: &Value| self.transform_value(v, mode);
                    Arc::new(core.clone_with_values(
                        self.transform_value(&core.base, mode),
                        core.env.map_values(&map_v),
                        core.snap.map_values(&map_v),
                    ))
                } else {
                    core
                };
                let arc_set = Arc::new(LazySet::Custom(Box::new(FilterSet::from_core(ip_ref, Arc::clone(&new_core)))));
                self.register_filter(&arc_set, &new_core);
                arc_set
            }
            LazySet::Enum(es) => Arc::new(LazySet::Enum(es.iter().map(|e| self.transform_value(e, mode)).collect())),
            LazySet::Subset(a) => Arc::new(LazySet::Subset(self.transform_value(a, mode))),
            LazySet::KSubset(k, a) => Arc::new(LazySet::KSubset(*k, self.transform_value(a, mode))),
            LazySet::FcnSet(a, b) => Arc::new(LazySet::FcnSet(self.transform_value(a, mode), self.transform_value(b, mode))),
            LazySet::Product(es) => Arc::new(LazySet::Product(es.iter().map(|e| self.transform_value(e, mode)).collect())),
            LazySet::RecordSet(fs) => Arc::new(LazySet::RecordSet(fs.iter().map(|(k, e)| (*k, self.transform_value(e, mode))).collect())),
            LazySet::Seq(a) => Arc::new(LazySet::Seq(self.transform_value(a, mode))),
            LazySet::Union(a) => Arc::new(LazySet::Union(self.transform_value(a, mode))),
            LazySet::Cup(a, b) => Arc::new(LazySet::Cup(self.transform_value(a, mode), self.transform_value(b, mode))),
            LazySet::Cap(a, b) => Arc::new(LazySet::Cap(self.transform_value(a, mode), self.transform_value(b, mode))),
            LazySet::Diff(a, b) => Arc::new(LazySet::Diff(self.transform_value(a, mode), self.transform_value(b, mode))),
            LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any => return Arc::clone(s),
        };
        self.0.lock().unwrap_or_else(|e| e.into_inner()).lazy_sets.record_pair(s, &rebuilt, detach, true);
        rebuilt
    }

    fn transform_lazy_fcn(&self, f: &Arc<dyn LazyFcn>, mode: &TransformMode<'_>) -> Arc<dyn LazyFcn> {
        let detach = mode.is_detach();
        if let Some(hit) = self.0.lock().unwrap_or_else(|e| e.into_inner()).lazy_fcns.get_target(f, detach) {
            return hit;
        }
        let key = Arc::as_ptr(f) as *const () as usize;
        let found_lambda = {
            let maps = self.0.lock().unwrap_or_else(|e| e.into_inner());
            maps.lambdas
                .get(&key)
                .and_then(Weak::upgrade)
                .filter(|cand| std::ptr::eq(Arc::as_ptr(cand) as *const (), Arc::as_ptr(f) as *const ()))
        };
        if let Some(lam) = found_lambda {
            let map_v = |v: &Value| self.transform_value(v, mode);
            let domain = self.transform_value(lam.domain_ref(), mode);
            let env = lam.env_ref().map_values(&map_v);
            let snap = lam.snap_ref().map_values(&map_v);
            let cloned = lam.clone_with_ref(mode.interp_ref(lam.interp_ref()), domain, env, snap);
            self.register_lambda(&cloned);
            let out: Arc<dyn LazyFcn> = cloned;
            let counterpart_ok = if detach { lam.interp_ref().is_strong() } else { !lam.interp_ref().is_strong() };
            self.0.lock().unwrap_or_else(|e| e.into_inner()).lazy_fcns.record_pair(f, &out, detach, counterpart_ok);
            return out;
        }
        let found_rec = {
            let maps = self.0.lock().unwrap_or_else(|e| e.into_inner());
            maps.recursives
                .get(&key)
                .and_then(Weak::upgrade)
                .filter(|cand| std::ptr::eq(Arc::as_ptr(cand) as *const (), Arc::as_ptr(f) as *const ()))
        };
        if let Some(rec) = found_rec {
            let map_v = |v: &Value| self.transform_value(v, mode);
            let domain = self.transform_value(rec.domain_ref(), mode);
            let env = rec.env.map_values(&map_v);
            let snap = rec.snap.map_values(&map_v);
            let cloned = rec.clone_with_ref(mode.interp_ref(rec.interp_ref()), domain, env, snap);
            self.register_recursive(&cloned);
            let out: Arc<dyn LazyFcn> = cloned;
            let counterpart_ok = if detach { rec.interp_ref().is_strong() } else { !rec.interp_ref().is_strong() };
            self.0.lock().unwrap_or_else(|e| e.into_inner()).lazy_fcns.record_pair(f, &out, detach, counterpart_ok);
            return out;
        }
        if let Some((base, key_v, val_v)) = f.except_parts() {
            let new_base = self.transform_lazy_fcn(base, mode);
            let new_key = self.transform_value(key_v, mode);
            let new_val = self.transform_value(val_v, mode);
            let rebuilt = ops::wrap_except(new_base, new_key, new_val);
            self.0.lock().unwrap_or_else(|e| e.into_inner()).lazy_fcns.record_pair(f, &rebuilt, detach, true);
            return rebuilt;
        }
        Arc::clone(f)
    }
}

impl tlx_runtime::cache_mem::Shrinker for LazyHandleRegistry {
    fn shrink(&self) -> bool {
        self.prune_dead()
    }
}

//! Lazy set filters `{x \in S : P}` (`FilterSet`) with optional `seqfilter`
//! / `subsetfilter` pruning and `cache_mem`-shrinkable element memoization.

use std::fmt;
use std::sync::{Arc, OnceLock, Weak};

use tlx_sema::hir::*;
use tlx_value::{ops, CustomSet, LazySet, Value};

use crate::env::Env;
use crate::eval::{Ctx, Snap};
use crate::interp::Interp;
use crate::seqfilter::SeqPred;
use crate::subsetfilter::SubsetPred;

use super::memo::FilterMemoSlot;
use super::{verr, InterpRef};

/// Maximum elements a `FilterSet` caches after enumerating them under normal
/// operation, halved per Stage 1 memory-pressure shrink step
/// (`tlx_runtime::cache_mem::shrink_shift`) down to [`MIN_MEMO_ELEMS`].
const MAX_MEMO_ELEMS: usize = 1 << 17;
const MIN_MEMO_ELEMS: usize = 1 << 10;

#[inline]
fn max_memo_elems() -> usize {
    let shift = tlx_runtime::cache_mem::shrink_shift().min(usize::BITS - 1);
    (MAX_MEMO_ELEMS >> shift).max(MIN_MEMO_ELEMS)
}

/// Shared state of a [`FilterSet`] (sans strong `Arc<Interp>`), enabling
/// selective per-value detaching/re-attaching while sharing memoized elements
/// and compiled filter plans across detached and attached wrappers.
pub(super) struct FilterSetCore {
    pub(super) weak_ip: Weak<Interp>,
    pub(super) vars: BoundVars,
    pub(super) base: Value,
    pub(super) pred: Expr,
    pub(super) env: Env,
    pub(super) snap: Snap,
    /// Epoch-tagged, `cache_mem`-shrinkable slice of enumerated elements once
    /// an enumeration completed, when the predicate is deterministic and
    /// effect-free for its immutable snapshot and fits within
    /// `max_memo_elems()`. Registered lazily with `Interp::lazy_memos` on
    /// first population so Stage 1 memory pressure clears it synchronously.
    pub(super) memo: OnceLock<Arc<FilterMemoSlot>>,
    /// The predicate compiled for sets of sequences, if it can be decided
    /// on prefixes (`seqfilter`).
    pub(super) seq_pred: OnceLock<Option<SeqPred>>,
    /// The predicate compiled for powersets, if leading conjuncts can prune
    /// the subset domain (`subsetfilter`).
    pub(super) subset_pred: OnceLock<Option<SubsetPred>>,
}

impl FilterSetCore {
    pub(super) fn new(ip: &Arc<Interp>, vars: BoundVars, base: Value, pred: Expr, env: Env, snap: Snap) -> Self {
        Self {
            weak_ip: Arc::downgrade(ip),
            vars,
            base,
            pred,
            env,
            snap,
            memo: OnceLock::new(),
            seq_pred: OnceLock::new(),
            subset_pred: OnceLock::new(),
        }
    }

    pub(super) fn clone_with_values(&self, base: Value, env: Env, snap: Snap) -> Self {
        Self {
            weak_ip: self.weak_ip.clone(),
            vars: self.vars.clone(),
            base,
            pred: self.pred.clone(),
            env,
            snap,
            memo: OnceLock::new(),
            seq_pred: OnceLock::new(),
            subset_pred: OnceLock::new(),
        }
    }
}

/// `{x \in S : P}` over a set S that is not enumerated (e.g. infinite, or a
/// set of records).
///
/// External instances hold `InterpRef::Strong(Arc<Interp>)`; copies stored in
/// `Interp`-owned caches or registers are cloned selectively with
/// `InterpRef::Weak(Weak<Interp>)` via `Interp::lazy_handles` (`CODE-12`,
/// `CODE-15`).
pub(super) struct FilterSet {
    ip: InterpRef,
    pub(super) core: Arc<FilterSetCore>,
}

/// The elements of a `FilterSet`'s base set, with its sets of sequences
/// filtered on prefixes (`SeqPred::filter`); `visit(x, known)` visits an
/// element whose membership is `known` (else evaluates the predicate).
struct SeqVisitor<'a> {
    ip: &'a Interp,
    pred: &'a SeqPred,
    visit: &'a mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
}

impl ops::SeqsVisitor for SeqVisitor<'_> {
    fn elem(&mut self, v: Value) -> tlx_value::Result<bool> {
        (self.visit)(v, None)
    }

    fn seqs(&mut self, n: usize, range: &[Value]) -> tlx_value::Result<Option<bool>> {
        self.pred.filter(self.ip, n, range, self.visit)
    }
}

/// The elements of a `FilterSet`'s base set, with its powersets pruned by
/// leading subset constraints (`SubsetPred::filter`).
struct FilterSubsetVisitor<'a> {
    ip: &'a Arc<Interp>,
    env: &'a Env,
    cx: &'a Ctx<'a>,
    pred: &'a SubsetPred,
    visit: &'a mut dyn FnMut(Value, Option<bool>) -> tlx_value::Result<bool>,
}

impl ops::SubsetVisitor for FilterSubsetVisitor<'_> {
    fn elem(&mut self, v: Value) -> tlx_value::Result<bool> {
        (self.visit)(v, None)
    }

    fn subsets(&mut self, base: &ops::SubsetBase<'_>) -> tlx_value::Result<Option<bool>> {
        self.pred.filter(self.ip, self.env, self.cx, base, self.visit)
    }
}

impl fmt::Debug for FilterSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{x \\in {} : ...}}", self.core.base)
    }
}

impl FilterSet {
    pub(super) fn from_core(ip: InterpRef, core: Arc<FilterSetCore>) -> Self {
        Self { ip, core }
    }

    fn interp(&self) -> tlx_value::Result<Arc<Interp>> {
        self.ip.upgrade("lazy set filter")
    }

    fn can_memoize(&self, ip: &Interp, cx: &Ctx) -> bool {
        (ip.is_constant_in(&self.core.pred, &self.core.env) || ip.is_strictly_effect_free_in(&self.core.pred, &self.core.env))
            && !self.core.base.has_lazy_callable()
            && !ip.expr_or_state_has_lazy_callable(&self.core.pred, &self.core.env, cx)
    }

    fn get_memo(&self) -> Option<Arc<[Value]>> {
        self.core.memo.get()?.get(tlx_runtime::cache_mem::epoch())
    }

    fn set_memo(&self, ip: &Interp, vals: Arc<[Value]>, epoch: u64) {
        let slot = self.core.memo.get_or_init(|| {
            let slot = Arc::new(FilterMemoSlot::default());
            ip.lazy_memos.register_filter(&slot);
            slot
        });
        slot.set(epoch, vals);
    }

    #[cfg(test)]
    pub(super) fn has_memo(&self) -> bool {
        self.core.memo.get().is_some_and(|slot| slot.is_populated())
    }
}

impl CustomSet for FilterSet {
    fn contains(&self, v: &Value) -> tlx_value::Result<bool> {
        if !ops::member(v, &self.core.base)? {
            return Ok(false);
        }
        let ip = self.interp()?;
        let env = ip.bind_bound_vars(&self.core.vars, v.clone(), &self.core.env).map_err(verr)?;
        ip.eval_bool(&self.core.pred, &env, &self.core.snap.ctx()).map_err(verr)
    }

    /// TLC's SetPredValue.isFinite: finite if the base set is, else an
    /// error (the filtered set may be finite or not).
    fn is_finite(&self) -> tlx_value::Result<bool> {
        if self.get_memo().is_some() || ops::is_finite_set(&self.core.base)? {
            return Ok(true);
        }
        Err(tlx_value::ValueError::new(format!(
            "Attempted to check if expression of form {{x \\in S : p(x)}} is a finite set, but cannot check if S:\n{}\nis finite.",
            self.core.base
        )))
    }

    /// TLC's SetPredValue enumerates its base set if that is `Enumerable`
    /// (with the base's error), and otherwise refuses.
    fn not_enumerable(&self, _: &Value) -> tlx_value::ValueError {
        if ops::is_enumerable(&self.core.base) {
            if let Err(e) = ops::check_enumerable(&self.core.base) {
                return e;
            }
        }
        tlx_value::ValueError::new(format!("Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable", self.core.base))
    }

    fn prepare_enumerable(&self, _shown: &Value) -> tlx_value::Result<Option<ops::PreparedEnum>> {
        if self.get_memo().is_some() {
            return Ok(None);
        }
        if !ops::is_enumerable(&self.core.base) {
            return Err(tlx_value::ValueError::new(format!(
                "Attempted to enumerate {{ x \\in S : p(x) }} when S:\n{}\nis not enumerable",
                self.core.base
            )));
        }
        Ok(Some(ops::prepare_enumerated(&self.core.base)?))
    }

    fn enumerate(&self) -> tlx_value::Result<Option<Vec<Value>>> {
        if let Some(m) = self.get_memo() {
            return Ok(Some(m.to_vec()));
        }
        if !ops::is_enumerable(&self.core.base) {
            return Ok(None);
        }
        let mut out = Vec::new();
        self.for_each(&mut |x| {
            out.push(x);
            Ok(true)
        })?;
        Ok(Some(out))
    }

    fn for_each(&self, f: &mut dyn FnMut(Value) -> tlx_value::Result<bool>) -> tlx_value::Result<Option<bool>> {
        if let Some(m) = self.get_memo() {
            for x in m.iter() {
                if !f(x.clone())? {
                    return Ok(Some(false));
                }
            }
            return Ok(Some(true));
        }
        if !ops::is_enumerable(&self.core.base) {
            return Ok(None);
        }
        let base = ops::prepare_enumerated(&self.core.base)?;
        self.for_each_prepared(&base, f)
    }

    fn pop_first_prepared(&self, base: &mut ops::PreparedEnum) -> tlx_value::Result<Option<Option<Value>>> {
        let ip = self.interp()?;
        let cx = self.core.snap.ctx();
        let can_narrow =
            !ip.paranoid && matches!(&self.core.base, Value::LazySet(l) if matches!(**l, LazySet::Subset(_) | LazySet::Union(_)));
        let subset_pred = if can_narrow {
            self.core.subset_pred.get_or_init(|| SubsetPred::compile(&ip, &self.core.vars, &self.core.pred, &self.core.env)).as_ref()
        } else {
            None
        };
        let mut active_narrow = None;
        loop {
            base.advance_empty_union_head()?;
            if !base.in_constrained_subset() {
                active_narrow = None;
            }
            if let Some(pred) = subset_pred {
                let narrowed = base.next_subset_base().and_then(|sub_base| pred.narrow(&ip, &self.core.env, &cx, &sub_base));
                if let Some(narrowed) = narrowed {
                    let empty = narrowed.state.is_empty();
                    base.constrain_next_subset(
                        narrowed.state.required.clone(),
                        narrowed.state.optional.clone(),
                        narrowed.state.min_card,
                        narrowed.state.max_card,
                    );
                    if empty {
                        continue;
                    }
                    active_narrow = Some((pred, narrowed));
                }
            }
            let Some(x) = base.pop_first()? else {
                return Ok(Some(None));
            };
            let keep = match &active_narrow {
                Some((pred, narrowed)) => pred.eval_remaining(narrowed, &x, &self.core.env, &ip, &cx).map_err(verr)?,
                None => {
                    let env = ip.bind_bound_vars(&self.core.vars, x.clone(), &self.core.env).map_err(verr)?;
                    ip.eval_bool(&self.core.pred, &env, &cx).map_err(verr)?
                }
            };
            if keep {
                return Ok(Some(Some(x)));
            }
        }
    }

    fn for_each_prepared(
        &self,
        base: &ops::PreparedEnum,
        f: &mut dyn FnMut(Value) -> tlx_value::Result<bool>,
    ) -> tlx_value::Result<Option<bool>> {
        let advanced = base.is_advanced();
        if !advanced {
            if let Some(m) = self.get_memo() {
                for x in m.iter() {
                    if !f(x.clone())? {
                        return Ok(Some(false));
                    }
                }
                return Ok(Some(true));
            }
        }
        let ip = self.interp()?;
        let cx = self.core.snap.ctx();
        let start_epoch = tlx_runtime::cache_mem::epoch();
        let max_elems = max_memo_elems();
        let mut kept = (!advanced && self.can_memoize(&ip, &cx)).then(Vec::new);
        let mut visit = |x: Value, known: Option<bool>| {
            let member = match known {
                Some(b) => b,
                None => {
                    let env = ip.bind_bound_vars(&self.core.vars, x.clone(), &self.core.env).map_err(verr)?;
                    ip.eval_bool(&self.core.pred, &env, &self.core.snap.ctx()).map_err(verr)?
                }
            };
            if member {
                if let Some(k) = &mut kept {
                    if k.len() < max_elems {
                        k.push(x.clone());
                    } else {
                        kept = None;
                    }
                }
                f(x)
            } else {
                Ok(true)
            }
        };
        let done = if ip.paranoid {
            // Under TLX_PARANOID=1, keep FilterSet on plain unpruned enumeration
            // so compiled execution is cross-checked against unpruned reference
            // semantics rather than seqfilter/subsetfilter fast paths.
            base.for_each(&mut |x| visit(x, None))?
        } else {
            match &self.core.base {
                Value::LazySet(l) if matches!(**l, LazySet::Subset(_)) => {
                    match self.core.subset_pred.get_or_init(|| SubsetPred::compile(&ip, &self.core.vars, &self.core.pred, &self.core.env)) {
                        Some(pred) => base.for_each_subsets(&mut FilterSubsetVisitor {
                            ip: &ip,
                            env: &self.core.env,
                            cx: &cx,
                            pred,
                            visit: &mut visit,
                        })?,
                        None => base.for_each(&mut |x| visit(x, None))?,
                    }
                }
                Value::LazySet(l) if matches!(**l, LazySet::FcnSet(..)) => {
                    match self.core.seq_pred.get_or_init(|| SeqPred::compile(&ip, &self.core.vars, &self.core.pred, &self.core.env)) {
                        Some(pred) => base.for_each_seqs(&mut SeqVisitor { ip: &ip, pred, visit: &mut visit })?,
                        None => base.for_each(&mut |x| visit(x, None))?,
                    }
                }
                Value::LazySet(l) if matches!(**l, LazySet::Union(_)) => {
                    if let Some(pred) =
                        self.core.seq_pred.get_or_init(|| SeqPred::compile(&ip, &self.core.vars, &self.core.pred, &self.core.env))
                    {
                        base.for_each_seqs(&mut SeqVisitor { ip: &ip, pred, visit: &mut visit })?
                    } else if let Some(pred) =
                        self.core.subset_pred.get_or_init(|| SubsetPred::compile(&ip, &self.core.vars, &self.core.pred, &self.core.env))
                    {
                        base.for_each_subsets(&mut FilterSubsetVisitor { ip: &ip, env: &self.core.env, cx: &cx, pred, visit: &mut visit })?
                    } else {
                        base.for_each(&mut |x| visit(x, None))?
                    }
                }
                _ => base.for_each(&mut |x| visit(x, None))?,
            }
        };
        if done {
            if let Some(k) = kept {
                if tlx_runtime::cache_mem::epoch() == start_epoch {
                    self.set_memo(&ip, k.into(), start_epoch);
                }
            }
        }
        Ok(Some(done))
    }

    fn diagnostic_routes(&self) -> &'static [&'static str] {
        let seq = self.core.seq_pred.get().is_some_and(Option::is_some);
        let subset = self.core.subset_pred.get().is_some_and(Option::is_some);
        match (seq, subset) {
            (true, false) => &["seqfilter"],
            (false, true) => &["subsetfilter"],
            (true, true) => &["seqfilter", "subsetfilter"],
            (false, false) => &[],
        }
    }
}

/// `{x \in S : P}` where S is not an enumerated set stays lazy, like TLC's
/// SetPredValue: membership tests S and P without enumerating S.
pub(crate) fn lazy_filter(ip: &Arc<Interp>, vars: &BoundVars, base: Value, pred: &Expr, env: &Env, cx: &Ctx) -> Value {
    let core = Arc::new(FilterSetCore::new(ip, vars.clone(), base, pred.clone(), env.clone(), Snap::of(cx)));
    let s = FilterSet::from_core(InterpRef::Strong(Arc::clone(ip)), Arc::clone(&core));
    let arc_set = Arc::new(LazySet::Custom(Box::new(s)));
    ip.lazy_handles.register_filter(&arc_set, &core);
    Value::LazySet(arc_set)
}

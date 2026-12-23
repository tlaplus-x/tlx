//! Closed pure constant-subexpression scanning, fuel-bounded evaluation, and
//! delegation to `Interp::eval` for `seqfilter`.
//!
//! Before calling `Interp::eval(e, &lit_env, &Ctx::NONE)` speculatively at
//! compile time (which runs before any sequence prefix is tested, including on
//! conjuncts guarded by an always-false prefix), every candidate subexpression
//! must pass:
//! 1. **Purity & closure (`ConstScan`)**: exhaustive HIR scan (delegating
//!    binder-scoped child recursion to `tlx_sema::visit::for_each_scoped_child`)
//!    confirming `e` depends only on known constant locals / external `LET`
//!    values (no `Seq`, `Slot`, state variables, volatile builtins, lazy
//!    callables, or string-creating ops) and does not suffer from
//!    recursion-shadowing mismatches.
//! 2. **Deterministic evaluation-step fuel & result-size bounding**:
//!    `Interp::eval_pure_with_fuel_used` runs `e` without lasting side effects
//!    under `MAX_CONST_WORK` per call (deducted from `MAX_CONST_TOTAL_WORK`
//!    across one `SeqPred::compile`), declining fuel-exhausted or speculative
//!    aborts cleanly (`ConstEval::NotConst`) and checking `bounded_val_work` on
//!    returned compound/lazy values so huge O(1)-constructed `LazySet`s never
//!    enter `Node::Lit`.

use std::cell::OnceCell;

use tlx_base::hash::FxMap;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{DefId, DefKind, ExceptKey, Expr, ExprKind as H, LocalId, OpRef};
use tlx_value::{LazySet, Value};

use crate::env::{let_cache_key, Binding, Env, LetCell, AT};
use crate::eval::same_rep;
use crate::interp::ConstVal;

use super::compile::{ArgConst, Compiler, ConstEval, Name, Scope, MAX_INLINE};

/// At most this many constant-subexpression delegations to `Interp::eval`
/// while compiling one predicate.
const MAX_CONST_EVALS: usize = 256;

/// At most this many HIR nodes visited while checking whether one subexpression
/// is a closed constant.
const MAX_CONST_SCAN: usize = 512;

/// At most this many evaluation-fuel steps in one delegated `Interp::eval`
/// call (also caps the structural size of a returned literal).
const MAX_CONST_WORK: usize = 4096;

/// At most this many cumulative evaluation-fuel / literal-work units across all
/// speculative constant evaluations in one `SeqPred::compile`.
pub(super) const MAX_CONST_TOTAL_WORK: usize = 16_384;

/// At most this many nested value layers walked by `bounded_val_work` /
/// `bounded_domain_info`.
const MAX_COST_DEPTH: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScanErr {
    NotConst,
    Error,
}

type ScanResult = Result<(), ScanErr>;

/// State accumulated while scanning a candidate constant subexpression for
/// purity and collecting the `Env` bindings required by `Interp::eval`.
#[derive(Default)]
struct ConstScan {
    steps: usize,
    /// `LET` definitions declared inside the scanned subexpression.
    local_defs: Vec<DefId>,
    /// External `LET` definitions already walked (guards against recursion).
    visited_ext_lets: Vec<DefId>,
    /// Nesting depth inside `ExprKind::Except` update values (where `@` is bound).
    in_except: usize,
    /// Free local values (plus `AT` if referenced outside an inner `EXCEPT`).
    locals: FxMap<LocalId, Value>,
    /// Cached values of external 0-ary `let_cacheable` `LET` definitions.
    let_vals: FxMap<DefId, Value>,
}

impl ConstScan {
    fn bind_value<K: Eq + std::hash::Hash>(map: &mut FxMap<K, Value>, k: K, v: Value) -> ScanResult {
        if v.has_lazy_callable() {
            return Err(ScanErr::NotConst);
        }
        if let Some(prev) = map.get(&k) {
            return if same_rep(prev, &v) { Ok(()) } else { Err(ScanErr::NotConst) };
        }
        map.insert(k, v);
        Ok(())
    }

    fn bind_local(&mut self, l: LocalId, v: Value) -> ScanResult {
        Self::bind_value(&mut self.locals, l, v)
    }

    fn bind_let(&mut self, d: DefId, v: Value) -> ScanResult {
        Self::bind_value(&mut self.let_vals, d, v)
    }

    fn into_env(self) -> Env {
        let mut entries: Vec<(LocalId, Binding)> = Vec::with_capacity(self.locals.len() + self.let_vals.len());
        entries.extend(self.locals.into_iter().map(|(l, v)| (l, Binding::Val(v))));
        entries.extend(self.let_vals.into_iter().map(|(d, v)| (let_cache_key(d), Binding::LetCache(LetCell::with_value(v)))));
        Env::default().bind_all(entries)
    }
}

/// Exact cardinality of a set value if it can be determined without enumerating
/// lazy sets and is at most `cap`, plus an upper bound on the structural size of
/// any individual element drawn from it; `None` if unknown, non-set, or `> cap`.
fn bounded_domain_info(v: &Value, cap: usize, depth: usize) -> Option<(usize, usize)> {
    if depth > MAX_COST_DEPTH {
        return None;
    }
    match v {
        Value::Set(es) => {
            if es.len() > cap {
                return None;
            }
            let mut max_elem = 1usize;
            for e in es.iter() {
                let sz = bounded_val_work(e, cap, depth + 1)?;
                max_elem = max_elem.max(sz);
            }
            Some((es.len(), max_elem))
        }
        Value::Interval(lo, hi) => {
            let len = (*hi as i128 - *lo as i128 + 1).max(0);
            (len <= cap as i128).then_some((len as usize, 1))
        }
        Value::LazySet(l) => bounded_lazy_domain_info(l, cap, depth),
        _ => None,
    }
}

fn bounded_cartesian_info<'a>(sets: impl Iterator<Item = &'a Value>, cap: usize, depth: usize) -> Option<(usize, usize)> {
    let mut prod = 1usize;
    let mut elem_sz = 1usize;
    for s in sets {
        let (n, esz) = bounded_domain_info(s, cap, depth + 1)?;
        prod = prod.checked_mul(n)?;
        elem_sz = elem_sz.checked_add(esz)?;
        if prod > cap || elem_sz > cap {
            return None;
        }
    }
    Some((prod, elem_sz))
}

fn bounded_lazy_domain_info(l: &LazySet, cap: usize, depth: usize) -> Option<(usize, usize)> {
    match l {
        LazySet::Subset(base) => {
            let (n, elem_sz) = bounded_domain_info(base, 30.min(cap), depth + 1)?;
            let sz = 1usize.checked_shl(n as u32)?;
            if sz > cap {
                return None;
            }
            let max_subset_work = n.checked_mul(elem_sz)?.checked_add(1)?;
            (max_subset_work <= cap).then_some((sz, max_subset_work))
        }
        LazySet::Product(sets) => bounded_cartesian_info(sets.iter(), cap, depth),
        LazySet::RecordSet(fields) => bounded_cartesian_info(fields.iter().map(|(_, s)| s), cap, depth),
        LazySet::FcnSet(d, r) => {
            let (dn, d_elem) = bounded_domain_info(d, cap, depth + 1)?;
            let (rn, r_elem) = bounded_domain_info(r, cap, depth + 1)?;
            let mut sz = 1usize;
            for _ in 0..dn {
                sz = sz.checked_mul(rn)?;
                if sz > cap {
                    return None;
                }
            }
            let fcn_sz = dn.checked_mul(d_elem.checked_add(r_elem)?)?.checked_add(1)?;
            (fcn_sz <= cap).then_some((sz, fcn_sz))
        }
        _ => None,
    }
}

/// Upper bound on the structural size/work of inspecting `v` without
/// enumerating any lazy set; returns `None` if `v` contains a lazy callable,
/// an unsizeable lazy set, or exceeds `cap` / `MAX_COST_DEPTH`.
fn bounded_val_work(v: &Value, cap: usize, depth: usize) -> Option<usize> {
    if depth > MAX_COST_DEPTH || cap == 0 {
        return None;
    }
    if let Some(total) = v.try_fold_container_budget(cap, 1, |c, rem| bounded_val_work(c, rem, depth + 1))? {
        return Some(total);
    }
    match v {
        Value::Bool(_) | Value::Int(_) | Value::ModelValue(_) => Some(1),
        Value::Str(s) => {
            let w = s.as_str().len().max(1);
            (w <= cap).then_some(w)
        }
        Value::Interval(lo, hi) => {
            let len = (*hi as i128 - *lo as i128 + 1).max(0);
            (len <= cap as i128).then_some((len as usize).max(1))
        }
        Value::LazySet(l) => {
            let (n, elem_sz) = bounded_lazy_domain_info(l, cap, depth)?;
            let total = n.checked_mul(elem_sz)?.checked_add(1)?;
            (total <= cap).then_some(total)
        }
        Value::LazyFcn(_) => None,
        Value::Set(_) | Value::Tuple(_) | Value::Record(_) | Value::Fcn(..) => unreachable!("handled by try_fold_container_budget"),
    }
}

impl Compiler<'_> {
    fn is_pure_const_builtin(&self, op: B) -> bool {
        match self.ip.builtin_override(op) {
            Some(ov) => !self.string_makers.def(ov) && self.is_pure_const_def_id(ov),
            None => self.ip.constant_level_builtin(op),
        }
    }

    fn is_pure_const_def_id(&self, d: DefId) -> bool {
        if let Some(v) = self.ip.def_value.get(&d) {
            return !v.has_lazy_callable();
        }
        let t = self.ip.redirect_def(d);
        if let Some(v) = self.ip.def_value.get(&t) {
            return !v.has_lazy_callable();
        }
        let def = &self.ip.prog.defs[t.idx()];
        if let Some(b) = def.builtin {
            return match self.ip.builtin_override(b) {
                Some(ov) if ov != t => !self.string_makers.def(ov) && self.is_pure_const_def_id(ov),
                _ => self.ip.constant_level_builtin(b),
            };
        }
        self.ip.def_pure[t.idx()] && !self.ip.def_effectful_strict[t.idx()] && !matches!(def.kind, DefKind::Pending)
    }

    /// Evaluate a closed pure constant subexpression `e` (in `scope`) via
    /// `Interp::eval_pure_with_fuel_used`, returning `NotConst` if `e` depends
    /// on `Seq`/`Slot`/state or effects or exceeds the step/size budget, or
    /// `Error` if `Interp::eval` fails with a genuine TLA+ error (aborting
    /// compilation so unpruned `FilterSet` preserves exact TLC errors).
    pub(super) fn try_eval_const(&mut self, e: &Expr, scope: &Scope) -> ConstEval {
        if self.depth >= MAX_INLINE
            || self.const_evals >= MAX_CONST_EVALS
            || self.const_work_remaining == 0
            || matches!(&*e.kind, H::OpArg(_) | H::Lambda { .. })
        {
            return ConstEval::NotConst;
        }
        let mut scan = ConstScan::default();
        let mut bound_locals = Vec::new();
        match self.scan_const_expr(e, scope, &mut bound_locals, &mut scan) {
            Ok(()) => {}
            Err(ScanErr::NotConst) => return ConstEval::NotConst,
            Err(ScanErr::Error) => return ConstEval::Error,
        }
        let lit_env = scan.into_env();
        if !self.ip.is_constant_in(e, &lit_env) || !self.ip.is_strictly_effect_free_in(e, &lit_env) {
            return ConstEval::NotConst;
        }
        // TLC orders strings by intern ID (`strings.rs`): never speculatively
        // evaluate an expression that may create fresh strings ahead of search.
        if self.string_makers.expr_in(e, &lit_env) {
            return ConstEval::NotConst;
        }
        if self.const_evals >= MAX_CONST_EVALS || self.const_work_remaining == 0 {
            return ConstEval::NotConst;
        }
        let call_budget = self.const_work_remaining.min(MAX_CONST_WORK);
        self.const_evals += 1;
        let (res, used) = self.ip.eval_pure_with_fuel_used(e, &lit_env, call_budget as u64);
        let spent = (used as usize).clamp(1, self.const_work_remaining);
        self.const_work_remaining -= spent;
        match res {
            Ok(v) => {
                // Never materialize an unbounded compound/lazy value into a
                // `Node::Lit` that downstream literal folding or `SeqPred::check`
                // could force before the first sequence is tested.
                if !matches!(v, Value::Bool(_) | Value::Int(_) | Value::ModelValue(_) | Value::Interval(..))
                    && bounded_val_work(&v, call_budget, 0).is_none()
                {
                    return ConstEval::NotConst;
                }
                ConstEval::Value(v)
            }
            Err(err) if err.is_fuel_exhausted() || err.is_speculative_abort() => ConstEval::NotConst,
            Err(_) => ConstEval::Error,
        }
    }

    /// Charge `self.const_work_remaining` for a compile-time literal operation
    /// (`apply` on `Eq`/`Neq`/`In`/`NotIn`, `Value::set_literal`, or embedding
    /// a `Value::LazySet` literal in `SeqPred`) over `vals`. Returns `false` if
    /// any operand is unbounded or exceeds budget.
    pub(super) fn charge_lit_work(&mut self, vals: &[&Value]) -> bool {
        let budget = self.const_work_remaining.min(MAX_CONST_WORK);
        let Some(total) = vals.iter().try_fold(1usize, |acc, v| acc.checked_add(bounded_val_work(v, budget, 0)?).filter(|&t| t <= budget))
        else {
            return false;
        };
        self.const_work_remaining -= total;
        true
    }

    fn resolve_cached_const(&mut self, expr: &Expr, scope: &Scope, lit: &OnceCell<ArgConst>) -> ConstEval {
        if let Some(cached) = lit.get() {
            return match cached {
                ArgConst::Val(v) => ConstEval::Value(v.clone()),
                ArgConst::NotConst => ConstEval::NotConst,
            };
        }
        self.depth += 1;
        let res = self.try_eval_const(expr, scope);
        self.depth -= 1;
        match &res {
            ConstEval::Value(v) => {
                let _ = lit.set(ArgConst::Val(v.clone()));
            }
            ConstEval::NotConst => {
                let _ = lit.set(ArgConst::NotConst);
            }
            ConstEval::Error => {}
        }
        res
    }

    fn scan_const_def_ref(&mut self, d: DefId, scope: &Scope, bound_locals: &mut Vec<LocalId>, scan: &mut ConstScan) -> ScanResult {
        if scan.local_defs.contains(&d) {
            return Ok(());
        }
        if !self.is_pure_const_def_id(d) {
            return Err(ScanErr::NotConst);
        }
        let t = self.ip.redirect_def(d);
        if self.ip.def_value.contains_key(&d) || self.ip.def_value.contains_key(&t) {
            return Ok(());
        }
        let def = &self.ip.prog.defs[t.idx()];
        if def.builtin.is_some() {
            return Ok(());
        }
        if !self.ip.prog.def_is_let(t) {
            // Decline uncached recursive top-level calls from black-box
            // `Interp::eval` so `apply_def` unfolds bounded recursion (like
            // `SumSet`) under `MAX_INLINE` while preventing exponential
            // speculation (like `Fib(40)` behind a false guard).
            return if self.ip.is_recursive(t) || self.ip.is_recursive_fn(t) { Err(ScanErr::NotConst) } else { Ok(()) };
        }
        // External LET definition (in `scope` or captured outside `FilterSet` in `self.env`).
        let body_scope = if let Some(entry) = scope.lookup_let(t).cloned() {
            if def.params.is_empty() && self.ip.let_cacheable[t.idx()] {
                if let DefKind::Op(body) = &def.kind {
                    let body = body.clone();
                    return match self.resolve_cached_const(&body, &entry.scope, &entry.lit) {
                        ConstEval::Value(v) => scan.bind_let(t, v),
                        ConstEval::NotConst => Err(ScanErr::NotConst),
                        ConstEval::Error => Err(ScanErr::Error),
                    };
                }
            }
            entry.scope
        } else {
            if def.params.is_empty() && self.ip.let_cacheable[t.idx()] {
                if let Some(v) = self.env.lookup(let_cache_key(t)).and_then(|b| match b {
                    Binding::LetCache(cell) => cell.get().and_then(|r| r.get().cloned()),
                    _ => None,
                }) {
                    return scan.bind_let(t, v);
                }
            }
            Scope::default()
        };
        if self.ip.is_recursive(t) || self.ip.is_recursive_fn(t) {
            return Err(ScanErr::NotConst);
        }
        if scan.visited_ext_lets.contains(&t) {
            return Ok(());
        }
        scan.visited_ext_lets.push(t);
        let res = self.scan_const_def_body(t, &body_scope, bound_locals, scan);
        scan.visited_ext_lets.pop();
        res
    }

    fn scan_const_def_body(&mut self, d: DefId, scope: &Scope, bound_locals: &mut Vec<LocalId>, scan: &mut ConstScan) -> ScanResult {
        let def = &self.ip.prog.defs[d.idx()];
        if def.builtin.is_some_and(|b| !self.is_pure_const_builtin(b)) {
            return Err(ScanErr::NotConst);
        }
        let saved = bound_locals.len();
        let res = match &def.kind {
            DefKind::Op(body) => {
                let body = body.clone();
                bound_locals.extend(def.params.iter().copied());
                self.scan_const_expr(&body, scope, bound_locals, scan)
            }
            DefKind::Fn { bounds, body } => {
                let (bounds, body) = (bounds.clone(), body.clone());
                bounds
                    .iter()
                    .try_for_each(|b| {
                        self.scan_const_expr(&b.set, scope, bound_locals, scan)?;
                        bound_locals.extend_from_slice(b.vars.locals());
                        Ok(())
                    })
                    .and_then(|()| self.scan_const_expr(&body, scope, bound_locals, scan))
            }
            DefKind::Pending => Err(ScanErr::NotConst),
        };
        bound_locals.truncate(saved);
        res
    }

    fn scan_const_opref(&mut self, op: OpRef, scope: &Scope, bound_locals: &mut Vec<LocalId>, scan: &mut ConstScan) -> ScanResult {
        let resolved = match op {
            OpRef::Const(c) => match &self.ip.consts[c.idx()] {
                Some(ConstVal::Def(d)) => OpRef::Def(*d),
                Some(ConstVal::Op(r)) => *r,
                _ => return Err(ScanErr::NotConst),
            },
            other => other,
        };
        match resolved {
            OpRef::Builtin(b) if !b.makes_strings() && self.is_pure_const_builtin(b) => Ok(()),
            OpRef::Def(d) => self.scan_const_def_ref(d, scope, bound_locals, scan),
            _ => Err(ScanErr::NotConst),
        }
    }

    fn scan_const_local(&mut self, l: LocalId, scope: &Scope, bound_locals: &[LocalId], scan: &mut ConstScan) -> ScanResult {
        if bound_locals.contains(&l) {
            return Ok(());
        }
        match scope.lookup_local(l).cloned() {
            Some(Name::Lit(v)) => scan.bind_local(l, v),
            Some(Name::Arg { expr, scope: arg_scope, lit }) => match self.resolve_cached_const(&expr, &arg_scope, &lit) {
                ConstEval::Value(v) => scan.bind_local(l, v),
                ConstEval::NotConst => Err(ScanErr::NotConst),
                ConstEval::Error => Err(ScanErr::Error),
            },
            Some(Name::Seq | Name::Slot(_)) => Err(ScanErr::NotConst),
            None => match self.env.lookup(l) {
                Some(Binding::Val(v)) => scan.bind_local(l, v.clone()),
                _ => Err(ScanErr::NotConst),
            },
        }
    }

    fn scan_const_except(
        &mut self,
        base: &Expr,
        updates: &[(Vec<ExceptKey>, Expr)],
        scope: &Scope,
        bound_locals: &mut Vec<LocalId>,
        scan: &mut ConstScan,
    ) -> ScanResult {
        self.scan_const_expr(base, scope, bound_locals, scan)?;
        for (keys, val) in updates {
            for k in keys {
                if let ExceptKey::Index(ix) = k {
                    for e in ix {
                        self.scan_const_expr(e, scope, bound_locals, scan)?;
                    }
                }
            }
            scan.in_except += 1;
            let res = self.scan_const_expr(val, scope, bound_locals, scan);
            scan.in_except -= 1;
            res?;
        }
        Ok(())
    }

    /// Exhaustive HIR scan verifying `e` is a closed pure constant under `scope`
    /// and collecting the constant `Env` bindings needed by `Interp::eval`.
    fn scan_const_expr(&mut self, e: &Expr, scope: &Scope, bound_locals: &mut Vec<LocalId>, scan: &mut ConstScan) -> ScanResult {
        scan.steps += 1;
        if scan.steps > MAX_CONST_SCAN {
            return Err(ScanErr::NotConst);
        }
        match &*e.kind {
            H::Num(_) | H::BigNum(_) | H::Decimal(_) | H::Str(_) | H::Bool(_) => return Ok(()),
            H::CfgLiteral(_)
            | H::Var(_)
            | H::InstVar { .. }
            | H::QuantUnbounded { .. }
            | H::TemporalQuant { .. }
            | H::BoxAction { .. }
            | H::AngleAction { .. }
            | H::Fairness { .. }
            | H::Choose { set: None, .. } => return Err(ScanErr::NotConst),
            H::At => {
                if scan.in_except > 0 {
                    return Ok(());
                }
                return match self.env.lookup(AT) {
                    Some(Binding::Val(v)) => scan.bind_local(AT, v.clone()),
                    _ => Err(ScanErr::NotConst),
                };
            }
            H::Const(c) => {
                return match &self.ip.consts[c.idx()] {
                    Some(ConstVal::Value(v)) if !v.has_lazy_callable() => Ok(()),
                    Some(ConstVal::Def(d)) if !self.string_makers.applied(*d) => self.scan_const_def_ref(*d, scope, bound_locals, scan),
                    _ => Err(ScanErr::NotConst),
                };
            }
            H::Local(l) => return self.scan_const_local(*l, scope, bound_locals, scan),
            H::OpArg(op) => return self.scan_const_opref(*op, scope, bound_locals, scan),
            H::Builtin { op, .. } if !self.is_pure_const_builtin(*op) => return Err(ScanErr::NotConst),
            H::Builtin { .. } => {}
            H::Apply { op, .. } => self.scan_const_opref(*op, scope, bound_locals, scan)?,
            H::Let { defs, body } => {
                let saved = scan.local_defs.len();
                scan.local_defs.extend_from_slice(defs);
                let res = defs
                    .iter()
                    .try_for_each(|d| self.scan_const_def_body(*d, scope, bound_locals, scan))
                    .and_then(|()| self.scan_const_expr(body, scope, bound_locals, scan));
                scan.local_defs.truncate(saved);
                return res;
            }
            H::Except { base, updates } => return self.scan_const_except(base, updates, scope, bound_locals, scan),
            H::And(_)
            | H::Or(_)
            | H::SetEnum(_)
            | H::Tuple(_)
            | H::Quant { .. }
            | H::FnConstruct { .. }
            | H::SetMap { .. }
            | H::SetFilter { .. }
            | H::Choose { set: Some(_), .. }
            | H::Lambda { .. }
            | H::If { .. }
            | H::Case { .. }
            | H::FnApp { .. }
            | H::FnSet { .. }
            | H::Record(_)
            | H::RecordSet(_)
            | H::Field { .. } => {}
        }
        let mut res = Ok(());
        tlx_sema::visit::for_each_scoped_child(e, bound_locals, &mut |child, bound_locals| {
            res = self.scan_const_expr(child, scope, bound_locals, scan);
            res.is_ok()
        });
        res
    }
}

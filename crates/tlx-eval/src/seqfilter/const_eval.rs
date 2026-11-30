//! Closed pure constant-subexpression scanning, cost bounding, and delegation
//! to `Interp::eval` for `seqfilter`.
//!
//! Before calling `Interp::eval(e, &lit_env, &Ctx::NONE)` speculatively at
//! compile time (which runs before any sequence prefix is tested, including on
//! conjuncts guarded by an always-false prefix), every candidate subexpression
//! must pass both:
//! 1. **Purity & closure (`ConstScan`)**: exhaustive HIR scan confirming `e`
//!    depends only on known constant locals / external `LET` values (no `Seq`,
//!    `Slot`, state variables, volatile builtins, or lazy callables) and does
//!    not suffer from recursion-shadowing mismatches.
//! 2. **Bounded work & result size (`estimate_cost`)**: non-enumerating upper
//!    bound on both the work and the structural result size of evaluating `e`
//!    (`MAX_CONST_WORK` per call, `MAX_CONST_TOTAL_WORK` across one
//!    `SeqPred::compile`). Recursive definitions, large/powerset domains
//!    (`CHOOSE q \in SUBSET Nodes`), helpers returning unbounded sets over
//!    inner-bound values (`Span(n) == 1..n`), and unbounded natives are
//!    declined cleanly (`ConstEval::NotConst`) so compilation never triggers
//!    exponential or large-allocation speculative work behind a false guard,
//!    while recursive helpers like `SumSet` still unfold step-by-step through
//!    `Compiler::apply_def` under `MAX_INLINE`.

use std::cell::OnceCell;

use tlx_base::hash::FxMap;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{Bound, BoundVars, DefId, DefKind, ExceptKey, Expr, ExprKind as H, LocalId, OpRef};
use tlx_value::{LazySet, Value};

use crate::env::{let_cache_key, Binding, Env, LetCell, AT};
use crate::eval::{same_rep, Ctx};
use crate::interp::ConstVal;
use crate::subsetfilter::value_has_lazy_callable;

use super::compile::{ArgConst, Compiler, ConstEval, Name, Scope, MAX_INLINE};

/// At most this many constant-subexpression delegations to `Interp::eval`
/// while compiling one predicate.
const MAX_CONST_EVALS: usize = 256;

/// At most this many HIR nodes visited while checking whether one subexpression
/// is a closed constant.
const MAX_CONST_SCAN: usize = 512;

/// At most this many estimated primitive work units in one delegated
/// `Interp::eval` call.
const MAX_CONST_WORK: usize = 4096;

/// At most this many cumulative estimated work units across all speculative
/// constant evaluations in one `SeqPred::compile`.
pub(super) const MAX_CONST_TOTAL_WORK: usize = 16_384;

/// At most this many nested non-recursive definitions or value layers walked
/// during compile-time cost estimation.
const MAX_COST_DEPTH: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScanStatus {
    Ok,
    NotConst,
    Error,
}

/// Compositional bound returned by `estimate_cost`:
/// - `work`: upper bound on evaluation work units (`<= budget`).
/// - `size`: upper bound on structural size of the resulting `Value`, or `None`
///   when the result may be an unbounded/lazy set whose size depends on runtime
///   inner-bound values (e.g. `1..n` inside a helper `Span(n)`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum CostStatus {
    Ok { work: usize, size: Option<usize> },
    TooExpensive,
    Error,
}

/// State accumulated while scanning a candidate constant subexpression for
/// purity and collecting the `Env` bindings required by `Interp::eval`.
struct ConstScan {
    steps: usize,
    /// Locals bound inside the scanned subexpression (not free).
    bound_locals: Vec<LocalId>,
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
    fn new() -> Self {
        Self {
            steps: 0,
            bound_locals: Vec::new(),
            local_defs: Vec::new(),
            visited_ext_lets: Vec::new(),
            in_except: 0,
            locals: FxMap::default(),
            let_vals: FxMap::default(),
        }
    }

    fn bind_local(&mut self, l: LocalId, v: Value) -> bool {
        if let Some(prev) = self.locals.get(&l) {
            return same_rep(prev, &v);
        }
        self.locals.insert(l, v);
        true
    }

    fn bind_let(&mut self, d: DefId, v: Value) -> bool {
        if let Some(prev) = self.let_vals.get(&d) {
            return same_rep(prev, &v);
        }
        self.let_vals.insert(d, v);
        true
    }

    fn into_env(self) -> Env {
        let mut entries: Vec<(LocalId, Binding)> = Vec::with_capacity(self.locals.len() + self.let_vals.len());
        for (l, v) in self.locals {
            entries.push((l, Binding::Val(v)));
        }
        for (d, v) in self.let_vals {
            entries.push((let_cache_key(d), Binding::LetCache(LetCell::with_value(v))));
        }
        Env::default().bind_all(entries)
    }
}

/// Mutable state for estimating a non-enumerating upper bound on the work and
/// result size of evaluating a pure constant subexpression in `lit_env`.
struct CostState<'a> {
    lit_env: &'a Env,
    budget: usize,
    depth: usize,
    /// Locals bound by enclosing binders/params inside the estimated expression
    /// (not concrete values in `lit_env`), paired with their upper-bound result
    /// size (`None` if unbounded).
    inner_bounds: Vec<(LocalId, Option<usize>)>,
    /// `LET` definitions declared inside the estimated expression (cannot be
    /// evaluated standalone in `lit_env`).
    inner_lets: Vec<DefId>,
    /// 0-ary `let_cacheable` `LET` defs already accounted for inside an `H::Let`,
    /// paired with their upper-bound result size.
    counted_lets: Vec<(DefId, Option<usize>)>,
    /// Structural size bounds of enclosing `H::Except` bases (for `@`).
    except_base_sizes: Vec<Option<usize>>,
}

impl CostState<'_> {
    fn lookup_inner_bound(&self, l: LocalId) -> Option<Option<usize>> {
        self.inner_bounds.iter().rev().find(|(id, _)| *id == l).map(|(_, sz)| *sz)
    }

    fn lookup_counted_let(&self, d: DefId) -> Option<Option<usize>> {
        self.counted_lets.iter().rev().find(|(id, _)| *id == d).map(|(_, sz)| *sz)
    }

    /// Whether `e` cannot be evaluated standalone in `self.lit_env` because it
    /// mentions an inner-bound local, a locally declared `LET` def, or `@`
    /// inside an inner `EXCEPT`.
    fn depends_on_inner_scope(&self, e: &Expr) -> bool {
        if self.inner_bounds.is_empty() && self.inner_lets.is_empty() && self.except_base_sizes.is_empty() {
            return false;
        }
        let here = match &*e.kind {
            H::Local(l) => self.lookup_inner_bound(*l).is_some(),
            H::At => !self.except_base_sizes.is_empty(),
            H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) => self.inner_lets.contains(d),
            _ => false,
        };
        if here {
            return true;
        }
        let mut found = false;
        tlx_sema::visit::children(e, &mut |c| {
            if !found {
                found = self.depends_on_inner_scope(c);
            }
        });
        found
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
        LazySet::Product(sets) => {
            let mut prod = 1usize;
            let mut elem_sz = 1usize;
            for s in sets.iter() {
                let (n, esz) = bounded_domain_info(s, cap, depth + 1)?;
                prod = prod.checked_mul(n)?;
                elem_sz = elem_sz.checked_add(esz)?;
                if prod > cap || elem_sz > cap {
                    return None;
                }
            }
            Some((prod, elem_sz))
        }
        LazySet::RecordSet(fields) => {
            let mut prod = 1usize;
            let mut elem_sz = 1usize;
            for (_, s) in fields.iter() {
                let (n, esz) = bounded_domain_info(s, cap, depth + 1)?;
                prod = prod.checked_mul(n)?;
                elem_sz = elem_sz.checked_add(esz)?;
                if prod > cap || elem_sz > cap {
                    return None;
                }
            }
            Some((prod, elem_sz))
        }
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
        Value::Set(es) | Value::Tuple(es) => {
            if es.len() > cap {
                return None;
            }
            let mut total = 1usize;
            for e in es.iter() {
                total = total.checked_add(bounded_val_work(e, cap.saturating_sub(total), depth + 1)?)?;
                if total > cap {
                    return None;
                }
            }
            Some(total)
        }
        Value::Record(fs) => {
            if fs.len() > cap {
                return None;
            }
            let mut total = 1usize;
            for (_, val) in fs.iter() {
                total = total.checked_add(bounded_val_work(val, cap.saturating_sub(total), depth + 1)?)?;
                if total > cap {
                    return None;
                }
            }
            Some(total)
        }
        Value::Fcn(entries, _) => {
            if entries.len() > cap {
                return None;
            }
            let mut total = 1usize;
            for (k, val) in entries.iter() {
                total = total.checked_add(bounded_val_work(k, cap.saturating_sub(total), depth + 1)?)?;
                total = total.checked_add(bounded_val_work(val, cap.saturating_sub(total), depth + 1)?)?;
                if total > cap {
                    return None;
                }
            }
            Some(total)
        }
        Value::LazySet(l) => {
            let (n, elem_sz) = bounded_lazy_domain_info(l, cap, depth)?;
            let total = n.checked_mul(elem_sz)?.checked_add(1)?;
            (total <= cap).then_some(total)
        }
        Value::LazyFcn(_) => None,
    }
}

fn add_work(a: usize, b: usize, budget: usize) -> Option<usize> {
    a.checked_add(b).filter(|&t| t <= budget)
}

fn add_size(a: Option<usize>, b: Option<usize>, budget: usize) -> Option<usize> {
    a?.checked_add(b?).filter(|&t| t <= budget)
}

fn max_size(a: Option<usize>, b: Option<usize>) -> Option<usize> {
    Some(a?.max(b?))
}

fn charge_collection_size(work: usize, iters: usize, item_sz: Option<usize>, budget: usize) -> CostStatus {
    let Some(size) = item_sz.and_then(|s| iters.checked_mul(s)).and_then(|s| s.checked_add(1)).filter(|&s| s <= budget) else {
        return CostStatus::TooExpensive;
    };
    match add_work(work, size, budget) {
        Some(work) => CostStatus::Ok { work, size: Some(size) },
        None => CostStatus::TooExpensive,
    }
}

impl Compiler<'_> {
    fn is_pure_const_builtin(&self, op: B) -> bool {
        match self.ip.builtin_override(op) {
            Some(ov) => self.is_pure_const_def_id(ov),
            None => self.ip.constant_level_builtin(op),
        }
    }

    fn is_pure_const_def_id(&self, d: DefId) -> bool {
        if let Some(v) = self.ip.def_value.get(&d) {
            return !value_has_lazy_callable(v, 0);
        }
        let t = self.ip.redirect_def(d);
        if let Some(v) = self.ip.def_value.get(&t) {
            return !value_has_lazy_callable(v, 0);
        }
        let def = &self.ip.prog.defs[t.idx()];
        if let Some(b) = def.builtin {
            return match self.ip.builtin_override(b) {
                Some(ov) if ov != t => self.is_pure_const_def_id(ov),
                _ => self.ip.constant_level_builtin(b),
            };
        }
        self.ip.def_pure[t.idx()] && !self.ip.def_effectful_strict[t.idx()] && !matches!(def.kind, DefKind::Pending)
    }

    /// Evaluate a closed pure constant subexpression `e` (in `scope`) via
    /// `Interp::eval`, returning `NotConst` if `e` depends on `Seq`/`Slot`/state
    /// or effects or its speculative cost cannot be bounded within budget, or
    /// `Error` if `Interp::eval` fails (aborting compilation so unpruned
    /// `FilterSet` preserves exact TLC errors).
    pub(super) fn try_eval_const(&mut self, e: &Expr, scope: &Scope) -> ConstEval {
        if self.depth >= MAX_INLINE || self.const_evals >= MAX_CONST_EVALS || self.const_work_remaining == 0 {
            return ConstEval::NotConst;
        }
        let mut scan = ConstScan::new();
        match self.scan_const_expr(e, scope, &mut scan) {
            ScanStatus::Ok => {}
            ScanStatus::NotConst => return ConstEval::NotConst,
            ScanStatus::Error => return ConstEval::Error,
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
        let call_budget = self.const_work_remaining.min(MAX_CONST_WORK);
        let mut cost_state = CostState {
            lit_env: &lit_env,
            budget: call_budget,
            depth: 0,
            inner_bounds: Vec::new(),
            inner_lets: Vec::new(),
            counted_lets: Vec::new(),
            except_base_sizes: Vec::new(),
        };
        let work = match self.estimate_cost(e, &mut cost_state) {
            CostStatus::Ok { work, .. } => work,
            CostStatus::TooExpensive => return ConstEval::NotConst,
            CostStatus::Error => return ConstEval::Error,
        };
        if self.const_evals >= MAX_CONST_EVALS || work > self.const_work_remaining {
            return ConstEval::NotConst;
        }
        self.const_evals += 1;
        self.const_work_remaining -= work;
        match self.ip.eval(e, &lit_env, &Ctx::NONE) {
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
            Err(_) => ConstEval::Error,
        }
    }

    /// Charge `self.const_work_remaining` for a compile-time literal operation
    /// (`apply` on `Eq`/`Neq`/`In`/`NotIn`, `Value::set_literal`, or embedding
    /// a `Value::LazySet` literal in `SeqPred`) over `vals`. Returns `false` if
    /// any operand is unbounded or exceeds budget.
    pub(super) fn charge_lit_work(&mut self, vals: &[&Value]) -> bool {
        let budget = self.const_work_remaining.min(MAX_CONST_WORK);
        let mut total = 1usize;
        for v in vals {
            let Some(w) = bounded_val_work(v, budget, 0) else {
                return false;
            };
            let Some(next) = add_work(total, w, budget) else {
                return false;
            };
            total = next;
        }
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
        match res {
            ConstEval::Value(v) => {
                let _ = lit.set(ArgConst::Val(v.clone()));
                ConstEval::Value(v)
            }
            ConstEval::NotConst => {
                let _ = lit.set(ArgConst::NotConst);
                ConstEval::NotConst
            }
            ConstEval::Error => ConstEval::Error,
        }
    }

    fn scan_const_def_ref(&mut self, d: DefId, scope: &Scope, scan: &mut ConstScan) -> ScanStatus {
        if scan.local_defs.contains(&d) {
            return ScanStatus::Ok;
        }
        if !self.is_pure_const_def_id(d) {
            return ScanStatus::NotConst;
        }
        let t = self.ip.redirect_def(d);
        if self.ip.def_value.contains_key(&d) || self.ip.def_value.contains_key(&t) {
            return ScanStatus::Ok;
        }
        let def = &self.ip.prog.defs[t.idx()];
        if def.builtin.is_some() {
            return ScanStatus::Ok;
        }
        if !self.ip.prog.def_is_let(t) {
            // Decline uncached recursive top-level calls from black-box
            // `Interp::eval` so `apply_def` unfolds bounded recursion (like
            // `SumSet`) under `MAX_INLINE` while preventing exponential
            // speculation (like `Fib(40)` behind a false guard).
            if self.ip.is_recursive(t) || self.ip.is_recursive_fn(t) {
                return ScanStatus::NotConst;
            }
            return ScanStatus::Ok;
        }
        // External LET definition (declared outside the scanned subexpression).
        if let Some(entry) = scope.lookup_let(t).cloned() {
            if def.params.is_empty() && self.ip.let_cacheable[t.idx()] {
                if let DefKind::Op(body) = &def.kind {
                    let body = body.clone();
                    return match self.resolve_cached_const(&body, &entry.scope, &entry.lit) {
                        ConstEval::Value(v) => {
                            if value_has_lazy_callable(&v, 0) || !scan.bind_let(t, v) {
                                ScanStatus::NotConst
                            } else {
                                ScanStatus::Ok
                            }
                        }
                        ConstEval::NotConst => ScanStatus::NotConst,
                        ConstEval::Error => ScanStatus::Error,
                    };
                }
            }
            if self.ip.is_recursive(t) || self.ip.is_recursive_fn(t) {
                return ScanStatus::NotConst;
            }
            if scan.visited_ext_lets.contains(&t) {
                return ScanStatus::Ok;
            }
            scan.visited_ext_lets.push(t);
            let status = self.scan_const_def_body(t, &entry.scope, scan);
            scan.visited_ext_lets.pop();
            return status;
        }
        // LET definition captured outside the FilterSet in `self.env`.
        if def.params.is_empty() && self.ip.let_cacheable[t.idx()] {
            if let Some(v) = self.env.lookup(let_cache_key(t)).and_then(|b| match b {
                Binding::LetCache(cell) => cell.get().and_then(|r| r.get().cloned()),
                _ => None,
            }) {
                return if value_has_lazy_callable(&v, 0) || !scan.bind_let(t, v) { ScanStatus::NotConst } else { ScanStatus::Ok };
            }
        }
        if self.ip.is_recursive(t) || self.ip.is_recursive_fn(t) {
            return ScanStatus::NotConst;
        }
        if scan.visited_ext_lets.contains(&t) {
            return ScanStatus::Ok;
        }
        scan.visited_ext_lets.push(t);
        let empty = Scope::default();
        let status = self.scan_const_def_body(t, &empty, scan);
        scan.visited_ext_lets.pop();
        status
    }

    fn scan_const_def_body(&mut self, d: DefId, scope: &Scope, scan: &mut ConstScan) -> ScanStatus {
        let def = &self.ip.prog.defs[d.idx()];
        if let Some(b) = def.builtin {
            if !self.is_pure_const_builtin(b) {
                return ScanStatus::NotConst;
            }
        }
        match &def.kind {
            DefKind::Op(body) => {
                let body = body.clone();
                let params: Vec<LocalId> = def.params.clone();
                let saved = scan.bound_locals.len();
                scan.bound_locals.extend(params);
                let st = self.scan_const_expr(&body, scope, scan);
                scan.bound_locals.truncate(saved);
                st
            }
            DefKind::Fn { bounds, body } => {
                let bounds = bounds.clone();
                let body = body.clone();
                self.scan_const_bound_body(&bounds, &body, scope, scan)
            }
            DefKind::Pending => ScanStatus::NotConst,
        }
    }

    fn scan_const_bound_body(&mut self, bounds: &[Bound], body: &Expr, scope: &Scope, scan: &mut ConstScan) -> ScanStatus {
        for b in bounds {
            let st = self.scan_const_expr(&b.set, scope, scan);
            if st != ScanStatus::Ok {
                return st;
            }
        }
        let saved = scan.bound_locals.len();
        for b in bounds {
            scan.bound_locals.extend_from_slice(b.vars.locals());
        }
        let st = self.scan_const_expr(body, scope, scan);
        scan.bound_locals.truncate(saved);
        st
    }

    fn scan_const_opref(&mut self, op: OpRef, scope: &Scope, scan: &mut ConstScan) -> ScanStatus {
        match op {
            OpRef::Builtin(b) => {
                if self.is_pure_const_builtin(b) {
                    ScanStatus::Ok
                } else {
                    ScanStatus::NotConst
                }
            }
            OpRef::Def(d) => self.scan_const_def_ref(d, scope, scan),
            OpRef::Const(c) => match &self.ip.consts[c.idx()] {
                Some(ConstVal::Def(d) | ConstVal::Op(OpRef::Def(d))) => self.scan_const_def_ref(*d, scope, scan),
                Some(ConstVal::Op(OpRef::Builtin(b))) => {
                    if self.is_pure_const_builtin(*b) {
                        ScanStatus::Ok
                    } else {
                        ScanStatus::NotConst
                    }
                }
                _ => ScanStatus::NotConst,
            },
            OpRef::Param(_) => ScanStatus::NotConst,
        }
    }

    fn scan_const_exprs(&mut self, es: &[Expr], scope: &Scope, scan: &mut ConstScan) -> ScanStatus {
        for e in es {
            let st = self.scan_const_expr(e, scope, scan);
            if st != ScanStatus::Ok {
                return st;
            }
        }
        ScanStatus::Ok
    }

    fn scan_const_local(&mut self, l: LocalId, scope: &Scope, scan: &mut ConstScan) -> ScanStatus {
        if scan.bound_locals.contains(&l) {
            return ScanStatus::Ok;
        }
        match scope.lookup_local(l).cloned() {
            Some(Name::Lit(v)) => {
                if value_has_lazy_callable(&v, 0) || !scan.bind_local(l, v) {
                    ScanStatus::NotConst
                } else {
                    ScanStatus::Ok
                }
            }
            Some(Name::Arg { expr, scope: arg_scope, lit }) => match self.resolve_cached_const(&expr, &arg_scope, &lit) {
                ConstEval::Value(v) => {
                    if value_has_lazy_callable(&v, 0) || !scan.bind_local(l, v) {
                        ScanStatus::NotConst
                    } else {
                        ScanStatus::Ok
                    }
                }
                ConstEval::NotConst => ScanStatus::NotConst,
                ConstEval::Error => ScanStatus::Error,
            },
            Some(Name::Seq | Name::Slot(_)) => ScanStatus::NotConst,
            None => match self.env.lookup(l) {
                Some(Binding::Val(v)) if !value_has_lazy_callable(v, 0) && scan.bind_local(l, v.clone()) => ScanStatus::Ok,
                _ => ScanStatus::NotConst,
            },
        }
    }

    fn scan_const_except(&mut self, base: &Expr, updates: &[(Vec<ExceptKey>, Expr)], scope: &Scope, scan: &mut ConstScan) -> ScanStatus {
        let st = self.scan_const_expr(base, scope, scan);
        if st != ScanStatus::Ok {
            return st;
        }
        for (keys, val) in updates {
            for k in keys {
                if let ExceptKey::Index(ix) = k {
                    let st = self.scan_const_exprs(ix, scope, scan);
                    if st != ScanStatus::Ok {
                        return st;
                    }
                }
            }
            scan.in_except += 1;
            let st = self.scan_const_expr(val, scope, scan);
            scan.in_except -= 1;
            if st != ScanStatus::Ok {
                return st;
            }
        }
        ScanStatus::Ok
    }

    /// Exhaustive HIR scan verifying `e` is a closed pure constant under `scope`
    /// and collecting the constant `Env` bindings needed by `Interp::eval`.
    fn scan_const_expr(&mut self, e: &Expr, scope: &Scope, scan: &mut ConstScan) -> ScanStatus {
        scan.steps += 1;
        if scan.steps > MAX_CONST_SCAN {
            return ScanStatus::NotConst;
        }
        match &*e.kind {
            H::Num(_) | H::Decimal(_) | H::Str(_) | H::Bool(_) => ScanStatus::Ok,
            H::CfgLiteral(_)
            | H::Var(_)
            | H::InstVar { .. }
            | H::QuantUnbounded { .. }
            | H::TemporalQuant { .. }
            | H::BoxAction { .. }
            | H::AngleAction { .. }
            | H::Fairness { .. } => ScanStatus::NotConst,
            H::At => {
                if scan.in_except > 0 {
                    return ScanStatus::Ok;
                }
                match self.env.lookup(AT) {
                    Some(Binding::Val(v)) if !value_has_lazy_callable(v, 0) && scan.bind_local(AT, v.clone()) => ScanStatus::Ok,
                    _ => ScanStatus::NotConst,
                }
            }
            H::Const(c) => match &self.ip.consts[c.idx()] {
                Some(ConstVal::Value(v)) if !value_has_lazy_callable(v, 0) => ScanStatus::Ok,
                Some(ConstVal::Def(d)) => self.scan_const_def_ref(*d, scope, scan),
                _ => ScanStatus::NotConst,
            },
            H::Local(l) => self.scan_const_local(*l, scope, scan),
            H::OpArg(op) => self.scan_const_opref(*op, scope, scan),
            H::Builtin { op, args } => {
                if !self.is_pure_const_builtin(*op) {
                    return ScanStatus::NotConst;
                }
                self.scan_const_exprs(args, scope, scan)
            }
            H::Apply { op, args } => {
                let st = self.scan_const_opref(*op, scope, scan);
                if st != ScanStatus::Ok {
                    return st;
                }
                self.scan_const_exprs(args, scope, scan)
            }
            H::Lambda { params, body } => {
                let saved = scan.bound_locals.len();
                scan.bound_locals.extend_from_slice(params);
                let st = self.scan_const_expr(body, scope, scan);
                scan.bound_locals.truncate(saved);
                st
            }
            H::And(es) | H::Or(es) | H::SetEnum(es) | H::Tuple(es) => self.scan_const_exprs(es, scope, scan),
            H::Quant { bounds, body, .. } | H::FnConstruct { bounds, body } | H::SetMap { bounds, expr: body } => {
                self.scan_const_bound_body(bounds, body, scope, scan)
            }
            H::SetFilter { bound, pred } => self.scan_const_bound_body(std::slice::from_ref(bound), pred, scope, scan),
            H::Choose { vars, set, body } => {
                let Some(set) = set else { return ScanStatus::NotConst };
                let st = self.scan_const_expr(set, scope, scan);
                if st != ScanStatus::Ok {
                    return st;
                }
                let saved = scan.bound_locals.len();
                scan.bound_locals.extend_from_slice(vars.locals());
                let st = self.scan_const_expr(body, scope, scan);
                scan.bound_locals.truncate(saved);
                st
            }
            H::If { cond, then, els } => self.scan_const_exprs(&[cond.clone(), then.clone(), els.clone()], scope, scan),
            H::Case { arms, other } => {
                for (g, v) in arms {
                    let st = self.scan_const_expr(g, scope, scan);
                    if st != ScanStatus::Ok {
                        return st;
                    }
                    let st = self.scan_const_expr(v, scope, scan);
                    if st != ScanStatus::Ok {
                        return st;
                    }
                }
                match other {
                    Some(o) => self.scan_const_expr(o, scope, scan),
                    None => ScanStatus::Ok,
                }
            }
            H::Let { defs, body } => {
                let saved_defs = scan.local_defs.len();
                scan.local_defs.extend_from_slice(defs);
                let mut st = ScanStatus::Ok;
                for d in defs {
                    st = self.scan_const_def_body(*d, scope, scan);
                    if st != ScanStatus::Ok {
                        break;
                    }
                }
                if st == ScanStatus::Ok {
                    st = self.scan_const_expr(body, scope, scan);
                }
                scan.local_defs.truncate(saved_defs);
                st
            }
            H::FnApp { func, args } => {
                let st = self.scan_const_expr(func, scope, scan);
                if st != ScanStatus::Ok {
                    return st;
                }
                self.scan_const_exprs(args, scope, scan)
            }
            H::FnSet { domain, range } => {
                let st = self.scan_const_expr(domain, scope, scan);
                if st != ScanStatus::Ok {
                    return st;
                }
                self.scan_const_expr(range, scope, scan)
            }
            H::Record(fs) | H::RecordSet(fs) => {
                for (_, v) in fs {
                    let st = self.scan_const_expr(v, scope, scan);
                    if st != ScanStatus::Ok {
                        return st;
                    }
                }
                ScanStatus::Ok
            }
            H::Field { record, .. } => self.scan_const_expr(record, scope, scan),
            H::Except { base, updates } => self.scan_const_except(base, updates, scope, scan),
        }
    }

    // ------------------------------------------------------------------
    // Non-enumerating work + result-size estimation for speculative evals

    /// Evaluate a subexpression `sub` that does not depend on inner-scoped
    /// bindings and has already passed cost estimation, returning both its
    /// `Value` and its estimated evaluation work so callers inside loops or
    /// quantifiers carry the repeated evaluation cost into their parent budget.
    fn eval_bounded_subexpr(&mut self, sub: &Expr, state: &mut CostState<'_>) -> Result<(Value, usize), CostStatus> {
        if let H::Local(l) = &*sub.kind {
            if let Some(Binding::Val(v)) = state.lit_env.lookup(*l) {
                return Ok((v.clone(), 1));
            }
        }
        if self.string_makers.expr_in(sub, state.lit_env) {
            return Err(CostStatus::TooExpensive);
        }
        let sub_work = match self.estimate_cost(sub, state) {
            CostStatus::Ok { work, .. } => work,
            err => return Err(err),
        };
        if self.const_evals >= MAX_CONST_EVALS || sub_work > self.const_work_remaining {
            return Err(CostStatus::TooExpensive);
        }
        self.const_evals += 1;
        self.const_work_remaining -= sub_work;
        let val = self.ip.eval(sub, state.lit_env, &Ctx::NONE).map_err(|_| CostStatus::Error)?;
        Ok((val, sub_work))
    }

    /// Estimate `(work, Some(size))` for an argument passed to a collection- or
    /// value-sized operation (`SetMinus`, `Cup`, `Cap`, `Cardinality`, `Union`,
    /// `SubsetEq`, `Eq`, `Neq`, `In`, `NotIn`, `Domain`, `SubSeq`, `Except`, ...).
    /// Declines (`TooExpensive`) whenever the operand's result size cannot be
    /// proven `<= state.budget` (including helpers returning `1..n` over an
    /// inner-bound integer `n`).
    fn estimate_sized_arg(&mut self, arg: &Expr, state: &mut CostState<'_>) -> Result<(usize, usize), CostStatus> {
        if matches!(&*arg.kind, H::Num(_) | H::Decimal(_) | H::Bool(_)) {
            return Ok((1, 1));
        }
        if let H::Str(s) = &*arg.kind {
            let sz = s.len().max(1);
            return if sz <= state.budget { Ok((sz, sz)) } else { Err(CostStatus::TooExpensive) };
        }
        if state.depends_on_inner_scope(arg) {
            let (work, size) = match self.estimate_cost(arg, state) {
                CostStatus::Ok { work, size: Some(sz) } if sz <= state.budget => (work, sz),
                CostStatus::Ok { .. } | CostStatus::TooExpensive => return Err(CostStatus::TooExpensive),
                CostStatus::Error => return Err(CostStatus::Error),
            };
            // Charge operand traversal/copy cost in addition to operand evaluation
            // work so repeated operations over a bound collection parameter scale
            // with both collection size and enclosing quantifier iterations.
            let total = add_work(work, size, state.budget).ok_or(CostStatus::TooExpensive)?;
            return Ok((total, size));
        }
        let (val, eval_work) = self.eval_bounded_subexpr(arg, state)?;
        let Some(sz) = bounded_val_work(&val, state.budget, 0) else {
            return Err(CostStatus::TooExpensive);
        };
        let total = add_work(eval_work, sz, state.budget).ok_or(CostStatus::TooExpensive)?;
        Ok((total, sz))
    }

    fn estimate_cost_exprs(&mut self, es: &[Expr], state: &mut CostState<'_>) -> Result<(usize, Option<usize>), CostStatus> {
        let mut total_work = 1usize;
        let mut total_size = Some(1usize);
        for e in es {
            let (w, sz) = match self.estimate_cost(e, state) {
                CostStatus::Ok { work, size } => (work, size),
                err => return Err(err),
            };
            total_work = add_work(total_work, w, state.budget).ok_or(CostStatus::TooExpensive)?;
            total_size = add_size(total_size, sz, state.budget);
        }
        Ok((total_work, total_size))
    }

    fn estimate_bounds_body(
        &mut self,
        bounds: &[Bound],
        body: &Expr,
        state: &mut CostState<'_>,
    ) -> Result<(usize, usize, usize, Option<usize>), CostStatus> {
        let mut total_iters = 1usize;
        let mut dom_work = 1usize;
        let mut max_elem_sz = 1usize;
        let saved = state.inner_bounds.len();
        for b in bounds {
            if state.depends_on_inner_scope(&b.set) {
                state.inner_bounds.truncate(saved);
                return Err(CostStatus::TooExpensive);
            }
            let (set_val, eval_work) = match self.eval_bounded_subexpr(&b.set, state) {
                Ok(pair) => pair,
                Err(st) => {
                    state.inner_bounds.truncate(saved);
                    return Err(st);
                }
            };
            let Some((len, elem_sz)) = bounded_domain_info(&set_val, state.budget, 0) else {
                state.inner_bounds.truncate(saved);
                return Err(CostStatus::TooExpensive);
            };
            max_elem_sz = max_elem_sz.max(elem_sz);
            // Charge both evaluating the domain expression and `len * elem_sz`
            // materialization slots so enumerating domains inside loops or over
            // lazy compound sets scales accurately with the enclosing budget.
            let mat_work = len.checked_mul(elem_sz).filter(|&w| w <= state.budget);
            dom_work = match mat_work
                .and_then(|w| add_work(eval_work, w.max(1), state.budget))
                .and_then(|w| add_work(dom_work, w, state.budget))
            {
                Some(t) => t,
                None => {
                    state.inner_bounds.truncate(saved);
                    return Err(CostStatus::TooExpensive);
                }
            };
            let var_count = match &b.vars {
                BoundVars::Many(ls) => ls.len(),
                BoundVars::Tuple(_) => 1,
            };
            for _ in 0..var_count {
                match total_iters.checked_mul(len) {
                    Some(next) if next <= state.budget => total_iters = next,
                    _ => {
                        state.inner_bounds.truncate(saved);
                        return Err(CostStatus::TooExpensive);
                    }
                }
            }
            for &l in b.vars.locals() {
                state.inner_bounds.push((l, Some(elem_sz)));
            }
        }
        let body_res = self.estimate_cost(body, state);
        state.inner_bounds.truncate(saved);
        let (body_w, body_sz) = match body_res {
            CostStatus::Ok { work, size } => (work, size),
            err => return Err(err),
        };
        let iter_work = total_iters.checked_mul(body_w).filter(|&w| w <= state.budget).ok_or(CostStatus::TooExpensive)?;
        let work = add_work(dom_work, iter_work, state.budget).ok_or(CostStatus::TooExpensive)?;
        Ok((work, total_iters, max_elem_sz, body_sz))
    }

    fn estimate_builtin_cost(&mut self, op: B, args: &[Expr], state: &mut CostState<'_>) -> CostStatus {
        if let Some(ov) = self.ip.builtin_override(op) {
            if self.string_makers.def(ov) {
                return CostStatus::TooExpensive;
            }
            return self.estimate_def_call(ov, args, state);
        }
        match op {
            // Strictly O(1) scalar arithmetic/boolean operators.
            B::Plus
            | B::Minus
            | B::Mul
            | B::Div
            | B::Mod
            | B::Pow
            | B::Neg
            | B::Lt
            | B::Le
            | B::Gt
            | B::Ge
            | B::Not
            | B::Implies
            | B::Equiv => match self.estimate_cost_exprs(args, state) {
                Ok((work, _)) => CostStatus::Ok { work, size: Some(1) },
                Err(st) => st,
            },
            // O(1) lazy set constructors: their result size is unknown until
            // evaluated on concrete bounds via `bounded_domain_info` /
            // `bounded_val_work` (never assumed small over inner-bound vars).
            B::DotDot | B::Subset | B::Times => match self.estimate_cost_exprs(args, state) {
                Ok((work, _)) => CostStatus::Ok { work, size: None },
                Err(st) => st,
            },
            // Set/collection/string operations whose work scales with operand size.
            B::SetMinus
            | B::Cup
            | B::Cap
            | B::Cardinality
            | B::Union
            | B::SubsetEq
            | B::Eq
            | B::Neq
            | B::In
            | B::NotIn
            | B::IsFiniteSet
            | B::Domain
            | B::Len
            | B::Head
            | B::Tail
            | B::Append
            | B::SubSeq
            | B::Concat => self.estimate_sized_builtin(op, args, state),
            // Decline higher-order / combinatorial builtins (Fold*, Permutations,
            // SetToSeqs, KSubset, SortSeq, SelectSeq, Bag*, etc.).
            _ => CostStatus::TooExpensive,
        }
    }

    fn estimate_sized_builtin(&mut self, op: B, args: &[Expr], state: &mut CostState<'_>) -> CostStatus {
        let mut total_work = 1usize;
        let mut arg_sizes = [0usize; 3];
        if args.len() > arg_sizes.len() {
            return CostStatus::TooExpensive;
        }
        for (slot, a) in arg_sizes.iter_mut().zip(args) {
            let (w, sz) = match self.estimate_sized_arg(a, state) {
                Ok(pair) => pair,
                Err(st) => return st,
            };
            let Some(next) = add_work(total_work, w, state.budget) else {
                return CostStatus::TooExpensive;
            };
            total_work = next;
            *slot = sz;
        }
        let out_size = match op {
            B::Cardinality | B::SubsetEq | B::Eq | B::Neq | B::In | B::NotIn | B::IsFiniteSet | B::Len => Some(1),
            B::SetMinus | B::Union | B::Domain | B::Head | B::Tail | B::SubSeq => Some(arg_sizes[0]),
            B::Cap => Some(arg_sizes[0].min(arg_sizes[1])),
            B::Cup | B::Append | B::Concat => add_work(arg_sizes[0], arg_sizes[1], state.budget),
            _ => None,
        };
        CostStatus::Ok { work: total_work, size: out_size }
    }

    fn estimate_def_call(&mut self, d: DefId, args: &[Expr], state: &mut CostState<'_>) -> CostStatus {
        let mut args_work = 1usize;
        let mut arg_sizes = Vec::with_capacity(args.len());
        for a in args {
            let (w, sz) = match self.estimate_cost(a, state) {
                CostStatus::Ok { work, size } => (work, size),
                err => return err,
            };
            let Some(next) = add_work(args_work, w, state.budget) else {
                return CostStatus::TooExpensive;
            };
            args_work = next;
            arg_sizes.push(sz);
        }
        if let Some(v) = self.ip.def_value.get(&d) {
            return CostStatus::Ok { work: args_work, size: bounded_val_work(v, state.budget, 0) };
        }
        let t = self.ip.redirect_def(d);
        if let Some(v) = self.ip.def_value.get(&t) {
            return CostStatus::Ok { work: args_work, size: bounded_val_work(v, state.budget, 0) };
        }
        let def = &self.ip.prog.defs[t.idx()];
        if let Some(b) = def.builtin {
            return self.estimate_builtin_cost(b, args, state);
        }
        // Already-cached 0-ary constant or external LET: O(1) cache hit.
        if args.is_empty() && self.ip.is_const_def(t) {
            if let Some(cached) = self.ip.const_cache[t.idx()].get() {
                return match cached {
                    Ok(v) => CostStatus::Ok { work: 1, size: bounded_val_work(v, state.budget, 0) },
                    Err(_) => CostStatus::Error,
                };
            }
            // Unevaluated 0-ary constant definition (e.g. via `H::Const(c)`):
            // decline if it may create fresh strings.
            if self.string_makers.applied(t) {
                return CostStatus::TooExpensive;
            }
        }
        if args.is_empty() && self.ip.prog.def_is_let(t) && self.ip.let_cacheable[t.idx()] {
            if let Some(sz) = state.lookup_counted_let(t) {
                return CostStatus::Ok { work: 1, size: sz };
            }
            if let Some(v) = state.lit_env.lookup(let_cache_key(t)).and_then(|b| match b {
                Binding::LetCache(cell) => cell.get().and_then(|r| r.get().cloned()),
                _ => None,
            }) {
                return CostStatus::Ok { work: 1, size: bounded_val_work(&v, state.budget, 0) };
            }
        }
        if self.ip.is_recursive(t) || self.ip.is_recursive_fn(t) || state.depth >= MAX_COST_DEPTH {
            return CostStatus::TooExpensive;
        }
        match self.estimate_def_body(t, &arg_sizes, state) {
            CostStatus::Ok { work: body_w, size } => match add_work(args_work, body_w, state.budget) {
                Some(work) => CostStatus::Ok { work, size },
                None => CostStatus::TooExpensive,
            },
            err => err,
        }
    }

    fn estimate_def_body(&mut self, d: DefId, arg_sizes: &[Option<usize>], state: &mut CostState<'_>) -> CostStatus {
        let def = &self.ip.prog.defs[d.idx()];
        match &def.kind {
            DefKind::Op(body) => {
                let body = body.clone();
                let params: Vec<LocalId> = def.params.clone();
                let saved = state.inner_bounds.len();
                for (&p, &sz) in params.iter().zip(arg_sizes) {
                    state.inner_bounds.push((p, sz));
                }
                state.depth += 1;
                let res = self.estimate_cost(&body, state);
                state.depth -= 1;
                state.inner_bounds.truncate(saved);
                res
            }
            DefKind::Fn { bounds, body } => {
                let bounds = bounds.clone();
                let body = body.clone();
                state.depth += 1;
                let res = self.estimate_bounds_body(&bounds, &body, state);
                state.depth -= 1;
                match res {
                    Ok((work, iters, elem_sz, body_sz)) => {
                        charge_collection_size(work, iters, add_size(Some(elem_sz), body_sz, state.budget), state.budget)
                    }
                    Err(st) => st,
                }
            }
            DefKind::Pending => CostStatus::TooExpensive,
        }
    }

    fn estimate_let_cost(&mut self, defs: &[DefId], body: &Expr, state: &mut CostState<'_>) -> CostStatus {
        let mut total_work = 1usize;
        let saved_inner = state.inner_lets.len();
        let saved_counted = state.counted_lets.len();
        state.inner_lets.extend_from_slice(defs);
        for &d in defs {
            if self.ip.is_recursive(d) || self.ip.is_recursive_fn(d) {
                state.inner_lets.truncate(saved_inner);
                state.counted_lets.truncate(saved_counted);
                return CostStatus::TooExpensive;
            }
            let def = &self.ip.prog.defs[d.idx()];
            if def.params.is_empty() && self.ip.let_cacheable[d.idx()] {
                let (w, sz) = match &def.kind {
                    DefKind::Op(def_body) if !state.depends_on_inner_scope(def_body) => {
                        let def_body = def_body.clone();
                        match self.eval_bounded_subexpr(&def_body, state) {
                            Ok((v, eval_work)) => {
                                let sz = bounded_val_work(&v, state.budget, 0);
                                (eval_work, sz)
                            }
                            Err(st) => {
                                state.inner_lets.truncate(saved_inner);
                                state.counted_lets.truncate(saved_counted);
                                return st;
                            }
                        }
                    }
                    _ => match self.estimate_def_body(d, &[], state) {
                        CostStatus::Ok { work, size } => (work, size),
                        err => {
                            state.inner_lets.truncate(saved_inner);
                            state.counted_lets.truncate(saved_counted);
                            return err;
                        }
                    },
                };
                let Some(next) = add_work(total_work, w, state.budget) else {
                    state.inner_lets.truncate(saved_inner);
                    state.counted_lets.truncate(saved_counted);
                    return CostStatus::TooExpensive;
                };
                total_work = next;
                state.counted_lets.push((d, sz));
            }
        }
        let body_res = self.estimate_cost(body, state);
        state.inner_lets.truncate(saved_inner);
        state.counted_lets.truncate(saved_counted);
        match body_res {
            CostStatus::Ok { work, size } => match add_work(total_work, work, state.budget) {
                Some(work) => CostStatus::Ok { work, size },
                None => CostStatus::TooExpensive,
            },
            err => err,
        }
    }

    fn estimate_except_cost(&mut self, base: &Expr, updates: &[(Vec<ExceptKey>, Expr)], state: &mut CostState<'_>) -> CostStatus {
        let (mut total_work, base_sz) = match self.estimate_sized_arg(base, state) {
            Ok(pair) => pair,
            Err(st) => return st,
        };
        let mut out_size = Some(base_sz);
        for (idx, (keys, val)) in updates.iter().enumerate() {
            if idx > 0 {
                let Some(next) = add_work(total_work, base_sz, state.budget) else {
                    return CostStatus::TooExpensive;
                };
                total_work = next;
            }
            for k in keys {
                if let ExceptKey::Index(ix) = k {
                    let (w, _) = match self.estimate_cost_exprs(ix, state) {
                        Ok(pair) => pair,
                        Err(st) => return st,
                    };
                    let Some(next) = add_work(total_work, w, state.budget) else {
                        return CostStatus::TooExpensive;
                    };
                    total_work = next;
                }
            }
            state.except_base_sizes.push(Some(base_sz));
            let val_res = self.estimate_cost(val, state);
            state.except_base_sizes.pop();
            let (vw, vsz) = match val_res {
                CostStatus::Ok { work, size } => (work, size),
                err => return err,
            };
            let Some(next) = add_work(total_work, vw, state.budget) else {
                return CostStatus::TooExpensive;
            };
            total_work = next;
            out_size = add_size(out_size, vsz, state.budget);
        }
        CostStatus::Ok { work: total_work, size: out_size }
    }

    fn estimate_if_cost(&mut self, cond: &Expr, then: &Expr, els: &Expr, state: &mut CostState<'_>) -> CostStatus {
        let cw = match self.estimate_cost(cond, state) {
            CostStatus::Ok { work, .. } => work,
            err => return err,
        };
        let (tw, tsz) = match self.estimate_cost(then, state) {
            CostStatus::Ok { work, size } => (work, size),
            err => return err,
        };
        let (ew, esz) = match self.estimate_cost(els, state) {
            CostStatus::Ok { work, size } => (work, size),
            err => return err,
        };
        let Some(work) =
            add_work(1, cw, state.budget).and_then(|w| add_work(w, tw, state.budget)).and_then(|w| add_work(w, ew, state.budget))
        else {
            return CostStatus::TooExpensive;
        };
        CostStatus::Ok { work, size: max_size(tsz, esz) }
    }

    fn estimate_case_cost(&mut self, arms: &[(Expr, Expr)], other: Option<&Expr>, state: &mut CostState<'_>) -> CostStatus {
        let mut total_work = 1usize;
        let mut out_size: Option<usize> = Some(1);
        for (g, v) in arms {
            let gw = match self.estimate_cost(g, state) {
                CostStatus::Ok { work, .. } => work,
                err => return err,
            };
            let (vw, vsz) = match self.estimate_cost(v, state) {
                CostStatus::Ok { work, size } => (work, size),
                err => return err,
            };
            let Some(next) = add_work(total_work, gw, state.budget).and_then(|w| add_work(w, vw, state.budget)) else {
                return CostStatus::TooExpensive;
            };
            total_work = next;
            out_size = max_size(out_size, vsz);
        }
        if let Some(o) = other {
            let (ow, osz) = match self.estimate_cost(o, state) {
                CostStatus::Ok { work, size } => (work, size),
                err => return err,
            };
            let Some(next) = add_work(total_work, ow, state.budget) else {
                return CostStatus::TooExpensive;
            };
            total_work = next;
            out_size = max_size(out_size, osz);
        }
        CostStatus::Ok { work: total_work, size: out_size }
    }

    fn estimate_record_cost(&mut self, fs: &[(std::sync::Arc<str>, Expr)], is_set: bool, state: &mut CostState<'_>) -> CostStatus {
        let mut total_work = 1usize;
        let mut total_size = (!is_set).then_some(1usize);
        for (_, v) in fs {
            let (w, sz) = match self.estimate_cost(v, state) {
                CostStatus::Ok { work, size } => (work, size),
                err => return err,
            };
            let Some(next) = add_work(total_work, w, state.budget) else {
                return CostStatus::TooExpensive;
            };
            total_work = next;
            if !is_set {
                total_size = add_size(total_size, sz, state.budget);
            }
        }
        CostStatus::Ok { work: total_work, size: total_size }
    }

    fn estimate_apply_cost(&mut self, op: OpRef, args: &[Expr], state: &mut CostState<'_>) -> CostStatus {
        match op {
            OpRef::Builtin(b) => {
                if b.makes_strings() {
                    return CostStatus::TooExpensive;
                }
                self.estimate_builtin_cost(b, args, state)
            }
            OpRef::Def(d) => self.estimate_def_call(d, args, state),
            OpRef::Const(c) => match &self.ip.consts[c.idx()] {
                Some(ConstVal::Def(d) | ConstVal::Op(OpRef::Def(d))) => self.estimate_def_call(*d, args, state),
                Some(ConstVal::Op(OpRef::Builtin(b))) => {
                    if b.makes_strings() {
                        return CostStatus::TooExpensive;
                    }
                    self.estimate_builtin_cost(*b, args, state)
                }
                _ => CostStatus::TooExpensive,
            },
            OpRef::Param(_) => CostStatus::TooExpensive,
        }
    }

    fn estimate_cost(&mut self, e: &Expr, state: &mut CostState<'_>) -> CostStatus {
        if state.depth > MAX_COST_DEPTH {
            return CostStatus::TooExpensive;
        }
        match &*e.kind {
            H::Num(_) | H::Decimal(_) | H::Bool(_) => CostStatus::Ok { work: 1, size: Some(1) },
            H::Str(s) => {
                let sz = s.len().max(1);
                CostStatus::Ok { work: 1, size: (sz <= state.budget).then_some(sz) }
            }
            H::Local(l) => {
                let size = match state.lookup_inner_bound(*l) {
                    Some(sz) => sz,
                    None => match state.lit_env.lookup(*l) {
                        Some(Binding::Val(v)) => bounded_val_work(v, state.budget, 0),
                        _ => None,
                    },
                };
                CostStatus::Ok { work: 1, size }
            }
            H::At => {
                let size = match state.except_base_sizes.last().copied() {
                    Some(sz) => sz,
                    None => match state.lit_env.lookup(AT) {
                        Some(Binding::Val(v)) => bounded_val_work(v, state.budget, 0),
                        _ => None,
                    },
                };
                CostStatus::Ok { work: 1, size }
            }
            H::Const(c) => match &self.ip.consts[c.idx()] {
                Some(ConstVal::Value(v)) => CostStatus::Ok { work: 1, size: bounded_val_work(v, state.budget, 0) },
                Some(ConstVal::Def(d)) => {
                    if self.string_makers.applied(*d) {
                        return CostStatus::TooExpensive;
                    }
                    self.estimate_def_call(*d, &[], state)
                }
                _ => CostStatus::TooExpensive,
            },
            H::Builtin { op, args } => self.estimate_builtin_cost(*op, args, state),
            H::Apply { op, args } => self.estimate_apply_cost(*op, args, state),
            H::And(es) | H::Or(es) => match self.estimate_cost_exprs(es, state) {
                Ok((work, _)) => CostStatus::Ok { work, size: Some(1) },
                Err(st) => st,
            },
            H::SetEnum(es) => match self.estimate_cost_exprs(es, state) {
                Ok((work, size)) if es.len() >= 2 => {
                    let Some(sz) = size else {
                        return CostStatus::TooExpensive;
                    };
                    match add_work(work, sz, state.budget) {
                        Some(work) => CostStatus::Ok { work, size: Some(sz) },
                        None => CostStatus::TooExpensive,
                    }
                }
                Ok((work, size)) => CostStatus::Ok { work, size },
                Err(st) => st,
            },
            H::Tuple(es) => match self.estimate_cost_exprs(es, state) {
                Ok((work, size)) => CostStatus::Ok { work, size },
                Err(st) => st,
            },
            H::Quant { bounds, body, .. } => match self.estimate_bounds_body(bounds, body, state) {
                Ok((work, _, _, _)) => CostStatus::Ok { work, size: Some(1) },
                Err(st) => st,
            },
            H::SetFilter { bound, pred } => match self.estimate_bounds_body(std::slice::from_ref(bound), pred, state) {
                Ok((work, iters, elem_sz, _)) => charge_collection_size(work, iters, Some(elem_sz), state.budget),
                Err(st) => st,
            },
            H::SetMap { bounds, expr } => match self.estimate_bounds_body(bounds, expr, state) {
                Ok((work, iters, _, body_sz)) => charge_collection_size(work, iters, body_sz, state.budget),
                Err(st) => st,
            },
            H::FnConstruct { bounds, body } => match self.estimate_bounds_body(bounds, body, state) {
                Ok((work, iters, elem_sz, body_sz)) => {
                    charge_collection_size(work, iters, add_size(Some(elem_sz), body_sz, state.budget), state.budget)
                }
                Err(st) => st,
            },
            H::Choose { vars, set: Some(set), body } => {
                let bound = Bound { vars: vars.clone(), set: set.clone() };
                match self.estimate_bounds_body(&[bound], body, state) {
                    Ok((work, _, elem_sz, _)) => CostStatus::Ok { work, size: Some(elem_sz) },
                    Err(st) => st,
                }
            }
            H::If { cond, then, els } => self.estimate_if_cost(cond, then, els, state),
            H::Case { arms, other } => self.estimate_case_cost(arms, other.as_ref(), state),
            H::Let { defs, body } => self.estimate_let_cost(defs, body, state),
            H::FnApp { func, args } => {
                let (fw, fsz) = match self.estimate_cost(func, state) {
                    CostStatus::Ok { work, size } => (work, size),
                    err => return err,
                };
                let (aw, asz) = match self.estimate_cost_exprs(args, state) {
                    Ok(pair) => pair,
                    Err(st) => return st,
                };
                let Some(key_sz) = asz else {
                    return CostStatus::TooExpensive;
                };
                match add_work(fw, aw, state.budget).and_then(|w| add_work(w, key_sz, state.budget)) {
                    Some(work) => CostStatus::Ok { work, size: fsz },
                    None => CostStatus::TooExpensive,
                }
            }
            H::FnSet { domain, range } => match self.estimate_cost_exprs(&[domain.clone(), range.clone()], state) {
                Ok((work, _)) => CostStatus::Ok { work, size: None },
                Err(st) => st,
            },
            H::Record(fs) => self.estimate_record_cost(fs, false, state),
            H::RecordSet(fs) => self.estimate_record_cost(fs, true, state),
            H::Field { record, .. } => match self.estimate_cost(record, state) {
                CostStatus::Ok { work, size } => match add_work(1, work, state.budget) {
                    Some(work) => CostStatus::Ok { work, size },
                    None => CostStatus::TooExpensive,
                },
                err => err,
            },
            H::Except { base, updates } => self.estimate_except_cost(base, updates, state),
            H::OpArg(_)
            | H::Lambda { .. }
            | H::Choose { set: None, .. }
            | H::CfgLiteral(_)
            | H::Var(_)
            | H::InstVar { .. }
            | H::QuantUnbounded { .. }
            | H::TemporalQuant { .. }
            | H::BoxAction { .. }
            | H::AngleAction { .. }
            | H::Fairness { .. } => CostStatus::TooExpensive,
        }
    }
}

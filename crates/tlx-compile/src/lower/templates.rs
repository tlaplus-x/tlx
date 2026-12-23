//! Parameterized action-template grouping and lowering (`ARCH-07`, `CODE-08`, `CODE-09`).
//!
//! `Interp::split_actions` expands constant `\E` quantifiers in `Next` into
//! `N` logical `Action` entries in `InterpModel::actions`, which preserves
//! exact `-tlc` action spans, `-coverage` attribution, `TLCGet("action")`,
//! trace labels, and `TLX_PARANOID=1` per-action cross-checks.
//!
//! When many split actions share the exact same `Arc<hir::ExprKind>` body and
//! differ only in encodable constant `Binding::Val` locals (for example
//! `\E p \in 1..40000 : ...` or `\E a, b \in 1..200 : ...`), lowering `N`
//! duplicate `ActionFn`s wastes compilation time and memory. This module
//! groups equivalent action families into `K <= N` parameterized `ActionFn`
//! templates (binding varying locals as ordinary `ActionFn::params` `Temp`s)
//! and builds the shared [`ActionDispatch`] table consumed identically by the
//! closure executor, Cranelift JIT, and C backend.

use std::collections::HashMap;
use std::sync::Arc;

use tlx_eval::enumerate::Action;
use tlx_eval::env::{let_cache_key, Binding, Env, OpVal};
use tlx_eval::Interp;
use tlx_layout::{FcnWitness, SetWitness, Shape};
use tlx_sema::hir::{self, LocalId, OpRef, Span};
use tlx_value::{Sym, Value};

use super::consts::{
    covering_int_shape, fit_fixed_fcn, fit_record_columns, fit_tuple_columns, int_bounds, records_share_fields, with_const_fuel,
};
use super::*;
use crate::coverage::Coverage;
use crate::enc::cache::{ActionCacheKey, ReuseSession};

/// Minimum family size to parameterize as a shared `ActionFn` template.
/// Tiny groups (`<= 4`, e.g. 2–4 node models) stay concrete per-instance for
/// maximum constant specialization at negligible compile cost.
const MIN_TEMPLATE_GROUP: usize = 5;

/// Upper bound on encoded parameter-row width (in `u64` words) for a single
/// template parameter.
const MAX_PARAM_WORDS: usize = 64;

/// Upper bound on combined parameter-row width (in `u64` words) across all
/// parameters of one template.
const MAX_PARAM_ROW_WORDS: usize = 128;

/// Upper bound on total `u64` words stored in `ActionDispatch::param_words`
/// (`32 MiB`, protecting `CODE-15` on wide-parameter large families).
const MAX_PARAM_POOL_WORDS: usize = 4 * 1024 * 1024;

/// Maximum distinct atom values admitted into a single `Shape::Atom` parameter.
const MAX_ATOM_UNIVERSE: usize = 1 << 20;

/// Maximum distinct non-parameterizable `ValKind::Other` sub-groups split
/// before routing a large group (`> MAX_CONCRETE_FALLBACK_GROUP`) directly to
/// bounded fallback (prevents O(N^2) splitting on 40,000 distinct lazy values).
const MAX_OTHER_SUBGROUPS: usize = 64;

/// Maximum non-scalar element references collected during bounded parameter
/// shape fitting (`~2 MiB` worst-case temporary pointer scratch).
const MAX_FIT_WORK: usize = 262_144;

/// Maximum recursion depth for bounded parameter shape fitting.
const MAX_FIT_DEPTH: usize = 8;

/// Maximum group size for per-instance concrete fallback when a family cannot
/// be parameterized (protects `CODE-15` against `N = 40,000` unencodable
/// duplicate lowerings).
const MAX_CONCRETE_FALLBACK_GROUP: usize = 256;

/// Canonical representation of one template parameter (`CODE-09`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ParamShape {
    Int,
    Bool,
    Enc(Shape),
}

/// Source provenance of a lowered action template for incremental IR cache
/// invalidation and reuse across layout-widening restarts (`enc::cache`).
#[derive(Clone)]
pub struct ActionTemplateMeta {
    pub first_action: usize,
    pub member_count: usize,
    pub expr_ptr: usize,
    pub param_locals: Vec<LocalId>,
    pub param_shapes: Vec<ParamShape>,
    pub expr: hir::Expr,
    pub base_env: Env,
}

impl ActionTemplateMeta {
    pub(crate) fn cache_key(&self) -> ActionCacheKey {
        ActionCacheKey {
            first_action: self.first_action,
            member_count: self.member_count,
            expr_ptr: self.expr_ptr,
            param_locals: self.param_locals.clone(),
            param_shapes: self.param_shapes.clone(),
        }
    }
}

/// Result of lowering `base.actions()` (`0..N`) into `K <= N` compiled
/// templates and their shared [`ActionDispatch`] table.
pub struct LoweredActions {
    pub templates: Vec<Option<ActionFn>>,
    pub dispatch: ActionDispatch,
    pub meta: Vec<Option<ActionTemplateMeta>>,
    pub reused: u64,
}

/// Structural value classification used to partition a shared-body action
/// family into shape-compatible sub-groups before fitting `ParamShape`s.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum ValKind {
    Int,
    Bool,
    ModelValue,
    Str,
    Tuple(usize),
    Record(Vec<Sym>),
    Set(SetWitness),
    Fcn(FcnWitness, usize),
    Other,
}

/// Equivalence class of one free local's binding across a shared-body group.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum SlotKind {
    Unbound,
    Val(ValKind),
    OpRef(u8, u32),
    Lambda(usize),
    Thunk(usize),
    Name(usize, usize),
    LetCache,
}

fn op_ref_key(r: OpRef) -> (u8, u32) {
    match r {
        OpRef::Def(d) => (0, d.0),
        OpRef::Const(c) => (1, c.0),
        OpRef::Param(l) => (2, l.0),
        OpRef::Builtin(b) => (3, b as u32),
    }
}

fn shape_has_dyn_or_ref(s: &Shape) -> bool {
    let mut found = matches!(s, Shape::Dyn | Shape::Ref(_));
    if !found {
        s.for_each_child(|c| found |= shape_has_dyn_or_ref(c));
    }
    found
}

/// Non-forcing representation-exact equality: checks `Arc` pointer identity
/// first (including `LazyFcn` / `LazySet` shared across an outer binding) and
/// only invokes `Value::exact_eq` when both values are recursively inert
/// (`tlx_value::order::self_comparison_is_inert`). Never materializes lazy
/// sets or functions.
fn safe_exact_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::LazyFcn(x), Value::LazyFcn(y)) => std::ptr::addr_eq(Arc::as_ptr(x), Arc::as_ptr(y)),
        (Value::LazySet(x), Value::LazySet(y)) => Arc::ptr_eq(x, y),
        (Value::Set(x), Value::Set(y)) | (Value::Tuple(x), Value::Tuple(y)) if Arc::ptr_eq(x, y) => true,
        (Value::Record(x), Value::Record(y)) if Arc::ptr_eq(x, y) => true,
        (Value::Fcn(x, dx), Value::Fcn(y, dy)) if dx == dy && Arc::ptr_eq(x, y) => true,
        _ => tlx_value::order::self_comparison_is_inert(a) && tlx_value::order::self_comparison_is_inert(b) && a.exact_eq(b),
    }
}

fn classify_value(v: &Value) -> ValKind {
    match v {
        Value::Int(_) => ValKind::Int,
        Value::Bool(_) => ValKind::Bool,
        Value::ModelValue(_) => ValKind::ModelValue,
        Value::Str(_) => ValKind::Str,
        Value::Interval(..) if tlx_value::order::self_comparison_is_inert(v) => ValKind::Set(SetWitness::Interval),
        Value::Tuple(es) if es.len() <= MAX_PARAM_WORDS && tlx_value::order::self_comparison_is_inert(v) => ValKind::Tuple(es.len()),
        Value::Record(fs) if fs.len() <= MAX_PARAM_WORDS && tlx_value::order::self_comparison_is_inert(v) => {
            ValKind::Record(fs.iter().map(|(s, _)| *s).collect())
        }
        Value::Set(es) if es.len() <= MAX_PARAM_WORDS * 64 && v.is_normal() && tlx_value::order::self_comparison_is_inert(v) => {
            ValKind::Set(SetWitness::Enumerated)
        }
        Value::Fcn(ps, dk) if ps.len() <= MAX_PARAM_WORDS && tlx_value::order::self_comparison_is_inert(v) => {
            ValKind::Fcn(FcnWitness::from_dom(*dk), ps.len())
        }
        _ => ValKind::Other,
    }
}

fn classify_binding(b: Option<&Binding>) -> SlotKind {
    match b {
        None => SlotKind::Unbound,
        Some(Binding::Val(v)) => SlotKind::Val(classify_value(v)),
        Some(Binding::Op(OpVal::Ref(r))) => {
            let (tag, id) = op_ref_key(*r);
            SlotKind::OpRef(tag, id)
        }
        Some(Binding::Op(OpVal::Lambda(lam))) => SlotKind::Lambda(Arc::as_ptr(lam) as usize),
        Some(Binding::Thunk(t)) => SlotKind::Thunk(Arc::as_ptr(t) as usize),
        Some(Binding::Name(id, env)) => SlotKind::Name(id.index(), env.ptr_id()),
        Some(Binding::LetCache(_)) => SlotKind::LetCache,
    }
}

/// Collect the sorted, deduplicated set of free `LocalId`s (plus any
/// referenced `LET` cache keys) read by `e`, respecting inner HIR binders via
/// `crate::binding::check_let_scoped`. Returns `None` on cyclic/pending/deep
/// `LET`s so callers fall back safely.
fn collect_free_locals(ip: &Interp, e: &hir::Expr) -> Option<Vec<LocalId>> {
    let mut let_locals = Vec::new();
    let mut locals = Vec::new();
    let ok = crate::binding::check_let_scoped(
        ip,
        e,
        Some(64),
        &mut |_| true,
        &mut |d| {
            if ip.prog.def_is_let(d) {
                let_locals.push(let_cache_key(d));
            }
            true
        },
        &mut |l| {
            locals.push(l);
            true
        },
    );
    if !ok {
        return None;
    }
    locals.extend(let_locals);
    locals.sort_unstable();
    locals.dedup();
    Some(locals)
}

/// Result of partitioning a shared-body action bucket by free-local bindings.
enum EnvPartition {
    /// Candidate sub-group that may be lowered as a parameterized template.
    Template(Vec<usize>),
    /// Large non-parameterizable group routed straight to bounded fallback.
    FallbackOnly(Vec<usize>),
}

/// Partition `members` with identical `(expr_ptr, expr_span)` into sub-groups
/// that share exact non-parameter bindings and compatible value kinds for
/// every free local.
fn partition_by_env(actions: &[Action], members: &[usize], free_locals: &[LocalId]) -> Vec<EnvPartition> {
    let mut order: Vec<Vec<SlotKind>> = Vec::new();
    let mut buckets: HashMap<Vec<SlotKind>, Vec<usize>> = HashMap::new();
    for &idx in members {
        let env = &actions[idx].env;
        let sig: Vec<SlotKind> = free_locals.iter().map(|&l| classify_binding(env.lookup(l))).collect();
        if let Some(group) = buckets.get_mut(&sig) {
            group.push(idx);
        } else {
            order.push(sig.clone());
            buckets.insert(sig, vec![idx]);
        }
    }
    let mut out = Vec::with_capacity(order.len());
    for sig in order {
        let group = buckets.remove(&sig).expect("bucket exists");
        if sig.contains(&SlotKind::LetCache) {
            if group.len() > MAX_CONCRETE_FALLBACK_GROUP {
                out.push(EnvPartition::FallbackOnly(group));
            }
            continue;
        }
        // Any `ValKind::Other` local cannot be parameterized, so split further
        // unless every member binds the exact same (inert or pointer-equal) value.
        let other_locals: Vec<LocalId> =
            free_locals.iter().zip(&sig).filter_map(|(&l, k)| matches!(k, SlotKind::Val(ValKind::Other)).then_some(l)).collect();
        if other_locals.is_empty() {
            out.push(EnvPartition::Template(group));
        } else {
            split_by_exact_vals(actions, group, &other_locals, &mut out);
        }
    }
    out
}

fn split_by_exact_vals(actions: &[Action], group: Vec<usize>, other_locals: &[LocalId], out: &mut Vec<EnvPartition>) {
    let cap_subgroups = group.len() > MAX_CONCRETE_FALLBACK_GROUP;
    let mut subs: Vec<Vec<usize>> = Vec::new();
    for &idx in &group {
        let env = &actions[idx].env;
        let found = subs.iter_mut().find(|sub| {
            let rep_env = &actions[sub[0]].env;
            other_locals.iter().all(|&l| match (env.lookup(l), rep_env.lookup(l)) {
                (Some(Binding::Val(a)), Some(Binding::Val(b))) => safe_exact_eq(a, b),
                _ => false,
            })
        });
        match found {
            Some(sub) => sub.push(idx),
            None => {
                if cap_subgroups && subs.len() >= MAX_OTHER_SUBGROUPS {
                    // Too many distinct unparameterizable values in a large group:
                    // avoid O(N^2) splitting and route straight to bounded fallback.
                    out.push(EnvPartition::FallbackOnly(group));
                    return;
                }
                subs.push(vec![idx]);
            }
        }
    }
    out.extend(subs.into_iter().map(EnvPartition::Template));
}

/// Fit an `Atom` shape for homogeneous `ModelValue` or `Str` values,
/// deduplicating by `Sym` before cloning and preferring an already-interned
/// `Shape::Atom` that covers all distinct values.
fn fit_atom_param_shape(typing: &Typing, vals: &[&Value]) -> Option<Shape> {
    let is_mv = matches!(vals.first()?, Value::ModelValue(_));
    let mut syms: Vec<Sym> = Vec::new();
    let mut seen: std::collections::HashSet<Sym> = std::collections::HashSet::new();
    for v in vals {
        let sym = match (is_mv, *v) {
            (true, Value::ModelValue(s)) | (false, Value::Str(s)) => *s,
            _ => return None,
        };
        if seen.insert(sym) {
            if syms.len() >= MAX_ATOM_UNIVERSE {
                return None;
            }
            syms.push(sym);
        }
    }
    let mut unique: Vec<Value> = syms.into_iter().map(|s| if is_mv { Value::ModelValue(s) } else { Value::Str(s) }).collect();
    unique.sort();
    // Verify mutual TLC comparability (rejects mixed incomparable typed model values).
    if Value::set_from(unique.clone()).is_err() {
        return None;
    }
    for sid in 0..typing.num_shapes() as ShapeId {
        if let Shape::Atom(u) = typing.shape(sid) {
            if unique.iter().all(|v| u.binary_search(v).is_ok()) {
                return Some(Shape::Atom(u.clone()));
            }
        }
    }
    Some(Shape::Atom(Arc::from(unique)))
}

/// Finalize a `Shape::Set` candidate with witness `witness` and observed
/// `max_card`, verifying it is bitset-or-small-array encodable within
/// `MAX_PARAM_WORDS` and contains no `Dyn`/`Ref`/dynamic witness.
fn finalize_set_param_shape(elem: Shape, max_card: usize, witness: SetWitness) -> Option<Shape> {
    if shape_has_dyn_or_ref(&elem) || elem.has_dynamic_witness() {
        return None;
    }
    if witness != SetWitness::Enumerated && !matches!(elem, Shape::Never | Shape::Int { .. }) {
        return None;
    }
    let max_card = tlx_layout::layout::bitset_universe(&elem).map_or(max_card, |u| u as usize);
    let shape = Shape::Set { elem: Box::new(elem), max_card, witness };
    (tlx_layout::layout::words(&shape) <= MAX_PARAM_WORDS).then_some(shape)
}

/// Fit a `Shape::Set` over homogeneous `Value::Interval`s directly from their
/// `(lo, hi)` bounds in O(N) time and O(1) memory (never enumerating elements).
fn fit_interval_param_shape(typing: &Typing, vals: &[&Value]) -> Option<Shape> {
    let mut min_lo = i64::MAX;
    let mut max_hi = i64::MIN;
    let mut max_card = 0usize;
    for v in vals {
        let Value::Interval(lo, hi) = **v else { return None };
        if !tlx_value::order::self_comparison_is_inert(v) {
            return None;
        }
        let len = if hi < lo { 0usize } else { usize::try_from((hi as i128) - (lo as i128) + 1).ok()? };
        if len > 0 {
            min_lo = min_lo.min(lo);
            max_hi = max_hi.max(hi);
            max_card = max_card.max(len);
            if max_card > MAX_PARAM_WORDS * 64 {
                return None;
            }
        }
    }
    let elem = if max_card == 0 { Shape::Never } else { covering_int_shape(typing, min_lo, max_hi) };
    finalize_set_param_shape(elem, max_card, SetWitness::Interval)
}

/// Fit a `Shape::Set` over homogeneous finite `Value::Set`s using O(1)-memory
/// streaming for scalar elements and a strict element-reference budget for
/// compound elements.
fn fit_enumerated_set_param_shape(typing: &Typing, vals: &[&Value], depth: usize, work_budget: &mut usize) -> Option<Shape> {
    let mut max_card = 0usize;
    let mut first_elem: Option<&Value> = None;
    for v in vals {
        let Value::Set(es) = *v else { return None };
        if !v.is_normal() || es.len() > MAX_PARAM_WORDS * 64 {
            return None;
        }
        max_card = max_card.max(es.len());
        if first_elem.is_none() {
            first_elem = es.first();
        }
    }
    let Some(sample) = first_elem else {
        return finalize_set_param_shape(Shape::Never, 0, SetWitness::Enumerated);
    };
    // Streaming scalar fast paths: zero temporary element allocation across 40k+ actions.
    match sample {
        Value::Int(_) => {
            let (mut lo, mut hi) = (i64::MAX, i64::MIN);
            for v in vals {
                let Value::Set(es) = *v else { return None };
                for e in es.iter() {
                    let Value::Int(n) = *e else { return None };
                    lo = lo.min(n);
                    hi = hi.max(n);
                }
            }
            return finalize_set_param_shape(covering_int_shape(typing, lo, hi), max_card, SetWitness::Enumerated);
        }
        Value::Bool(_) => {
            for v in vals {
                let Value::Set(es) = *v else { return None };
                if !es.iter().all(|e| matches!(e, Value::Bool(_))) {
                    return None;
                }
            }
            return finalize_set_param_shape(Shape::Bool, max_card, SetWitness::Enumerated);
        }
        Value::ModelValue(_) | Value::Str(_) => {
            let is_mv = matches!(sample, Value::ModelValue(_));
            let mut syms: Vec<Sym> = Vec::new();
            let mut seen: std::collections::HashSet<Sym> = std::collections::HashSet::new();
            for v in vals {
                let Value::Set(es) = *v else { return None };
                for e in es.iter() {
                    let sym = match (is_mv, e) {
                        (true, Value::ModelValue(s)) | (false, Value::Str(s)) => *s,
                        _ => return None,
                    };
                    if seen.insert(sym) {
                        if syms.len() >= MAX_ATOM_UNIVERSE {
                            return None;
                        }
                        syms.push(sym);
                    }
                }
            }
            let unique_vals: Vec<Value> = syms.into_iter().map(|s| if is_mv { Value::ModelValue(s) } else { Value::Str(s) }).collect();
            let refs: Vec<&Value> = unique_vals.iter().collect();
            let elem = fit_atom_param_shape(typing, &refs)?;
            return finalize_set_param_shape(elem, max_card, SetWitness::Enumerated);
        }
        _ => {}
    }
    // Compound set elements: collect bounded `&Value` references without cloning.
    let mut inner: Vec<&Value> = Vec::new();
    for v in vals {
        let Value::Set(es) = *v else { return None };
        if es.len() > *work_budget {
            return None;
        }
        *work_budget -= es.len();
        inner.extend(es.iter());
    }
    let elem = fit_shape_bounded(typing, &inner, depth + 1, work_budget)?;
    finalize_set_param_shape(elem, max_card, SetWitness::Enumerated)
}

/// Bounded, non-cloning parameter shape fitter for template values (`CODE-15`),
/// sharing integer-range, tuple/record column, and fixed-domain function
/// traversal with `lower::consts` (`CODE-08`) while preserving direct interval
/// bounds, witness rejection, and strict work limits.
fn fit_shape_bounded(typing: &Typing, vals: &[&Value], depth: usize, work_budget: &mut usize) -> Option<Shape> {
    if vals.is_empty() || depth > MAX_FIT_DEPTH {
        return None;
    }
    let shape = match *vals[0] {
        Value::Int(_) => {
            let (lo, hi) = int_bounds(vals.iter().copied())?;
            covering_int_shape(typing, lo, hi)
        }
        Value::Bool(_) => {
            if !vals.iter().all(|v| matches!(v, Value::Bool(_))) {
                return None;
            }
            Shape::Bool
        }
        Value::ModelValue(_) | Value::Str(_) => fit_atom_param_shape(typing, vals)?,
        Value::Interval(..) => return fit_interval_param_shape(typing, vals),
        Value::Set(_) => return fit_enumerated_set_param_shape(typing, vals, depth, work_budget),
        Value::Tuple(_) => {
            let parts = fit_tuple_columns(vals, Some(MAX_PARAM_WORDS), |col| fit_shape_bounded(typing, col, depth + 1, work_budget))?;
            Shape::Tuple(parts.into())
        }
        Value::Record(ref first) => {
            if first.len() > MAX_PARAM_WORDS || !records_share_fields(vals, first) {
                return None;
            }
            fit_record_columns(vals, first, |col| fit_shape_bounded(typing, col, depth + 1, work_budget))?
        }
        Value::Fcn(..) => fit_fixed_fcn(vals, Some(MAX_PARAM_WORDS), false, Some(work_budget), |range, budget| {
            if range.is_empty() {
                Some(Shape::Never)
            } else {
                fit_shape_bounded(typing, range, depth + 1, budget.expect("template work budget"))
            }
        })?,
        Value::LazySet(_) | Value::LazyFcn(_) => return None,
    };
    if shape_has_dyn_or_ref(&shape) || shape.has_dynamic_witness() || tlx_layout::layout::words(&shape) > MAX_PARAM_WORDS {
        return None;
    }
    Some(shape)
}

/// Encode one constant parameter value into `out` under its verified `Ty`
/// (strict witness-preserving encoding for `Ty::Enc`).
fn encode_param_value(typing: &Typing, ty: Ty, v: &Value, out: &mut Vec<u64>) -> bool {
    match ty {
        Ty::Int => {
            let Value::Int(n) = v else { return false };
            out.push(*n as u64);
            true
        }
        Ty::Bool => {
            let Value::Bool(b) = v else { return false };
            out.push(*b as u64);
            true
        }
        Ty::Enc(sid) => {
            let w = typing.words(sid) as usize;
            let start = out.len();
            out.resize(start + w, 0);
            let Ok(norm) = with_const_fuel(|| v.normalize()) else {
                out.truncate(start);
                return false;
            };
            if tlx_layout::layout::encode(typing.shape(sid), &norm, &mut out[start..start + w]).is_err() {
                out.truncate(start);
                return false;
            }
            true
        }
        Ty::Val => false,
    }
}

/// Prepared parameterization plan for one shared-body action sub-group.
struct PreparedGroup {
    param_locals: Vec<LocalId>,
    param_shapes: Vec<ParamShape>,
    base_env: Env,
}

impl Lowerer<'_> {
    /// Fit parameter shapes for all varying `Binding::Val` locals in `group`
    /// while keeping constant and non-value bindings in `base_env`.
    fn prepare_template_group(&self, actions: &[Action], group: &[usize], free_locals: &[LocalId]) -> Option<PreparedGroup> {
        let rep_env = &actions[group[0]].env;
        let mut param_locals = Vec::new();
        let mut param_shapes = Vec::new();
        let mut base_entries = Vec::new();

        for &l in free_locals {
            let Some(first_b) = rep_env.lookup(l) else { continue };
            let Binding::Val(first_v) = first_b else {
                base_entries.push((l, first_b.clone()));
                continue;
            };
            let all_same = group[1..].iter().all(|&idx| match actions[idx].env.lookup(l) {
                Some(Binding::Val(v)) => safe_exact_eq(v, first_v),
                _ => false,
            });
            if all_same {
                base_entries.push((l, first_b.clone()));
                continue;
            }
            let shape = self.fit_param_shape(actions, group, l)?;
            param_locals.push(l);
            param_shapes.push(shape);
        }

        let base_env = if base_entries.is_empty() { Env::default() } else { Env::default().bind_all(base_entries) };
        Some(PreparedGroup { param_locals, param_shapes, base_env })
    }

    fn fit_param_shape(&self, actions: &[Action], group: &[usize], l: LocalId) -> Option<ParamShape> {
        let mut vals: Vec<&Value> = Vec::with_capacity(group.len());
        for &idx in group {
            let Some(Binding::Val(v)) = actions[idx].env.lookup(l) else { return None };
            vals.push(v);
        }
        if vals.iter().all(|v| matches!(v, Value::Int(_))) {
            return Some(ParamShape::Int);
        }
        if vals.iter().all(|v| matches!(v, Value::Bool(_))) {
            return Some(ParamShape::Bool);
        }
        let mut work_budget = MAX_FIT_WORK;
        let shape = fit_shape_bounded(&self.typing, &vals, 0, &mut work_budget)?;
        Some(ParamShape::Enc(shape))
    }

    /// Lower all logical actions (`0..N`) into `K <= N` compiled templates and
    /// their shared [`ActionDispatch`] table.
    pub(crate) fn lower_actions_templated(
        &mut self,
        actions: &[Action],
        mut reuse: Option<&mut ReuseSession<'_>>,
        notes: &mut Vec<String>,
    ) -> LoweredActions {
        let n = actions.len();
        if n < MIN_TEMPLATE_GROUP {
            return self.lower_actions_concrete(actions, reuse, notes);
        }

        // Group logical action indices by exact shared `(Arc::as_ptr(&expr.kind), span)`.
        let mut expr_order: Vec<(usize, Span)> = Vec::new();
        let mut expr_buckets: HashMap<(usize, Span), Vec<usize>> = HashMap::new();
        for (i, a) in actions.iter().enumerate() {
            let key = (Arc::as_ptr(&a.expr.kind) as usize, a.expr.span);
            if let Some(bucket) = expr_buckets.get_mut(&key) {
                bucket.push(i);
            } else {
                expr_order.push(key);
                expr_buckets.insert(key, vec![i]);
            }
        }

        // Identify candidate template groups (`>= MIN_TEMPLATE_GROUP`) keyed by
        // their first logical action index, leaving all other actions as
        // declaration-order singletons so non-templated specs preserve exact
        // 1:1 identity dispatch.
        struct CandidateGroup {
            members: Vec<usize>,
            expr_ptr: usize,
            free_locals: Arc<[LocalId]>,
        }
        enum GroupAction {
            TryTemplate(CandidateGroup),
            FallbackOnly(Vec<usize>),
        }
        let mut group_at: HashMap<usize, GroupAction> = HashMap::new();
        let mut in_group = vec![false; n];
        for (expr_ptr, span) in expr_order {
            let bucket = expr_buckets.remove(&(expr_ptr, span)).expect("bucket exists");
            if bucket.len() < MIN_TEMPLATE_GROUP {
                continue;
            }
            let Some(free_locals) = collect_free_locals(self.ip, &actions[bucket[0]].expr) else {
                if bucket.len() > MAX_CONCRETE_FALLBACK_GROUP {
                    for &idx in &bucket {
                        in_group[idx] = true;
                    }
                    group_at.insert(bucket[0], GroupAction::FallbackOnly(bucket));
                }
                continue;
            };
            let free_locals: Arc<[LocalId]> = free_locals.into();
            for part in partition_by_env(actions, &bucket, &free_locals) {
                match part {
                    EnvPartition::Template(sub) => {
                        if sub.len() < MIN_TEMPLATE_GROUP {
                            continue;
                        }
                        for &idx in &sub {
                            in_group[idx] = true;
                        }
                        group_at.insert(
                            sub[0],
                            GroupAction::TryTemplate(CandidateGroup { members: sub, expr_ptr, free_locals: free_locals.clone() }),
                        );
                    }
                    EnvPartition::FallbackOnly(sub) => {
                        for &idx in &sub {
                            in_group[idx] = true;
                        }
                        group_at.insert(sub[0], GroupAction::FallbackOnly(sub));
                    }
                }
            }
        }

        let mut templates: Vec<Option<ActionFn>> = Vec::new();
        let mut meta: Vec<Option<ActionTemplateMeta>> = Vec::new();
        let mut entries: Vec<Option<(u32, u32)>> = vec![None; n];
        let mut param_words: Vec<u64> = Vec::new();
        let mut reused = 0u64;

        for idx in 0..n {
            if let Some(action) = group_at.remove(&idx) {
                match action {
                    GroupAction::TryTemplate(group) => {
                        let handled = self.try_lower_template_group(
                            &group.members,
                            group.expr_ptr,
                            actions,
                            &group.free_locals,
                            reuse.as_deref_mut(),
                            &mut templates,
                            &mut meta,
                            &mut entries,
                            &mut param_words,
                            &mut reused,
                            notes,
                        );
                        if !handled {
                            self.fallback_concrete_group(
                                &group.members,
                                actions,
                                reuse.as_deref_mut(),
                                &mut templates,
                                &mut meta,
                                &mut entries,
                                &mut reused,
                                notes,
                            );
                        }
                    }
                    GroupAction::FallbackOnly(members) => {
                        self.fallback_concrete_group(
                            &members,
                            actions,
                            reuse.as_deref_mut(),
                            &mut templates,
                            &mut meta,
                            &mut entries,
                            &mut reused,
                            notes,
                        );
                    }
                }
            } else if !in_group[idx] {
                self.push_concrete_action(
                    idx,
                    &actions[idx],
                    reuse.as_deref_mut(),
                    &mut templates,
                    &mut meta,
                    &mut entries,
                    &mut reused,
                    notes,
                );
            }
        }

        let dispatch = ActionDispatch { entries, param_words };
        LoweredActions { templates, dispatch, meta, reused }
    }

    fn lower_actions_concrete(
        &mut self,
        actions: &[Action],
        mut reuse: Option<&mut ReuseSession<'_>>,
        notes: &mut Vec<String>,
    ) -> LoweredActions {
        let n = actions.len();
        let mut templates = Vec::with_capacity(n);
        let mut meta = Vec::with_capacity(n);
        let mut entries = vec![None; n];
        let mut reused = 0u64;
        for (i, a) in actions.iter().enumerate() {
            self.push_concrete_action(i, a, reuse.as_deref_mut(), &mut templates, &mut meta, &mut entries, &mut reused, notes);
        }
        LoweredActions { templates, dispatch: ActionDispatch { entries, param_words: Vec::new() }, meta, reused }
    }

    #[allow(clippy::too_many_arguments)]
    fn push_concrete_action(
        &mut self,
        idx: usize,
        a: &Action,
        reuse: Option<&mut ReuseSession<'_>>,
        templates: &mut Vec<Option<ActionFn>>,
        meta: &mut Vec<Option<ActionTemplateMeta>>,
        entries: &mut [Option<(u32, u32)>],
        reused: &mut u64,
        notes: &mut Vec<String>,
    ) {
        let m = ActionTemplateMeta {
            first_action: idx,
            member_count: 1,
            expr_ptr: Arc::as_ptr(&a.expr.kind) as usize,
            param_locals: Vec::new(),
            param_shapes: Vec::new(),
            expr: a.expr.clone(),
            base_env: a.env.clone(),
        };
        let key = m.cache_key();
        let lowered = if let Some(f) = reuse.and_then(|r| r.reuse_template(&key, self)) {
            *reused += 1;
            Some(f)
        } else {
            self.lower_action(a).map_err(|e| notes.push(format!("action {} interpreted: {}", a.name, e.0))).ok()
        };
        let tpl_idx = templates.len() as u32;
        if lowered.is_some() {
            entries[idx] = Some((tpl_idx, 0));
        }
        meta.push(lowered.as_ref().map(|_| m));
        templates.push(lowered);
    }

    #[allow(clippy::too_many_arguments)]
    fn fallback_concrete_group(
        &mut self,
        group: &[usize],
        actions: &[Action],
        mut reuse: Option<&mut ReuseSession<'_>>,
        templates: &mut Vec<Option<ActionFn>>,
        meta: &mut Vec<Option<ActionTemplateMeta>>,
        entries: &mut [Option<(u32, u32)>],
        reused: &mut u64,
        notes: &mut Vec<String>,
    ) {
        if group.len() > MAX_CONCRETE_FALLBACK_GROUP {
            notes.push(format!(
                "action {} ({} instances) interpreted: parameter values not representable as a compiled template",
                actions[group[0]].name,
                group.len()
            ));
            return;
        }
        for &idx in group {
            self.push_concrete_action(idx, &actions[idx], reuse.as_deref_mut(), templates, meta, entries, reused, notes);
        }
    }

    /// Attempt to lower `sub` (`sub.len() >= MIN_TEMPLATE_GROUP`) as a single
    /// parameterized template. Returns `true` if `sub` was handled (either as
    /// a compiled template or as a large unlowerable group left interpreted),
    /// or `false` if the caller should fall back to concrete per-instance
    /// lowering.
    #[allow(clippy::too_many_arguments)]
    fn try_lower_template_group(
        &mut self,
        sub: &[usize],
        expr_ptr: usize,
        actions: &[Action],
        free_locals: &[LocalId],
        reuse: Option<&mut ReuseSession<'_>>,
        templates: &mut Vec<Option<ActionFn>>,
        meta: &mut Vec<Option<ActionTemplateMeta>>,
        entries: &mut [Option<(u32, u32)>],
        param_words: &mut Vec<u64>,
        reused: &mut u64,
        notes: &mut Vec<String>,
    ) -> bool {
        let Some(prep) = self.prepare_template_group(actions, sub, free_locals) else {
            return false;
        };
        // Register parameter shapes in `self.typing` and encode every row.
        let mut param_tys = Vec::with_capacity(prep.param_shapes.len());
        let mut row_words = 0usize;
        for ps in &prep.param_shapes {
            let ty = match ps {
                ParamShape::Int => Ty::Int,
                ParamShape::Bool => Ty::Bool,
                ParamShape::Enc(shape) => Ty::Enc(self.sid(shape)),
            };
            let Some(w) = ActionDispatch::param_word_width(&self.typing, ty) else { return false };
            let Some(next) = row_words.checked_add(w) else { return false };
            row_words = next;
            param_tys.push(ty);
        }
        if row_words > MAX_PARAM_ROW_WORDS || row_words.checked_mul(8).is_none_or(|b| i32::try_from(b).is_err()) {
            return false;
        }
        let param_base = param_words.len();
        let Some(row_total) = sub.len().checked_mul(row_words) else {
            return false;
        };
        if param_base.checked_add(row_total).is_none_or(|end| end > MAX_PARAM_POOL_WORDS || u32::try_from(end).is_err()) {
            return false;
        }

        let mut encoded_rows = Vec::with_capacity(row_total);
        if row_words > 0 {
            for &idx in sub {
                let env = &actions[idx].env;
                for (&local, &ty) in prep.param_locals.iter().zip(&param_tys) {
                    let Some(Binding::Val(v)) = env.lookup(local) else { return false };
                    if !encode_param_value(&self.typing, ty, v, &mut encoded_rows) {
                        return false;
                    }
                }
            }
        }

        let rep = &actions[sub[0]];
        let tpl_meta = ActionTemplateMeta {
            first_action: sub[0],
            member_count: sub.len(),
            expr_ptr,
            param_locals: prep.param_locals.clone(),
            param_shapes: prep.param_shapes.clone(),
            expr: rep.expr.clone(),
            base_env: prep.base_env.clone(),
        };
        let cache_key = tpl_meta.cache_key();

        let (tpl_fn, was_reused) = if let Some(cached_fn) = reuse.and_then(|r| r.reuse_template(&cache_key, self)) {
            *reused += sub.len() as u64;
            (Ok(cached_fn), true)
        } else {
            let param_pairs: Vec<(LocalId, Ty)> = prep.param_locals.iter().copied().zip(param_tys.iter().copied()).collect();
            (self.lower_action_template(rep.name.clone(), &rep.expr, &prep.base_env, &param_pairs), false)
        };

        let tpl_fn = match tpl_fn {
            Ok(f) => {
                // For moderate-sized groups (<= INLINE_MAX_FNS), if template
                // lowering degraded typing/interpreter coverage compared to a
                // concrete sample instance, prefer concrete specialization.
                if !was_reused && sub.len() <= crate::cgen::INLINE_MAX_FNS {
                    let tpl_cov = Coverage::of_stmt(&f.body);
                    if tpl_cov.interp > 0 || tpl_cov.boxed > 0 {
                        if let Ok(sample) = self.lower_action(rep) {
                            let sc = Coverage::of_stmt(&sample.body);
                            if (sc.interp, sc.boxed) < (tpl_cov.interp, tpl_cov.boxed) {
                                return false;
                            }
                        }
                    }
                }
                f
            }
            Err(e) => {
                if sub.len() <= crate::cgen::INLINE_MAX_FNS {
                    return false;
                }
                notes.push(format!("action {} ({} instances) interpreted: {}", rep.name, sub.len(), e.0));
                return true;
            }
        };

        let tpl_idx = templates.len() as u32;
        if row_words > 0 {
            param_words.extend_from_slice(&encoded_rows);
            for (k, &act_idx) in sub.iter().enumerate() {
                entries[act_idx] = Some((tpl_idx, (param_base + k * row_words) as u32));
            }
        } else {
            for &act_idx in sub {
                entries[act_idx] = Some((tpl_idx, 0));
            }
        }
        templates.push(Some(tpl_fn));
        meta.push(Some(tpl_meta));
        true
    }
}

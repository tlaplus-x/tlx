//! Bounded `tlx-sema::optimize::ConstOracle` backed by [`Interp::eval`].
//!
//! Enforces a single eager-bounded value invariant (`<= MAX_SET_CARD` elements
//! per collection, `<= MAX_CONST_NODES` tree nodes and string bytes,
//! `<= MAX_CONST_DEPTH` nesting depth, `<= MAX_ORACLE_EVAL_WORK` evaluation
//! work) at static HIR admission and at every collection constructor before
//! calling `Interp::eval` under `Interp::without_effects` and `Ctx::NONE`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::Arc;

use tlx_base::hash::FxMap;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{Bound, BoundVars, ExceptKey, Expr, ExprKind};
use tlx_sema::optimize::{ConstOracle, RawConst, MAX_CONST_DEPTH, MAX_CONST_NODES, MAX_SET_CARD};
use tlx_value::{FcnKind, LazySet, Value};

use crate::{
    env::{Binding, Env},
    eval::Ctx,
    Interp,
};

const MAX_ORACLE_CACHE: usize = 256;
const MAX_ORACLE_EVAL_WORK: usize = 4096;
/// `2^8 = 256 == MAX_SET_CARD`, bounding `SUBSET S` at construction.
const MAX_POWERSET_BASE: usize = 8;

/// Bounded `tlx-sema::optimize::ConstOracle` backed by [`Interp::eval`].
///
/// Scoped to a single symmetry-certification call and dropped immediately
/// afterwards. Cached entries retain a clone of `Arc<ExprKind>` so pointer
/// identities remain valid and cannot be reused during the call (`CODE-11`).
pub(crate) struct InterpConstOracle<'a> {
    ip: &'a Arc<Interp>,
    cache: RefCell<FxMap<usize, (Arc<ExprKind>, Option<(RawConst, bool)>)>>,
}

impl<'a> InterpConstOracle<'a> {
    pub(crate) fn new(ip: &'a Arc<Interp>) -> Self {
        Self { ip, cache: RefCell::new(FxMap::default()) }
    }

    fn eval_cached(&self, expr: &Expr) -> Option<(RawConst, bool)> {
        let key = Arc::as_ptr(&expr.kind) as usize;
        if let Some((pinned, res)) = self.cache.borrow().get(&key) {
            if Arc::ptr_eq(pinned, &expr.kind) {
                return res.clone();
            }
        }
        let result = eval_closed_with_interp(self.ip, expr);
        let mut cache = self.cache.borrow_mut();
        if cache.len() < MAX_ORACLE_CACHE {
            cache.insert(key, (expr.kind.clone(), result.clone()));
        }
        result
    }
}

impl ConstOracle for InterpConstOracle<'_> {
    fn eval_closed(&self, expr: &Expr) -> Option<RawConst> {
        self.eval_cached(expr).map(|(raw, _)| raw)
    }

    fn is_materialized_closed(&self, expr: &Expr) -> bool {
        self.eval_cached(expr).is_some_and(|(_, normal)| normal)
    }
}

fn eval_closed_with_interp(ip: &Arc<Interp>, expr: &Expr) -> Option<(RawConst, bool)> {
    let mut hir_budget = MAX_ORACLE_EVAL_WORK;
    if !tlx_sema::optimize::is_closed_expr(expr) || !is_admitted_hir(ip, expr, false, &mut hir_budget) {
        return None;
    }
    let val = ip.without_effects(|| {
        let mut work = MAX_ORACLE_EVAL_WORK;
        let env = Env::default();
        check_bounded(ip, expr, &env, &mut work).then(|| ip.eval(expr, &env, &Ctx::NONE).ok()).flatten()
    })?;
    let is_normal = val.is_normal();
    let mut nodes = 0usize;
    let raw = value_to_raw_const(&val, 0, &mut nodes, true)?;
    Some((raw, is_normal))
}

fn charge(budget: &mut usize, cost: usize) -> bool {
    match budget.checked_sub(cost) {
        Some(rem) => {
            *budget = rem;
            true
        }
        None => {
            *budget = 0;
            false
        }
    }
}

fn is_pure_o1_builtin(op: B) -> bool {
    matches!(
        op,
        B::Not
            | B::Implies
            | B::Equiv
            | B::Eq
            | B::Neq
            | B::Lt
            | B::Le
            | B::Gt
            | B::Ge
            | B::Plus
            | B::Minus
            | B::Mul
            | B::Div
            | B::Mod
            | B::Pow
            | B::Neg
            | B::Gcd
            | B::TLCEval
            | B::TLCModelValue
            | B::Choose
    )
}

fn is_allowed_builtin(op: B) -> bool {
    is_pure_o1_builtin(op)
        || matches!(
            op,
            B::Boolean
                | B::In
                | B::NotIn
                | B::SubsetEq
                | B::ColonGt
                | B::AtAt
                | B::Domain
                | B::Cup
                | B::Cap
                | B::SetMinus
                | B::Union
                | B::Times
                | B::Subset
                | B::KSubset
                | B::DotDot
                | B::Cardinality
                | B::Len
                | B::Head
                | B::Tail
                | B::Append
                | B::Concat
                | B::SubSeq
                | B::MapThenFoldSet
        )
}

/// Static `O(1)`-per-node HIR admission gate: rejects unsupported constructs
/// (`RecordSet`, infinite sets, bags, exotic/higher-order/effectful/
/// overridden builtins, uncached definition-backed constants, oversized
/// literals/constants) before evaluation.
fn is_admitted_hir(ip: &Interp, e: &Expr, allow_lambda: bool, budget: &mut usize) -> bool {
    if !charge(budget, 1) {
        return false;
    }
    match &*e.kind {
        ExprKind::RecordSet(_) => false,
        ExprKind::Lambda { body, .. } => allow_lambda && is_admitted_hir(ip, body, false, budget),
        ExprKind::Str(s) => s.len() <= MAX_CONST_NODES,
        ExprKind::Tuple(es) | ExprKind::SetEnum(es) => es.len() <= MAX_SET_CARD && es.iter().all(|c| is_admitted_hir(ip, c, false, budget)),
        ExprKind::Record(fs) => fs.len() <= MAX_SET_CARD && fs.iter().all(|(_, v)| is_admitted_hir(ip, v, false, budget)),
        ExprKind::Const(cid) => match ip.consts.get(cid.idx()) {
            Some(Some(crate::interp::ConstVal::Value(v))) => value_bounded(v, false),
            Some(Some(crate::interp::ConstVal::Def(d))) => ip.const_def_ref(*d).is_some_and(|v| value_bounded(v, false)),
            _ => false,
        },
        ExprKind::Builtin { op, args } => {
            if ip.is_effectful_builtin(*op) || ip.builtin_override(*op).is_some() || !is_allowed_builtin(*op) {
                return false;
            }
            if *op == B::MapThenFoldSet {
                let len_ok = args.len() == 5
                    || (args.len() == 6 && tlx_sema::optimize::is_closed_expr(&args[4]) && tlx_sema::optimize::is_closed_expr(&args[5]));
                return len_ok
                    && is_admitted_hir(ip, &args[0], true, budget)
                    && is_admitted_hir(ip, &args[1], false, budget)
                    && is_admitted_hir(ip, &args[2], true, budget)
                    && is_admitted_hir(ip, &args[3], true, budget)
                    && args[4..].iter().all(|a| is_admitted_hir(ip, a, false, budget));
            }
            args.iter().all(|a| is_admitted_hir(ip, a, false, budget))
        }
        _ => {
            let mut ok = true;
            tlx_sema::visit::children(e, &mut |c| {
                if ok {
                    ok = is_admitted_hir(ip, c, false, budget);
                }
            });
            ok
        }
    }
}

fn value_bounded(v: &Value, allow_opaque_lazy: bool) -> bool {
    value_to_raw_const(v, 0, &mut 0, allow_opaque_lazy).is_some()
}

fn eval_result_bounded(ip: &Arc<Interp>, e: &Expr, env: &Env, work: &mut usize) -> bool {
    ip.eval(e, env, &Ctx::NONE).ok().is_some_and(|v| {
        let mut nodes = 0usize;
        value_to_raw_const(&v, 0, &mut nodes, true).is_some() && charge(work, nodes.max(1))
    })
}

fn eval_checked(ip: &Arc<Interp>, e: &Expr, env: &Env, work: &mut usize) -> Option<Value> {
    check_bounded(ip, e, env, work).then(|| ip.eval(e, env, &Ctx::NONE).ok()).flatten()
}

/// True iff `e` is strictly O(1) scalar/boolean/arithmetic without any
/// collection constructor, binder, branch, or `MapThenFoldSet`.
fn is_pure_o1_expr(e: &Expr, allow_at: bool) -> bool {
    match &*e.kind {
        ExprKind::Num(_)
        | ExprKind::Decimal(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Local(_)
        | ExprKind::Const(_)
        | ExprKind::CfgLiteral(_) => true,
        ExprKind::At => allow_at,
        ExprKind::And(es) | ExprKind::Or(es) => es.iter().all(|c| is_pure_o1_expr(c, allow_at)),
        ExprKind::Builtin { op, args } => is_pure_o1_builtin(*op) && args.iter().all(|a| is_pure_o1_expr(a, allow_at)),
        _ => false,
    }
}

fn expr_mentions_at(e: &Expr) -> bool {
    let mut found = matches!(&*e.kind, ExprKind::At);
    if !found {
        tlx_sema::visit::children(e, &mut |c| found |= expr_mentions_at(c));
    }
    found
}

fn check_bounded(ip: &Arc<Interp>, e: &Expr, env: &Env, work: &mut usize) -> bool {
    if !charge(work, 1) {
        return false;
    }
    match &*e.kind {
        ExprKind::CfgLiteral(_) => eval_result_bounded(ip, e, env, work),
        ExprKind::FnConstruct { bounds, body } => check_bounds(ip, bounds, body, env, true, work) && eval_result_bounded(ip, e, env, work),
        ExprKind::SetMap { bounds, expr: body } => {
            check_bounds(ip, bounds, body, env, false, work) && eval_result_bounded(ip, e, env, work)
        }
        ExprKind::Quant { bounds, body, .. } => check_bounds(ip, bounds, body, env, false, work),
        ExprKind::SetFilter { bound, pred } => {
            check_bounds(ip, std::slice::from_ref(bound), pred, env, false, work) && eval_result_bounded(ip, e, env, work)
        }
        ExprKind::FnSet { domain, range } => {
            let Some(dv) = eval_checked(ip, domain, env, work) else { return false };
            let Some(rv) = eval_checked(ip, range, env, work) else { return false };
            let Some(d) = bounded_set_elems(&dv, true) else { return false };
            let Some(r) = bounded_set_elems(&rv, true) else { return false };
            let Some(card) = checked_pow_bounded(r.len(), d.len(), MAX_SET_CARD) else { return false };
            d.len().saturating_mul(card) <= MAX_CONST_NODES && charge(work, card.max(1))
        }
        ExprKind::Choose { vars, set: Some(set), body } => {
            check_bounds(ip, &[Bound { vars: vars.clone(), set: set.clone() }], body, env, false, work)
        }
        ExprKind::If { cond, then, els } => match eval_checked(ip, cond, env, work) {
            Some(Value::Bool(true)) => check_bounded(ip, then, env, work),
            Some(Value::Bool(false)) => check_bounded(ip, els, env, work),
            _ => false,
        },
        ExprKind::Case { arms, other } => {
            for (c, b) in arms {
                match eval_checked(ip, c, env, work) {
                    Some(Value::Bool(true)) => return check_bounded(ip, b, env, work),
                    Some(Value::Bool(false)) => {}
                    _ => return false,
                }
            }
            other.as_ref().is_some_and(|o| check_bounded(ip, o, env, work))
        }
        ExprKind::Except { base, updates } => {
            if !check_bounded(ip, base, env, work) {
                return false;
            }
            for (path, rhs) in updates {
                for key in path {
                    if let ExceptKey::Index(ixs) = key {
                        if !ixs.iter().all(|x| check_bounded(ip, x, env, work)) {
                            return false;
                        }
                    }
                }
                let rhs_ok = if expr_mentions_at(rhs) { is_pure_o1_expr(rhs, true) } else { check_bounded(ip, rhs, env, work) };
                if !rhs_ok {
                    return false;
                }
            }
            eval_result_bounded(ip, e, env, work)
        }
        ExprKind::Tuple(es) | ExprKind::SetEnum(es) => {
            es.iter().all(|c| check_bounded(ip, c, env, work)) && eval_result_bounded(ip, e, env, work)
        }
        ExprKind::Record(fs) => fs.iter().all(|(_, v)| check_bounded(ip, v, env, work)) && eval_result_bounded(ip, e, env, work),
        ExprKind::Builtin { op, args } => check_bounded_builtin(ip, e, *op, args, env, work),
        _ => {
            let mut ok = true;
            tlx_sema::visit::children(e, &mut |c| {
                if ok {
                    ok = check_bounded(ip, c, env, work);
                }
            });
            ok
        }
    }
}

fn check_bounded_builtin(ip: &Arc<Interp>, e: &Expr, op: B, args: &[Expr], env: &Env, work: &mut usize) -> bool {
    match (op, args) {
        (B::DotDot, [lo, hi]) => {
            let (Some(Value::Int(a)), Some(Value::Int(b))) = (eval_checked(ip, lo, env, work), eval_checked(ip, hi, env, work)) else {
                return false;
            };
            let len = if b < a { 0i128 } else { i128::from(b) - i128::from(a) + 1 };
            len <= MAX_SET_CARD as i128 && charge(work, (len as usize).max(1))
        }
        (B::Subset, [s]) => {
            let Some(vs) = eval_checked(ip, s, env, work) else { return false };
            let Some(elems) = bounded_set_elems(&vs, true) else { return false };
            elems.len() <= MAX_POWERSET_BASE && charge(work, 1usize << elems.len())
        }
        (B::KSubset, [k, s]) => {
            let (Some(Value::Int(ki)), Some(vs)) = (eval_checked(ip, k, env, work), eval_checked(ip, s, env, work)) else {
                return false;
            };
            if ki < 0 {
                return true;
            }
            let Ok(ku) = usize::try_from(ki) else { return false };
            let Some(elems) = bounded_set_elems(&vs, true) else { return false };
            let Some(card) = binomial_bounded(elems.len(), ku, MAX_SET_CARD) else { return false };
            charge(work, elems.len().saturating_add(card).max(1))
        }
        (B::Times, _) => {
            let mut prod = 1usize;
            for a in args {
                let Some(va) = eval_checked(ip, a, env, work) else { return false };
                let Some(elems) = bounded_set_elems(&va, true) else { return false };
                match prod.checked_mul(elems.len()) {
                    Some(p) if p <= MAX_SET_CARD => prod = p,
                    _ => return false,
                }
            }
            charge(work, prod.max(1))
        }
        (B::Cup | B::Union | B::AtAt | B::ColonGt | B::Append | B::Concat, _) => {
            args.iter().all(|a| check_bounded(ip, a, env, work)) && eval_result_bounded(ip, e, env, work)
        }
        (B::MapThenFoldSet, _) => check_map_then_fold_set(ip, e, args, env, work),
        _ => args.iter().all(|a| check_bounded(ip, a, env, work)),
    }
}

fn check_map_then_fold_set(ip: &Arc<Interp>, e: &Expr, args: &[Expr], env: &Env, work: &mut usize) -> bool {
    let [op_lam, base, f_lam, choose_lam, set, ..] = args else { return false };
    let is_set_combine = match &*op_lam.kind {
        ExprKind::Lambda { params, body } if is_pure_o1_expr(body, false) => false,
        ExprKind::Lambda { params, body } => matches!(
            &*body.kind,
            ExprKind::Builtin { op: B::Cup | B::Cap, args: ab }
                if matches!(ab.as_slice(), [a, b]
                    if matches!(&*a.kind, ExprKind::Local(la) if params.contains(la))
                        && matches!(&*b.kind, ExprKind::Local(lb) if params.contains(lb)))
        ),
        _ => return false,
    };
    if !is_set_combine && !matches!(&*op_lam.kind, ExprKind::Lambda { body, .. } if is_pure_o1_expr(body, false)) {
        return false;
    }
    let Some(base_val) = eval_checked(ip, base, env, work) else { return false };
    let mut combined = if is_set_combine {
        let Some(es) = bounded_set_elems(&base_val, true) else { return false };
        es.len()
    } else {
        0
    };
    let Some(set_val) = eval_checked(ip, set, env, work) else { return false };
    let Some(elems) = bounded_set_elems(&set_val, true) else { return false };
    if let Some(sup) = args.get(5) {
        let Some(sup_val) = eval_checked(ip, sup, env, work) else { return false };
        if !matches!(tlx_value::ops::subseteq(&set_val, &sup_val), Ok(true)) {
            return false;
        }
    }
    let ExprKind::Lambda { params: fp, body: fbody } = &*f_lam.kind else { return false };
    let [fp0] = fp.as_slice() else { return false };
    for elem in &elems {
        let next_env = env.bind(*fp0, Binding::Val(elem.clone()));
        if is_set_combine {
            let Some(item) = eval_checked(ip, fbody, &next_env, work) else { return false };
            let Some(item_elems) = bounded_set_elems(&item, true) else { return false };
            combined = combined.saturating_add(item_elems.len());
            if combined > MAX_CONST_NODES {
                return false;
            }
        } else if !check_bounded(ip, fbody, &next_env, work) {
            return false;
        }
    }
    let ExprKind::Lambda { params: cp, body: cbody } = &*choose_lam.kind else { return false };
    let [cp0] = cp.as_slice() else { return false };
    let chooses_first = matches!(
        &*cbody.kind,
        ExprKind::Choose { vars: BoundVars::Many(vars), set: Some(s), body }
            if vars.len() == 1 && matches!(&*s.kind, ExprKind::Local(l) if l == cp0) && matches!(&*body.kind, ExprKind::Bool(true))
    );
    if !chooses_first {
        // Validate non-trivial selectors on every actual remainder set matching `folds.rs`.
        let mut rest = elems;
        while !rest.is_empty() {
            let Ok(rem_set) = Value::set_from(rest.clone()) else { return false };
            let Some(picked) = eval_checked(ip, cbody, &env.bind(*cp0, Binding::Val(rem_set)), work) else { return false };
            let Some(pos) = rest.iter().position(|x| *x == picked) else { return false };
            rest.remove(pos);
        }
    }
    eval_result_bounded(ip, e, env, work)
}

fn check_bounds(ip: &Arc<Interp>, bounds: &[Bound], body: &Expr, env: &Env, cap_product: bool, work: &mut usize) -> bool {
    // Evaluate and bound every domain upfront in `env` (matching
    // `eval::binders::binding_slots`, which evaluates all domains before
    // checking emptiness).
    let mut total = 1usize;
    let cap = if cap_product { MAX_SET_CARD } else { *work };
    for b in bounds {
        let Some(dom_val) = eval_checked(ip, &b.set, env, work) else { return false };
        let Some(elems) = bounded_set_elems(&dom_val, true) else { return false };
        let factor = match &b.vars {
            BoundVars::Many(ids) if ids.len() > 1 => match elems.len().checked_pow(ids.len() as u32) {
                Some(p) if p <= cap => p,
                _ => return false,
            },
            _ => elems.len(),
        };
        total = match total.checked_mul(factor) {
            Some(p) if p <= cap => p,
            _ => return false,
        };
    }
    if total == 0 {
        return true;
    }
    if !charge(work, total) {
        return false;
    }
    if is_pure_o1_expr(body, false) {
        return true;
    }
    let mut ok = true;
    let res = ip.for_each_binding(bounds, env, &Ctx::NONE, &mut |bound_env| {
        if !check_bounded(ip, body, bound_env, work) {
            ok = false;
            return Ok(false);
        }
        Ok(true)
    });
    ok && res.is_ok()
}

fn checked_pow_bounded(base: usize, exp: usize, cap: usize) -> Option<usize> {
    if exp == 0 {
        return (1 <= cap).then_some(1);
    }
    if base <= 1 {
        return (base <= cap).then_some(base);
    }
    let mut acc = 1usize;
    for _ in 0..exp {
        acc = acc.checked_mul(base)?;
        if acc > cap {
            return None;
        }
    }
    Some(acc)
}

fn binomial_bounded(n: usize, k: usize, cap: usize) -> Option<usize> {
    if k > n {
        return Some(0);
    }
    let mut acc: u128 = 1;
    for i in 1..=k.min(n - k) {
        acc = acc.saturating_mul((n - k.min(n - k) + i) as u128) / (i as u128);
        if acc > cap as u128 {
            return None;
        }
    }
    usize::try_from(acc).ok()
}

fn interval_bounds(lo: i64, hi: i64) -> Option<Option<(i32, i32, usize)>> {
    if hi < lo {
        return Some(None);
    }
    let len = i128::from(hi) - i128::from(lo) + 1;
    if len > MAX_SET_CARD as i128 {
        return None;
    }
    Some(Some((i32::try_from(lo).ok()?, i32::try_from(hi).ok()?, usize::try_from(len).ok()?)))
}

fn stream_bounded_set(v: &Value) -> Option<Vec<Value>> {
    let mut elems = Vec::new();
    let mut overflow = false;
    let res = tlx_value::ops::for_each_enumerated(v, &mut |e| {
        if elems.len() >= MAX_CONST_NODES {
            overflow = true;
            return Ok(false);
        }
        elems.push(e);
        Ok(true)
    });
    if res.is_err() || overflow {
        return None;
    }
    let Value::Set(es) = Value::set_from(elems).ok()? else { return None };
    (es.len() <= MAX_SET_CARD).then(|| es.to_vec())
}

/// Eagerly materialize a bounded finite set (`<= MAX_SET_CARD` elements),
/// rejecting infinite sets, `FcnSet`/`RecordSet`, and oversized constructors
/// in `O(1)` before enumerating. When `allow_opaque_lazy` is `false` (used for
/// external/cached constants), `LazySet::Custom` is refused without forcing.
fn bounded_set_elems(v: &Value, allow_opaque_lazy: bool) -> Option<Vec<Value>> {
    match v {
        Value::Set(es) => (es.len() <= MAX_SET_CARD).then(|| es.to_vec()),
        Value::Interval(lo, hi) => match interval_bounds(*lo, *hi)? {
            None => Some(Vec::new()),
            Some((lo32, hi32, _)) => Some((lo32..=hi32).map(|n| Value::Int(i64::from(n))).collect()),
        },
        Value::LazySet(ls) => match &**ls {
            LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any | LazySet::Seq(_) | LazySet::RecordSet(_) => None,
            LazySet::FcnSet(dom, range) => {
                let d = bounded_set_elems(dom, allow_opaque_lazy)?;
                let r = bounded_set_elems(range, allow_opaque_lazy)?;
                let card = checked_pow_bounded(r.len(), d.len(), MAX_SET_CARD)?;
                if d.len().saturating_mul(card) > MAX_CONST_NODES {
                    return None;
                }
                stream_bounded_set(v)
            }
            LazySet::Enum(es) => {
                if es.len() > MAX_SET_CARD || !es.iter().all(|e| value_bounded(e, allow_opaque_lazy)) {
                    return None;
                }
                let Value::Set(norm) = Value::set_from(es.clone()).ok()? else { return None };
                (norm.len() <= MAX_SET_CARD).then(|| norm.to_vec())
            }
            LazySet::Subset(base) => {
                (bounded_set_elems(base, allow_opaque_lazy)?.len() <= MAX_POWERSET_BASE).then(|| stream_bounded_set(v)).flatten()
            }
            LazySet::KSubset(k, base) => {
                if *k < 0 {
                    return Some(Vec::new());
                }
                binomial_bounded(bounded_set_elems(base, allow_opaque_lazy)?.len(), usize::try_from(*k).ok()?, MAX_SET_CARD)?;
                stream_bounded_set(v)
            }
            LazySet::Product(sets) => {
                let mut prod = 1usize;
                for s in sets {
                    prod = prod.checked_mul(bounded_set_elems(s, allow_opaque_lazy)?.len()).filter(|&p| p <= MAX_SET_CARD)?;
                }
                stream_bounded_set(v)
            }
            LazySet::Cup(a, b) | LazySet::Cap(a, b) | LazySet::Diff(a, b) => {
                bounded_set_elems(a, allow_opaque_lazy)?;
                bounded_set_elems(b, allow_opaque_lazy)?;
                stream_bounded_set(v)
            }
            LazySet::Union(base) => {
                for inner in bounded_set_elems(base, allow_opaque_lazy)? {
                    bounded_set_elems(&inner, allow_opaque_lazy)?;
                }
                stream_bounded_set(v)
            }
            LazySet::Custom(_) => allow_opaque_lazy.then(|| stream_bounded_set(v)).flatten(),
        },
        _ => None,
    }
}

fn charge_raw_node(nodes: &mut usize) -> Option<()> {
    *nodes = nodes.checked_add(1)?;
    (*nodes <= MAX_CONST_NODES).then_some(())
}

fn value_to_raw_const(v: &Value, depth: usize, nodes: &mut usize, allow_opaque_lazy: bool) -> Option<RawConst> {
    if depth > MAX_CONST_DEPTH {
        return None;
    }
    charge_raw_node(nodes)?;
    match v {
        Value::Bool(b) => Some(RawConst::Bool(*b)),
        Value::Int(n) => Some(RawConst::Int(i128::from(i32::try_from(*n).ok()?))),
        Value::Str(s) => (s.as_str().len() <= MAX_CONST_NODES).then(|| RawConst::Str(Arc::from(s.as_str()))),
        Value::ModelValue(m) => Some(RawConst::Model(Arc::from(m.as_str()))),
        Value::Interval(lo, hi) if depth < MAX_CONST_DEPTH => match interval_bounds(*lo, *hi)? {
            None => Some(RawConst::Set(Vec::new())),
            Some((lo32, hi32, count)) => {
                if nodes.saturating_add(count) > MAX_CONST_NODES {
                    return None;
                }
                *nodes += count;
                Some(RawConst::Set((lo32..=hi32).map(|n| RawConst::Int(i128::from(n))).collect()))
            }
        },
        Value::Set(es) if depth < MAX_CONST_DEPTH && es.len() <= MAX_SET_CARD => {
            Some(RawConst::Set(es.iter().map(|e| value_to_raw_const(e, depth + 1, nodes, allow_opaque_lazy)).collect::<Option<_>>()?))
        }
        Value::Tuple(es) if depth < MAX_CONST_DEPTH && es.len() <= MAX_SET_CARD => {
            Some(RawConst::Seq(es.iter().map(|e| value_to_raw_const(e, depth + 1, nodes, allow_opaque_lazy)).collect::<Option<_>>()?))
        }
        Value::Record(fs) if depth < MAX_CONST_DEPTH && fs.len() <= MAX_SET_CARD => {
            let mut map = BTreeMap::new();
            for (k, val) in fs.iter() {
                charge_raw_node(nodes)?;
                map.insert(Arc::from(k.as_str()), value_to_raw_const(val, depth + 1, nodes, allow_opaque_lazy)?);
            }
            Some(RawConst::Record(map))
        }
        Value::Fcn(pairs, _) if depth < MAX_CONST_DEPTH && pairs.len() <= MAX_SET_CARD => match FcnKind::of(pairs) {
            FcnKind::Tuple => Some(RawConst::Seq(
                pairs.iter().map(|(_, val)| value_to_raw_const(val, depth + 1, nodes, allow_opaque_lazy)).collect::<Option<_>>()?,
            )),
            FcnKind::Record => {
                let mut map = BTreeMap::new();
                for (k, val) in pairs.iter() {
                    let Value::Str(s) = k else { return None };
                    charge_raw_node(nodes)?;
                    map.insert(Arc::from(s.as_str()), value_to_raw_const(val, depth + 1, nodes, allow_opaque_lazy)?);
                }
                Some(RawConst::Record(map))
            }
            FcnKind::Fcn => {
                let mut out = Vec::with_capacity(pairs.len());
                for (k, val) in pairs.iter() {
                    out.push((
                        value_to_raw_const(k, depth + 1, nodes, allow_opaque_lazy)?,
                        value_to_raw_const(val, depth + 1, nodes, allow_opaque_lazy)?,
                    ));
                }
                Some(RawConst::Fn(out))
            }
        },
        Value::LazySet(_) if depth < MAX_CONST_DEPTH => {
            let es = bounded_set_elems(v, allow_opaque_lazy)?;
            Some(RawConst::Set(es.iter().map(|e| value_to_raw_const(e, depth + 1, nodes, allow_opaque_lazy)).collect::<Option<_>>()?))
        }
        Value::LazyFcn(f) if allow_opaque_lazy && depth < MAX_CONST_DEPTH => {
            let dom_elems = bounded_set_elems(&f.domain().ok()?, allow_opaque_lazy)?;
            let pairs = dom_elems.into_iter().map(|k| f.apply(&k).map(|val| (k, val))).collect::<Result<Vec<_>, _>>().ok()?;
            *nodes -= 1;
            value_to_raw_const(&Value::fcn_from_pairs(pairs).ok()?, depth, nodes, allow_opaque_lazy)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use tlx_sema::hir::{ConstId, DefId, LocalId, Span};

    use super::*;

    #[test]
    fn strict_allowlist_and_source_bounds_fail_closed_at_admission() {
        let tla = "\
---- MODULE OracleStrict ----
EXTENDS Naturals, Bags
CONSTANTS Big, Small, Direct, BigVal
MakeBig == SetToBag(1..1000000000)
MakeBigInterval == 1..1000000
MakeSmall == {1, 2}
VARIABLE x
Init == x = 0
Next == x' = x
====
";
        let cfg_text = "\
CONSTANTS
    Big <- MakeBig
    Small <- MakeSmall
    Direct = {1, 2}
    BigVal <- MakeBigInterval
INIT Init
NEXT Next
";
        let dir = tlx_testkit::TempDir::with_spec("OracleStrict", tla, cfg_text);
        let prog = tlx_sema::Program::load(&dir.join("OracleStrict.tla"), &[]).unwrap();
        let cfg = tlx_front::cfg::parse_cfg(cfg_text).unwrap();
        let ip = Arc::new(Interp::new(prog, cfg).unwrap());
        let oracle = InterpConstOracle::new(&ip);

        let sp = Span::default();
        let num = |n: i128| Expr::new(ExprKind::Num(n), sp);
        let builtin = |op: B, args: Vec<Expr>| Expr::new(ExprKind::Builtin { op, args }, sp);
        let const_expr = |name: &str| {
            let idx = ip.prog.consts.iter().position(|c| c.name.as_ref() == name).expect(name);
            Expr::new(ExprKind::Const(ConstId(idx as u32)), sp)
        };
        let hir_ok = |e: &Expr| is_admitted_hir(&ip, e, false, &mut MAX_ORACLE_EVAL_WORK.clone());

        // Static HIR rejection of unsupported constructs (RecordSet, infinite sets, Bags, Atoi, Permutations, IsFiniteSet).
        let huge_iv = builtin(B::DotDot, vec![num(1), num(1_000_000_000)]);
        assert!(!hir_ok(&Expr::new(ExprKind::RecordSet(vec![(Arc::from("a"), huge_iv.clone())]), sp)));
        assert!(oracle
            .eval_closed(&Expr::new(ExprKind::FnSet { domain: huge_iv.clone(), range: Expr::new(ExprKind::SetEnum(vec![num(1)]), sp) }, sp))
            .is_none());
        assert!(oracle
            .eval_closed(&Expr::new(
                ExprKind::FnSet {
                    domain: builtin(B::DotDot, vec![num(1), num(10)]),
                    range: Expr::new(ExprKind::SetEnum(vec![num(1), num(2)]), sp),
                },
                sp
            ))
            .is_none());
        assert!(oracle
            .eval_closed(&Expr::new(
                ExprKind::FnSet {
                    domain: Expr::new(ExprKind::SetEnum(vec![num(1), num(2)]), sp),
                    range: Expr::new(ExprKind::SetEnum(vec![num(3), num(4)]), sp),
                },
                sp
            ))
            .is_some());
        assert!(!hir_ok(&builtin(B::In, vec![huge_iv.clone(), builtin(B::Subset, vec![builtin(B::Nat, vec![])])])));
        assert!(!hir_ok(&builtin(B::SetToBag, vec![Expr::new(ExprKind::SetEnum(vec![num(1), num(2)]), sp)])));
        assert!(!hir_ok(&builtin(B::Atoi, vec![Expr::new(ExprKind::Str("42".into()), sp)])));
        assert!(!hir_ok(&builtin(B::Permutations, vec![Expr::new(ExprKind::SetEnum(vec![num(1)]), sp)])));
        assert!(!hir_ok(&builtin(B::IsFiniteSet, vec![Expr::new(ExprKind::SetEnum(vec![num(1)]), sp)])));

        // Constants: value-backed bounded admitted, uncached defs & cached oversized interval refused, cached small def admitted.
        assert_eq!(oracle.eval_closed(&const_expr("Direct")), Some(RawConst::Set(vec![RawConst::Int(1), RawConst::Int(2)])));
        assert!(!hir_ok(&const_expr("Big")));
        assert!(!hir_ok(&const_expr("Small")));
        let big_iv_idx = ip.prog.defs.iter().position(|d| d.name.as_ref() == "MakeBigInterval").expect("MakeBigInterval");
        ip.call_def(DefId(big_iv_idx as u32), &Env::default(), &Ctx::NONE, sp).unwrap();
        assert!(!hir_ok(&const_expr("BigVal")), "cached oversized interval constant must fail closed in O(1)");
        let make_small_idx = ip.prog.defs.iter().position(|d| d.name.as_ref() == "MakeSmall").expect("MakeSmall");
        ip.call_def(DefId(make_small_idx as u32), &Env::default(), &Ctx::NONE, sp).unwrap();
        assert!(hir_ok(&const_expr("Small")));
        assert_eq!(
            InterpConstOracle::new(&ip).eval_closed(&const_expr("Small")),
            Some(RawConst::Set(vec![RawConst::Int(1), RawConst::Int(2)]))
        );

        // Source-bounded constructors: >256 interval, >8 powerset, >256 union/product refused; small controls admitted.
        assert!(oracle.eval_closed(&builtin(B::Cap, vec![huge_iv, Expr::new(ExprKind::SetEnum(vec![]), sp)])).is_none());
        assert!(oracle.eval_closed(&builtin(B::Subset, vec![builtin(B::DotDot, vec![num(1), num(9)])])).is_none());
        assert!(oracle
            .eval_closed(&builtin(B::Cup, vec![builtin(B::DotDot, vec![num(1), num(200)]), builtin(B::DotDot, vec![num(201), num(400)])]))
            .is_none());
        let small_cap =
            builtin(B::Cap, vec![builtin(B::DotDot, vec![num(1), num(4)]), Expr::new(ExprKind::SetEnum(vec![num(2), num(3)]), sp)]);
        assert_eq!(oracle.eval_closed(&small_cap), Some(RawConst::Set(vec![RawConst::Int(2), RawConst::Int(3)])));
        let small_sub = builtin(B::Cardinality, vec![builtin(B::Subset, vec![builtin(B::DotDot, vec![num(1), num(3)])])]);
        assert_eq!(oracle.eval_closed(&small_sub), Some(RawConst::Int(8)));
    }

    #[test]
    fn cached_opaque_lazy_const_and_remainder_fold_selector_fail_closed() {
        let tla = "\
---- MODULE OracleOpaqueLazy ----
EXTENDS Naturals, FiniteSets
CONSTANTS BigFilter, BigLazyFcn
MakeBigFilter == {p \\in (1..32768) \\X (1..32768) : p[1] = p[2]}
MakeBigLazyFcn[i \\in 1..2] == IF i = 1 THEN 0 ELSE MakeBigLazyFcn[1] + Cardinality((1..1000000) \\cap {})
VARIABLE x
Init == x = 0
Next == x' = x
====
";
        let cfg_text = "CONSTANTS\n    BigFilter <- MakeBigFilter\n    BigLazyFcn <- MakeBigLazyFcn\nINIT Init\nNEXT Next\n";
        let dir = tlx_testkit::TempDir::with_spec("OracleOpaqueLazy", tla, cfg_text);
        let prog = tlx_sema::Program::load(&dir.join("OracleOpaqueLazy.tla"), &[]).unwrap();
        let cfg = tlx_front::cfg::parse_cfg(cfg_text).unwrap();
        let ip = Arc::new(Interp::new(prog, cfg).unwrap());
        let oracle = InterpConstOracle::new(&ip);
        let sp = Span::default();

        // Populate `const_cache` with a lazy `FilterSet` (`LazySet::Custom`) and a `LazyFcn`.
        let def_id = |name: &str| DefId(ip.prog.defs.iter().position(|d| d.name.as_ref() == name).expect(name) as u32);
        let filter_val = ip.call_def(def_id("MakeBigFilter"), &Env::default(), &Ctx::NONE, sp).unwrap();
        assert!(matches!(&filter_val, Value::LazySet(ls) if matches!(&**ls, LazySet::Custom(_))));
        let fcn_val = ip.call_def(def_id("MakeBigLazyFcn"), &Env::default(), &Ctx::NONE, sp).unwrap();
        assert!(matches!(&fcn_val, Value::LazyFcn(_)));

        let const_expr = |name: &str| {
            let idx = ip.prog.consts.iter().position(|c| c.name.as_ref() == name).expect(name);
            Expr::new(ExprKind::Const(ConstId(idx as u32)), sp)
        };
        let t0 = std::time::Instant::now();
        assert!(!is_admitted_hir(&ip, &const_expr("BigFilter"), false, &mut MAX_ORACLE_EVAL_WORK.clone()));
        assert!(!is_admitted_hir(&ip, &const_expr("BigLazyFcn"), false, &mut MAX_ORACLE_EVAL_WORK.clone()));
        assert!(oracle.eval_closed(&const_expr("BigFilter")).is_none());
        assert!(oracle.eval_closed(&const_expr("BigLazyFcn")).is_none());
        assert!(t0.elapsed() < std::time::Duration::from_millis(500), "opaque lazy constants must fail without forcing");

        // Remainder-dependent `MapThenFoldSet` selector: first branch on `{1, 2}` picks `1`,
        // fallback on `{2}` searches `1..hi`. Oversized `hi` must fail at admission; small `hi` succeeds.
        let num = |n: i128| Expr::new(ExprKind::Num(n), sp);
        let builtin = |op: B, args: Vec<Expr>| Expr::new(ExprKind::Builtin { op, args }, sp);
        let (a, b, f_p, s_p, x_p) = (LocalId(10), LocalId(11), LocalId(12), LocalId(13), LocalId(14));
        let add_lam = Expr::new(
            ExprKind::Lambda {
                params: vec![a, b],
                body: builtin(B::Plus, vec![Expr::new(ExprKind::Local(a), sp), Expr::new(ExprKind::Local(b), sp)]),
            },
            sp,
        );
        let id_lam = Expr::new(ExprKind::Lambda { params: vec![f_p], body: Expr::new(ExprKind::Local(f_p), sp) }, sp);
        let mk_fold = |hi: i128| {
            let choose_body = Expr::new(
                ExprKind::If {
                    cond: builtin(B::In, vec![num(1), Expr::new(ExprKind::Local(s_p), sp)]),
                    then: num(1),
                    els: Expr::new(
                        ExprKind::Choose {
                            vars: BoundVars::Many(vec![x_p]),
                            set: Some(builtin(B::DotDot, vec![num(1), num(hi)])),
                            body: builtin(B::In, vec![Expr::new(ExprKind::Local(x_p), sp), Expr::new(ExprKind::Local(s_p), sp)]),
                        },
                        sp,
                    ),
                },
                sp,
            );
            let choose_lam = Expr::new(ExprKind::Lambda { params: vec![s_p], body: choose_body }, sp);
            builtin(
                B::MapThenFoldSet,
                vec![add_lam.clone(), num(0), id_lam.clone(), choose_lam, Expr::new(ExprKind::SetEnum(vec![num(1), num(2)]), sp)],
            )
        };
        let huge_fold = mk_fold(1_000_000);
        let mut work = MAX_ORACLE_EVAL_WORK;
        assert!(!check_bounded(&ip, &huge_fold, &Env::default(), &mut work), "fallback selector branch on {{2}} must fail at admission");
        assert!(oracle.eval_closed(&huge_fold).is_none());
        let small_fold = mk_fold(4);
        assert_eq!(oracle.eval_closed(&small_fold), Some(RawConst::Int(3)));

        // Empty first binder domain must still check later domains before evaluation.
        let (b1, b2) = (LocalId(20), LocalId(21));
        let empty = Expr::new(ExprKind::SetEnum(vec![]), sp);
        let mk_empty_first_map = |second_dom: Expr| {
            Expr::new(
                ExprKind::SetMap {
                    expr: Expr::new(ExprKind::Local(b1), sp),
                    bounds: vec![
                        Bound { vars: BoundVars::Many(vec![b1]), set: empty.clone() },
                        Bound { vars: BoundVars::Many(vec![b2]), set: second_dom },
                    ],
                },
                sp,
            )
        };
        let bad_second = mk_empty_first_map(builtin(B::Cap, vec![builtin(B::DotDot, vec![num(1), num(1_000_000_000)]), empty.clone()]));
        let mut work = MAX_ORACLE_EVAL_WORK;
        assert!(!check_bounded(&ip, &bad_second, &Env::default(), &mut work), "oversized second domain after empty first must fail");
        assert!(oracle.eval_closed(&bad_second).is_none());
        let good_second = mk_empty_first_map(builtin(
            B::Cap,
            vec![builtin(B::DotDot, vec![num(1), num(4)]), Expr::new(ExprKind::SetEnum(vec![num(2), num(3)]), sp)],
        ));
        assert_eq!(oracle.eval_closed(&good_second), Some(RawConst::Set(vec![])));
    }
}

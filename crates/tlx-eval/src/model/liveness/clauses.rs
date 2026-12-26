//! Bounded DNF clause decomposition and implication checks for liveness
//! action coverage (`Builder::covered`, `Builder::covers_next`) and
//! action-mask attribution (`LiveSpec::label_actions`).

use std::collections::HashMap;
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{Expr, ExprKind, OpRef, QuantKind};
use tlx_value::Value;

use super::super::spec::{exprs_may_have_effects, try_is_action_free_in};
use super::MAX_EXPANSION_DEPTH;
use crate::env::Env;
use crate::eval::Ctx;
use crate::interp::Interp;

/// A single disjunctive clause of an action: a conjunction of `(Expr, Env)`
/// atoms in left-to-right evaluation order.
pub(super) type Clause = Vec<(Expr, Env)>;

/// Maximum number of clauses produced by bounded DNF expansion (`CODE-15`).
/// Exceeding the cap fails closed to the unexpanded `(e, env)` leaf so deeply
/// nested products of disjunctions cannot blow up exponentially.
pub(super) const MAX_COVER_CLAUSES: usize = 256;

/// Maximum number of conjunct atoms retained in a single flattened clause
/// (`CODE-15`).
const MAX_CLAUSE_ATOMS: usize = 256;

/// Maximum total recursive visits across one `clauses` call (`CODE-15`).
/// Bounds shared-definition DAGs (e.g. `D_{k} == D_{k-1} /\ D_{k-1}`) in
/// bounded time even when zero-argument expansions consume no eval fuel.
const MAX_COVER_VISITS: usize = 2_048;

/// Decompose action `e` in `env` into a bounded list of conjunctive clauses
/// (distributing `Or`, `Let`, constant-domain `\E`, constant-arg `Def`, and
/// `And` Cartesian products up to `MAX_COVER_CLAUSES`).
///
/// Always returns at least one clause. Any subtree exceeding `MAX_COVER_CLAUSES`
/// or `MAX_CLAUSE_ATOMS` fails closed to its exact unexpanded leaf; exhausting
/// the shared `MAX_COVER_VISITS` budget, `MAX_EXPANSION_DEPTH`, or stack
/// headroom aborts the whole traversal to the original top-level leaf
/// `vec![vec![(e, env)]]`, preserving exact equivalence for both `covered` and
/// `covers_next`.
pub(super) fn clauses(ip: &Arc<Interp>, e: &Expr, env: &Env) -> Vec<Clause> {
    ip.without_effects(|| {
        ip.with_eval_fuel(Interp::SPLIT_PASS_FUEL, || {
            let mut budget = MAX_COVER_VISITS;
            clauses_inner(ip, e, env, 0, &mut budget).unwrap_or_else(|| vec![vec![(e.clone(), env.clone())]])
        })
    })
}

fn clauses_inner(ip: &Arc<Interp>, e: &Expr, env: &Env, depth: u32, budget: &mut usize) -> Option<Vec<Clause>> {
    if *budget == 0 || depth >= MAX_EXPANSION_DEPTH || tlx_base::stack::low() {
        return None;
    }
    *budget -= 1;
    let leaf = || vec![vec![(e.clone(), env.clone())]];
    let out = match &*e.kind {
        ExprKind::Or(es) => {
            if es.is_empty() {
                return Some(leaf());
            }
            let mut out = Vec::new();
            for c in es {
                let part = clauses_inner(ip, c, env, depth + 1, budget)?;
                if out.len().saturating_add(part.len()) > MAX_COVER_CLAUSES {
                    return Some(leaf());
                }
                out.extend(part);
            }
            out
        }
        ExprKind::And(es) => {
            if es.is_empty() {
                return Some(vec![Vec::new()]);
            }
            if es.len() == 1 {
                return clauses_inner(ip, &es[0], env, depth + 1, budget);
            }
            let mut acc: Vec<Clause> = vec![Vec::new()];
            for c in es {
                let part = clauses_inner(ip, c, env, depth + 1, budget)?;
                let Some(prod) = acc.len().checked_mul(part.len()) else {
                    return Some(leaf());
                };
                if prod > MAX_COVER_CLAUSES {
                    return Some(leaf());
                }
                if part.len() == 1 {
                    let rhs = &part[0];
                    if acc.iter().any(|lhs| lhs.len().saturating_add(rhs.len()) > MAX_CLAUSE_ATOMS) {
                        return Some(leaf());
                    }
                    for lhs in &mut acc {
                        lhs.extend(rhs.iter().cloned());
                    }
                } else {
                    let mut next = Vec::with_capacity(prod);
                    for lhs in &acc {
                        for rhs in &part {
                            let len = lhs.len().saturating_add(rhs.len());
                            if len > MAX_CLAUSE_ATOMS {
                                return Some(leaf());
                            }
                            let mut combined = Vec::with_capacity(len);
                            combined.extend(lhs.iter().cloned());
                            combined.extend(rhs.iter().cloned());
                            next.push(combined);
                        }
                    }
                    acc = next;
                }
            }
            acc
        }
        ExprKind::Let { body, .. } => clauses_inner(ip, body, env, depth + 1, budget)?,
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => match ip.collect_split_bindings(bounds, env) {
            Some(envs) if !envs.is_empty() && envs.len() <= MAX_COVER_CLAUSES => {
                let mut out = Vec::new();
                for env2 in &envs {
                    let part = clauses_inner(ip, body, env2, depth + 1, budget)?;
                    if out.len().saturating_add(part.len()) > MAX_COVER_CLAUSES {
                        return Some(leaf());
                    }
                    out.extend(part);
                }
                out
            }
            _ => leaf(),
        },
        ExprKind::Apply { op: OpRef::Def(d), args } => match ip.expand_for_split(*d, args, env) {
            Some((_, body, env2)) => clauses_inner(ip, body, &env2, depth + 1, budget)?,
            None => leaf(),
        },
        _ => leaf(),
    };
    Some(out)
}

fn same_atom(prog: &tlx_sema::Program, a: &(Expr, Env), b: &(Expr, Env)) -> bool {
    Arc::ptr_eq(&a.0.kind, &b.0.kind) && a.1.same_bindings(&b.1, prog)
}

/// Whether `prefix` is a left-to-right ordered prefix of `full`: every
/// conjunct in `prefix` matches the conjunct at the same position in `full`
/// (same HIR expression node and representation-equal environment bindings).
pub(super) fn clause_is_ordered_prefix(prog: &tlx_sema::Program, prefix: &[(Expr, Env)], full: &[(Expr, Env)]) -> bool {
    prefix.len() <= full.len() && prefix.iter().zip(full).all(|(x, y)| same_atom(prog, x, y))
}

/// Whether `a` and `b` contain the exact same conjuncts in the exact same
/// left-to-right evaluation order (used by `Builder::covered` and
/// `LiveSpec::label_actions` so neither `EnabledVia` nor action-mask skipping
/// hides an evaluation error or side effect from a reordered or extra conjunct).
pub(super) fn same_clause_ordered(prog: &tlx_sema::Program, a: &[(Expr, Env)], b: &[(Expr, Env)]) -> bool {
    a.len() == b.len() && clause_is_ordered_prefix(prog, a, b)
}

/// Whether every clause in `mine` matches some clause in `next_clauses` with
/// the exact same conjuncts in the exact same left-to-right order.
pub(super) fn clauses_covered(prog: &tlx_sema::Program, mine: &[Clause], next_clauses: &[Clause]) -> bool {
    !mine.is_empty() && mine.iter().all(|a| next_clauses.iter().any(|b| same_clause_ordered(prog, a, b)))
}

/// Whether `mine` covers every clause of `next_clauses` without introducing
/// extra or reordered disjuncts or dropping leading guards:
/// - every clause `a` in `mine` is an exact left-to-right ordered prefix of
///   some `Next` clause, with strictly increasing first-match indices in
///   `next_clauses` (so no unmatched or reordered disjunct in `mine` can fail
///   before `Next` itself would evaluate it), and
/// - every `Next` clause has a matching ordered-prefix clause in `mine`.
pub(super) fn clauses_cover_next(prog: &tlx_sema::Program, mine: &[Clause], next_clauses: &[Clause]) -> bool {
    if mine.is_empty() || next_clauses.is_empty() {
        return false;
    }
    let mut prev_first: Option<usize> = None;
    for a in mine {
        let Some(first) = next_clauses.iter().position(|b| clause_is_ordered_prefix(prog, a, b)) else {
            return false;
        };
        if prev_first.is_some_and(|p| first <= p) {
            return false;
        }
        prev_first = Some(first);
    }
    next_clauses.iter().all(|b| mine.iter().any(|a| clause_is_ordered_prefix(prog, a, b)))
}

/// Scalar value tag whose `eq_tlc` comparison is infallible across any pair of
/// values sharing the same tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ScalarTag {
    Bool,
    Int,
    Str,
}

pub(super) fn scalar_tag(v: &Value) -> Option<ScalarTag> {
    match v {
        Value::Bool(_) => Some(ScalarTag::Bool),
        Value::Int(_) => Some(ScalarTag::Int),
        Value::Str(_) => Some(ScalarTag::Str),
        _ => None,
    }
}

/// Runtime compatibility requirement on `(s, t)` for a primed variable binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum VarReq {
    /// Target `t[var]` must have this exact `ScalarTag`.
    Fixed(ScalarTag),
    /// Target `t[var]` and source `s[src]` must share the same `ScalarTag`.
    SameAsSrc(usize),
}

/// Safety classification of an `<<A>>_v` action atom for `STEPS` caching.
#[derive(Clone, Debug)]
pub(super) enum StepsSafety {
    /// Every clause is either free of post-binding filters or every binding
    /// that a later filter could discard is guarded by the listed `(var, req)`
    /// checks on `(s, t)`.
    Safe(Vec<(usize, VarReq)>),
    /// A branch has an unproven primed expression or a non-scalar binding that
    /// a later filter can discard, so `STEPS` must decline caching.
    Unsafe,
}

impl VarReq {
    /// Whether `(s, t)` satisfies this scalar requirement on variable `var`.
    pub(super) fn holds(self, var: usize, s: &[Value], t: &[Value]) -> bool {
        match self {
            VarReq::Fixed(tag) => t.get(var).and_then(scalar_tag) == Some(tag),
            VarReq::SameAsSrc(src) => {
                let Some(st) = s.get(src).and_then(scalar_tag) else { return false };
                t.get(var).and_then(scalar_tag) == Some(st)
            }
        }
    }
}

/// Maximum recursion depth for lightweight scalar-tag and primed-var queries.
const MAX_PROFILE_DEPTH: u32 = 64;

struct ClauseBinding {
    var: usize,
    req: Option<VarReq>,
    /// True for `v' \in S` (whose membership check can validate target shapes
    /// even when `S` is empty), false for deterministic `v' = rhs` / `UNCHANGED`.
    is_membership: bool,
}

struct ClauseProfile {
    /// Primed variable bindings in left-to-right order.
    bindings: Vec<ClauseBinding>,
    /// True if any conjunct after the first primed binding can fail as a
    /// filter (including an unprimed guard, a re-constraint on an already
    /// determined primed var, or a possibly empty membership).
    has_post_binding_filter: bool,
    /// True if any conjunct introduces an unproven/unrecognized primed check.
    unproven_primed: bool,
}

fn unwrap_prime_var(e: &Expr) -> Option<usize> {
    let ExprKind::Builtin { op: B::Prime, args } = &*e.kind else { return None };
    if args.len() != 1 {
        return None;
    }
    match &*args[0].kind {
        ExprKind::Var(v) => Some(v.idx()),
        _ => None,
    }
}

fn extract_unchanged_vars(ip: &Arc<Interp>, e: &Expr, env: &Env, depth: u32, budget: &mut usize, out: &mut Vec<usize>) -> bool {
    if *budget == 0 || depth >= MAX_PROFILE_DEPTH {
        return false;
    }
    *budget -= 1;
    match &*e.kind {
        ExprKind::Var(v) => {
            out.push(v.idx());
            true
        }
        ExprKind::Tuple(es) => es.iter().all(|c| extract_unchanged_vars(ip, c, env, depth + 1, budget, out)),
        ExprKind::Local(l) => match env.lookup(*l).and_then(|b| b.by_name(&ip.prog)) {
            Some((target, target_env)) => extract_unchanged_vars(ip, target, target_env, depth + 1, budget, out),
            None => false,
        },
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => match ip.expand_for_split(*d, args, env) {
            Some((_, body, env2)) => extract_unchanged_vars(ip, body, &env2, depth + 1, budget, out),
            None => false,
        },
        _ => false,
    }
}

/// Whether every primed state variable referenced in `e` (in `env`) is already
/// in `determined`. Fails closed (`false`) on constructs it cannot traverse
/// completely (such as `ENABLED`, `Compose`, quantifiers, or unknown calls).
fn all_primed_determined(
    ip: &Arc<Interp>,
    e: &Expr,
    env: &Env,
    determined: &[bool],
    in_prime: bool,
    depth: u32,
    budget: &mut usize,
) -> bool {
    if *budget == 0 || depth >= MAX_PROFILE_DEPTH {
        return false;
    }
    *budget -= 1;
    if !in_prime && try_is_action_free_in(ip, e, env).ok() == Some(true) {
        return true;
    }
    match &*e.kind {
        ExprKind::Num(_) | ExprKind::BigNum(_) | ExprKind::Decimal(_) | ExprKind::Str(_) | ExprKind::Bool(_) | ExprKind::Const(_) => true,
        ExprKind::Var(v) => !in_prime || determined.get(v.idx()).copied().unwrap_or(false),
        ExprKind::Local(l) => match env.lookup(*l) {
            Some(b) => match b.by_name(&ip.prog) {
                Some((target, target_env)) => all_primed_determined(ip, target, target_env, determined, in_prime, depth + 1, budget),
                None => true,
            },
            None => true,
        },
        ExprKind::Builtin { op: B::Prime | B::Unchanged, args } => {
            args.iter().all(|a| all_primed_determined(ip, a, env, determined, true, depth + 1, budget))
        }
        ExprKind::Builtin { op: B::Enabled | B::Compose, .. } | ExprKind::Fairness { .. } => false,
        ExprKind::Builtin { args, .. } | ExprKind::And(args) | ExprKind::Or(args) | ExprKind::SetEnum(args) | ExprKind::Tuple(args) => {
            args.iter().all(|a| all_primed_determined(ip, a, env, determined, in_prime, depth + 1, budget))
        }
        ExprKind::If { cond, then, els } => {
            all_primed_determined(ip, cond, env, determined, in_prime, depth + 1, budget)
                && all_primed_determined(ip, then, env, determined, in_prime, depth + 1, budget)
                && all_primed_determined(ip, els, env, determined, in_prime, depth + 1, budget)
        }
        ExprKind::Record(fields) => fields.iter().all(|(_, v)| all_primed_determined(ip, v, env, determined, in_prime, depth + 1, budget)),
        ExprKind::Field { record, .. } => all_primed_determined(ip, record, env, determined, in_prime, depth + 1, budget),
        ExprKind::FnApp { func, args } => {
            all_primed_determined(ip, func, env, determined, in_prime, depth + 1, budget)
                && args.iter().all(|a| all_primed_determined(ip, a, env, determined, in_prime, depth + 1, budget))
        }
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => match ip.expand_for_split(*d, args, env) {
            Some((_, body, env2)) => all_primed_determined(ip, body, &env2, determined, in_prime, depth + 1, budget),
            None => false,
        },
        _ => false,
    }
}

fn eval_const_pure(ip: &Arc<Interp>, e: &Expr, env: &Env) -> Option<Value> {
    if try_is_action_free_in(ip, e, env).ok() != Some(true) || !ip.is_constant_in(e, env) || exprs_may_have_effects(ip, [e.clone()], env) {
        return None;
    }
    ip.without_effects(|| ip.with_eval_fuel(Interp::SPLIT_PASS_FUEL, || ip.eval(e, env, &Ctx::NONE))).ok()
}

/// Infer the scalar tag produced by `e` (in `env`), returning `None` unless
/// guaranteed to evaluate to `Bool`, `Int`, `Str`, or the value of a single
/// source state variable.
fn expr_scalar_tag(ip: &Arc<Interp>, e: &Expr, env: &Env, depth: u32) -> Option<VarReq> {
    if depth >= MAX_PROFILE_DEPTH {
        return None;
    }
    match &*e.kind {
        ExprKind::Num(_) => Some(VarReq::Fixed(ScalarTag::Int)),
        ExprKind::Bool(_) => Some(VarReq::Fixed(ScalarTag::Bool)),
        ExprKind::Str(_) => Some(VarReq::Fixed(ScalarTag::Str)),
        ExprKind::Var(v) => Some(VarReq::SameAsSrc(v.idx())),
        ExprKind::Local(l) => match env.lookup(*l)?.by_name(&ip.prog) {
            Some((target, target_env)) => expr_scalar_tag(ip, target, target_env, depth + 1),
            None => eval_const_pure(ip, e, env).and_then(|v| scalar_tag(&v).map(VarReq::Fixed)),
        },
        ExprKind::And(_) | ExprKind::Or(_) | ExprKind::Quant { .. } => Some(VarReq::Fixed(ScalarTag::Bool)),
        ExprKind::If { then, els, .. } => {
            let a = expr_scalar_tag(ip, then, env, depth + 1)?;
            let b = expr_scalar_tag(ip, els, env, depth + 1)?;
            (a == b).then_some(a)
        }
        ExprKind::Builtin { op, .. } if ip.builtin_override(*op).is_none() => match op {
            B::Plus | B::Minus | B::Mul | B::Div | B::Mod | B::Pow | B::Neg | B::Cardinality | B::Len => {
                Some(VarReq::Fixed(ScalarTag::Int))
            }
            B::Not | B::Eq | B::Neq | B::Lt | B::Le | B::Gt | B::Ge | B::In | B::NotIn | B::SubsetEq | B::Implies | B::Equiv => {
                Some(VarReq::Fixed(ScalarTag::Bool))
            }
            B::ToString => Some(VarReq::Fixed(ScalarTag::Str)),
            _ => eval_const_pure(ip, e, env).and_then(|v| scalar_tag(&v).map(VarReq::Fixed)),
        },
        _ => eval_const_pure(ip, e, env).and_then(|v| scalar_tag(&v).map(VarReq::Fixed)),
    }
}

/// Infer a uniform element `ScalarTag` and static non-emptiness for set `e`.
fn set_elem_scalar_tag(ip: &Arc<Interp>, e: &Expr, env: &Env, depth: u32) -> Option<(ScalarTag, bool)> {
    if depth >= MAX_PROFILE_DEPTH {
        return None;
    }
    match &*e.kind {
        ExprKind::SetEnum(es) if !es.is_empty() => {
            let mut tag = None;
            for el in es {
                let VarReq::Fixed(t) = expr_scalar_tag(ip, el, env, depth + 1)? else { return None };
                match tag {
                    None => tag = Some(t),
                    Some(prev) if prev != t => return None,
                    _ => {}
                }
            }
            tag.map(|t| (t, true))
        }
        ExprKind::Builtin { op, args } if ip.builtin_override(*op).is_none() => match op {
            B::Nat | B::Int => Some((ScalarTag::Int, true)),
            B::Boolean => Some((ScalarTag::Bool, true)),
            B::StringSet => Some((ScalarTag::Str, true)),
            B::DotDot if args.len() == 2 => {
                let nonempty = match (eval_const_pure(ip, &args[0], env), eval_const_pure(ip, &args[1], env)) {
                    (Some(Value::Int(lo)), Some(Value::Int(hi))) => lo <= hi,
                    _ => false,
                };
                Some((ScalarTag::Int, nonempty))
            }
            _ => const_set_elem_tag(ip, e, env),
        },
        _ => const_set_elem_tag(ip, e, env),
    }
}

fn const_set_elem_tag(ip: &Arc<Interp>, e: &Expr, env: &Env) -> Option<(ScalarTag, bool)> {
    let val = eval_const_pure(ip, e, env)?;
    match &val {
        Value::Interval(lo, hi) => Some((ScalarTag::Int, lo <= hi)),
        Value::Set(es) if !es.is_empty() => {
            let first = scalar_tag(&es[0])?;
            es[1..].iter().all(|x| scalar_tag(x) == Some(first)).then_some((first, true))
        }
        Value::LazySet(ls) => match &**ls {
            tlx_value::LazySet::Nat | tlx_value::LazySet::Int => Some((ScalarTag::Int, true)),
            tlx_value::LazySet::StringSet => Some((ScalarTag::Str, true)),
            _ => None,
        },
        _ => None,
    }
}

fn analyze_clause(ip: &Arc<Interp>, clause: &Clause) -> ClauseProfile {
    let mut determined = vec![false; ip.prog.vars.len()];
    let mut any_determined = false;
    let mut bindings = Vec::new();
    let mut has_post_binding_filter = false;
    let mut unproven_primed = false;
    let mut budget = MAX_COVER_VISITS;

    for (e, env) in clause {
        if try_is_action_free_in(ip, e, env).ok() == Some(true) {
            if any_determined {
                has_post_binding_filter = true;
            }
            continue;
        }
        if let ExprKind::Builtin { op: B::Eq, args } = &*e.kind {
            if args.len() == 2 {
                let fresh = unwrap_prime_var(&args[0])
                    .filter(|&v| !determined[v])
                    .map(|v| (v, &args[1]))
                    .or_else(|| unwrap_prime_var(&args[1]).filter(|&v| !determined[v]).map(|v| (v, &args[0])));
                if let Some((v, rhs)) = fresh {
                    if all_primed_determined(ip, rhs, env, &determined, false, 0, &mut budget) {
                        let req = expr_scalar_tag(ip, rhs, env, 0);
                        bindings.push(ClauseBinding { var: v, req, is_membership: false });
                        determined[v] = true;
                        any_determined = true;
                        continue;
                    }
                }
            }
        }
        if let ExprKind::Builtin { op: B::In, args } = &*e.kind {
            if args.len() == 2 {
                if let Some(v) = unwrap_prime_var(&args[0]).filter(|&v| !determined[v]) {
                    if all_primed_determined(ip, &args[1], env, &determined, false, 0, &mut budget) {
                        let elem = set_elem_scalar_tag(ip, &args[1], env, 0);
                        if any_determined && !elem.is_some_and(|(_, nonempty)| nonempty) {
                            has_post_binding_filter = true;
                        }
                        bindings.push(ClauseBinding { var: v, req: elem.map(|(t, _)| VarReq::Fixed(t)), is_membership: true });
                        determined[v] = true;
                        any_determined = true;
                        continue;
                    }
                }
            }
        }
        if let ExprKind::Builtin { op: B::Unchanged, args } = &*e.kind {
            if args.len() == 1 {
                let mut vars = Vec::new();
                if extract_unchanged_vars(ip, &args[0], env, 0, &mut budget, &mut vars) && !vars.is_empty() {
                    for v in vars {
                        if determined[v] {
                            has_post_binding_filter = true;
                        } else {
                            bindings.push(ClauseBinding { var: v, req: Some(VarReq::SameAsSrc(v)), is_membership: false });
                            determined[v] = true;
                            any_determined = true;
                        }
                    }
                    continue;
                }
            }
        }
        if all_primed_determined(ip, e, env, &determined, false, 0, &mut budget) {
            has_post_binding_filter = true;
            continue;
        }
        unproven_primed = true;
        break;
    }

    ClauseProfile { bindings, has_post_binding_filter, unproven_primed }
}

/// Memoized DAG fallback for a single unexpanded leaf (e.g. when `clauses()`
/// hit `MAX_COVER_CLAUSES`): proves that every primed leaf is a `Fixed(tag)`
/// equality/membership agreeing on one `ScalarTag` per variable, and returns
/// `(required_tags, guaranteed_bound_tags)` per variable.
fn dag_fixed_scalar_profile(ip: &Arc<Interp>, e: &Expr, env: &Env) -> Option<(Vec<Option<ScalarTag>>, Vec<Option<ScalarTag>>)> {
    let n = ip.prog.vars.len();
    let mut reqs = vec![None; n];
    let mut memo: HashMap<*const ExprKind, Vec<Option<ScalarTag>>> = HashMap::new();
    let mut budget = MAX_COVER_VISITS;
    let bound = dag_profile_inner(ip, e, env, 0, &mut budget, &mut reqs, &mut memo)?;
    Some((reqs, bound))
}

fn merge_req_tag(slot: &mut Option<ScalarTag>, tag: ScalarTag) -> bool {
    match *slot {
        None => {
            *slot = Some(tag);
            true
        }
        Some(prev) => prev == tag,
    }
}

fn dag_profile_inner(
    ip: &Arc<Interp>,
    e: &Expr,
    env: &Env,
    depth: u32,
    budget: &mut usize,
    reqs: &mut [Option<ScalarTag>],
    memo: &mut HashMap<*const ExprKind, Vec<Option<ScalarTag>>>,
) -> Option<Vec<Option<ScalarTag>>> {
    if *budget == 0 || depth >= MAX_PROFILE_DEPTH {
        return None;
    }
    *budget -= 1;
    let n = reqs.len();
    if try_is_action_free_in(ip, e, env).ok() == Some(true) {
        return Some(vec![None; n]);
    }
    let ptr = Arc::as_ptr(&e.kind);
    let cacheable = env.is_empty();
    if cacheable {
        if let Some(cached) = memo.get(&ptr) {
            return Some(cached.clone());
        }
    }
    let out = match &*e.kind {
        ExprKind::And(es) => {
            let mut acc = vec![None; n];
            for c in es {
                let part = dag_profile_inner(ip, c, env, depth + 1, budget, reqs, memo)?;
                for (a, p) in acc.iter_mut().zip(part) {
                    if let Some(t) = p {
                        if !merge_req_tag(a, t) {
                            return None;
                        }
                    }
                }
            }
            acc
        }
        ExprKind::Or(es) if !es.is_empty() => {
            let mut common: Option<Vec<Option<ScalarTag>>> = None;
            for c in es {
                let part = dag_profile_inner(ip, c, env, depth + 1, budget, reqs, memo)?;
                common = Some(match common {
                    None => part,
                    Some(prev) => prev.into_iter().zip(part).map(|(a, b)| (a == b).then_some(a).flatten()).collect(),
                });
            }
            common?
        }
        ExprKind::Let { body, .. } => dag_profile_inner(ip, body, env, depth + 1, budget, reqs, memo)?,
        ExprKind::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
            let (_, body, env2) = ip.expand_for_split(*d, args, env)?;
            dag_profile_inner(ip, body, &env2, depth + 1, budget, reqs, memo)?
        }
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            let (v, rhs) =
                unwrap_prime_var(&args[0]).map(|v| (v, &args[1])).or_else(|| unwrap_prime_var(&args[1]).map(|v| (v, &args[0])))?;
            if try_is_action_free_in(ip, rhs, env).ok() != Some(true) {
                return None;
            }
            let VarReq::Fixed(tag) = expr_scalar_tag(ip, rhs, env, 0)? else { return None };
            if !merge_req_tag(&mut reqs[v], tag) {
                return None;
            }
            let mut bound = vec![None; n];
            bound[v] = Some(tag);
            bound
        }
        ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
            let v = unwrap_prime_var(&args[0])?;
            if try_is_action_free_in(ip, &args[1], env).ok() != Some(true) {
                return None;
            }
            let (tag, _) = set_elem_scalar_tag(ip, &args[1], env, 0)?;
            if !merge_req_tag(&mut reqs[v], tag) {
                return None;
            }
            let mut bound = vec![None; n];
            bound[v] = Some(tag);
            bound
        }
        _ => return None,
    };
    if cacheable {
        memo.insert(ptr, out.clone());
    }
    Some(out)
}

/// Extract per-variable `(required_tags, guaranteed_bound_tags)` for a single
/// clause, falling back to `dag_fixed_scalar_profile` for an unexpanded leaf.
fn clause_fixed_profile(ip: &Arc<Interp>, clause: &Clause) -> Option<(Vec<Option<ScalarTag>>, Vec<Option<ScalarTag>>)> {
    let n = ip.prog.vars.len();
    let prof = analyze_clause(ip, clause);
    if !prof.unproven_primed {
        let mut reqs = vec![None; n];
        let mut bound = vec![None; n];
        for b in prof.bindings {
            let Some(VarReq::Fixed(tag)) = b.req else { return None };
            if !merge_req_tag(&mut reqs[b.var], tag) || !merge_req_tag(&mut bound[b.var], tag) {
                return None;
            }
        }
        return Some((reqs, bound));
    }
    if clause.len() == 1 {
        return dag_fixed_scalar_profile(ip, &clause[0].0, &clause[0].1);
    }
    None
}

/// Intersection of guaranteed `Fixed(ScalarTag)` bindings across all `clauses`.
fn guaranteed_tags_across<'a>(ip: &Arc<Interp>, clauses: impl Iterator<Item = &'a Clause>) -> Option<Vec<Option<ScalarTag>>> {
    let mut common: Option<Vec<Option<ScalarTag>>> = None;
    for clause in clauses {
        let (_, bound) = clause_fixed_profile(ip, clause)?;
        common = Some(match common {
            None => bound,
            Some(prev) => prev.into_iter().zip(bound).map(|(a, b)| (a == b).then_some(a).flatten()).collect(),
        });
    }
    common
}

fn clauses_reqs_satisfied_by(ip: &Arc<Interp>, mine: &[Clause], guaranteed: &[Option<ScalarTag>]) -> bool {
    mine.iter().all(|clause| {
        let Some((reqs, _)) = clause_fixed_profile(ip, clause) else { return false };
        reqs.iter().zip(guaranteed).all(|(req, guar)| req.is_none() || *req == *guar)
    })
}

/// Whether `mine` soundly covers `next_clauses` for `step_atom`:
/// 1. `clauses_cover_next` holds (exact left-to-right ordered prefixes, no
///    extra or reordered disjuncts), AND
/// 2. either `mine` and `next_clauses` are both a single deterministic clause
///    with no unproven primed conjuncts or non-uniform set membership, OR
///    every clause of `mine` only compares primed variables against scalar
///    tags guaranteed produced by every `Next` clause (so no earlier disjunct
///    can raise a comparison error on a later disjunct's target state).
pub(super) fn clauses_cover_next_safe(ip: &Arc<Interp>, mine: &[Clause], next_clauses: &[Clause]) -> bool {
    if !clauses_cover_next(&ip.prog, mine, next_clauses) {
        return false;
    }
    if mine.len() == 1 && next_clauses.len() == 1 {
        let prof = analyze_clause(ip, &mine[0]);
        if !prof.unproven_primed && prof.bindings.iter().all(|b| !b.is_membership || matches!(b.req, Some(VarReq::Fixed(_)))) {
            return true;
        }
    }
    let Some(guaranteed) = guaranteed_tags_across(ip, next_clauses.iter()) else {
        return false;
    };
    clauses_reqs_satisfied_by(ip, mine, &guaranteed)
}

/// Whether `mine` (owned by the action indices in `included`) is guaranteed
/// not to raise a primed-comparison error on any step produced by an excluded
/// action in `action_clauses` (for `LiveSpec::label_actions`).
pub(super) fn clauses_safe_under_excluded(ip: &Arc<Interp>, mine: &[Clause], action_clauses: &[Vec<Clause>], included: &[usize]) -> bool {
    let mut is_inc = vec![false; action_clauses.len()];
    for &j in included {
        if let Some(slot) = is_inc.get_mut(j) {
            *slot = true;
        }
    }
    let mut excluded = action_clauses.iter().enumerate().filter(|(j, _)| !is_inc[*j]).flat_map(|(_, cs)| cs.iter()).peekable();
    if excluded.peek().is_none() {
        return true;
    }
    let Some(guaranteed) = guaranteed_tags_across(ip, excluded) else {
        return false;
    };
    clauses_reqs_satisfied_by(ip, mine, &guaranteed)
}

/// Classify an `<<action>>_v` atom for `STEPS` caching: if any clause has an
/// unproven primed conjunct, an unproven membership domain (`v' \in S` where
/// `S` may validate target shapes even when empty, such as `[a : 1..y]`,
/// `(1..y) \X {0}`, or `[1..2 -> {}]`), or a non-scalar binding followed by a
/// filter that can discard the branch during enumeration, decline caching;
/// otherwise return all `(var, VarReq)` obligations from membership bindings
/// and post-binding-filtered clauses so `Steps::angle` checks them on `(s, t)`
/// even when enumeration is empty or another disjunct survives.
pub(super) fn steps_action_safety(ip: &Arc<Interp>, action: &Expr, env: &Env) -> StepsSafety {
    let cs = clauses(ip, action, env);
    if cs.is_empty() {
        return StepsSafety::Unsafe;
    }
    let mut discard_reqs: Vec<(usize, VarReq)> = Vec::new();
    let mut fixed_seen: Vec<Option<ScalarTag>> = vec![None; ip.prog.vars.len()];
    for c in &cs {
        let prof = analyze_clause(ip, c);
        if prof.unproven_primed {
            return StepsSafety::Unsafe;
        }
        for b in prof.bindings {
            if b.is_membership || prof.has_post_binding_filter {
                let Some(r) = b.req else {
                    return StepsSafety::Unsafe;
                };
                if let VarReq::Fixed(tag) = r {
                    if !merge_req_tag(&mut fixed_seen[b.var], tag) {
                        return StepsSafety::Unsafe;
                    }
                }
                if !discard_reqs.contains(&(b.var, r)) {
                    discard_reqs.push((b.var, r));
                }
            }
        }
    }
    StepsSafety::Safe(discard_reqs)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::clauses;
    use crate::env::Env;
    use crate::interp::Interp;
    use crate::model::liveness::{FromSteps, StateAtom};
    use tlx_sema::hir::{Expr, ExprKind, OpRef, Span};

    #[test]
    fn guarded_disjunction_coverage_perturbations_negative_and_bounds() {
        let dir = tlx_testkit::TempDir::new("live-guarded-cover");
        let body = "\
EXTENDS Integers, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\\ y = 0
A == x = 0 /\\ x' = 1
B == x = 1 /\\ x' = 2
C == x = 2 /\\ x' = 0
Extra == y = 0
G1 == y' \\in {0, 1}
G2 == y' >= y \\/ y' = 0
Next == (A \\/ B \\/ C) /\\ G1 /\\ G2
NextGrouped == (A \\/ B \\/ C) /\\ (G1 /\\ G2)
Prop == <>(x = 2)

SpecBasic == Init /\\ [][Next]_vars /\\ WF_vars((B \\/ C) /\\ G1 /\\ G2)
SpecNested == Init /\\ [][NextGrouped]_vars /\\ WF_vars(((B \\/ C) /\\ G1) /\\ G2)
SpecReordered == Init /\\ [][Next]_vars /\\ WF_vars((B \\/ C) /\\ G2 /\\ G1)
SpecStrengthened == Init /\\ [][Next]_vars /\\ WF_vars((B /\\ Extra) /\\ G1 /\\ G2)
SpecMissingGuard == Init /\\ [][Next]_vars /\\ WF_vars((B \\/ C) /\\ G1)
SpecCoversNextMissingGuard == Init /\\ [][Next]_vars /\\ WF_vars((A \\/ B \\/ C) /\\ G1)
SpecCoversNextExact == Init /\\ [][Next]_vars /\\ WF_vars(Next)
SpecCoversNextDroppedLead == Init /\\ [][Next]_vars /\\ WF_vars(G1 /\\ G2)
SpecCoversNextExtraDisj == Init /\\ [][Next]_vars /\\ WF_vars(Extra \\/ Next)
SpecCoversNextReorderedConj == Init /\\ [][Next]_vars /\\ WF_vars((A \\/ B \\/ C) /\\ G2 /\\ G1)
SpecCoversNextReorderedDisj == Init /\\ [][Next]_vars /\\ WF_vars((C \\/ B \\/ A) /\\ G1 /\\ G2)
NextEff == TLCSet(1, 1) /\\ A /\\ G1
SpecEff == Init /\\ [][NextEff]_vars /\\ WF_vars(NextEff)

Ap(i) == x = 0 /\\ x' = i
Bp(i) == x = i /\\ x' = 0
NextExOuter == (\\E i \\in 1..2 : (Ap(i) \\/ Bp(i))) /\\ G1 /\\ G2
SpecExOuter == Init /\\ [][NextExOuter]_vars /\\ WF_vars((\\E i \\in 1..2 : Bp(i)) /\\ G1 /\\ G2)
NextExInner == \\E i \\in 1..2 : (Ap(i) \\/ Bp(i)) /\\ G1 /\\ G2
SpecExInner == Init /\\ [][NextExInner]_vars /\\ WF_vars(\\E i \\in 1..2 : Bp(i) /\\ G1 /\\ G2)

D1 == x' = 0 \\/ x' = 1
NextBlowup == D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ D1 /\\ y' = 0
SpecBlowup == Init /\\ [][NextBlowup]_vars /\\ WF_vars(NextBlowup)
";
        let path = dir.write("M.tla", &tlx_testkit::module("M", body));

        let build = |spec: &str, tlc: bool| -> crate::model::InterpModel {
            let cfg = tlx_front::cfg::parse_cfg(&format!("SPECIFICATION {spec}\nPROPERTY Prop\n")).unwrap();
            let prog = tlx_sema::Program::load(&path, &[]).unwrap();
            let ip = Interp::new(prog, cfg).unwrap();
            ip.set_compatibility(tlc);
            crate::model::InterpModel::new(ip).unwrap()
        };

        // 1. Exact ordered-clause sub-actions resolve as Covered (`EnabledVia` + `FromSteps::Covered`)
        //    in both default mode and -tlc, with `covers_next == false` for strict sub-actions.
        for spec in ["SpecBasic", "SpecNested", "SpecExOuter", "SpecExInner"] {
            for tlc in [false, true] {
                let m = build(spec, tlc);
                assert_eq!(m.live.fairness.len(), 1, "{spec} (tlc={tlc}) fairness count");
                let f = m.live.fairness[0];
                assert!(
                    matches!(m.live.state_atoms[f.enabled as usize], StateAtom::EnabledVia(t, _) if t == f.taken),
                    "{spec} (tlc={tlc}) must use StateAtom::EnabledVia"
                );
                assert_eq!(m.live.from_steps[f.taken as usize], FromSteps::Covered, "{spec} (tlc={tlc}) must mark FromSteps::Covered");
                assert!(!m.live.next_steps[f.taken as usize], "{spec} (tlc={tlc}) strict sub-action must have covers_next == false");
            }
        }

        // 2. Reordered and strengthened clauses must NOT resolve as Covered (`EnabledVia`) or
        //    be masked by `action_masks` (preserving left-to-right partial evaluation order).
        for spec in ["SpecReordered", "SpecStrengthened"] {
            for tlc in [false, true] {
                let m = build(spec, tlc);
                let f = m.live.fairness[0];
                assert!(
                    matches!(m.live.state_atoms[f.enabled as usize], StateAtom::Pred(_)),
                    "{spec} (tlc={tlc}) must stay StateAtom::Pred"
                );
                assert_eq!(m.live.from_steps[f.taken as usize], FromSteps::Bounded, "{spec} (tlc={tlc}) must stay FromSteps::Bounded");
                assert!(!m.live.next_steps[f.taken as usize], "{spec} (tlc={tlc}) must have covers_next == false");
                let masked = m
                    .live
                    .action_masks
                    .as_ref()
                    .is_some_and(|masks| (masks.decided[f.taken as usize / 64] & (1u64 << (f.taken % 64))) != 0);
                assert!(!masked, "{spec} (tlc={tlc}) must not mask reordered or extra conjuncts");
            }
        }

        // 3. Action-mask attribution in default mode for exact ordered matches.
        for spec in ["SpecBasic", "SpecNested"] {
            let m = build(spec, false);
            assert_eq!(m.actions.len(), 3, "{spec} should split into 3 guarded actions");
            let f = m.live.fairness[0];
            let masks = m.live.action_masks.as_ref().unwrap_or_else(|| panic!("{spec} must set action_masks"));
            let bit = 1u64 << (f.taken % 64);
            assert_ne!(masks.decided[f.taken as usize / 64] & bit, 0, "{spec} fairness atom must be decided");
            assert_eq!(masks.per_action[0][f.taken as usize / 64] & bit, 0, "{spec} Crash/A action must skip WF atom");
            assert_ne!(masks.per_action[1][f.taken as usize / 64] & bit, 0, "{spec} B action must own WF atom");
            assert_ne!(masks.per_action[2][f.taken as usize / 64] & bit, 0, "{spec} C action must own WF atom");
        }

        // 4. Negative soundness: missing required guard G2 must NOT be Covered.
        for tlc in [false, true] {
            let m = build("SpecMissingGuard", tlc);
            let f = m.live.fairness[0];
            assert!(
                matches!(m.live.state_atoms[f.enabled as usize], StateAtom::Pred(_)),
                "SpecMissingGuard (tlc={tlc}) must remain StateAtom::Pred"
            );
            assert_eq!(
                m.live.from_steps[f.taken as usize],
                FromSteps::Bounded,
                "SpecMissingGuard (tlc={tlc}) must remain FromSteps::Bounded"
            );
            assert!(!m.live.next_steps[f.taken as usize], "SpecMissingGuard (tlc={tlc}) must have covers_next == false");
        }

        // 5. Ordered-prefix `covers_next`: exact `Next` and ordered-prefix `(A \/ B \/ C) /\ G1`
        //    cover `Next == (A \/ B \/ C) /\ G1 /\ G2`; dropped leading guards, extra disjuncts,
        //    reordered conjuncts, and reordered disjuncts must all be rejected.
        for tlc in [false, true] {
            let m_exact = build("SpecCoversNextExact", tlc);
            let f_exact = m_exact.live.fairness[0];
            assert!(m_exact.live.next_steps[f_exact.taken as usize], "SpecCoversNextExact (tlc={tlc}) must hit covers_next");

            let m = build("SpecCoversNextMissingGuard", tlc);
            let f = m.live.fairness[0];
            assert!(
                matches!(m.live.state_atoms[f.enabled as usize], StateAtom::Pred(_)),
                "SpecCoversNextMissingGuard (tlc={tlc}) must remain StateAtom::Pred"
            );
            assert_eq!(
                m.live.from_steps[f.taken as usize],
                FromSteps::Bounded,
                "SpecCoversNextMissingGuard (tlc={tlc}) must remain FromSteps::Bounded"
            );
            assert!(m.live.next_steps[f.taken as usize], "SpecCoversNextMissingGuard (tlc={tlc}) must have covers_next == true");

            for bad in
                ["SpecCoversNextDroppedLead", "SpecCoversNextExtraDisj", "SpecCoversNextReorderedConj", "SpecCoversNextReorderedDisj"]
            {
                let mb = build(bad, tlc);
                let fb = mb.live.fairness[0];
                assert!(!mb.live.next_steps[fb.taken as usize], "{bad} (tlc={tlc}) must reject covers_next");
            }
        }

        // 6. Effectful actions (`TLCSet`) must bypass `covered`, `covers_next`, `STEPS`, and `action_masks`.
        for tlc in [false, true] {
            let m_eff = build("SpecEff", tlc);
            let f_eff = m_eff.live.fairness[0];
            assert!(matches!(m_eff.live.state_atoms[f_eff.enabled as usize], StateAtom::Pred(_)));
            assert_eq!(m_eff.live.from_steps.get(f_eff.taken as usize).copied().unwrap_or_default(), FromSteps::No);
            assert_eq!(m_eff.live.enabled_steps.get(f_eff.enabled as usize).copied().flatten(), None);
            assert!(!m_eff.live.next_steps[f_eff.taken as usize]);
            assert!(m_eff.live.action_masks.is_none());
        }

        // 7. Clause expansion cap (2^9 = 512 > MAX_COVER_CLAUSES = 256) fails closed cleanly
        //    without exponential blowup while still recognizing identical Next == NextBlowup.
        let m_blow = build("SpecBlowup", false);
        let f = m_blow.live.fairness[0];
        assert!(matches!(m_blow.live.state_atoms[f.enabled as usize], StateAtom::EnabledVia(t, _) if t == f.taken));
        assert_eq!(m_blow.live.from_steps[f.taken as usize], FromSteps::Covered);
        assert!(m_blow.live.next_steps[f.taken as usize]);

        // 8. Heterogeneous disjuncts (`x' = 1` vs `x' = "a"`) must disable both `next_steps`
        //    and `action_masks` so incomparable primed checks on later targets are never hidden.
        let het_body = "\
VARIABLES x, y
Init == x = \"a\" /\\ y = 0
A == x' = 1 /\\ y' = 1
B == x' = \"a\" /\\ y' = 1
Next == A \\/ B
Spec == Init /\\ [][Next]_<<x, y>>
PropNext == []<><<Next>>_y
PropA == []<><<A>>_y
";
        let het_path = dir.write("Het.tla", &tlx_testkit::module("Het", het_body));
        for tlc in [false, true] {
            let cfg_next = tlx_front::cfg::parse_cfg("SPECIFICATION Spec\nPROPERTY PropNext\n").unwrap();
            let prog_next = tlx_sema::Program::load(&het_path, &[]).unwrap();
            let ip_next = Interp::new(prog_next, cfg_next).unwrap();
            ip_next.set_compatibility(tlc);
            let m_next = crate::model::InterpModel::new(ip_next).unwrap();
            assert!(!m_next.live.next_steps.iter().any(|&b| b), "covers_next (tlc={tlc}): heterogeneous Next must not set next_steps");

            let cfg_a = tlx_front::cfg::parse_cfg("SPECIFICATION Spec\nPROPERTY PropA\n").unwrap();
            let prog_a = tlx_sema::Program::load(&het_path, &[]).unwrap();
            let ip_a = Interp::new(prog_a, cfg_a).unwrap();
            ip_a.set_compatibility(tlc);
            let m_a = crate::model::InterpModel::new(ip_a).unwrap();
            assert!(m_a.live.action_masks.is_none(), "action_masks (tlc={tlc}): heterogeneous excluded action must not mask <<A>>_y");
        }
    }

    #[test]
    fn clause_expansion_shared_definition_dag_aborts_on_visit_budget() {
        let dir = tlx_testkit::TempDir::new("live-clause-dag");
        let mut defs = String::from(
            "EXTENDS Integers\n\
             VARIABLE x\n\
             Init == x = 0\n\
             D0 == x = 1\n\
             O0 == x' = 1\n",
        );
        for k in 1..=32 {
            let prev = k - 1;
            defs.push_str(&format!("D{k} == D{prev} /\\ D{prev}\n"));
            defs.push_str(&format!("O{k} == O{prev} \\/ O{prev}\n"));
        }
        defs.push_str(
            "NextAndDag == (x' = 1 \\/ x' = 2) /\\ D32\n\
             NextOrDag == (x' = 1 \\/ x' = 2) /\\ O32\n\
             SpecAndDag == Init /\\ [][NextAndDag]_x /\\ WF_x(x' = 1 /\\ D32)\n\
             SpecOrDag == Init /\\ [][NextOrDag]_x /\\ WF_x(x' = 1 /\\ O32)\n\
             Prop == <>(x = 1)\n",
        );
        let path = dir.write("M.tla", &tlx_testkit::module("M", &defs));

        for (spec, next_def, dag_def) in [("SpecAndDag", "NextAndDag", "D32"), ("SpecOrDag", "NextOrDag", "O32")] {
            let cfg = tlx_front::cfg::parse_cfg(&format!("SPECIFICATION {spec}\nPROPERTY Prop\n")).unwrap();
            let prog = tlx_sema::Program::load(&path, &[]).unwrap();
            let ip = Interp::new(prog, cfg).unwrap();

            for probe_def in [next_def, dag_def] {
                let d = ip.root_def(probe_def).unwrap();
                let call = Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: Vec::new() }, Span::default());
                let start = std::time::Instant::now();
                let expanded = clauses(&ip, &call, &Env::default());
                assert!(start.elapsed() < std::time::Duration::from_secs(1), "{spec}/{probe_def}: clauses() took {:?}", start.elapsed());
                assert_eq!(expanded.len(), 1, "{spec}/{probe_def}: budget exhaustion must abort to single unexpanded clause");
                assert_eq!(expanded[0].len(), 1, "{spec}/{probe_def}: budget exhaustion must return original top-level leaf");
                assert!(Arc::ptr_eq(&expanded[0][0].0.kind, &call.kind), "{spec}/{probe_def}: aborted clause must preserve original expr");
            }

            let model_start = std::time::Instant::now();
            let m = crate::model::InterpModel::new(ip).unwrap();
            assert!(model_start.elapsed() < std::time::Duration::from_secs(1), "{spec}: InterpModel::new took {:?}", model_start.elapsed());
            assert_eq!(m.live.fairness.len(), 1);
        }
    }
}

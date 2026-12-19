//! Set filters over powersets (`{E \in SUBSET B : P(E)}`) pruned by
//! element-level, membership, subset, and cardinality constraints.
//!
//! `{E \in SUBSET B : \A e \in E : Q(e)}` otherwise enumerates all `2^|B|`
//! subsets of `B` even when only a small subset `B' = {b \in B : Q(b)}` can
//! contribute elements (for example `SpanTreeTest5Nodes`, where
//! `|SUBSET Nodes| = 32` gives `2^32` subsets while only 10 two-element edges
//! satisfy `Cardinality(e) = 2`, leaving `2^10 = 1,024` subsets).
//!
//! Soundness and TLC error preservation:
//! - Constraints are extracted strictly left-to-right from the leading prefix
//!   of top-level conjuncts (peeling pure single-argument aliases of `E`).
//! - Every extracted constraint must be effect-free and must succeed without
//!   error across the entire current candidate domain (for example, probing
//!   `Q(b)` on every currently reachable element `b` and requiring `Ok(Bool)`
//!   on all of them). If any probe errors or encounters an unsupported value,
//!   extraction stops immediately: if no prefix constraint applied yet, the
//!   filter falls back to unpruned `SUBSET` streaming; otherwise the failing
//!   conjunct and all later conjuncts remain as residuals evaluated in exact
//!   left-to-right order on every surviving subset.
//! - Once the candidate space becomes empty, later prefix conjuncts are not
//!   evaluated (preserving TLC `/\` short-circuiting).
//! - Surviving subsets are streamed through `ops::for_each_constrained_subset`,
//!   which preserves TLC's exact `SUBSET` enumeration order (increasing
//!   cardinality, then lexicographic by base index).
//!
//! HIR plan compilation and constraint recognition live here; runtime
//! `CandidateState` narrowing and probing live in `narrow`.

mod narrow;

use tlx_front::ast::QuantKind;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{BoundVars, Expr, ExprKind as H, LocalId, OpRef, VarId};
use tlx_value::Value;

use crate::env::{expr_depends_on_local, Env, LocalDependencyOptions};
use crate::interp::{Interp, PrimedVarPolicy};

pub(crate) use narrow::{apply_constraint, narrow_action_guards, Applied, CandidateState, MAX_PROBE_BASE};

/// Maximum depth when peeling pure top-level operator aliases.
pub(crate) const MAX_EXPAND: usize = 8;

/// A recognized subset constraint on an unassigned primed action variable `v'`.
pub(crate) struct ActionConstraint(pub(super) Constraint);

/// Target subset variable being constrained: either a set-filter bound local
/// (`{E \in SUBSET B : P(E)}`) or an unassigned primed state variable in a
/// next-state action (`v' \in SUBSET U /\ L \subseteq v' /\ ...`).
#[derive(Clone, Copy)]
pub(crate) enum Target<'a> {
    Local(LocalId),
    PrimedVar { var: VarId, s1: &'a [Option<Value>] },
}

/// Recognize a leading subset guard `e` (in `env`) on an unassigned next-state
/// variable `var'` (reusing the exact same constraint AST recognizer as
/// `SubsetPred`).
pub(crate) fn recognize_action_constraint(ip: &Interp, e: &Expr, var: VarId, s1: &[Option<Value>], env: &Env) -> Option<ActionConstraint> {
    recognize_constraint(ip, e, Target::PrimedVar { var, s1 }, env).map(ActionConstraint)
}

/// Compiled leading-prefix plan for filtering `SUBSET B` with bound variable `var`.
pub(crate) struct SubsetPred {
    pub(super) var: LocalId,
    pub(super) steps: Vec<Step>,
}

pub(super) enum Step {
    /// Record an alias local (parameter of an expanded pure 1-arg operator)
    /// that binds to the same subset `E` when evaluating residual conjuncts.
    BindAlias(LocalId),
    /// A recognized leading constraint together with its original conjunct
    /// expression (used verbatim if runtime probing falls back to residual).
    Constraint { kind: Constraint, expr: Expr },
    /// An unrecognized conjunct evaluated verbatim on every surviving subset.
    Residual(Expr),
}

#[derive(Clone, Copy)]
pub(crate) enum CardOp {
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CardOp {
    fn flip(self) -> Self {
        match self {
            CardOp::Eq => CardOp::Eq,
            CardOp::Neq => CardOp::Neq,
            CardOp::Lt => CardOp::Gt,
            CardOp::Le => CardOp::Ge,
            CardOp::Gt => CardOp::Lt,
            CardOp::Ge => CardOp::Le,
        }
    }
}

pub(crate) enum Constraint {
    /// `\A v \in E : body` (`negate = false`) or `~(\E v \in E : body)` (`negate = true`).
    ForallElem { vars: BoundVars, body: Expr, negate: bool },
    /// `E \subseteq rhs`.
    SubsetUpper { rhs: Expr },
    /// `lhs \subseteq E`.
    SubsetLower { lhs: Expr },
    /// `elem \in E` (`required = true`) or `elem \notin E` / `~(elem \in E)` (`required = false`).
    ElemMem { elem: Expr, required: bool },
    /// `E \cap other = {}` (`var_on_left = true`) or `other \cap E = {}` (`var_on_left = false`).
    Disjoint { other: Expr, var_on_left: bool },
    /// `Cardinality(E) <op> rhs`.
    CardCmp { op: CardOp, rhs: Expr },
    /// `Cardinality({expr : v \in E}) <op> rhs`: `|{expr : v \in E}| <= |E|`,
    /// so a lower bound on the image's size is one on `E`'s size (the
    /// prototype's quorum check `Cardinality({Node(v) : v \in E}) >= k`).
    ImageCard { vars: BoundVars, expr: Expr, op: CardOp, rhs: Expr },
    /// `Cardinality(E) \in set`.
    CardIn { set: Expr },
    /// `E = other`, `E /= other`, `~(E = other)`, `~(E /= other)`, or
    /// `~(E \subseteq other)` where `other` evaluates to a concrete empty set
    /// (`{}` or an empty interval such as `1..0`). `other: None` is the
    /// literal `{}` fast path.
    EmptyCmp { other: Option<Expr>, empty: bool },
}

impl SubsetPred {
    /// Compile `pred` (in `env`) for a filter `{E \in SUBSET B : pred}` if at
    /// least one leading conjunct can be pruned structurally.
    pub(crate) fn compile(ip: &Interp, vars: &BoundVars, pred: &Expr, env: &Env) -> Option<SubsetPred> {
        let BoundVars::Many(ls) = vars else { return None };
        let [var] = ls.as_slice() else { return None };
        let mut steps = Vec::new();
        let mut has_constraint = false;
        collect_steps(ip, pred, *var, env, 0, &mut steps, &mut has_constraint);
        has_constraint.then_some(SubsetPred { var: *var, steps })
    }
}

/// Flatten leading conjuncts of `e` into `steps`. Stops recognizing constraints
/// once an unrecognized conjunct is encountered (recording it and all subsequent
/// conjuncts as `Step::Residual`), preserving exact left-to-right order.
fn collect_steps(ip: &Interp, e: &Expr, target: LocalId, env: &Env, depth: usize, steps: &mut Vec<Step>, has_constraint: &mut bool) {
    // Once a residual has appeared, stop flattening/peeling so later
    // constraints can never be reordered ahead of it and recursive/complex
    // residuals are left intact.
    if steps.iter().any(|s| matches!(s, Step::Residual(_))) {
        steps.push(Step::Residual(e.clone()));
        return;
    }

    match &*e.kind {
        H::And(es) => {
            for c in es {
                collect_steps(ip, c, target, env, depth, steps, has_constraint);
            }
            return;
        }
        H::Apply { op: OpRef::Def(d), args } if depth < MAX_EXPAND && args.len() == 1 && is_target_local(ip, &args[0], target, env, 0) => {
            if let Some((rd, body)) = ip.plain_op_body(*d) {
                let def = &ip.prog.defs[rd.idx()];
                if !ip.prog.def_is_let(rd) && !ip.def_effectful(rd) && !ip.is_recursive(rd) && def.params.len() == 1 {
                    let param = def.params[0];
                    steps.push(Step::BindAlias(param));
                    collect_steps(ip, body, param, &Env::default(), depth + 1, steps, has_constraint);
                    return;
                }
            }
        }
        _ => {}
    }

    if let Some(kind) = recognize_constraint(ip, e, Target::Local(target), env) {
        *has_constraint = true;
        steps.push(Step::Constraint { kind, expr: e.clone() });
    } else {
        steps.push(Step::Residual(e.clone()));
    }
}

fn is_var_expr(ip: &Interp, e: &Expr, var: VarId, env: &Env, depth: usize) -> bool {
    if depth > MAX_EXPAND {
        return false;
    }
    match &*e.kind {
        H::Var(v) => *v == var,
        H::Local(l) => env.lookup(*l).and_then(|b| b.by_name(&ip.prog)).is_some_and(|(a, aenv)| is_var_expr(ip, a, var, aenv, depth + 1)),
        H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
            ip.plain_op_body(*d).is_some_and(|(rd, body)| is_var_expr(ip, body, var, &ip.def_env(rd, env), depth + 1))
        }
        H::Let { body, .. } => is_var_expr(ip, body, var, env, depth + 1),
        _ => false,
    }
}

fn is_primed_var_expr(ip: &Interp, e: &Expr, var: VarId, env: &Env, depth: usize) -> bool {
    if depth > MAX_EXPAND {
        return false;
    }
    match &*e.kind {
        H::Builtin { op: B::Prime, args } if args.len() == 1 => is_var_expr(ip, &args[0], var, env, depth + 1),
        H::Local(l) => {
            env.lookup(*l).and_then(|b| b.by_name(&ip.prog)).is_some_and(|(a, aenv)| is_primed_var_expr(ip, a, var, aenv, depth + 1))
        }
        H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
            ip.plain_op_body(*d).is_some_and(|(rd, body)| is_primed_var_expr(ip, body, var, &ip.def_env(rd, env), depth + 1))
        }
        H::Let { body, .. } => is_primed_var_expr(ip, body, var, env, depth + 1),
        _ => false,
    }
}

fn is_target_expr(ip: &Interp, e: &Expr, target: Target<'_>, env: &Env) -> bool {
    match target {
        Target::Local(l) => is_target_local(ip, e, l, env, 0),
        Target::PrimedVar { var, .. } => is_primed_var_expr(ip, e, var, env, 0),
    }
}

/// Whether `e` is the subset bound local `l`, following call-by-name bindings,
/// 0-ary operator aliases, and `LET` wrappers.
fn is_target_local(ip: &Interp, e: &Expr, l: LocalId, env: &Env, depth: usize) -> bool {
    if depth > MAX_EXPAND {
        return false;
    }
    match &*e.kind {
        H::Local(m) if *m == l => true,
        H::Local(m) => env.lookup(*m).and_then(|b| b.by_name(&ip.prog)).is_some_and(|(a, aenv)| is_target_local(ip, a, l, aenv, depth + 1)),
        H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
            ip.plain_op_body(*d).is_some_and(|(rd, body)| is_target_local(ip, body, l, &ip.def_env(rd, env), depth + 1))
        }
        H::Let { body, .. } => is_target_local(ip, body, l, env, depth + 1),
        _ => false,
    }
}

fn is_empty_set_literal(e: &Expr) -> bool {
    matches!(&*e.kind, H::SetEnum(es) if es.is_empty())
}

/// Unwrap plain, non-recursive, effect-free top-level 0-ary definitions (such
/// as `Empty == 1..0`) for empty-set guard recognition.
fn resolve_plain_zero_ary<'a>(ip: &'a Interp, e: &'a Expr, env: &'a Env) -> (&'a Expr, &'a Env) {
    let mut cur = e;
    let mut cur_env = env;
    for _ in 0..=MAX_EXPAND {
        match &*cur.kind {
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let Some((rd, body)) = ip.plain_op_body(*d) else { break };
                if ip.prog.def_is_let(rd) || ip.is_recursive(rd) || ip.def_effectful(rd) {
                    break;
                }
                cur = body;
                cur_env = &crate::env::Env::EMPTY;
            }
            _ => break,
        }
    }
    (cur, cur_env)
}

/// If one side of `a = b` / `a /= b` is `target` and the other side is pure
/// and independent of `target`, return `Some(None)` for literal `{}` or
/// `Some(Some(other))` so runtime narrowing can check whether `other` evaluates
/// to a concrete empty set (`{}` or an empty interval such as `1..0`).
fn empty_cmp_other(ip: &Interp, a: &Expr, b: &Expr, target: Target<'_>, env: &Env) -> Option<Option<Expr>> {
    let check_other = |other: &Expr| -> Option<Option<Expr>> {
        let (resolved, renv) = resolve_plain_zero_ary(ip, other, env);
        if !is_pure_independent(ip, resolved, target, renv) {
            return None;
        }
        Some((!is_empty_set_literal(resolved)).then(|| resolved.clone()))
    };
    if is_target_expr(ip, a, target, env) {
        check_other(b)
    } else if is_target_expr(ip, b, target, env) {
        check_other(a)
    } else {
        None
    }
}

fn is_cardinality_of(ip: &Interp, e: &Expr, target: Target<'_>, env: &Env) -> bool {
    if ip.builtin_override(B::Cardinality).is_some() {
        return false;
    }
    match &*e.kind {
        H::Builtin { op: B::Cardinality, args } | H::Apply { op: OpRef::Builtin(B::Cardinality), args } => {
            args.len() == 1 && is_target_expr(ip, &args[0], target, env)
        }
        H::Apply { op: OpRef::Def(d), args } if args.len() == 1 && is_target_expr(ip, &args[0], target, env) => {
            let rd = ip.redirect_def(*d);
            !ip.def_value.contains_key(&rd) && ip.prog.defs[rd.idx()].builtin == Some(B::Cardinality)
        }
        _ => false,
    }
}

/// The set map `{expr : vars \in E}` whose cardinality `e` computes, when `E`
/// is the target: `|{expr : v \in E}| <= |E|`, so lower bounds transfer.
fn cardinality_image_of(ip: &Interp, e: &Expr, target: Target<'_>, env: &Env, depth: usize) -> Option<(BoundVars, Expr)> {
    if depth > MAX_EXPAND || ip.builtin_override(B::Cardinality).is_some() {
        return None;
    }
    let (arg, arg_env) = match &*e.kind {
        H::Builtin { op: B::Cardinality, args } | H::Apply { op: OpRef::Builtin(B::Cardinality), args } if args.len() == 1 => {
            (&args[0], env)
        }
        H::Apply { op: OpRef::Def(d), args } if args.len() == 1 => {
            let rd = ip.redirect_def(*d);
            if ip.def_value.contains_key(&rd) || ip.prog.defs[rd.idx()].builtin != Some(B::Cardinality) {
                return None;
            }
            (&args[0], env)
        }
        H::Local(l) => {
            let (a, aenv) = env.lookup(*l)?.by_name(&ip.prog)?;
            return cardinality_image_of(ip, a, target, aenv, depth + 1);
        }
        _ => return None,
    };
    let (map, map_env) = resolve_alias(ip, arg, arg_env)?;
    let H::SetMap { expr, bounds } = &*map.kind else { return None };
    let [b] = bounds.as_slice() else { return None };
    if is_target_expr(ip, &b.set, target, map_env) && is_single_elem_binder(&b.vars) && is_pure_independent(ip, expr, target, map_env) {
        return Some((b.vars.clone(), expr.clone()));
    }
    None
}

/// Resolve `e` through call-by-name bindings and plain 0-ary operator aliases
/// for syntactic recognition; the returned environment is `e`'s.
fn resolve_alias<'a>(ip: &'a Interp, e: &'a Expr, env: &'a Env) -> Option<(&'a Expr, &'a Env)> {
    let mut e = e;
    let mut env = env;
    for _ in 0..=MAX_EXPAND {
        match &*e.kind {
            H::Local(l) => match env.lookup(*l)?.by_name(&ip.prog) {
                Some((a, aenv)) => {
                    e = a;
                    env = aenv;
                }
                None => return None,
            },
            H::Apply { op: OpRef::Def(d), args } if args.is_empty() => {
                let (_, body) = ip.plain_op_body(*d)?;
                e = body;
                env = &crate::env::Env::EMPTY;
            }
            _ => return Some((e, env)),
        }
    }
    None
}

fn builtin_op<'a>(ip: &Interp, e: &'a Expr) -> Option<(B, &'a [Expr])> {
    match &*e.kind {
        H::Builtin { op, args } | H::Apply { op: OpRef::Builtin(op), args } if ip.builtin_override(*op).is_none() => {
            Some((*op, args.as_slice()))
        }
        H::Apply { op: OpRef::Def(d), args } => {
            let rd = ip.redirect_def(*d);
            if ip.def_value.contains_key(&rd) {
                return None;
            }
            let op = ip.prog.defs[rd.idx()].builtin?;
            ip.builtin_override(op).is_none().then_some((op, args.as_slice()))
        }
        _ => None,
    }
}

/// Whether `e` is effect-free and does not depend on `target`.
fn is_pure_independent(ip: &Interp, e: &Expr, target: Target<'_>, env: &Env) -> bool {
    match target {
        Target::Local(l) => {
            ip.is_effect_free_in(e, env, PrimedVarPolicy::Forbid)
                && !expr_depends_on_local(
                    &ip.prog,
                    e,
                    env,
                    &mut |candidate| candidate == l,
                    LocalDependencyOptions { pending_matches: true, global_def_guard: true, guard_local_cycles: false },
                )
        }
        Target::PrimedVar { var, s1 } => ip.is_effect_free_in(e, env, PrimedVarPolicy::AllowAssignedExcept { exclude: var, s1 }),
    }
}

pub(crate) fn recognize_constraint(ip: &Interp, e: &Expr, target: Target<'_>, env: &Env) -> Option<Constraint> {
    // `\A v \in E : Q(v)`
    if let H::Quant { kind: QuantKind::Forall, bounds, body } = &*e.kind {
        if let [b] = bounds.as_slice() {
            if is_target_expr(ip, &b.set, target, env) && is_single_elem_binder(&b.vars) && is_pure_independent(ip, body, target, env) {
                return Some(Constraint::ForallElem { vars: b.vars.clone(), body: body.clone(), negate: false });
            }
        }
    }

    let (op, args) = builtin_op(ip, e)?;
    match (op, args) {
        // `~(...)`: negated existential, negated membership, negated empty/inequality,
        // or `~(E \subseteq empty)`.
        (B::Not, [inner]) => {
            if let H::Quant { kind: QuantKind::Exists, bounds, body } = &*inner.kind {
                if let [b] = bounds.as_slice() {
                    if is_target_expr(ip, &b.set, target, env)
                        && is_single_elem_binder(&b.vars)
                        && is_pure_independent(ip, body, target, env)
                    {
                        return Some(Constraint::ForallElem { vars: b.vars.clone(), body: body.clone(), negate: true });
                    }
                }
            }
            if let Some((iop, iargs)) = builtin_op(ip, inner) {
                match (iop, iargs) {
                    (B::In, [elem, set]) if is_target_expr(ip, set, target, env) && is_pure_independent(ip, elem, target, env) => {
                        return Some(Constraint::ElemMem { elem: elem.clone(), required: false });
                    }
                    (B::NotIn, [elem, set]) if is_target_expr(ip, set, target, env) && is_pure_independent(ip, elem, target, env) => {
                        return Some(Constraint::ElemMem { elem: elem.clone(), required: true });
                    }
                    (B::Eq | B::Neq, [a, b]) => {
                        if let Some(other) = empty_cmp_other(ip, a, b, target, env) {
                            return Some(Constraint::EmptyCmp { other, empty: iop == B::Neq });
                        }
                    }
                    (B::SubsetEq, [a, b]) if is_target_expr(ip, a, target, env) => {
                        let (resolved, renv) = resolve_plain_zero_ary(ip, b, env);
                        if is_pure_independent(ip, resolved, target, renv) {
                            let other = (!is_empty_set_literal(resolved)).then(|| resolved.clone());
                            return Some(Constraint::EmptyCmp { other, empty: false });
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        // `E \subseteq T` or `T \subseteq E`
        (B::SubsetEq, [lhs, rhs]) => {
            if is_target_expr(ip, lhs, target, env) && is_pure_independent(ip, rhs, target, env) {
                Some(Constraint::SubsetUpper { rhs: rhs.clone() })
            } else if is_target_expr(ip, rhs, target, env) && is_pure_independent(ip, lhs, target, env) {
                Some(Constraint::SubsetLower { lhs: lhs.clone() })
            } else {
                None
            }
        }
        // `x \in E`, `x \notin E`, `Cardinality(E) \in S`
        (B::In, [lhs, rhs]) => {
            if is_target_expr(ip, rhs, target, env) && is_pure_independent(ip, lhs, target, env) {
                Some(Constraint::ElemMem { elem: lhs.clone(), required: true })
            } else if is_cardinality_of(ip, lhs, target, env) && is_pure_independent(ip, rhs, target, env) {
                Some(Constraint::CardIn { set: rhs.clone() })
            } else {
                None
            }
        }
        (B::NotIn, [lhs, rhs]) if is_target_expr(ip, rhs, target, env) && is_pure_independent(ip, lhs, target, env) => {
            Some(Constraint::ElemMem { elem: lhs.clone(), required: false })
        }
        // `E = {}`, `E /= {}`, `E \cap T = {}`, `Cardinality(E) <cmp> k`
        (B::Eq | B::Neq | B::Lt | B::Le | B::Gt | B::Ge, [lhs, rhs]) => {
            let cmp = match op {
                B::Eq => CardOp::Eq,
                B::Neq => CardOp::Neq,
                B::Lt => CardOp::Lt,
                B::Le => CardOp::Le,
                B::Gt => CardOp::Gt,
                B::Ge => CardOp::Ge,
                _ => unreachable!(),
            };
            if matches!(op, B::Eq | B::Neq) {
                if let Some(other) = empty_cmp_other(ip, lhs, rhs, target, env) {
                    return Some(Constraint::EmptyCmp { other, empty: op == B::Eq });
                }
                if op == B::Eq {
                    let cap_side = if is_empty_set_literal(rhs) {
                        Some(lhs)
                    } else if is_empty_set_literal(lhs) {
                        Some(rhs)
                    } else {
                        None
                    };
                    if let Some(cap_expr) = cap_side {
                        if let Some((B::Cap, [a, b])) = builtin_op(ip, cap_expr) {
                            if is_target_expr(ip, a, target, env) && is_pure_independent(ip, b, target, env) {
                                return Some(Constraint::Disjoint { other: b.clone(), var_on_left: true });
                            }
                            if is_target_expr(ip, b, target, env) && is_pure_independent(ip, a, target, env) {
                                return Some(Constraint::Disjoint { other: a.clone(), var_on_left: false });
                            }
                        }
                    }
                }
            }
            if is_cardinality_of(ip, lhs, target, env) && is_pure_independent(ip, rhs, target, env) {
                Some(Constraint::CardCmp { op: cmp, rhs: rhs.clone() })
            } else if is_cardinality_of(ip, rhs, target, env) && is_pure_independent(ip, lhs, target, env) {
                Some(Constraint::CardCmp { op: cmp.flip(), rhs: lhs.clone() })
            } else if let Some((vars, expr)) = cardinality_image_of(ip, lhs, target, env, 0) {
                if is_pure_independent(ip, rhs, target, env) {
                    Some(Constraint::ImageCard { vars, expr, op: cmp, rhs: rhs.clone() })
                } else {
                    None
                }
            } else if let Some((vars, expr)) = cardinality_image_of(ip, rhs, target, env, 0) {
                if is_pure_independent(ip, lhs, target, env) {
                    Some(Constraint::ImageCard { vars, expr, op: cmp.flip(), rhs: lhs.clone() })
                } else {
                    None
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_single_elem_binder(vars: &BoundVars) -> bool {
    match vars {
        BoundVars::Many(ls) => ls.len() == 1,
        BoundVars::Tuple(_) => true,
    }
}

#[cfg(test)]
mod tests {
    use tlx_sema::hir::DefKind;
    use tlx_value::{ops, Value};

    use crate::env::Env;
    use crate::eval::Ctx;
    use crate::interp::Interp;

    fn load_and_eval(spec: &str, name: &str) -> Result<Vec<Value>, String> {
        let dir = tlx_testkit::TempDir::new("subsetfilter");
        let path = dir.join("Test.tla");
        std::fs::write(&path, spec).unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), Default::default()).unwrap();
        let def = ip.root_def(name).unwrap();
        let DefKind::Op(body) = &ip.prog.defs[def.idx()].kind else { panic!("expected operator") };
        let set = ip.eval(body, &Env::default(), &Ctx::NONE).map_err(|e| e.to_string())?;
        ops::enumerate(&set).map_err(|e| e.to_string())
    }

    fn eval_value(spec: &str, name: &str) -> Result<Value, String> {
        eval_with_config(spec, name, "")
    }

    fn eval_with_config(spec: &str, name: &str, cfg: &str) -> Result<Value, String> {
        let dir = tlx_testkit::TempDir::new("subsetfilter-val");
        let path = dir.join("Test.tla");
        std::fs::write(&path, spec).unwrap();
        let ip = Interp::new(tlx_sema::Program::load(&path, &[]).unwrap(), tlx_front::cfg::parse_cfg(cfg).unwrap()).unwrap();
        let def = ip.root_def(name).unwrap();
        let DefKind::Op(body) = &ip.prog.defs[def.idx()].kind else { panic!("expected operator") };
        ip.eval(body, &Env::default(), &Ctx::NONE).map_err(|e| e.to_string())
    }

    #[test]
    fn large_interval_filters_stream_the_first_witness() {
        let spec = r#"---- MODULE Test ----
EXTENDS Integers
Nonempty == {S \in SUBSET (1..1000000000) : S /= {}} \subseteq {}
Exclude == {S \in SUBSET (1..1000000000) : 1 \notin S} \subseteq {}
====
"#;
        for name in ["Nonempty", "Exclude"] {
            assert_eq!(eval_value(spec, name).unwrap(), Value::Bool(false));
        }
    }

    #[test]
    fn left_interval_intersection_preserves_length_error() {
        let spec = r#"---- MODULE Test ----
EXTENDS Integers
Filtered == {E \in SUBSET {1, 2} : (-1500000000..1500000000) \cap E = {}}
====
"#;
        let error = load_and_eval(spec, "Filtered").unwrap_err();
        assert!(error.contains("Size of interval value exceeds the maximum representable size"), "{error}");
    }

    #[test]
    fn probes_preserve_register_effects_and_lazy_early_stop() {
        let spec = r#"---- MODULE Test ----
EXTENDS Integers, FiniteSets, TLC
TestOp(Op(_)) == LET Helper(e) == Op(e) IN {E \in SUBSET {1,2} : \A e \in E : Helper(e)}
HigherOrder == TLCSet(9,0) /\ Cardinality(TestOp(LAMBDA e : TLCSet(9,TLCGet(9)+1) /\ e = 1)) = 2 /\ TLCGet(9) = 4
BadSet == {z \in SUBSET {1} : TLCSet(9,TLCGet(9)+1) /\ z = {}}
LazyBase == TLCSet(9,0) /\ ~({S \in SUBSET {BadSet} : \A s \in S : {} \in s} \subseteq {}) /\ TLCGet(9) = 0
F == [z \in Nat |-> IF TLCSet(9,TLCGet(9)+1) THEN z ELSE z]
Check(e) == F[e] = 1
LazyDef == TLCSet(9,0) /\ Cardinality({S \in SUBSET {1,2} : \A e \in S : Check(e)}) = 2 /\ TLCGet(9) = 4
MyCard(e) == IF TLCSet(9,TLCGet(9)+1) THEN 2 ELSE 2
Override == TLCSet(9,0) /\ ({S \in SUBSET {{1,2},{3}} : \A e \in S : Cardinality(e) = 2} = SUBSET {{1,2},{3}}) /\ TLCGet(9) = 4
====
"#;
        for name in ["HigherOrder", "LazyBase", "LazyDef"] {
            assert_eq!(eval_value(spec, name).unwrap(), Value::Bool(true), "{name}");
        }
        assert_eq!(eval_with_config(spec, "Override", "CONSTANT Cardinality <- MyCard").unwrap(), Value::Bool(true));
    }

    #[test]
    fn spantree_5_nodes_edge_sets_prunes_exponential_powerset() {
        let spec = r#"---- MODULE Test ----
EXTENDS Integers, FiniteSets
Nodes == {1, 2, 3, 4, 5}
EdgeSets == {E \in SUBSET (SUBSET Nodes) : \A e \in E : Cardinality(e) = 2}
====
"#;
        let elems = load_and_eval(spec, "EdgeSets").unwrap();
        assert_eq!(elems.len(), 1024);
        assert_eq!(elems[0], Value::Set(Vec::new().into()));
        // Last element must be the set of all 10 two-element edges.
        let Value::Set(last) = elems.last().unwrap() else { panic!("expected set") };
        assert_eq!(last.len(), 10);
    }

    #[test]
    fn constrained_subset_matches_brute_force_order_and_semantics() {
        let spec = r#"---- MODULE Test ----
EXTENDS Integers, FiniteSets
S == 1..6
Id(x) == x
IsEven(e) == e % 2 = 0
OnlyEven(E) == \A e \in E : IsEven(e)

F1 == {E \in SUBSET S : \A e \in E : e % 2 = 0}
F2 == {E \in SUBSET S : OnlyEven(E) /\ Cardinality(E) = 2}
F3 == {E \in SUBSET S : 2 \in E /\ 5 \notin E /\ Cardinality(E) <= 3}
F4 == {E \in SUBSET S : {2, 4} \subseteq E /\ E \subseteq {1, 2, 4, 6}}
F5 == {E \in SUBSET S : E \cap {1, 3, 5} = {} /\ E /= {}}
F6 == {E \in SUBSET S : ~(\E e \in E : e > 3) /\ Cardinality(E) \in {1, 3}}
F7 == {E \in SUBSET S : LET k == 2 IN (\A e \in E : e <= 4) /\ Cardinality(E) = k}
F8 == {E \in SUBSET S : (\A e \in E : e <= 4) /\ (\E x \in E : x = 3)}
F9 == {E \in SUBSET (1..40) : Cardinality(E) = 2 /\ 1 \in E}

\* Unpruned reference using a non-matching leading conjunct (TRUE \/ E = {}).
Ref1 == {E \in SUBSET S : (TRUE \/ E = {}) /\ (\A e \in E : e % 2 = 0)}
Ref2 == {E \in SUBSET S : (TRUE \/ E = {}) /\ OnlyEven(E) /\ Cardinality(E) = 2}
Ref3 == {E \in SUBSET S : (TRUE \/ E = {}) /\ 2 \in E /\ 5 \notin E /\ Cardinality(E) <= 3}
Ref4 == {E \in SUBSET S : (TRUE \/ E = {}) /\ {2, 4} \subseteq E /\ E \subseteq {1, 2, 4, 6}}
Ref5 == {E \in SUBSET S : (TRUE \/ E = {}) /\ E \cap {1, 3, 5} = {} /\ E /= {}}
Ref6 == {E \in SUBSET S : (TRUE \/ E = {}) /\ ~(\E e \in E : e > 3) /\ Cardinality(E) \in {1, 3}}
Ref7 == {E \in SUBSET S : (TRUE \/ E = {}) /\ (LET k == 2 IN (\A e \in E : e <= 4) /\ Cardinality(E) = k)}
Ref8 == {E \in SUBSET S : (TRUE \/ E = {}) /\ (\A e \in E : e <= 4) /\ (\E x \in E : x = 3)}
====
"#;
        for i in 1..=8 {
            let opt = load_and_eval(spec, &format!("F{i}")).unwrap();
            let reference = load_and_eval(spec, &format!("Ref{i}")).unwrap();
            assert_eq!(opt, reference, "mismatch on F{i}");
        }
        let f9 = load_and_eval(spec, "F9").unwrap();
        assert_eq!(f9.len(), 39);
    }

    #[test]
    fn preserves_errors_and_early_stop_semantics() {
        let spec = r#"---- MODULE Test ----
EXTENDS Integers, FiniteSets
\* Streaming early stop on E = {} must NOT trigger 1 \div 0 on e = 0.
FullEnumErr == {E \in SUBSET {0, 1, 2} : \A e \in E : 1 \div e = 1}
\* Non-boolean body on e = 2 must report error on full enumeration, not silently drop 2.
NonBoolErr == {E \in SUBSET {1, 2} : \A e \in E : IF e = 1 THEN TRUE ELSE 42}
\* Earlier residual error must NOT be swallowed by a later subset constraint.
ResidualOrderErr == {E \in SUBSET {1, 2} : (IF 2 \in E THEN 1 \div 0 = 0 ELSE TRUE) /\ (\A e \in E : e = 1)}
\* Incomparable membership must still report comparison error on {1}.
IncomparableErr == {E \in SUBSET {1, 2} : "a" \in E}
\* Earlier prefix constraint eliminating 0 prevents division by zero in second conjunct.
ShortCircuitSafe == {E \in SUBSET {0, 1, 2} : (\A e \in E : e /= 0) /\ (\A e \in E : 1 \div e = 1)}
\* Empty prefix short-circuits later erroring conjunct.
EmptyPrefixShortCircuit == {E \in SUBSET {1, 2} : 99 \in E /\ (1 \div 0 = 0)}
\* LET depending on E must NOT share its cache across subsets.
LetDependingOnE == {E \in SUBSET {1, 2, 3} : LET c == Cardinality(E) IN c = 2}
====
"#;
        let err_set = eval_value(spec, "FullEnumErr").unwrap();
        let mut first = None;
        let completed = ops::for_each_enumerated(&err_set, &mut |e| {
            first = Some(e);
            Ok(false)
        })
        .unwrap();
        assert!(!completed);
        assert_eq!(first, Some(Value::Set(Vec::new().into())));
        assert!(load_and_eval(spec, "FullEnumErr").is_err());
        assert!(load_and_eval(spec, "NonBoolErr").is_err());
        assert!(load_and_eval(spec, "ResidualOrderErr").is_err());
        assert!(load_and_eval(spec, "IncomparableErr").is_err());
        let safe = load_and_eval(spec, "ShortCircuitSafe").unwrap();
        assert_eq!(safe.len(), 2);
        let empty = load_and_eval(spec, "EmptyPrefixShortCircuit").unwrap();
        assert!(empty.is_empty());
        let let_e = load_and_eval(spec, "LetDependingOnE").unwrap();
        assert_eq!(let_e.len(), 3);
    }

    #[test]
    fn additional_shapes_union_tuple_disjoint_and_effects() {
        let spec = r#"---- MODULE Test ----
EXTENDS Integers, FiniteSets, TLC
\* Tuple-destructured element filter.
Pairs == {E \in SUBSET ((1..3) \X (1..3)) : \A <<a, b>> \in E : a < b}
PairsRef == {E \in SUBSET ((1..3) \X (1..3)) : (TRUE \/ E = {}) /\ (\A <<a, b>> \in E : a < b)}
\* Left-hand reducible intersection including a large interval and an incomparable error.
CapLeft == {E \in SUBSET (1..6) : {1, 3, 5} \cap E = {} /\ Cardinality(E) /= 0}
CapLeftRef == {E \in SUBSET (1..6) : (TRUE \/ E = {}) /\ ({1, 3, 5} \cap E = {}) /\ Cardinality(E) /= 0}
CapBigInterval == {E \in SUBSET (1..4) : (2..2000000) \cap E = {}}
CapIncomparableErr == {E \in SUBSET {1, 2} : {"a"} \cap E = {}}
\* UNION of powersets filtered by an element constraint.
UnionSubsets == {E \in UNION {SUBSET {1, 2, 3}, SUBSET {2, 3, 4}} : \A e \in E : e % 2 = 0}
UnionSubsetsRef == {E \in UNION {SUBSET {1, 2, 3}, SUBSET {2, 3, 4}} : (TRUE \/ E = {}) /\ (\A e \in E : e % 2 = 0)}
\* Impossible negative cardinality yields empty set immediately.
NegCard == {E \in SUBSET (1..40) : Cardinality(E) = -1}
\* Effectful element predicate must NOT be pre-probed or skip effects.
EffCounter ==
    /\ TLCSet(9, 0)
    /\ Cardinality({E \in SUBSET {1, 2} : \A e \in E : TLCSet(9, TLCGet(9) + 1) /\ e = 1}) = 2
    /\ TLCGet(9) = 4
====
"#;
        assert_eq!(load_and_eval(spec, "Pairs").unwrap(), load_and_eval(spec, "PairsRef").unwrap());
        assert_eq!(load_and_eval(spec, "CapLeft").unwrap(), load_and_eval(spec, "CapLeftRef").unwrap());
        assert_eq!(load_and_eval(spec, "CapBigInterval").unwrap().len(), 2);
        assert!(load_and_eval(spec, "CapIncomparableErr").is_err());
        assert_eq!(load_and_eval(spec, "UnionSubsets").unwrap(), load_and_eval(spec, "UnionSubsetsRef").unwrap());
        assert!(load_and_eval(spec, "NegCard").unwrap().is_empty());
        assert_eq!(eval_value(spec, "EffCounter").unwrap(), Value::Bool(true));
    }

    #[test]
    fn empty_guard_spellings_prune_large_powersets_and_respect_purity_and_overrides() {
        let spec = r#"---- MODULE Test ----
EXTENDS Integers, FiniteSets, TLC
EmptyDef == 1..0
NegNeq == {E \in SUBSET (1..27) : ~(E # {})}
NegNeqRev == {E \in SUBSET (1..27) : ~({} # E)}
EqEmptyInterval == {E \in SUBSET (1..27) : E = 1..0}
EqEmptyIntervalRev == {E \in SUBSET (1..27) : 1..0 = E}
EqEmptyDef == {E \in SUBSET (1..27) : E = EmptyDef}
NegNeqEmptyInterval == {E \in SUBSET (1..27) : ~(E # 1..0)}
NegSubsetEmpty == {E \in SUBSET {1, 2} : ~(E \subseteq 1..0)}
NegSubsetEmptyRef == {E \in SUBSET {1, 2} : (TRUE \/ E = {}) /\ ~(E \subseteq 1..0)}
\* Effectful RHS must NOT be pruned (must run TLCSet on every subset).
EffEmpty ==
    /\ TLCSet(9, 0)
    /\ Cardinality({E \in SUBSET {1, 2} : E = (IF TLCSet(9, TLCGet(9) + 1) THEN 1..0 ELSE {})}) = 1
    /\ TLCGet(9) = 4
\* Overridden `..` returning `{1}` (or with side effects) must remain exact.
MyDotDot(a, b) == {1}
DotDotOverride == {E \in SUBSET {1, 2} : E = (1..0)}
EffDotDot(a, b) == IF TLCSet(9, TLCGet(9) + 1) THEN {} ELSE {}
EffDotDotCheck ==
    /\ TLCSet(9, 0)
    /\ Cardinality({E \in SUBSET {1, 2} : E = (1..0)}) = 1
    /\ TLCGet(9) = 4
====
"#;
        let only_empty = vec![Value::Set(Vec::new().into())];
        for name in ["NegNeq", "NegNeqRev", "EqEmptyInterval", "EqEmptyIntervalRev", "EqEmptyDef", "NegNeqEmptyInterval"] {
            assert_eq!(load_and_eval(spec, name).unwrap(), only_empty, "{name}");
        }
        assert_eq!(load_and_eval(spec, "NegSubsetEmpty").unwrap(), load_and_eval(spec, "NegSubsetEmptyRef").unwrap());
        assert_eq!(eval_value(spec, "EffEmpty").unwrap(), Value::Bool(true));
        let overridden = eval_with_config(spec, "DotDotOverride", "CONSTANT .. <- MyDotDot").unwrap();
        assert_eq!(ops::enumerate(&overridden).unwrap(), vec![Value::Set(vec![Value::Int(1)].into())]);
        assert_eq!(eval_with_config(spec, "EffDotDotCheck", "CONSTANT .. <- EffDotDot").unwrap(), Value::Bool(true));
    }
}

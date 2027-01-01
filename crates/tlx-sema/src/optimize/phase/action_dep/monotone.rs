//! Algebraic leaf-effect classification (`NatDelta`, `NatMonotone`, `SetUnion`,
//! `FuncDomGrow`) shared across `action_dep` consumers (`CODE-08`).

use std::collections::{BTreeMap, BTreeSet};

use crate::builtins::Builtin as B;
use crate::hir::*;

use super::super::domain::{Atom, Domain, Locals};
use super::super::{
    eval_const_atom, eval_const_exact_set, expr_structurally_eq, mentions_prime_or_unchanged, peel_projection_spine, unwrap_tlc_eval,
    variable, EvalCtx, ProjStep, ProjectionPolicy,
};
use super::effects::SlotEffect;
use super::slots::{SlotLayout, SlotRef};

/// An active unprimed branch/conditional guard fact available while classifying
/// an assignment RHS.
#[derive(Clone, Copy)]
pub(super) enum GuardFact<'a> {
    /// Expression evaluated to `TRUE` on the current branch.
    Pos(&'a Expr),
    /// Expression evaluated to `FALSE` on the current branch (e.g. `ELSE` arm).
    Neg(&'a Expr),
}

/// Target leaf identity for algebraic RHS classification: either a resolved
/// static [`SlotRef`] or a dynamic `EXCEPT` projection `(var, path)`.
#[derive(Clone, Copy)]
pub(super) enum LeafTarget<'a> {
    Static { slot: SlotRef, allow_at: bool, whole_var: Option<VarId> },
    Dynamic { var: VarId, path: &'a [ExceptKey], is_set: bool },
}

impl LeafTarget<'_> {
    fn is_nat_eligible(&self) -> bool {
        match *self {
            Self::Static { slot: SlotRef::Nat(_) | SlotRef::Data(_), .. } => true,
            Self::Dynamic { is_set, .. } => !is_set,
            _ => false,
        }
    }

    fn is_set_eligible(&self) -> bool {
        match *self {
            Self::Static { slot: SlotRef::Set(_), .. } => true,
            Self::Dynamic { is_set, .. } => is_set,
            _ => false,
        }
    }
}

pub(super) fn expr_matches_target(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    target: LeafTarget<'_>,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> bool {
    let expr = unwrap_tlc_eval(expr);
    match target {
        LeafTarget::Static { slot, allow_at, .. } => {
            if allow_at && matches!(&*expr.kind, ExprKind::At) {
                return true;
            }
            layout.resolve_leaf_slot(ctx, expr, aliases) == Some(slot)
        }
        LeafTarget::Dynamic { var, path, .. } => {
            if matches!(&*expr.kind, ExprKind::At) {
                return true;
            }
            let Some(proj) = peel_projection_spine(expr, ProjectionPolicy::TLCEVAL_UNPRIMED) else {
                return false;
            };
            if proj.root != var || proj.steps.len() != path.len() {
                return false;
            }
            proj.steps.iter().zip(path).all(|(step, key)| match (step, key) {
                (ProjStep::Field(f1), ExceptKey::Field(f2)) => *f1 == f2,
                (ProjStep::Index(a1), ExceptKey::Index(a2)) => {
                    a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| expr_structurally_eq(x, y))
                }
                _ => false,
            })
        }
    }
}

/// Classify a single leaf RHS expression into the [`SlotEffect`] semilattice.
#[allow(clippy::too_many_arguments)]
pub(super) fn classify_leaf_rhs<'a>(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    target: LeafTarget<'a>,
    rhs: &'a Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &[GuardFact<'a>],
    depth: usize,
) -> SlotEffect {
    if depth >= 16 || mentions_prime_or_unchanged(rhs) {
        return SlotEffect::OpaqueWrite;
    }
    let rhs = unwrap_tlc_eval(rhs);
    if expr_matches_target(ctx, layout, target, rhs, aliases) {
        return SlotEffect::Unchanged;
    }
    if let ExprKind::If { cond, then, els } = &*rhs.kind {
        let mut then_guards = guards.to_vec();
        push_guard_fact(&mut then_guards, GuardFact::Pos(cond));
        let e1 = classify_leaf_rhs(ctx, layout, target, then, aliases, &then_guards, depth + 1);
        let mut els_guards = guards.to_vec();
        push_guard_fact(&mut els_guards, GuardFact::Neg(cond));
        let e2 = classify_leaf_rhs(ctx, layout, target, els, aliases, &els_guards, depth + 1);
        return e1.join(&e2);
    }
    if target.is_nat_eligible() {
        if let Some(delta) = match_nat_delta(ctx, layout, target, rhs, aliases) {
            return SlotEffect::NatDelta { min_delta: delta, max_delta: delta };
        }
        if match_nat_monotone(ctx, layout, target, rhs, aliases, guards) {
            return SlotEffect::NatMonotone;
        }
    }
    if target.is_set_eligible() {
        if let Some(tags) = match_set_union(ctx, layout, target, rhs, aliases) {
            return SlotEffect::SetUnion { added_record_type_tags: tags };
        }
    }
    if let LeafTarget::Static { slot: SlotRef::Data(_), whole_var: Some(v), .. } = target {
        if match_func_dom_grow(ctx, layout, v, rhs, aliases) {
            return SlotEffect::FuncDomGrow { may_grow: true };
        }
    }
    SlotEffect::Assign
}

fn push_guard_fact<'a>(out: &mut Vec<GuardFact<'a>>, fact: GuardFact<'a>) {
    match fact {
        GuardFact::Pos(e) => {
            let e = unwrap_tlc_eval(e);
            if let ExprKind::And(es) = &*e.kind {
                for x in es {
                    push_guard_fact(out, GuardFact::Pos(x));
                }
            } else if !mentions_prime_or_unchanged(e) {
                out.push(GuardFact::Pos(e));
            }
        }
        GuardFact::Neg(e) => {
            let e = unwrap_tlc_eval(e);
            if !mentions_prime_or_unchanged(e) {
                out.push(GuardFact::Neg(e));
            }
        }
    }
}

/// Flatten unprimed conjuncts of a branch into [`GuardFact::Pos`] entries.
pub(super) fn collect_branch_guards<'a>(terms: &'a [Expr]) -> Vec<GuardFact<'a>> {
    let mut out = Vec::new();
    for t in terms {
        push_guard_fact(&mut out, GuardFact::Pos(t));
    }
    out
}

fn match_nat_delta(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    target: LeafTarget<'_>,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<i32> {
    let ExprKind::Builtin { op: op @ (B::Plus | B::Minus), args } = &*rhs.kind else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    if expr_matches_target(ctx, layout, target, &args[0], aliases) {
        let Atom::Num(d) = eval_const_atom(ctx, &args[1], aliases)? else { return None };
        let signed = if *op == B::Plus { d } else { d.checked_neg()? };
        return i32::try_from(signed).ok();
    }
    if *op == B::Plus && expr_matches_target(ctx, layout, target, &args[1], aliases) {
        let Atom::Num(d) = eval_const_atom(ctx, &args[0], aliases)? else { return None };
        return i32::try_from(d).ok();
    }
    None
}

/// Matches monotone integer updates `slot' >= slot` without a fixed upper delta:
/// - `slot + e` or `e + slot` where `e` is proved non-negative integer, or
/// - `base` or `base + c` (`c >= 0`) where an active guard proves `base >= slot`
///   or `base > slot`.
fn match_nat_monotone(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    target: LeafTarget<'_>,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &[GuardFact<'_>],
) -> bool {
    if let ExprKind::Builtin { op: B::Plus, args } = &*rhs.kind {
        if args.len() == 2 {
            if expr_matches_target(ctx, layout, target, &args[0], aliases) && is_proved_nonneg_int_expr(ctx, layout, &args[1], aliases, 0) {
                return true;
            }
            if expr_matches_target(ctx, layout, target, &args[1], aliases) && is_proved_nonneg_int_expr(ctx, layout, &args[0], aliases, 0) {
                return true;
            }
        }
    }
    let base = peel_nonneg_const_offset(ctx, rhs, aliases);
    guards_prove_expr_ge_target(ctx, layout, target, base, aliases, guards)
}

/// Peel `base + c` or `c + base` with constant `c >= 0` to `base` (else `rhs`).
fn peel_nonneg_const_offset<'a>(ctx: EvalCtx<'_>, rhs: &'a Expr, aliases: &BTreeMap<LocalId, Atom>) -> &'a Expr {
    let rhs = unwrap_tlc_eval(rhs);
    if let ExprKind::Builtin { op: B::Plus, args } = &*rhs.kind {
        if args.len() == 2 {
            if matches!(eval_const_atom(ctx, &args[1], aliases), Some(Atom::Num(c)) if c >= 0) {
                return unwrap_tlc_eval(&args[0]);
            }
            if matches!(eval_const_atom(ctx, &args[0], aliases), Some(Atom::Num(c)) if c >= 0) {
                return unwrap_tlc_eval(&args[1]);
            }
        }
    }
    rhs
}

fn is_proved_nonneg_int_expr(ctx: EvalCtx<'_>, layout: &SlotLayout, e: &Expr, aliases: &BTreeMap<LocalId, Atom>, depth: usize) -> bool {
    if depth >= 16 {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    if matches!(eval_const_atom(ctx, e, aliases), Some(Atom::Num(n)) if n >= 0) {
        return true;
    }
    if matches!(layout.resolve_leaf_slot(ctx, e, aliases), Some(SlotRef::Nat(_))) {
        return true;
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::Cardinality | B::Len | B::BagCardinality, args } if args.len() == 1 => true,
        ExprKind::Builtin { op: B::Plus, args } if args.len() == 2 => {
            is_proved_nonneg_int_expr(ctx, layout, &args[0], aliases, depth + 1)
                && is_proved_nonneg_int_expr(ctx, layout, &args[1], aliases, depth + 1)
        }
        ExprKind::If { then, els, .. } => {
            is_proved_nonneg_int_expr(ctx, layout, then, aliases, depth + 1)
                && is_proved_nonneg_int_expr(ctx, layout, els, aliases, depth + 1)
        }
        _ => ctx.domains.value(e, &Locals::new()).is_nonneg_int(),
    }
}

fn guards_prove_expr_ge_target(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    target: LeafTarget<'_>,
    expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    guards: &[GuardFact<'_>],
) -> bool {
    let expr = unwrap_tlc_eval(expr);
    for &fact in guards {
        let (op, lhs, rhs) = match fact {
            GuardFact::Pos(g) => {
                let g = unwrap_tlc_eval(g);
                if let ExprKind::Builtin { op: B::Not, args } = &*g.kind {
                    if args.len() == 1 {
                        let Some(res) = extract_negated_cmp(&args[0]) else { continue };
                        res
                    } else {
                        continue;
                    }
                } else {
                    let ExprKind::Builtin { op, args } = &*g.kind else { continue };
                    if args.len() != 2 {
                        continue;
                    }
                    (*op, unwrap_tlc_eval(&args[0]), unwrap_tlc_eval(&args[1]))
                }
            }
            GuardFact::Neg(g) => {
                let Some(res) = extract_negated_cmp(g) else { continue };
                res
            }
        };
        let holds = match op {
            B::Ge | B::Gt => expr_structurally_eq(lhs, expr) && expr_matches_target(ctx, layout, target, rhs, aliases),
            B::Le | B::Lt => expr_matches_target(ctx, layout, target, lhs, aliases) && expr_structurally_eq(rhs, expr),
            _ => false,
        };
        if holds {
            return true;
        }
    }
    false
}

fn extract_negated_cmp(g: &Expr) -> Option<(B, &Expr, &Expr)> {
    let g = unwrap_tlc_eval(g);
    let ExprKind::Builtin { op, args } = &*g.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let flipped = match op {
        B::Lt => B::Ge,
        B::Le => B::Gt,
        B::Gt => B::Le,
        B::Ge => B::Lt,
        _ => return None,
    };
    Some((flipped, unwrap_tlc_eval(&args[0]), unwrap_tlc_eval(&args[1])))
}

/// Matches monotone function/bag domain-growing updates (`DOMAIN v \subseteq DOMAIN v'`):
/// - `v @@ g` or `g @@ v` (with `g` proved function-valued),
/// - `[x \in (DOMAIN v) \cup S |-> body]` or `[x \in S \cup (DOMAIN v) |-> body]`,
/// - `v (+) b` or `b (+) v` (`BagCup` with `b` proved bag-valued),
/// - `BagUnion({..., v, ...})` with all elements proved bag-valued.
fn match_func_dom_grow(ctx: EvalCtx<'_>, layout: &SlotLayout, v: VarId, rhs: &Expr, aliases: &BTreeMap<LocalId, Atom>) -> bool {
    let rhs = unwrap_tlc_eval(rhs);
    match &*rhs.kind {
        ExprKind::Builtin { op: B::AtAt, args } if args.len() == 2 => {
            (variable(&args[0], false) == Some(v) && is_proved_func_expr(ctx, &args[1], 0))
                || (variable(&args[1], false) == Some(v) && is_proved_func_expr(ctx, &args[0], 0))
        }
        ExprKind::Builtin { op: B::BagCup, args } if args.len() == 2 => {
            (variable(&args[0], false) == Some(v) && is_proved_bag_expr(&args[1], v, 0))
                || (variable(&args[1], false) == Some(v) && is_proved_bag_expr(&args[0], v, 0))
        }
        ExprKind::Builtin { op: B::BagUnion, args } if args.len() == 1 => {
            if let ExprKind::SetEnum(elems) = &*unwrap_tlc_eval(&args[0]).kind {
                elems.iter().any(|e| variable(e, false) == Some(v)) && elems.iter().all(|e| is_proved_bag_expr(e, v, 0))
            } else {
                false
            }
        }
        ExprKind::FnConstruct { bounds, .. } if bounds.len() == 1 => {
            let [b] = bounds.as_slice() else { return false };
            matches!(&b.vars, BoundVars::Many(ls) if ls.len() == 1) && is_domain_union_superset(ctx, layout, v, &b.set, aliases, 0)
        }
        _ => false,
    }
}

fn is_domain_of_var(e: &Expr, v: VarId) -> bool {
    matches!(&*unwrap_tlc_eval(e).kind, ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 && variable(&args[0], false) == Some(v))
}

fn is_domain_union_superset(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    v: VarId,
    set_expr: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    depth: usize,
) -> bool {
    if depth >= 16 {
        return false;
    }
    let e = unwrap_tlc_eval(set_expr);
    if is_domain_of_var(e, v) {
        return true;
    }
    let ExprKind::Builtin { op: B::Cup, args } = &*e.kind else { return false };
    if args.len() != 2 {
        return false;
    }
    (is_domain_union_superset(ctx, layout, v, &args[0], aliases, depth + 1) && is_proved_set_expr(ctx, layout, &args[1], aliases, 0))
        || (is_domain_union_superset(ctx, layout, v, &args[1], aliases, depth + 1) && is_proved_set_expr(ctx, layout, &args[0], aliases, 0))
}

fn is_proved_func_expr(ctx: EvalCtx<'_>, e: &Expr, depth: usize) -> bool {
    if depth >= 16 {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::FnConstruct { .. } | ExprKind::Record(_) | ExprKind::Tuple(_) => true,
        ExprKind::Except { base, .. } => is_proved_func_expr(ctx, base, depth + 1),
        ExprKind::If { then, els, .. } => is_proved_func_expr(ctx, then, depth + 1) && is_proved_func_expr(ctx, els, depth + 1),
        ExprKind::Builtin { op: B::ColonGt | B::EmptyBag | B::SetToBag | B::BagCup | B::BagUnion, .. } => true,
        ExprKind::Builtin { op: B::AtAt, args } if args.len() == 2 => {
            is_proved_func_expr(ctx, &args[0], depth + 1) && is_proved_func_expr(ctx, &args[1], depth + 1)
        }
        _ => matches!(
            ctx.domains.value(e, &Locals::new()),
            Domain::Function(_, _) | Domain::Mapping(_) | Domain::Record(_) | Domain::Records(_) | Domain::Seq(_)
        ),
    }
}

fn is_proved_bag_expr(e: &Expr, bag_var: VarId, depth: usize) -> bool {
    if depth >= 16 {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    if variable(e, false) == Some(bag_var) {
        return true;
    }
    match &*e.kind {
        ExprKind::Builtin { op: B::EmptyBag | B::SetToBag | B::BagOfAll, .. } => true,
        ExprKind::Builtin { op: B::BagCup, args } if args.len() == 2 => {
            is_proved_bag_expr(&args[0], bag_var, depth + 1) && is_proved_bag_expr(&args[1], bag_var, depth + 1)
        }
        ExprKind::Builtin { op: B::BagUnion, args } if args.len() == 1 => {
            matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::SetEnum(es) if es.iter().all(|x| is_proved_bag_expr(x, bag_var, depth + 1)))
        }
        ExprKind::If { then, els, .. } => is_proved_bag_expr(then, bag_var, depth + 1) && is_proved_bag_expr(els, bag_var, depth + 1),
        _ => false,
    }
}

fn match_set_union(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    target: LeafTarget<'_>,
    rhs: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<Option<BTreeSet<Atom>>> {
    let mut added = Vec::new();
    if !extract_set_union_added(ctx, layout, target, rhs, aliases, &mut added, 0) || added.is_empty() {
        return None;
    }
    if !added.iter().all(|e| is_proved_set_expr(ctx, layout, e, aliases, 0)) {
        return None;
    }
    let mut combined: Option<BTreeSet<Atom>> = Some(BTreeSet::new());
    for e in added {
        match (&mut combined, extract_set_record_type_tags(ctx, e, aliases, 0)) {
            (Some(acc), Some(tags)) => acc.extend(tags),
            _ => {
                combined = None;
                break;
            }
        }
    }
    Some(combined)
}

fn extract_set_union_added<'a>(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    target: LeafTarget<'_>,
    rhs: &'a Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    added: &mut Vec<&'a Expr>,
    depth: usize,
) -> bool {
    if depth >= 16 {
        return false;
    }
    let rhs = unwrap_tlc_eval(rhs);
    let ExprKind::Builtin { op: B::Cup, args } = &*rhs.kind else {
        return false;
    };
    if args.len() != 2 {
        return false;
    }
    if expr_matches_target(ctx, layout, target, &args[0], aliases) {
        added.push(&args[1]);
        return true;
    }
    if expr_matches_target(ctx, layout, target, &args[1], aliases) {
        added.push(&args[0]);
        return true;
    }
    if extract_set_union_added(ctx, layout, target, &args[0], aliases, added, depth + 1) {
        added.push(&args[1]);
        return true;
    }
    if extract_set_union_added(ctx, layout, target, &args[1], aliases, added, depth + 1) {
        added.push(&args[0]);
        return true;
    }
    false
}

/// If `rhs` is a verified set-union update `slot \cup A_1 \cup ... \cup A_m`
/// (with every `A_i` proved set-valued), return `[A_1, ..., A_m]`.
/// Shared single owner between `action_dep` and `confluence` (`CODE-08`).
pub(in crate::optimize::phase) fn extract_static_set_union_added<'a>(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    slot: SlotRef,
    allow_at: bool,
    rhs: &'a Expr,
    aliases: &BTreeMap<LocalId, Atom>,
) -> Option<Vec<&'a Expr>> {
    let target = LeafTarget::Static { slot, allow_at, whole_var: None };
    let mut added = Vec::new();
    if !extract_set_union_added(ctx, layout, target, rhs, aliases, &mut added, 0) || added.is_empty() {
        return None;
    }
    if !added.iter().all(|e| is_proved_set_expr(ctx, layout, e, aliases, 0)) {
        return None;
    }
    Some(added)
}

pub(in crate::optimize::phase) fn is_proved_set_expr(
    ctx: EvalCtx<'_>,
    layout: &SlotLayout,
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    depth: usize,
) -> bool {
    if depth >= 16 {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::SetEnum(_) | ExprKind::SetMap { .. } | ExprKind::SetFilter { .. } | ExprKind::RecordSet(_) | ExprKind::FnSet { .. } => {
            true
        }
        ExprKind::If { then, els, .. } => {
            is_proved_set_expr(ctx, layout, then, aliases, depth + 1) && is_proved_set_expr(ctx, layout, els, aliases, depth + 1)
        }
        ExprKind::Case { arms, other } => {
            !arms.is_empty()
                && arms.iter().all(|(_, body)| is_proved_set_expr(ctx, layout, body, aliases, depth + 1))
                && other.as_ref().is_none_or(|o| is_proved_set_expr(ctx, layout, o, aliases, depth + 1))
        }
        ExprKind::Builtin { op, args } => match op {
            B::Subset | B::Union | B::Domain | B::DotDot | B::Times | B::Boolean | B::Nat | B::Int => true,
            B::Cup | B::Cap | B::SetMinus if args.len() == 2 => {
                is_proved_set_expr(ctx, layout, &args[0], aliases, depth + 1)
                    && is_proved_set_expr(ctx, layout, &args[1], aliases, depth + 1)
            }
            _ => false,
        },
        _ => {
            matches!(layout.resolve_leaf_slot(ctx, e, aliases), Some(SlotRef::Set(_)))
                || eval_const_exact_set(ctx, e, aliases).is_some()
                || matches!(ctx.domains.value(e, &Locals::new()), Domain::Set(_))
        }
    }
}

fn extract_set_record_type_tags(ctx: EvalCtx<'_>, e: &Expr, aliases: &BTreeMap<LocalId, Atom>, depth: usize) -> Option<BTreeSet<Atom>> {
    if depth >= 16 {
        return None;
    }
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::SetEnum(elems) => {
            let mut out = BTreeSet::new();
            for elem in elems {
                out.extend(extract_record_elem_type_tags(ctx, elem, aliases, depth + 1)?);
            }
            Some(out)
        }
        ExprKind::SetMap { expr, bounds } => {
            let mut inner = aliases.clone();
            for b in bounds {
                for &lid in b.vars.locals() {
                    inner.remove(&lid);
                }
            }
            extract_record_elem_type_tags(ctx, expr, &inner, depth + 1)
        }
        ExprKind::SetFilter { bound, .. } => extract_set_record_type_tags(ctx, &bound.set, aliases, depth + 1),
        ExprKind::RecordSet(fields) => {
            let (_, type_set) = fields.iter().find(|(k, _)| k.as_ref() == "type")?;
            eval_const_exact_set(ctx, type_set, aliases)
        }
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            let mut a = extract_set_record_type_tags(ctx, &args[0], aliases, depth + 1)?;
            a.extend(extract_set_record_type_tags(ctx, &args[1], aliases, depth + 1)?);
            Some(a)
        }
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => extract_set_record_type_tags(ctx, &args[0], aliases, depth + 1),
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
            let a = extract_set_record_type_tags(ctx, &args[0], aliases, depth + 1);
            let b = extract_set_record_type_tags(ctx, &args[1], aliases, depth + 1);
            match (a, b) {
                (Some(sa), Some(sb)) => Some(sa.intersection(&sb).cloned().collect()),
                (Some(s), None) | (None, Some(s)) => Some(s),
                (None, None) => None,
            }
        }
        ExprKind::If { then, els, .. } => {
            let mut a = extract_set_record_type_tags(ctx, then, aliases, depth + 1)?;
            a.extend(extract_set_record_type_tags(ctx, els, aliases, depth + 1)?);
            Some(a)
        }
        ExprKind::Case { arms, other } if !arms.is_empty() => {
            let mut out = BTreeSet::new();
            for (_, body) in arms {
                out.extend(extract_set_record_type_tags(ctx, body, aliases, depth + 1)?);
            }
            if let Some(o) = other {
                out.extend(extract_set_record_type_tags(ctx, o, aliases, depth + 1)?);
            }
            Some(out)
        }
        _ => None,
    }
}

fn extract_record_elem_type_tags(ctx: EvalCtx<'_>, elem: &Expr, aliases: &BTreeMap<LocalId, Atom>, depth: usize) -> Option<BTreeSet<Atom>> {
    if depth >= 16 {
        return None;
    }
    let elem = unwrap_tlc_eval(elem);
    match &*elem.kind {
        ExprKind::Record(fields) => {
            let (_, val) = fields.iter().find(|(k, _)| k.as_ref() == "type")?;
            let atom = eval_const_atom(ctx, val, aliases)?;
            Some(BTreeSet::from([atom]))
        }
        ExprKind::If { then, els, .. } => {
            let mut a = extract_record_elem_type_tags(ctx, then, aliases, depth + 1)?;
            a.extend(extract_record_elem_type_tags(ctx, els, aliases, depth + 1)?);
            Some(a)
        }
        ExprKind::Case { arms, other } if !arms.is_empty() => {
            let mut out = BTreeSet::new();
            for (_, body) in arms {
                out.extend(extract_record_elem_type_tags(ctx, body, aliases, depth + 1)?);
            }
            if let Some(o) = other {
                out.extend(extract_record_elem_type_tags(ctx, o, aliases, depth + 1)?);
            }
            Some(out)
        }
        _ => None,
    }
}

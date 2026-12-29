//! Disjunctive branch splitting and the variable-binding queries computed over
//! one normalized branch.

use std::collections::BTreeMap;

use crate::builtins::Builtin as B;
use crate::hir::{Bound, ExceptKey, Expr, ExprKind, LocalId, QuantKind, VarId};
use crate::visit;

use super::domain::Atom;
use super::{collect_unchanged_vars, mentions_prime_or_unchanged};

const MAX_ALIASED_BRANCHES: usize = 64;

/// A single disjunctive action branch carrying active ground local aliases and
/// condition/bound expressions read before entering the branch.
pub(in crate::optimize::phase) struct AliasedBranch {
    pub(in crate::optimize::phase) terms: Vec<Expr>,
    pub(in crate::optimize::phase) aliases: BTreeMap<LocalId, Atom>,
    pub(in crate::optimize::phase) extra_reads: Vec<Expr>,
}

/// Split an action expression into disjunctive [`AliasedBranch`]es while
/// tracking ground local aliases (stripping shadowed existential binders) and
/// recording `IF` conditions / existential domain sets in `extra_reads`.
/// Fails closed (`None`) if nesting or branch count exceeds the bound.
pub(in crate::optimize::phase) fn split_aliased_branches(
    e: &Expr,
    aliases: &BTreeMap<LocalId, Atom>,
    depth: usize,
    out: &mut Vec<AliasedBranch>,
) -> Option<()> {
    if depth >= 64 || out.len() > MAX_ALIASED_BRANCHES {
        return None;
    }
    match &*e.kind {
        ExprKind::Or(es) => {
            for x in es {
                split_aliased_branches(x, aliases, depth + 1, out)?;
                if out.len() > MAX_ALIASED_BRANCHES {
                    return None;
                }
            }
            Some(())
        }
        ExprKind::And(es) => {
            let mut acc = vec![AliasedBranch { terms: vec![], aliases: aliases.clone(), extra_reads: vec![] }];
            for x in es {
                let mut sub = Vec::new();
                split_aliased_branches(x, aliases, depth + 1, &mut sub)?;
                if acc.len().saturating_mul(sub.len()) > MAX_ALIASED_BRANCHES {
                    return None;
                }
                let mut next_acc = Vec::with_capacity(acc.len() * sub.len());
                for a in &acc {
                    for b in &sub {
                        let mut merged =
                            AliasedBranch { terms: a.terms.clone(), aliases: a.aliases.clone(), extra_reads: a.extra_reads.clone() };
                        merged.terms.extend(b.terms.iter().cloned());
                        merged.extra_reads.extend(b.extra_reads.iter().cloned());
                        // Keep only aliases present in both (shadowed locals removed).
                        merged.aliases.retain(|k, _| b.aliases.contains_key(k));
                        next_acc.push(merged);
                    }
                }
                acc = next_acc;
            }
            out.extend(acc);
            Some(())
        }
        ExprKind::If { cond, then, els } if mentions_prime_or_unchanged(then) || mentions_prime_or_unchanged(els) => {
            let mut left = Vec::new();
            let mut right = Vec::new();
            split_aliased_branches(then, aliases, depth + 1, &mut left)?;
            split_aliased_branches(els, aliases, depth + 1, &mut right)?;
            for b in &mut left {
                b.extra_reads.push(cond.clone());
            }
            for b in &mut right {
                b.extra_reads.push(cond.clone());
            }
            if out.len() + left.len() + right.len() > MAX_ALIASED_BRANCHES {
                return None;
            }
            out.extend(left);
            out.extend(right);
            Some(())
        }
        ExprKind::Quant { kind: QuantKind::Exists, bounds, body } if mentions_prime_or_unchanged(body) => {
            let mut inner_aliases = aliases.clone();
            let mut set_exprs = Vec::new();
            for b in bounds {
                set_exprs.push(b.set.clone());
                for &lid in b.vars.locals() {
                    inner_aliases.remove(&lid);
                }
            }
            let mut sub = Vec::new();
            split_aliased_branches(body, &inner_aliases, depth + 1, &mut sub)?;
            for b in &mut sub {
                b.extra_reads.extend(set_exprs.iter().cloned());
            }
            if out.len() + sub.len() > MAX_ALIASED_BRANCHES {
                return None;
            }
            out.extend(sub);
            Some(())
        }
        _ => {
            out.push(AliasedBranch { terms: vec![e.clone()], aliases: aliases.clone(), extra_reads: vec![] });
            Some(())
        }
    }
}

#[derive(Clone)]
pub(in crate::optimize::phase) struct Branch {
    pub(in crate::optimize::phase) bounds: Vec<Bound>,
    pub(in crate::optimize::phase) terms: Vec<Expr>,
}

impl Branch {
    /// Highest `LocalId` declared in `self.bounds` or used/bound inside
    /// `self.bounds` / `self.terms`.
    pub(in crate::optimize::phase) fn max_local(&self) -> u32 {
        let mut m = 0;
        for bnd in &self.bounds {
            for id in bnd.vars.locals() {
                m = m.max(id.0);
            }
            m = m.max(super::max_local(&bnd.set));
        }
        for t in &self.terms {
            m = m.max(super::max_local(t));
        }
        m
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum ExistsHandling {
    Hoist,
    KeepAtomic,
    Reject,
}

/// Caller-supplied hooks for bounded disjunctive branch expansion.
///
/// The shared splitter owns `Or`/`And`/`Exists`/`If` distribution and depth,
/// work, branch-count, term-count, and bound-count caps; each pass supplies
/// its own existential eligibility and `CHOOSE`-ordering predicates.
pub(in crate::optimize::phase) trait BranchSplitHooks {
    fn split_if(&self) -> bool {
        false
    }
    fn max_branches(&self) -> usize {
        512
    }
    fn on_exists(&self, _bounds: &[Bound], _body: &Expr) -> ExistsHandling {
        ExistsHandling::Hoist
    }
    fn allow_empty_and_factor(&self, _prior: &Branch) -> bool {
        true
    }
    fn allow_and_join(&self, _prior: &Branch, _next: &Branch) -> bool {
        true
    }
    fn allow_if_split(&self, _cond: &Expr, _then_empty: bool, _els_empty: bool, _then_has_bounds: bool, _els_has_bounds: bool) -> bool {
        true
    }
}

struct DefaultSplitHooks {
    split_if: bool,
}

impl BranchSplitHooks for DefaultSplitHooks {
    fn split_if(&self) -> bool {
        self.split_if
    }
}

pub(in crate::optimize::phase) fn branches(e: &Expr) -> Option<Vec<Branch>> {
    branches_with_hooks(e, &DefaultSplitHooks { split_if: false })
}

pub(in crate::optimize::phase) fn branches_with_if(e: &Expr) -> Option<Vec<Branch>> {
    branches_with_hooks(e, &DefaultSplitHooks { split_if: true })
}

pub(in crate::optimize::phase) fn branches_with_hooks(e: &Expr, hooks: &impl BranchSplitHooks) -> Option<Vec<Branch>> {
    Some(split_branches_with_hooks(e, hooks)?.into_iter().map(|(b, _)| b).collect())
}

pub(in crate::optimize::phase) fn branches_positioned(e: &Expr) -> Option<Vec<(Branch, Vec<usize>)>> {
    split_branches_with_hooks(e, &DefaultSplitHooks { split_if: false })
}

pub(in crate::optimize::phase) fn branches_with_if_positioned(e: &Expr) -> Option<Vec<(Branch, Vec<usize>)>> {
    split_branches_with_hooks(e, &DefaultSplitHooks { split_if: true })
}

fn split_branches_with_hooks(e: &Expr, hooks: &impl BranchSplitHooks) -> Option<Vec<(Branch, Vec<usize>)>> {
    fn split(e: &Expr, hooks: &impl BranchSplitHooks, remaining: &mut usize, depth: usize) -> Option<Vec<(Branch, Vec<usize>)>> {
        if *remaining == 0 || depth >= 128 {
            return None;
        }
        *remaining -= 1;
        let max_branches = hooks.max_branches();
        match &*e.kind {
            ExprKind::Or(es) => {
                let mut out = Vec::new();
                for e in es {
                    out.extend(split(e, hooks, remaining, depth + 1)?);
                    if out.len() > max_branches {
                        return None;
                    }
                }
                Some(out)
            }
            ExprKind::And(es) => {
                let mut out = vec![(Branch { bounds: vec![], terms: vec![] }, vec![])];
                for e in es {
                    let alternatives = split(e, hooks, remaining, depth + 1)?;
                    if out.len().saturating_mul(alternatives.len()) > max_branches {
                        return None;
                    }
                    if alternatives.is_empty() && out.iter().any(|(a, _)| !hooks.allow_empty_and_factor(a)) {
                        return None;
                    }
                    let mut combined = Vec::new();
                    for (a, a_pos) in &out {
                        let offset = a.terms.len();
                        for (b, b_pos) in &alternatives {
                            if !hooks.allow_and_join(a, b) {
                                return None;
                            }
                            if a.terms.len() + b.terms.len() > 512 || a.bounds.len() + b.bounds.len() > 128 {
                                return None;
                            }
                            let mut branch = a.clone();
                            let mut pos = a_pos.clone();
                            branch.bounds.extend(b.bounds.iter().cloned());
                            pos.extend(b_pos.iter().map(|p| p + offset));
                            branch.terms.extend(b.terms.iter().cloned());
                            combined.push((branch, pos));
                        }
                    }
                    out = combined;
                }
                Some(out)
            }
            ExprKind::Quant { kind: QuantKind::Exists, bounds, body } => match hooks.on_exists(bounds, body) {
                ExistsHandling::Reject => None,
                ExistsHandling::KeepAtomic => Some(vec![(Branch { bounds: vec![], terms: vec![e.clone()] }, vec![])]),
                ExistsHandling::Hoist => {
                    let mut out = split(body, hooks, remaining, depth + 1)?;
                    for (b, pos) in &mut out {
                        if bounds.len() + b.bounds.len() > 128 {
                            return None;
                        }
                        let mut combined = bounds.clone();
                        combined.append(&mut b.bounds);
                        b.bounds = combined;
                        let mut combined_pos = vec![0; bounds.len()];
                        combined_pos.append(pos);
                        *pos = combined_pos;
                    }
                    Some(out)
                }
            },
            ExprKind::If { cond, then, els } if hooks.split_if() => {
                let mut left = split(then, hooks, remaining, depth + 1)?;
                let mut right = split(els, hooks, remaining, depth + 1)?;
                let left_has_bounds = left.iter().any(|(b, _)| !b.bounds.is_empty());
                let right_has_bounds = right.iter().any(|(b, _)| !b.bounds.is_empty());
                if !hooks.allow_if_split(cond, left.is_empty(), right.is_empty(), left_has_bounds, right_has_bounds) {
                    return None;
                }
                let neg = Expr::new(ExprKind::Builtin { op: B::Not, args: vec![cond.clone()] }, cond.span);
                for (b, pos) in &mut left {
                    b.terms.insert(0, cond.clone());
                    for p in pos {
                        *p += 1;
                    }
                }
                for (b, pos) in &mut right {
                    b.terms.insert(0, neg.clone());
                    for p in pos {
                        *p += 1;
                    }
                }
                left.extend(right);
                if left.len() > max_branches {
                    return None;
                }
                Some(left)
            }
            _ => Some(vec![(Branch { bounds: vec![], terms: vec![e.clone()] }, vec![])]),
        }
    }
    split(e, hooks, &mut 100_000, 0)
}

pub(in crate::optimize::phase) fn variable(e: &Expr, primed: bool) -> Option<VarId> {
    let e = if primed {
        let ExprKind::Builtin { op: B::Prime, args } = &*e.kind else { return None };
        if args.len() != 1 {
            return None;
        }
        &args[0]
    } else {
        e
    };
    if let ExprKind::Var(v) = &*e.kind {
        Some(*v)
    } else {
        None
    }
}

pub(in crate::optimize::phase) fn unchanged(e: &Expr, v: VarId) -> usize {
    match &*e.kind {
        ExprKind::Var(x) => usize::from(*x == v),
        ExprKind::Tuple(es) => es.iter().map(|e| unchanged(e, v)).sum(),
        _ => 0,
    }
}

pub(in crate::optimize::phase) fn mentions_phase_var(e: &Expr, primed: bool) -> bool {
    match &*e.kind {
        ExprKind::Var(_) => !primed,
        ExprKind::Builtin { op: B::Prime | B::Unchanged, args } => primed && args.iter().any(|a| mentions_phase_var(a, false)),
        ExprKind::Builtin { op: B::Enabled, .. } => false,
        _ => {
            let mut found = false;
            crate::visit::children(e, &mut |c| found |= mentions_phase_var(c, primed));
            found
        }
    }
}

pub(in crate::optimize::phase) fn collect_phase_vars(e: &Expr, primed: bool, out: &mut std::collections::BTreeSet<VarId>) {
    match &*e.kind {
        ExprKind::Var(v) if !primed => {
            out.insert(*v);
        }
        ExprKind::Builtin { op: B::Prime | B::Unchanged, args } if primed => {
            for a in args {
                collect_phase_vars(a, false, out);
            }
        }
        ExprKind::Builtin { op: B::Enabled, .. } => {}
        _ => crate::visit::children(e, &mut |c| collect_phase_vars(c, primed, out)),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GroundState {
    Visiting,
    Grounded(bool),
}

pub(in crate::optimize::phase) struct BranchBindings {
    primed: bool,
    single_eq: std::collections::HashMap<VarId, (usize, Expr)>,
    single_rev_eq: std::collections::HashMap<VarId, (usize, Expr)>,
    first_membership: std::collections::HashMap<VarId, usize>,
    state: std::cell::RefCell<std::collections::HashMap<VarId, GroundState>>,
}

impl BranchBindings {
    pub(in crate::optimize::phase) fn new(branch: &Branch, primed: bool) -> Self {
        let mut eq_counts: std::collections::HashMap<VarId, usize> = std::collections::HashMap::new();
        let mut rev_counts: std::collections::HashMap<VarId, usize> = std::collections::HashMap::new();
        let mut single_eq = std::collections::HashMap::new();
        let mut single_rev_eq = std::collections::HashMap::new();
        let mut first_membership = std::collections::HashMap::new();
        let mut unch = Vec::new();
        for (idx, e) in branch.terms.iter().enumerate() {
            match &*e.kind {
                ExprKind::Builtin { op: B::In | B::SubsetEq, args } if args.len() == 2 => {
                    if let Some(v) = variable(&args[0], primed) {
                        first_membership.entry(v).or_insert(idx);
                    }
                }
                ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                    let lhs_v = variable(&args[0], primed);
                    let rhs_v = variable(&args[1], primed);
                    if let Some(v) = lhs_v {
                        let c = eq_counts.entry(v).or_insert(0);
                        *c += 1;
                        if *c == 1 {
                            single_eq.insert(v, (idx, args[1].clone()));
                        } else {
                            single_eq.remove(&v);
                        }
                    }
                    if let Some(v) = rhs_v {
                        if lhs_v != Some(v) {
                            let rc = rev_counts.entry(v).or_insert(0);
                            *rc += 1;
                            if *rc == 1 {
                                single_rev_eq.insert(v, (idx, args[0].clone()));
                            } else {
                                single_rev_eq.remove(&v);
                            }
                        }
                    }
                }
                ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                    unch.clear();
                    collect_unchanged_vars(&args[0], &mut unch);
                    for &v in &unch {
                        let c = eq_counts.entry(v).or_insert(0);
                        *c += 1;
                        if *c == 1 {
                            single_eq.insert(v, (idx, Expr::new(ExprKind::Var(v), e.span)));
                        } else {
                            single_eq.remove(&v);
                        }
                    }
                }
                _ => {}
            }
        }
        Self { primed, single_eq, single_rev_eq, first_membership, state: std::cell::RefCell::new(std::collections::HashMap::new()) }
    }

    fn has_earlier_membership(&self, v: VarId, limit_idx: usize) -> bool {
        self.first_membership.get(&v).is_some_and(|&first| first < limit_idx)
    }

    fn var_is_grounded(&self, u: VarId, state: &mut std::collections::HashMap<VarId, GroundState>) -> bool {
        match state.get(&u).copied() {
            Some(GroundState::Grounded(ok)) => return ok,
            Some(GroundState::Visiting) => return false,
            None => {}
        }
        state.insert(u, GroundState::Visiting);
        let ok = match self.single_eq.get(&u) {
            Some((_, u_rhs)) if !mentions_phase_var(u_rhs, self.primed) => true,
            Some((idx, u_rhs)) if !self.has_earlier_membership(u, *idx) => {
                let mut deps = std::collections::BTreeSet::new();
                collect_phase_vars(u_rhs, self.primed, &mut deps);
                deps.into_iter().all(|w| self.var_is_grounded(w, state))
            }
            _ => self.first_membership.contains_key(&u),
        };
        state.insert(u, GroundState::Grounded(ok));
        ok
    }

    pub(in crate::optimize::phase) fn get_with_index(&self, v: VarId) -> Option<(usize, Expr)> {
        let (idx, rhs) = self.single_eq.get(&v)?;
        if mentions_phase_var(rhs, self.primed)
            && (self.has_earlier_membership(v, *idx) || !self.var_is_grounded(v, &mut self.state.borrow_mut()))
        {
            return None;
        }
        Some((*idx, rhs.clone()))
    }

    pub(in crate::optimize::phase) fn get(&self, v: VarId) -> Option<Expr> {
        self.get_with_index(v).map(|(_, rhs)| rhs)
    }

    pub(in crate::optimize::phase) fn get_or_reversed(&self, v: VarId) -> Option<Expr> {
        self.get(v).or_else(|| {
            let (idx, lhs) = self.single_rev_eq.get(&v)?;
            if mentions_phase_var(lhs, self.primed) || self.has_earlier_membership(v, *idx) {
                return None;
            }
            Some(lhs.clone())
        })
    }
}

pub(in crate::optimize::phase) fn binding(branch: &Branch, v: VarId, primed: bool) -> Option<Expr> {
    BranchBindings::new(branch, primed).get(v)
}

pub(in crate::optimize::phase) fn binding_with_index(branch: &Branch, v: VarId, primed: bool) -> Option<(usize, Expr)> {
    BranchBindings::new(branch, primed).get_with_index(v)
}

/// Whether `e` is a modal, temporal, `LET`, or `InstVar` expression across
/// which state-level subexpressions must not be rewritten or hoisted.
pub(in crate::optimize::phase) fn is_state_modal_barrier(e: &Expr) -> bool {
    matches!(
        &*e.kind,
        ExprKind::TemporalQuant { .. }
            | ExprKind::Let { .. }
            | ExprKind::InstVar { .. }
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
            | ExprKind::Builtin {
                op: B::Prime | B::Enabled | B::Unchanged | B::Always | B::Eventually | B::LeadsTo | B::Compose | B::WhilePlus,
                ..
            }
    )
}

fn is_hoist_scope_barrier(e: &Expr) -> bool {
    is_state_modal_barrier(e)
        || matches!(
            &*e.kind,
            ExprKind::Quant { .. }
                | ExprKind::QuantUnbounded { .. }
                | ExprKind::Choose { .. }
                | ExprKind::FnConstruct { .. }
                | ExprKind::SetFilter { .. }
                | ExprKind::SetMap { .. }
                | ExprKind::Lambda { .. }
                | ExprKind::Apply { .. }
                | ExprKind::Builtin { op: B::Equiv, .. }
        )
}

/// Whether `e` introduces a binding scope, modal/temporal boundary, or
/// short-circuiting / conditional control-flow barrier (`And`, `Or`, `If`,
/// `Case`, `Implies`, `Equiv`, `Apply`, binders, modal/temporal ops) across
/// which a potentially partial or state-dependent subexpression must not be
/// hoisted unconditionally.
///
/// Callers hoisting out of `ExprKind::Except` must additionally handle
/// conditional multi-step paths and RHS updates explicitly or treat `Except`
/// as a barrier.
pub(in crate::optimize::phase) fn is_short_circuit_hoist_barrier(e: &Expr) -> bool {
    is_hoist_scope_barrier(e)
        || matches!(
            &*e.kind,
            ExprKind::And(_) | ExprKind::Or(_) | ExprKind::If { .. } | ExprKind::Case { .. } | ExprKind::Builtin { op: B::Implies, .. }
        )
}

/// Map direct children of `e` for short-circuit-aware hoisting, passing
/// `guarded = true` into conditionally evaluated arms (`If` branches, tail arms
/// of `And`/`Or`, `Implies` RHS, `Case` tail guards/bodies, and `Except`
/// indices/RHS) and returning `None` on scope/modal barriers.
pub(in crate::optimize::phase) fn map_hoist_children_guarded(
    e: &Expr,
    guarded: bool,
    mut f: impl FnMut(&Expr, bool) -> Option<Expr>,
) -> Option<Expr> {
    if is_hoist_scope_barrier(e) {
        return None;
    }
    match &*e.kind {
        ExprKind::If { cond, then, els } => {
            Some(Expr::new(ExprKind::If { cond: f(cond, guarded)?, then: f(then, true)?, els: f(els, true)? }, e.span))
        }
        ExprKind::And(es) | ExprKind::Or(es) => {
            let masked = es.iter().enumerate().map(|(i, a)| f(a, guarded || i > 0)).collect::<Option<Vec<_>>>()?;
            Some(Expr::new(if matches!(&*e.kind, ExprKind::And(_)) { ExprKind::And(masked) } else { ExprKind::Or(masked) }, e.span))
        }
        ExprKind::Builtin { op: B::Implies, args } => {
            let [p, q] = args.as_slice() else { return None };
            Some(Expr::new(ExprKind::Builtin { op: B::Implies, args: vec![f(p, guarded)?, f(q, true)?] }, e.span))
        }
        ExprKind::Case { arms, other } => {
            let arms = arms.iter().enumerate().map(|(i, (g, b))| Some((f(g, guarded || i > 0)?, f(b, true)?))).collect::<Option<_>>()?;
            let other = match other {
                Some(o) => Some(f(o, true)?),
                None => None,
            };
            Some(Expr::new(ExprKind::Case { arms, other }, e.span))
        }
        ExprKind::Except { base, updates } => {
            let base = f(base, guarded)?;
            let updates = updates
                .iter()
                .map(|(path, rhs)| {
                    let path = path
                        .iter()
                        .map(|k| match k {
                            ExceptKey::Field(fld) => Some(ExceptKey::Field(fld.clone())),
                            ExceptKey::Index(ixs) => Some(ExceptKey::Index(ixs.iter().map(|ix| f(ix, true)).collect::<Option<_>>()?)),
                        })
                        .collect::<Option<_>>()?;
                    Some((path, f(rhs, true)?))
                })
                .collect::<Option<_>>()?;
            Some(Expr::new(ExprKind::Except { base, updates }, e.span))
        }
        _ => {
            let mut result = e.clone();
            let mut valid = true;
            visit::children_mut(&mut result, &mut |child| match f(child, guarded) {
                Some(masked) => *child = masked,
                None => valid = false,
            });
            valid.then_some(result)
        }
    }
}

/// Replaceable position inside `ExprKind::Except { base, updates }` for
/// short-circuit-safe hoisting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum ExceptPos {
    Base,
    FirstIndex { update: usize, arg: usize },
    Rhs(usize),
}

impl ExceptPos {
    /// Rebuild `except_expr` (`ExprKind::Except`) with `self` replaced by `value`.
    pub(in crate::optimize::phase) fn replace(self, except_expr: &Expr, value: Expr) -> Expr {
        let ExprKind::Except { base, updates } = &*except_expr.kind else {
            unreachable!("ExceptPos::replace requires ExprKind::Except");
        };
        let (base, updates) = match self {
            Self::Base => (value, updates.clone()),
            Self::FirstIndex { update, arg } => {
                let mut next = updates.clone();
                if let Some(ExceptKey::Index(ixs)) = next[update].0.first_mut() {
                    ixs[arg] = value;
                }
                (base.clone(), next)
            }
            Self::Rhs(update) => {
                let mut next = updates.clone();
                next[update].1 = value;
                (base.clone(), next)
            }
        };
        Expr::new(ExprKind::Except { base, updates }, except_expr.span)
    }
}

/// Ordered candidate child of `ExprKind::Except { base, updates }` classified by
/// whether evaluation is unconditional or guarded by preceding key membership.
pub(in crate::optimize::phase) enum ExceptChild<'a> {
    /// Always evaluated (`base` or first path step's index arg).
    Unconditional { pos: ExceptPos, expr: &'a Expr },
    /// Evaluated only when preceding path steps are in `DOMAIN base`.
    GuardedIndex(&'a Expr),
    /// Update RHS; unconditional only if the caller proves `path` is in-domain.
    Rhs { pos: ExceptPos, path: &'a [ExceptKey], expr: &'a Expr },
}

/// Walk `ExprKind::Except { base, updates }` children in evaluation order
/// (`base`, then each update's first-step indices, deeper guarded indices, and
/// `rhs`), stopping early on `ControlFlow::Break`.
pub(in crate::optimize::phase) fn visit_except_hoist_children<'a, T>(
    base: &'a Expr,
    updates: &'a [(Vec<ExceptKey>, Expr)],
    mut f: impl FnMut(ExceptChild<'a>) -> std::ops::ControlFlow<T>,
) -> Option<T> {
    use std::ops::ControlFlow;
    if let ControlFlow::Break(v) = f(ExceptChild::Unconditional { pos: ExceptPos::Base, expr: base }) {
        return Some(v);
    }
    for (update, (path, rhs)) in updates.iter().enumerate() {
        if let Some(ExceptKey::Index(ixs)) = path.first() {
            for (arg, expr) in ixs.iter().enumerate() {
                if let ControlFlow::Break(v) = f(ExceptChild::Unconditional { pos: ExceptPos::FirstIndex { update, arg }, expr }) {
                    return Some(v);
                }
            }
        }
        for key in path.iter().skip(1) {
            if let ExceptKey::Index(ixs) = key {
                for expr in ixs {
                    if let ControlFlow::Break(v) = f(ExceptChild::GuardedIndex(expr)) {
                        return Some(v);
                    }
                }
            }
        }
        if let ControlFlow::Break(v) = f(ExceptChild::Rhs { pos: ExceptPos::Rhs(update), path, expr: rhs }) {
            return Some(v);
        }
    }
    None
}

/// Policy for reversed equalities (`lhs = v` or `lhs = v'`) during
/// [`scan_unique_branch_binding`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum ReversedEqPolicy {
    /// Reject any reversed equality targeting `v`.
    Reject,
    /// Accept `lhs = v` / `lhs = v'` as an assignment when `lhs` is not itself a
    /// variable of the target phase (`DerivedState`).
    AcceptNonVarLhs,
    /// Ignore a trailing `u' = v'` (`u != v`) after `v'` is already uniquely
    /// bound, for intra-step primed-scratch bindings (`Erasure`).
    IgnoreAfterBoundOtherPrimed,
}

/// Deterministic unique binding discovered by [`scan_unique_branch_binding`].
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum UniqueBranchBinding {
    Assign { term_idx: usize, rhs: Expr },
    Unchanged { ordinary: bool },
}

/// Scan `branch` for the unique deterministic binding (`v = rhs`, `v' = rhs`,
/// or `UNCHANGED`) to `v`, rejecting membership constraints (`v \in S`,
/// `v \subseteq S`) and duplicate/missing bindings.
pub(in crate::optimize::phase) fn scan_unique_branch_binding(
    branch: &Branch,
    v: VarId,
    primed: bool,
    reversed_eq: ReversedEqPolicy,
) -> Option<UniqueBranchBinding> {
    let mut count = 0usize;
    let mut found = None;
    for (idx, term) in branch.terms.iter().enumerate() {
        match &*term.kind {
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                if variable(&args[0], primed) == Some(v) {
                    count += 1;
                    found = Some(UniqueBranchBinding::Assign { term_idx: idx, rhs: args[1].clone() });
                } else if variable(&args[1], primed) == Some(v) {
                    match reversed_eq {
                        ReversedEqPolicy::Reject => return None,
                        ReversedEqPolicy::AcceptNonVarLhs => {
                            if variable(&args[0], primed).is_none() {
                                count += 1;
                                found = Some(UniqueBranchBinding::Assign { term_idx: idx, rhs: args[0].clone() });
                            } else {
                                return None;
                            }
                        }
                        ReversedEqPolicy::IgnoreAfterBoundOtherPrimed => {
                            if !(primed && count == 1 && variable(&args[0], true).is_some_and(|u| u != v)) {
                                return None;
                            }
                        }
                    }
                }
            }
            ExprKind::Builtin { op: B::In | B::SubsetEq, args } if args.len() == 2 => {
                if variable(&args[0], primed) == Some(v) {
                    return None;
                }
            }
            ExprKind::Builtin { op: B::Unchanged, args } if primed && args.len() == 1 => {
                let n = unchanged(&args[0], v);
                if n > 0 {
                    count += n;
                    found = Some(UniqueBranchBinding::Unchanged { ordinary: super::ordinary_unchanged(&args[0]) });
                }
            }
            _ => {}
        }
    }
    if count != 1 {
        return None;
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::Span;

    #[test]
    fn except_hoist_traversal_orders_and_rebuilds_positions() {
        let e = |kind| Expr::new(kind, Span::default());
        let num = |n| e(ExprKind::Num(n));
        let ex = e(ExprKind::Except {
            base: e(ExprKind::Var(VarId(0))),
            updates: vec![(vec![ExceptKey::Index(vec![num(1), num(2)]), ExceptKey::Index(vec![num(3)])], num(4))],
        });
        let ExprKind::Except { base, updates } = &*ex.kind else { unreachable!() };
        let mut seen = Vec::new();
        visit_except_hoist_children::<()>(base, updates, |c| {
            match c {
                ExceptChild::Unconditional { pos, .. } => seen.push(format!("{pos:?}")),
                ExceptChild::GuardedIndex(_) => seen.push("GuardedIndex".into()),
                ExceptChild::Rhs { pos, .. } => seen.push(format!("Rhs({pos:?})")),
            }
            std::ops::ControlFlow::Continue(())
        });
        assert_eq!(seen, ["Base", "FirstIndex { update: 0, arg: 0 }", "FirstIndex { update: 0, arg: 1 }", "GuardedIndex", "Rhs(Rhs(0))"]);
        let b_rep = ExceptPos::Base.replace(&ex, num(9));
        let i_rep = ExceptPos::FirstIndex { update: 0, arg: 1 }.replace(&ex, num(8));
        let r_rep = ExceptPos::Rhs(0).replace(&ex, num(7));
        assert!(matches!(&*b_rep.kind, ExprKind::Except { base, .. } if matches!(&*base.kind, ExprKind::Num(9))));
        assert!(matches!(
            &*i_rep.kind,
            ExprKind::Except { updates, .. } if matches!(&updates[0].0[0], ExceptKey::Index(ixs) if matches!(&*ixs[1].kind, ExprKind::Num(8)))
        ));
        assert!(matches!(&*r_rep.kind, ExprKind::Except { updates, .. } if matches!(&*updates[0].1.kind, ExprKind::Num(7))));
    }
}

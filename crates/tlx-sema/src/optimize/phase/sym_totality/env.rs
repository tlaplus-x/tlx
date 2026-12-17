//! Path-sensitive local/variable shape environment for `TotalityChecker`.

use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

use super::narrow::{discharge_origin_by_elem, discharge_origin_by_set, expr_mentions_free_at, DomOrigin, SeqAffineBound};
use super::shape::*;
use super::{PlaceKey, Shape};
use crate::hir::*;

/// Admissibility guard for recursive call arguments inside a `LetRec` body.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase::sym_totality) enum RecArgGuard {
    /// Any argument within `Shape` is admissible (when termination is proved
    /// separately via an acyclic write-once map).
    Shape(Shape),
    /// Only concrete integer values already proved terminating are admissible
    /// (prevents interval convex-hull unsoundness across unsolved gaps).
    ExactInts(BTreeSet<i32>),
    /// Only concrete unmoved string values already proved terminating are admissible.
    ExactStrs(BTreeSet<Arc<str>>),
}

impl RecArgGuard {
    pub(in crate::optimize::phase::sym_totality) fn admits(&self, arg_sh: &Shape) -> bool {
        match self {
            RecArgGuard::Shape(x_shape) => shape_leq(arg_sh, x_shape),
            RecArgGuard::ExactInts(solved) => match arg_sh {
                Shape::Int(Some((lo, hi))) if lo <= hi && (i64::from(*hi) - i64::from(*lo)) <= solved.len() as i64 => {
                    (*lo..=*hi).all(|v| solved.contains(&v))
                }
                _ => false,
            },
            RecArgGuard::ExactStrs(solved) => match arg_sh {
                Shape::Str { groups: 0, unmoved: Some(ss) } if !ss.is_empty() => ss.iter().all(|s| solved.contains(s)),
                _ => false,
            },
        }
    }
}

#[derive(Clone, Default)]
pub(crate) struct CheckEnv {
    pub(super) locals: HashMap<LocalId, Shape>,
    /// Unified domain membership facts `l \in DOMAIN f \cup residuals` refined by
    /// set subtraction and `l # x` / `l \notin S` guards.
    pub(super) local_dom: HashMap<LocalId, Vec<DomOrigin>>,
    /// Unified affine sequence-index bounds `l + upper_margin <= Len(seq)` (with
    /// optional constant lower bound `l >= min_val`).
    pub(super) seq_bounds: HashMap<LocalId, Vec<SeqAffineBound>>,
    /// Proven `key \in DOMAIN f` facts for arbitrary expressions (not just `Local`).
    pub(super) proven_in_dom: Vec<(Expr, Expr, bool)>,
    /// Sets statically proven non-empty along the current path (`S # {}`, `e \in S`, `Cardinality(S) > 0`).
    pub(super) nonempty_sets: Vec<(Expr, bool)>,
    /// Proven membership facts `(elem, set, in_prime)` along the current path.
    pub(super) proven_members: Vec<(Expr, Expr, bool)>,
    /// Positive path facts (existential witnesses, cardinality bounds) recorded for `CHOOSE` totality.
    pub(super) positive_facts: Vec<(Expr, bool)>,
    /// Conditional primed-variable shapes from earlier `IF cond THEN v' = e1 ELSE v' = e2`
    /// conjuncts: `(cond, var, shape_when_true, shape_when_false)`.
    pub(super) cond_prime_shapes: Vec<(Expr, VarId, Shape, Shape)>,
    /// Expression-level narrowed shapes (e.g., `TaskParent[t] # 0` on constant tuples).
    pub(super) expr_overrides: Vec<(Expr, bool, Shape)>,
    /// True when path facts along the current branch are provably contradictory.
    pub(super) unreachable: bool,
    pub(super) var_overrides: HashMap<(VarId, bool), Shape>,
    pub(super) fn_app_overrides: HashMap<(VarId, bool, Vec<PlaceKey>), Shape>,
    pub(super) at_shape: Option<Shape>,
    /// True inside an `EXCEPT ![idx] = rhs` update on a certified threshold counter map.
    pub(super) at_is_threshold_counter: bool,
    /// Definitely-bound variables along the current action/init path:
    /// `Some((false, set))` during `Init`, `Some((true, set))` during `Next`, `None` otherwise.
    pub(super) bound_vars: Option<(bool, BTreeSet<VarId>)>,
    /// Active bounded `LetRec` operator `(def_id, arg_guard, ret_shape)` while
    /// inferring or checking its body.
    pub(super) active_rec: Option<(DefId, RecArgGuard, Shape)>,
    /// True when verifying error-equivariant partial semantics (`PartialModel`):
    /// permits key-free `CHOOSE` without witness proof, shape-closed `IterRec`/`LetRec`
    /// without finite fuel, partial `FnApp`/`EXCEPT`/`Head`/`Tail`/`SubSeq`/`Concat`/`Append`/`Len`,
    /// and checked integer arithmetic outside moved-key value-position quantifiers and
    /// moved-key comprehensions. Automatically reset to `false` upon entering any
    /// moved-key quantifier or comprehension.
    pub(super) partial_key_free: bool,
    /// True while checking the function-head subexpression of `FnApp { func, .. }`
    /// (where `tlx-eval` sets `KeepLazy`, keeping `FnConstruct` lazy).
    pub(super) in_fn_app_head: bool,
}

impl CheckEnv {
    pub(crate) fn partial_default() -> Self {
        Self { partial_key_free: true, ..Self::default() }
    }

    pub(crate) fn with_var_tracking(primed: bool) -> Self {
        Self::with_var_tracking_partial(primed, false)
    }

    pub(crate) fn with_var_tracking_partial(primed: bool, partial_key_free: bool) -> Self {
        Self { bound_vars: Some((primed, BTreeSet::new())), partial_key_free, ..Self::default() }
    }

    pub(in crate::optimize::phase) fn is_partial_key_free(&self) -> bool {
        self.partial_key_free
    }

    pub(in crate::optimize::phase) fn set_partial_key_free(&mut self, partial: bool) {
        self.partial_key_free = partial;
    }

    pub(crate) fn mark_var_bound(&mut self, v: VarId) {
        if let Some((_, bv)) = &mut self.bound_vars {
            bv.insert(v);
        }
    }

    pub(super) fn intersect_var_bound(&mut self, other: &Option<(bool, BTreeSet<VarId>)>) {
        if let (Some((p1, a)), Some((p2, b))) = (&mut self.bound_vars, other) {
            if p1 == p2 {
                a.retain(|v| b.contains(v));
            }
        }
    }

    pub(in crate::optimize::phase) fn is_unreachable(&self) -> bool {
        self.unreachable
    }

    pub(super) fn has_bound_all_vars(&self, num_vars: usize) -> bool {
        if self.unreachable {
            return true;
        }
        match &self.bound_vars {
            Some((_, bv)) => (0..num_vars).all(|i| bv.contains(&VarId(i as u32))),
            None => false,
        }
    }

    pub(crate) fn bind_local(&mut self, id: LocalId, shape: Shape, dom_origin: Option<(Expr, bool)>) {
        self.locals.insert(id, shape);
        self.seq_bounds.remove(&id);
        if let Some((func, in_prime)) = dom_origin {
            self.local_dom.insert(id, vec![DomOrigin::exact(func, in_prime)]);
        } else {
            self.local_dom.remove(&id);
        }
    }

    /// Refine a local's shape (and optionally add an exact domain origin) in place
    /// without discarding existing affine sequence bounds or domain origins.
    pub(super) fn refine_local_shape(&mut self, id: LocalId, shape: Shape, origin: Option<(Expr, bool)>) {
        self.locals.insert(id, shape);
        if let Some((func, in_prime)) = origin {
            self.local_dom.entry(id).or_default().push(DomOrigin::exact(func, in_prime));
        }
    }

    pub(super) fn add_dom_origins(&mut self, id: LocalId, origins: Vec<DomOrigin>) {
        if !origins.is_empty() {
            self.local_dom.entry(id).or_default().extend(origins);
        }
    }

    pub(super) fn add_seq_bound(&mut self, id: LocalId, bound: SeqAffineBound) {
        let entry = self.seq_bounds.entry(id).or_default();
        if let Some(existing) = entry.iter_mut().find(|b| expr_alpha_eq(&b.seq, b.in_prime, &bound.seq, bound.in_prime)) {
            existing.upper_margin = existing.upper_margin.max(bound.upper_margin);
            existing.min_val = match (existing.min_val, bound.min_val) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            };
        } else {
            entry.push(bound);
        }
    }

    pub(super) fn discharge_dom_elem(&mut self, id: LocalId, excl: &Expr, in_prime: bool) {
        if let Some(origins) = self.local_dom.get_mut(&id) {
            for o in origins {
                discharge_origin_by_elem(o, excl, in_prime);
            }
        }
    }

    pub(super) fn discharge_dom_set(&mut self, id: LocalId, excl_set: &Expr, in_prime: bool) {
        if let Some(origins) = self.local_dom.get_mut(&id) {
            for o in origins {
                discharge_origin_by_set(o, excl_set, in_prime);
            }
        }
    }

    pub(super) fn local_is_in_dom(&self, id: LocalId, func: &Expr, in_prime: bool) -> bool {
        self.local_dom
            .get(&id)
            .is_some_and(|os| os.iter().any(|o| o.residuals.is_empty() && expr_alpha_eq(&o.func, o.in_prime, func, in_prime)))
    }

    pub(super) fn local_seq_index_in_bounds(&self, id: LocalId, offset: i64, func: &Expr, in_prime: bool) -> bool {
        let Some(bounds) = self.seq_bounds.get(&id) else {
            return false;
        };
        let shape_lo = match self.locals.get(&id) {
            Some(Shape::Int(Some((lo, _)))) => Some(i64::from(*lo)),
            _ => None,
        };
        bounds.iter().any(|b| {
            if !expr_alpha_eq(&b.seq, b.in_prime, func, in_prime) {
                return false;
            }
            let eff_lo = match (shape_lo, b.min_val) {
                (Some(a), Some(c)) => Some(a.max(c)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            };
            eff_lo.is_some_and(|lo| i128::from(lo) + i128::from(offset) >= 1) && i128::from(offset) <= i128::from(b.upper_margin)
        })
    }

    pub(crate) fn with_local(&self, id: LocalId, shape: Shape) -> Self {
        let mut out = self.clone();
        out.bind_local(id, shape, None);
        out
    }

    pub(crate) fn unbind_local(&mut self, id: LocalId) {
        self.locals.remove(&id);
        self.local_dom.remove(&id);
        self.seq_bounds.remove(&id);
        for origins in self.local_dom.values_mut() {
            origins.retain(|o| !o.mentions_local(id));
        }
        for bounds in self.seq_bounds.values_mut() {
            bounds.retain(|b| !mentions_local(&b.seq, id));
        }
        self.proven_in_dom.retain(|(k, f, _)| !mentions_local(k, id) && !mentions_local(f, id));
        self.fn_app_overrides.retain(|(_, _, ks), _| !ks.contains(&PlaceKey::Local(id)));
        self.expr_overrides.retain(|(e, _, _)| !mentions_local(e, id));
        self.nonempty_sets.retain(|(e, _)| !mentions_local(e, id));
        self.proven_members.retain(|(e, s, _)| !mentions_local(e, id) && !mentions_local(s, id));
        self.positive_facts.retain(|(e, _)| !mentions_local(e, id));
        self.cond_prime_shapes.retain(|(c, _, _, _)| !mentions_local(c, id));
    }

    pub(super) fn bind_var_override(&mut self, v: VarId, primed: bool, shape: Shape) {
        self.var_overrides.insert((v, primed), shape);
    }

    /// Purge all path/domain/bound facts referencing free `EXCEPT`-scoped `@` so facts
    /// derived for an outer `EXCEPT` update can never alias a nested `EXCEPT`'s `@`.
    pub(super) fn purge_free_at_facts(&mut self) {
        for origins in self.local_dom.values_mut() {
            origins.retain(|o| !o.mentions_free_at());
        }
        for bounds in self.seq_bounds.values_mut() {
            bounds.retain(|b| !expr_mentions_free_at(&b.seq));
        }
        self.proven_in_dom.retain(|(k, f, _)| !expr_mentions_free_at(k) && !expr_mentions_free_at(f));
        self.nonempty_sets.retain(|(e, _)| !expr_mentions_free_at(e));
        self.proven_members.retain(|(e, s, _)| !expr_mentions_free_at(e) && !expr_mentions_free_at(s));
        self.positive_facts.retain(|(e, _)| !expr_mentions_free_at(e));
        self.cond_prime_shapes.retain(|(c, _, _, _)| !expr_mentions_free_at(c));
        self.expr_overrides.retain(|(e, _, _)| !expr_mentions_free_at(e));
    }

    pub(super) fn enter_except_rhs(&mut self, at_shape: Shape) {
        self.purge_free_at_facts();
        self.at_shape = Some(at_shape);
        self.at_is_threshold_counter = false;
    }

    pub(crate) fn replace_at_shape(&mut self, shape: Option<Shape>) -> Option<Shape> {
        self.purge_free_at_facts();
        self.at_is_threshold_counter = false;
        std::mem::replace(&mut self.at_shape, shape)
    }
}

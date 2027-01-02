//! Narrowing of an existential binder (`\E x \in S : body`) from the body's
//! leading conjuncts (shared between statement lowering and boolean expression
//! quantifier lowering):
//!
//! - a witness-pinning equality over a `SUBSET B` binder (`x = E`, `E = x`,
//!   `T = B_0 \ x`, or `B_0 \ x = T` with `B = B_0` or `B = {e \in B_0 : P(e)}`)
//!   collapses the `2^|B|` powerset enumeration to a single candidate `W`
//!   (`E` or `B_0 \ T`), guarded by `W \subseteq B` when needed, whenever every
//!   conjunct up to and including the pinning equality is total and effect-free;
//! - a leading `\A e \in x : P(e)` over a `SUBSET B` binder pushes the element
//!   guard into the powerset base, `\E x \in SUBSET {e \in B : P(e)} : body'`
//!   (the consumed conjunct is dropped), when `P` is total and effect-free on
//!   `B`'s elements (`total_filter_predicate`), so `2^|B|` subsets become
//!   `2^|{e \in B : P(e)}|` in every backend;
//! - a leading `Cardinality(x) >= k` (or `> k`, `= k`, `<= k`, `< k`), or an
//!   empty-set comparison (`x = {}`, `{} = x`, `x \subseteq {}`, `x # {}`,
//!   `{} # x`, `~(x = {})`, `~(x \subseteq {})`), over a `SUBSET` binder
//!   narrows the subsets loop's size range (`ExprKind::Subsets::min_card` /
//!   `max_card`), keeping the comparison itself (it is necessary, not
//!   sufficient);
//! - in statement lowering under the default mode, a leading binder whose
//!   variable the body (and every later bound set) never reads is validated
//!   once and dropped. TLC expands it into duplicates of one body evaluation;
//!   `-tlc` keeps those counts.
//!
//! None can change a verdict, a successor, an error, or its order: witness
//! pinning and element-guard pushdown verify totality and purity, cardinality
//! bounds are necessary conditions (the comparison itself stays in the body),
//! and elision keeps domain validation.

mod witness;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, DefKind, ExprKind as H, LocalId, OpRef};

use super::sets::is_composite_bitset_elem;
use super::*;

/// A unique candidate subset witness `W` that replaces `SUBSET B` enumeration
/// for a single-bound existential `\E x \in SUBSET B : body`.
#[derive(Clone)]
pub(super) struct PinnedSubsetWitness {
    /// Upfront domain bindings evaluated once before `witness` and `base_guard`
    /// (preserves TLC's domain-first evaluation order for non-trivial `B`).
    pub(super) upfront: Vec<(Temp, Expr)>,
    /// The unique candidate witness expression `W` (encoded bitset `Ty::Enc`).
    pub(super) witness: Expr,
    /// Optional subset guard `W \subseteq B` referencing `witness_temp`.
    /// `None` when `W = B \ T` directly against the unfiltered base `B` (or
    /// when `W` is statically `{}`).
    pub(super) base_guard: Option<Expr>,
    /// Pre-allocated temp bound to `witness` (referenced by `base_guard`).
    pub(super) witness_temp: Temp,
}

/// One bound's refinement computed from the body's leading conjuncts.
#[derive(Clone)]
pub(super) struct BoundNarrow {
    /// An already-lowered iteration source (with its element type) replacing
    /// the bound's own.
    pub(super) source: Option<(Expr, Ty)>,
    /// Sizes outside `min_card..=max_card` are skipped (`SUBSET` only).
    pub(super) min_card: u32,
    pub(super) max_card: u32,
    /// The binder variable is unused in statement lowering under default mode:
    /// validate its domain once and run the body once instead of per element.
    pub(super) elide: bool,
    /// Unique witness pinning a single-bound `SUBSET` existential to O(1).
    pub(super) pinned_witness: Option<PinnedSubsetWitness>,
}

impl BoundNarrow {
    fn none() -> Self {
        Self { source: None, min_card: 0, max_card: u32::MAX, elide: false, pinned_witness: None }
    }

    /// Clamp an `ExprKind::Subsets` iteration source to `self.min_card..=self.max_card`.
    /// Shared by `expr::quant_loops` and `stmt::bind_bounds`.
    pub(super) fn clamp_subsets(&self, typed: Expr) -> Expr {
        match &*typed.kind {
            ExprKind::Subsets { set, min_card, max_card }
                if (self.min_card > 0 && self.min_card > *min_card) || (self.max_card < *max_card) =>
            {
                Expr::new(
                    typed.ty,
                    ExprKind::Subsets {
                        set: set.clone(),
                        min_card: (*min_card).max(self.min_card),
                        max_card: (*max_card).min(self.max_card),
                    },
                )
            }
            _ => typed,
        }
    }
}

impl Lowerer<'_> {
    /// Refine `bounds` from the leading conjuncts of `body`; returns the
    /// per-bound refinements and the (possibly rewritten) body.
    ///
    /// `expr_ctx` distinguishes pure boolean expression quantifiers (`quant_loops`)
    /// from statement/action quantifiers (`stmt::go`).
    pub(super) fn narrow_exists(
        &mut self,
        bounds: &[hir::Bound],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        k: &Cont,
        expr_ctx: bool,
    ) -> (Vec<BoundNarrow>, hir::Expr) {
        let mut narrow: Vec<BoundNarrow> = (0..bounds.len()).map(|_| BoundNarrow::none()).collect();
        let mut body = body.clone();
        // Statement-mode unused-binder elision only (expression quantifiers
        // already handle unused binders in `quant_opt::prune_unused_bounds`).
        // Only a *prefix* of unused binders can be elided: later domains are
        // evaluated under earlier bindings, and TLC evaluates them in order.
        let mut elide_prefix = !expr_ctx && self.may_elide_binders(bounds, &body, env, st) && !super::stmt::cont_volatile(self, k);
        for (i, b) in bounds.iter().enumerate() {
            let BoundVars::Many(ls) = &b.vars else {
                elide_prefix = false;
                continue;
            };
            let [x] = ls.as_slice() else {
                elide_prefix = false;
                continue;
            };
            let mut n = BoundNarrow::none();
            // Only single-bound existentials: with sibling binders, an empty
            // pruned range or pinned witness would also skip their binding
            // checks (a tuple binder's shape validation, a domain's evaluation).
            if bounds.len() == 1 && self.resolve_subset_base(&b.set, env).is_some() {
                if let Some(pw) = self.try_pin_subset_witness(b, *x, &body, env, st, expr_ctx) {
                    n.pinned_witness = Some(pw);
                } else {
                    if let Some((source, new_body)) = self.push_lead_element_guard(b, *x, &body, env, st, k, expr_ctx) {
                        n.source = Some(source);
                        body = new_body;
                    }
                    let base = self.resolve_subset_base(&b.set, env);
                    let (min_card, max_card) = self.lead_card_bounds(&body, *x, base.as_ref().map(|(e, _)| e), env, st);
                    // A contradictory pair would prune everything; leave the
                    // bound alone (the body's comparisons then reject the
                    // subsets) instead of emitting invalid IR.
                    if min_card <= max_card {
                        n.min_card = min_card;
                        n.max_card = max_card;
                    }
                }
            }
            let used_later = bounds[i + 1..].iter().any(|later| local_used_in_body(&self.ip.prog, &later.set, *x));
            n.elide = elide_prefix
                && n.source.is_none()
                && n.pinned_witness.is_none()
                && !used_later
                && !local_used_in_body(&self.ip.prog, &body, *x);
            elide_prefix = n.elide;
            narrow[i] = n;
        }
        (narrow, body)
    }

    /// Whether the unused leading binders of an action's `\E` may be dropped,
    /// as far as the mode and the effects of its domains and body tell (the
    /// caller checks the pending conjuncts): the conditions of
    /// `Enumerator::exists`.
    fn may_elide_binders(&self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> bool {
        !self.compatibility
            && !self.paranoid
            && !st.partial
            && !self.hir_volatile(body, env, 0)
            && !bounds.iter().any(|b| self.hir_volatile(&b.set, env, 0))
    }

    /// The number of leading binders of `\E bounds : body` that path counting
    /// drops: those that `Enumerator::exists` and statement lowering
    /// (`narrow_exists`, `bind_bounds`) drop, so that every tier generates the
    /// same number of transitions.
    pub(super) fn elided_prefix(&self, bounds: &[hir::Bound], body: &hir::Expr, env: &LEnv, st: &St) -> usize {
        if st.pending_volatile || !self.may_elide_binders(bounds, body, env, st) {
            return 0;
        }
        let unused = |i: usize| {
            let BoundVars::Many(ls) = &bounds[i].vars else { return false };
            let [x] = ls.as_slice() else { return false };
            !local_used_in_body(&self.ip.prog, body, *x)
                && !bounds[i + 1..].iter().any(|later| local_used_in_body(&self.ip.prog, &later.set, *x))
        };
        let n = (0..bounds.len()).take_while(|&i| unused(i)).count();
        // (One decision for the whole prefix, see `bind_bounds`.)
        if bounds[..n].iter().all(|b| self.ip.bound_is_static_finite(&b.set)) {
            n
        } else {
            0
        }
    }

    /// The check of a bound domain `set` before the binders are dropped:
    /// whether it is nonempty. The domain of a dropped binder is validated
    /// whole (not just its first element, so a later element's error is not
    /// hidden); a kept one only needs the bounded probe that validates a
    /// streamed base and preserves the empty-product order.
    pub(super) fn elision_probe(&mut self, set: &Expr, ety: Ty, dropped: bool) -> Expr {
        let bind = self.iter_temp(ety, set);
        let nonempty = Expr::new(Ty::Bool, ExprKind::Exists { bind, set: set.clone(), body: bool_lit(true) });
        if !dropped {
            return nonempty;
        }
        let valid = Expr::new(Ty::Bool, ExprKind::Forall { bind, set: set.clone(), body: bool_lit(true) });
        Expr::new(Ty::Bool, ExprKind::And(vec![valid, nonempty]))
    }

    /// The necessary size bounds on `x` inferred from the leading conjuncts
    /// of `body`: `(min_card, max_card)`.
    fn lead_card_bounds(&mut self, body: &hir::Expr, x: LocalId, base: Option<&hir::Expr>, env: &LEnv, st: &St) -> (u32, u32) {
        let mut min = 0u32;
        let mut max = u32::MAX;
        let mut flat = Vec::new();
        flatten_and_syntax(body, &mut flat);
        for c in flat {
            match self.card_bounds(c, x, base, env, st) {
                Some((lo, hi)) => {
                    min = min.max(lo);
                    max = max.min(hi);
                }
                None => break,
            }
        }
        (min, max)
    }

    /// `Cardinality(x) <op> k` (or `Cardinality({f(e) : e \in x}) <op> k`)
    /// with a constant `k`, or an empty-set comparison (`x = {}`, `{} = x`,
    /// `x \subseteq {}`, `x # {}`, `{} # x`, `~(x = {})`, `~(x \subseteq {})`):
    /// the necessary `(min_card, max_card)` on `x`'s size. The image form is
    /// included when `f` is total on every element of the bound's base
    /// (`|{f(e) : e \in x}| <= |x|`).
    fn card_bounds(&mut self, e: &hir::Expr, x: LocalId, base: Option<&hir::Expr>, env: &LEnv, st: &St) -> Option<(u32, u32)> {
        let (e, env) = self.resolve_hir(e, env, 0)?;
        let env = &env;
        let (op, args) = match &*e.kind {
            H::Builtin { op, args } | H::Apply { op: OpRef::Builtin(op), args } => (*op, args.as_slice()),
            _ => return None,
        };
        if self.ip.is_builtin_overridden(op) {
            return None;
        }
        if let Some(bounds) = self.empty_set_card_bounds(op, args, x, env) {
            return Some(bounds);
        }
        let [lhs, rhs] = args else { return None };
        if !matches!(op, B::Ge | B::Gt | B::Eq | B::Le | B::Lt) || self.ip.is_builtin_overridden(B::Cardinality) {
            return None;
        }
        let (lhs, lhs_env) = self.resolve_hir(lhs, env, 0)?;
        let arg = cardinality_arg(self.ip, &lhs)?;
        let is_target = |e: &hir::Expr| matches!(&*e.kind, H::Local(l) if *l == x);
        let mut image = false;
        if !is_target(arg) {
            let (arg, arg_env) = self.resolve_hir(arg, &lhs_env, 0)?;
            // `|{f(e) : e \in x}| <= |x|`: only a total image transfers the
            // bound; the comparison itself stays in the body.
            let H::SetMap { expr, bounds } = &*arg.kind else { return None };
            let [b] = bounds.as_slice() else { return None };
            if !is_target(&b.set) && !self.resolve_hir(&b.set, &arg_env, 0).is_some_and(|(e, _)| is_target(&e)) {
                return None;
            }
            if !matches!(&b.vars, BoundVars::Many(ls) if ls.len() == 1) || !self.image_total(base?, &b.vars, expr, env, st) {
                return None;
            }
            image = true;
        }
        let (rhs, rhs_env) = self.resolve_hir(rhs, env, 0)?;
        let Value::Int(k) = self.const_value(&rhs, &rhs_env)? else { return None };
        let int = |v: i64| u32::try_from(v.max(0)).ok();
        // `|{f(e) : e \in E}| <= |E|`: only a *lower* bound on the image's
        // size transfers to `E` (an upper bound says nothing about `|E|`).
        Some(match op {
            B::Ge => (int(k)?, u32::MAX),
            B::Gt => (int(k + 1)?, u32::MAX),
            B::Le if !image => (0, int(k)?),
            B::Lt if !image => (0, int(k - 1)?),
            B::Eq => {
                let k = int(k)?;
                (k, if image { u32::MAX } else { k })
            }
            _ => return None,
        })
    }

    /// Empty-set equality, inequality, subset, or negated forms against binder
    /// `x`: `x = {}`, `{} = x`, `x \subseteq {}`, `~(x # {})` (`max_card = 0`),
    /// and `x # {}`, `{} # x`, `~(x = {})`, `~({} = x)`, `~(x \subseteq {})`
    /// (`min_card = 1`). All are pure, total, and error-free on any subset `x`
    /// and constant empty set.
    fn empty_set_card_bounds(&self, op: B, args: &[hir::Expr], x: LocalId, env: &LEnv) -> Option<(u32, u32)> {
        let eq_empty = |a: &hir::Expr, b: &hir::Expr, env: &LEnv| -> bool {
            (self.is_bound_local(a, x, env) && self.is_const_empty_set(b, env))
                || (self.is_bound_local(b, x, env) && self.is_const_empty_set(a, env))
        };
        let subset_empty =
            |a: &hir::Expr, b: &hir::Expr, env: &LEnv| -> bool { self.is_bound_local(a, x, env) && self.is_const_empty_set(b, env) };
        match (op, args) {
            (B::Eq, [a, b]) if eq_empty(a, b, env) => Some((0, 0)),
            (B::SubsetEq, [a, b]) if subset_empty(a, b, env) => Some((0, 0)),
            (B::Neq, [a, b]) if eq_empty(a, b, env) => Some((1, u32::MAX)),
            (B::Not, [inner]) => {
                let (inner, ienv) = self.resolve_hir(inner, env, 0)?;
                let (iop, iargs) = match &*inner.kind {
                    H::Builtin { op, args } | H::Apply { op: OpRef::Builtin(op), args } => (*op, args.as_slice()),
                    _ => return None,
                };
                if self.ip.is_builtin_overridden(iop) {
                    return None;
                }
                match (iop, iargs) {
                    (B::Eq, [a, b]) if eq_empty(a, b, &ienv) => Some((1, u32::MAX)),
                    (B::SubsetEq, [a, b]) if subset_empty(a, b, &ienv) => Some((1, u32::MAX)),
                    (B::Neq, [a, b]) if eq_empty(a, b, &ienv) => Some((0, 0)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether `e` refers to the bound local `x` (directly or through
    /// call-by-name parameter thunks of an inlined helper).
    pub(in crate::lower) fn is_bound_local(&self, e: &hir::Expr, x: LocalId, env: &LEnv) -> bool {
        let mut cur = e.clone();
        let mut cur_env = env.clone();
        for _ in 0..=8 {
            match &*cur.kind {
                H::Local(l) if *l == x => return true,
                H::Local(l) => match cur_env.lookup(*l, &self.ip.prog) {
                    Some(LBind::Thunk(te, tenv)) => {
                        cur = te;
                        cur_env = tenv;
                    }
                    _ => return false,
                },
                _ => return false,
            }
        }
        false
    }

    /// Whether `e` (evaluated in `env`) references local `x` directly or
    /// through call-by-name parameter thunks / lambda closures, respecting
    /// inner binder shadowing and `LET` definitions.
    pub(self) fn expr_uses_local_in_env(&self, e: &hir::Expr, env: &LEnv, x: LocalId, depth: usize) -> bool {
        if depth > 16 {
            return true;
        }
        let mut shadowed = Vec::new();
        self.expr_uses_local_rec(e, env, x, &mut shadowed, depth)
    }

    fn local_binding_uses(&self, l: LocalId, env: &LEnv, x: LocalId, shadowed: &[LocalId], depth: usize) -> bool {
        if shadowed.contains(&l) {
            return false;
        }
        if l == x {
            return true;
        }
        match env.lookup(l, &self.ip.prog) {
            Some(LBind::Thunk(te, tenv)) => self.expr_uses_local_in_env(&te, &tenv, x, depth + 1),
            Some(LBind::Op(LOp::Lambda(params, body, lenv))) => {
                let mut s2 = params.to_vec();
                self.expr_uses_local_rec(&body, &lenv, x, &mut s2, depth + 1)
            }
            _ => false,
        }
    }

    fn expr_uses_local_rec(&self, e: &hir::Expr, env: &LEnv, x: LocalId, shadowed: &mut Vec<LocalId>, depth: usize) -> bool {
        if depth > 16 {
            return true;
        }
        match &*e.kind {
            H::Local(l) | H::OpArg(OpRef::Param(l)) => self.local_binding_uses(*l, env, x, shadowed, depth),
            H::Apply { op: OpRef::Param(p), args } => {
                self.local_binding_uses(*p, env, x, shadowed, depth)
                    || args.iter().any(|a| self.expr_uses_local_rec(a, env, x, shadowed, depth))
            }
            H::Let { defs, body } => {
                let mut seen = Vec::new();
                let mut pred = |l: LocalId| self.local_binding_uses(l, env, x, shadowed, depth);
                defs.iter().any(|&d| tlx_sema::visit::def_uses_local(&self.ip.prog, d, &mut pred, &mut seen))
                    || self.expr_uses_local_rec(body, env, x, shadowed, depth)
            }
            _ => !tlx_sema::visit::for_each_scoped_child(e, shadowed, &mut |c, sh| !self.expr_uses_local_rec(c, env, x, sh, depth)),
        }
    }

    /// Whether `e` (evaluated in `(env, st)`) contains any temporal/action
    /// meta-operator (`Enabled`, `Compose`, `BoxAction`, `AngleAction`,
    /// `Fairness`, `TemporalQuant`) or references a primed state variable
    /// (or unprimed state variable in `Init`) that is not yet assigned in `st`.
    pub(self) fn has_unassigned_primed_or_meta(&self, e: &hir::Expr, env: &LEnv, st: &St) -> bool {
        let mut seen_defs = Vec::new();
        self.has_unassigned_primed_or_meta_in(e, env, st, self.primed, 0, &mut seen_defs)
    }

    fn has_unassigned_primed_or_meta_in(
        &self,
        e: &hir::Expr,
        env: &LEnv,
        st: &St,
        in_prime: bool,
        depth: usize,
        seen_defs: &mut Vec<hir::DefId>,
    ) -> bool {
        if depth > 16 {
            return true;
        }
        match &*e.kind {
            H::BoxAction { .. }
            | H::AngleAction { .. }
            | H::Fairness { .. }
            | H::TemporalQuant { .. }
            | H::Builtin { op: B::Compose | B::Enabled, .. }
            | H::Apply { op: OpRef::Builtin(B::Compose | B::Enabled), .. } => true,
            H::Builtin { op: B::Prime | B::Unchanged, args } | H::Apply { op: OpRef::Builtin(B::Prime | B::Unchanged), args } => {
                if st.init || in_prime {
                    return true;
                }
                args.iter().any(|a| self.has_unassigned_primed_or_meta_in(a, env, st, true, depth + 1, seen_defs))
            }
            H::Var(v) => (in_prime || st.init) && !st.assigned[v.idx()],
            H::InstVar { .. } => in_prime || st.init,
            H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                Some(LBind::Thunk(te, tenv)) => self.has_unassigned_primed_or_meta_in(&te, &tenv, st, in_prime, depth + 1, seen_defs),
                _ => false,
            },
            H::Let { defs, body } => {
                for &d in defs {
                    let def = &self.ip.prog.defs[d.idx()];
                    let hit = match &def.kind {
                        DefKind::Op(b) => self.has_unassigned_primed_or_meta_in(b, env, st, in_prime, depth + 1, seen_defs),
                        DefKind::Fn { bounds, body: fb } => {
                            bounds.iter().any(|b| self.has_unassigned_primed_or_meta_in(&b.set, env, st, in_prime, depth + 1, seen_defs))
                                || self.has_unassigned_primed_or_meta_in(fb, env, st, in_prime, depth + 1, seen_defs)
                        }
                        DefKind::Pending => true,
                    };
                    if hit {
                        return true;
                    }
                }
                self.has_unassigned_primed_or_meta_in(body, env, st, in_prime, depth, seen_defs)
            }
            H::Apply { op, args } => {
                if args.iter().any(|a| self.has_unassigned_primed_or_meta_in(a, env, st, in_prime, depth, seen_defs)) {
                    return true;
                }
                self.op_has_unassigned_primed_or_meta(*op, args, env, st, in_prime, depth, seen_defs)
            }
            _ => {
                let mut found = false;
                tlx_sema::visit::children(e, &mut |c| {
                    if !found {
                        found = self.has_unassigned_primed_or_meta_in(c, env, st, in_prime, depth, seen_defs);
                    }
                });
                found
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn op_has_unassigned_primed_or_meta(
        &self,
        op: OpRef,
        args: &[hir::Expr],
        env: &LEnv,
        st: &St,
        in_prime: bool,
        depth: usize,
        seen_defs: &mut Vec<hir::DefId>,
    ) -> bool {
        match op {
            OpRef::Def(d) => {
                let rd = self.ip.redirect_def(d);
                if self.ip.has_def_value(rd) || self.ip.prog.defs[rd.idx()].builtin.is_some() || self.ip.is_const_def(rd) {
                    return false;
                }
                if seen_defs.contains(&rd) {
                    return false;
                }
                let def = &self.ip.prog.defs[rd.idx()];
                let Some(env2) = self.bind_analysis_env(&def.params, args, env, self.def_env(rd, env)) else {
                    return true;
                };
                seen_defs.push(rd);
                let hit = match &def.kind {
                    DefKind::Op(b) => self.has_unassigned_primed_or_meta_in(b, &env2, st, in_prime, depth + 1, seen_defs),
                    DefKind::Fn { bounds, body: fb } => {
                        bounds.iter().any(|b| self.has_unassigned_primed_or_meta_in(&b.set, &env2, st, in_prime, depth + 1, seen_defs))
                            || self.has_unassigned_primed_or_meta_in(fb, &env2, st, in_prime, depth + 1, seen_defs)
                    }
                    DefKind::Pending => true,
                };
                seen_defs.pop();
                hit
            }
            OpRef::Const(c) => match self.ip.const_op_ref(c) {
                Some(r @ (OpRef::Def(_) | OpRef::Builtin(_))) => {
                    self.op_has_unassigned_primed_or_meta(r, args, env, st, in_prime, depth + 1, seen_defs)
                }
                _ => false,
            },
            OpRef::Param(p) => match env.lookup(p, &self.ip.prog) {
                Some(LBind::Op(LOp::Ref(r))) => self.op_has_unassigned_primed_or_meta(r, args, env, st, in_prime, depth + 1, seen_defs),
                Some(LBind::Op(LOp::Lambda(params, body, lenv))) => {
                    let Some(env2) = self.bind_analysis_env(&params, args, env, lenv) else {
                        return true;
                    };
                    self.has_unassigned_primed_or_meta_in(&body, &env2, st, in_prime, depth + 1, seen_defs)
                }
                _ => true,
            },
            OpRef::Builtin(_) => false,
        }
    }

    /// Whether `e` is a statically known concrete empty set (`{}`, `1..0`, or
    /// a constant expression folding to an empty `Value::Set` / empty
    /// `Value::Interval`), whose equality/subset comparison against any subset
    /// is total and error-free.
    fn is_const_empty_set(&self, e: &hir::Expr, env: &LEnv) -> bool {
        if matches!(&*e.kind, H::SetEnum(es) if es.is_empty()) {
            return true;
        }
        let Some((re, renv)) = self.resolve_hir(e, env, 0) else {
            return false;
        };
        if matches!(&*re.kind, H::SetEnum(es) if es.is_empty()) {
            return true;
        }
        self.const_value(&re, &renv)
            .is_some_and(|v| matches!(v, Value::Set(ref es) if es.is_empty()) || matches!(v, Value::Interval(lo, hi) if hi < lo))
    }

    /// Whether the image element expression `expr` (with the set map's binder
    /// `vars`) is total on every element of `base`: evaluating it cannot raise
    /// or have an effect, so bounding the source `SUBSET` cannot hide an error
    /// on a skipped subset.
    fn image_total(&mut self, base: &hir::Expr, vars: &BoundVars, expr: &hir::Expr, env: &LEnv, st: &St) -> bool {
        let mark = self.frame.snapshot();
        let ok = self.with_guarded_branch(true, |this| {
            let set = this.expr(base, env, st);
            if this.expr_unwind {
                return false;
            }
            let Ty::Enc(_) = set.ty else { return false };
            let Some(Shape::Set { elem, .. }) = this.shape_of(set.ty).cloned() else { return false };
            if !this.is_bitset(set.ty) || is_composite_bitset_elem(&elem) || !crate::encoded_order::order_safe(&elem) {
                return false;
            }
            // Building `{f(e) : e \in E}` pushes one element per binding; a base
            // whose universe exceeds `-maxSetSize` can raise while constructing
            // the image of a skipped, larger subset.
            if elem.cardinality().is_none_or(|universe| universe > tlx_value::limits::growth_limit().max(0) as u64) {
                return false;
            }
            let esid = this.sid(&elem);
            let t = this.temp(Ty::Enc(esid));
            let Some((env2, _)) = this.bind_elem(vars, &temp_ref(Ty::Enc(esid), t), env) else { return false };
            let value = this.expr(expr, &env2, st);
            !this.expr_unwind && this.total_filter_predicate(&value)
        });
        self.frame.restore(mark);
        ok
    }

    /// Resolve `e` through call-by-name bindings and pure operator calls for
    /// syntactic recognition. The result is owned (bodies come from the
    /// program; bindings are cloneable), avoiding self-referential lifetimes.
    pub(self) fn resolve_hir(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> Option<(hir::Expr, LEnv)> {
        if depth > 8 {
            return None;
        }
        match &*e.kind {
            H::Local(l) => match env.lookup(*l, &self.ip.prog)? {
                LBind::Thunk(x, xenv) => self.resolve_hir(&x, &xenv, depth + 1),
                LBind::Ir(_) | LBind::Op(_) => None,
            },
            H::Apply { op: OpRef::Def(d), args } => {
                let rd = self.ip.redirect_def(*d);
                if self.ip.has_def_value(rd)
                    || self.ip.prog.def_is_let(rd)
                    || self.ip.prog.defs[rd.idx()].builtin.is_some()
                    || self.ip.def_effectful(rd)
                    || self.ip.is_recursive(rd)
                {
                    return Some((e.clone(), env.clone()));
                }
                let def = &self.ip.prog.defs[rd.idx()];
                let DefKind::Op(body) = &def.kind else { return Some((e.clone(), env.clone())) };
                if def.params.len() != args.len() || def.params.iter().any(|p| self.ip.prog.locals[p.idx()].arity > 0) {
                    return Some((e.clone(), env.clone()));
                }
                let env2 = def.params.iter().zip(args).fold(env.clone(), |e2, (p, a)| e2.bind(*p, LBind::Thunk(a.clone(), env.clone())));
                self.resolve_hir(body, &env2, depth + 1)
            }
            _ => Some((e.clone(), env.clone())),
        }
    }

    /// Resolve `set` through pure operator calls and extract `B` when it has
    /// the form `SUBSET B`.
    pub(self) fn resolve_subset_base(&self, set: &hir::Expr, env: &LEnv) -> Option<(hir::Expr, LEnv)> {
        if self.ip.is_builtin_overridden(B::Subset) {
            return None;
        }
        let (re, renv) = self.resolve_hir(set, env, 0).unwrap_or_else(|| (set.clone(), env.clone()));
        match &*re.kind {
            H::Builtin { op: B::Subset, args } | H::Apply { op: OpRef::Builtin(B::Subset), args } if args.len() == 1 => {
                Some((args[0].clone(), renv))
            }
            _ => None,
        }
    }

    /// Consume a leading `\A e \in x : P(e)` conjunct into the bound's
    /// `SUBSET` base; returns the source and the body without it. Preceding
    /// conjuncts may be cardinality comparisons (pure, error-free and
    /// non-assigning), so the guard can follow them.
    #[allow(clippy::too_many_arguments)]
    fn push_lead_element_guard(
        &mut self,
        b: &hir::Bound,
        x: LocalId,
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        k: &Cont,
        expr_ctx: bool,
    ) -> Option<((Expr, Ty), hir::Expr)> {
        let mut es = Vec::new();
        flatten_and_syntax(body, &mut es);
        for (i, guard) in es.iter().enumerate() {
            if self.card_bounds(guard, x, None, env, st).is_some() {
                continue;
            }
            let (resolved, guard_env) = self.resolve_hir(guard, env, 0).unwrap_or_else(|| ((*guard).clone(), env.clone()));
            let H::Quant { kind: tlx_front::ast::QuantKind::Forall, bounds, body: pred } = &*resolved.kind else { return None };
            let [fb] = bounds.as_slice() else { return None };
            if !matches!(&fb.vars, BoundVars::Many(ls) if ls.len() == 1)
                || !self.is_bound_local(&fb.set, x, &guard_env)
                || self.expr_uses_local_in_env(pred, &guard_env, x, 0)
                || self.has_unassigned_primed_or_meta(pred, &guard_env, st)
                || self.hir_volatile(pred, &guard_env, 0)
            {
                return None;
            }
            let (base, base_env) = self.resolve_subset_base(&b.set, env)?;
            if self.expr_uses_local_in_env(&base, &base_env, x, 0)
                || self.has_unassigned_primed_or_meta(&base, &base_env, st)
                || self.hir_volatile(&base, &base_env, 0)
            {
                return None;
            }
            let mut rest = Vec::with_capacity(es.len().saturating_sub(1));
            for (j, c) in es.iter().enumerate() {
                if j != i {
                    rest.push((*c).clone());
                }
            }
            let new_body = if rest.is_empty() {
                hir::Expr::new(H::Bool(true), body.span)
            } else if rest.len() == 1 {
                rest.pop().unwrap()
            } else {
                hir::Expr::new(H::And(rest), body.span)
            };
            let source = self.element_filter_source(&base, &base_env, fb, pred, &guard_env, x, &new_body, env, st, k, expr_ctx)?;
            return Some((source, new_body));
        }
        None
    }

    /// `SUBSET {e \in base : pred}` as a typed iteration source, when the
    /// predicate is total on `base`'s elements.
    #[allow(clippy::too_many_arguments)]
    fn element_filter_source(
        &mut self,
        base: &hir::Expr,
        base_env: &LEnv,
        fb: &hir::Bound,
        pred: &hir::Expr,
        guard_env: &LEnv,
        x: LocalId,
        rest_body: &hir::Expr,
        env: &LEnv,
        st: &St,
        k: &Cont,
        expr_ctx: bool,
    ) -> Option<(Expr, Ty)> {
        self.try_speculative(|this| {
            let set = this.extensional_set_expr(base, base_env, st);
            if this.expr_unwind {
                return None;
            }
            let set = this.set_operand(set);
            let set = this.strip_set_witness(set);
            let Ty::Enc(sid) = set.ty else { return None };
            let Some(Shape::Set { elem, .. }) = this.shape_of(set.ty).cloned() else { return None };
            if !this.is_bitset(set.ty) || is_composite_bitset_elem(&elem) || !typed::shapes_comparable(&elem, &elem) {
                return None;
            }
            if !crate::encoded_order::order_safe(&elem) {
                let order_unobservable = if expr_ctx {
                    !this.hir_volatile(rest_body, env, 0) && this.body_total_for_bitset(rest_body, x, sid, env, st)
                } else {
                    !this.compatibility && !st.partial && !this.hir_volatile(rest_body, env, 0) && !super::stmt::cont_volatile(this, k)
                };
                if !order_unobservable {
                    return None;
                }
            }
            let esid = this.sid(&elem);
            let t = this.temp(Ty::Enc(esid));
            let (env2, check) = this.bind_elem(&fb.vars, &temp_ref(Ty::Enc(esid), t), guard_env)?;
            let p = binders::checked(check, this.with_guarded_branch(true, |this| this.bool_expr(pred, &env2, st)));
            if this.expr_unwind || !this.total_filter_predicate(&p) {
                return None;
            }
            let filter = Expr::new(Ty::Enc(sid), ExprKind::Filter { bind: t, set, pred: p });
            let subsets = Expr::new(Ty::Val, ExprKind::ValOp { op: B::Subset, args: vec![filter] });
            this.subsets_source(&subsets, true)
        })
    }

    /// Speculatively verify that `body` lowers cleanly to a `total_filter_predicate`
    /// for an arbitrary bitset `x: Ty::Enc(sid)` without leaking temps.
    fn body_total_for_bitset(&mut self, body: &hir::Expr, x: LocalId, sid: ShapeId, env: &LEnv, st: &St) -> bool {
        let mark = self.frame.snapshot();
        let seen = self.calls.seen_helpers_mark();
        let probe = self.temp(Ty::Enc(sid));
        let env_x = env.bind(x, LBind::Ir(temp_ref(Ty::Enc(sid), probe)));
        let lowered = self.with_guarded_branch(true, |this| this.bool_expr(body, &env_x, st));
        let ok = !self.expr_unwind && self.total_filter_predicate(&lowered);
        self.frame.restore(mark);
        self.calls.restore_seen_helpers(seen);
        ok
    }
}

/// Flatten nested syntactic `H::And` conjuncts in left-to-right order.
fn flatten_and_syntax<'a>(e: &'a hir::Expr, out: &mut Vec<&'a hir::Expr>) {
    match &*e.kind {
        H::And(es) => {
            for c in es {
                flatten_and_syntax(c, out);
            }
        }
        _ => out.push(e),
    }
}

/// The argument of `Cardinality(...)` (`e` already resolved).
fn cardinality_arg<'a>(ip: &Interp, e: &'a hir::Expr) -> Option<&'a hir::Expr> {
    if ip.is_builtin_overridden(B::Cardinality) {
        return None;
    }
    match &*e.kind {
        H::Builtin { op: B::Cardinality, args } | H::Apply { op: OpRef::Builtin(B::Cardinality), args } if args.len() == 1 => {
            Some(&args[0])
        }
        H::Apply { op: OpRef::Def(d), args } if args.len() == 1 => {
            if ip.has_def_value(*d) {
                return None;
            }
            let rd = ip.redirect_def(*d);
            (!ip.has_def_value(rd) && ip.prog.defs[rd.idx()].builtin == Some(B::Cardinality)).then(|| &args[0])
        }
        _ => None,
    }
}

/// Whether `l` occurs syntactically in `e` (including LET bodies).
pub(super) fn local_used_in_body(prog: &tlx_sema::Program, e: &hir::Expr, l: LocalId) -> bool {
    super::expr::local_uses(prog, e, l) > 0
}

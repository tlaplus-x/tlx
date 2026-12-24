//! Narrowing of an existential binder (`\E x \in S : body`) from the body's
//! leading conjuncts:
//!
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
//! - in the default mode a leading binder whose variable the body (and every
//!   later bound set) never reads is validated once and dropped. TLC expands
//!   it into duplicates of one body evaluation; `-tlc` keeps those counts.
//!
//! None can change a successor, an error, or its order: the element guard is
//! verified total and effect-free, the cardinality bounds are necessary
//! conditions (the comparison itself stays in the body), and elision keeps
//! the domain validation.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, DefKind, ExprKind as H, LocalId, OpRef};

use super::sets::is_composite_bitset_elem;
use super::*;

/// One bound's refinement computed from the body's leading conjuncts.
#[derive(Clone)]
pub(super) struct BoundNarrow {
    /// An already-lowered iteration source (with its element type) replacing
    /// the bound's own.
    pub(super) source: Option<(Expr, Ty)>,
    /// Sizes outside `min_card..=max_card` are skipped (`SUBSET` only).
    pub(super) min_card: u32,
    pub(super) max_card: u32,
    /// The binder variable is unused in the default mode: validate its domain
    /// once and run the body once instead of per element.
    pub(super) elide: bool,
}

impl Lowerer<'_> {
    /// Refine `bounds` from the leading conjuncts of `body`; returns the
    /// (possibly rewritten) body.
    pub(super) fn narrow_exists(
        &mut self,
        bounds: &[hir::Bound],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        k: &Cont,
    ) -> LResult<(Vec<BoundNarrow>, hir::Expr)> {
        let default = || BoundNarrow { source: None, min_card: 0, max_card: u32::MAX, elide: false };
        let mut narrow: Vec<BoundNarrow> = (0..bounds.len()).map(|_| default()).collect();
        let mut body = body.clone();
        // Only a *prefix* of unused binders can be elided: later domains are
        // evaluated under earlier bindings, and TLC evaluates them in order.
        // Each removed binding skips one body (and pending-conjunct)
        // evaluation: only duplicate effect-free evaluations may be removed.
        let mut elide_prefix = !self.compatibility
            && !st.partial
            && !self.hir_volatile(&body, env, 0)
            && !super::stmt::cont_volatile(self, k)
            && !bounds.iter().any(|b| self.hir_volatile(&b.set, env, 0));
        for (i, b) in bounds.iter().enumerate() {
            let BoundVars::Many(ls) = &b.vars else {
                elide_prefix = false;
                continue;
            };
            let [x] = ls.as_slice() else {
                elide_prefix = false;
                continue;
            };
            let mut n = default();
            // Only single-bound existentials: with sibling binders, an empty
            // pruned range would also skip their binding checks (a tuple
            // binder's shape validation, a domain's evaluation).
            if bounds.len() == 1 && is_subset_bound(self.ip, &b.set) {
                if let Some((source, new_body)) = self.push_lead_element_guard(b, *x, &body, env, st)? {
                    n.source = Some(source);
                    body = new_body;
                }
                let (min_card, max_card) = self.lead_card_bounds(&body, *x, subset_base(self.ip, &b.set), env, st);
                // A contradictory pair would prune everything; leave the
                // bound alone (the body's comparisons then reject the
                // subsets) instead of emitting invalid IR.
                if min_card <= max_card {
                    n.min_card = min_card;
                    n.max_card = max_card;
                }
            }
            let used_later = bounds[i + 1..].iter().any(|later| local_used_in_body(&self.ip.prog, &later.set, *x));
            n.elide = elide_prefix && n.source.is_none() && !used_later && !local_used_in_body(&self.ip.prog, &body, *x);
            elide_prefix = n.elide;
            narrow[i] = n;
        }
        Ok((narrow, body))
    }

    /// The necessary size bounds on `x` inferred from the leading conjuncts
    /// of `body`: `(min_card, max_card)`.
    fn lead_card_bounds(&mut self, body: &hir::Expr, x: LocalId, base: Option<&hir::Expr>, env: &LEnv, st: &St) -> (u32, u32) {
        let mut min = 0u32;
        let mut max = u32::MAX;
        let mut scan = |e: &hir::Expr, min: &mut u32, max: &mut u32| -> bool {
            match self.card_bounds(e, x, base, env, st) {
                Some((lo, hi)) => {
                    *min = (*min).max(lo);
                    *max = (*max).min(hi);
                    true
                }
                None => false,
            }
        };
        match &*body.kind {
            H::And(es) => {
                for c in es {
                    if !scan(c, &mut min, &mut max) {
                        break;
                    }
                }
            }
            _ => {
                let _ = scan(body, &mut min, &mut max);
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
        if self.ip.is_builtin_overridden(op) {
            return None;
        }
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

    /// Whether `e` refers to the unbound existential local `x` (directly or
    /// through call-by-name parameter thunks of an inlined helper).
    fn is_bound_local(&self, e: &hir::Expr, x: LocalId, env: &LEnv) -> bool {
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
    fn resolve_hir(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> Option<(hir::Expr, LEnv)> {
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

    /// Consume a leading `\A e \in x : P(e)` conjunct into the bound's
    /// `SUBSET` base; returns the source and the body without it. Preceding
    /// conjuncts may be cardinality comparisons (pure, error-free and
    /// non-assigning), so the guard can follow them.
    fn push_lead_element_guard(
        &mut self,
        b: &hir::Bound,
        x: LocalId,
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> LResult<Option<((Expr, Ty), hir::Expr)>> {
        let H::And(es) = &*body.kind else { return Ok(None) };
        for (i, guard) in es.iter().enumerate() {
            if self.card_bounds(guard, x, None, env, st).is_some() {
                continue;
            }
            let H::Quant { kind: tlx_front::ast::QuantKind::Forall, bounds, body: pred } = &*guard.kind else { return Ok(None) };
            let [fb] = bounds.as_slice() else { return Ok(None) };
            if !matches!(&fb.vars, BoundVars::Many(ls) if ls.len() == 1)
                || !matches!(&*fb.set.kind, H::Local(l) if *l == x)
                || local_used_in_body(&self.ip.prog, pred, x)
                || has_primed(pred)
            {
                return Ok(None);
            }
            let Some(base) = subset_base(self.ip, &b.set) else { return Ok(None) };
            // Lowering the filter happens before `x` (and the other bounds)
            // are bound, so the base must be a state variable or a closed
            // constant.
            if !matches!(&*base.kind, H::Var(_) | H::InstVar { .. }) && self.const_value(base, env).is_none() {
                return Ok(None);
            }
            let Some(source) = self.element_filter_source(base, fb, pred, env, st) else { return Ok(None) };
            let mut rest = Vec::with_capacity(es.len() - 1);
            rest.extend_from_slice(&es[..i]);
            rest.extend_from_slice(&es[i + 1..]);
            let new_body = if rest.is_empty() {
                hir::Expr::new(H::Bool(true), body.span)
            } else if rest.len() == 1 {
                rest[0].clone()
            } else {
                hir::Expr::new(H::And(rest), body.span)
            };
            return Ok(Some((source, new_body)));
        }
        Ok(None)
    }

    /// `SUBSET {e \in base : pred}` as a typed iteration source, when the
    /// predicate is total on `base`'s elements.
    fn element_filter_source(&mut self, base: &hir::Expr, fb: &hir::Bound, pred: &hir::Expr, env: &LEnv, st: &St) -> Option<(Expr, Ty)> {
        self.try_speculative(|this| {
            let set = this.expr(base, env, st);
            if this.expr_unwind {
                return None;
            }
            let set = this.strip_set_witness(set);
            let Ty::Enc(sid) = set.ty else { return None };
            let Some(Shape::Set { elem, .. }) = this.shape_of(set.ty).cloned() else { return None };
            if !this.is_bitset(set.ty) || is_composite_bitset_elem(&elem) || !crate::encoded_order::order_safe(&elem) {
                return None;
            }
            let esid = this.sid(&elem);
            let t = this.temp(Ty::Enc(esid));
            let (env2, check) = this.bind_elem(&fb.vars, &temp_ref(Ty::Enc(esid), t), env)?;
            let p = binders::checked(check, this.with_guarded_branch(true, |this| this.bool_expr(pred, &env2, st)));
            if this.expr_unwind || !this.total_filter_predicate(&p) {
                return None;
            }
            let filter = Expr::new(Ty::Enc(sid), ExprKind::Filter { bind: t, set, pred: p });
            let subsets = Expr::new(Ty::Val, ExprKind::ValOp { op: B::Subset, args: vec![filter] });
            this.subsets_source(&subsets, true)
        })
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
            let rd = ip.redirect_def(*d);
            (ip.prog.defs[rd.idx()].builtin == Some(B::Cardinality)).then(|| &args[0])
        }
        _ => None,
    }
}

fn is_subset_bound(ip: &Interp, set: &hir::Expr) -> bool {
    !ip.is_builtin_overridden(B::Subset)
        && matches!(&*set.kind, H::Builtin { op: B::Subset, args } | H::Apply { op: OpRef::Builtin(B::Subset), args } if args.len() == 1)
}

fn subset_base<'a>(ip: &Interp, set: &'a hir::Expr) -> Option<&'a hir::Expr> {
    if ip.is_builtin_overridden(B::Subset) {
        return None;
    }
    match &*set.kind {
        H::Builtin { op: B::Subset, args } | H::Apply { op: OpRef::Builtin(B::Subset), args } if args.len() == 1 => Some(&args[0]),
        _ => None,
    }
}

/// Whether `l` occurs syntactically in `e` (including LET bodies).
pub(super) fn local_used_in_body(prog: &tlx_sema::Program, e: &hir::Expr, l: LocalId) -> bool {
    super::expr::local_uses(prog, e, l) > 0
}

/// Whether `e` mentions a next-state construct (so it cannot be an element
/// predicate).
fn has_primed(e: &hir::Expr) -> bool {
    let here = matches!(
        &*e.kind,
        H::Builtin { op: B::Prime | B::Unchanged | B::Compose | B::Enabled, .. }
            | H::BoxAction { .. }
            | H::AngleAction { .. }
            | H::Fairness { .. }
            | H::TemporalQuant { .. }
    );
    here || {
        let mut found = false;
        tlx_sema::visit::children(e, &mut |c| {
            if !found {
                found = has_primed(c);
            }
        });
        found
    }
}

//! CHOOSE over function sets: `CHOOSE f \in [1..n -> S] : IsInjective(f)`
//! (the usual `SetToSeq(S)`). TLC enumerates `[1..n -> S]` with the first
//! argument most significant and the elements of `S` in TLC order, so the
//! first injective function lists the `n` least elements of `S` in order
//! (none if `n` exceeds the size of `S`).

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, BoundVars, DefKind, ExprKind as H, LocalId, OpRef, QuantKind};

use super::*;

const CHOOSE_NONE: &str = "Attempted to compute the value of an expression of form\nCHOOSE x \\in S: P, but no element of S satisfied P.";

impl Lowerer<'_> {
    /// `CHOOSE vars \in set : body` when it is a `SetToSeq`.
    pub(super) fn typed_choose_fn(&mut self, vars: &BoundVars, set: &hir::Expr, body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let BoundVars::Many(ls) = vars else { return None };
        let [f] = &ls[..] else { return None };
        let (s, senv) = self.peel(set, env)?;
        let H::FnSet { domain, range } = &*s.kind else { return None };
        if !self.is_injectivity(body, *f, 0) {
            return None;
        }
        self.try_speculative(|this| {
            let n = this.seq_domain_len(domain, &senv, st)?;
            let r = this.expr(range, &senv, st);
            let (src, ety) = this.typed_iter_in(r, false);
            let Ty::Enc(esid) = ety else { return None };
            if !src.is_typed_source() {
                return None;
            }
            // (Not the set shape's maximal cardinality: only the bitsets of the
            // layout's shapes respect it, see `iter_bound`; a smaller buffer
            // made the evaluation fail and fall back to the interpreter.)
            let cap = this.iter_bound(&src)?;
            if cap > 64 {
                return None;
            }
            let elem = this.shape_of(ety)?.clone();
            if select::has_dyn_or_ref(&elem) {
                return None;
            }
            let slot = SlotLayout::of(&elem);
            let sid = this.sid(&Shape::Seq { elem: Box::new(elem), max_len: cap });
            let t = this.temp(Ty::Enc(esid));
            let all = Expr::new(Ty::Enc(sid), ExprKind::Collect { bind: t, set: src, elem: temp_ref(Ty::Enc(esid), t) });
            let (n, bn) = this.share(n);
            let (all, ba) = this.share(all);
            let len = Expr::new(Ty::Int, ExprKind::SeqLen(all.clone()));
            let fits = Expr::new(Ty::Bool, ExprKind::IntCmp(CmpOp::Le, n.clone(), len));
            let prefix = Expr::new(Ty::Enc(sid), ExprKind::SeqSub { base: all, lo: int_lit(1), hi: n, slot });
            let fail = Expr::new(Ty::Enc(sid), ExprKind::Fail(CHOOSE_NONE.into()));
            Some(let_in(ba.into_iter().chain(bn), Expr::new(Ty::Enc(sid), ExprKind::If(fits, prefix, fail))))
        })
    }

    /// Whether `e` is `\A a, b \in DOMAIN f : f[a] = f[b] => a = b` for the
    /// local `f` (also through an operator applied to `f`, like the
    /// Functions module's `IsInjective`).
    fn is_injectivity(&self, e: &hir::Expr, f: LocalId, depth: usize) -> bool {
        if depth > 4 {
            return false;
        }
        match &*e.kind {
            H::Apply { op: OpRef::Def(d), args } if args.len() == 1 && matches!(&*args[0].kind, H::Local(l) if *l == f) => {
                if self.ip.fixed_op_value(OpRef::Def(*d)).is_some() {
                    return false;
                }
                let d = self.ip.redirect_def(*d);
                let def = &self.ip.prog.defs[d.idx()];
                if def.builtin.is_some() || self.ip.has_def_value(d) || def.params.len() != 1 {
                    return false;
                }
                let DefKind::Op(body) = &def.kind else { return false };
                self.is_injectivity(body, def.params[0], depth + 1)
            }
            H::Quant { kind: QuantKind::Forall, bounds, body } => {
                let mut vars = Vec::new();
                for b in bounds {
                    let BoundVars::Many(ls) = &b.vars else { return false };
                    let H::Builtin { op: B::Domain, args } = &*b.set.kind else { return false };
                    if !matches!(&*args[0].kind, H::Local(l) if *l == f) {
                        return false;
                    }
                    vars.extend(ls.iter().copied());
                }
                let [a, b] = vars[..] else { return false };
                let H::Builtin { op: B::Implies, args } = &*body.kind else { return false };
                let app = |x: &hir::Expr| match &*x.kind {
                    H::FnApp { func, args } if args.len() == 1 && matches!(&*func.kind, H::Local(l) if *l == f) => match &*args[0].kind {
                        H::Local(v) => Some(*v),
                        _ => None,
                    },
                    _ => None,
                };
                let pair = |x: &hir::Expr| match &*x.kind {
                    H::Builtin { op: B::Eq, args } => Some((args[0].clone(), args[1].clone())),
                    _ => None,
                };
                let same = |p: (LocalId, LocalId)| p == (a, b) || p == (b, a);
                let Some((l, r)) = pair(&args[0]) else { return false };
                let Some((x, y)) = pair(&args[1]) else { return false };
                let lhs = matches!((app(&l), app(&r)), (Some(p), Some(q)) if same((p, q)));
                let rhs = matches!((&*x.kind, &*y.kind), (H::Local(p), H::Local(q)) if same((*p, *q)));
                lhs && rhs && !self.ip.is_builtin_overridden(B::Implies)
            }
            _ => false,
        }
    }

    /// `CHOOSE vars \in set : body` over an encoded set whose encoded
    /// order is not TLC's (records with sequence or set fields): the
    /// witness found in encoded order, if no other element satisfies
    /// `body` (then it is the one TLC finds, and TLC evaluates `body` on
    /// no element compiled code does not); several witnesses fail at run
    /// time (the interpreter takes over, choosing in TLC order).
    pub(super) fn verified_choose(&mut self, vars: &BoundVars, set: &Expr, body: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        if !self.hir_order_insensitive_pure(body, env) {
            return None;
        }
        self.try_speculative(|this| {
            if this.typed_iter_policy(set.clone(), sets::OrderPolicy::TlcOrder).ty != Ty::Val {
                return None;
            }
            if this.typed_iter_policy(set.clone(), sets::OrderPolicy::OrderInsensitive).ty == Ty::Val {
                return None;
            }
            let (s, bs) = this.share(set.clone());
            let src = this.typed_iter_policy(s.clone(), sets::OrderPolicy::OrderInsensitive);
            let ety = src.ty;
            let t = this.temp(ety);
            let (env2, check) = this.bind_elem(vars, &temp_ref(ety, t), env)?;
            let b = this.with_guarded_branch(true, |this| this.bool_expr(body, &env2, st));
            if this.expr_unwind || b.ty != Ty::Bool {
                return None;
            }
            let checked_b = binders::checked(check, b);
            // Evaluating `body` in encoded order (and a second time to verify
            // uniqueness) is only sound when `body` is total, non-volatile, and
            // creates no strings.
            if !this.total_filter_predicate(&checked_b) {
                return None;
            }
            let w = Expr::new(ety, ExprKind::Choose { bind: t, set: src.expr, body: checked_b });
            let (w, bw) = this.share(w);
            let src2 = this.typed_iter_policy(s, sets::OrderPolicy::OrderInsensitive).expr;
            let u = this.temp(ety);
            let (env3, check) = this.bind_elem(vars, &temp_ref(ety, u), env)?;
            let b2 = this.with_guarded_branch(true, |this| this.bool_expr(body, &env3, st));
            if this.expr_unwind {
                return None;
            }
            let other = and(vec![not(eq(temp_ref(ety, u), w.clone())), binders::checked(check, b2)]);
            let several = Expr::new(Ty::Bool, ExprKind::Exists { bind: u, set: src2, body: other });
            let fail = Expr::new(ety, ExprKind::Fail("CHOOSE with several witnesses over a set not in TLC order".into()));
            Some(let_in(bw.into_iter().chain(bs), Expr::new(ety, ExprKind::If(several, fail, w))))
        })
    }

    /// Whether `CHOOSE x \in set : body` has at most one witness whatever
    /// the order of `set`, and its error behavior does not depend on element
    /// order:
    /// - `P(x) /\ \A y \in set : P(y) => y = x` (as in `ChooseOne(S, P)`);
    /// - integer-set extremum forms (`Max`/`Min`) when `set_ir` is statically
    ///   known to contain only integers (`\A y \in set : Cmp(x, y)`,
    ///   `~(\E y \in set : StrictCmp(x, y))`, and their `P(x)`-guarded forms),
    ///   where antisymmetry of `<=` on integers guarantees at most one witness
    ///   and comparisons cannot raise incomparable-type errors.
    pub(super) fn unique_choice(&self, vars: &BoundVars, hir_set: &hir::Expr, set_ir: &Expr, body: &hir::Expr, env: &LEnv) -> bool {
        let BoundVars::Many(ls) = vars else { return false };
        let [x] = ls[..] else { return false };
        if self.hir_volatile(hir_set, env, 0) || !self.hir_order_insensitive_pure(body, env) {
            return false;
        }
        let (body, body_env) = self.peel_call(body, env).unwrap_or_else(|| (body.clone(), env.clone()));
        let int_set = self.is_int_set(set_ir);
        if let H::And(cs) = &*body.kind {
            if let [p, q] = &cs[..] {
                return self.unique_guarded_quant(x, hir_set, env, p, q, &body_env, int_set);
            }
        }
        int_set && self.unique_extremum_quant(x, hir_set, env, &body, &body_env)
    }

    /// Whether `set_ir` is statically guaranteed to contain only integers
    /// (so integer `<`/`<=`/`>`/`>=` are total, effect-free, and antisymmetric
    /// on all elements).
    fn is_int_set(&self, set_ir: &Expr) -> bool {
        if let Some(Shape::Set { elem, .. }) = self.shape_of(set_ir.ty) {
            return matches!(**elem, Shape::Int { .. });
        }
        match &*set_ir.kind {
            ExprKind::Let { body, .. } => self.is_int_set(body),
            ExprKind::IntRange(_, _) => true,
            ExprKind::ValOp { op: B::DotDot, .. } => !self.ip.is_builtin_overridden(B::DotDot),
            ExprKind::Const(Value::Interval(_, _)) => true,
            ExprKind::Const(Value::Set(es)) => es.iter().all(|v| matches!(v, Value::Int(_))),
            _ => false,
        }
    }

    /// Match guarded uniqueness forms:
    /// - `P(x) /\ \A y \in set : P(y) => (y = x | Cmp(x, y))`
    /// - `P(x) /\ ~(\E y \in set : P(y) /\ StrictCmp(x, y))` (integer sets)
    #[allow(clippy::too_many_arguments)]
    fn unique_guarded_quant(
        &self,
        x: LocalId,
        hir_set: &hir::Expr,
        set_env: &LEnv,
        p: &hir::Expr,
        q: &hir::Expr,
        body_env: &LEnv,
        int_set: bool,
    ) -> bool {
        let (q, q_env) = self.peel_call(q, body_env).unwrap_or_else(|| (q.clone(), body_env.clone()));
        match &*q.kind {
            H::Quant { kind: QuantKind::Forall, bounds, body: qb } => {
                let [hir::Bound { vars: BoundVars::Many(ys), set: set2 }] = &bounds[..] else { return false };
                let [y] = ys[..] else { return false };
                if x == y || !self.same_hir(hir_set, set_env, set2, &q_env, None, 8) {
                    return false;
                }
                let (qb, qb_env) = self.peel_call(qb, &q_env).unwrap_or_else(|| (qb.clone(), q_env.clone()));
                let H::Builtin { op: B::Implies, args } = &*qb.kind else { return false };
                if self.ip.is_builtin_overridden(B::Implies) || !self.same_hir(p, body_env, &args[0], &qb_env, Some((x, y)), 8) {
                    return false;
                }
                self.is_eq_xy(&args[1], &qb_env, x, y) || (int_set && self.is_extremum_cmp(&args[1], &qb_env, x, y))
            }
            H::Builtin { op: B::Not, args } if int_set && args.len() == 1 && !self.ip.is_builtin_overridden(B::Not) => {
                let (inner, inner_env) = self.peel_call(&args[0], &q_env).unwrap_or_else(|| (args[0].clone(), q_env.clone()));
                let H::Quant { kind: QuantKind::Exists, bounds, body: qb } = &*inner.kind else { return false };
                let [hir::Bound { vars: BoundVars::Many(ys), set: set2 }] = &bounds[..] else { return false };
                let [y] = ys[..] else { return false };
                if x == y || !self.same_hir(hir_set, set_env, set2, &inner_env, None, 8) {
                    return false;
                }
                let (qb, qb_env) = self.peel_call(qb, &inner_env).unwrap_or_else(|| (qb.clone(), inner_env.clone()));
                let H::And(ecs) = &*qb.kind else { return false };
                // Require `P(y)` first so it is evaluated on every `y \in set`
                // (avoiding short-circuiting `P(y)` errors behind `StrictCmp`).
                let [py, cmp] = &ecs[..] else { return false };
                self.same_hir(p, body_env, py, &qb_env, Some((x, y)), 8) && self.is_strict_extremum_cmp(cmp, &qb_env, x, y)
            }
            _ => false,
        }
    }

    /// Match unguarded integer extremum forms:
    /// - `\A y \in set : Cmp(x, y)`
    /// - `~(\E y \in set : StrictCmp(x, y))`
    fn unique_extremum_quant(&self, x: LocalId, hir_set: &hir::Expr, set_env: &LEnv, q: &hir::Expr, q_env: &LEnv) -> bool {
        match &*q.kind {
            H::Quant { kind: QuantKind::Forall, bounds, body: qb } => {
                let [hir::Bound { vars: BoundVars::Many(ys), set: set2 }] = &bounds[..] else { return false };
                let [y] = ys[..] else { return false };
                x != y && self.same_hir(hir_set, set_env, set2, q_env, None, 8) && self.is_extremum_cmp(qb, q_env, x, y)
            }
            H::Builtin { op: B::Not, args } if args.len() == 1 && !self.ip.is_builtin_overridden(B::Not) => {
                let (inner, inner_env) = self.peel_call(&args[0], q_env).unwrap_or_else(|| (args[0].clone(), q_env.clone()));
                let H::Quant { kind: QuantKind::Exists, bounds, body: qb } = &*inner.kind else { return false };
                let [hir::Bound { vars: BoundVars::Many(ys), set: set2 }] = &bounds[..] else { return false };
                let [y] = ys[..] else { return false };
                x != y && self.same_hir(hir_set, set_env, set2, &inner_env, None, 8) && self.is_strict_extremum_cmp(qb, &inner_env, x, y)
            }
            _ => false,
        }
    }

    fn is_eq_xy(&self, e: &hir::Expr, env: &LEnv, x: LocalId, y: LocalId) -> bool {
        let (e, env) = self.peel_call(e, env).unwrap_or_else(|| (e.clone(), env.clone()));
        match &*e.kind {
            H::Builtin { op: B::Eq, args } if args.len() == 2 => {
                !self.ip.is_builtin_overridden(B::Eq) && self.is_pair_xy(&args[0], &args[1], &env, x, y)
            }
            _ => false,
        }
    }

    fn is_extremum_cmp(&self, e: &hir::Expr, env: &LEnv, x: LocalId, y: LocalId) -> bool {
        let (e, env) = self.peel_call(e, env).unwrap_or_else(|| (e.clone(), env.clone()));
        match &*e.kind {
            H::Builtin { op: op @ (B::Le | B::Ge), args } if args.len() == 2 => {
                !self.ip.is_builtin_overridden(*op) && self.is_pair_xy(&args[0], &args[1], &env, x, y)
            }
            H::Builtin { op: B::Not, args } if args.len() == 1 => {
                !self.ip.is_builtin_overridden(B::Not) && self.is_strict_extremum_cmp(&args[0], &env, x, y)
            }
            _ => false,
        }
    }

    fn is_strict_extremum_cmp(&self, e: &hir::Expr, env: &LEnv, x: LocalId, y: LocalId) -> bool {
        let (e, env) = self.peel_call(e, env).unwrap_or_else(|| (e.clone(), env.clone()));
        match &*e.kind {
            H::Builtin { op: op @ (B::Lt | B::Gt), args } if args.len() == 2 => {
                !self.ip.is_builtin_overridden(*op) && self.is_pair_xy(&args[0], &args[1], &env, x, y)
            }
            _ => false,
        }
    }

    fn is_pair_xy(&self, a: &hir::Expr, b: &hir::Expr, env: &LEnv, x: LocalId, y: LocalId) -> bool {
        (self.is_bound_local(a, y, env) && self.is_bound_local(b, x, env))
            || (self.is_bound_local(a, x, env) && self.is_bound_local(b, y, env))
    }

    /// Structural equality of two expressions of a few simple kinds, peeling
    /// `LBind::Thunk` locals up to `depth` steps, where `a` may use local `x`
    /// where `b` uses `y` (`rename`); false for anything else.
    fn same_hir(&self, a: &hir::Expr, env_a: &LEnv, b: &hir::Expr, env_b: &LEnv, rename: Option<(LocalId, LocalId)>, depth: usize) -> bool {
        if rename.is_none() && Arc::ptr_eq(&a.kind, &b.kind) && Arc::ptr_eq(&env_a.binds, &env_b.binds) {
            return true;
        }
        let is_ren_a = |l: LocalId| rename.is_some_and(|(x, _)| l == x);
        let is_ren_b = |m: LocalId| rename.is_some_and(|(_, y)| m == y);
        if let (H::Local(l), H::Local(m)) = (&*a.kind, &*b.kind) {
            if let Some((x, y)) = rename {
                if *l == x && *m == y {
                    return true;
                }
            }
            if !is_ren_a(*l) && !is_ren_b(*m) && l == m && self.same_local_binding(*l, env_a, env_b) {
                return true;
            }
        }
        if depth > 0 {
            if let H::Local(l) = &*a.kind {
                if !is_ren_a(*l) {
                    if let Some(LBind::Thunk(t, tenv)) = env_a.lookup(*l, &self.ip.prog) {
                        return self.same_hir(&t, &tenv, b, env_b, rename, depth - 1);
                    }
                }
            }
            if let H::Local(m) = &*b.kind {
                if !is_ren_b(*m) {
                    if let Some(LBind::Thunk(t, tenv)) = env_b.lookup(*m, &self.ip.prog) {
                        return self.same_hir(a, env_a, &t, &tenv, rename, depth - 1);
                    }
                }
            }
        }
        let all = |xs: &[hir::Expr], ys: &[hir::Expr]| {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.same_hir(x, env_a, y, env_b, rename, depth))
        };
        match (&*a.kind, &*b.kind) {
            (H::Local(l), H::Local(m)) => match rename {
                Some((x, y)) if *l == x || *m == y => *l == x && *m == y,
                _ => l == m && self.same_local_binding(*l, env_a, env_b),
            },
            (H::Var(v), H::Var(w)) => v == w,
            (H::Const(c), H::Const(d)) => c == d,
            (H::Num(n), H::Num(m)) => n == m,
            (H::Str(s), H::Str(t)) => s == t,
            (H::Bool(p), H::Bool(q)) => p == q,
            (H::Apply { op, args }, H::Apply { op: op2, args: args2 }) => {
                op == op2 && (!matches!(op, OpRef::Param(_)) || Arc::ptr_eq(&env_a.binds, &env_b.binds)) && all(args, args2)
            }
            (H::Builtin { op, args }, H::Builtin { op: op2, args: args2 }) => op == op2 && all(args, args2),
            (H::FnApp { func, args }, H::FnApp { func: f2, args: args2 }) => {
                self.same_hir(func, env_a, f2, env_b, rename, depth) && all(args, args2)
            }
            (H::Tuple(xs), H::Tuple(ys)) | (H::And(xs), H::And(ys)) | (H::Or(xs), H::Or(ys)) | (H::SetEnum(xs), H::SetEnum(ys)) => {
                all(xs, ys)
            }
            (H::Field { record, field }, H::Field { record: r2, field: f2 }) => {
                field == f2 && self.same_hir(record, env_a, r2, env_b, rename, depth)
            }
            _ => false,
        }
    }

    fn same_local_binding(&self, l: LocalId, env_a: &LEnv, env_b: &LEnv) -> bool {
        if Arc::ptr_eq(&env_a.binds, &env_b.binds) {
            return true;
        }
        match (env_a.lookup(l, &self.ip.prog), env_b.lookup(l, &self.ip.prog)) {
            (None, None) => true,
            (Some(LBind::Ir(e1)), Some(LBind::Ir(e2))) => match (&*e1.kind, &*e2.kind) {
                (ExprKind::Temp(t1), ExprKind::Temp(t2)) => t1 == t2 && e1.ty == e2.ty,
                (ExprKind::Const(v1), ExprKind::Const(v2)) => v1 == v2 && e1.ty == e2.ty,
                _ => false,
            },
            (Some(LBind::Thunk(t1, e1)), Some(LBind::Thunk(t2, e2))) => {
                Arc::ptr_eq(&t1.kind, &t2.kind) && Arc::ptr_eq(&e1.binds, &e2.binds)
            }
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn choose_def<'a>(model: &'a tlx_eval::InterpModel, name: &str) -> (&'a BoundVars, &'a hir::Expr, &'a hir::Expr, Option<LocalId>) {
        let def = model.ip.prog.defs.iter().find(|d| d.name.as_ref() == name).expect("def");
        let DefKind::Op(body) = &def.kind else { panic!("expected Op for {name}") };
        let H::Choose { vars, set: Some(set), body } = &*body.kind else { panic!("expected Choose for {name}") };
        (vars, set, body, def.params.first().copied())
    }

    #[test]
    fn unique_choice_recognizes_integer_extremum_forms_and_rejects_unsafe_cases() {
        let src = tlx_testkit::module(
            "UniqueChoiceUnit",
            r#"EXTENDS Integers
VARIABLES S, T
IsMax(x, U) == \A y \in U : y <= x
MaxLe(U) == CHOOSE x \in U : \A y \in U : y <= x
MaxGe(U) == CHOOSE x \in U : \A y \in U : x >= y
MaxNotGt(U) == CHOOSE x \in U : \A y \in U : ~(y > x)
MaxNotLt(U) == CHOOSE x \in U : \A y \in U : ~(x < y)
MaxNotExGt(U) == CHOOSE x \in U : ~(\E y \in U : y > x)
MaxNotExLt(U) == CHOOSE x \in U : ~(\E y \in U : x < y)
MaxHelper(U) == CHOOSE x \in U : IsMax(x, U)
MaxGuarded(U) == CHOOSE x \in U : (x % 2 = 1) /\ \A y \in U : (y % 2 = 1) => y <= x
MaxGuardedNotEx(U) == CHOOSE x \in U : (x % 2 = 1) /\ ~(\E y \in U : (y % 2 = 1) /\ y > x)
MaxBadGuardOrder(U) == CHOOSE x \in U : (x % 2 = 1) /\ ~(\E y \in U : y > x /\ (y % 2 = 1))
MinLe(U) == CHOOSE x \in U : \A y \in U : x <= y
MinGe(U) == CHOOSE x \in U : \A y \in U : y >= x
MinNotGt(U) == CHOOSE x \in U : \A y \in U : ~(x > y)
MinNotLt(U) == CHOOSE x \in U : \A y \in U : ~(y < x)
MinNotExLt(U) == CHOOSE x \in U : ~(\E y \in U : y < x)
MinNotExGt(U) == CHOOSE x \in U : ~(\E y \in U : x > y)
NotUnique(U) == CHOOSE x \in U : x > 0
MismatchedSet == CHOOSE x \in S : \A y \in T : y <= x
ChooseOneParam(U) == CHOOSE x \in U : (x = 1) /\ \A y \in U : (y = 1) => y = x
Init == S = {1, 2} /\ T = {1, 2}
Next == UNCHANGED <<S, T>>
"#,
        );
        let model = tlx_testkit::spec::load(&src, "INIT Init\nNEXT Next\n");
        let int_set_shape =
            Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 5 }), max_card: 5, witness: tlx_layout::SetWitness::Enumerated };
        let empty_int_set =
            Shape::Set { elem: Box::new(Shape::Int { lo: 1, hi: 0 }), max_card: 0, witness: tlx_layout::SetWitness::Enumerated };
        let hetero_set = Shape::Set {
            elem: Box::new(Shape::Union(
                vec![Shape::Int { lo: 1, hi: 2 }, Shape::Atom(vec![Value::Str(tlx_value::Sym::new("a"))].into())].into(),
            )),
            max_card: 2,
            witness: tlx_layout::SetWitness::Enumerated,
        };
        let atom_set = Shape::Set {
            elem: Box::new(Shape::Atom(vec![Value::Str(tlx_value::Sym::new("a"))].into())),
            max_card: 1,
            witness: tlx_layout::SetWitness::Enumerated,
        };
        let layout = Arc::new(tlx_layout::Layout::new(vec![int_set_shape.clone(), int_set_shape.clone()]));
        let mut lw = Lowerer::with_typing(&model.ip, Typing::new(layout));
        let int_sid = lw.sid(&int_set_shape);
        let empty_int_sid = lw.sid(&empty_int_set);
        let hetero_sid = lw.sid(&hetero_set);
        let atom_sid = lw.sid(&atom_set);
        let int_ir = Expr::new(Ty::Enc(int_sid), ExprKind::Var(0));
        let empty_int_ir = Expr::new(Ty::Enc(empty_int_sid), ExprKind::Var(0));
        let range_ir = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), int_lit(5)));
        let hetero_ir = Expr::new(Ty::Enc(hetero_sid), ExprKind::Var(0));
        let atom_ir = Expr::new(Ty::Enc(atom_sid), ExprKind::Var(0));

        let var_s = hir::Expr::new(H::Var(tlx_sema::hir::VarId(0)), Default::default());
        let base_env = LEnv::new(Env::default());
        let check = |name: &str, set_ir: &Expr| {
            let (vars, set, body, param) = choose_def(&model, name);
            let env = match param {
                Some(p) => base_env.bind(p, LBind::Thunk(var_s.clone(), base_env.clone())),
                None => base_env.clone(),
            };
            lw.unique_choice(vars, set, set_ir, body, &env)
        };

        for pos in [
            "MaxLe",
            "MaxGe",
            "MaxNotGt",
            "MaxNotLt",
            "MaxNotExGt",
            "MaxNotExLt",
            "MaxHelper",
            "MaxGuarded",
            "MaxGuardedNotEx",
            "MinLe",
            "MinGe",
            "MinNotGt",
            "MinNotLt",
            "MinNotExLt",
            "MinNotExGt",
        ] {
            assert!(check(pos, &int_ir), "{pos} should be unique on Int set");
            assert!(check(pos, &empty_int_ir), "{pos} should be unique on empty Int set");
            assert!(check(pos, &range_ir), "{pos} should be unique on IntRange");
            assert!(!check(pos, &hetero_ir), "{pos} must NOT be unique on heterogeneous Union([Int, Atom]) set");
            assert!(!check(pos, &atom_ir), "{pos} must NOT be unique on Atom set");
        }

        // `ChooseOne` with thunk parameter works regardless of element type.
        assert!(check("ChooseOneParam", &hetero_ir));
        assert!(check("ChooseOneParam", &atom_ir));

        // Negative controls: reversed guarded `\E`, non-extremum predicate, mismatched set.
        assert!(!check("MaxBadGuardOrder", &int_ir));
        assert!(!check("NotUnique", &int_ir));
        assert!(!check("MismatchedSet", &int_ir));
    }
}

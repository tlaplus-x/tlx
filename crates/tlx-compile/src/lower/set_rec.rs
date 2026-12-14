//! Structural set recursion lowered to an integer fold.
//!
//! The sum idiom of specifications that do not use the Folds module,
//!
//! ```tla
//! Sum(S, f) == LET RECURSIVE S2(_)
//!                  S2(T) == IF T = {} THEN 0
//!                           ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
//!              IN S2(S)
//! ```
//!
//! visits every element of `T` once. The general path unrolls it
//! `RECURSION_UNROLL` levels and leaves the rest of the set to the
//! interpreter, which boxes the sum and, through region widening, every
//! quantifier around it, so the action runs on the host. For addends of one
//! sign it is the integer `Fold` that `FoldSet` lowers to (`lower/fold.rs`):
//! no partial sum can overflow before the total does. The fold visits the
//! elements in TLC's order, the order `CHOOSE y \in T : TRUE` takes them, so
//! an error in an addend is the one TLC reports first.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefId, DefKind, ExprKind as H, LocalId, OpRef};

use super::*;

impl Lowerer<'_> {
    /// The application `d(arg)` of a structural set sum, lowered to a `Fold`
    /// over the encoded set `arg`; `None` keeps the general path.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn set_rec_call(
        &mut self,
        d: DefId,
        params: &[LocalId],
        body: &hir::Expr,
        base: &LEnv,
        args: &[hir::Expr],
        env: &LEnv,
        st: &St,
        into: Option<ShapeId>,
    ) -> Option<Expr> {
        // A primed context reads `x` through the prime, not the LET cache.
        if into.is_some() || self.primed || !self.ip.is_recursive(d) || self.ip.is_action_level(d) {
            return None;
        }
        let ([p], [arg]) = (params, args) else { return None };
        if self.ip.prog.locals[p.idx()].arity > 0 {
            return None;
        }
        // Only the standard operators: the lowerer never specializes an
        // overridden builtin (`lower/typed.rs`).
        if [B::Plus, B::SetMinus, B::Eq, B::Neq].into_iter().any(|op| self.ip.is_builtin_overridden(op)) {
            return None;
        }
        // Constant applications are unrolled and folded by the general path.
        if self.const_driven_call(args, env) {
            return None;
        }
        if self.hir_volatile(body, base, 0) || self.hir_volatile(arg, env, 0) {
            return None;
        }
        let (x_def, addend) = match_set_sum(body, d, *p, &self.ip.prog)?;
        let mark = self.frame.snapshot();
        let out = self.set_rec_attempt(x_def, &addend, base, arg, env, st);
        if out.is_none() {
            self.frame.restore(mark);
        }
        out
    }

    fn set_rec_attempt(&mut self, x_def: DefId, addend: &hir::Expr, base: &LEnv, arg: &hir::Expr, env: &LEnv, st: &St) -> Option<Expr> {
        let s = self.expr(arg, env, st);
        let s = self.set_operand(s);
        if self.is_ref(s.ty) || !matches!(self.shape_of(s.ty), Some(Shape::Set { .. })) {
            return None;
        }
        let (src, ety) = self.typed_iter_in(s, false);
        if !src.is_typed_source() {
            return None;
        }
        let t = self.iter_temp(ety, &src);
        // `x` is the element: bound where the LET cache of `x` is looked up.
        let env2 = base.bind(tlx_eval::env::let_cache_key(x_def), LBind::Ir(temp_ref(ety, t)));
        let g = self.expr(addend, &env2, st);
        let g = self.as_int(g).ok()?;
        let (lo, hi) = self.int_range(&g)?;
        if !(lo >= 0 || hi <= 0) {
            return None;
        }
        Some(Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: t, set: src, body: g }))
    }
}

/// `IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN G + d(T \ {x})`
/// (or `d(T \ {x}) + G`, or the test negated with the branches swapped):
/// the definition of `x` and the addend `G`, which reads `T` only through
/// `x` and does not call `d`.
fn match_set_sum(body: &hir::Expr, d: DefId, p: LocalId, prog: &tlx_sema::Program) -> Option<(DefId, hir::Expr)> {
    let H::If { cond, then, els } = &*body.kind else { return None };
    let (zero, step) = match empty_set_test(cond, p)? {
        true => (then, els),
        false => (els, then),
    };
    if !matches!(&*zero.kind, H::Num(0)) {
        return None;
    }
    let H::Let { defs, body: step } = &*step.kind else { return None };
    let [x_def] = defs.as_slice() else { return None };
    let xd = &prog.defs[x_def.idx()];
    if !xd.params.is_empty() {
        return None;
    }
    let DefKind::Op(choose) = &xd.kind else { return None };
    let H::Choose { vars: hir::BoundVars::Many(vs), set: Some(set), body: pred } = &*choose.kind else { return None };
    if vs.len() != 1 || !is_param(set, p) || !matches!(&*pred.kind, H::Bool(true)) {
        return None;
    }
    let H::Builtin { op: B::Plus, args } = &*step.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let addend = if is_step_call(b, d, p, *x_def) {
        a
    } else if is_step_call(a, d, p, *x_def) {
        b
    } else {
        return None;
    };
    (!mentions(addend, p, d)).then(|| (*x_def, addend.clone()))
}

/// `Some(true)` for `T = {}` / `{} = T`, `Some(false)` for `T # {}` / `{} # T`.
fn empty_set_test(e: &hir::Expr, p: LocalId) -> Option<bool> {
    let H::Builtin { op, args } = &*e.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let empty = |x: &hir::Expr| matches!(&*x.kind, H::SetEnum(es) if es.is_empty());
    if !(is_param(a, p) && empty(b) || is_param(b, p) && empty(a)) {
        return None;
    }
    match op {
        B::Eq => Some(true),
        B::Neq => Some(false),
        _ => None,
    }
}

/// Whether `e` is `d(T \ {x})`.
fn is_step_call(e: &hir::Expr, d: DefId, p: LocalId, x_def: DefId) -> bool {
    let H::Apply { op: OpRef::Def(f), args } = &*e.kind else { return false };
    let [arg] = args.as_slice() else { return false };
    let H::Builtin { op: B::SetMinus, args: sm } = &*arg.kind else { return false };
    let [t, single] = sm.as_slice() else { return false };
    let H::SetEnum(es) = &*single.kind else { return false };
    *f == d
        && is_param(t, p)
        && matches!(es.as_slice(), [x] if matches!(&*x.kind, H::Apply { op: OpRef::Def(xd), args } if *xd == x_def && args.is_empty()))
}

fn is_param(e: &hir::Expr, p: LocalId) -> bool {
    matches!(&*e.kind, H::Local(l) if *l == p)
}

/// Whether `e` reads parameter `p` or refers to definition `d`.
fn mentions(e: &hir::Expr, p: LocalId, d: DefId) -> bool {
    match &*e.kind {
        H::Local(l) if *l == p => return true,
        H::Apply { op: OpRef::Def(x), .. } | H::OpArg(OpRef::Def(x)) if *x == d => return true,
        _ => {}
    }
    let mut found = false;
    tlx_sema::visit::children(e, &mut |c| found = found || mentions(c, p, d));
    found
}

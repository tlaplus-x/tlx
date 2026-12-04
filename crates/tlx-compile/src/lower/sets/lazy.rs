//! Syntactic eager-set and lazy-preservation analysis for set lowering.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H};

use super::super::*;

/// Traversal budget for syntactic eager-set / lazy-preservation checks.
pub(in crate::lower) const EAGER_DEPTH: usize = 8;

fn is_eager_set_depth(v: &Value, levels: usize) -> bool {
    levels == 0 || v.enum_elements().is_some_and(|es| es.iter().all(|x| is_eager_set_depth(x, levels - 1)))
}

fn shape_may_hold_set(s: &Shape) -> bool {
    let mut found = matches!(s, Shape::Set { .. } | Shape::Dyn | Shape::Ref(_));
    if !found {
        s.for_each_child(|c| found |= shape_may_hold_set(c));
    }
    found
}

fn value_has_lazy_or_interval(v: &Value) -> bool {
    match v {
        Value::Interval(..) | Value::LazySet(_) | Value::LazyFcn(_) => true,
        Value::Set(es) | Value::Tuple(es) => es.iter().any(value_has_lazy_or_interval),
        Value::Record(fs) => fs.iter().any(|(_, x)| value_has_lazy_or_interval(x)),
        Value::Fcn(ps, _) => ps.iter().any(|(k, x)| value_has_lazy_or_interval(k) || value_has_lazy_or_interval(x)),
        _ => false,
    }
}

impl Lowerer<'_> {
    /// Whether `e` syntactically evaluates to an eager `Value::Set` on every
    /// path within `depth` steps (returning `false` when the budget expires,
    /// e.g. on recursive operators).
    pub(in crate::lower) fn constructs_eager_set(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        self.constructs_eager_levels(e, env, 1, depth)
    }

    /// Whether `e` evaluates to `levels` nested sets with `enum_elements()`
    /// (for `levels == 1`, a top-level `Value::Set`; each unary `UNION` adds a
    /// required eager-set level, matching `tlx_value::ops::big_union`).
    fn constructs_eager_levels(&self, e: &hir::Expr, env: &LEnv, levels: usize, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        if let Some(v) = self.const_value(e, env) {
            return (levels > 1 || matches!(v, Value::Set(_))) && is_eager_set_depth(&v, levels) && !typed::has_non_reducible_lazy_set(&v);
        }
        let (p, penv) = self.peel(e, env).unwrap_or_else(|| (e.clone(), env.clone()));
        match &*p.kind {
            H::SetEnum(es) => levels == 1 || es.iter().all(|x| self.constructs_eager_levels(x, &penv, levels - 1, depth - 1)),
            H::SetMap { expr: f, .. } => levels == 1 || self.constructs_eager_levels(f, &penv, levels - 1, depth - 1),
            H::Builtin { op: B::Union, args } if !self.ip.is_builtin_overridden(B::Union) => {
                self.constructs_eager_levels(&args[0], &penv, levels + 1, depth - 1)
            }
            H::SetFilter { bound, .. } => {
                (levels == 1
                    && (self
                        .const_value(&bound.set, &penv)
                        .is_some_and(|v| tlx_value::ops::is_reducible(&v) && !typed::has_non_reducible_lazy_set(&v))
                        || (matches!(&*bound.set.kind, H::Builtin { op: B::DotDot, .. }) && !self.ip.is_builtin_overridden(B::DotDot))))
                    || self.constructs_eager_levels(&bound.set, &penv, levels, depth - 1)
            }
            H::If { then, els, .. } => {
                self.constructs_eager_levels(then, &penv, levels, depth - 1) && self.constructs_eager_levels(els, &penv, levels, depth - 1)
            }
            H::Case { arms, other } => {
                arms.iter().all(|(_, v)| self.constructs_eager_levels(v, &penv, levels, depth - 1))
                    && other.as_ref().is_none_or(|o| self.constructs_eager_levels(o, &penv, levels, depth - 1))
            }
            H::Let { body, .. } => self.constructs_eager_levels(body, &penv, levels, depth - 1),
            H::Apply { op: hir::OpRef::Def(d), args } if !args.is_empty() => {
                self.def_target(*d, &penv).is_some_and(|(_, body, base, _)| self.constructs_eager_levels(&body, &base, levels, depth - 1))
            }
            _ => false,
        }
    }

    /// Whether building `e` into `shape` via `expr_into` / `ref_expr` is
    /// guaranteed not to normalize any nested or top-level non-reducible
    /// `LazySet` into `Value::Set`.
    pub(in crate::lower) fn preserves_lazy_into(&self, e: &hir::Expr, env: &LEnv, shape: &Shape, depth: usize) -> bool {
        self.preserves_lazy_into_mode(e, env, shape, depth, expr::SetMode::Exact)
    }

    /// Like `preserves_lazy_into`, parameterized by `mode`:
    /// - `SetMode::SetExt` relaxes only the outermost `Shape::Set` container
    ///   (including multiplicity), while every nested element still requires
    ///   `SetMode::Exact` and lazy-domain `SetFilter`s stay out of `expr_into`
    ///   so `typed_filter` enforces predicate totality.
    /// - `SetMode::ActionIter` allows duplicate-free outer `Times` while
    ///   rejecting lazy `UNION`/`\cup` deduplication, lazy-domain `SetFilter`
    ///   materialization, and requiring `SetMode::Exact` for elements.
    pub(in crate::lower) fn preserves_lazy_into_mode(
        &self,
        e: &hir::Expr,
        env: &LEnv,
        shape: &Shape,
        depth: usize,
        mode: expr::SetMode,
    ) -> bool {
        let mut seen = Vec::new();
        self.preserves_lazy_into_in(e, env, shape, depth, mode, &mut seen)
    }

    /// Whether an already-lowered IR expression `x` cannot hold any lazy set
    /// or interval whose representation `target` would lose.
    fn ir_preserves_lazy(&self, x: &Expr, target: &Shape, extensional: bool) -> bool {
        match x.ty {
            Ty::Bool | Ty::Int => true,
            Ty::Enc(xsid) => {
                let xs = self.typing.shape(xsid);
                matches!(target, Shape::Ref(_))
                    || (!xs.has_dynamic_witness()
                        && !tlx_layout::layout::has_ref(xs)
                        && (!matches!(target, Shape::Set { .. }) || matches!(xs, Shape::Set { .. })))
            }
            Ty::Val => match &*x.kind {
                ExprKind::Const(v) => {
                    let ext_set = extensional && matches!(target, Shape::Set { .. });
                    typed::const_preserves_lazy(v, ext_set)
                        && (!matches!(target, Shape::Set { .. }) || ext_set || matches!(v, Value::Set(_)))
                }
                _ => false,
            },
        }
    }

    /// Whether `x` is guaranteed to hold no `LazySet` or `Value::Interval`
    /// anywhere inside it (so any field/element projection or sequence slice
    /// of it is also free of lazy sets and intervals).
    fn ir_free_of_lazy(&self, x: &Expr) -> bool {
        match x.ty {
            Ty::Bool | Ty::Int => true,
            Ty::Enc(xsid) => {
                let xs = self.typing.shape(xsid);
                !xs.has_dynamic_witness() && !tlx_layout::layout::has_ref(xs)
            }
            Ty::Val => matches!(&*x.kind, ExprKind::Const(v) if !value_has_lazy_or_interval(v)),
        }
    }

    /// Whether `e` is guaranteed to evaluate to a value containing no
    /// `LazySet` or `Value::Interval` anywhere inside it.
    fn expr_free_of_lazy(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        if let Some(v) = self.const_value(e, env) {
            return !value_has_lazy_or_interval(&v);
        }
        let (p, penv) = self.peel(e, env).unwrap_or_else(|| (e.clone(), env.clone()));
        match &*p.kind {
            H::Var(v) => {
                !self.primed
                    && self.shape_of(self.var_ty(v.idx())).is_some_and(|vs| !vs.has_dynamic_witness() && !tlx_layout::layout::has_ref(vs))
            }
            H::Local(l) => matches!(penv.lookup(*l, &self.ip.prog), Some(LBind::Ir(x)) if self.ir_free_of_lazy(&x)),
            H::Apply { op: hir::OpRef::Def(d), args } if args.is_empty() && !self.primed => {
                matches!(penv.lookup(tlx_eval::env::let_cache_key(*d), &self.ip.prog), Some(LBind::Ir(x)) if self.ir_free_of_lazy(&x))
            }
            H::At => self.at.as_ref().is_some_and(|x| self.ir_free_of_lazy(x)),
            H::Field { record, .. } | H::FnApp { func: record, .. } => self.expr_free_of_lazy(record, &penv, depth - 1),
            H::Builtin { op: op @ (B::Head | B::Tail | B::SubSeq), args } if !self.ip.is_builtin_overridden(*op) && !args.is_empty() => {
                self.expr_free_of_lazy(&args[0], &penv, depth - 1)
            }
            H::Builtin { op: op @ (B::Concat | B::Append), args } if !self.ip.is_builtin_overridden(*op) && args.len() == 2 => {
                self.expr_free_of_lazy(&args[0], &penv, depth - 1) && self.expr_free_of_lazy(&args[1], &penv, depth - 1)
            }
            H::If { then, els, .. } => self.expr_free_of_lazy(then, &penv, depth - 1) && self.expr_free_of_lazy(els, &penv, depth - 1),
            H::Case { arms, other } => {
                arms.iter().all(|(_, v)| self.expr_free_of_lazy(v, &penv, depth - 1))
                    && other.as_ref().is_none_or(|o| self.expr_free_of_lazy(o, &penv, depth - 1))
            }
            H::Let { body, .. } => self.expr_free_of_lazy(body, &penv, depth - 1),
            _ => false,
        }
    }

    fn preserves_lazy_into_in(
        &self,
        e: &hir::Expr,
        env: &LEnv,
        shape: &Shape,
        depth: usize,
        mode: expr::SetMode,
        seen: &mut Vec<hir::DefId>,
    ) -> bool {
        let extensional = mode.is_extensional();
        if !shape_may_hold_set(shape) {
            return true;
        }
        if depth == 0 {
            return false;
        }
        if let Some(v) = self.const_value(e, env) {
            let ext_set = extensional && matches!(shape, Shape::Set { .. });
            return typed::const_preserves_lazy(&v, ext_set)
                && (!matches!(shape, Shape::Set { .. }) || ext_set || matches!(v, Value::Set(_)));
        }
        let (p, penv) = self.peel(e, env).unwrap_or_else(|| (e.clone(), env.clone()));
        match &*p.kind {
            H::Var(v) => {
                return !self.primed
                    && (matches!(shape, Shape::Ref(_))
                        || matches!(
                            self.shape_of(self.var_ty(v.idx())),
                            Some(vs) if !vs.has_dynamic_witness()
                                && !tlx_layout::layout::has_ref(vs)
                                && (!matches!(shape, Shape::Set { .. }) || matches!(vs, Shape::Set { .. }))
                        ));
            }
            H::Local(l) => {
                if let Some(LBind::Ir(x)) = penv.lookup(*l, &self.ip.prog) {
                    return self.ir_preserves_lazy(&x, shape, extensional);
                }
            }
            H::Apply { op: hir::OpRef::Def(d), args } if args.is_empty() && !self.primed => {
                if let Some(LBind::Ir(x)) = penv.lookup(tlx_eval::env::let_cache_key(*d), &self.ip.prog) {
                    return self.ir_preserves_lazy(&x, shape, extensional);
                }
            }
            H::At => {
                if let Some(at) = &self.at {
                    return self.ir_preserves_lazy(at, shape, extensional);
                }
            }
            H::Field { .. } | H::FnApp { .. } => {
                if self.expr_free_of_lazy(&p, &penv, depth) {
                    return true;
                }
            }
            H::If { then, els, .. } => {
                return self.preserves_lazy_into_in(then, &penv, shape, depth - 1, mode, seen)
                    && self.preserves_lazy_into_in(els, &penv, shape, depth - 1, mode, seen);
            }
            H::Case { arms, other } => {
                return arms.iter().all(|(_, v)| self.preserves_lazy_into_in(v, &penv, shape, depth - 1, mode, seen))
                    && other.as_ref().is_none_or(|o| self.preserves_lazy_into_in(o, &penv, shape, depth - 1, mode, seen));
            }
            H::Let { body, .. } => return self.preserves_lazy_into_in(body, &penv, shape, depth - 1, mode, seen),
            H::Apply { op: hir::OpRef::Def(d), args } if !args.is_empty() => {
                let def = self.ip.redirect_def(*d);
                if seen.contains(&def) {
                    return mode == expr::SetMode::SetExt && matches!(shape, Shape::Set { elem, .. } if !shape_may_hold_set(elem));
                }
                return self.def_target(*d, &penv).is_some_and(|(params, body, base, _)| {
                    if params.len() != args.len() {
                        return false;
                    }
                    let mut env2 = base;
                    for (param, arg) in params.iter().zip(args) {
                        if self.ip.prog.locals[param.idx()].arity == 0 {
                            env2 = env2.bind(*param, LBind::Thunk(arg.clone(), penv.clone()));
                        }
                    }
                    seen.push(def);
                    let ok = self.preserves_lazy_into_in(&body, &env2, shape, depth - 1, mode, seen);
                    seen.pop();
                    ok
                });
            }
            _ => {}
        }
        match (&*p.kind, shape) {
            (H::SetEnum(es), Shape::Set { elem, .. }) => {
                es.iter().all(|x| self.preserves_lazy_into_in(x, &penv, elem, depth - 1, expr::SetMode::Exact, seen))
            }
            (H::SetMap { expr: f, .. }, Shape::Set { elem, .. }) => {
                self.preserves_lazy_into_in(f, &penv, elem, depth - 1, expr::SetMode::Exact, seen)
            }
            (H::SetFilter { bound, .. }, Shape::Set { .. }) => {
                // Only filters over provably reducible domains are eager in TLC;
                // lazy-domain filters (`SUBSET`, `\X`, non-reducible constants)
                // fall through to `typed_filter`, which gates materialization on
                // `total_filter_predicate` and otherwise keeps the branch boxed.
                self.const_value(&bound.set, &penv)
                    .is_some_and(|v| tlx_value::ops::is_reducible(&v) && !typed::has_non_reducible_lazy_set(&v))
                    || (matches!(&*bound.set.kind, H::Builtin { op: B::DotDot, .. }) && !self.ip.is_builtin_overridden(B::DotDot))
                    || self.preserves_lazy_into_in(&bound.set, &penv, shape, depth - 1, expr::SetMode::Exact, seen)
            }
            (H::Builtin { op: B::Times, args }, Shape::Set { elem, .. }) if extensional && !self.ip.is_builtin_overridden(B::Times) => {
                let [a, b] = args.as_slice() else { return false };
                matches!(&**elem, Shape::Tuple(parts) if parts.len() == 2
                    && self.preserves_lazy_into_in(a, &penv, &Shape::Set { elem: Box::new(parts[0].clone()), max_card: usize::MAX }, depth - 1, mode, seen)
                    && self.preserves_lazy_into_in(b, &penv, &Shape::Set { elem: Box::new(parts[1].clone()), max_card: usize::MAX }, depth - 1, mode, seen))
            }
            (H::Builtin { op: B::Union, args }, Shape::Set { .. }) if !self.ip.is_builtin_overridden(B::Union) => {
                // Lazy `UNION` preserves enumeration multiplicity (e.g.
                // `UNION {a \X a, a \X b}` in assignment bounds), so only relax
                // inner members under `SetExt` while keeping element witness
                // checks intact.
                if mode == expr::SetMode::SetExt {
                    let (ap, apenv) = self.peel(&args[0], &penv).unwrap_or_else(|| (args[0].clone(), penv.clone()));
                    match &*ap.kind {
                        H::SetEnum(es) => es.iter().all(|x| self.preserves_lazy_into_in(x, &apenv, shape, depth - 1, mode, seen)),
                        H::SetMap { expr: f, .. } => self.preserves_lazy_into_in(f, &apenv, shape, depth - 1, mode, seen),
                        _ => {
                            let outer = Shape::Set { elem: Box::new(shape.clone()), max_card: usize::MAX };
                            self.preserves_lazy_into_in(&args[0], &penv, &outer, depth - 1, expr::SetMode::Exact, seen)
                        }
                    }
                } else {
                    let outer = Shape::Set { elem: Box::new(shape.clone()), max_card: usize::MAX };
                    self.preserves_lazy_into_in(&args[0], &penv, &outer, depth - 1, expr::SetMode::Exact, seen)
                }
            }
            (H::Builtin { op: op @ (B::Cup | B::Cap | B::SetMinus), args }, Shape::Set { .. })
                if !self.ip.is_builtin_overridden(*op) && args.len() == 2 =>
            {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, expr::SetMode::Exact, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, shape, depth - 1, expr::SetMode::Exact, seen)
            }
            (H::Builtin { op: B::Concat, args }, Shape::Seq { .. }) if !self.ip.is_builtin_overridden(B::Concat) && args.len() == 2 => {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, expr::SetMode::Exact, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, shape, depth - 1, expr::SetMode::Exact, seen)
            }
            (H::Builtin { op: op @ (B::SubSeq | B::Tail), args }, Shape::Seq { .. })
                if !self.ip.is_builtin_overridden(*op) && !args.is_empty() =>
            {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, expr::SetMode::Exact, seen)
            }
            (H::Builtin { op: B::Append, args }, Shape::Seq { elem, .. })
                if !self.ip.is_builtin_overridden(B::Append) && args.len() == 2 =>
            {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, expr::SetMode::Exact, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, elem, depth - 1, expr::SetMode::Exact, seen)
            }
            (H::Builtin { op: B::Head, args }, _) if !self.ip.is_builtin_overridden(B::Head) && args.len() == 1 => {
                self.expr_free_of_lazy(&args[0], &penv, depth - 1)
            }
            (H::Record(fields), Shape::Record(fs)) if fields.len() == fs.len() => fs.iter().all(|(name, fshape)| {
                fields
                    .iter()
                    .find(|(n, _)| tlx_value::Sym::new(n) == *name)
                    .is_some_and(|(_, fe)| self.preserves_lazy_into(fe, &penv, fshape, depth - 1))
            }),
            (H::Record(fields), Shape::Union(arms)) => {
                let mut names: Vec<tlx_value::Sym> = fields.iter().map(|(n, _)| tlx_value::Sym::new(n)).collect();
                names.sort();
                arms.iter()
                    .find(|a| matches!(a, Shape::Record(fs) if fs.len() == names.len() && fs.iter().map(|f| f.0).eq(names.iter().copied())))
                    .is_some_and(|arm| self.preserves_lazy_into(&p, &penv, arm, depth - 1))
            }
            (H::Tuple(es), Shape::Tuple(shapes)) if es.len() == shapes.len() => {
                es.iter().zip(shapes.iter()).all(|(x, xs)| self.preserves_lazy_into(x, &penv, xs, depth - 1))
            }
            (H::Tuple(es), Shape::Seq { elem, .. }) => es.iter().all(|x| self.preserves_lazy_into(x, &penv, elem, depth - 1)),
            (H::FnConstruct { body, .. }, Shape::Tuple(shapes)) => {
                shapes.iter().all(|xs| self.preserves_lazy_into(body, &penv, xs, depth - 1))
            }
            (H::FnConstruct { body, .. }, Shape::Seq { elem, .. }) => self.preserves_lazy_into(body, &penv, elem, depth - 1),
            (H::FnConstruct { body, .. }, Shape::Fcn { range, .. }) => self.preserves_lazy_into(body, &penv, range, depth - 1),
            (H::FnConstruct { bounds, body }, Shape::Map { key, range, .. }) => {
                let dom_ok = !shape_may_hold_set(key)
                    || matches!(bounds.as_slice(), [b] if self.preserves_lazy_into(&b.set, &penv, &Shape::Set { elem: key.clone(), max_card: usize::MAX }, depth - 1));
                dom_ok && self.preserves_lazy_into(body, &penv, range, depth - 1)
            }
            (H::Builtin { op: B::ColonGt, args }, Shape::Map { key, range, .. }) if !self.ip.is_builtin_overridden(B::ColonGt) => {
                self.preserves_lazy_into(&args[0], &penv, key, depth - 1) && self.preserves_lazy_into(&args[1], &penv, range, depth - 1)
            }
            (H::Builtin { op: B::AtAt, args }, Shape::Map { .. } | Shape::Fcn { .. }) if !self.ip.is_builtin_overridden(B::AtAt) => {
                self.preserves_lazy_into(&args[0], &penv, shape, depth - 1) && self.preserves_lazy_into(&args[1], &penv, shape, depth - 1)
            }
            (H::Record(fs), Shape::Ref(_)) => fs.iter().all(|(_, fe)| self.preserves_lazy_into(fe, &penv, shape, depth - 1)),
            (H::Tuple(es) | H::SetEnum(es), Shape::Ref(_)) => es.iter().all(|x| self.preserves_lazy_into(x, &penv, shape, depth - 1)),
            (H::Builtin { op: B::ColonGt | B::AtAt, args }, Shape::Ref(_)) => {
                args.iter().all(|x| self.preserves_lazy_into(x, &penv, shape, depth - 1))
            }
            (
                H::At
                | H::Num(_)
                | H::Str(_)
                | H::And(_)
                | H::Or(_)
                | H::Builtin {
                    op:
                        B::Plus
                        | B::Minus
                        | B::Mul
                        | B::Div
                        | B::Mod
                        | B::Pow
                        | B::Gcd
                        | B::Neg
                        | B::Cardinality
                        | B::Len
                        | B::Not
                        | B::Implies
                        | B::Equiv
                        | B::Eq
                        | B::Neq
                        | B::Lt
                        | B::Le
                        | B::Gt
                        | B::Ge
                        | B::In
                        | B::NotIn
                        | B::SubsetEq
                        | B::IsFiniteSet,
                    ..
                },
                Shape::Ref(_),
            ) => true,
            _ => false,
        }
    }
}

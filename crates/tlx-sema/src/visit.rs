//! Generic traversal of HIR expressions.

use std::collections::HashMap;

use crate::hir::*;

/// The direct sub-expressions of an `ExprKind`, shared by `children` and
/// `children_mut` (`$iter` is `iter` / `iter_mut`, `$m` an optional `mut`).
macro_rules! for_each_child {
    ($kind:expr, $f:ident, $iter:ident $(, $m:tt)?) => {
        match $kind {
            ExprKind::Num(_)
            | ExprKind::Decimal(_)
            | ExprKind::Str(_)
            | ExprKind::Bool(_)
            | ExprKind::Var(_)
            | ExprKind::Const(_)
            | ExprKind::Local(_)
            | ExprKind::OpArg(_)
            | ExprKind::CfgLiteral(_)
            | ExprKind::At => {}
            ExprKind::Apply { args, .. } | ExprKind::Builtin { args, .. } => args.$iter().for_each(&mut *$f),
            ExprKind::Lambda { body, .. } => $f(body),
            ExprKind::InstVar { subst, .. } => $f(subst),
            ExprKind::And(es) | ExprKind::Or(es) | ExprKind::SetEnum(es) | ExprKind::Tuple(es) => es.$iter().for_each(&mut *$f),
            ExprKind::Quant { bounds: bs, body, .. } | ExprKind::FnConstruct { bounds: bs, body } => {
                for b in bs.$iter() {
                    $f(&$($m)? b.set);
                }
                $f(body);
            }
            ExprKind::QuantUnbounded { body, .. } | ExprKind::TemporalQuant { body, .. } => $f(body),
            ExprKind::Choose { set, body, .. } => {
                if let Some(s) = set {
                    $f(s);
                }
                $f(body);
            }
            ExprKind::If { cond, then, els } => {
                $f(cond);
                $f(then);
                $f(els);
            }
            ExprKind::Case { arms, other } => {
                for (g, v) in arms {
                    $f(g);
                    $f(v);
                }
                if let Some(o) = other {
                    $f(o);
                }
            }
            ExprKind::Let { body, .. } => $f(body),
            ExprKind::SetFilter { bound, pred } => {
                $f(&$($m)? bound.set);
                $f(pred);
            }
            ExprKind::SetMap { expr, bounds: bs } => {
                for b in bs.$iter() {
                    $f(&$($m)? b.set);
                }
                $f(expr);
            }
            ExprKind::FnApp { func, args } => {
                $f(func);
                args.$iter().for_each(&mut *$f);
            }
            ExprKind::FnSet { domain, range } => {
                $f(domain);
                $f(range);
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => fs.$iter().for_each(|(_, v)| $f(v)),
            ExprKind::Field { record, .. } => $f(record),
            ExprKind::Except { base, updates } => {
                $f(base);
                for (keys, v) in updates {
                    for k in keys {
                        if let ExceptKey::Index(ix) = k {
                            ix.$iter().for_each(&mut *$f);
                        }
                    }
                    $f(v);
                }
            }
            ExprKind::BoxAction { action, sub } | ExprKind::AngleAction { action, sub } => {
                $f(action);
                $f(sub);
            }
            ExprKind::Fairness { sub, action, enabled, .. } => {
                $f(sub);
                $f(action);
                if let Some(x) = enabled {
                    $f(x);
                }
            }
        }
    };
}

/// Call `f` on every direct sub-expression of `e`.
pub fn children_mut(e: &mut Expr, f: &mut impl FnMut(&mut Expr)) {
    for_each_child!(std::sync::Arc::make_mut(&mut e.kind), f, iter_mut, mut)
}

/// Call `f` on every direct sub-expression of `e` (read-only).
pub fn children(e: &Expr, f: &mut impl FnMut(&Expr)) {
    for_each_child!(&*e.kind, f, iter)
}

/// Binder-scoped direct-child traversal shared by `for_each_scoped_child` and
/// `for_each_scoped_child_mut`. Extends `shadowed` with each binding form's
/// locals only while visiting its scope, and short-circuits once `$f` returns
/// `false`.
macro_rules! for_each_scoped_child_impl {
    ($kind:expr, $shadowed:expr, $f:expr, $iter:ident $(, $m:tt)?) => {{
        match $kind {
            ExprKind::Quant { bounds, body, .. } | ExprKind::FnConstruct { bounds, body } => {
                let mark = $shadowed.len();
                let mut ok = true;
                for b in bounds.$iter() {
                    if !$f(&$($m)? b.set, $shadowed) {
                        ok = false;
                        break;
                    }
                    $shadowed.extend_from_slice(b.vars.locals());
                }
                if ok {
                    ok = $f(body, $shadowed);
                }
                $shadowed.truncate(mark);
                ok
            }
            ExprKind::SetMap { expr, bounds } => {
                let mark = $shadowed.len();
                let mut ok = true;
                for b in bounds.$iter() {
                    if !$f(&$($m)? b.set, $shadowed) {
                        ok = false;
                        break;
                    }
                    $shadowed.extend_from_slice(b.vars.locals());
                }
                if ok {
                    ok = $f(expr, $shadowed);
                }
                $shadowed.truncate(mark);
                ok
            }
            ExprKind::SetFilter { bound, pred } => {
                if !$f(&$($m)? bound.set, $shadowed) {
                    return false;
                }
                let mark = $shadowed.len();
                $shadowed.extend_from_slice(bound.vars.locals());
                let ok = $f(pred, $shadowed);
                $shadowed.truncate(mark);
                ok
            }
            ExprKind::Choose { vars, set, body } => {
                if let Some(s) = set {
                    if !$f(s, $shadowed) {
                        return false;
                    }
                }
                let mark = $shadowed.len();
                $shadowed.extend_from_slice(vars.locals());
                let ok = $f(body, $shadowed);
                $shadowed.truncate(mark);
                ok
            }
            ExprKind::QuantUnbounded { vars, body, .. }
            | ExprKind::TemporalQuant { vars, body, .. }
            | ExprKind::Lambda { params: vars, body } => {
                let mark = $shadowed.len();
                $shadowed.extend_from_slice(vars);
                let ok = $f(body, $shadowed);
                $shadowed.truncate(mark);
                ok
            }
            other => {
                let mut ok = true;
                let step = &mut |c: &$($m)? Expr| {
                    if ok && !$f(c, $shadowed) {
                        ok = false;
                    }
                };
                for_each_child!(other, step, $iter $(, $m)?);
                ok
            }
        }
    }};
}

/// Visit every direct sub-expression of `e` with `shadowed` reflecting any
/// locals bound by `e` around that sub-expression, stopping early when `f`
/// returns `false`.
pub fn for_each_scoped_child(e: &Expr, shadowed: &mut Vec<LocalId>, f: &mut impl FnMut(&Expr, &mut Vec<LocalId>) -> bool) -> bool {
    for_each_scoped_child_impl!(&*e.kind, shadowed, f, iter)
}

/// Mutable twin of [`for_each_scoped_child`].
pub fn for_each_scoped_child_mut(
    e: &mut Expr,
    shadowed: &mut Vec<LocalId>,
    f: &mut impl FnMut(&mut Expr, &mut Vec<LocalId>) -> bool,
) -> bool {
    for_each_scoped_child_impl!(std::sync::Arc::make_mut(&mut e.kind), shadowed, f, iter_mut, mut)
}

/// Outcome of a single rewrite hook during [`try_rewrite_locals`].
pub enum RewriteAction {
    /// Leave the expression in place and continue traversing its children.
    Keep,
    /// Replace the expression with the given one (do not descend into it).
    Replace(Expr),
    /// Abort the rewrite (fail closed).
    Abort,
}

/// Callbacks for [`try_rewrite_locals`], sharing binder-scoped descent and
/// operator-parameter application rewriting across `subst_locals`, spec
/// unfolding, and temporal atom reification.
pub trait LocalRewriter {
    /// Invoked before descending into `e` at nesting `depth` with currently
    /// `shadowed` locals.
    fn pre(&mut self, _e: &Expr, _shadowed: &[LocalId], _depth: usize) -> RewriteAction {
        RewriteAction::Keep
    }

    /// Invoked on `ExprKind::Apply { op: OpRef::Param(l), args }` when `l` is
    /// not in `shadowed`, after `args` have already been rewritten in place.
    fn apply_param(&mut self, _l: LocalId, _args: &mut Vec<Expr>, _span: Span, _shadowed: &[LocalId]) -> RewriteAction {
        RewriteAction::Keep
    }
}

/// Traverse and rewrite `e` in place with binder scoping via `rw`, returning
/// `false` if any hook returns [`RewriteAction::Abort`].
pub fn try_rewrite_locals(e: &mut Expr, shadowed: &mut Vec<LocalId>, depth: usize, rw: &mut impl LocalRewriter) -> bool {
    match rw.pre(e, shadowed, depth) {
        RewriteAction::Replace(next) => {
            *e = next;
            return true;
        }
        RewriteAction::Abort => return false,
        RewriteAction::Keep => {}
    }
    let apply_param = match &*e.kind {
        ExprKind::Apply { op: OpRef::Param(l), .. } if !shadowed.contains(l) => Some(*l),
        _ => None,
    };
    if let Some(l) = apply_param {
        let span = e.span;
        if let ExprKind::Apply { args, .. } = std::sync::Arc::make_mut(&mut e.kind) {
            for a in args.iter_mut() {
                if !try_rewrite_locals(a, shadowed, depth + 1, rw) {
                    return false;
                }
            }
            match rw.apply_param(l, args, span, shadowed) {
                RewriteAction::Replace(next) => *e = next,
                RewriteAction::Abort => return false,
                RewriteAction::Keep => {}
            }
        }
        return true;
    }
    for_each_scoped_child_mut(e, shadowed, &mut |c, sh| try_rewrite_locals(c, sh, depth + 1, rw))
}

/// Replace occurrences of the given locals by expressions (capture-free since
/// every binding site has a unique `LocalId`). LET definition bodies are
/// separate `Def`s and are not rewritten.
pub fn subst_locals(e: &mut Expr, map: &HashMap<LocalId, Expr>) {
    let _ = subst_locals_impl(e, map, 0, None);
}

/// Like [`subst_locals`], failing closed (`false`) if expression nesting
/// exceeds `max_depth`. Returns `true` immediately when `map` is empty.
pub fn subst_locals_bounded(e: &mut Expr, map: &HashMap<LocalId, Expr>, max_depth: usize) -> bool {
    if map.is_empty() {
        return true;
    }
    subst_locals_impl(e, map, 0, Some(max_depth))
}

fn subst_locals_impl(e: &mut Expr, map: &HashMap<LocalId, Expr>, depth: usize, max_depth: Option<usize>) -> bool {
    struct MapRewriter<'a> {
        map: &'a HashMap<LocalId, Expr>,
        max_depth: Option<usize>,
        apply_depths: Vec<usize>,
    }
    impl LocalRewriter for MapRewriter<'_> {
        fn pre(&mut self, e: &Expr, shadowed: &[LocalId], depth: usize) -> RewriteAction {
            if self.max_depth.is_some_and(|limit| depth >= limit) {
                return RewriteAction::Abort;
            }
            match &*e.kind {
                ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) if !shadowed.contains(l) => {
                    self.map.get(l).map_or(RewriteAction::Keep, |r| RewriteAction::Replace(r.clone()))
                }
                ExprKind::Apply { op: OpRef::Param(l), .. } if !shadowed.contains(l) => {
                    if self.max_depth.is_some() {
                        self.apply_depths.push(depth);
                    }
                    RewriteAction::Keep
                }
                _ => RewriteAction::Keep,
            }
        }

        fn apply_param(&mut self, l: LocalId, args: &mut Vec<Expr>, span: Span, _shadowed: &[LocalId]) -> RewriteAction {
            let apply_depth = self.apply_depths.pop().unwrap_or(0);
            let Some(r) = self.map.get(&l) else {
                return RewriteAction::Keep;
            };
            match &*r.kind {
                ExprKind::OpArg(OpRef::Builtin(b)) => {
                    RewriteAction::Replace(Expr::new(ExprKind::Builtin { op: *b, args: std::mem::take(args) }, span))
                }
                ExprKind::OpArg(op) => RewriteAction::Replace(Expr::new(ExprKind::Apply { op: *op, args: std::mem::take(args) }, span)),
                ExprKind::Lambda { params, body } if params.len() == args.len() => {
                    let inner: HashMap<LocalId, Expr> = params.iter().copied().zip(std::mem::take(args)).collect();
                    let mut b = body.clone();
                    if subst_locals_impl(&mut b, &inner, apply_depth + 1, self.max_depth) {
                        RewriteAction::Replace(b)
                    } else {
                        RewriteAction::Abort
                    }
                }
                _ => RewriteAction::Keep,
            }
        }
    }
    try_rewrite_locals(e, &mut Vec::new(), depth, &mut MapRewriter { map, max_depth, apply_depths: Vec::new() })
}

/// Whether `DefId` `d` (or any nested `LET` definition inside it) references a
/// free local or operator parameter matching `pred`. Conservatively returns
/// `true` for unresolved `DefKind::Pending` definitions and breaks cycles via
/// `seen`.
pub fn def_uses_local(prog: &crate::Program, d: DefId, pred: &mut impl FnMut(LocalId) -> bool, seen: &mut Vec<DefId>) -> bool {
    if seen.contains(&d) {
        return false;
    }
    seen.push(d);
    let def = &prog.defs[d.idx()];
    let mut shadowed = def.params.clone();
    let found = match &def.kind {
        DefKind::Op(body) => expr_uses_local(prog, body, pred, &mut shadowed, seen),
        DefKind::Fn { bounds, body } => {
            let mut f = false;
            for b in bounds {
                if expr_uses_local(prog, &b.set, pred, &mut shadowed, seen) {
                    f = true;
                    break;
                }
                shadowed.extend_from_slice(b.vars.locals());
            }
            f || expr_uses_local(prog, body, pred, &mut shadowed, seen)
        }
        DefKind::Pending => true,
    };
    seen.pop();
    found
}

fn expr_uses_local(
    prog: &crate::Program,
    e: &Expr,
    pred: &mut impl FnMut(LocalId) -> bool,
    shadowed: &mut Vec<LocalId>,
    seen: &mut Vec<DefId>,
) -> bool {
    match &*e.kind {
        ExprKind::Local(l) | ExprKind::OpArg(OpRef::Param(l)) => !shadowed.contains(l) && pred(*l),
        ExprKind::Apply { op: OpRef::Param(l), args } => {
            (!shadowed.contains(l) && pred(*l)) || args.iter().any(|a| expr_uses_local(prog, a, pred, shadowed, seen))
        }
        ExprKind::Let { defs, body } => {
            defs.iter().any(|ld| def_uses_local(prog, *ld, pred, seen)) || expr_uses_local(prog, body, pred, shadowed, seen)
        }
        _ => !for_each_scoped_child(e, shadowed, &mut |c, sh| !expr_uses_local(prog, c, pred, sh, seen)),
    }
}

/// Whether any `LET` definition inside `e` (or nested in one) captures a free
/// local or operator parameter matching `pred`.
pub fn let_uses_local(prog: &crate::Program, e: &Expr, pred: &mut impl FnMut(LocalId) -> bool) -> bool {
    fn walk(prog: &crate::Program, e: &Expr, pred: &mut impl FnMut(LocalId) -> bool, seen: &mut Vec<DefId>) -> bool {
        if let ExprKind::Let { defs, .. } = &*e.kind {
            if defs.iter().any(|d| def_uses_local(prog, *d, pred, seen)) {
                return true;
            }
        }
        let mut found = false;
        children(e, &mut |c| {
            if !found && walk(prog, c, pred, seen) {
                found = true;
            }
        });
        found
    }
    walk(prog, e, pred, &mut Vec::new())
}

/// Number of syntactic occurrences of local `l` in `e`, including the bodies
/// and bound domains of `LET` definitions (which `children` does not visit)
/// and conservatively counting a pending (unresolved) definition as one use.
/// Every binding site has a unique `LocalId`, so a syntactic count is exact
/// for a captured enclosing binder.
pub fn local_uses(prog: &crate::Program, e: &Expr, l: LocalId) -> usize {
    let mut n = matches!(&*e.kind, ExprKind::Local(x) if *x == l) as usize;
    if let ExprKind::Let { defs, .. } = &*e.kind {
        for d in defs {
            match &prog.defs[d.idx()].kind {
                DefKind::Op(b) => n += local_uses(prog, b, l),
                // A LET function's body and its bound domains can capture an
                // enclosing binder.
                DefKind::Fn { bounds, body } => {
                    n += bounds.iter().map(|b| local_uses(prog, &b.set, l)).sum::<usize>() + local_uses(prog, body, l);
                }
                // An unresolved body may use anything.
                DefKind::Pending => n += 1,
            }
        }
    }
    children(e, &mut |c| n += local_uses(prog, c, l));
    n
}

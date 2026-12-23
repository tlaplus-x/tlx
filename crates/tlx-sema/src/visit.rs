//! Generic traversal of HIR expressions.

use std::collections::HashMap;

use crate::hir::*;

/// The direct sub-expressions of an `ExprKind`, shared by `children` and
/// `children_mut` (`$iter` is `iter` / `iter_mut`, `$m` an optional `mut`).
macro_rules! for_each_child {
    ($kind:expr, $f:ident, $iter:ident $(, $m:tt)?) => {
        match $kind {
            ExprKind::Num(_)
            | ExprKind::BigNum(_)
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

/// Replace `e` by `next`, preserving `e`'s outer label and label span when
/// `e` was a labelled `LabelNode`.
fn replace_expr(e: &mut Expr, mut next: Expr) {
    if e.labeled {
        next.labeled = true;
        next.span = e.span;
    }
    *e = next;
}

/// Traverse and rewrite `e` in place with binder scoping via `rw`, returning
/// `false` if any hook returns [`RewriteAction::Abort`].
pub fn try_rewrite_locals(e: &mut Expr, shadowed: &mut Vec<LocalId>, depth: usize, rw: &mut impl LocalRewriter) -> bool {
    match rw.pre(e, shadowed, depth) {
        RewriteAction::Replace(next) => {
            replace_expr(e, next);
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
                RewriteAction::Replace(next) => replace_expr(e, next),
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

/// Visit `d`'s body and bound domains (including nested `LET` definitions),
/// calling `visit(Some(e))` on each expression node and `visit(None)` on
/// unresolved `DefKind::Pending`. Stops and returns `true` as soon as `visit`
/// returns `true`. Tracks active `DefId`s in `seen` to guard against cycles.
fn walk_def_with_lets_in(prog: &crate::Program, d: DefId, visit: &mut impl FnMut(Option<&Expr>) -> bool, seen: &mut Vec<DefId>) -> bool {
    if seen.contains(&d) {
        return false;
    }
    seen.push(d);
    let stop = match &prog.defs[d.idx()].kind {
        DefKind::Op(b) => walk_expr_with_lets_in(prog, b, visit, seen),
        // A LET function's body and its bound domains can reference enclosing
        // locals and definitions.
        DefKind::Fn { bounds, body } => {
            bounds.iter().any(|b| walk_expr_with_lets_in(prog, &b.set, visit, seen)) || walk_expr_with_lets_in(prog, body, visit, seen)
        }
        // An unresolved body may use anything.
        DefKind::Pending => visit(None),
    };
    seen.pop();
    stop
}

/// Visit `e` and all direct sub-expressions, plus the bodies and bound domains
/// of nested `LET` definitions (which [`children`] does not visit). Stops and
/// returns `true` as soon as `visit` returns `true`.
fn walk_expr_with_lets_in(prog: &crate::Program, e: &Expr, visit: &mut impl FnMut(Option<&Expr>) -> bool, seen: &mut Vec<DefId>) -> bool {
    if visit(Some(e)) {
        return true;
    }
    if let ExprKind::Let { defs, .. } = &*e.kind {
        for &d in defs {
            if walk_def_with_lets_in(prog, d, visit, seen) {
                return true;
            }
        }
    }
    let mut stop = false;
    children(e, &mut |c| {
        if !stop && walk_expr_with_lets_in(prog, c, visit, seen) {
            stop = true;
        }
    });
    stop
}

/// Whether any expression node in `e` — including the bodies and bound domains
/// of nested `LET` definitions — matches `pred`, conservatively returning
/// `true` for unresolved `DefKind::Pending` and short-circuiting at the first
/// match.
pub fn any_in_expr(prog: &crate::Program, e: &Expr, pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    walk_expr_with_lets_in(prog, e, &mut |node| node.is_none_or(&mut *pred), &mut Vec::new())
}

/// Like [`any_in_expr`], checking definition `d`'s body and bound domains
/// (including nested `LET` definitions and conservative `DefKind::Pending`
/// handling).
pub fn any_in_def(prog: &crate::Program, d: DefId, pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    walk_def_with_lets_in(prog, d, &mut |node| node.is_none_or(&mut *pred), &mut Vec::new())
}

/// Count expression nodes matching `pred` inside a `LET` definition's body
/// and bound domains, conservatively returning `1` for unresolved
/// `DefKind::Pending`.
fn count_in_def(prog: &crate::Program, d: DefId, pred: &mut impl FnMut(&Expr) -> bool) -> usize {
    let mut n = 0;
    walk_def_with_lets_in(
        prog,
        d,
        &mut |node| {
            n += node.is_none_or(&mut *pred) as usize;
            false
        },
        &mut Vec::new(),
    );
    n
}

/// Count expression nodes in `e` matching `pred`, including the bodies and
/// bound domains of nested `LET` definitions (which `children` does not visit).
fn count_in_expr(prog: &crate::Program, e: &Expr, pred: &mut impl FnMut(&Expr) -> bool) -> usize {
    let mut n = 0;
    walk_expr_with_lets_in(
        prog,
        e,
        &mut |node| {
            n += node.is_none_or(&mut *pred) as usize;
            false
        },
        &mut Vec::new(),
    );
    n
}

/// Number of syntactic occurrences of local `l` in `e`, including the bodies
/// and bound domains of `LET` definitions (which `children` does not visit)
/// and conservatively counting a pending (unresolved) definition as one use.
/// Every binding site has a unique `LocalId`, so a syntactic count is exact
/// for a captured enclosing binder.
pub fn local_uses(prog: &crate::Program, e: &Expr, l: LocalId) -> usize {
    count_in_expr(prog, e, &mut |x| matches!(&*x.kind, ExprKind::Local(id) if *id == l))
}

/// Number of syntactic references to 0-ary definition `d` in `e`, including the
/// bodies and bound domains of nested `LET` definitions (which `children` does
/// not visit) and conservatively counting a pending definition as one use.
pub fn zero_ary_def_uses(prog: &crate::Program, e: &Expr, d: DefId) -> usize {
    count_in_expr(prog, e, &mut |x| matches!(&*x.kind, ExprKind::Apply { op: OpRef::Def(id), args } if *id == d && args.is_empty()))
}

/// Like [`zero_ary_def_uses`], counting references to 0-ary definition `d`
/// across the body and bound domains of definition `container` (including
/// nested `LET` definitions and conservative `DefKind::Pending` handling).
pub fn zero_ary_def_uses_in_def(prog: &crate::Program, container: DefId, d: DefId) -> usize {
    count_in_def(prog, container, &mut |x| matches!(&*x.kind, ExprKind::Apply { op: OpRef::Def(id), args } if *id == d && args.is_empty()))
}

/// Number of syntactic references to definition `d` in `e` (`Apply` calls and
/// `OpArg` operator arguments), including the bodies and bound domains of
/// nested `LET` definitions (which `children` does not visit) and
/// conservatively counting a pending definition as one use.
pub fn def_calls(prog: &crate::Program, e: &Expr, d: DefId) -> usize {
    count_in_expr(
        prog,
        e,
        &mut |x| matches!(&*x.kind, ExprKind::Apply { op: OpRef::Def(id), .. } | ExprKind::OpArg(OpRef::Def(id)) if *id == d),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load_prog(name: &str, body: &str) -> crate::Program {
        let src = format!("---- MODULE {name} ----\n{body}\n====\n");
        let dir = tlx_testkit::TempDir::with_spec(&format!("visit-{name}"), &src, "");
        let mut prog = crate::Program::load(&dir.join(format!("{name}.tla")), &[]).expect("load module");
        prog.resolve_all_root();
        prog
    }

    fn find_def<'a>(prog: &'a crate::Program, name: &str) -> (DefId, &'a Expr) {
        let (idx, def) = prog.defs.iter().enumerate().find(|(_, d)| &*d.name == name).expect("definition exists");
        let DefKind::Op(body) = &def.kind else { panic!("expected Op def for {name}") };
        (DefId(idx as u32), body)
    }

    #[test]
    fn zero_ary_def_uses_traverses_nested_let_op_and_fn_defs() {
        let prog = load_prog(
            "VisitLetUses",
            r#"EXTENDS Naturals
Nested(S) ==
    LET w == CHOOSE x \in S : TRUE
    IN LET T == S \ {w}
       IN w \in T
WithFn(S) ==
    LET w == CHOOSE x \in S : TRUE
    IN LET f[y \in {w}] == y + w
       IN f[w]
SiblingFn(S) ==
    LET w == CHOOSE x \in S : TRUE
        f[y \in {w}] == y + w
    IN f[w]
"#,
        );
        // Nested 2-LET (ApaFoldSet shape): `w` appears once in `T`'s def and once in `w \in T`.
        let (_, nested_body) = find_def(&prog, "Nested");
        let ExprKind::Let { defs, body } = &*nested_body.kind else { panic!("expected Let") };
        assert_eq!(zero_ary_def_uses(&prog, body, defs[0]), 2);

        // Nested LET with a `DefKind::Fn`: `w` appears in `f`'s bound, `f`'s body, and `f[w]`.
        let (_, with_fn_body) = find_def(&prog, "WithFn");
        let ExprKind::Let { defs, body } = &*with_fn_body.kind else { panic!("expected Let") };
        assert_eq!(zero_ary_def_uses(&prog, body, defs[0]), 3);

        // Single multi-def LET with sibling `DefKind::Fn`: 1 in `body` + 2 in sibling `f`.
        let (_, sib_body) = find_def(&prog, "SiblingFn");
        let ExprKind::Let { defs, body } = &*sib_body.kind else { panic!("expected Let") };
        assert_eq!(zero_ary_def_uses(&prog, body, defs[0]), 1);
        assert_eq!(zero_ary_def_uses_in_def(&prog, defs[1], defs[0]), 2);
    }

    #[test]
    fn def_calls_counts_apply_and_op_arg_through_nested_lets_and_pending() {
        let mut prog = load_prog(
            "VisitDefCalls",
            r#"EXTENDS Naturals
Apply1(F(_), x) == F(x)
RECURSIVE RecTwoLet(_)
RecTwoLet(n) ==
    IF n <= 1 THEN 1
    ELSE LET a == RecTwoLet(n - 1)
             b == RecTwoLet(n - 2)
         IN a + b
RECURSIVE RecSplitLet(_)
RecSplitLet(n) ==
    IF n <= 1 THEN 1
    ELSE LET a == RecSplitLet(n - 1)
         IN a + RecSplitLet(n - 2)
RECURSIVE RecInFn(_)
RecInFn(n) ==
    IF n = 0 THEN 0
    ELSE LET f[k \in {RecInFn(0)}] == RecInFn(n - 1) + k
         IN Apply1(RecInFn, f[0])
"#,
        );
        let (two_id, two_body) = find_def(&prog, "RecTwoLet");
        assert_eq!(def_calls(&prog, two_body, two_id), 2);
        // `zero_ary_def_uses` ignores parameterized calls.
        assert_eq!(zero_ary_def_uses(&prog, two_body, two_id), 0);

        let (split_id, split_body) = find_def(&prog, "RecSplitLet");
        assert_eq!(def_calls(&prog, split_body, split_id), 2);

        let (fn_id, fn_body) = find_def(&prog, "RecInFn");
        // 1 in `f`'s bound + 1 in `f`'s body + 1 as `OpArg` in `Apply1(RecInFn, ...)`.
        assert_eq!(def_calls(&prog, fn_body, fn_id), 3);

        // `DefKind::Pending` inside a LET is conservatively counted as 1 use.
        let pending_id = DefId(prog.defs.len() as u32);
        prog.defs.push(Def { name: "PendingDef".into(), params: Vec::new(), kind: DefKind::Pending, builtin: None, span: Span::default() });
        let let_expr =
            Expr::new(ExprKind::Let { defs: vec![pending_id], body: Expr::new(ExprKind::Bool(true), Span::default()) }, Span::default());
        assert_eq!(zero_ary_def_uses(&prog, &let_expr, two_id), 1);
        assert_eq!(zero_ary_def_uses_in_def(&prog, pending_id, two_id), 1);
        assert_eq!(def_calls(&prog, &let_expr, two_id), 1);
        assert_eq!(local_uses(&prog, &let_expr, LocalId(0)), 1);
    }

    #[test]
    fn any_in_expr_and_def_short_circuit_and_guard_cycles() {
        let mut prog = load_prog(
            "VisitAnyShortCircuit",
            r#"EXTENDS Naturals
Multi(x) ==
    LET a == x + x
        f[k \in {x}] == k + x
    IN a + f[x] + x
"#,
        );
        let (multi_id, multi_body) = find_def(&prog, "Multi");
        let x_local = prog.defs[multi_id.idx()].params[0];

        // Counting visits all 6 occurrences; `any_in_expr` stops at the first match.
        let mut count_visits = 0usize;
        assert_eq!(
            count_in_expr(&prog, multi_body, &mut |e| {
                count_visits += 1;
                matches!(&*e.kind, ExprKind::Local(id) if *id == x_local)
            }),
            6
        );
        let mut any_visits = 0usize;
        assert!(any_in_expr(&prog, multi_body, &mut |e| {
            any_visits += 1;
            matches!(&*e.kind, ExprKind::Local(id) if *id == x_local)
        }));
        assert!(any_visits < count_visits, "expected short-circuit: any_visits={any_visits}, count_visits={count_visits}");

        // `DefKind::Pending` conservatively returns `true`.
        let pending_id = DefId(prog.defs.len() as u32);
        prog.defs.push(Def { name: "PendingAny".into(), params: Vec::new(), kind: DefKind::Pending, builtin: None, span: Span::default() });
        let let_pending =
            Expr::new(ExprKind::Let { defs: vec![pending_id], body: Expr::new(ExprKind::Bool(false), Span::default()) }, Span::default());
        assert!(any_in_expr(&prog, &let_pending, &mut |_| false));
        assert!(any_in_def(&prog, pending_id, &mut |_| false));

        // Active-definition cycle guard prevents infinite recursion on a cyclic LET graph.
        let cyc_id = DefId(prog.defs.len() as u32);
        let cyc_body =
            Expr::new(ExprKind::Let { defs: vec![cyc_id], body: Expr::new(ExprKind::Bool(false), Span::default()) }, Span::default());
        prog.defs.push(Def {
            name: "CycDef".into(),
            params: Vec::new(),
            kind: DefKind::Op(cyc_body),
            builtin: None,
            span: Span::default(),
        });
        assert!(!any_in_def(&prog, cyc_id, &mut |_| false));
    }
}

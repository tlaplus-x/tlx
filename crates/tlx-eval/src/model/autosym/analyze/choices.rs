//! Recognizers for the two fold idioms whose choice does not depend on
//! the order of a set's elements, and that the analysis therefore proves
//! order-independent: a CHOOSE with at most one candidate
//! (`unique_choice`) and a recursion over a set that CHOOSEs the next
//! element and folds it (`fold_chooses`).

use std::collections::HashSet;
use std::sync::Arc;

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_sema::optimize::match_rec_fold_let;

use crate::interp::Interp;

/// Whether `CHOOSE x \in S : P` has at most one candidate: P has a
/// conjunct `x = e` (or `e = x`) with `e` not mentioning `x`, or P is
/// `Q(x) /\ \A y \in S : Q(y) => y = x` (`x` is the only element
/// satisfying Q).
pub(super) fn unique_choice(vars: &BoundVars, set: &Expr, body: &Expr) -> bool {
    let BoundVars::Many(ids) = vars else { return false };
    let [x] = ids.as_slice() else { return false };
    let mut conjuncts = Vec::new();
    flatten_and(body, &mut conjuncts);
    let is_local = |e: &Expr, v: LocalId| matches!(&*e.kind, ExprKind::Local(l) if *l == v);
    let equation = conjuncts.iter().any(|c| match &*c.kind {
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            (is_local(&args[0], *x) && !mentions_local(&args[1], *x)) || (is_local(&args[1], *x) && !mentions_local(&args[0], *x))
        }
        _ => false,
    });
    if equation {
        return true;
    }
    // Q(x) /\ \A y \in S : Q(y) => y = x.
    let [q, all] = conjuncts.as_slice() else { return false };
    let ExprKind::Quant { kind: QuantKind::Forall, bounds, body: imp } = &*all.kind else { return false };
    let [Bound { vars: BoundVars::Many(ys), set: s2 }] = bounds.as_slice() else { return false };
    let [y] = ys.as_slice() else { return false };
    let ExprKind::Builtin { op: B::Implies, args } = &*imp.kind else { return false };
    let [qy, eq] = args.as_slice() else { return false };
    let ExprKind::Builtin { op: B::Eq, args: e } = &*eq.kind else { return false };
    let names_both = e.len() == 2 && ((is_local(&e[0], *y) && is_local(&e[1], *x)) || (is_local(&e[0], *x) && is_local(&e[1], *y)));
    names_both && !mentions_local(s2, *x) && same(s2, set, None) && same(qy, q, Some((*y, *x)))
}

/// Structural equality of `a` and `b`, with local `r.0` of `a` standing for
/// `r.1` of `b`; false for forms it does not compare.
fn same(a: &Expr, b: &Expr, r: Option<(LocalId, LocalId)>) -> bool {
    let all = |xs: &[Expr], ys: &[Expr]| xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| same(x, y, r));
    match (&*a.kind, &*b.kind) {
        (ExprKind::Local(x), ExprKind::Local(y)) => x == y || r == Some((*x, *y)),
        (ExprKind::Var(x), ExprKind::Var(y)) => x == y,
        (ExprKind::Const(x), ExprKind::Const(y)) => x == y,
        (ExprKind::Num(x), ExprKind::Num(y)) => x == y,
        (ExprKind::Str(x), ExprKind::Str(y)) => x == y,
        (ExprKind::Bool(x), ExprKind::Bool(y)) => x == y,
        (ExprKind::Apply { op: o, args: xs }, ExprKind::Apply { op: p, args: ys }) => o == p && all(xs, ys),
        (ExprKind::Builtin { op: o, args: xs }, ExprKind::Builtin { op: p, args: ys }) => o == p && all(xs, ys),
        (ExprKind::And(xs), ExprKind::And(ys)) | (ExprKind::Or(xs), ExprKind::Or(ys)) => all(xs, ys),
        (ExprKind::SetEnum(xs), ExprKind::SetEnum(ys)) | (ExprKind::Tuple(xs), ExprKind::Tuple(ys)) => all(xs, ys),
        (ExprKind::FnApp { func: f, args: xs }, ExprKind::FnApp { func: g, args: ys }) => same(f, g, r) && all(xs, ys),
        (ExprKind::Field { record: x, field: f }, ExprKind::Field { record: y, field: g }) => f == g && same(x, y, r),
        _ => false,
    }
}

fn flatten_and<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    match &*e.kind {
        ExprKind::And(es) => es.iter().for_each(|x| flatten_and(x, out)),
        _ => out.push(e),
    }
}

fn mentions_local(e: &Expr, x: LocalId) -> bool {
    if matches!(&*e.kind, ExprKind::Local(l) if *l == x) {
        return true;
    }
    let mut found = false;
    tlx_sema::visit::children(e, &mut |c| found = found || mentions_local(c, x));
    found
}

/// The CHOOSE expressions (by the address of their `ExprKind`) that pick
/// the next element of a fold written as a recursion over a set,
///
/// ```text
/// f[S \in T] == ... LET x == CHOOSE y \in S : TRUE [; r == f[S \ {x}]; ...] IN e (+) r ...
/// F(.., S, ..) == ... LET x == CHOOSE y \in S : TRUE [; r == F(.., S \ {x}, ..); ...] IN e (+) r ...
/// ```
///
/// with `(+)` commutative and associative (`+`, `*`, `max`, `min`, `\cup`,
/// `\cap`, `/\`, `\/`) and `e` mentioning neither `S` nor the recursion: the
/// result is the fold of `e` over the elements of S whichever element CHOOSE
/// picks, so the choice does not depend on the elements' order.
pub(super) fn fold_chooses(ip: &Interp) -> HashSet<usize> {
    let mut out = HashSet::new();
    for (i, def) in ip.prog.defs.iter().enumerate() {
        let d = DefId(i as u32);
        match &def.kind {
            DefKind::Fn { bounds, body } => {
                if let [Bound { vars: BoundVars::Many(v), .. }] = bounds.as_slice() {
                    if let [s] = v.as_slice() {
                        find_folds(ip, d, *s, None, body, &mut out);
                    }
                }
            }
            DefKind::Op(body) => {
                for (k, s) in def.params.iter().enumerate() {
                    find_folds(ip, d, *s, Some((&def.params, k)), body, &mut out);
                }
            }
            DefKind::Pending => {}
        }
    }
    out
}

fn find_folds(ip: &Interp, d: DefId, s_local: LocalId, op_params: Option<(&[LocalId], usize)>, e: &Expr, out: &mut HashSet<usize>) {
    if let ExprKind::Let { defs, body } = &*e.kind {
        if let Some(step) = match_rec_fold_let(&ip.prog, d, s_local, op_params, defs, body, &|_| false) {
            out.insert(Arc::as_ptr(&step.choose_expr.kind) as *const () as usize);
        }
    }
    tlx_sema::visit::children(e, &mut |c| find_folds(ip, d, s_local, op_params, c, out));
}

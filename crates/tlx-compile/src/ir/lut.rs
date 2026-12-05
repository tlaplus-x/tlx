//! Pure, total boolean truth-table folding (`ExprKind::BoolLut`).
//!
//! Folds maximal single-output boolean sub-DAGs (`/\\`, `\\/`, `~`, `=>`, `<=>`,
//! boolean `IF-THEN-ELSE`) with at least [`MIN_LUT_OPS`] boolean connectives
//! over `2..=6` distinct **total, side-effect-free** leaf boolean expressions
//! into a single 64-bit truth-table lookup `((mask >> idx) & 1) != 0`.
//!
//! # Short-circuit soundness (`docs/compat.md` §1)
//! TLA+ `/\\`, `\\/`, `=>`, and `IF` short-circuit partial/failing RHS
//! expressions (such as `d /= 0 /\\ (10 \\div d) > 1` or `k \\in DOMAIN f /\\ f[k] = 1`).
//! A leaf expression may be eagerly evaluated as a LUT input ONLY when
//! [`is_total_pure_expr`] statically proves it total and side-effect-free.
//! Any connective guarding a non-total operand keeps its short-circuiting
//! control flow intact; only total subtrees and maximal contiguous total runs
//! within `And`/`Or` are folded.

use tlx_layout::Shape;
use tlx_value::Value;

use crate::ir::{CmpOp, Expr, ExprKind, Stmt, Ty};
use crate::types::Typing;

/// Maximum number of distinct boolean leaf inputs in one 64-bit truth table.
pub(crate) const MAX_LUT_INPUTS: usize = 6;
/// Minimum boolean operations required to fold a subtree into a LUT.
const MIN_LUT_OPS: usize = 3;
/// Maximum AST node count of an eagerly evaluated leaf input.
const MAX_LEAF_NODES: usize = 16;

/// Fold qualifying pure, total boolean subtrees throughout `stmt`.
pub(crate) fn fold_stmt(stmt: &mut Stmt, ty: &Typing) {
    stmt.for_each_expr_deep_mut(&mut |e| fold_expr(e, ty));
}

/// Fold qualifying pure, total boolean subtrees within `e`.
pub(crate) fn fold_expr(e: &mut Expr, ty: &Typing) {
    if is_bool_connective(e) {
        if let Some(folded) = try_fold_whole(e, ty) {
            *e = folded;
            return;
        }
    }
    e.for_each_child_mut(&mut |c| fold_expr(c, ty));
    match &mut *e.kind {
        ExprKind::And(xs) => {
            fold_assoc_runs(xs, true, ty);
            if xs.len() == 1 {
                *e = xs.pop().unwrap();
            }
        }
        ExprKind::Or(xs) => {
            fold_assoc_runs(xs, false, ty);
            if xs.len() == 1 {
                *e = xs.pop().unwrap();
            }
        }
        _ => {}
    }
}

/// Whether `e` is statically proved total, pure, and side-effect-free
/// (cannot raise a runtime error, layout miss, integer overflow, or effect).
pub(crate) fn is_total_pure_expr(e: &Expr, ty: &Typing) -> bool {
    is_total_pure_expr_with(e, ty, &|_| true)
}

/// [`is_total_pure_expr`] gated at every node by an extra predicate `allow`
/// (used by the JIT backend to also reject host-region call sites).
pub(crate) fn is_total_pure_expr_with(e: &Expr, ty: &Typing, allow: &impl Fn(&Expr) -> bool) -> bool {
    if !allow(e) {
        return false;
    }
    match &*e.kind {
        ExprKind::Const(v) => (e.ty == Ty::Bool && matches!(v, Value::Bool(_))) || (e.ty == Ty::Int && matches!(v, Value::Int(_))),
        ExprKind::ConstWords(_) | ExprKind::Var(_) | ExprKind::NextVar(_) => matches!(e.ty, Ty::Enc(_)),
        ExprKind::Temp(_) => e.ty != Ty::Val,
        ExprKind::Slice { base, .. }
        | ExprKind::Rank(base)
        | ExprKind::SeqLen(base)
        | ExprKind::BitCard(base)
        | ExprKind::RankFlat { x: base, .. } => is_total_pure_expr_with(base, ty, allow),
        ExprKind::Convert(x) => {
            let safe = match (x.ty, e.ty) {
                (Ty::Enc(sid), Ty::Int) => matches!(ty.shape(sid), Shape::Int { .. }),
                (Ty::Enc(sid), Ty::Bool) => matches!(ty.shape(sid), Shape::Bool),
                (Ty::Bool, Ty::Enc(sid)) => matches!(ty.shape(sid), Shape::Bool),
                _ => false,
            };
            safe && is_total_pure_expr_with(x, ty, allow)
        }
        ExprKind::Not(x) => is_total_pure_expr_with(x, ty, allow),
        ExprKind::And(xs) | ExprKind::Or(xs) => xs.iter().all(|x| is_total_pure_expr_with(x, ty, allow)),
        ExprKind::BoolLut { inputs, .. } => inputs.iter().all(|x| is_total_pure_expr_with(x, ty, allow)),
        ExprKind::If(c, t, f) => {
            e.ty != Ty::Val
                && is_total_pure_expr_with(c, ty, allow)
                && is_total_pure_expr_with(t, ty, allow)
                && is_total_pure_expr_with(f, ty, allow)
        }
        ExprKind::IntCmp(_, a, b) => is_total_pure_expr_with(a, ty, allow) && is_total_pure_expr_with(b, ty, allow),
        ExprKind::Eq(a, b) => {
            let ok = match (a.ty, b.ty) {
                (Ty::Bool, Ty::Bool) | (Ty::Int, Ty::Int) => true,
                (Ty::Enc(x), Ty::Enc(y)) => x == y && ty.words(x) <= 8,
                _ => false,
            };
            ok && is_total_pure_expr_with(a, ty, allow) && is_total_pure_expr_with(b, ty, allow)
        }
        ExprKind::BitMember { set, rank } => {
            matches!(set.ty, Ty::Enc(_)) && is_total_pure_expr_with(set, ty, allow) && is_total_pure_expr_with(rank, ty, allow)
        }
        _ => false,
    }
}

fn is_bool_connective(e: &Expr) -> bool {
    match &*e.kind {
        ExprKind::Not(_) | ExprKind::And(_) | ExprKind::Or(_) => true,
        ExprKind::Eq(a, b) => a.ty == Ty::Bool && b.ty == Ty::Bool,
        ExprKind::If(_, _, _) => e.ty == Ty::Bool,
        _ => false,
    }
}

fn try_fold_whole(e: &Expr, ty: &Typing) -> Option<Expr> {
    let mut leaves = Vec::new();
    let mut ops = 0usize;
    if !try_collect(e, ty, &mut leaves, &mut ops) || ops < MIN_LUT_OPS {
        return None;
    }
    Some(build_lut(e, leaves))
}

/// Fold maximal contiguous total slices within an `And` or `Or` operand list
/// without reordering across any non-total operand.
fn fold_assoc_runs(xs: &mut Vec<Expr>, is_and: bool, ty: &Typing) {
    if xs.len() < 2 {
        return;
    }
    let mut out: Vec<Expr> = Vec::with_capacity(xs.len());
    let mut i = 0;
    while i < xs.len() {
        let mut leaves = Vec::new();
        let mut ops = 0usize;
        if !try_collect(&xs[i], ty, &mut leaves, &mut ops) {
            out.push(xs[i].clone());
            i += 1;
            continue;
        }
        let mut j = i + 1;
        while j < xs.len() {
            let saved_len = leaves.len();
            let saved_ops = ops;
            // Combining one more element adds 1 associative connective op.
            ops += 1;
            if !try_collect(&xs[j], ty, &mut leaves, &mut ops) {
                leaves.truncate(saved_len);
                ops = saved_ops;
                break;
            }
            j += 1;
        }
        if j - i >= 2 && ops >= MIN_LUT_OPS {
            let slice_expr = Expr::new(Ty::Bool, if is_and { ExprKind::And(xs[i..j].to_vec()) } else { ExprKind::Or(xs[i..j].to_vec()) });
            out.push(build_lut(&slice_expr, leaves));
        } else {
            out.extend_from_slice(&xs[i..j]);
        }
        i = j;
    }
    *xs = out;
}

fn try_collect(e: &Expr, ty: &Typing, leaves: &mut Vec<Expr>, ops: &mut usize) -> bool {
    match &*e.kind {
        ExprKind::Const(Value::Bool(_)) => true,
        ExprKind::Not(x) => {
            *ops += 1;
            try_collect(x, ty, leaves, ops)
        }
        ExprKind::And(xs) | ExprKind::Or(xs) => {
            *ops += xs.len().saturating_sub(1);
            xs.iter().all(|x| try_collect(x, ty, leaves, ops))
        }
        ExprKind::Eq(a, b) if a.ty == Ty::Bool && b.ty == Ty::Bool => {
            *ops += 1;
            try_collect(a, ty, leaves, ops) && try_collect(b, ty, leaves, ops)
        }
        ExprKind::If(c, t, f) if e.ty == Ty::Bool => {
            *ops += 2;
            try_collect(c, ty, leaves, ops) && try_collect(t, ty, leaves, ops) && try_collect(f, ty, leaves, ops)
        }
        ExprKind::BoolLut { inputs, .. } => {
            *ops += inputs.len();
            inputs.iter().all(|x| try_collect(x, ty, leaves, ops))
        }
        _ => {
            if e.ty != Ty::Bool || !is_total_pure_expr(e, ty) || expr_node_count(e) > MAX_LEAF_NODES {
                return false;
            }
            if leaves.iter().any(|prev| same_total_expr(prev, e)) {
                return true;
            }
            if leaves.len() >= MAX_LUT_INPUTS {
                return false;
            }
            leaves.push(e.clone());
            true
        }
    }
}

fn expr_node_count(e: &Expr) -> usize {
    fn walk(e: &Expr, n: &mut usize) {
        *n += 1;
        if *n <= MAX_LEAF_NODES {
            e.for_each_child(&mut |c| walk(c, n));
        }
    }
    let mut n = 0;
    walk(e, &mut n);
    n
}

fn build_lut(root: &Expr, mut leaves: Vec<Expr>) -> Expr {
    let mut k = leaves.len();
    debug_assert!(k <= MAX_LUT_INPUTS);
    let mut mask = 0u64;
    for bits in 0..(1u32 << k) {
        if eval_bool_tree(root, &leaves, bits) {
            mask |= 1u64 << bits;
        }
    }
    // Drop any redundant input that never affects the truth table output.
    for j in (0..k).rev() {
        let step = 1u32 << j;
        let mut redundant = true;
        for bits in 0..(1u32 << k) {
            if (bits & step) == 0 && (((mask >> bits) ^ (mask >> (bits | step))) & 1) != 0 {
                redundant = false;
                break;
            }
        }
        if redundant {
            let mut compacted = 0u64;
            let low_mask = step - 1;
            for nb in 0..(1u32 << (k - 1)) {
                let old_bits = (nb & low_mask) | ((nb & !low_mask) << 1);
                if ((mask >> old_bits) & 1) != 0 {
                    compacted |= 1u64 << nb;
                }
            }
            leaves.remove(j);
            k -= 1;
            mask = compacted;
        }
    }
    if mask == 0 {
        return Expr::new(Ty::Bool, ExprKind::Const(Value::Bool(false)));
    }
    if mask == all_ones(k) {
        return Expr::new(Ty::Bool, ExprKind::Const(Value::Bool(true)));
    }
    if k == 1 {
        let leaf = leaves.pop().unwrap();
        return if mask == 0b10 { leaf } else { Expr::new(Ty::Bool, ExprKind::Not(leaf)) };
    }
    Expr::new(Ty::Bool, ExprKind::BoolLut { mask, inputs: leaves.into_boxed_slice() })
}

#[inline]
pub(crate) const fn all_ones(k: usize) -> u64 {
    if k >= 6 {
        u64::MAX
    } else {
        (1u64 << (1usize << k)) - 1
    }
}

fn eval_bool_tree(e: &Expr, leaves: &[Expr], bits: u32) -> bool {
    match &*e.kind {
        ExprKind::Const(Value::Bool(b)) => *b,
        ExprKind::Not(x) => !eval_bool_tree(x, leaves, bits),
        ExprKind::And(xs) => xs.iter().all(|x| eval_bool_tree(x, leaves, bits)),
        ExprKind::Or(xs) => xs.iter().any(|x| eval_bool_tree(x, leaves, bits)),
        ExprKind::Eq(a, b) if a.ty == Ty::Bool && b.ty == Ty::Bool => eval_bool_tree(a, leaves, bits) == eval_bool_tree(b, leaves, bits),
        ExprKind::If(c, t, f) if e.ty == Ty::Bool => {
            if eval_bool_tree(c, leaves, bits) {
                eval_bool_tree(t, leaves, bits)
            } else {
                eval_bool_tree(f, leaves, bits)
            }
        }
        ExprKind::BoolLut { mask, inputs } => {
            let mut idx = 0u32;
            for (j, x) in inputs.iter().enumerate() {
                if eval_bool_tree(x, leaves, bits) {
                    idx |= 1u32 << j;
                }
            }
            ((mask >> idx) & 1) != 0
        }
        _ => {
            let j = leaves.iter().position(|leaf| same_total_expr(leaf, e)).expect("collected LUT leaf");
            ((bits >> j) & 1) != 0
        }
    }
}

fn flip_cmp(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
    }
}

/// Structural equality on the whitelisted total pure IR fragment (no binders):
/// exact temp identity, bool/int constants, and reversible `IntCmp`/`Eq`
/// comparisons stay local; every other binder-free node delegates to
/// [`super::eq::same_binder_free`].
fn same_total_expr(a: &Expr, b: &Expr) -> bool {
    if a.ty != b.ty {
        return false;
    }
    match (&*a.kind, &*b.kind) {
        (ExprKind::Const(Value::Bool(x)), ExprKind::Const(Value::Bool(y))) => x == y,
        (ExprKind::Const(Value::Int(x)), ExprKind::Const(Value::Int(y))) => x == y,
        (ExprKind::Temp(x), ExprKind::Temp(y)) => x == y,
        (ExprKind::IntCmp(o1, x1, x2), ExprKind::IntCmp(o2, y1, y2)) => {
            (*o1 == *o2 && same_total_expr(x1, y1) && same_total_expr(x2, y2))
                || (*o1 == flip_cmp(*o2) && same_total_expr(x1, y2) && same_total_expr(x2, y1))
        }
        (ExprKind::Eq(x1, x2), ExprKind::Eq(y1, y2)) => {
            (same_total_expr(x1, y1) && same_total_expr(x2, y2)) || (same_total_expr(x1, y2) && same_total_expr(x2, y1))
        }
        _ => super::eq::same_binder_free(a, b, same_total_expr).unwrap_or(false),
    }
}

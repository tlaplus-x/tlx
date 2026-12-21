//! Shared ordered structural comparison of IR expression nodes.
//!
//! Callers with distinct equivalence relations — exact temp identity and
//! commutative pure comparisons in [`super::lut`], versus alpha-renaming,
//! binder scopes, and `Interp` environment comparison in `enc::region_eq` —
//! handle their own leaf/special variants (`Const`, `Temp`, `Interp`,
//! `Enabled`) and delegate every structural node (including binder nodes with
//! explicit `(Temp, Temp)` binder pairs) here so new [`ExprKind`] variants
//! have a single structural definition.

use super::{Expr, ExprKind, Temp};

/// Whether `k` is a caller-specific variant (`Const`, `Temp`, `Interp`, or
/// `Enabled`) rather than a structural node handled by [`same_structural`].
///
/// Exhaustive over [`ExprKind`] with no wildcard so adding a new IR node fails
/// to compile until classified here and handled in [`same_structural`].
fn is_caller_handled(k: &ExprKind) -> bool {
    use ExprKind::*;
    match k {
        Const(_) | Temp(_) | Interp { .. } | Enabled(_) => true,
        Exists { .. }
        | Forall { .. }
        | Choose { .. }
        | Let { .. }
        | Filter { .. }
        | MapSet { .. }
        | Collect { .. }
        | Fold { .. }
        | IterFold { .. }
        | UnionFold { .. }
        | SeqFilter { .. }
        | MapBuild { .. }
        | SortedMapBuild { .. }
        | OrderedSet { .. }
        | SortedMapKeys { .. }
        | ConstWords(_)
        | Var(_)
        | NextVar(_)
        | Subsets { .. }
        | Not(_)
        | Neg(_)
        | Convert(_)
        | BitCard(_)
        | Rank(_)
        | SeqLen(_)
        | SortedMapDom(_)
        | And(_)
        | Or(_)
        | Concat(_)
        | BitSet(_)
        | Tuple(_)
        | BoolLut { .. }
        | Pack { .. }
        | If(..)
        | IntBin(..)
        | IntCmp(..)
        | BitSetOp(..)
        | Eq(..)
        | Apply(..)
        | IntRange(..)
        | MapMerge(..)
        | SortedMapMerge(..)
        | ValField(..)
        | Slice { .. }
        | Index { .. }
        | ExceptAt { .. }
        | ExceptIndex { .. }
        | BitMember { .. }
        | MapGet { .. }
        | SortedMapGet { .. }
        | SortedMapMember { .. }
        | SeqIndex { .. }
        | SortedMember { .. }
        | SeqTail { .. }
        | SeqAppend { .. }
        | SeqConcat { .. }
        | SortedInsert { .. }
        | SeqSub { .. }
        | SortedOp { .. }
        | UnionField { .. }
        | UnionFieldInt { .. }
        | ConstElems { .. }
        | Fail(_)
        | RankFlat { .. }
        | Recode { .. }
        | RankUnion { .. }
        | Lookup { .. }
        | MapPut { .. }
        | SortedMapPut { .. }
        | MapDel { .. }
        | SortedMapDel { .. }
        | Call { .. }
        | ValOp { .. }
        | RefOp { .. }
        | RefElems(_) => false,
    }
}

/// Ordered structural equality of common binder-free IR expression nodes.
///
/// Returns `Some(false)` immediately if `a` and `b` differ in type or variant,
/// `None` if both share a caller-specific variant (`Const`, `Temp`, a binder,
/// `Interp`, or `Enabled`), and `Some(eq)` for every common binder-free node.
pub(crate) fn same_binder_free(a: &Expr, b: &Expr, mut child_eq: impl FnMut(&Expr, &Expr) -> bool) -> Option<bool> {
    if a.ty != b.ty || std::mem::discriminant(&*a.kind) != std::mem::discriminant(&*b.kind) {
        return Some(false);
    }
    if a.is_binder() {
        return None;
    }
    same_structural(a, b, |x, y, binds| {
        debug_assert!(binds.is_empty());
        child_eq(x, y)
    })
}

/// Non-child metadata equality for two same-variant binder nodes (child order
/// and lexical scopes come from [`Expr::binder_parts`]).
fn same_binder_meta(a: &ExprKind, b: &ExprKind) -> bool {
    use ExprKind::*;
    match (a, b) {
        (Fold { product: p, .. }, Fold { product: q, .. }) => p == q,
        (SeqFilter { slot: w, .. }, SeqFilter { slot: v, .. }) => w == v,
        (MapBuild { witness: w1, .. }, MapBuild { witness: w2, .. })
        | (SortedMapBuild { witness: w1, .. }, SortedMapBuild { witness: w2, .. }) => w1 == w2,
        (Exists { .. }, Exists { .. })
        | (Forall { .. }, Forall { .. })
        | (Choose { .. }, Choose { .. })
        | (Let { .. }, Let { .. })
        | (Filter { .. }, Filter { .. })
        | (Collect { .. }, Collect { .. })
        | (UnionFold { .. }, UnionFold { .. })
        | (IterFold { .. }, IterFold { .. })
        | (MapSet { .. }, MapSet { .. }) => true,
        _ => unreachable!("same discriminant and binder_parts guaranteed by caller"),
    }
}

/// Ordered structural equality of IR expression nodes, including all binder
/// variants (comparing binder metadata here and pairing children/bindings via
/// [`Expr::binder_parts`]).
///
/// Returns `Some(false)` immediately if `a` and `b` differ in type or variant,
/// `None` if both share a caller-specific variant (`Const`, `Temp`, `Interp`,
/// or `Enabled`), and `Some(eq)` for every other node.
pub(crate) fn same_structural(a: &Expr, b: &Expr, mut child_eq: impl FnMut(&Expr, &Expr, &[(Temp, Temp)]) -> bool) -> Option<bool> {
    use ExprKind::*;
    if a.ty != b.ty || std::mem::discriminant(&*a.kind) != std::mem::discriminant(&*b.kind) {
        return Some(false);
    }
    if is_caller_handled(&a.kind) {
        return None;
    }
    if let (Some(ba), Some(bb)) = (a.binder_parts(), b.binder_parts()) {
        return Some(same_binder_meta(&a.kind, &b.kind) && ba.same_children(&bb, child_eq));
    }
    let mut all = |xs: &[Expr], ys: &[Expr]| xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| child_eq(x, y, &[]));
    let eq = match (&*a.kind, &*b.kind) {
        (OrderedSet { set: x, plan: p1 }, OrderedSet { set: y, plan: p2 }) => p1 == p2 && child_eq(x, y, &[]),
        (SortedMapKeys { map: x, plan: p1 }, SortedMapKeys { map: y, plan: p2 }) => p1 == p2 && child_eq(x, y, &[]),
        (ConstWords(x), ConstWords(y)) => x == y,
        (Var(x), Var(y)) | (NextVar(x), NextVar(y)) => x == y,
        (Subsets { set: x, min_card: a1, max_card: b1 }, Subsets { set: y, min_card: a2, max_card: b2 }) => {
            a1 == a2 && b1 == b2 && child_eq(x, y, &[])
        }
        (Not(x), Not(y))
        | (Neg(x), Neg(y))
        | (Convert(x), Convert(y))
        | (BitCard(x), BitCard(y))
        | (Rank(x), Rank(y))
        | (SeqLen(x), SeqLen(y))
        | (SortedMapDom(x), SortedMapDom(y))
        | (RefElems(x), RefElems(y)) => child_eq(x, y, &[]),
        (And(xs), And(ys)) | (Or(xs), Or(ys)) | (Concat(xs), Concat(ys)) | (BitSet(xs), BitSet(ys)) | (Tuple(xs), Tuple(ys)) => all(xs, ys),
        (BoolLut { mask: m1, inputs: xs }, BoolLut { mask: m2, inputs: ys }) => m1 == m2 && all(xs, ys),
        (Pack { locs: la, parts: xs }, Pack { locs: lb, parts: ys }) => la == lb && all(xs, ys),
        (If(x1, x2, x3), If(y1, y2, y3)) => child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]) && child_eq(x3, y3, &[]),
        (IntBin(o, x1, x2), IntBin(p, y1, y2)) => o == p && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]),
        (IntCmp(o, x1, x2), IntCmp(p, y1, y2)) => o == p && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]),
        (BitSetOp(o, x1, x2), BitSetOp(p, y1, y2)) => o == p && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]),
        (Eq(x1, x2), Eq(y1, y2))
        | (Apply(x1, x2), Apply(y1, y2))
        | (IntRange(x1, x2), IntRange(y1, y2))
        | (MapMerge(x1, x2), MapMerge(y1, y2))
        | (SortedMapMerge(x1, x2), SortedMapMerge(y1, y2))
        | (BitMember { set: x1, rank: x2 }, BitMember { set: y1, rank: y2 })
        | (MapGet { base: x1, rank: x2 }, MapGet { base: y1, rank: y2 })
        | (SortedMapGet { base: x1, key: x2 }, SortedMapGet { base: y1, key: y2 })
        | (SortedMapMember { base: x1, key: x2 }, SortedMapMember { base: y1, key: y2 }) => child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]),
        (ValField(x, f), ValField(y, g)) => f == g && child_eq(x, y, &[]),
        (Slice { base: x, loc: o }, Slice { base: y, loc: p }) => o == p && child_eq(x, y, &[]),
        (Index { base: x1, arg: x2, map: m, slot: w }, Index { base: y1, arg: y2, map: n, slot: v }) => {
            w == v && m == n && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[])
        }
        (ExceptAt { base: x1, loc: o, value: x2 }, ExceptAt { base: y1, loc: p, value: y2 }) => {
            o == p && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[])
        }
        (ExceptIndex { base: x1, arg: x2, map: m, slot: w, value: x3 }, ExceptIndex { base: y1, arg: y2, map: n, slot: v, value: y3 }) => {
            w == v && m == n && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]) && child_eq(x3, y3, &[])
        }
        (SeqIndex { base: x1, arg: x2, slot: w }, SeqIndex { base: y1, arg: y2, slot: v }) => {
            w == v && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[])
        }
        (SortedMember { set: x1, elem: x2, elem_words: w }, SortedMember { set: y1, elem: y2, elem_words: v }) => {
            w == v && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[])
        }
        (SeqTail { base: x, slot: w }, SeqTail { base: y, slot: v }) => w == v && child_eq(x, y, &[]),
        (SeqAppend { base: x1, value: x2, slot: w, max_len: l }, SeqAppend { base: y1, value: y2, slot: v, max_len: k })
        | (SeqConcat { a: x1, b: x2, slot: w, max_len: l }, SeqConcat { a: y1, b: y2, slot: v, max_len: k }) => {
            w == v && l == k && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[])
        }
        (
            SortedInsert { set: x1, elem: x2, elem_words: w, max_card: l },
            SortedInsert { set: y1, elem: y2, elem_words: v, max_card: k },
        ) => w == v && l == k && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]),
        (SeqSub { base: x1, lo: x2, hi: x3, slot: w }, SeqSub { base: y1, lo: y2, hi: y3, slot: v }) => {
            w == v && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]) && child_eq(x3, y3, &[])
        }
        (SortedOp { op: o, a: x1, b: x2, elem_words: w, max_card: l }, SortedOp { op: p, a: y1, b: y2, elem_words: v, max_card: k }) => {
            o == p && w == v && l == k && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[])
        }
        (UnionField { base: x, locs: o }, UnionField { base: y, locs: p }) => o == p && child_eq(x, y, &[]),
        (UnionFieldInt { base: x, entries: o }, UnionFieldInt { base: y, entries: p }) => o == p && child_eq(x, y, &[]),
        (ConstElems { elem: s, words: w, count: n }, ConstElems { elem: t, words: v, count: k }) => s == t && w == v && n == k,
        (Fail(x), Fail(y)) => x == y,
        (RankFlat { x, radices: r }, RankFlat { x: y, radices: s }) => r == s && child_eq(x, y, &[]),
        (Recode { x, arm_base: a1, table: t1, words: w }, Recode { x: y, arm_base: a2, table: t2, words: v }) => {
            a1 == a2 && t1 == t2 && w == v && child_eq(x, y, &[])
        }
        (RankUnion { x, arms: r }, RankUnion { x: y, arms: s }) => r == s && child_eq(x, y, &[]),
        (Lookup { x, table: r }, Lookup { x: y, table: s }) => r == s && child_eq(x, y, &[]),
        (MapPut { base: x1, rank: x2, value: x3, plan: i }, MapPut { base: y1, rank: y2, value: y3, plan: j }) => {
            i == j && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]) && child_eq(x3, y3, &[])
        }
        (SortedMapPut { base: x1, key: x2, value: x3, plan: i }, SortedMapPut { base: y1, key: y2, value: y3, plan: j }) => {
            i == j && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[]) && child_eq(x3, y3, &[])
        }
        (MapDel { base: x1, rank: x2, witness: w1 }, MapDel { base: y1, rank: y2, witness: w2 })
        | (SortedMapDel { base: x1, key: x2, witness: w1 }, SortedMapDel { base: y1, key: y2, witness: w2 }) => {
            w1 == w2 && child_eq(x1, y1, &[]) && child_eq(x2, y2, &[])
        }
        (Call { func: f, args: xs }, Call { func: g, args: ys }) => f == g && all(xs, ys),
        (ValOp { op: o, args: xs }, ValOp { op: p, args: ys }) => o == p && all(xs, ys),
        (RefOp { op: o, args: xs }, RefOp { op: p, args: ys }) => o == p && all(xs, ys),
        _ => unreachable!("same discriminant and !is_caller_handled guaranteed above"),
    };
    Some(eq)
}

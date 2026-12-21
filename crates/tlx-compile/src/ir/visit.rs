//! Exhaustive IR node-kind metadata, borrowed binder decomposition, and
//! lexically scoped child traversal for [`Expr`], [`ExprKind`], and [`Stmt`].
//!
//! Every match over [`ExprKind`] and [`Stmt`] here is exhaustive (no wildcard
//! arm) so adding a new IR variant produces a compile error until its kind
//! name and lexical binding discipline are specified in one place.

use super::{Expr, ExprKind, Stmt, Temp};

/// Borrowed lexical binder descriptor for all 13 binding [`ExprKind`] variants
/// (`Let` and the 12 loop forms).
///
/// Single source of truth for binder child order, lexical scope, loop
/// decomposition (`regions.rs`), scoped child traversal, and alpha-structural
/// comparison (`ir/eq.rs`):
/// - `init` (if present) and `source` are evaluated **outside** `binders()`.
/// - `strict_first`, `strict_second` (unconditional per-element bodies), and
///   `cond_body` (conditional `MapSet::elem` when `cond` is `Some`) are
///   evaluated **inside** `binders()`, in that exact order.
pub(crate) struct BinderParts<'a> {
    pub(crate) is_loop: bool,
    binders: [Temp; 2],
    binder_len: u8,
    pub(crate) init: Option<&'a Expr>,
    pub(crate) source: &'a Expr,
    strict_first: &'a Expr,
    strict_second: Option<&'a Expr>,
    cond_body: Option<&'a Expr>,
}

impl<'a> BinderParts<'a> {
    /// Temps bound by this node over its body expressions, in lexical order
    /// (`[acc, bind]` for `IterFold`, `[temp]`/`[bind]` for all other binders).
    pub(crate) fn binders(&self) -> &[Temp] {
        &self.binders[..self.binder_len as usize]
    }

    /// Primary element/let binder temp (`bind` for loops, `temp` for `Let`).
    pub(crate) fn bind(&self) -> Temp {
        self.binders[self.binder_len as usize - 1]
    }

    /// Optional accumulator temp (`Some(acc)` for `IterFold`, `None` otherwise).
    pub(crate) fn acc(&self) -> Option<Temp> {
        (self.binder_len == 2).then_some(self.binders[0])
    }

    /// Every body expression in evaluation order (`strict_first`,
    /// `strict_second`, then `cond_body`).
    pub(crate) fn all_bodies(&self) -> impl Iterator<Item = &'a Expr> {
        [Some(self.strict_first), self.strict_second, self.cond_body].into_iter().flatten()
    }

    /// Visit every direct child of this binder in evaluation order with its
    /// exact lexical binder slice.
    pub(crate) fn for_each_scoped_child(&self, f: &mut impl FnMut(&Expr, &[Temp])) {
        if let Some(init) = self.init {
            f(init, &[]);
        }
        f(self.source, &[]);
        let bound = self.binders();
        f(self.strict_first, bound);
        if let Some(second) = self.strict_second {
            f(second, bound);
        }
        if let Some(cond) = self.cond_body {
            f(cond, bound);
        }
    }

    /// Pair the children and ordered binders of two same-variant binder
    /// descriptors for structural / alpha-equivalent comparison (`ir/eq.rs`).
    pub(crate) fn same_children(&self, other: &BinderParts<'_>, mut child_eq: impl FnMut(&Expr, &Expr, &[(Temp, Temp)]) -> bool) -> bool {
        if self.init.is_some() != other.init.is_some()
            || self.strict_second.is_some() != other.strict_second.is_some()
            || self.cond_body.is_some() != other.cond_body.is_some()
            || self.binder_len != other.binder_len
        {
            return false;
        }
        let mut pairs = [(0, 0); 2];
        for (slot, (&ta, &tb)) in pairs.iter_mut().zip(self.binders().iter().zip(other.binders().iter())) {
            *slot = (ta, tb);
        }
        let binds = &pairs[..self.binder_len as usize];
        let opt_eq = |x: Option<&Expr>, y: Option<&Expr>, bs: &[(Temp, Temp)], f: &mut dyn FnMut(&Expr, &Expr, &[(Temp, Temp)]) -> bool| {
            match (x, y) {
                (None, None) => true,
                (Some(a), Some(b)) => f(a, b, bs),
                _ => false,
            }
        };
        opt_eq(self.init, other.init, &[], &mut child_eq)
            && child_eq(self.source, other.source, &[])
            && child_eq(self.strict_first, other.strict_first, binds)
            && opt_eq(self.strict_second, other.strict_second, binds, &mut child_eq)
            && opt_eq(self.cond_body, other.cond_body, binds, &mut child_eq)
    }
}

/// Mutable counterpart to [`BinderParts`].
pub(crate) struct BinderPartsMut<'a> {
    pub(crate) is_loop: bool,
    binders: [Temp; 2],
    binder_len: u8,
    pub(crate) init: Option<&'a mut Expr>,
    pub(crate) source: &'a mut Expr,
    strict_first: &'a mut Expr,
    strict_second: Option<&'a mut Expr>,
    cond_body: Option<&'a mut Expr>,
}

impl BinderPartsMut<'_> {
    /// Call `f` on every strict (unconditionally evaluated per element) body
    /// expression in evaluation order.
    pub(crate) fn for_each_strict_body_mut(&mut self, mut f: impl FnMut(&mut Expr)) {
        f(self.strict_first);
        if let Some(second) = self.strict_second.as_deref_mut() {
            f(second);
        }
    }

    /// Mutable counterpart to [`BinderParts::for_each_scoped_child`].
    pub(crate) fn for_each_scoped_child_mut(self, f: &mut impl FnMut(&mut Expr, &[Temp])) {
        if let Some(init) = self.init {
            f(init, &[]);
        }
        f(self.source, &[]);
        let bound = &self.binders[..self.binder_len as usize];
        f(self.strict_first, bound);
        if let Some(second) = self.strict_second {
            f(second, bound);
        }
        if let Some(cond) = self.cond_body {
            f(cond, bound);
        }
    }
}

/// Single exhaustive binder descriptor match shared by `Expr::binder_parts`
/// and `Expr::binder_parts_mut` (no wildcard arm).
macro_rules! match_binder_parts {
    ($kind:expr, $ctor:ident) => {{
        let one = |is_loop, bind, source, strict_first| {
            Some($ctor {
                is_loop,
                binders: [bind, 0],
                binder_len: 1,
                init: None,
                source,
                strict_first,
                strict_second: None,
                cond_body: None,
            })
        };
        let two = |bind, source, strict_first, strict_second| {
            Some($ctor {
                is_loop: true,
                binders: [bind, 0],
                binder_len: 1,
                init: None,
                source,
                strict_first,
                strict_second: Some(strict_second),
                cond_body: None,
            })
        };
        match $kind {
            ExprKind::Let { temp, value, body } => one(false, *temp, value, body),
            ExprKind::Exists { bind, set, body }
            | ExprKind::Forall { bind, set, body }
            | ExprKind::Choose { bind, set, body }
            | ExprKind::Fold { bind, set, body, .. }
            | ExprKind::UnionFold { bind, set, body } => one(true, *bind, set, body),
            ExprKind::IterFold { acc, init, bind, set, body } => Some($ctor {
                is_loop: true,
                binders: [*acc, *bind],
                binder_len: 2,
                init: Some(init),
                source: set,
                strict_first: body,
                strict_second: None,
                cond_body: None,
            }),
            ExprKind::Filter { bind, set, pred } => one(true, *bind, set, pred),
            ExprKind::SeqFilter { bind, seq, pred, .. } => one(true, *bind, seq, pred),
            ExprKind::Collect { bind, set, elem } => one(true, *bind, set, elem),
            ExprKind::MapSet { bind, set, elem, cond } => match cond {
                Some(c) => Some($ctor {
                    is_loop: true,
                    binders: [*bind, 0],
                    binder_len: 1,
                    init: None,
                    source: set,
                    strict_first: c,
                    strict_second: None,
                    cond_body: Some(elem),
                }),
                None => one(true, *bind, set, elem),
            },
            ExprKind::MapBuild { bind, set, rank, value, .. } => two(*bind, set, rank, value),
            ExprKind::SortedMapBuild { bind, set, key, value, .. } => two(*bind, set, key, value),
            ExprKind::Const(_)
            | ExprKind::ConstWords(_)
            | ExprKind::Var(_)
            | ExprKind::NextVar(_)
            | ExprKind::Temp(_)
            | ExprKind::Not(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::BoolLut { .. }
            | ExprKind::If(..)
            | ExprKind::IntBin(..)
            | ExprKind::IntCmp(..)
            | ExprKind::Neg(_)
            | ExprKind::Eq(..)
            | ExprKind::Convert(_)
            | ExprKind::Apply(..)
            | ExprKind::ValField(..)
            | ExprKind::Slice { .. }
            | ExprKind::Index { .. }
            | ExprKind::ExceptAt { .. }
            | ExprKind::ExceptIndex { .. }
            | ExprKind::BitMember { .. }
            | ExprKind::BitSetOp(..)
            | ExprKind::BitCard(_)
            | ExprKind::Rank(_)
            | ExprKind::Concat(_)
            | ExprKind::Pack { .. }
            | ExprKind::BitSet(_)
            | ExprKind::SeqLen(_)
            | ExprKind::SeqIndex { .. }
            | ExprKind::SeqTail { .. }
            | ExprKind::SeqAppend { .. }
            | ExprKind::SeqSub { .. }
            | ExprKind::SortedOp { .. }
            | ExprKind::SeqConcat { .. }
            | ExprKind::UnionField { .. }
            | ExprKind::UnionFieldInt { .. }
            | ExprKind::OrderedSet { .. }
            | ExprKind::ConstElems { .. }
            | ExprKind::IntRange(..)
            | ExprKind::Subsets { .. }
            | ExprKind::Fail(_)
            | ExprKind::RankFlat { .. }
            | ExprKind::Recode { .. }
            | ExprKind::RankUnion { .. }
            | ExprKind::Lookup { .. }
            | ExprKind::SortedMember { .. }
            | ExprKind::SortedInsert { .. }
            | ExprKind::MapGet { .. }
            | ExprKind::MapPut { .. }
            | ExprKind::MapMerge(..)
            | ExprKind::MapDel { .. }
            | ExprKind::SortedMapGet { .. }
            | ExprKind::SortedMapMember { .. }
            | ExprKind::SortedMapPut { .. }
            | ExprKind::SortedMapDel { .. }
            | ExprKind::SortedMapMerge(..)
            | ExprKind::SortedMapDom(_)
            | ExprKind::SortedMapKeys { .. }
            | ExprKind::Enabled(_)
            | ExprKind::Tuple(_)
            | ExprKind::Call { .. }
            | ExprKind::RefOp { .. }
            | ExprKind::RefElems(_)
            | ExprKind::ValOp { .. }
            | ExprKind::Interp { .. } => None,
        }
    }};
}

/// Shared exhaustive scoped child traversal for `Expr::for_each_scoped_child`
/// and `Expr::for_each_scoped_child_mut`. All 13 binder variants delegate to
/// [`match_binder_parts!`] so binder scope and child order have one owner.
macro_rules! for_each_scoped_expr_child {
    ($self:ident, $kind:expr, $f:ident, $iter:ident, $binder_parts:ident, $walk_binder:ident, $stmt_walk:ident) => {
        match $kind {
            ExprKind::Const(_)
            | ExprKind::ConstWords(_)
            | ExprKind::ConstElems { .. }
            | ExprKind::Fail(_)
            | ExprKind::Var(_)
            | ExprKind::NextVar(_)
            | ExprKind::Temp(_) => {}
            ExprKind::Not(x)
            | ExprKind::Neg(x)
            | ExprKind::Convert(x)
            | ExprKind::Subsets { set: x, .. }
            | ExprKind::BitCard(x)
            | ExprKind::Rank(x)
            | ExprKind::SeqLen(x)
            | ExprKind::ValField(x, _)
            | ExprKind::RefElems(x)
            | ExprKind::SortedMapDom(x)
            | ExprKind::Slice { base: x, .. }
            | ExprKind::SeqTail { base: x, .. }
            | ExprKind::UnionField { base: x, .. }
            | ExprKind::UnionFieldInt { base: x, .. }
            | ExprKind::RankFlat { x, .. }
            | ExprKind::Lookup { x, .. }
            | ExprKind::Recode { x, .. }
            | ExprKind::RankUnion { x, .. }
            | ExprKind::OrderedSet { set: x, .. }
            | ExprKind::SortedMapKeys { map: x, .. } => $f(x, &[]),
            ExprKind::And(xs)
            | ExprKind::Or(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Concat(xs)
            | ExprKind::Pack { parts: xs, .. }
            | ExprKind::BitSet(xs)
            | ExprKind::ValOp { args: xs, .. }
            | ExprKind::RefOp { args: xs, .. }
            | ExprKind::Call { args: xs, .. } => xs.$iter().for_each(|x| $f(x, &[])),
            ExprKind::BoolLut { inputs, .. } => inputs.$iter().for_each(|x| $f(x, &[])),
            ExprKind::IntBin(_, a, b)
            | ExprKind::IntCmp(_, a, b)
            | ExprKind::Eq(a, b)
            | ExprKind::Apply(a, b)
            | ExprKind::BitSetOp(_, a, b)
            | ExprKind::IntRange(a, b)
            | ExprKind::Index { base: a, arg: b, .. }
            | ExprKind::SeqIndex { base: a, arg: b, .. }
            | ExprKind::ExceptAt { base: a, value: b, .. }
            | ExprKind::SeqAppend { base: a, value: b, .. }
            | ExprKind::SeqConcat { a, b, .. }
            | ExprKind::BitMember { set: a, rank: b }
            | ExprKind::SortedMember { set: a, elem: b, .. }
            | ExprKind::SortedInsert { set: a, elem: b, .. }
            | ExprKind::SortedOp { a, b, .. }
            | ExprKind::MapGet { base: a, rank: b }
            | ExprKind::MapDel { base: a, rank: b, .. }
            | ExprKind::MapMerge(a, b)
            | ExprKind::SortedMapGet { base: a, key: b }
            | ExprKind::SortedMapMember { base: a, key: b }
            | ExprKind::SortedMapDel { base: a, key: b, .. }
            | ExprKind::SortedMapMerge(a, b) => {
                $f(a, &[]);
                $f(b, &[]);
            }
            ExprKind::If(a, b, c)
            | ExprKind::MapPut { base: a, rank: b, value: c, .. }
            | ExprKind::SortedMapPut { base: a, key: b, value: c, .. }
            | ExprKind::SeqSub { base: a, lo: b, hi: c, .. }
            | ExprKind::ExceptIndex { base: a, arg: b, value: c, .. } => {
                $f(a, &[]);
                $f(b, &[]);
                $f(c, &[]);
            }
            ExprKind::Let { .. }
            | ExprKind::Exists { .. }
            | ExprKind::Forall { .. }
            | ExprKind::Choose { .. }
            | ExprKind::Filter { .. }
            | ExprKind::SeqFilter { .. }
            | ExprKind::Collect { .. }
            | ExprKind::Fold { .. }
            | ExprKind::IterFold { .. }
            | ExprKind::UnionFold { .. }
            | ExprKind::MapSet { .. }
            | ExprKind::MapBuild { .. }
            | ExprKind::SortedMapBuild { .. } => {
                $self.$binder_parts().expect("binder variant").$walk_binder($f);
            }
            ExprKind::Interp { binds, .. } => binds.$iter().for_each(|(_, x)| $f(x, &[])),
            ExprKind::Enabled(s) => s.$stmt_walk($f),
        }
    };
}

/// Shared exhaustive scoped statement-expression walk for
/// `Stmt::for_each_scoped_expr_deep` and `Stmt::for_each_scoped_expr_deep_mut`.
macro_rules! for_each_scoped_stmt_expr {
    ($stmt:expr, $bound:ident, $f:ident, $walk:ident, $iter:ident $(, $m:tt)?) => {
        match $stmt {
            Stmt::Stop | Stmt::Emit | Stmt::Error(_) | Stmt::Count(_) => {}
            Stmt::Branches(bs) => bs.$iter().for_each(|b| $walk(b, $bound, $f)),
            Stmt::Guard { cond, then } => {
                $f(cond, $bound);
                $walk(then, $bound, $f);
            }
            Stmt::If { cond, then, els } => {
                $f(cond, $bound);
                $walk(then, $bound, $f);
                $walk(els, $bound, $f);
            }
            Stmt::Then { first, paths } => {
                $walk(first, $bound, $f);
                for path in paths {
                    $walk(&$($m)? path.rest, $bound, $f);
                }
            }
            Stmt::Let { temp, value, body } => {
                let t = *temp;
                $f(value, $bound);
                $bound.push(t);
                $walk(body, $bound, $f);
                $bound.pop();
            }
            Stmt::ForEach { bind, set, body, .. } => {
                let b = *bind;
                $f(set, $bound);
                $bound.push(b);
                $walk(body, $bound, $f);
                $bound.pop();
            }
            Stmt::Assign { value, body, .. } => {
                $f(value, $bound);
                $walk(body, $bound, $f);
            }
            Stmt::Repeat { bind, set, body, rest, .. } => {
                let b = *bind;
                $f(set, $bound);
                $bound.push(b);
                $walk(body, $bound, $f);
                $bound.pop();
                $walk(rest, $bound, $f);
            }
            Stmt::Compose { first, second, paths, .. } => {
                $walk(first, $bound, $f);
                $walk(second, $bound, $f);
                for path in paths {
                    $walk(&$($m)? path.rest, $bound, $f);
                }
            }
        }
    };
}

/// Encoded-value expression family for backend dispatch (`sequences`, `maps`,
/// `sets`), owned once here so `cgen`, `jit`, `exec/fast`, and `native_plan`
/// share one exhaustive classification (`ARCH-03`, `CODE-08`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EncodedFamily {
    Seq,
    Map,
    Set,
}

impl ExprKind {
    /// Classify an encoded-value expression into its backend dispatch family
    /// (`None` for core scalar, control-flow, boxed, ref, and iteration-source
    /// variants). Exhaustive match (no wildcard) so new variants require
    /// explicit placement.
    pub(crate) fn encoded_family(&self) -> Option<EncodedFamily> {
        use ExprKind::*;
        match self {
            Slice { .. }
            | Index { .. }
            | ExceptAt { .. }
            | ExceptIndex { .. }
            | Filter { .. }
            | MapSet { .. }
            | Fold { .. }
            | IterFold { .. }
            | UnionFold { .. }
            | Collect { .. }
            | SeqLen(_)
            | SeqIndex { .. }
            | SeqTail { .. }
            | SeqSub { .. }
            | SeqFilter { .. }
            | SeqConcat { .. }
            | SeqAppend { .. } => Some(EncodedFamily::Seq),
            MapGet { .. }
            | MapPut { .. }
            | MapBuild { .. }
            | MapMerge(..)
            | MapDel { .. }
            | SortedMapGet { .. }
            | SortedMapMember { .. }
            | SortedMapPut { .. }
            | SortedMapDel { .. }
            | SortedMapBuild { .. }
            | SortedMapMerge(..)
            | SortedMapDom(_) => Some(EncodedFamily::Map),
            BitMember { .. }
            | BitSetOp(..)
            | BitCard(_)
            | Rank(_)
            | Concat(_)
            | Pack { .. }
            | BitSet(_)
            | UnionField { .. }
            | UnionFieldInt { .. }
            | SortedMember { .. }
            | Recode { .. }
            | RankUnion { .. }
            | Lookup { .. }
            | RankFlat { .. }
            | SortedInsert { .. }
            | SortedOp { .. } => Some(EncodedFamily::Set),
            Const(_)
            | ConstWords(_)
            | Var(_)
            | NextVar(_)
            | Temp(_)
            | Not(_)
            | And(_)
            | Or(_)
            | BoolLut { .. }
            | If(..)
            | IntBin(..)
            | IntCmp(..)
            | Neg(_)
            | Eq(..)
            | Convert(_)
            | Exists { .. }
            | Forall { .. }
            | Choose { .. }
            | Let { .. }
            | Apply(..)
            | ValField(..)
            | OrderedSet { .. }
            | ConstElems { .. }
            | IntRange(..)
            | Subsets { .. }
            | Fail(_)
            | SortedMapKeys { .. }
            | Enabled(_)
            | Tuple(_)
            | Call { .. }
            | RefOp { .. }
            | RefElems(_)
            | ValOp { .. }
            | Interp { .. } => None,
        }
    }

    /// Exhaustive variant identifier name for diagnostics and coverage tables
    /// (zero `Debug` formatting allocation).
    pub fn kind_name(&self) -> &'static str {
        use ExprKind::*;
        match self {
            Const(_) => "Const",
            ConstWords(_) => "ConstWords",
            Var(_) => "Var",
            NextVar(_) => "NextVar",
            Temp(_) => "Temp",
            Not(_) => "Not",
            And(_) => "And",
            Or(_) => "Or",
            BoolLut { .. } => "BoolLut",
            If(..) => "If",
            IntBin(..) => "IntBin",
            IntCmp(..) => "IntCmp",
            Neg(_) => "Neg",
            Eq(..) => "Eq",
            Convert(_) => "Convert",
            Exists { .. } => "Exists",
            Forall { .. } => "Forall",
            Choose { .. } => "Choose",
            Let { .. } => "Let",
            Apply(..) => "Apply",
            ValField(..) => "ValField",
            Slice { .. } => "Slice",
            Index { .. } => "Index",
            ExceptAt { .. } => "ExceptAt",
            ExceptIndex { .. } => "ExceptIndex",
            BitMember { .. } => "BitMember",
            BitSetOp(..) => "BitSetOp",
            BitCard(_) => "BitCard",
            Rank(_) => "Rank",
            Concat(_) => "Concat",
            Pack { .. } => "Pack",
            BitSet(_) => "BitSet",
            SeqLen(_) => "SeqLen",
            SeqIndex { .. } => "SeqIndex",
            SeqTail { .. } => "SeqTail",
            SeqAppend { .. } => "SeqAppend",
            SeqSub { .. } => "SeqSub",
            SortedOp { .. } => "SortedOp",
            SeqFilter { .. } => "SeqFilter",
            SeqConcat { .. } => "SeqConcat",
            UnionField { .. } => "UnionField",
            UnionFieldInt { .. } => "UnionFieldInt",
            OrderedSet { .. } => "OrderedSet",
            ConstElems { .. } => "ConstElems",
            IntRange(..) => "IntRange",
            Subsets { .. } => "Subsets",
            Fail(_) => "Fail",
            Filter { .. } => "Filter",
            MapSet { .. } => "MapSet",
            Collect { .. } => "Collect",
            Fold { .. } => "Fold",
            IterFold { .. } => "IterFold",
            UnionFold { .. } => "UnionFold",
            RankFlat { .. } => "RankFlat",
            Recode { .. } => "Recode",
            RankUnion { .. } => "RankUnion",
            Lookup { .. } => "Lookup",
            SortedMember { .. } => "SortedMember",
            SortedInsert { .. } => "SortedInsert",
            MapGet { .. } => "MapGet",
            MapPut { .. } => "MapPut",
            MapBuild { .. } => "MapBuild",
            MapMerge(..) => "MapMerge",
            MapDel { .. } => "MapDel",
            SortedMapGet { .. } => "SortedMapGet",
            SortedMapMember { .. } => "SortedMapMember",
            SortedMapPut { .. } => "SortedMapPut",
            SortedMapDel { .. } => "SortedMapDel",
            SortedMapBuild { .. } => "SortedMapBuild",
            SortedMapMerge(..) => "SortedMapMerge",
            SortedMapDom(_) => "SortedMapDom",
            SortedMapKeys { .. } => "SortedMapKeys",
            Enabled(_) => "Enabled",
            Tuple(_) => "Tuple",
            Call { .. } => "Call",
            RefOp { .. } => "RefOp",
            RefElems(_) => "RefElems",
            ValOp { .. } => "ValOp",
            Interp { .. } => "Interp",
        }
    }
}

impl Expr {
    /// Borrowed binder descriptor for `Let` and all 12 loop [`ExprKind`]
    /// variants (`None` for non-binding expressions).
    pub(crate) fn binder_parts(&self) -> Option<BinderParts<'_>> {
        match_binder_parts!(&*self.kind, BinderParts)
    }

    /// Mutable counterpart to [`Expr::binder_parts`].
    pub(crate) fn binder_parts_mut(&mut self) -> Option<BinderPartsMut<'_>> {
        match_binder_parts!(&mut *self.kind, BinderPartsMut)
    }

    /// Decompose a loop expression (excluding `Let`) into its binder(s),
    /// source, and bodies.
    pub(crate) fn loop_parts(&self) -> Option<BinderParts<'_>> {
        self.binder_parts().filter(|bp| bp.is_loop)
    }

    /// Mutable counterpart to [`Expr::loop_parts`].
    pub(crate) fn loop_parts_mut(&mut self) -> Option<BinderPartsMut<'_>> {
        self.binder_parts_mut().filter(|bp| bp.is_loop)
    }

    /// Whether this expression introduces any lexical `Temp` binding (`Let` or
    /// a loop construct).
    pub(crate) fn is_binder(&self) -> bool {
        self.binder_parts().is_some()
    }

    /// Call `f` on every direct sub-expression (in evaluation order), passing
    /// the slice of `Temp`s lexically bound by `self` around that child.
    /// For `Enabled(s)`, visits every expression in `s` with the statement-bound
    /// temps currently in scope around it.
    pub fn for_each_scoped_child(&self, f: &mut impl FnMut(&Expr, &[Temp])) {
        for_each_scoped_expr_child!(self, &*self.kind, f, iter, binder_parts, for_each_scoped_child, for_each_scoped_expr_deep);
    }

    /// Mutable counterpart to [`Expr::for_each_scoped_child`] (same children,
    /// scopes, and order).
    pub fn for_each_scoped_child_mut(&mut self, f: &mut impl FnMut(&mut Expr, &[Temp])) {
        for_each_scoped_expr_child!(
            self,
            &mut *self.kind,
            f,
            iter_mut,
            binder_parts_mut,
            for_each_scoped_child_mut,
            for_each_scoped_expr_deep_mut
        );
    }

    /// Call `f` on every direct sub-expression (in evaluation order).
    pub fn for_each_child(&self, f: &mut dyn FnMut(&Expr)) {
        self.for_each_scoped_child(&mut |c, _| f(c));
    }

    /// `for_each_child` with mutable access (same children, same order;
    /// for `Enabled`, the expressions of its statement tree).
    pub fn for_each_child_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        self.for_each_scoped_child_mut(&mut |c, _| f(c));
    }
}

impl Stmt {
    /// Exhaustive variant identifier name for diagnostics and coverage tables
    /// (`IfStmt` / `LetStmt` distinguish statements from `ExprKind::{If, Let}`
    /// in combined node-kind sets).
    pub fn kind_name(&self) -> &'static str {
        match self {
            Stmt::Stop => "Stop",
            Stmt::Emit => "Emit",
            Stmt::Branches(_) => "Branches",
            Stmt::Guard { .. } => "Guard",
            Stmt::If { .. } => "IfStmt",
            Stmt::Then { .. } => "Then",
            Stmt::Let { .. } => "LetStmt",
            Stmt::ForEach { .. } => "ForEach",
            Stmt::Assign { .. } => "Assign",
            Stmt::Error(_) => "Error",
            Stmt::Repeat { .. } => "Repeat",
            Stmt::Count(_) => "Count",
            Stmt::Compose { .. } => "Compose",
        }
    }

    /// The temp lexically bound by this statement over its body, if any.
    pub(crate) fn bound_temp(&self) -> Option<Temp> {
        match self {
            Stmt::Let { temp, .. } => Some(*temp),
            Stmt::ForEach { bind, .. } | Stmt::Repeat { bind, .. } => Some(*bind),
            Stmt::Stop
            | Stmt::Emit
            | Stmt::Branches(_)
            | Stmt::Guard { .. }
            | Stmt::If { .. }
            | Stmt::Then { .. }
            | Stmt::Assign { .. }
            | Stmt::Error(_)
            | Stmt::Compose { .. }
            | Stmt::Count(_) => None,
        }
    }

    /// Call `f` on every expression owned by statements in `self` (in
    /// evaluation order), passing the statement-bound temps in scope around it.
    pub fn for_each_scoped_expr_deep(&self, f: &mut impl FnMut(&Expr, &[Temp])) {
        fn walk(s: &Stmt, bound: &mut Vec<Temp>, f: &mut impl FnMut(&Expr, &[Temp])) {
            for_each_scoped_stmt_expr!(s, bound, f, walk, iter);
        }
        walk(self, &mut Vec::new(), f);
    }

    /// Mutable counterpart to [`Stmt::for_each_scoped_expr_deep`].
    pub fn for_each_scoped_expr_deep_mut(&mut self, f: &mut impl FnMut(&mut Expr, &[Temp])) {
        fn walk(s: &mut Stmt, bound: &mut Vec<Temp>, f: &mut impl FnMut(&mut Expr, &[Temp])) {
            for_each_scoped_stmt_expr!(s, bound, f, walk, iter_mut, mut);
        }
        walk(self, &mut Vec::new(), f);
    }

    /// Call `f` on the expression of every statement of the tree.
    pub fn for_each_expr_deep(&self, f: &mut dyn FnMut(&Expr)) {
        self.for_each_scoped_expr_deep(&mut |e, _| f(e));
    }

    /// `for_each_expr_deep` with mutable access.
    pub fn for_each_expr_deep_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        self.for_each_scoped_expr_deep_mut(&mut |e, _| f(e));
    }
}

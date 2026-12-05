//! Dispatch of the Cranelift encoded-value expression families (port of `cgen::expr::encoded`):
//! the map family to `maps.rs`, the value family of slices, indexing, EXCEPT updates, loop
//! builders and sequence operations to `sequences.rs`, and the set family to `sets.rs`.

use cranelift_codegen::ir::Value;

use super::super::gen::Gen;
use super::super::R;
use crate::ir::*;

impl Gen<'_, '_, '_> {
    pub(super) fn expr_encoded(&mut self, e: &Expr) -> R<Value> {
        match &*e.kind {
            // The value family: slices, indexing, EXCEPT updates, the loop builders
            // and the sequence operations (dispatched to `sequences.rs`).
            ExprKind::Slice { .. }
            | ExprKind::Index { .. }
            | ExprKind::ExceptAt { .. }
            | ExprKind::ExceptIndex { .. }
            | ExprKind::Filter { .. }
            | ExprKind::MapSet { .. }
            | ExprKind::Fold { .. }
            | ExprKind::IterFold { .. }
            | ExprKind::UnionFold { .. }
            | ExprKind::Collect { .. }
            | ExprKind::SeqLen(_)
            | ExprKind::SeqIndex { .. }
            | ExprKind::SeqTail { .. }
            | ExprKind::SeqSub { .. }
            | ExprKind::SeqFilter { .. }
            | ExprKind::SeqConcat { .. }
            | ExprKind::SeqAppend { .. } => self.seq_expr(e),
            // The map family (dispatched to `maps.rs`).
            ExprKind::MapGet { .. }
            | ExprKind::MapPut { .. }
            | ExprKind::MapBuild { .. }
            | ExprKind::MapMerge(..)
            | ExprKind::MapDel { .. }
            | ExprKind::SortedMapGet { .. }
            | ExprKind::SortedMapMember { .. }
            | ExprKind::SortedMapPut { .. }
            | ExprKind::SortedMapDel { .. }
            | ExprKind::SortedMapBuild { .. }
            | ExprKind::SortedMapMerge(..)
            | ExprKind::SortedMapDom(_) => self.map_expr(e),
            // The set family: bit sets, sorted sets, the ranks, the recodes, union
            // field access and the boxed builders (dispatched to `sets.rs`).
            ExprKind::BitMember { .. }
            | ExprKind::BitSetOp(..)
            | ExprKind::BitCard(..)
            | ExprKind::Rank(..)
            | ExprKind::Concat(..)
            | ExprKind::Pack { .. }
            | ExprKind::BitSet(..)
            | ExprKind::UnionField { .. }
            | ExprKind::UnionFieldInt { .. }
            | ExprKind::SortedMember { .. }
            | ExprKind::Recode { .. }
            | ExprKind::RankUnion { .. }
            | ExprKind::Lookup { .. }
            | ExprKind::RankFlat { .. }
            | ExprKind::SortedInsert { .. }
            | ExprKind::SortedOp { .. } => self.set_expr(e),
            _ => unreachable!("not an encoded-value expression"),
        }
    }
}

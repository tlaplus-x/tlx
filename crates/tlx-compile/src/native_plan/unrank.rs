//! Shared bitset-element unranking plan (`CODE-08`).
//!
//! Selects the unranking strategy (`Scalar`, `Flat`, `UnionFlat`, or `Nested`),
//! validates shape registrations and cardinalities, classifies nested fields
//! (including reversed product order, zero-width skips, and packed composite
//! scratch words), and reports exact word width and scratch cost once so
//! `native_plan`, `cgen`, and `jit` stay in lockstep while keeping C
//! formatting and Cranelift instruction emission local to each backend.

use tlx_layout::layout::{BitPos, FieldLayout, FieldLoc};
use tlx_layout::Shape;

use crate::types::Typing;

/// Complete, representation-independent description of how to unrank an
/// element of `elem` from a bitset rank `q`.
pub(crate) struct UnrankPlan {
    /// Raw encoded word width of the element (`0` for zero-word shapes).
    pub(crate) words: usize,
    /// Number of 1-word stack scratch buffers needed by packed composite
    /// bitfields (`UnrankFieldTarget::BitsScratch`).
    pub(crate) scratch_words: usize,
    /// Selected unranking strategy and nested field classification.
    pub(crate) kind: UnrankKind,
}

impl UnrankPlan {
    /// Buffer width (`>= 1`) used by `cgen` and `native_plan` for `R{k}[w]`.
    pub(crate) fn buf_words(&self) -> usize {
        self.words.max(1)
    }
}

/// Top-level unranking strategy for a bitset element shape.
pub(crate) enum UnrankKind {
    Scalar { card: u64 },
    Flat { radices: Vec<u64> },
    UnionFlat { arms: Vec<Vec<u64>> },
    Nested(UnrankNode),
}

/// Recursive unranking node for general rankable shapes (products, unions,
/// word-ranked bitsets, and interval-ranked sets).
pub(crate) enum UnrankNode {
    /// Scalar (`Int` / `Atom` / `Bool`) or word-ranked set leaf: writes `q`
    /// iff `has_word` is true.
    Word { has_word: bool },
    /// Interval-ranked set leaf: looks up `table[q]`.
    IntervalSet { table: Vec<u64> },
    /// Empty interval set (`Shape::Never`): no-op.
    EmptyIntervalSet,
    /// Tuple or Record fields in **reversed** (least-significant-digit-first)
    /// extraction order.
    Product(Vec<UnrankField>),
    /// Tagged union arms in tag order `0..`, each paired with its cardinality.
    Union(Vec<(u64, UnrankNode)>),
}

/// One field extracted from a product's mixed-radix rank `q`.
pub(crate) struct UnrankField {
    pub(crate) card: u64,
    pub(crate) target: UnrankFieldTarget,
}

/// Where an unranked product field writes its value.
pub(crate) enum UnrankFieldTarget {
    /// Packed bitfield leaf (`is_scalar || word_ranked_set`): writes directly
    /// with 0 scratch words.
    BitsDirect(BitPos),
    /// Packed composite bitfield: requires a 1-word scratch buffer unranked
    /// via `inner`, then bit-packed into `pos`.
    BitsScratch { pos: BitPos, inner: UnrankNode },
    /// Word-aligned field with `words > 0`: unranked directly at `off + word_off`.
    Words { word_off: usize, inner: UnrankNode },
    /// Zero-width word-aligned field: divide `q` by `card`, emit no writes.
    Skip,
}

/// Validate unranking capability for `elem` and compute its shared plan.
pub(crate) fn plan_unrank(ty: &Typing, elem: &Shape) -> Result<UnrankPlan, String> {
    if elem.is_scalar() {
        return Ok(UnrankPlan {
            words: tlx_layout::layout::words(elem),
            scratch_words: 0,
            kind: UnrankKind::Scalar { card: elem.cardinality().unwrap_or(1) },
        });
    }
    if let Some(radices) = crate::lower::flat_radices(elem) {
        return Ok(UnrankPlan { words: tlx_layout::layout::words(elem), scratch_words: 0, kind: UnrankKind::Flat { radices } });
    }
    if let Some(arms) = crate::lower::union_radices(elem) {
        let sid = ty.lookup(elem).ok_or_else(|| "unregistered shape".to_string())?;
        return Ok(UnrankPlan { words: ty.words(sid) as usize, scratch_words: 0, kind: UnrankKind::UnionFlat { arms } });
    }
    if crate::lower::rankable(elem) {
        let sid = ty.lookup(elem).ok_or_else(|| "unregistered shape".to_string())?;
        let mut scratch_words = 0usize;
        let node = plan_node(ty, elem, &mut scratch_words)?;
        return Ok(UnrankPlan { words: ty.words(sid) as usize, scratch_words, kind: UnrankKind::Nested(node) });
    }
    Err("bitset of composite elements".into())
}

fn plan_node(ty: &Typing, s: &Shape, scratch_words: &mut usize) -> Result<UnrankNode, String> {
    match s {
        Shape::Int { .. } | Shape::Atom(_) | Shape::Bool => Ok(UnrankNode::Word { has_word: tlx_layout::layout::words(s) > 0 }),
        Shape::Set { .. } if crate::lower::word_ranked_set(s) => {
            let sid = ty.lookup(s).ok_or_else(|| "unregistered shape".to_string())?;
            Ok(UnrankNode::Word { has_word: ty.words(sid) > 0 })
        }
        Shape::Set { .. } if crate::lower::interval_ranked_set(s) => {
            let table = crate::lower::interval_unrank_table(s).expect("interval_ranked_set");
            Ok(UnrankNode::IntervalSet { table })
        }
        Shape::Set { elem, witness: tlx_layout::SetWitness::Interval, .. } if **elem == Shape::Never => Ok(UnrankNode::EmptyIntervalSet),
        Shape::Tuple(_) | Shape::Record(_) => {
            let parts: Vec<&Shape> = match s {
                Shape::Tuple(es) => es.iter().collect(),
                Shape::Record(fs) => fs.iter().map(|(_, f)| f).collect(),
                _ => unreachable!(),
            };
            let fl = FieldLayout::of_shape(s).expect("Tuple or Record");
            let mut fields = Vec::with_capacity(parts.len());
            for (p, loc) in parts.iter().zip(fl.locs.iter().copied()).rev() {
                let Some(card) = p.cardinality() else {
                    return Err("unranked part without cardinality".into());
                };
                let target = match loc {
                    FieldLoc::Bits(pos) => {
                        if p.is_scalar() || crate::lower::word_ranked_set(p) {
                            UnrankFieldTarget::BitsDirect(pos)
                        } else {
                            *scratch_words += 1;
                            let inner = plan_node(ty, p, scratch_words)?;
                            UnrankFieldTarget::BitsScratch { pos, inner }
                        }
                    }
                    FieldLoc::Words(word_off) => {
                        if tlx_layout::layout::words(p) > 0 {
                            let inner = plan_node(ty, p, scratch_words)?;
                            UnrankFieldTarget::Words { word_off, inner }
                        } else {
                            UnrankFieldTarget::Skip
                        }
                    }
                };
                fields.push(UnrankField { card, target });
            }
            Ok(UnrankNode::Product(fields))
        }
        Shape::Union(arms) => {
            let mut out = Vec::with_capacity(arms.len());
            for a in arms.iter() {
                let Some(card) = a.cardinality() else {
                    return Err("unranked arm without cardinality".into());
                };
                out.push((card, plan_node(ty, a, scratch_words)?));
            }
            Ok(UnrankNode::Union(out))
        }
        _ => Err("bitset of composite elements".into()),
    }
}

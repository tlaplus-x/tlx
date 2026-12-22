//! TLC-order comparison directly on canonical encoded `LayoutNode` words.
//!
//! `LayoutNode::cmp_tlc_words` returns `Some(ord)` only when
//! `tlx_value::order::cmp_tlc(&decode(a), &decode(b))` is guaranteed to return
//! `Ok(ord)` without raising a TLC incomparable-value error. Otherwise it
//! returns `None` so callers fall back to `Value` comparison.

use std::cmp::Ordering;

use crate::layout::{FieldLoc, MapDims, SlotLayout, SortedMapDims};
use crate::shape::FcnWitness;
use crate::store::StoreRef;
use tlx_value::orbit_cmp::{
    check_fcn_group_compatible, check_fcn_self_orbit_safe, check_set_self_orbit_safe, common_cmp_kind, for_each_repeated_nonzero_len_group,
    has_any_moved_atom, is_orbit_cmp_safe_value_with_layout, value_cmp_kind,
};
use tlx_value::{SymAtom, Value};

use super::static_order::{atom_all_comparable, cmp_record_vs_len, cmp_static_union_arms};
use super::{Kind, LayoutNode, MapLayout};

/// Precomputed ordering invariants for a [`LayoutNode`].
#[derive(Clone, Copy, Debug)]
pub(super) struct OrderFacts {
    /// Raw unsigned slice comparison (`a[..words].cmp(&b[..words])`) agrees
    /// unconditionally with `tlx_value::order::cmp_tlc` on canonical encodings.
    pub(super) raw_word_order: bool,
    /// Finite `unrank(0..card)` is strictly increasing in `cmp_tlc` and every
    /// pair in the universe is TLC-comparable (used for bitset sets and `Map`
    /// key domains).
    pub(super) rank_in_tlc_order: bool,
    /// Every valid pair of encodings of this node (including images under any
    /// type-preserving model-value permutation) is guaranteed TLC-comparable
    /// and ordered by `cmp_tlc_words` without error or `None` fallback.
    pub(super) orbit_cmp_safe: bool,
    /// Like `orbit_cmp_safe`, except fixed-position `Kind::Ref` slots (top-level
    /// or inside `Record`/`Tuple`) are allowed and validated per-state on the
    /// `Store` (each `Ref` slot is only ever compared against permutations of
    /// itself, never cross-compared with another `Ref` slot).
    pub(super) orbit_cmp_safe_modulo_ref: bool,
    /// This node or an active child may hold a `Dyn` handle.
    pub(super) has_dyn: bool,
    /// This node or an active child may hold a `Ref` handle.
    pub(super) has_ref: bool,
}

impl OrderFacts {
    pub(super) fn of(kind: &Kind, card: Option<u64>) -> OrderFacts {
        match kind {
            Kind::Never => OrderFacts {
                raw_word_order: false,
                rank_in_tlc_order: false,
                orbit_cmp_safe: false,
                orbit_cmp_safe_modulo_ref: false,
                has_dyn: false,
                has_ref: false,
            },
            Kind::Bool => OrderFacts {
                raw_word_order: true,
                rank_in_tlc_order: true,
                orbit_cmp_safe: true,
                orbit_cmp_safe_modulo_ref: true,
                has_dyn: false,
                has_ref: false,
            },
            Kind::Int { lo, hi } => {
                let ok = lo <= hi;
                OrderFacts {
                    raw_word_order: ok,
                    rank_in_tlc_order: ok,
                    orbit_cmp_safe: ok,
                    orbit_cmp_safe_modulo_ref: ok,
                    has_dyn: false,
                    has_ref: false,
                }
            }
            Kind::Atom(u) => {
                let ok = !u.is_empty() && atom_all_comparable(u);
                OrderFacts {
                    raw_word_order: ok,
                    rank_in_tlc_order: ok,
                    orbit_cmp_safe: ok,
                    orbit_cmp_safe_modulo_ref: ok,
                    has_dyn: false,
                    has_ref: false,
                }
            }
            Kind::Dyn => OrderFacts {
                raw_word_order: false,
                rank_in_tlc_order: false,
                orbit_cmp_safe: false,
                orbit_cmp_safe_modulo_ref: false,
                has_dyn: true,
                has_ref: false,
            },
            Kind::Ref(_) => OrderFacts {
                raw_word_order: false,
                rank_in_tlc_order: false,
                orbit_cmp_safe: false,
                orbit_cmp_safe_modulo_ref: true,
                has_dyn: false,
                has_ref: true,
            },
            Kind::Set { elem, max_card, bitset, witness, .. } => {
                let empty_only = *max_card == 0 || *bitset == Some(0);
                let no_extra = *witness != crate::shape::SetWitness::Dynamic;
                let safe = empty_only
                    || match bitset {
                        Some(_) => elem.order.rank_in_tlc_order,
                        None => elem.order.raw_word_order || (*max_card <= 64 && elem.order.orbit_cmp_safe),
                    };
                OrderFacts {
                    raw_word_order: no_extra && (empty_only || (bitset.is_none() && elem.order.raw_word_order)),
                    rank_in_tlc_order: card.is_some()
                        && no_extra
                        && ((empty_only && card == Some(1)) || *witness == crate::shape::SetWitness::Interval),
                    orbit_cmp_safe: safe,
                    orbit_cmp_safe_modulo_ref: safe,
                    has_dyn: !empty_only && elem.order.has_dyn,
                    has_ref: !empty_only && elem.order.has_ref,
                }
            }
            Kind::Fcn { dom, range, witness, key_variants, .. } => {
                let no_extra = *witness != FcnWitness::Dynamic && key_variants.is_empty();
                let safe = key_variants.is_empty() && (dom.is_empty() || (fcn_dom_orbit_cmp_safe(dom) && range.order.orbit_cmp_safe));
                OrderFacts {
                    raw_word_order: no_extra && (dom.is_empty() || range.order.raw_word_order),
                    rank_in_tlc_order: card.is_some() && no_extra && (dom.is_empty() || range.order.rank_in_tlc_order),
                    orbit_cmp_safe: safe,
                    orbit_cmp_safe_modulo_ref: safe,
                    has_dyn: !dom.is_empty() && range.order.has_dyn,
                    has_ref: !dom.is_empty() && range.order.has_ref,
                }
            }
            Kind::Map { key, range, max_card, layout, witness } => match layout {
                MapLayout::Dense { universe, .. } => {
                    let empty_only = *max_card == 0 || *universe == 0 || range.card == Some(0);
                    let safe = empty_only || (key.order.rank_in_tlc_order && range.order.orbit_cmp_safe);
                    OrderFacts {
                        raw_word_order: empty_only && *witness != FcnWitness::Dynamic,
                        rank_in_tlc_order: empty_only && card == Some(1),
                        orbit_cmp_safe: safe,
                        orbit_cmp_safe_modulo_ref: safe,
                        has_dyn: !empty_only && (key.order.has_dyn || range.order.has_dyn),
                        has_ref: !empty_only && (key.order.has_ref || range.order.has_ref),
                    }
                }
                MapLayout::Sorted { .. } => {
                    let empty_only = *max_card == 0 || key.card == Some(0) || range.card == Some(0);
                    let safe = empty_only
                        || (range.order.orbit_cmp_safe && (key.order.raw_word_order || (*max_card <= 64 && key.order.orbit_cmp_safe)));
                    OrderFacts {
                        raw_word_order: empty_only && *witness != FcnWitness::Dynamic,
                        rank_in_tlc_order: false,
                        orbit_cmp_safe: safe,
                        orbit_cmp_safe_modulo_ref: safe,
                        has_dyn: !empty_only && (key.order.has_dyn || range.order.has_dyn),
                        has_ref: !empty_only && (key.order.has_ref || range.order.has_ref),
                    }
                }
            },
            Kind::Record { fields, .. } => OrderFacts {
                raw_word_order: fields.iter().all(|(_, n, _)| n.order.raw_word_order),
                rank_in_tlc_order: card.is_some() && fields.iter().all(|(_, n, _)| n.order.rank_in_tlc_order),
                orbit_cmp_safe: fields.iter().all(|(_, n, _)| n.order.orbit_cmp_safe),
                orbit_cmp_safe_modulo_ref: fields.iter().all(|(_, n, _)| n.order.orbit_cmp_safe_modulo_ref),
                has_dyn: fields.iter().any(|(_, n, _)| n.order.has_dyn),
                has_ref: fields.iter().any(|(_, n, _)| n.order.has_ref),
            },
            Kind::Tuple { elems, .. } => OrderFacts {
                raw_word_order: elems.iter().all(|(n, _)| n.order.raw_word_order),
                rank_in_tlc_order: card.is_some() && elems.iter().all(|(n, _)| n.order.rank_in_tlc_order),
                orbit_cmp_safe: elems.iter().all(|(n, _)| n.order.orbit_cmp_safe),
                orbit_cmp_safe_modulo_ref: elems.iter().all(|(n, _)| n.order.orbit_cmp_safe_modulo_ref),
                has_dyn: elems.iter().any(|(n, _)| n.order.has_dyn),
                has_ref: elems.iter().any(|(n, _)| n.order.has_ref),
            },
            Kind::Seq { elem, max_len, .. } => {
                let empty_only = *max_len == 0 || elem.card == Some(0);
                let safe = empty_only || elem.order.orbit_cmp_safe;
                OrderFacts {
                    raw_word_order: empty_only || elem.order.raw_word_order,
                    rank_in_tlc_order: card.is_some() && (empty_only || elem.order.rank_in_tlc_order),
                    orbit_cmp_safe: safe,
                    orbit_cmp_safe_modulo_ref: safe,
                    has_dyn: !empty_only && elem.order.has_dyn,
                    has_ref: !empty_only && elem.order.has_ref,
                }
            }
            Kind::Union { arms, .. } => {
                let ordered = !arms.is_empty() && union_arms_strictly_tlc_ordered(arms);
                let comparable = ordered || union_arms_all_comparable(arms);
                let safe = comparable && arms.iter().all(|a| a.order.orbit_cmp_safe);
                OrderFacts {
                    raw_word_order: ordered && arms.iter().all(|a| a.order.raw_word_order),
                    rank_in_tlc_order: card.is_some() && ordered && arms.iter().all(|a| a.order.rank_in_tlc_order),
                    orbit_cmp_safe: safe,
                    orbit_cmp_safe_modulo_ref: safe,
                    has_dyn: arms.iter().any(|a| a.order.has_dyn),
                    has_ref: arms.iter().any(|a| a.order.has_ref),
                }
            }
        }
    }
}

impl LayoutNode {
    /// Whether this node or any active child may hold a `Dyn` or `Ref` handle.
    #[inline]
    pub fn has_dyn_or_ref(&self) -> bool {
        self.order.has_dyn || self.order.has_ref
    }

    /// Whether this node or any active child may hold a `Dyn` handle.
    #[inline]
    pub fn has_dyn(&self) -> bool {
        self.order.has_dyn
    }

    /// Whether this node or any active child may hold a `Ref` handle.
    #[inline]
    pub fn has_ref(&self) -> bool {
        self.order.has_ref
    }

    /// Whether raw unsigned slice comparison agrees unconditionally with
    /// `cmp_tlc` on canonical encodings of this node.
    #[inline]
    pub fn is_raw_word_order(&self) -> bool {
        self.order.raw_word_order
    }

    /// Whether finite `unrank(0..card)` is strictly increasing in `cmp_tlc`
    /// and every pair in the universe is TLC-comparable.
    #[inline]
    pub fn is_rank_in_tlc_order(&self) -> bool {
        self.order.rank_in_tlc_order
    }

    /// Whether every valid pair of encodings of this node (including images
    /// under any type-preserving model-value permutation) is guaranteed
    /// TLC-comparable and ordered by `cmp_tlc_words` without error.
    #[inline]
    pub fn is_orbit_cmp_safe(&self) -> bool {
        self.order.orbit_cmp_safe
    }

    /// Whether this node is guaranteed TLC-comparable across any orbit once
    /// each fixed-position `Ref` slot inside it is verified orbit-safe on the
    /// value store.
    #[inline]
    pub fn is_orbit_cmp_safe_modulo_ref(&self) -> bool {
        self.order.orbit_cmp_safe_modulo_ref
    }

    /// Compare two canonical encodings of this node's shape in TLC's value
    /// order (`tlx_value::order::cmp_tlc`) directly on encoded words, without
    /// decoding into heap `Value`s.
    ///
    /// Returns `Some(ord)` only when `cmp_tlc(&decode(a), &decode(b))` is
    /// guaranteed to return `Ok(ord)`. Returns `None` when TLC comparison
    /// would error (e.g. incomparable union arms, mixed typed model values, or
    /// maps with incomparable key pairs) or when the representation does not
    /// directly expose TLC order (`Dyn`, large non-word-ordered sets, or
    /// exotic cross-arm unions), so callers can fall back to `Value`
    /// comparison.
    pub fn cmp_tlc_words(&self, a: &[u64], b: &[u64]) -> Option<Ordering> {
        if a.len() < self.words || b.len() < self.words {
            return None;
        }
        self.cmp_words(a, b)
    }

    fn cmp_words(&self, a: &[u64], b: &[u64]) -> Option<Ordering> {
        if self.order.raw_word_order {
            if let Kind::Seq { max_len, slot, .. } = &self.kind {
                return cmp_seq_raw(*max_len, *slot, a, b);
            }
            return Some(a[..self.words].cmp(&b[..self.words]));
        }
        match &self.kind {
            Kind::Never | Kind::Dyn => None,
            Kind::Bool | Kind::Int { .. } => Some(a[0].cmp(&b[0])),
            Kind::Atom(u) => cmp_atom(u, a[0], b[0]),
            Kind::Ref(store) => crate::store::cmp_tlc(store, a[0], b[0]).ok(),
            Kind::Set { elem, max_card, bitset: Some(n), .. } => cmp_set_bitset(elem, *max_card, *n, a, b),
            Kind::Set { elem, max_card, bitset: None, .. } => cmp_set_sorted(elem, *max_card, a, b),
            Kind::Fcn { dom, range, slot, .. } => cmp_fcn(dom.len(), range, *slot, a, b),
            Kind::Map { key, range, max_card, layout: MapLayout::Dense { universe, dims }, .. } => {
                cmp_map(key, range, *max_card, *universe, *dims, a, b)
            }
            Kind::Map { key, range, layout: MapLayout::Sorted { dims }, .. } => cmp_map_sorted(key, range, *dims, a, b),
            Kind::Record { fields, .. } => cmp_locs(fields.iter().map(|(_, n, loc)| (n, *loc)), a, b),
            Kind::Tuple { elems, .. } => cmp_locs(elems.iter().map(|(n, loc)| (n, *loc)), a, b),
            Kind::Seq { elem, max_len, slot, .. } => cmp_seq(elem, *max_len, *slot, a, b),
            Kind::Union { arms, .. } => cmp_union(arms, a, b),
        }
    }

    #[inline]
    fn cmp_loc(&self, a: &[u64], b: &[u64], loc: FieldLoc) -> Option<Ordering> {
        match loc {
            FieldLoc::Words(o) => self.cmp_words(&a[o..], &b[o..]),
            FieldLoc::Bits(pos) => self.cmp_words(&[pos.extract(a)], &[pos.extract(b)]),
        }
    }
}

#[inline]
fn cmp_atom(u: &[Value], a: u64, b: u64) -> Option<Ordering> {
    let va = u.get(a as usize)?;
    let vb = u.get(b as usize)?;
    if a == b {
        Some(Ordering::Equal)
    } else {
        tlx_value::order::cmp_tlc(va, vb).ok()
    }
}

fn cmp_locs<'a>(locs: impl Iterator<Item = (&'a LayoutNode, FieldLoc)>, a: &[u64], b: &[u64]) -> Option<Ordering> {
    for (n, loc) in locs {
        let c = n.cmp_loc(a, b, loc)?;
        if c != Ordering::Equal {
            return Some(c);
        }
    }
    Some(Ordering::Equal)
}

fn cmp_set_bitset(elem: &LayoutNode, max_card: usize, universe: u64, a: &[u64], b: &[u64]) -> Option<Ordering> {
    let bw = universe.div_ceil(64) as usize;
    let (sa, sb) = (&a[..bw], &b[..bw]);
    if elem.order.rank_in_tlc_order {
        return Some(cmp_bitset_tlc(sa, sb));
    }
    let ca: u32 = sa.iter().map(|w| w.count_ones()).sum();
    let cb: u32 = sb.iter().map(|w| w.count_ones()).sum();
    if ca as usize > max_card || cb as usize > max_card {
        return None;
    }
    let c = ca.cmp(&cb);
    if c != Ordering::Equal {
        return Some(c);
    }
    (sa == sb).then_some(Ordering::Equal)
}

fn cmp_set_sorted(elem: &LayoutNode, max_card: usize, a: &[u64], b: &[u64]) -> Option<Ordering> {
    let la = usize::try_from(a[0]).ok()?;
    let lb = usize::try_from(b[0]).ok()?;
    if la > max_card || lb > max_card {
        return None;
    }
    let c = la.cmp(&lb);
    if c != Ordering::Equal || la == 0 {
        return Some(c);
    }
    let ew = elem.words;
    if ew == 0 {
        return None;
    }
    if elem.order.raw_word_order {
        return Some(a[1..1 + la * ew].cmp(&b[1..1 + la * ew]));
    }
    if la == 1 {
        return elem.cmp_words(&a[1..], &b[1..]);
    }
    if !elem.order.has_dyn && !elem.order.has_ref && a[1..1 + la * ew] == b[1..1 + la * ew] {
        return Some(Ordering::Equal);
    }
    if la > 64 {
        return None;
    }
    let mut oa = [0usize; 64];
    let mut ob = [0usize; 64];
    sort_elem_indices(elem, &a[1..], ew, la, &mut oa[..la])?;
    sort_elem_indices(elem, &b[1..], ew, la, &mut ob[..la])?;
    for i in 0..la {
        let c = elem.cmp_words(&a[1 + oa[i] * ew..], &b[1 + ob[i] * ew..])?;
        if c != Ordering::Equal {
            return Some(c);
        }
    }
    Some(Ordering::Equal)
}

fn cmp_fcn(dom_len: usize, range: &LayoutNode, slot: SlotLayout, a: &[u64], b: &[u64]) -> Option<Ordering> {
    if dom_len == 0 {
        return Some(Ordering::Equal);
    }
    if range.order.raw_word_order {
        let payload = slot.array_words(dom_len);
        return Some(a[..payload].cmp(&b[..payload]));
    }
    for i in 0..dom_len {
        let c = range.cmp_loc(a, b, slot.loc(0, i))?;
        if c != Ordering::Equal {
            return Some(c);
        }
    }
    Some(Ordering::Equal)
}

fn cmp_map(key: &LayoutNode, range: &LayoutNode, max_card: usize, universe: u64, dims: MapDims, a: &[u64], b: &[u64]) -> Option<Ordering> {
    let bw = dims.bitset_words;
    let (da, db) = (&a[..bw], &b[..bw]);
    if da.iter().all(|&w| w == 0) && db.iter().all(|&w| w == 0) {
        return Some(Ordering::Equal);
    }
    if max_card == 0 {
        return None;
    }
    // Only compare map domains directly when every pair of keys in the key
    // universe is TLC-comparable in rank order; otherwise TLC's domain
    // comparison can raise an incomparable-value error (e.g. a tuple key
    // aligning a typed model value against a string).
    if !key.order.rank_in_tlc_order {
        return None;
    }
    let c = cmp_bitset_tlc(da, db);
    if c != Ordering::Equal {
        return Some(c);
    }
    for (wi, &word) in da.iter().enumerate() {
        let mut m = word;
        while m != 0 {
            let r = wi * 64 + m.trailing_zeros() as usize;
            m &= m - 1;
            if r >= universe as usize {
                return None;
            }
            let c = range.cmp_loc(a, b, dims.slot_loc(r))?;
            if c != Ordering::Equal {
                return Some(c);
            }
        }
    }
    Some(Ordering::Equal)
}

fn cmp_map_sorted(key: &LayoutNode, range: &LayoutNode, dims: SortedMapDims, a: &[u64], b: &[u64]) -> Option<Ordering> {
    let la = usize::try_from(a[0]).ok()?;
    let lb = usize::try_from(b[0]).ok()?;
    if la > dims.max_card || lb > dims.max_card {
        return None;
    }
    let c = la.cmp(&lb);
    if c != Ordering::Equal || la == 0 {
        return Some(c);
    }
    let (kw, ew) = (dims.key_words, dims.entry_words());
    if kw == 0 {
        return None;
    }
    if key.order.raw_word_order {
        for i in 0..la {
            let o = 1 + i * ew;
            let c = a[o..o + kw].cmp(&b[o..o + kw]);
            if c != Ordering::Equal {
                return Some(c);
            }
        }
        for i in 0..la {
            let vo = 1 + i * ew + kw;
            let c = range.cmp_words(&a[vo..], &b[vo..])?;
            if c != Ordering::Equal {
                return Some(c);
            }
        }
        return Some(Ordering::Equal);
    }
    if la == 1 {
        let c = key.cmp_words(&a[1..], &b[1..])?;
        if c != Ordering::Equal {
            return Some(c);
        }
        return range.cmp_words(&a[1 + kw..], &b[1 + kw..]);
    }
    if la > 64 {
        return None;
    }
    let mut oa = [0usize; 64];
    let mut ob = [0usize; 64];
    sort_elem_indices(key, &a[1..], ew, la, &mut oa[..la])?;
    sort_elem_indices(key, &b[1..], ew, la, &mut ob[..la])?;
    for i in 0..la {
        let c = key.cmp_words(&a[1 + oa[i] * ew..], &b[1 + ob[i] * ew..])?;
        if c != Ordering::Equal {
            return Some(c);
        }
    }
    for i in 0..la {
        let c = range.cmp_words(&a[1 + oa[i] * ew + kw..], &b[1 + ob[i] * ew + kw..])?;
        if c != Ordering::Equal {
            return Some(c);
        }
    }
    Some(Ordering::Equal)
}

fn cmp_seq_raw(max_len: usize, slot: SlotLayout, a: &[u64], b: &[u64]) -> Option<Ordering> {
    let la = usize::try_from(a[0]).ok()?;
    let lb = usize::try_from(b[0]).ok()?;
    if la > max_len || lb > max_len {
        return None;
    }
    let c = la.cmp(&lb);
    if c != Ordering::Equal || la == 0 {
        return Some(c);
    }
    let active = slot.array_words(la);
    Some(a[1..1 + active].cmp(&b[1..1 + active]))
}

fn cmp_seq(elem: &LayoutNode, max_len: usize, slot: SlotLayout, a: &[u64], b: &[u64]) -> Option<Ordering> {
    let la = usize::try_from(a[0]).ok()?;
    let lb = usize::try_from(b[0]).ok()?;
    if la > max_len || lb > max_len {
        return None;
    }
    let c = la.cmp(&lb);
    if c != Ordering::Equal || la == 0 {
        return Some(c);
    }
    for i in 0..la {
        let c = elem.cmp_loc(a, b, slot.loc(1, i))?;
        if c != Ordering::Equal {
            return Some(c);
        }
    }
    Some(Ordering::Equal)
}

fn cmp_union(arms: &[LayoutNode], a: &[u64], b: &[u64]) -> Option<Ordering> {
    let ia = usize::try_from(a[0]).ok()?;
    let ib = usize::try_from(b[0]).ok()?;
    let arm_a = arms.get(ia)?;
    let arm_b = arms.get(ib)?;
    if ia == ib {
        return arm_a.cmp_words(&a[1..], &b[1..]);
    }
    if let Some(c) = cmp_static_union_arms(&arm_a.kind, &arm_b.kind) {
        return Some(c);
    }
    // Runtime untyped model value inside a mixed Atom arm (e.g. untyped MV + Str).
    if is_untyped_mv_in_atom(&arm_a.kind, &a[1..]) && !is_atom_or_open(&arm_b.kind) {
        return Some(Ordering::Less);
    }
    if is_untyped_mv_in_atom(&arm_b.kind, &b[1..]) && !is_atom_or_open(&arm_a.kind) {
        return Some(Ordering::Greater);
    }
    // Runtime sequence length vs fixed record field count: unequal lengths
    // order by cardinality, empty vs empty is equal, and equal non-zero lengths
    // compare integer vs string domain keys (incomparable in TLC -> None).
    match (&arm_a.kind, &arm_b.kind) {
        (Kind::Record { fields: fa, .. }, Kind::Seq { max_len, .. }) => {
            let lb = usize::try_from(b[1]).ok()?;
            (lb <= *max_len).then(|| cmp_record_vs_len(fa.len(), lb)).flatten()
        }
        (Kind::Seq { max_len, .. }, Kind::Record { fields: fb, .. }) => {
            let la = usize::try_from(a[1]).ok()?;
            (la <= *max_len).then(|| cmp_record_vs_len(fb.len(), la).map(Ordering::reverse)).flatten()
        }
        _ => None,
    }
}

#[inline]
fn is_atom_or_open(kind: &Kind) -> bool {
    matches!(kind, Kind::Atom(_) | Kind::Dyn | Kind::Ref(_) | Kind::Union { .. })
}

#[inline]
fn is_untyped_mv_in_atom(kind: &Kind, words: &[u64]) -> bool {
    match kind {
        Kind::Atom(u) => matches!(u.get(words[0] as usize), Some(Value::ModelValue(s)) if s.model_value_type().is_none()),
        _ => false,
    }
}

/// Whether `arms` are strictly increasing in TLC's value order across every
/// pair of distinct arm indices `i < j`.
fn union_arms_strictly_tlc_ordered(arms: &[LayoutNode]) -> bool {
    arms.windows(2).all(|w| cmp_static_union_arms(&w[0].kind, &w[1].kind) == Some(Ordering::Less))
}

/// Whether two distinct union arms are statically TLC-comparable regardless of
/// runtime payload (shared by `OrderFacts` and encoded-word orbit-safety checks).
#[inline]
fn union_arm_pair_comparable(a: &Kind, b: &Kind) -> bool {
    cmp_static_union_arms(a, b).is_some()
        || matches!(
            (a, b),
            (Kind::Record { fields, .. }, Kind::Seq { max_len, .. })
                | (Kind::Seq { max_len, .. }, Kind::Record { fields, .. })
                if fields.is_empty() || fields.len() > *max_len
        )
}

/// Whether every pair of distinct arms `(i, j)` is statically TLC-comparable
/// (regardless of arm-index order), so `cmp_union` always returns `Some(ord)`.
fn union_arms_all_comparable(arms: &[LayoutNode]) -> bool {
    !arms.is_empty() && (0..arms.len()).all(|i| (i + 1..arms.len()).all(|j| union_arm_pair_comparable(&arms[i].kind, &arms[j].kind)))
}

/// Whether `dom` of a `Shape::Fcn` is strictly ascending in `cmp_tlc` and
/// every pair of keys (including images under any type-preserving model-value
/// permutation) is guaranteed TLC-comparable.
fn fcn_dom_orbit_cmp_safe(dom: &[Value]) -> bool {
    if !dom.iter().all(tlx_value::order::self_comparison_is_inert)
        || !dom.windows(2).all(|w| tlx_value::order::cmp_tlc(&w[0], &w[1]).ok() == Some(Ordering::Less))
    {
        return false;
    }
    // Scalar domain: all non-untyped-model-value entries must share one TLC kind.
    let mut kind: Option<u8> = None;
    let mut mv_ty: Option<char> = None;
    let mut all_scalar = true;
    for v in dom {
        match v {
            Value::Bool(_) => {
                if kind.is_some_and(|k| k != 1) {
                    return false;
                }
                kind = Some(1);
            }
            Value::Int(_) => {
                if kind.is_some_and(|k| k != 2) {
                    return false;
                }
                kind = Some(2);
            }
            Value::Str(_) => {
                if kind.is_some_and(|k| k != 3) {
                    return false;
                }
                kind = Some(3);
            }
            Value::ModelValue(s) => {
                if let Some(t) = s.model_value_type() {
                    if kind.is_some_and(|k| k != 4) || mv_ty.is_some_and(|p| p != t) {
                        return false;
                    }
                    kind = Some(4);
                    mv_ty = Some(t);
                }
            }
            _ => {
                all_scalar = false;
                break;
            }
        }
    }
    if all_scalar {
        return true;
    }
    // Compound domain keys: safe unconditionally when no model value appears
    // (fixed under all symmetry permutations).
    fn has_model_value(v: &Value) -> bool {
        match v {
            Value::ModelValue(_) => true,
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Interval(..) => false,
            Value::Set(es) | Value::Tuple(es) => es.iter().any(has_model_value),
            Value::Record(fs) => fs.iter().any(|(_, e)| has_model_value(e)),
            Value::Fcn(ps, _) => ps.iter().any(|(k, e)| has_model_value(k) || has_model_value(e)),
            Value::LazySet(_) | Value::LazyFcn(_) => true,
        }
    }
    !dom.iter().any(has_model_value)
}

/// Compare two equal-length bitsets in TLC set/domain order: cardinality
/// (popcount) first, then lowest differing set bit (smaller element wins).
#[inline]
fn cmp_bitset_tlc(a: &[u64], b: &[u64]) -> Ordering {
    if a.len() == 1 {
        let (wa, wb) = (a[0], b[0]);
        let c = wa.count_ones().cmp(&wb.count_ones());
        if c != Ordering::Equal || wa == wb {
            return c;
        }
        let bit = 1u64 << (wa ^ wb).trailing_zeros();
        return if wa & bit != 0 { Ordering::Less } else { Ordering::Greater };
    }
    let ca: u32 = a.iter().map(|w| w.count_ones()).sum();
    let cb: u32 = b.iter().map(|w| w.count_ones()).sum();
    let c = ca.cmp(&cb);
    if c != Ordering::Equal {
        return c;
    }
    for (&wa, &wb) in a.iter().zip(b) {
        let diff = wa ^ wb;
        if diff != 0 {
            let bit = 1u64 << diff.trailing_zeros();
            return if wa & bit != 0 { Ordering::Less } else { Ordering::Greater };
        }
    }
    Ordering::Equal
}

/// Insertion-sort element indices `0..len` of a sorted-array set into TLC
/// order using `elem.cmp_words`; returns `None` if any comparison fails.
fn sort_elem_indices(elem: &LayoutNode, data: &[u64], ew: usize, len: usize, out: &mut [usize]) -> Option<()> {
    for i in 0..len {
        let mut j = i;
        let cur = &data[i * ew..];
        while j > 0 {
            let prev = out[j - 1];
            if elem.cmp_words(cur, &data[prev * ew..])? != Ordering::Less {
                break;
            }
            out[j] = prev;
            j -= 1;
        }
        out[j] = i;
    }
    Some(())
}

// ---------------------------------------------------------------------------
// Per-state encoded-word TLC orbit-comparability inspection
// ---------------------------------------------------------------------------

const INLINE_ORBIT_ITEMS: usize = 32;

struct OrbitSafeCtx<'a> {
    has_int_key: bool,
    is_moved: &'a dyn Fn(SymAtom) -> bool,
    check_dyn: &'a mut dyn FnMut(u64) -> bool,
    check_ref: &'a mut dyn FnMut(&StoreRef, u64) -> bool,
}

impl LayoutNode {
    #[inline]
    fn is_statically_orbit_safe(&self) -> bool {
        !self.order.has_dyn && !self.order.has_ref && self.order.orbit_cmp_safe
    }

    /// Whether the canonical value encoded in `words` is guaranteed not to
    /// raise a TLC incomparable-value error across its symmetry orbit under a
    /// kind-preserving symmetry group whose moved atoms are accepted by
    /// `is_moved`.
    ///
    /// `has_int_key` indicates that position-typed `Int` scalarset keys may be
    /// moved in this variable. `check_dyn` and `check_ref` prove self-orbit
    /// comparability for a single fixed-position `Kind::Dyn` or `Kind::Ref`
    /// handle.
    ///
    /// Soundness: never returns `true` when `cmp_tlc(p(v), q(v))` could raise
    /// an incomparable-value error; returns `false` conservatively on ambiguous
    /// cases so callers fall back to exact value-level orbit checks.
    pub fn slice_is_orbit_cmp_safe(
        &self,
        words: &[u64],
        has_int_key: bool,
        is_moved: &impl Fn(SymAtom) -> bool,
        check_dyn: &mut impl FnMut(u64) -> bool,
        check_ref: &mut impl FnMut(&StoreRef, u64) -> bool,
    ) -> bool {
        if words.len() < self.words {
            return false;
        }
        let mut ctx = OrbitSafeCtx { has_int_key, is_moved, check_dyn, check_ref };
        self.node_slice_orbit_safe(words, &mut ctx)
    }

    fn node_slice_orbit_safe(&self, words: &[u64], ctx: &mut OrbitSafeCtx<'_>) -> bool {
        if self.is_statically_orbit_safe() {
            return true;
        }
        match &self.kind {
            Kind::Never => false,
            Kind::Bool => words[0] <= 1,
            Kind::Int { lo, hi } => lo <= hi && (words[0] as u128) <= (*hi as i128 - *lo as i128) as u128,
            Kind::Atom(u) => words[0] < u.len() as u64,
            Kind::Dyn => (ctx.check_dyn)(words[0]),
            Kind::Ref(store) => (ctx.check_ref)(store, words[0]),
            Kind::Record { fields, .. } => fields.iter().all(|(_, n, loc)| n.loc_orbit_safe(words, *loc, ctx)),
            Kind::Tuple { elems, .. } => elems.iter().all(|(n, loc)| n.loc_orbit_safe(words, *loc, ctx)),
            Kind::Seq { elem, max_len, slot, .. } => usize::try_from(words[0])
                .is_ok_and(|len| len <= *max_len && (0..len).all(|i| elem.loc_orbit_safe(words, slot.loc(1, i), ctx))),
            Kind::Union { arms, .. } => usize::try_from(words[0])
                .ok()
                .and_then(|idx| arms.get(idx))
                .is_some_and(|arm| arm.node_slice_orbit_safe(&words[1..1 + arm.words], ctx)),
            Kind::Set { elem, max_card, bitset, .. } => set_slice_orbit_safe(elem, *max_card, *bitset, words, ctx),
            Kind::Fcn { dom, range, slot, key_variants, .. } => fcn_slice_orbit_safe(dom, range, *slot, key_variants, words, ctx),
            Kind::Map { key, range, max_card, layout, .. } => map_slice_orbit_safe(key, range, *max_card, *layout, words, ctx),
        }
    }

    #[inline]
    fn loc_orbit_safe(&self, words: &[u64], loc: FieldLoc, ctx: &mut OrbitSafeCtx<'_>) -> bool {
        if self.is_statically_orbit_safe() {
            return true;
        }
        match loc {
            FieldLoc::Words(o) => self.node_slice_orbit_safe(&words[o..], ctx),
            FieldLoc::Bits(pos) => self.node_slice_orbit_safe(&[pos.extract(words)], ctx),
        }
    }

    fn packed_words_mutually_orbit_compatible(&self, raw_words: impl Iterator<Item = u64>, ctx: &OrbitSafeCtx<'_>) -> bool {
        match &self.kind {
            Kind::Bool | Kind::Int { .. } => true,
            Kind::Atom(u) => atom_raw_indices_compatible(u, raw_words),
            _ => {
                let vals: Vec<u64> = raw_words.collect();
                if vals.len() <= 1 {
                    return true;
                }
                with_mapped_slices(vals.len(), |i| std::slice::from_ref(&vals[i]), |s| self.items_mutually_orbit_compatible(s, ctx))
            }
        }
    }

    /// Whether `cmp_tlc(p(a), q(b))` is guaranteed to succeed for all `a, b` in
    /// `items` (each already individually orbit-safe for `self`) and all
    /// kind-preserving permutations `p, q`.
    fn items_mutually_orbit_compatible(&self, items: &[&[u64]], ctx: &OrbitSafeCtx<'_>) -> bool {
        if items.len() <= 1 || self.is_statically_orbit_safe() {
            return true;
        }
        match &self.kind {
            Kind::Never => false,
            Kind::Bool | Kind::Int { .. } => true,
            Kind::Atom(u) => atom_raw_indices_compatible(u, items.iter().map(|w| w[0])),
            Kind::Dyn | Kind::Ref(_) => items[1..].iter().all(|w| w[0] == items[0][0]),
            Kind::Record { fields, .. } => fields.iter().all(|(_, n, loc)| n.field_items_mutually_orbit_compatible(items, *loc, ctx)),
            Kind::Tuple { elems, .. } => elems.iter().all(|(n, loc)| n.field_items_mutually_orbit_compatible(items, *loc, ctx)),
            Kind::Seq { elem, max_len, slot, .. } => seq_items_mutually_orbit_compatible(elem, *max_len, *slot, items, ctx),
            Kind::Union { arms, .. } => union_items_mutually_orbit_compatible(arms, items, ctx),
            Kind::Fcn { dom, range, slot, key_variants, .. } => {
                fcn_items_mutually_orbit_compatible(dom, range, *slot, key_variants, items, ctx)
            }
            Kind::Set { elem, max_card, bitset, .. } => set_items_mutually_orbit_compatible(elem, *max_card, *bitset, items, ctx),
            Kind::Map { key, range, max_card, layout, .. } => {
                map_items_mutually_orbit_compatible(key, range, *max_card, *layout, items, ctx)
            }
        }
    }

    fn slot_items_mutually_orbit_compatible(
        &self,
        words: &[u64],
        base: usize,
        count: usize,
        slot: SlotLayout,
        ctx: &OrbitSafeCtx<'_>,
    ) -> bool {
        if count <= 1 || self.is_statically_orbit_safe() {
            return true;
        }
        match slot {
            SlotLayout::Words(rw) => {
                with_mapped_slices(count, |i| &words[base + i * rw..], |s| self.items_mutually_orbit_compatible(s, ctx))
            }
            SlotLayout::Bits { .. } => {
                self.packed_words_mutually_orbit_compatible((0..count).map(|i| slot.extract_at(&words[base..], i)), ctx)
            }
        }
    }

    fn field_items_mutually_orbit_compatible(&self, items: &[&[u64]], loc: FieldLoc, ctx: &OrbitSafeCtx<'_>) -> bool {
        if items.len() <= 1 || self.is_statically_orbit_safe() {
            return true;
        }
        match loc {
            FieldLoc::Words(o) => with_mapped_slices(items.len(), |i| &items[i][o..], |s| self.items_mutually_orbit_compatible(s, ctx)),
            FieldLoc::Bits(pos) => self.packed_words_mutually_orbit_compatible(items.iter().map(|w| pos.extract(w)), ctx),
        }
    }
}

fn with_mapped_slices<'a>(len: usize, mut get: impl FnMut(usize) -> &'a [u64], f: impl FnOnce(&[&'a [u64]]) -> bool) -> bool {
    if len <= INLINE_ORBIT_ITEMS {
        let mut buf: [&'a [u64]; INLINE_ORBIT_ITEMS] = [&[]; INLINE_ORBIT_ITEMS];
        for (i, slot) in buf[..len].iter_mut().enumerate() {
            *slot = get(i);
        }
        f(&buf[..len])
    } else {
        let buf: Vec<&'a [u64]> = (0..len).map(get).collect();
        f(&buf)
    }
}

/// Visit every set bit rank `r` in `bits`, failing if any bit is `>= universe`
/// or `f(r)` returns `false`.
fn visit_bitset_ranks(bits: &[u64], universe: u64, mut f: impl FnMut(usize) -> bool) -> bool {
    for (wi, &word) in bits.iter().enumerate() {
        let mut m = word;
        while m != 0 {
            let r = wi * 64 + m.trailing_zeros() as usize;
            m &= m - 1;
            if r >= universe as usize || !f(r) {
                return false;
            }
        }
    }
    true
}

fn atom_raw_indices_compatible(u: &[Value], indices: impl Iterator<Item = u64>) -> bool {
    common_cmp_kind(indices.map(|raw| usize::try_from(raw).ok().and_then(|idx| u.get(idx)).and_then(value_cmp_kind))).is_some()
}

fn fcn_dom_is_orbit_safe(dom: &std::sync::Arc<[Value]>, ctx: &OrbitSafeCtx<'_>) -> bool {
    fcn_dom_orbit_cmp_safe(dom)
        || (!ctx.has_int_key
            && is_orbit_cmp_safe_value_with_layout(&Value::Set(dom.clone()), &tlx_value::ScalarsetLayout::Plain, &|a| (ctx.is_moved)(a)))
}

fn set_slice_orbit_safe(elem: &LayoutNode, max_card: usize, bitset: Option<u64>, words: &[u64], ctx: &mut OrbitSafeCtx<'_>) -> bool {
    match bitset {
        Some(universe) => {
            let bits = &words[..universe.div_ceil(64) as usize];
            let card: usize = bits.iter().map(|w| w.count_ones() as usize).sum();
            if card > max_card {
                return false;
            }
            let mut ranks = Vec::with_capacity(card);
            if !visit_bitset_ranks(bits, universe, |r| {
                ranks.push(r as u64);
                true
            }) {
                return false;
            }
            check_set_self_orbit_safe(
                ctx,
                card,
                |_| true,
                |_| false,
                |_| elem.order.orbit_cmp_safe || matches!(&elem.kind, Kind::Atom(u) if ranks.iter().all(|&r| (r as usize) < u.len())),
                |_| matches!(&elem.kind, Kind::Atom(u) if atom_raw_indices_compatible(u, ranks.iter().copied())),
            )
        }
        None => {
            let Ok(len) = usize::try_from(words[0]) else { return false };
            if len > max_card {
                return false;
            }
            let ew = elem.words;
            check_set_self_orbit_safe(
                ctx,
                len,
                |_| true,
                |_| false,
                |ctx| (0..len).all(|i| elem.node_slice_orbit_safe(&words[1 + i * ew..], ctx)),
                |ctx| with_mapped_slices(len, |i| &words[1 + i * ew..], |s| elem.items_mutually_orbit_compatible(s, ctx)),
            )
        }
    }
}

fn fcn_slice_orbit_safe(
    dom: &std::sync::Arc<[Value]>,
    range: &LayoutNode,
    slot: SlotLayout,
    key_variants: &[(usize, std::sync::Arc<[Value]>)],
    words: &[u64],
    ctx: &mut OrbitSafeCtx<'_>,
) -> bool {
    if !key_variants.is_empty() {
        return false;
    }
    check_fcn_self_orbit_safe(
        ctx,
        dom.len(),
        |ctx| dom.iter().any(|k| has_any_moved_atom(k, ctx.has_int_key, &|a| (ctx.is_moved)(a))),
        |_| dom.iter().all(tlx_value::order::self_comparison_is_inert),
        |ctx| (0..dom.len()).all(|i| range.loc_orbit_safe(words, slot.loc(0, i), ctx)),
        |ctx| fcn_dom_is_orbit_safe(dom, ctx),
        |ctx| range.slot_items_mutually_orbit_compatible(words, 0, dom.len(), slot, ctx),
    )
}

fn map_slice_orbit_safe(
    key: &LayoutNode,
    range: &LayoutNode,
    max_card: usize,
    layout: MapLayout,
    words: &[u64],
    ctx: &mut OrbitSafeCtx<'_>,
) -> bool {
    match layout {
        MapLayout::Dense { universe, dims } => {
            let bits = &words[..dims.bitset_words];
            let card: usize = bits.iter().map(|w| w.count_ones() as usize).sum();
            if card > max_card {
                return false;
            }
            let mut active = Vec::with_capacity(card);
            if !visit_bitset_ranks(bits, universe, |r| {
                active.push(r);
                true
            }) {
                return false;
            }
            check_fcn_self_orbit_safe(
                ctx,
                card,
                |ctx| match &key.kind {
                    Kind::Bool => false,
                    Kind::Int { lo, .. } => {
                        ctx.has_int_key
                            && active
                                .iter()
                                .any(|&r| has_any_moved_atom(&Value::Int(lo.wrapping_add(r as i64)), true, &|a| (ctx.is_moved)(a)))
                    }
                    Kind::Atom(u) => {
                        active.iter().any(|&r| u.get(r).is_none_or(|v| has_any_moved_atom(v, ctx.has_int_key, &|a| (ctx.is_moved)(a))))
                    }
                    _ => true,
                },
                |_| true,
                |ctx| active.iter().all(|&r| range.loc_orbit_safe(words, dims.slot_loc(r), ctx)),
                |_| {
                    card == 1
                        || key.order.rank_in_tlc_order
                        || matches!(&key.kind, Kind::Atom(u) if atom_raw_indices_compatible(u, active.iter().map(|&r| r as u64)))
                },
                |ctx| {
                    if range.is_statically_orbit_safe() {
                        return true;
                    }
                    match dims.slot {
                        SlotLayout::Words(rw) => with_mapped_slices(
                            active.len(),
                            |i| &words[dims.bitset_words + active[i] * rw..],
                            |s| range.items_mutually_orbit_compatible(s, ctx),
                        ),
                        SlotLayout::Bits { .. } => range.packed_words_mutually_orbit_compatible(
                            active.iter().map(|&r| dims.slot.extract_at(&words[dims.bitset_words..], r)),
                            ctx,
                        ),
                    }
                },
            )
        }
        MapLayout::Sorted { dims } => {
            let Ok(len) = usize::try_from(words[0]) else { return false };
            if len > max_card {
                return false;
            }
            check_fcn_self_orbit_safe(
                ctx,
                len,
                |_| true,
                |_| false,
                |ctx| (0..len).all(|i| range.node_slice_orbit_safe(&words[dims.val_offset(i)..], ctx)),
                |ctx| {
                    (0..len).all(|i| key.node_slice_orbit_safe(&words[dims.key_offset(i)..], ctx))
                        && (len == 1
                            || with_mapped_slices(len, |i| &words[dims.key_offset(i)..], |s| key.items_mutually_orbit_compatible(s, ctx)))
                },
                |ctx| with_mapped_slices(len, |i| &words[dims.val_offset(i)..], |s| range.items_mutually_orbit_compatible(s, ctx)),
            )
        }
    }
}

fn seq_items_mutually_orbit_compatible(
    elem: &LayoutNode,
    max_len: usize,
    slot: SlotLayout,
    items: &[&[u64]],
    ctx: &OrbitSafeCtx<'_>,
) -> bool {
    for_each_repeated_nonzero_len_group(
        items,
        |w| usize::try_from(w[0]).ok().filter(|&len| len <= max_len),
        |len, group| (0..len).all(|col| elem.field_items_mutually_orbit_compatible(group, slot.loc(1, col), ctx)),
    )
}

fn union_items_mutually_orbit_compatible(arms: &[LayoutNode], items: &[&[u64]], ctx: &OrbitSafeCtx<'_>) -> bool {
    let mut first_arm: Option<usize> = None;
    let mut single_count: usize = 0;
    let mut multi_arm = false;
    for &w in items {
        let Some(arm) = usize::try_from(w[0]).ok().and_then(|idx| arms.get(idx)) else { return false };
        if is_untyped_mv_in_atom(&arm.kind, &w[1..]) {
            continue;
        }
        let idx = w[0] as usize;
        match first_arm {
            None => {
                first_arm = Some(idx);
                single_count = 1;
            }
            Some(prev) if prev == idx => single_count += 1,
            Some(_) => {
                multi_arm = true;
                break;
            }
        }
    }
    let Some(only_arm) = first_arm else { return true };
    if !multi_arm {
        let arm = &arms[only_arm];
        if single_count <= 1 || arm.is_statically_orbit_safe() {
            return true;
        }
        let payloads: Vec<&[u64]> = items
            .iter()
            .filter_map(|&w| (w[0] as usize == only_arm && !is_untyped_mv_in_atom(&arm.kind, &w[1..])).then_some(&w[1..]))
            .collect();
        return arm.items_mutually_orbit_compatible(&payloads, ctx);
    }
    let mut active_arms: Vec<usize> = Vec::new();
    for &w in items {
        let Some(arm) = usize::try_from(w[0]).ok().and_then(|idx| arms.get(idx)) else { return false };
        if is_untyped_mv_in_atom(&arm.kind, &w[1..]) {
            continue;
        }
        let idx = w[0] as usize;
        if !active_arms.contains(&idx) {
            if active_arms.iter().any(|&prev| !union_arm_pair_comparable(&arms[prev].kind, &arm.kind)) {
                return false;
            }
            active_arms.push(idx);
        }
    }
    active_arms.iter().all(|&a| {
        let arm = &arms[a];
        if arm.is_statically_orbit_safe() {
            return true;
        }
        let payloads: Vec<&[u64]> =
            items.iter().filter_map(|&w| (w[0] as usize == a && !is_untyped_mv_in_atom(&arm.kind, &w[1..])).then_some(&w[1..])).collect();
        payloads.len() < 2 || arm.items_mutually_orbit_compatible(&payloads, ctx)
    })
}

fn fcn_items_mutually_orbit_compatible(
    dom: &std::sync::Arc<[Value]>,
    range: &LayoutNode,
    slot: SlotLayout,
    key_variants: &[(usize, std::sync::Arc<[Value]>)],
    items: &[&[u64]],
    ctx: &OrbitSafeCtx<'_>,
) -> bool {
    if !key_variants.is_empty() {
        return false;
    }
    check_fcn_group_compatible(
        dom.len(),
        || dom.iter().any(|k| has_any_moved_atom(k, ctx.has_int_key, &|a| (ctx.is_moved)(a))),
        || dom.iter().all(tlx_value::order::self_comparison_is_inert),
        || (0..dom.len()).all(|j| range.field_items_mutually_orbit_compatible(items, slot.loc(0, j), ctx)),
        || fcn_dom_is_orbit_safe(dom, ctx),
        || {
            if range.is_statically_orbit_safe() {
                return true;
            }
            match slot {
                SlotLayout::Words(rw) => {
                    let all: Vec<&[u64]> = items.iter().flat_map(|&w| (0..dom.len()).map(move |j| &w[j * rw..])).collect();
                    range.items_mutually_orbit_compatible(&all, ctx)
                }
                SlotLayout::Bits { .. } => range.packed_words_mutually_orbit_compatible(
                    items.iter().flat_map(|w| (0..dom.len()).map(move |j| slot.extract_at(w, j))),
                    ctx,
                ),
            }
        },
    )
}

fn set_items_mutually_orbit_compatible(
    elem: &LayoutNode,
    max_card: usize,
    bitset: Option<u64>,
    items: &[&[u64]],
    ctx: &OrbitSafeCtx<'_>,
) -> bool {
    match bitset {
        Some(universe) => {
            let bw = universe.div_ceil(64) as usize;
            for_each_repeated_nonzero_len_group(
                items,
                |w| {
                    let c: usize = w[..bw].iter().map(|x| x.count_ones() as usize).sum();
                    (c <= max_card).then_some(c)
                },
                |_, group| {
                    let Kind::Atom(u) = &elem.kind else { return false };
                    let mut ranks = Vec::new();
                    for &w in group {
                        if !visit_bitset_ranks(&w[..bw], universe, |r| {
                            ranks.push(r as u64);
                            true
                        }) {
                            return false;
                        }
                    }
                    atom_raw_indices_compatible(u, ranks.into_iter())
                },
            )
        }
        None => {
            let ew = elem.words;
            for_each_repeated_nonzero_len_group(
                items,
                |w| usize::try_from(w[0]).ok().filter(|&len| len <= max_card),
                |len, group| {
                    let all: Vec<&[u64]> = group.iter().flat_map(|&w| (0..len).map(move |j| &w[1 + j * ew..])).collect();
                    elem.items_mutually_orbit_compatible(&all, ctx)
                },
            )
        }
    }
}

fn map_items_mutually_orbit_compatible(
    key: &LayoutNode,
    range: &LayoutNode,
    max_card: usize,
    layout: MapLayout,
    items: &[&[u64]],
    ctx: &OrbitSafeCtx<'_>,
) -> bool {
    match layout {
        MapLayout::Dense { universe, dims } => for_each_repeated_nonzero_len_group(
            items,
            |w| {
                let c: usize = w[..dims.bitset_words].iter().map(|x| x.count_ones() as usize).sum();
                (c <= max_card).then_some(c)
            },
            |_, group| {
                if !key.order.rank_in_tlc_order {
                    return false;
                }
                if range.is_statically_orbit_safe() {
                    return true;
                }
                let (mut vals, mut bits_raw) = (Vec::new(), Vec::new());
                for &w in group {
                    if !visit_bitset_ranks(&w[..dims.bitset_words], universe, |r| {
                        match dims.slot {
                            SlotLayout::Words(rw) => vals.push(&w[dims.bitset_words + r * rw..]),
                            SlotLayout::Bits { .. } => {
                                bits_raw.push(dims.slot.extract_at(&w[dims.bitset_words..], r));
                            }
                        }
                        true
                    }) {
                        return false;
                    }
                }
                match dims.slot {
                    SlotLayout::Words(_) => range.items_mutually_orbit_compatible(&vals, ctx),
                    SlotLayout::Bits { .. } => range.packed_words_mutually_orbit_compatible(bits_raw.into_iter(), ctx),
                }
            },
        ),
        MapLayout::Sorted { dims } => for_each_repeated_nonzero_len_group(
            items,
            |w| usize::try_from(w[0]).ok().filter(|&len| len <= max_card),
            |len, group| {
                let all_keys: Vec<&[u64]> = group.iter().flat_map(|&w| (0..len).map(move |j| &w[dims.key_offset(j)..])).collect();
                let all_vals: Vec<&[u64]> = group.iter().flat_map(|&w| (0..len).map(move |j| &w[dims.val_offset(j)..])).collect();
                key.items_mutually_orbit_compatible(&all_keys, ctx) && range.items_mutually_orbit_compatible(&all_vals, ctx)
            },
        ),
    }
}

#[cfg(test)]
mod tests {
    use std::cmp::Ordering;
    use std::sync::Arc;

    use crate::shape::{FcnWitness, SetWitness, Shape};
    use crate::LayoutNode;
    use tlx_value::{Sym, Value};

    #[test]
    fn empty_collections_and_untyped_mv_unions_have_safe_order_facts() {
        // 0-word bitset empty set `{}` (`Set { elem: Never, max_card: 0 }`).
        let empty_set = Shape::Set { elem: Box::new(Shape::Never), max_card: 0, witness: SetWitness::Enumerated };
        let n_set = LayoutNode::new(&empty_set);
        assert_eq!(n_set.words(), 0);
        assert!(n_set.is_orbit_cmp_safe());
        assert!(n_set.is_raw_word_order());
        assert!(n_set.order.rank_in_tlc_order);
        assert_eq!(n_set.cmp_tlc_words(&[], &[]), Some(Ordering::Equal));

        // Non-empty universe with max_card == 0 bitset set and sorted set.
        let zero_bool_set = LayoutNode::new(&Shape::Set { elem: Box::new(Shape::Bool), max_card: 0, witness: SetWitness::Enumerated });
        assert!(zero_bool_set.is_orbit_cmp_safe());
        assert!(zero_bool_set.is_raw_word_order());
        assert!(zero_bool_set.order.rank_in_tlc_order);
        assert_eq!(zero_bool_set.cmp_tlc_words(&[0], &[0]), Some(Ordering::Equal));

        let zero_dyn_set = LayoutNode::new(&Shape::Set { elem: Box::new(Shape::Dyn), max_card: 0, witness: SetWitness::Enumerated });
        assert!(zero_dyn_set.is_orbit_cmp_safe());
        assert!(zero_dyn_set.is_raw_word_order());
        assert!(!zero_dyn_set.has_dyn());
        assert_eq!(zero_dyn_set.cmp_tlc_words(&[0], &[0]), Some(Ordering::Equal));

        // Empty Dense maps (Enumerated + Dynamic witness) and empty Sorted maps.
        let empty_dense_map = LayoutNode::new(&Shape::Map {
            key: Box::new(Shape::Int { lo: 1, hi: 0 }),
            range: Box::new(Shape::Never),
            max_card: 0,
            witness: FcnWitness::Enumerated,
        });
        assert_eq!(empty_dense_map.words(), 0);
        assert!(empty_dense_map.is_orbit_cmp_safe());
        assert!(empty_dense_map.is_raw_word_order());
        assert!(empty_dense_map.order.rank_in_tlc_order);
        assert_eq!(empty_dense_map.cmp_tlc_words(&[], &[]), Some(Ordering::Equal));

        let empty_dense_dyn = LayoutNode::new(&Shape::Map {
            key: Box::new(Shape::Bool),
            range: Box::new(Shape::Dyn),
            max_card: 0,
            witness: FcnWitness::Dynamic,
        });
        assert!(empty_dense_dyn.is_orbit_cmp_safe());
        assert!(!empty_dense_dyn.is_raw_word_order());
        assert!(!empty_dense_dyn.has_dyn());
        let w0 = vec![0u64; empty_dense_dyn.words()];
        let mut w1 = w0.clone();
        *w1.last_mut().unwrap() = 1;
        assert_eq!(empty_dense_dyn.cmp_tlc_words(&w0, &w1), Some(Ordering::Equal));

        let empty_sorted_map = LayoutNode::new(&Shape::Map {
            key: Box::new(Shape::Never),
            range: Box::new(Shape::Bool),
            max_card: 2,
            witness: FcnWitness::Enumerated,
        });
        assert!(empty_sorted_map.is_orbit_cmp_safe());
        assert_eq!(empty_sorted_map.cmp_tlc_words(&[0, 0, 0], &[0, 0, 0]), Some(Ordering::Equal));

        // Empty Seq over Never with max_len > 0.
        let empty_seq = LayoutNode::new(&Shape::Seq { elem: Box::new(Shape::Never), max_len: 3 });
        assert!(empty_seq.is_orbit_cmp_safe());
        assert!(empty_seq.is_raw_word_order());
        assert!(empty_seq.order.rank_in_tlc_order);
        assert_eq!(empty_seq.cmp_tlc_words(&[0], &[0]), Some(Ordering::Equal));

        // Untyped MV union + Fcn + Record/Tuple/Seq wrappers (MCetcdraft shape).
        let mut mvs = vec![Value::model_value("s1"), Value::model_value("s2")];
        mvs.sort();
        let voted_for = Shape::Int { lo: 0, hi: 0 }.join(&Shape::Atom(Arc::from(mvs.clone())));
        let n_vf = LayoutNode::new(&voted_for);
        assert!(n_vf.is_orbit_cmp_safe());

        let fcn_vf =
            Shape::Fcn { dom: Arc::from(mvs), range: Box::new(voted_for), witness: FcnWitness::Enumerated, key_variants: Arc::from([]) };
        let rec = Shape::Record(Arc::from([(Sym::new("learners"), empty_set.clone()), (Sym::new("votedFor"), fcn_vf)]));
        let tup = Shape::Tuple(Arc::from([rec.clone(), Shape::Seq { elem: Box::new(empty_set), max_len: 2 }]));
        assert!(LayoutNode::new(&rec).is_orbit_cmp_safe());
        assert!(LayoutNode::new(&tup).is_orbit_cmp_safe());

        // Union of Record vs Tuple/Seq: equal non-zero lengths are NOT orbit-safe
        // and cmp_tlc_words returns None, while strictly unequal lengths stay safe.
        let rec1 = Shape::Record(Arc::from([(Sym::new("a"), Shape::Bool)]));
        let rec2 = Shape::Record(Arc::from([(Sym::new("a"), Shape::Bool), (Sym::new("b"), Shape::Bool)]));
        let tup1 = Shape::Tuple(Arc::from([Shape::Bool]));
        let seq1 = Shape::Seq { elem: Box::new(Shape::Bool), max_len: 1 };
        let seq2 = Shape::Seq { elem: Box::new(Shape::Bool), max_len: 2 };

        let u_eq_rt = LayoutNode::new(&Shape::Union(Arc::from([rec1.clone(), tup1.clone()])));
        assert!(!u_eq_rt.is_orbit_cmp_safe());
        let mut wa = vec![0; u_eq_rt.words()];
        let mut wb = vec![0; u_eq_rt.words()];
        u_eq_rt.encode(&Value::record(vec![(Sym::new("a"), Value::FALSE)]), &mut wa).unwrap();
        u_eq_rt.encode(&Value::tuple(vec![Value::FALSE]), &mut wb).unwrap();
        assert_eq!(u_eq_rt.cmp_tlc_words(&wa, &wb), None);
        assert_eq!(u_eq_rt.cmp_tlc_words(&wb, &wa), None);

        let u_neq_rt = LayoutNode::new(&Shape::Union(Arc::from([rec2.clone(), tup1])));
        assert!(u_neq_rt.is_orbit_cmp_safe());
        let mut wa = vec![0; u_neq_rt.words()];
        let mut wb = vec![0; u_neq_rt.words()];
        u_neq_rt.encode(&Value::record(vec![(Sym::new("a"), Value::FALSE), (Sym::new("b"), Value::FALSE)]), &mut wa).unwrap();
        u_neq_rt.encode(&Value::tuple(vec![Value::FALSE]), &mut wb).unwrap();
        assert_eq!(u_neq_rt.cmp_tlc_words(&wa, &wb), Some(Ordering::Greater));
        assert_eq!(u_neq_rt.cmp_tlc_words(&wb, &wa), Some(Ordering::Less));

        let u_eq_rs = LayoutNode::new(&Shape::Union(Arc::from([rec1, seq2])));
        assert!(!u_eq_rs.is_orbit_cmp_safe());
        let mut wr = vec![0; u_eq_rs.words()];
        let mut ws0 = vec![0; u_eq_rs.words()];
        let mut ws1 = vec![0; u_eq_rs.words()];
        let mut ws2 = vec![0; u_eq_rs.words()];
        u_eq_rs.encode(&Value::record(vec![(Sym::new("a"), Value::FALSE)]), &mut wr).unwrap();
        u_eq_rs.encode(&Value::tuple(vec![]), &mut ws0).unwrap();
        u_eq_rs.encode(&Value::tuple(vec![Value::FALSE]), &mut ws1).unwrap();
        u_eq_rs.encode(&Value::tuple(vec![Value::FALSE, Value::TRUE]), &mut ws2).unwrap();
        assert_eq!(u_eq_rs.cmp_tlc_words(&wr, &ws0), Some(Ordering::Greater));
        assert_eq!(u_eq_rs.cmp_tlc_words(&wr, &ws1), None);
        assert_eq!(u_eq_rs.cmp_tlc_words(&ws1, &wr), None);
        assert_eq!(u_eq_rs.cmp_tlc_words(&wr, &ws2), Some(Ordering::Less));

        let u_neq_rs = LayoutNode::new(&Shape::Union(Arc::from([rec2, seq1])));
        assert!(u_neq_rs.is_orbit_cmp_safe());
    }
}

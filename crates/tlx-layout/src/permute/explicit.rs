//! Explicit subgroup permutation plans.
//!
//! A [`PermPlan`] is compiled once per (shape, permutation): atoms map through
//! a table, bitsets map their bit ranks, sorted-array sets permute their
//! elements and re-sort, functions over atom domains move their slots, maps
//! move their presence bits and slots, `Dyn` handles are permuted as values
//! and re-interned.

use std::cell::RefCell;
use std::collections::HashSet;
use std::mem::size_of;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use tlx_value::{ScalarsetLayout, Value};

use crate::dynval;
use crate::layout::{
    bitset_universe, dense_map_dims, rank, unrank, words, BitPos, FieldGroup, FieldLayout, FieldLoc, SlotLayout, SortedMapDims,
};
use crate::shape::SetWitness;
use crate::Shape;

/// Maximum integer interval length compiled into an explicit `PermPlan::Atom` table.
const INT_PERM_MAX_LEN: usize = 4096;

/// Numbers of the `PermPlan::Dyn` plans (from 1: 0 marks an empty memo
/// entry).
static NEXT_DYN_PLAN: AtomicU64 = AtomicU64::new(1);

/// Log2 of the entries of `DYN_MEMO`.
const DYN_MEMO_BITS: u32 = 12;

thread_local! {
    /// Images of `Dyn` / `Ref` handles, direct-mapped: (plan number, gc generation, handle, image).
    /// `Dyn` uses generation 0; `Ref` keys on `store.gc_gen()` so entries whose
    /// output handle was swept are never returned after a GC cycle.
    static DYN_MEMO: RefCell<Vec<(u64, u64, u64, u64)>> = const { RefCell::new(Vec::new()) };
}

/// A permutation of atoms (identity on everything but model values).
pub type AtomPerm = Arc<dyn Fn(&Value) -> Value + Send + Sync>;

/// How to permute one encoded value of a given shape. Applying a plan
/// writes exactly the value's words.
#[derive(Clone)]
pub enum PermPlan {
    /// Unaffected by the permutation: copy `n` words.
    Copy(usize),
    /// An atom: map its index.
    Atom(Arc<[u64]>),
    /// Fixed word positions: copies and atom maps (see `FlatOp`).
    Flat(Box<[FlatOp]>),
    /// A bitset: bit `r` moves to bit `map[r]`.
    Bitset { map: Box<[u32]>, words: usize },
    /// A sorted array of `elem_words`-word elements: permute each element
    /// and re-sort.
    Sorted { elem: Box<PermPlan>, elem_words: usize, words: usize },
    /// Fixed slots (records, tuples, functions): slot `i` of the input,
    /// permuted with `plans[i]`, goes to word offset `dst[i]`. The slots
    /// cover all words.
    Slots { src: Box<[usize]>, dst: Box<[usize]>, plans: Box<[PermPlan]> },
    /// A sequence: length word, then elements.
    Seq { elem: Box<PermPlan>, elem_words: usize, words: usize },
    /// A sequence of packed sub-word elements: length word, then `bits`-wide elements.
    SeqBits { bits: u8, elem: Box<PermPlan>, words: usize },
    /// A union: arm index word, then the arm's payload (padded to `words - 1`).
    Union { arms: Box<[(PermPlan, usize)]>, words: usize },
    /// A map: presence bitset (`bitset_words`) over the key universe, then
    /// one `range_words` slot per key, plus an optional trailing witness word.
    /// Key rank `r` moves to `keys[r]`.
    Map { keys: Box<[u32]>, bitset_words: usize, range: Box<PermPlan>, range_words: usize, words: usize, dynamic_witness: bool },
    /// A map with sub-word packed values (`bits`-wide, permuted by `range`),
    /// plus an optional trailing witness word.
    MapBits { keys: Box<[u32]>, bitset_words: usize, bits: u8, range: Box<PermPlan>, words: usize, dynamic_witness: bool },
    /// A sorted-entries map: permute keys and values, then re-sort entries by key words.
    SortedMap { key: Box<PermPlan>, range: Box<PermPlan>, dims: SortedMapDims, words: usize, dynamic_witness: bool },
    /// A `Dyn` handle: permute the interned value and re-intern it (memoized
    /// per thread by handle; the number identifies the plan, see
    /// `DYN_MEMO`).
    Dyn(AtomPerm, ScalarsetLayout, u64),
    /// A value store handle: permute the stored value and store it (memoized
    /// like `Dyn`; handles of a store are never reused either).
    Ref(AtomPerm, crate::store::StoreRef, ScalarsetLayout, u64),
}

/// One step of a flat plan.
#[derive(Clone, Debug)]
pub enum FlatOp {
    /// Zero `len` words starting at `dst`.
    Zero { dst: u32, len: u32 },
    /// Copy `len` words from `src` to `dst`.
    Copy { src: u32, dst: u32, len: u32 },
    /// `dst = map[src]` (one word).
    Atom { src: u32, dst: u32, map: Arc<[u64]> },
    /// Copy sub-word bitfield `src` into zeroed `dst`.
    BitCopy { src: BitPos, dst: BitPos },
    /// Map sub-word atom bitfield `src` through `map` into zeroed `dst`.
    BitAtom { src: BitPos, dst: BitPos, map: Arc<[u64]> },
    /// Permute sub-word bitset `src` (bit `r` -> bit `map[r]`) into zeroed `dst`.
    BitPerm { src: BitPos, dst: BitPos, map: Box<[u8]> },
    /// Coalesced single-word packed copy + atom remaps: reads `src`, keeps
    /// invariant bits with `fixed_mask`, remaps each `(pos, map)` in place,
    /// and writes `dst` in one store.
    PackedAtoms { src: u32, dst: u32, fixed_mask: u64, atoms: Box<[(BitPos, Arc<[u64]>)]> },
}

impl std::fmt::Debug for PermPlan {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PermPlan::Copy(n) => write!(f, "Copy({n})"),
            PermPlan::Atom(m) => write!(f, "Atom({m:?})"),
            PermPlan::Flat(ops) => write!(f, "Flat({ops:?})"),
            PermPlan::Bitset { map, .. } => write!(f, "Bitset({map:?})"),
            PermPlan::Sorted { elem, .. } => write!(f, "Sorted({elem:?})"),
            PermPlan::Slots { src, dst, plans } => write!(f, "Slots({src:?} -> {dst:?}, {plans:?})"),
            PermPlan::Seq { elem, .. } => write!(f, "Seq({elem:?})"),
            PermPlan::SeqBits { bits, elem, .. } => write!(f, "SeqBits({bits}, {elem:?})"),
            PermPlan::Union { arms, .. } => write!(f, "Union({arms:?})"),
            PermPlan::Map { keys, range, .. } => write!(f, "Map({keys:?}, {range:?})"),
            PermPlan::MapBits { keys, bits, range, .. } => write!(f, "MapBits({keys:?}, {bits}, {range:?})"),
            PermPlan::SortedMap { key, range, .. } => write!(f, "SortedMap({key:?}, {range:?})"),
            PermPlan::Dyn(..) => write!(f, "Dyn"),
            PermPlan::Ref(..) => write!(f, "Ref"),
        }
    }
}

impl PermPlan {
    /// Plan for permuting values of `shape` with `perm` (on atoms). `None`
    /// if the shape cannot be permuted in place (an atom universe or a
    /// function domain not closed under the permutation).
    pub fn compile(shape: &Shape, perm: &AtomPerm) -> Option<PermPlan> {
        Self::compile_with_layout(shape, perm, &ScalarsetLayout::Plain)
    }

    /// Like [`Self::compile`], using `layout` to permute `Shape::Int` positions
    /// marked as `ScalarsetLayout::IntKey` while leaving plain integers fixed.
    pub fn compile_with_layout(shape: &Shape, perm: &AtomPerm, layout: &ScalarsetLayout) -> Option<PermPlan> {
        let n = words(shape);
        let permute_with = |v: &Value, l: &ScalarsetLayout| {
            if l.has_int_key() {
                tlx_value::ops::permute_with_layout(v, l, &|m| Some(perm(&m.to_value()))).ok()
            } else {
                tlx_value::ops::permute(v, &|m| Some(perm(&m.to_value()))).ok()
            }
        };
        Some(match shape {
            Shape::Never | Shape::Bool => PermPlan::Copy(n),
            Shape::Int { lo, hi } => {
                if !layout.is_int_key() {
                    PermPlan::Copy(n)
                } else {
                    let len = hi.checked_sub(*lo).and_then(|d| d.checked_add(1))?;
                    if len <= 0 || len as usize > INT_PERM_MAX_LEN {
                        return None;
                    }
                    let mut map = Vec::with_capacity(len as usize);
                    for c in 0..len {
                        let v = Value::Int(*lo + c);
                        let Value::Int(pv) = perm(&v) else { return None };
                        if pv < *lo || pv > *hi {
                            return None;
                        }
                        map.push((pv - *lo) as u64);
                    }
                    if is_identity(map.iter().map(|m| *m as usize)) {
                        PermPlan::Copy(n)
                    } else {
                        PermPlan::Atom(map.into())
                    }
                }
            }
            Shape::Atom(u) => {
                let map: Vec<u64> = u.iter().map(|a| u.binary_search(&perm(a)).ok().map(|i| i as u64)).collect::<Option<_>>()?;
                if is_identity(map.iter().map(|m| *m as usize)) {
                    PermPlan::Copy(n)
                } else {
                    PermPlan::Atom(map.into())
                }
            }
            Shape::Set { elem, witness, .. } if bitset_universe(elem).is_some() => {
                let elem_l = layout.set_elem();
                let map = rank_map(elem, &|v| permute_with(v, elem_l))?;
                if is_identity(map.iter().map(|m| *m as usize)) {
                    PermPlan::Copy(n)
                } else if *witness != SetWitness::Enumerated {
                    return None;
                } else {
                    PermPlan::Bitset { map: map.into(), words: n }
                }
            }
            Shape::Set { elem, witness, .. } => match PermPlan::compile_with_layout(elem, perm, layout.set_elem())? {
                PermPlan::Copy(_) => PermPlan::Copy(n),
                p if *witness == SetWitness::Enumerated => PermPlan::Sorted { elem: Box::new(p), elem_words: words(elem), words: n },
                _ => return None,
            },
            Shape::Seq { elem, .. } => {
                if layout.tuple_int_key_range().is_some() {
                    return None;
                }
                match PermPlan::compile_with_layout(elem, perm, layout.seq_elem())? {
                    PermPlan::Copy(_) => PermPlan::Copy(n),
                    p => match SlotLayout::of(elem) {
                        SlotLayout::Words(ew) => PermPlan::Seq { elem: Box::new(p), elem_words: ew, words: n },
                        SlotLayout::Bits { bits, .. } => PermPlan::SeqBits { bits, elem: Box::new(p), words: n },
                    },
                }
            }
            Shape::Record(fs) => {
                let field_syms: Vec<tlx_value::Sym> = fs.iter().map(|(k, _)| *k).collect();
                let parts: Vec<(&Shape, &ScalarsetLayout)> =
                    fs.iter().map(|(k, f)| (f, layout.record_field_by_syms(*k, &field_syms))).collect();
                product_slots(&parts, perm, n)?
            }
            Shape::Tuple(es) => {
                if let Some(rng_l) = layout.tuple_int_key_range() {
                    if es.is_empty() {
                        PermPlan::Copy(n)
                    } else {
                        if !es.windows(2).all(|w| w[0] == w[1]) {
                            return None;
                        }
                        let mut moved = Vec::with_capacity(es.len());
                        for i in 0..es.len() {
                            let pk = permute_with(&Value::Int((i as i64) + 1), &ScalarsetLayout::IntKey)?;
                            let Value::Int(j) = pk else { return None };
                            if j < 1 || (j as usize) > es.len() {
                                return None;
                            }
                            moved.push((j as usize) - 1);
                        }
                        if !all_distinct_indices(moved.iter().copied(), es.len()) {
                            return None;
                        }
                        fcn_slots(&es[0], rng_l, es.len(), &moved, 0, perm, n)?
                    }
                } else {
                    let parts: Vec<(&Shape, &ScalarsetLayout)> =
                        es.iter().enumerate().map(|(i, e)| (e, layout.tuple_elem(i, es.len()))).collect();
                    product_slots(&parts, perm, n)?
                }
            }
            Shape::Fcn { dom, range, witness, key_variants } => {
                // Slot of key k moves to the slot of perm(k).
                let (dom_l, rng_l) = layout.fcn_parts();
                let extra = witness.extra_words() + key_variants.len();
                let mut moved = Vec::with_capacity(dom.len());
                if key_variants.is_empty() {
                    for k in dom.iter() {
                        let pk = permute_with(k, dom_l)?;
                        moved.push(dom.iter().position(|d| d.exact_eq(&pk))?);
                    }
                    if !all_distinct_indices(moved.iter().copied(), dom.len()) {
                        return None;
                    }
                } else {
                    // Key-variant indices are fixed per position; only permute in
                    // place when every key (and every variant) is fixed by `perm`.
                    for (i, k) in dom.iter().enumerate() {
                        if !permute_with(k, dom_l)?.exact_eq(k) {
                            return None;
                        }
                        moved.push(i);
                    }
                    for (_, vs) in key_variants.iter() {
                        for k in vs.iter() {
                            if !permute_with(k, dom_l)?.exact_eq(k) {
                                return None;
                            }
                        }
                    }
                }
                fcn_slots(range, rng_l, dom.len(), &moved, extra, perm, n)?
            }
            Shape::Map { key, range, max_card, witness } => {
                let (dom_l, rng_l) = layout.fcn_parts();
                let dynamic_witness = *witness == crate::FcnWitness::Dynamic;
                if let Some(d) = dense_map_dims(key, range, *witness) {
                    let keys = rank_map(key, &|v| permute_with(v, dom_l))?;
                    if !all_distinct_indices(keys.iter().map(|&k| k as usize), keys.len()) {
                        return None;
                    }
                    let range_plan = PermPlan::compile_with_layout(range, perm, rng_l)?;
                    if is_identity(keys.iter().map(|k| *k as usize)) && matches!(range_plan, PermPlan::Copy(_)) {
                        PermPlan::Copy(n)
                    } else {
                        match d.slot {
                            SlotLayout::Words(rw) => PermPlan::Map {
                                keys: keys.into(),
                                bitset_words: d.bitset_words,
                                range: Box::new(range_plan),
                                range_words: rw,
                                words: n,
                                dynamic_witness,
                            },
                            SlotLayout::Bits { bits, .. } => PermPlan::MapBits {
                                keys: keys.into(),
                                bitset_words: d.bitset_words,
                                bits,
                                range: Box::new(range_plan),
                                words: n,
                                dynamic_witness,
                            },
                        }
                    }
                } else {
                    let key_plan = PermPlan::compile_with_layout(key, perm, dom_l)?;
                    let range_plan = PermPlan::compile_with_layout(range, perm, rng_l)?;
                    if key_plan.is_identity() && range_plan.is_identity() {
                        PermPlan::Copy(n)
                    } else {
                        let dims = SortedMapDims::new(*max_card, words(key), words(range));
                        PermPlan::SortedMap { key: Box::new(key_plan), range: Box::new(range_plan), dims, words: n, dynamic_witness }
                    }
                }
            }
            Shape::Union(arms) => {
                let plans: Vec<(PermPlan, usize)> =
                    arms.iter().map(|a| PermPlan::compile_with_layout(a, perm, layout).map(|p| (p, words(a)))).collect::<Option<_>>()?;
                if plans.iter().all(|(p, _)| matches!(p, PermPlan::Copy(_))) {
                    PermPlan::Copy(n)
                } else {
                    PermPlan::Union { arms: plans.into(), words: n }
                }
            }
            Shape::Dyn => PermPlan::Dyn(perm.clone(), layout.clone(), NEXT_DYN_PLAN.fetch_add(1, Ordering::Relaxed)),
            Shape::Ref(store) => PermPlan::Ref(perm.clone(), store.clone(), layout.clone(), NEXT_DYN_PLAN.fetch_add(1, Ordering::Relaxed)),
        })
    }

    /// Whether the plan leaves every value unchanged.
    pub fn is_identity(&self) -> bool {
        matches!(self, PermPlan::Copy(_))
    }

    /// Conservative pre-allocation byte estimate for compiling one non-identity
    /// `PermPlan` of `(shape, layout)`, mirroring `compile_with_layout`'s
    /// representation and flattening decisions without allocating any plan.
    /// Returns `None` on arithmetic overflow.
    pub fn estimate_bytes(shape: &Shape, layout: &ScalarsetLayout) -> Option<usize> {
        let (shared, per_slot) = estimate_plan_bytes(shape, layout)?;
        shared.checked_add(per_slot)
    }

    /// Actual heap bytes owned by this compiled `PermPlan`, counting each
    /// shared `Arc<[u64]>` atom/integer map once.
    pub fn retained_bytes(&self) -> usize {
        let mut seen_arcs = HashSet::new();
        self.retained_bytes_inner(&mut seen_arcs)
    }

    fn retained_bytes_inner(&self, seen: &mut HashSet<usize>) -> usize {
        let mut arc = |m: &Arc<[u64]>| if seen.insert(Arc::as_ptr(m) as *const u64 as usize) { m.len() * size_of::<u64>() } else { 0 };
        match self {
            PermPlan::Copy(_) | PermPlan::Dyn(..) | PermPlan::Ref(..) => 0,
            PermPlan::Atom(m) => arc(m),
            PermPlan::Flat(ops) => {
                ops.len() * size_of::<FlatOp>()
                    + ops
                        .iter()
                        .map(|op| match op {
                            FlatOp::Atom { map, .. } | FlatOp::BitAtom { map, .. } => arc(map),
                            FlatOp::BitPerm { map, .. } => map.len(),
                            FlatOp::PackedAtoms { atoms, .. } => {
                                atoms.len() * size_of::<(BitPos, Arc<[u64]>)>() + atoms.iter().map(|(_, m)| arc(m)).sum::<usize>()
                            }
                            _ => 0,
                        })
                        .sum::<usize>()
            }
            PermPlan::Bitset { map, .. } => map.len() * size_of::<u32>(),
            PermPlan::Sorted { elem, .. } | PermPlan::Seq { elem, .. } | PermPlan::SeqBits { elem, .. } => {
                size_of::<PermPlan>() + elem.retained_bytes_inner(seen)
            }
            PermPlan::Slots { src, dst, plans } => {
                (src.len() + dst.len()) * size_of::<usize>()
                    + plans.len() * size_of::<PermPlan>()
                    + plans.iter().map(|p| p.retained_bytes_inner(seen)).sum::<usize>()
            }
            PermPlan::Union { arms, .. } => {
                arms.len() * size_of::<(PermPlan, usize)>() + arms.iter().map(|(p, _)| p.retained_bytes_inner(seen)).sum::<usize>()
            }
            PermPlan::Map { keys, range, .. } | PermPlan::MapBits { keys, range, .. } => {
                keys.len() * size_of::<u32>() + size_of::<PermPlan>() + range.retained_bytes_inner(seen)
            }
            PermPlan::SortedMap { key, range, .. } => {
                2 * size_of::<PermPlan>() + key.retained_bytes_inner(seen) + range.retained_bytes_inner(seen)
            }
        }
    }

    /// Decompose a plan over `len` contiguous `rw`-word fixed-domain slots into
    /// `(src_word_offset, slot_plan)` indexed by target slot `0..len`.
    /// Returns `None` if the plan does not have a direct per-slot representation.
    pub fn split_fixed_slots(&self, len: usize, rw: usize) -> Option<Vec<(usize, PermPlan)>> {
        if len == 0 || rw == 0 {
            return None;
        }
        match self {
            PermPlan::Copy(w) if *w == len * rw => Some((0..len).map(|t| (t * rw, PermPlan::Copy(rw))).collect()),
            PermPlan::Slots { src, dst, plans } if src.len() == len => {
                let mut out: Vec<Option<(usize, PermPlan)>> = vec![None; len];
                for ((&s, &d), p) in src.iter().zip(dst.iter()).zip(plans.iter()) {
                    if s % rw != 0 || d % rw != 0 {
                        return None;
                    }
                    let t = d / rw;
                    if t >= len || out[t].is_some() {
                        return None;
                    }
                    out[t] = Some((s, p.clone()));
                }
                out.into_iter().collect()
            }
            _ => None,
        }
    }

    /// Write the permutation of `src` (an encoding of the plan's shape)
    /// into `dst` (same length).
    pub fn apply(&self, src: &[u64], dst: &mut [u64]) {
        // SAFETY: the false instantiation validates any handle it decodes.
        unsafe { self.apply_impl::<false, false, false>(src, dst) }
    }

    /// Apply a permutation to trusted encoded words.
    ///
    /// # Safety
    /// `src` must have this plan's encoding; active Dyn handles must satisfy
    /// `dynval::lookup_unchecked`'s publication contract.
    pub unsafe fn apply_unchecked(&self, src: &[u64], dst: &mut [u64]) {
        // SAFETY: the caller guarantees valid and published source handles.
        unsafe { self.apply_impl::<true, false, false>(src, dst) }
    }

    /// Apply a permutation to trusted encoded words, writing each permuted
    /// `Shape::Ref` slot's semantic digest directly without interning permuted
    /// images into the value store.
    ///
    /// # Safety
    /// Same contract as [`Self::apply_unchecked`].
    pub unsafe fn apply_ref_digested_unchecked(&self, src: &[u64], dst: &mut [u64]) {
        // SAFETY: the caller guarantees valid and published source handles.
        unsafe { self.apply_impl::<true, true, false>(src, dst) }
    }

    /// Apply a permutation to trusted encoded words while copying `Shape::Ref`
    /// and `Shape::Dyn` handles verbatim without interning into the value store
    /// or `dynval` table (used by `SemiFactorSymmetry` so the inner
    /// `FactorPlan::apply_orbit_with_coset_unchecked` composes `h ∘ f` and
    /// hashes `Ref`/`Dyn` leaves directly in one pass).
    ///
    /// # Safety
    /// Same contract as [`Self::apply_unchecked`].
    pub unsafe fn apply_defer_ref_dyn_unchecked(&self, src: &[u64], dst: &mut [u64]) {
        // SAFETY: the caller guarantees valid and published source handles.
        unsafe { self.apply_impl::<true, false, true>(src, dst) }
    }

    unsafe fn apply_impl<const TRUSTED: bool, const DIGEST_REF: bool, const DEFER_REF_DYN: bool>(&self, src: &[u64], dst: &mut [u64]) {
        // SAFETY: trusted recursive slots inherit the valid-encoding contract;
        // the safe instantiation checks every handle before constructing a value.
        unsafe {
            match self {
                PermPlan::Copy(1) => dst[0] = src[0],
                PermPlan::Copy(n) => dst[..*n].copy_from_slice(&src[..*n]),
                PermPlan::Atom(map) => dst[0] = map[src[0] as usize],
                PermPlan::Flat(ops) => apply_flat(ops, src, dst),
                PermPlan::Bitset { map, words } => {
                    dst[..*words].fill(0);
                    for (i, &w) in src[..*words].iter().enumerate() {
                        let mut b = w;
                        while b != 0 {
                            let r = i * 64 + b.trailing_zeros() as usize;
                            b &= b - 1;
                            let t = map[r] as usize;
                            dst[t / 64] |= 1 << (t % 64);
                        }
                    }
                }
                PermPlan::Sorted { elem, elem_words, words } => {
                    let (n, ew) = (src[0] as usize, *elem_words);
                    dst[0] = src[0];
                    for i in 0..n {
                        let o = 1 + i * ew;
                        elem.apply_impl::<TRUSTED, DIGEST_REF, DEFER_REF_DYN>(&src[o..o + ew], &mut dst[o..o + ew]);
                    }
                    dst[1 + n * ew..*words].fill(0);
                    if n > 1 {
                        sort_elems(&mut dst[1..1 + n * ew], ew);
                    }
                }
                PermPlan::Seq { elem, elem_words, words } => {
                    let (n, ew) = (src[0] as usize, *elem_words);
                    dst[0] = src[0];
                    for i in 0..n {
                        let o = 1 + i * ew;
                        elem.apply_impl::<TRUSTED, DIGEST_REF, DEFER_REF_DYN>(&src[o..o + ew], &mut dst[o..o + ew]);
                    }
                    dst[1 + n * ew..*words].fill(0);
                }
                PermPlan::SeqBits { bits, elem, words } => {
                    let n = src[0] as usize;
                    dst[0] = src[0];
                    dst[1..*words].fill(0);
                    for i in 0..n {
                        let raw = SlotLayout::extract(*bits, &src[1..], i);
                        let mapped = apply_packed_plan::<TRUSTED>(elem, raw);
                        SlotLayout::set_zeroed(*bits, &mut dst[1..], i, mapped);
                    }
                }
                PermPlan::Slots { src: so, dst: d, plans } => {
                    for ((s, t), p) in so.iter().zip(d.iter()).zip(plans.iter()) {
                        p.apply_impl::<TRUSTED, DIGEST_REF, DEFER_REF_DYN>(&src[*s..], &mut dst[*t..]);
                    }
                }
                PermPlan::Union { arms, words } => {
                    let tag = src[0];
                    dst[0] = tag;
                    let (ref arm, aw) = arms[tag as usize];
                    let end = 1 + aw;
                    match arm {
                        PermPlan::Copy(0) => dst[1..*words].fill(0),
                        PermPlan::Copy(cw) => {
                            let cend = 1 + *cw;
                            dst[1..cend].copy_from_slice(&src[1..cend]);
                            if cend < *words {
                                dst[cend..*words].fill(0);
                            }
                        }
                        _ => {
                            arm.apply_impl::<TRUSTED, DIGEST_REF, DEFER_REF_DYN>(&src[1..end], &mut dst[1..end]);
                            if end < *words {
                                dst[end..*words].fill(0);
                            }
                        }
                    }
                }
                PermPlan::Map { keys, bitset_words, range, range_words, words, dynamic_witness } => {
                    let (bw, rw) = (*bitset_words, *range_words);
                    dst[..*words].fill(0);
                    for (i, &w) in src[..bw].iter().enumerate() {
                        let mut b = w;
                        while b != 0 {
                            let r = i * 64 + b.trailing_zeros() as usize;
                            b &= b - 1;
                            let t = keys[r] as usize;
                            dst[t / 64] |= 1 << (t % 64);
                            range.apply_impl::<TRUSTED, DIGEST_REF, DEFER_REF_DYN>(
                                &src[bw + r * rw..bw + (r + 1) * rw],
                                &mut dst[bw + t * rw..bw + (t + 1) * rw],
                            );
                        }
                    }
                    if *dynamic_witness {
                        dst[*words - 1] = src[*words - 1];
                    }
                }
                PermPlan::MapBits { keys, bitset_words, bits, range, words, dynamic_witness } => {
                    let bw = *bitset_words;
                    dst[..*words].fill(0);
                    for (i, &w) in src[..bw].iter().enumerate() {
                        let mut b = w;
                        while b != 0 {
                            let r = i * 64 + b.trailing_zeros() as usize;
                            b &= b - 1;
                            let t = keys[r] as usize;
                            dst[t / 64] |= 1 << (t % 64);
                            let raw = SlotLayout::extract(*bits, &src[bw..], r);
                            let mapped = apply_packed_plan::<TRUSTED>(range, raw);
                            SlotLayout::set_zeroed(*bits, &mut dst[bw..], t, mapped);
                        }
                    }
                    if *dynamic_witness {
                        dst[*words - 1] = src[*words - 1];
                    }
                }
                PermPlan::SortedMap { key, range, dims, words, dynamic_witness } => {
                    let len = src[0] as usize;
                    let (kw, rw, ew) = (dims.key_words, dims.range_words, dims.entry_words());
                    dst[0] = src[0];
                    for i in 0..len {
                        let ko = 1 + i * ew;
                        let vo = ko + kw;
                        key.apply_impl::<TRUSTED, DIGEST_REF, DEFER_REF_DYN>(&src[ko..ko + kw], &mut dst[ko..ko + kw]);
                        if rw > 0 {
                            range.apply_impl::<TRUSTED, DIGEST_REF, DEFER_REF_DYN>(&src[vo..vo + rw], &mut dst[vo..vo + rw]);
                        }
                    }
                    dst[1 + len * ew..dims.words()].fill(0);
                    if !key.is_identity() && len > 1 {
                        sort_entries(&mut dst[1..1 + len * ew], ew, kw);
                    }
                    if *dynamic_witness {
                        dst[*words - 1] = src[*words - 1];
                    }
                }
                PermPlan::Dyn(perm, layout, id) | PermPlan::Ref(perm, _, layout, id) => {
                    if DEFER_REF_DYN {
                        dst[0] = src[0];
                        return;
                    }
                    // Handles are never reused for other values, and the states
                    // of a search share most of their values: the image of a
                    // handle under this plan is looked up first (keyed by
                    // `gc_gen` for `Ref` so swept nodes are never returned).
                    let store = match self {
                        PermPlan::Ref(_, store, _, _) => Some(store),
                        _ => None,
                    };
                    if DIGEST_REF {
                        if let Some(s) = store {
                            let v = if TRUSTED { s.thaw(src[0]) } else { s.try_thaw(src[0]).expect("valid value store handle") };
                            let image = |m: tlx_value::SymAtom| {
                                let x = m.to_value();
                                let y = perm(&x);
                                (y != x).then_some(y)
                            };
                            let permuted = if layout.has_int_key() {
                                tlx_value::ops::permute_shared_with_layout(&v, layout, &image)
                            } else {
                                tlx_value::ops::permute_shared(&v, &image)
                            };
                            dst[0] = match permuted {
                                Ok(Some(p)) => crate::store::digest_of_value(&p).unwrap_or_else(|_| s.digest(src[0])),
                                _ => s.digest(src[0]),
                            };
                            return;
                        }
                    }
                    let gen = store.map_or(0, |s| s.gc_gen());
                    let slot =
                        (src[0] ^ id.wrapping_mul(0x9e37_79b9_7f4a_7c15)).wrapping_mul(0xff51_afd7_ed55_8ccd) >> (64 - DYN_MEMO_BITS);
                    let hit = DYN_MEMO.with(|m| {
                        let m = m.borrow();
                        m.get(slot as usize).filter(|e| e.0 == *id && e.1 == gen && e.2 == src[0]).map(|e| e.3)
                    });
                    if let Some(h) = hit {
                        dst[0] = h;
                        return;
                    }
                    let v = match store {
                        Some(s) if TRUSTED => s.thaw(src[0]),
                        Some(s) => s.try_thaw(src[0]).expect("valid value store handle"),
                        None if TRUSTED => dynval::lookup_unchecked(src[0]),
                        None => dynval::lookup(src[0]),
                    };
                    // Permuting a normalized value cannot fail in practice; keep
                    // the value if it does.
                    let image = |m: tlx_value::SymAtom| {
                        let x = m.to_value();
                        let y = perm(&x);
                        (y != x).then_some(y)
                    };
                    let mut cacheable = true;
                    let permuted = if layout.has_int_key() {
                        tlx_value::ops::permute_shared_with_layout(&v, layout, &image)
                    } else {
                        tlx_value::ops::permute_shared(&v, &image)
                    };
                    dst[0] = match permuted {
                        // (A full store keeps the handle and records STORE_FULL_HIT;
                        // do not memoize it so a retry after GC computes the image.)
                        Ok(Some(p)) => match store {
                            Some(s) => match s.freeze(&p) {
                                Ok(h) => h,
                                Err(_) => {
                                    cacheable = false;
                                    src[0]
                                }
                            },
                            None => dynval::intern_exact(&p),
                        },
                        _ => src[0],
                    };
                    if cacheable {
                        DYN_MEMO.with(|m| {
                            let mut m = m.borrow_mut();
                            if m.is_empty() {
                                m.resize(1 << DYN_MEMO_BITS, (0, 0, 0, 0));
                            }
                            m[slot as usize] = (*id, gen, src[0], dst[0]);
                        });
                    }
                }
            }
        }
    }
}

#[inline]
unsafe fn apply_packed_plan<const TRUSTED: bool>(plan: &PermPlan, raw: u64) -> u64 {
    match plan {
        PermPlan::Copy(_) => raw,
        PermPlan::Atom(map) => map[raw as usize],
        _ => {
            let mut tmp = [0u64];
            // SAFETY: packed sub-word plans are witness-free, Dyn/Ref-free 1-word plans.
            unsafe { plan.apply_impl::<TRUSTED, false, false>(&[raw], &mut tmp) };
            tmp[0]
        }
    }
}

fn apply_flat(ops: &[FlatOp], src: &[u64], dst: &mut [u64]) {
    for op in ops {
        match op {
            FlatOp::Zero { dst: d, len } => {
                let (d, l) = (*d as usize, *len as usize);
                dst[d..d + l].fill(0);
            }
            FlatOp::Copy { src: s, dst: d, len } => {
                let (s, d, l) = (*s as usize, *d as usize, *len as usize);
                if l <= 4 {
                    // Short runs (typically single slots): no memmove call.
                    #[allow(clippy::manual_memcpy)] // short runs: a plain loop, no memmove call
                    for k in 0..l {
                        dst[d + k] = src[s + k];
                    }
                } else {
                    dst[d..d + l].copy_from_slice(&src[s..s + l]);
                }
            }
            FlatOp::Atom { src: s, dst: d, map } => dst[*d as usize] = map[src[*s as usize] as usize],
            FlatOp::BitCopy { src: s, dst: d } => d.set_zeroed(dst, s.extract(src)),
            FlatOp::BitAtom { src: s, dst: d, map } => d.set_zeroed(dst, map[s.extract(src) as usize]),
            FlatOp::BitPerm { src: s, dst: d, map } => {
                let mut b = s.extract(src);
                let mut out = 0u64;
                while b != 0 {
                    let r = b.trailing_zeros() as usize;
                    b &= b - 1;
                    out |= 1u64 << map[r];
                }
                d.set_zeroed(dst, out);
            }
            FlatOp::PackedAtoms { src: s, dst: d, fixed_mask, atoms } => {
                let sw = src[*s as usize];
                let mut w = sw & *fixed_mask;
                for (pos, map) in atoms.iter() {
                    let raw = (sw >> pos.shift) & pos.mask();
                    w |= map[raw as usize] << pos.shift;
                }
                dst[*d as usize] = w;
            }
        }
    }
}

fn is_identity(map: impl Iterator<Item = usize>) -> bool {
    map.enumerate().all(|(i, m)| i == m)
}

fn all_distinct_indices(indices: impl Iterator<Item = usize>, len: usize) -> bool {
    let mut seen = vec![false; len];
    indices.into_iter().all(|i| !std::mem::replace(&mut seen[i], true))
}

/// The permutation of ranks in the (finite, bitset-sized) universe of
/// `elem` induced by `permute_value`; `None` if the universe is not closed
/// under it.
fn rank_map(elem: &Shape, permute_value: &dyn Fn(&Value) -> Option<Value>) -> Option<Vec<u32>> {
    let card = bitset_universe(elem)?;
    let mut map = Vec::with_capacity(card as usize);
    for r in 0..card {
        let p = permute_value(&unrank(elem, r))?;
        map.push(rank(elem, &p).ok()? as u32);
    }
    Some(map)
}

/// Plan for a `Record` or `Tuple` (`parts` in field/position order).
fn product_slots(parts: &[(&Shape, &ScalarsetLayout)], perm: &AtomPerm, n: usize) -> Option<PermPlan> {
    let fl = FieldLayout::of_shapes(parts.iter().map(|(s, _)| *s));
    let plans: Vec<PermPlan> = parts.iter().map(|(p, l)| PermPlan::compile_with_layout(p, perm, l)).collect::<Option<_>>()?;
    if plans.iter().all(PermPlan::is_identity) {
        return Some(PermPlan::Copy(n));
    }
    // Group into disjoint word-aligned units using `FieldLayout::word_groups`
    // so zero-storage children between packed scalars keep them in one word.
    let mut unit_offs: Vec<usize> = Vec::new();
    let mut unit_plans: Vec<PermPlan> = Vec::new();
    for group in fl.word_groups() {
        match group {
            FieldGroup::Word { index, offset, .. } => {
                unit_offs.push(*offset);
                unit_plans.push(plans[*index].clone());
            }
            FieldGroup::Packed { word, fields } => {
                unit_offs.push(*word);
                if fields.iter().all(|&(i, _)| plans[i].is_identity()) {
                    unit_plans.push(PermPlan::Copy(1));
                } else {
                    let mut bops = vec![FlatOp::Zero { dst: 0, len: 1 }];
                    for &(i, pos) in fields.iter() {
                        let rel = BitPos::new(0, pos.shift, pos.bits);
                        if !flatten_into_bitpos(&plans[i], rel, rel, &mut bops) {
                            return None;
                        }
                    }
                    unit_plans.push(PermPlan::Flat(merge_flat_ops(bops).into()));
                }
            }
        }
    }
    if unit_plans.len() == 1 && unit_offs[0] == 0 && n == 1 {
        return Some(unit_plans.pop().unwrap());
    }
    let mut ops = Vec::new();
    if unit_plans.iter().zip(&unit_offs).all(|(p, &o)| flatten(p, o, o, &mut ops)) {
        return Some(PermPlan::Flat(merge_flat_ops(ops).into()));
    }
    let src: Box<[usize]> = unit_offs.clone().into();
    let dst: Box<[usize]> = unit_offs.into();
    Some(PermPlan::Slots { src, dst, plans: unit_plans.into() })
}

/// Plan for a `Fcn` over `len` domain elements where slot `i` moves to `moved[i]`,
/// followed by `extra` invariant trailing witness / key-variant words.
fn fcn_slots(
    range: &Shape,
    range_layout: &ScalarsetLayout,
    len: usize,
    moved: &[usize],
    extra: usize,
    perm: &AtomPerm,
    n: usize,
) -> Option<PermPlan> {
    let rp = PermPlan::compile_with_layout(range, perm, range_layout)?;
    let identity_moves = is_identity(moved.iter().copied());
    if identity_moves && rp.is_identity() {
        return Some(PermPlan::Copy(n));
    }
    let slot = SlotLayout::of_fixed(range, len);
    let payload_words = slot.array_words(len);
    match slot {
        SlotLayout::Words(rw) => {
            if rw == 0 {
                return Some(PermPlan::Copy(n));
            }
            let mut offs: Vec<usize> = (0..len).map(|i| i * rw).collect();
            let mut dst: Vec<usize> = (0..len).map(|i| moved[i] * rw).collect();
            let mut ops = Vec::new();
            if offs.iter().zip(&dst).all(|(&s, &d)| flatten(&rp, s, d, &mut ops))
                && (extra == 0 || flatten(&PermPlan::Copy(extra), payload_words, payload_words, &mut ops))
            {
                return Some(PermPlan::Flat(merge_flat_ops(ops).into()));
            }
            let mut plans: Vec<PermPlan> = vec![rp; len];
            if extra > 0 {
                offs.push(payload_words);
                dst.push(payload_words);
                plans.push(PermPlan::Copy(extra));
            }
            Some(PermPlan::Slots { src: offs.into(), dst: dst.into(), plans: plans.into() })
        }
        SlotLayout::Bits { .. } => {
            let mut ops = vec![FlatOp::Zero { dst: 0, len: payload_words as u32 }];
            for (i, &target) in moved.iter().enumerate() {
                let FieldLoc::Bits(s) = slot.loc(0, i) else { unreachable!() };
                let FieldLoc::Bits(d) = slot.loc(0, target) else { unreachable!() };
                if !flatten_into_bitpos(&rp, s, d, &mut ops) {
                    return None;
                }
            }
            if extra > 0 {
                ops.push(FlatOp::Copy { src: payload_words as u32, dst: payload_words as u32, len: extra as u32 });
            }
            Some(PermPlan::Flat(merge_flat_ops(ops).into()))
        }
    }
}

/// Flatten a 1-word sub-word plan `p` moving from `src` to `dst` (`src.bits == dst.bits`)
/// into direct leaf `FlatOp`s (recursively shifting inner bit-ops for nested composites).
fn flatten_into_bitpos(p: &PermPlan, src: BitPos, dst: BitPos, ops: &mut Vec<FlatOp>) -> bool {
    debug_assert_eq!(src.bits, dst.bits);
    match p {
        PermPlan::Copy(1) => {
            ops.push(FlatOp::BitCopy { src, dst });
            true
        }
        PermPlan::Atom(map) => {
            ops.push(FlatOp::BitAtom { src, dst, map: map.clone() });
            true
        }
        PermPlan::Bitset { map, words: 1 } if map.len() <= src.bits as usize => {
            ops.push(FlatOp::BitPerm { src, dst, map: map.iter().map(|&r| r as u8).collect() });
            true
        }
        PermPlan::Flat(inner) => {
            for op in inner.iter() {
                match op {
                    FlatOp::Zero { dst: 0, len: 1 } => {}
                    FlatOp::Copy { src: 0, dst: 0, len: 1 } => {
                        ops.push(FlatOp::BitCopy { src, dst });
                    }
                    FlatOp::Atom { src: 0, dst: 0, map } => {
                        ops.push(FlatOp::BitAtom { src, dst, map: map.clone() });
                    }
                    FlatOp::BitCopy { src: is, dst: id } if is.word == 0 && id.word == 0 => {
                        ops.push(FlatOp::BitCopy {
                            src: BitPos::new(src.word, src.shift + is.shift, is.bits),
                            dst: BitPos::new(dst.word, dst.shift + id.shift, id.bits),
                        });
                    }
                    FlatOp::BitAtom { src: is, dst: id, map } if is.word == 0 && id.word == 0 => {
                        ops.push(FlatOp::BitAtom {
                            src: BitPos::new(src.word, src.shift + is.shift, is.bits),
                            dst: BitPos::new(dst.word, dst.shift + id.shift, id.bits),
                            map: map.clone(),
                        });
                    }
                    FlatOp::BitPerm { src: is, dst: id, map } if is.word == 0 && id.word == 0 => {
                        ops.push(FlatOp::BitPerm {
                            src: BitPos::new(src.word, src.shift + is.shift, is.bits),
                            dst: BitPos::new(dst.word, dst.shift + id.shift, id.bits),
                            map: map.clone(),
                        });
                    }
                    FlatOp::PackedAtoms { src: 0, dst: 0, fixed_mask, atoms } => {
                        let mut rem = *fixed_mask;
                        while rem != 0 {
                            let lo = rem.trailing_zeros() as u8;
                            let shifted = rem >> lo;
                            let run = shifted.trailing_ones() as u8;
                            ops.push(FlatOp::BitCopy {
                                src: BitPos::new(src.word, src.shift + lo, run),
                                dst: BitPos::new(dst.word, dst.shift + lo, run),
                            });
                            rem = if run >= 64 { 0 } else { rem & !(((1u64 << run) - 1) << lo) };
                        }
                        for (pos, map) in atoms.iter() {
                            ops.push(FlatOp::BitAtom {
                                src: BitPos::new(src.word, src.shift + pos.shift, pos.bits),
                                dst: BitPos::new(dst.word, dst.shift + pos.shift, pos.bits),
                                map: map.clone(),
                            });
                        }
                    }
                    _ => return false,
                }
            }
            true
        }
        _ => false,
    }
}

/// Append the flat ops of plan `p` applied from word `s` to word `d`; false
/// if `p` is not at fixed word positions.
fn flatten(p: &PermPlan, s: usize, d: usize, ops: &mut Vec<FlatOp>) -> bool {
    let (Ok(s32), Ok(d32)) = (u32::try_from(s), u32::try_from(d)) else {
        return false;
    };
    match p {
        PermPlan::Copy(0) => {}
        PermPlan::Copy(n) => {
            let Ok(len) = u32::try_from(*n) else {
                return false;
            };
            ops.push(FlatOp::Copy { src: s32, dst: d32, len });
        }
        PermPlan::Atom(map) => ops.push(FlatOp::Atom { src: s32, dst: d32, map: map.clone() }),
        PermPlan::Flat(inner) => {
            for op in inner.iter() {
                let shifted = match op {
                    FlatOp::Zero { dst, len } => dst.checked_add(d32).map(|dst| FlatOp::Zero { dst, len: *len }),
                    FlatOp::Copy { src, dst, len } => {
                        src.checked_add(s32).zip(dst.checked_add(d32)).map(|(src, dst)| FlatOp::Copy { src, dst, len: *len })
                    }
                    FlatOp::Atom { src, dst, map } => {
                        src.checked_add(s32).zip(dst.checked_add(d32)).map(|(src, dst)| FlatOp::Atom { src, dst, map: map.clone() })
                    }
                    FlatOp::BitCopy { src, dst } => Some(FlatOp::BitCopy { src: src.offset_words(s), dst: dst.offset_words(d) }),
                    FlatOp::BitAtom { src, dst, map } => {
                        Some(FlatOp::BitAtom { src: src.offset_words(s), dst: dst.offset_words(d), map: map.clone() })
                    }
                    FlatOp::BitPerm { src, dst, map } => {
                        Some(FlatOp::BitPerm { src: src.offset_words(s), dst: dst.offset_words(d), map: map.clone() })
                    }
                    FlatOp::PackedAtoms { src, dst, fixed_mask, atoms } => src
                        .checked_add(s32)
                        .zip(dst.checked_add(d32))
                        .map(|(src, dst)| FlatOp::PackedAtoms { src, dst, fixed_mask: *fixed_mask, atoms: atoms.clone() }),
                };
                let Some(shifted) = shifted else { return false };
                ops.push(shifted);
            }
        }
        _ => return false,
    }
    true
}

fn flat_op_writes_word(op: &FlatOp, w: u32) -> bool {
    match op {
        FlatOp::Zero { dst, len } | FlatOp::Copy { dst, len, .. } => w >= *dst && w < *dst + *len,
        FlatOp::Atom { dst, .. } | FlatOp::PackedAtoms { dst, .. } => *dst == w,
        FlatOp::BitCopy { dst, .. } | FlatOp::BitAtom { dst, .. } | FlatOp::BitPerm { dst, .. } => dst.word as u32 == w,
    }
}

/// Hoist `Zero` ops before bit writes when contiguous or adjacent, merge
/// adjacent `Copy` / `Zero` runs, and coalesce single-word `Zero` + same-offset
/// `BitCopy`/`BitAtom` sequences into `FlatOp::PackedAtoms`.
fn merge_flat_ops(ops: Vec<FlatOp>) -> Vec<FlatOp> {
    let mut out: Vec<FlatOp> = Vec::with_capacity(ops.len());
    let mut i = 0usize;
    while i < ops.len() {
        if let FlatOp::Zero { dst: dw, len: 1 } = ops[i] {
            let mut j = i + 1;
            let mut src_word: Option<u32> = None;
            let mut fixed_mask = 0u64;
            let mut atoms: Vec<(BitPos, Arc<[u64]>)> = Vec::new();
            let mut ok = true;
            while j < ops.len() {
                match &ops[j] {
                    FlatOp::BitCopy { src, dst } if dst.word as u32 == dw && src.shift == dst.shift && src.bits == dst.bits => {
                        if let Some(sw) = src_word {
                            if sw != src.word as u32 {
                                ok = false;
                                break;
                            }
                        } else {
                            src_word = Some(src.word as u32);
                        }
                        fixed_mask |= dst.shifted_mask();
                        j += 1;
                    }
                    FlatOp::BitAtom { src, dst, map } if dst.word as u32 == dw && src.shift == dst.shift && src.bits == dst.bits => {
                        if let Some(sw) = src_word {
                            if sw != src.word as u32 {
                                ok = false;
                                break;
                            }
                        } else {
                            src_word = Some(src.word as u32);
                        }
                        atoms.push((BitPos::new(0, dst.shift, dst.bits), map.clone()));
                        j += 1;
                    }
                    FlatOp::BitCopy { dst, .. } | FlatOp::BitAtom { dst, .. } | FlatOp::BitPerm { dst, .. } if dst.word as u32 == dw => {
                        ok = false;
                        break;
                    }
                    _ => break,
                }
            }
            if ok && !atoms.is_empty() && !ops[j..].iter().any(|op| flat_op_writes_word(op, dw)) {
                if let Some(sw) = src_word {
                    out.push(FlatOp::PackedAtoms { src: sw, dst: dw, fixed_mask, atoms: atoms.into_boxed_slice() });
                    i = j;
                    continue;
                }
            }
        }
        let op = ops[i].clone();
        i += 1;
        match (out.last_mut(), &op) {
            (Some(FlatOp::Copy { src: s0, dst: d0, len: l0 }), FlatOp::Copy { src, dst, len })
                if *s0 + *l0 == *src && *d0 + *l0 == *dst =>
            {
                *l0 += len;
                continue;
            }
            (Some(FlatOp::Zero { dst: d0, len: l0 }), FlatOp::Zero { dst, len }) if *d0 + *l0 == *dst => {
                *l0 += len;
                continue;
            }
            _ => {}
        }
        out.push(op);
    }
    out
}

/// Sort `n`-word elements lexicographically (insertion sort: sets are small).
pub(super) fn sort_elems(w: &mut [u64], n: usize) {
    sort_entries(w, n, n);
}

/// Sort `ew`-word entries lexicographically by their leading `kw`-word keys
/// (insertion sort: sorted sets and sparse maps are small).
pub(super) fn sort_entries(w: &mut [u64], ew: usize, kw: usize) {
    let len = w.len() / ew;
    for i in 1..len {
        let mut j = i;
        while j > 0 && w[(j - 1) * ew..(j - 1) * ew + kw] > w[j * ew..j * ew + kw] {
            for k in 0..ew {
                w.swap((j - 1) * ew + k, j * ew + k);
            }
            j -= 1;
        }
    }
}

/// Estimate `(arc_shared_bytes, per_slot_bytes)` for one compiled `PermPlan` of
/// `(s, layout)` in a single `O(nodes(s))` pass.
fn estimate_plan_bytes(s: &Shape, layout: &ScalarsetLayout) -> Option<(usize, usize)> {
    let (fo, pn) = (size_of::<FlatOp>(), size_of::<PermPlan>());
    let sum_children = |it: &mut dyn Iterator<Item = (&Shape, &ScalarsetLayout)>| -> Option<(usize, usize)> {
        let (mut sh_s, mut fl_s) = (0usize, 0usize);
        for (c, cl) in it {
            let (sh, fl) = estimate_plan_bytes(c, cl)?;
            (sh_s, fl_s) = (sh_s.checked_add(sh)?, fl_s.checked_add(fl)?);
        }
        Some((sh_s, fl_s.max(fo)))
    };
    match s {
        Shape::Never | Shape::Bool | Shape::Dyn | Shape::Ref(_) => Some((0, fo)),
        Shape::Int { lo, hi } if layout.is_int_key() => {
            let len = usize::try_from(hi.checked_sub(*lo)?.checked_add(1)?).ok()?;
            Some((len.min(INT_PERM_MAX_LEN).checked_mul(size_of::<u64>())?, fo))
        }
        Shape::Int { .. } => Some((0, fo)),
        Shape::Atom(u) => Some((u.len().checked_mul(size_of::<u64>())?, fo)),
        Shape::Set { elem, .. } => match bitset_universe(elem) {
            Some(u) => Some((0, fo.checked_add(usize::try_from(u).ok()?.checked_mul(size_of::<u32>())?)?)),
            None => {
                let (sh, fl) = estimate_plan_bytes(elem, layout.set_elem())?;
                Some((0, sh.checked_add(fl)?.checked_add(pn)?))
            }
        },
        Shape::Seq { elem, .. } => {
            let (sh, fl) = estimate_plan_bytes(elem, layout.seq_elem())?;
            Some((0, sh.checked_add(fl)?.checked_add(pn)?))
        }
        Shape::Record(fs) => {
            let syms: Vec<_> = fs.iter().map(|(k, _)| *k).collect();
            sum_children(&mut fs.iter().map(|(k, f)| (f, layout.record_field_by_syms(*k, &syms))))
        }
        Shape::Tuple(es) => {
            if let Some(rng_l) = layout.tuple_int_key_range() {
                if es.is_empty() {
                    Some((0, fo))
                } else {
                    let (sh, fl) = estimate_plan_bytes(&es[0], rng_l)?;
                    Some((sh, es.len().checked_mul(fl.max(fo))?.max(fo)))
                }
            } else {
                sum_children(&mut es.iter().enumerate().map(|(i, e)| (e, layout.tuple_elem(i, es.len()))))
            }
        }
        Shape::Fcn { dom, range, .. } => {
            let (sh, fl) = estimate_plan_bytes(range, layout.fcn_parts().1)?;
            Some((sh, dom.len().checked_mul(fl.max(fo))?.max(fo)))
        }
        Shape::Map { key, range, witness, .. } => {
            let (dom_l, rng_l) = layout.fcn_parts();
            let (r_sh, r_fl) = estimate_plan_bytes(range, rng_l)?;
            let kb = match dense_map_dims(key, range, *witness) {
                Some(d) => d.universe.checked_mul(size_of::<u32>())?,
                None => {
                    let (k_sh, k_fl) = estimate_plan_bytes(key, dom_l)?;
                    k_sh.checked_add(k_fl)?
                }
            };
            Some((0, kb.checked_add(r_sh)?.checked_add(r_fl)?.checked_add(pn)?))
        }
        Shape::Union(arms) => {
            let (sh, fl) = sum_children(&mut arms.iter().map(|a| (a, layout)))?;
            let arms_bytes = arms.len().checked_mul(size_of::<(PermPlan, usize)>())?;
            Some((0, sh.checked_add(fl)?.checked_add(arms_bytes)?))
        }
    }
}

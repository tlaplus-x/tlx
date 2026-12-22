//! Factorized symmetric-group product plans.
//!
//! [`FactorPlan`]s apply any element of a disjoint product of symmetric groups
//! to an encoded value without materializing the full group (`|G|` explicit
//! permutation vectors), driven by a flat per-key image table.

use std::collections::HashMap;
use std::sync::Arc;

pub use tlx_value::{FactorDesc, FactorGroupSpec};
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use super::explicit::{sort_elems, sort_entries};
use crate::dynval;
use crate::layout::{
    bitset_universe, dense_map_dims, words, BitPos, FieldGroup, FieldLayout, FieldLoc, MapDims, SlotLayout, SortedMapDims,
};
use crate::shape::{FcnWitness, SetWitness};
use crate::Shape;

/// Compiled atom-code mapping for `Shape::Atom(u)` under a [`FactorGroupSpec`].
#[derive(Clone, Debug)]
pub struct AtomTable {
    /// For each atom code `c in 0..u.len()`: `Some((factor_idx, key_idx))` if
    /// moved by `G`, else `None` (fixed atom).
    pub code_to_key: Box<[Option<(u16, u16)>]>,
    /// Flat lookup per atom code `0..u.len()` for hot `map_code`: `u32::MAX`
    /// for fixed atoms, else `((factor.offset as u32) << 16) | ((factor.offset + key_idx) as u32)`.
    code_to_slot: Box<[u32]>,
    /// Indexed by `factor.offset + key_idx`: atom code in `u` (`u64::MAX` if
    /// that factor does not occur in `u`).
    pub key_to_code: Box<[u64]>,
    /// Factor indices that occur in `u`.
    pub active_factors: Box<[u16]>,
    /// `Some(g)` iff `u` consists solely of factor `g`'s keys with `code == key_idx`.
    pub direct_factor: Option<u16>,
    /// `Some((lo, len, factor_off))` iff a single active factor occupies the
    /// contiguous atom-code range `lo..lo + len` in exact key order
    /// (`key_to_code[factor_off + k] == lo + k`), enabling branchless register
    /// mapping without table loads.
    pub direct_range: Option<(u64, u32, u32)>,
    /// Factor index for [`Self::direct_range`] (meaningful only when `direct_range.is_some()`).
    pub direct_range_factor: u16,
    /// Precomputed `(factor_idx, bit_mask)` for each active factor when
    /// `code_to_key.len() <= 64` (empty for wider universes): bit `code` is set
    /// iff `code_to_key[code] == Some((factor_idx, _))`.
    pub factor_masks_1w: Box<[(u16, u64)]>,
    /// Monotone permutation-invariant equivalence class per atom code `0..u.len()`:
    /// codes in any active factor's `[min_code, max_code]` span share one
    /// contiguous class (`inv_class_moved[cls] == true`), while fixed atoms
    /// outside every moved span occupy unique singleton classes
    /// (`inv_class_moved[cls] == false`).
    pub inv_class: Box<[u16]>,
    /// Whether invariant class `cls` spans at least one moved atom (non-singleton).
    pub inv_class_moved: Box<[bool]>,
}

impl AtomTable {
    /// Compile an atom table for sorted universe `u`.
    /// Returns `None` if `u` is not closed under `fg` (contains a proper
    /// non-empty subset of some factor `K_g`), `Some(None)` if `u` contains no
    /// moved atoms, and `Some(Some(table))` otherwise.
    pub fn compile(u: &[Value], fg: &FactorGroupSpec) -> Option<Option<Arc<AtomTable>>> {
        Self::compile_inner(u, fg, false)
    }

    /// Compile an atom table for an integer range `lo..=hi` at an `IntKey`
    /// position (`code = (v - lo) as u64`).
    pub fn compile_int_range(lo: i64, hi: i64, fg: &FactorGroupSpec) -> Option<Option<Arc<AtomTable>>> {
        let len = hi.checked_sub(lo).and_then(|d| d.checked_add(1))?;
        if len <= 0 || len > 4096 {
            return None;
        }
        let u: Vec<Value> = (lo..=hi).map(Value::Int).collect();
        Self::compile_inner(&u, fg, true)
    }

    fn compile_inner(u: &[Value], fg: &FactorGroupSpec, allow_int: bool) -> Option<Option<Arc<AtomTable>>> {
        let mut code_to_key = vec![None; u.len()];
        let mut code_to_slot = vec![u32::MAX; u.len()];
        let mut key_to_code = vec![u64::MAX; fg.total_keys];
        let mut counts = vec![0usize; fg.factors.len()];
        for (code, v) in u.iter().enumerate() {
            let atom = if allow_int { SymAtom::from_any_value(v) } else { SymAtom::from_value(v) };
            if let Some(m) = atom {
                if let Some((g, k)) = fg.lookup(m) {
                    let off = fg.factors[g].offset;
                    code_to_key[code] = Some((g as u16, k as u16));
                    code_to_slot[code] = ((off as u32) << 16) | ((off + k) as u32);
                    key_to_code[off + k] = code as u64;
                    counts[g] += 1;
                }
            }
        }
        let mut active_factors = Vec::new();
        for (g, &cnt) in counts.iter().enumerate() {
            if cnt == 0 {
                continue;
            }
            if cnt != fg.factors[g].keys.len() {
                return None;
            }
            active_factors.push(g as u16);
        }
        if active_factors.is_empty() {
            return Some(None);
        }
        let (direct_factor, direct_range, direct_range_factor) = if active_factors.len() == 1 {
            let g = active_factors[0] as usize;
            let f = &fg.factors[g];
            let lo = key_to_code[f.offset];
            let contiguous = (0..f.keys.len()).all(|k| key_to_code[f.offset + k] == lo + k as u64);
            let direct = (lo == 0 && u.len() == f.keys.len() && contiguous).then_some(g as u16);
            let range = contiguous.then_some((lo, f.keys.len() as u32, f.offset as u32));
            (direct, range, g as u16)
        } else {
            (None, None, 0)
        };
        let factor_masks_1w: Box<[(u16, u64)]> = if u.len() <= 64 {
            active_factors
                .iter()
                .map(|&g| {
                    let f = &fg.factors[g as usize];
                    let mut mask = 0u64;
                    for k in 0..f.keys.len() {
                        let code = key_to_code[f.offset + k];
                        debug_assert!(code < 64);
                        mask |= 1u64 << code;
                    }
                    (g, mask)
                })
                .collect()
        } else {
            Box::from([])
        };
        let mut in_moved_span = vec![false; u.len()];
        for &g in &active_factors {
            let f = &fg.factors[g as usize];
            let (mut lo, mut hi) = (usize::MAX, 0usize);
            for k in 0..f.keys.len() {
                let code = key_to_code[f.offset + k] as usize;
                lo = lo.min(code);
                hi = hi.max(code);
            }
            if lo <= hi {
                in_moved_span[lo..=hi].fill(true);
            }
        }
        let mut inv_class = Vec::with_capacity(u.len());
        let mut inv_class_moved = Vec::new();
        for (c, &moved) in in_moved_span.iter().enumerate() {
            if moved && c > 0 && in_moved_span[c - 1] {
                inv_class.push((inv_class_moved.len() - 1) as u16);
            } else {
                let cls = inv_class_moved.len() as u16;
                inv_class_moved.push(moved);
                inv_class.push(cls);
            }
        }
        Some(Some(Arc::new(AtomTable {
            code_to_key: code_to_key.into(),
            code_to_slot: code_to_slot.into(),
            key_to_code: key_to_code.into(),
            active_factors: active_factors.into(),
            direct_factor,
            direct_range,
            direct_range_factor,
            factor_masks_1w,
            inv_class: inv_class.into(),
            inv_class_moved: inv_class_moved.into(),
        })))
    }

    #[inline(always)]
    pub fn lookup_code(&self, code: u64) -> Option<(u16, u16)> {
        if let Some((lo, len, _)) = self.direct_range {
            let d = code.wrapping_sub(lo);
            return (d < len as u64).then_some((self.direct_range_factor, d as u16));
        }
        self.code_to_key[code as usize]
    }

    #[inline(always)]
    pub fn map_code(&self, _fg: &FactorGroupSpec, img: &[u16], code: u64) -> u64 {
        if let Some((lo, len, off)) = self.direct_range {
            let d = code.wrapping_sub(lo);
            return if d < len as u64 { lo + img[off as usize + d as usize] as u64 } else { code };
        }
        let entry = self.code_to_slot[code as usize];
        if entry == u32::MAX {
            return code;
        }
        let off = (entry >> 16) as usize;
        let flat = (entry & 0xffff) as usize;
        self.key_to_code[off + img[flat] as usize]
    }
}

mod rank;

use rank::value_has_moved_with_layout;
pub use rank::{for_each_moved_in_value_with_layout, DomMap, RankPlan};

/// Deterministic, allocation-free 64-bit value digest for `Shape::Dyn` orbit
/// comparison and fingerprinting without interning candidates into `dynval`.
#[inline]
fn orbit_dyn_digest(v: &Value) -> u64 {
    use std::hash::BuildHasher;
    tlx_base::hash::fmix64(tlx_base::hash::FxBuildHasher::default().hash_one(v))
}

/// One compiled word-aligned unit of a [`FactorPlan::Product`] (`Record`/`Tuple`).
#[derive(Clone)]
pub enum ProductUnit {
    /// Contiguous invariant words: `dst[offset..offset + len] = src[offset..offset + len]`.
    Copy { offset: usize, len: usize },
    /// One word-aligned field with moved atoms at `offset`, indexing into
    /// `FactorPlan::Product::fields[field_idx]`.
    Word { field_idx: usize, offset: usize },
    /// One packed `u64` word at `word` whose moved sub-word fields are all
    /// `FactorPlan::Atom`s (MSB-first), avoiding `fields[idx]` indirection.
    PackedAtoms { word: usize, fixed_mask: u64, atoms: Box<[(BitPos, Arc<AtomTable>)]> },
    /// One packed `u64` word at `word`: invariant bits are preserved via
    /// `src[word] & fixed_mask`, and each `(pos, field_idx)` bitfield
    /// indexes its owned sub-word `FactorPlan` in `FactorPlan::Product::fields`.
    Packed { word: usize, fixed_mask: u64, fields: Box<[(BitPos, usize)]> },
}

/// Factorized per-shape permutation plan compiled once per variable for a
/// [`FactorGroupSpec`], applicable for any permutation `img: &[u16]` without
/// materializing `|G|` explicit [`PermPlan`] vectors.
#[derive(Clone)]
pub enum FactorPlan {
    /// Unaffected by any permutation in `G`: copy `n` words.
    Copy(usize),
    /// An atom word mapped through `AtomTable`.
    Atom(Arc<AtomTable>),
    /// A bitset over a `Shape::Atom` universe.
    BitsetAtom { table: Arc<AtomTable>, words: usize },
    /// A bitset over a compound finite universe (`<= MAX_BITSET_UNIVERSE`).
    BitsetRank { rank: Box<RankPlan>, words: usize },
    /// A sorted-array set of `elem_words`-word elements.
    Sorted { elem: Box<FactorPlan>, elem_words: usize, words: usize },
    /// A sequence of word-aligned elements.
    Seq { elem: Box<FactorPlan>, elem_words: usize, words: usize },
    /// A sequence of packed sub-word elements (`bits`-wide, permuted by `elem`).
    SeqBits { bits: u8, elem: Box<FactorPlan>, words: usize },
    /// A record or tuple: `fields` in field order for refinement, and merged
    /// word-aligned `units` for fast permutation application.
    Product { fields: Box<[(FieldLoc, FactorPlan)]>, units: Box<[ProductUnit]>, words: usize },
    /// A fixed-domain function `[dom -> range]` with optional trailing words.
    Fcn { dom: DomMap, slot: SlotLayout, range: Box<FactorPlan>, extra: usize, dynamic_witness: bool, words: usize },
    /// A partial map over a bitset key universe.
    Map { key: Box<RankPlan>, dims: MapDims, range: Box<FactorPlan>, dynamic_witness: bool, words: usize },
    /// A sorted-entries partial map: permute keys and values, then re-sort entries by key words.
    SortedMap { key: Box<FactorPlan>, range: Box<FactorPlan>, dims: SortedMapDims, dynamic_witness: bool, words: usize },
    /// A union: arm index word, then arm payload padded to `words`.
    Union { arms: Box<[FactorPlan]>, words: usize },
    /// A `Dyn` handle.
    Dyn(ScalarsetLayout),
    /// A value store handle.
    Ref(crate::store::StoreRef, ScalarsetLayout),
}

impl FactorPlan {
    /// Compile a factorized permutation plan for `shape` under `fg`.
    /// Returns `None` if `shape` is not closed under `fg`.
    pub fn compile(shape: &Shape, fg: &FactorGroupSpec) -> Option<FactorPlan> {
        Self::compile_with_layout(shape, fg, &ScalarsetLayout::Plain)
    }

    /// Like [`Self::compile`], using `layout` to permute `Shape::Int` positions
    /// marked as `ScalarsetLayout::IntKey`.
    pub fn compile_with_layout(shape: &Shape, fg: &FactorGroupSpec, layout: &ScalarsetLayout) -> Option<FactorPlan> {
        let n = words(shape);
        Some(match shape {
            Shape::Never | Shape::Bool => FactorPlan::Copy(n),
            Shape::Int { lo, hi } => {
                if !layout.is_int_key() {
                    FactorPlan::Copy(n)
                } else {
                    match AtomTable::compile_int_range(*lo, *hi, fg)? {
                        None => FactorPlan::Copy(n),
                        Some(table) => FactorPlan::Atom(table),
                    }
                }
            }
            Shape::Atom(u) => match AtomTable::compile(u, fg)? {
                None => FactorPlan::Copy(n),
                Some(table) => FactorPlan::Atom(table),
            },
            Shape::Set { elem, witness, .. } if bitset_universe(elem).is_some() => {
                let rp = RankPlan::compile_with_layout(elem, fg, layout.set_elem())?;
                match rp {
                    RankPlan::Identity => FactorPlan::Copy(n),
                    _ if *witness != SetWitness::Enumerated => return None,
                    RankPlan::Atom(table) => FactorPlan::BitsetAtom { table, words: n },
                    other => FactorPlan::BitsetRank { rank: Box::new(other), words: n },
                }
            }
            Shape::Set { elem, witness, .. } => match FactorPlan::compile_with_layout(elem, fg, layout.set_elem())? {
                FactorPlan::Copy(_) => FactorPlan::Copy(n),
                p if *witness == SetWitness::Enumerated => FactorPlan::Sorted { elem: Box::new(p), elem_words: words(elem), words: n },
                _ => return None,
            },
            Shape::Seq { elem, .. } => {
                if layout.tuple_int_key_range().is_some() {
                    return None;
                }
                match FactorPlan::compile_with_layout(elem, fg, layout.seq_elem())? {
                    FactorPlan::Copy(_) => FactorPlan::Copy(n),
                    p => match SlotLayout::of(elem) {
                        SlotLayout::Words(ew) => FactorPlan::Seq { elem: Box::new(p), elem_words: ew, words: n },
                        SlotLayout::Bits { bits, .. } => FactorPlan::SeqBits { bits, elem: Box::new(p), words: n },
                    },
                }
            }
            Shape::Record(fs) => {
                let field_syms: Vec<tlx_value::Sym> = fs.iter().map(|(k, _)| *k).collect();
                let parts: Vec<(&Shape, &ScalarsetLayout)> =
                    fs.iter().map(|(k, f)| (f, layout.record_field_by_syms(*k, &field_syms))).collect();
                compile_factor_product(&parts, fg, n)?
            }
            Shape::Tuple(es) => {
                if let Some(rng_l) = layout.tuple_int_key_range() {
                    if es.is_empty() {
                        FactorPlan::Copy(n)
                    } else {
                        if !es.windows(2).all(|w| w[0] == w[1]) {
                            return None;
                        }
                        let dom: Vec<Value> = (1..=es.len()).map(|i| Value::Int(i as i64)).collect();
                        let dm = DomMap::compile_with_layout(&dom, fg, &ScalarsetLayout::IntKey)?;
                        let rp = FactorPlan::compile_with_layout(&es[0], fg, rng_l)?;
                        let slot = SlotLayout::of_fixed(&es[0], es.len());
                        if (dm.is_identity() && rp.is_identity()) || matches!(slot, SlotLayout::Words(0)) {
                            FactorPlan::Copy(n)
                        } else {
                            FactorPlan::Fcn { dom: dm, slot, range: Box::new(rp), extra: 0, dynamic_witness: false, words: n }
                        }
                    }
                } else {
                    let parts: Vec<(&Shape, &ScalarsetLayout)> =
                        es.iter().enumerate().map(|(i, e)| (e, layout.tuple_elem(i, es.len()))).collect();
                    compile_factor_product(&parts, fg, n)?
                }
            }
            Shape::Fcn { dom, range, witness, key_variants } => {
                let (dom_l, rng_l) = layout.fcn_parts();
                let extra = witness.extra_words() + key_variants.len();
                let dynamic_witness = *witness == FcnWitness::Dynamic;
                let dm = if key_variants.is_empty() {
                    DomMap::compile_with_layout(dom, fg, dom_l)?
                } else {
                    if dom.iter().any(|k| value_has_moved_with_layout(k, dom_l, fg))
                        || key_variants.iter().any(|(_, vs)| vs.iter().any(|k| value_has_moved_with_layout(k, dom_l, fg)))
                    {
                        return None;
                    }
                    DomMap::Fixed(dom.len())
                };
                let rp = FactorPlan::compile_with_layout(range, fg, rng_l)?;
                let slot = SlotLayout::of_fixed(range, dom.len());
                if (dm.is_identity() && rp.is_identity()) || matches!(slot, SlotLayout::Words(0)) {
                    FactorPlan::Copy(n)
                } else {
                    FactorPlan::Fcn { dom: dm, slot, range: Box::new(rp), extra, dynamic_witness, words: n }
                }
            }
            Shape::Map { key, range, max_card, witness } => {
                let (dom_l, rng_l) = layout.fcn_parts();
                let dynamic_witness = *witness == FcnWitness::Dynamic;
                if let Some(dims) = dense_map_dims(key, range, *witness) {
                    let kp = RankPlan::compile_with_layout(key, fg, dom_l)?;
                    let rp = FactorPlan::compile_with_layout(range, fg, rng_l)?;
                    if kp.is_identity() && rp.is_identity() {
                        FactorPlan::Copy(n)
                    } else {
                        FactorPlan::Map { key: Box::new(kp), dims, range: Box::new(rp), dynamic_witness, words: n }
                    }
                } else {
                    let kp = FactorPlan::compile_with_layout(key, fg, dom_l)?;
                    let rp = FactorPlan::compile_with_layout(range, fg, rng_l)?;
                    if kp.is_identity() && rp.is_identity() {
                        FactorPlan::Copy(n)
                    } else {
                        let dims = SortedMapDims::new(*max_card, words(key), words(range));
                        FactorPlan::SortedMap { key: Box::new(kp), range: Box::new(rp), dims, dynamic_witness, words: n }
                    }
                }
            }
            Shape::Union(arms) => {
                let plans: Vec<FactorPlan> = arms.iter().map(|a| FactorPlan::compile_with_layout(a, fg, layout)).collect::<Option<_>>()?;
                if plans.iter().all(FactorPlan::is_identity) {
                    FactorPlan::Copy(n)
                } else {
                    FactorPlan::Union { arms: plans.into(), words: n }
                }
            }
            Shape::Dyn => FactorPlan::Dyn(layout.clone()),
            Shape::Ref(store) => FactorPlan::Ref(store.clone(), layout.clone()),
        })
    }

    #[inline]
    pub fn is_identity(&self) -> bool {
        matches!(self, FactorPlan::Copy(_))
    }

    #[inline]
    pub fn words(&self) -> usize {
        match self {
            FactorPlan::Copy(n) => *n,
            FactorPlan::Atom(_) | FactorPlan::Dyn(_) | FactorPlan::Ref(_, _) => 1,
            FactorPlan::BitsetAtom { words, .. }
            | FactorPlan::BitsetRank { words, .. }
            | FactorPlan::Sorted { words, .. }
            | FactorPlan::Seq { words, .. }
            | FactorPlan::SeqBits { words, .. }
            | FactorPlan::Product { words, .. }
            | FactorPlan::Fcn { words, .. }
            | FactorPlan::Map { words, .. }
            | FactorPlan::SortedMap { words, .. }
            | FactorPlan::Union { words, .. } => *words,
        }
    }

    /// True iff this plan or any descendant contains a multi-word (`>= 2` words)
    /// bitset (for `Set` or `Map`), where little-endian multi-word bitset order
    /// differs from plain slice `.cmp()`.
    pub fn has_wide_bitset(&self) -> bool {
        match self {
            FactorPlan::Copy(_) | FactorPlan::Atom(_) | FactorPlan::SeqBits { .. } | FactorPlan::Dyn(_) | FactorPlan::Ref(_, _) => false,
            FactorPlan::BitsetAtom { words, .. } | FactorPlan::BitsetRank { words, .. } => *words > 1,
            FactorPlan::Sorted { elem, .. } | FactorPlan::Seq { elem, .. } => elem.has_wide_bitset(),
            FactorPlan::Product { fields, .. } => fields.iter().any(|(_, p)| p.has_wide_bitset()),
            FactorPlan::Fcn { range, .. } => range.has_wide_bitset(),
            FactorPlan::Map { dims, range, .. } => dims.bitset_words > 1 || range.has_wide_bitset(),
            FactorPlan::SortedMap { key, range, .. } => key.has_wide_bitset() || range.has_wide_bitset(),
            FactorPlan::Union { arms, .. } => arms.iter().any(FactorPlan::has_wide_bitset),
        }
    }

    /// True iff this plan or any descendant contains a `Shape::Dyn` slot.
    pub fn has_dyn(&self) -> bool {
        match self {
            FactorPlan::Dyn(_) => true,
            FactorPlan::Sorted { elem, .. } | FactorPlan::Seq { elem, .. } => elem.has_dyn(),
            FactorPlan::Product { fields, .. } => fields.iter().any(|(_, p)| p.has_dyn()),
            FactorPlan::Fcn { range, .. } | FactorPlan::Map { range, .. } => range.has_dyn(),
            FactorPlan::SortedMap { key, range, .. } => key.has_dyn() || range.has_dyn(),
            FactorPlan::Union { arms, .. } => arms.iter().any(FactorPlan::has_dyn),
            _ => false,
        }
    }

    /// Apply permutation `img` to `src` into `dst` (safe, validates handles).
    pub fn apply(&self, fg: &FactorGroupSpec, img: &[u16], src: &[u64], dst: &mut [u64]) {
        // SAFETY: `TRUSTED = false` validates any decoded handle.
        unsafe { self.apply_impl::<false, false>(fg, img, None, src, dst) }
    }

    /// Apply permutation `img` to trusted encoded words `src` into `dst`.
    ///
    /// # Safety
    /// `src` must be a valid encoding of this plan's shape; active Dyn handles
    /// must satisfy `dynval::lookup_unchecked`'s publication contract.
    pub unsafe fn apply_unchecked(&self, fg: &FactorGroupSpec, img: &[u16], src: &[u64], dst: &mut [u64]) {
        // SAFETY: caller upholds valid encoding and handle publication contract.
        unsafe { self.apply_impl::<true, false>(fg, img, None, src, dst) }
    }

    /// Apply permutation `img` to trusted encoded words `src` into `dst` in
    /// orbit-canonical form: `Ref` slots write semantic digests directly without
    /// mutating the value store, and trailing dynamic witness words are zeroed.
    ///
    /// # Safety
    /// Same contract as [`Self::apply_unchecked`].
    pub unsafe fn apply_orbit_unchecked(&self, fg: &FactorGroupSpec, img: &[u16], src: &[u64], dst: &mut [u64]) {
        // SAFETY: caller upholds valid encoding and handle publication contract.
        unsafe { self.apply_impl::<true, true>(fg, img, None, src, dst) }
    }

    /// Like [`Self::apply_orbit_unchecked`], additionally composing a
    /// support-disjoint coset map `coset` on `Shape::Ref` and `Shape::Dyn`
    /// leaves so `SemiFactorSymmetry` never interns coset images into the value
    /// store or `dynval` table.
    ///
    /// # Safety
    /// Same contract as [`Self::apply_unchecked`].
    pub unsafe fn apply_orbit_with_coset_unchecked(
        &self,
        fg: &FactorGroupSpec,
        img: &[u16],
        coset: Option<&HashMap<SymAtom, Value>>,
        src: &[u64],
        dst: &mut [u64],
    ) {
        // SAFETY: caller upholds valid encoding and handle publication contract.
        unsafe { self.apply_impl::<true, true>(fg, img, coset, src, dst) }
    }

    unsafe fn apply_impl<const TRUSTED: bool, const ORBIT_CANON: bool>(
        &self,
        fg: &FactorGroupSpec,
        img: &[u16],
        coset: Option<&HashMap<SymAtom, Value>>,
        src: &[u64],
        dst: &mut [u64],
    ) {
        // SAFETY: recursive child slices follow the validated layout contract.
        unsafe {
            match self {
                FactorPlan::Copy(0) => {}
                FactorPlan::Copy(1) => dst[0] = src[0],
                FactorPlan::Copy(n) => dst[..*n].copy_from_slice(&src[..*n]),
                FactorPlan::Atom(table) => dst[0] = table.map_code(fg, img, src[0]),
                FactorPlan::BitsetAtom { table, words: 1 } => {
                    let mut out = 0u64;
                    let mut b = src[0];
                    while b != 0 {
                        let r = b.trailing_zeros() as u64;
                        b &= b - 1;
                        out |= 1u64 << table.map_code(fg, img, r);
                    }
                    dst[0] = out;
                }
                FactorPlan::BitsetAtom { table, words } => {
                    dst[..*words].fill(0);
                    for (i, &w) in src[..*words].iter().enumerate() {
                        let mut b = w;
                        while b != 0 {
                            let r = (i * 64 + b.trailing_zeros() as usize) as u64;
                            b &= b - 1;
                            let t = table.map_code(fg, img, r) as usize;
                            dst[t / 64] |= 1u64 << (t % 64);
                        }
                    }
                }
                FactorPlan::BitsetRank { rank, words } => {
                    dst[..*words].fill(0);
                    for (i, &w) in src[..*words].iter().enumerate() {
                        let mut b = w;
                        while b != 0 {
                            let r = (i * 64 + b.trailing_zeros() as usize) as u64;
                            b &= b - 1;
                            let t = rank.map_rank(fg, img, r) as usize;
                            dst[t / 64] |= 1u64 << (t % 64);
                        }
                    }
                }
                FactorPlan::Sorted { elem, elem_words, words } => {
                    let (n, ew) = (src[0] as usize, *elem_words);
                    dst[0] = src[0];
                    for i in 0..n {
                        let o = 1 + i * ew;
                        elem.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, coset, &src[o..o + ew], &mut dst[o..o + ew]);
                    }
                    dst[1 + n * ew..*words].fill(0);
                    if n > 1 {
                        sort_elems(&mut dst[1..1 + n * ew], ew);
                    }
                }
                FactorPlan::Seq { elem, elem_words, words } => {
                    let (n, ew) = (src[0] as usize, *elem_words);
                    dst[0] = src[0];
                    for i in 0..n {
                        let o = 1 + i * ew;
                        elem.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, coset, &src[o..o + ew], &mut dst[o..o + ew]);
                    }
                    dst[1 + n * ew..*words].fill(0);
                }
                FactorPlan::SeqBits { bits, elem, words } => {
                    let n = src[0] as usize;
                    dst[0] = src[0];
                    dst[1..*words].fill(0);
                    for i in 0..n {
                        let raw = SlotLayout::extract(*bits, &src[1..], i);
                        let mapped = apply_packed_factor::<TRUSTED, ORBIT_CANON>(elem, fg, img, raw);
                        SlotLayout::set_zeroed(*bits, &mut dst[1..], i, mapped);
                    }
                }
                FactorPlan::Product { fields, units, .. } => {
                    for unit in units.iter() {
                        match unit {
                            ProductUnit::Copy { offset, len: 1 } => dst[*offset] = src[*offset],
                            ProductUnit::Copy { offset, len } => {
                                let o = *offset;
                                dst[o..o + *len].copy_from_slice(&src[o..o + *len]);
                            }
                            ProductUnit::Word { field_idx, offset } => {
                                fields[*field_idx].1.apply_impl::<TRUSTED, ORBIT_CANON>(
                                    fg,
                                    img,
                                    coset,
                                    &src[*offset..],
                                    &mut dst[*offset..],
                                );
                            }
                            ProductUnit::PackedAtoms { word, fixed_mask, atoms } => {
                                let sw = src[*word];
                                let mut w = sw & *fixed_mask;
                                for (pos, table) in atoms.iter() {
                                    let raw = (sw >> pos.shift) & pos.mask();
                                    w |= table.map_code(fg, img, raw) << pos.shift;
                                }
                                dst[*word] = w;
                            }
                            ProductUnit::Packed { word, fixed_mask, fields: packed } => {
                                let sw = src[*word];
                                let mut w = sw & *fixed_mask;
                                for &(pos, field_idx) in packed.iter() {
                                    let raw = (sw >> pos.shift) & pos.mask();
                                    let mapped = apply_packed_factor::<TRUSTED, ORBIT_CANON>(&fields[field_idx].1, fg, img, raw);
                                    w |= mapped << pos.shift;
                                }
                                dst[*word] = w;
                            }
                        }
                    }
                }
                FactorPlan::Fcn { dom, slot, range, extra, dynamic_witness, words } => {
                    let len = dom.len();
                    let payload_words = slot.array_words(len);
                    match *slot {
                        SlotLayout::Words(rw) => {
                            if let DomMap::DirectFactor { factor, .. } = dom {
                                let off = fg.factors[*factor as usize].offset;
                                for i in 0..len {
                                    let t = img[off + i] as usize;
                                    range.apply_impl::<TRUSTED, ORBIT_CANON>(
                                        fg,
                                        img,
                                        coset,
                                        &src[i * rw..(i + 1) * rw],
                                        &mut dst[t * rw..(t + 1) * rw],
                                    );
                                }
                            } else {
                                for i in 0..len {
                                    let t = dom.map_slot(fg, img, i);
                                    range.apply_impl::<TRUSTED, ORBIT_CANON>(
                                        fg,
                                        img,
                                        coset,
                                        &src[i * rw..(i + 1) * rw],
                                        &mut dst[t * rw..(t + 1) * rw],
                                    );
                                }
                            }
                        }
                        SlotLayout::Bits { .. } => {
                            dst[..payload_words].fill(0);
                            for i in 0..len {
                                let t = dom.map_slot(fg, img, i);
                                let raw = slot.extract_at(src, i);
                                let mapped = apply_packed_factor::<TRUSTED, ORBIT_CANON>(range, fg, img, raw);
                                slot.set_zeroed_at(dst, t, mapped);
                            }
                        }
                    }
                    if *extra > 0 {
                        if ORBIT_CANON {
                            dst[payload_words..*words].fill(0);
                        } else {
                            dst[payload_words..*words].copy_from_slice(&src[payload_words..*words]);
                        }
                    }
                    let _ = dynamic_witness;
                }
                FactorPlan::Map { key, dims, range, dynamic_witness, words } => {
                    let bw = dims.bitset_words;
                    dst[..*words].fill(0);
                    match dims.slot {
                        SlotLayout::Words(rw) => {
                            for (i, &w) in src[..bw].iter().enumerate() {
                                let mut b = w;
                                while b != 0 {
                                    let r = i * 64 + b.trailing_zeros() as usize;
                                    b &= b - 1;
                                    let t = key.map_rank(fg, img, r as u64) as usize;
                                    dst[t / 64] |= 1u64 << (t % 64);
                                    range.apply_impl::<TRUSTED, ORBIT_CANON>(
                                        fg,
                                        img,
                                        coset,
                                        &src[bw + r * rw..bw + (r + 1) * rw],
                                        &mut dst[bw + t * rw..bw + (t + 1) * rw],
                                    );
                                }
                            }
                        }
                        SlotLayout::Bits { .. } => {
                            for (i, &w) in src[..bw].iter().enumerate() {
                                let mut b = w;
                                while b != 0 {
                                    let r = i * 64 + b.trailing_zeros() as usize;
                                    b &= b - 1;
                                    let t = key.map_rank(fg, img, r as u64) as usize;
                                    dst[t / 64] |= 1u64 << (t % 64);
                                    let raw = dims.slot.extract_at(&src[bw..], r);
                                    let mapped = apply_packed_factor::<TRUSTED, ORBIT_CANON>(range, fg, img, raw);
                                    dims.slot.set_zeroed_at(&mut dst[bw..], t, mapped);
                                }
                            }
                        }
                    }
                    if *dynamic_witness {
                        dst[*words - 1] = if ORBIT_CANON { 0 } else { src[*words - 1] };
                    }
                }
                FactorPlan::SortedMap { key, range, dims, dynamic_witness, words } => {
                    let len = src[0] as usize;
                    let (kw, rw, ew) = (dims.key_words, dims.range_words, dims.entry_words());
                    dst[0] = src[0];
                    for i in 0..len {
                        let ko = 1 + i * ew;
                        let vo = ko + kw;
                        key.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, coset, &src[ko..ko + kw], &mut dst[ko..ko + kw]);
                        if rw > 0 {
                            range.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, coset, &src[vo..vo + rw], &mut dst[vo..vo + rw]);
                        }
                    }
                    dst[1 + len * ew..dims.words()].fill(0);
                    if !key.is_identity() && len > 1 {
                        sort_entries(&mut dst[1..1 + len * ew], ew, kw);
                    }
                    if *dynamic_witness {
                        dst[*words - 1] = if ORBIT_CANON { 0 } else { src[*words - 1] };
                    }
                }
                FactorPlan::Union { arms, words } => {
                    let tag = src[0];
                    dst[0] = tag;
                    let arm = &arms[tag as usize];
                    match arm {
                        FactorPlan::Copy(0) => dst[1..*words].fill(0),
                        FactorPlan::Copy(cw) => {
                            let end = 1 + *cw;
                            dst[1..end].copy_from_slice(&src[1..end]);
                            if end < *words {
                                dst[end..*words].fill(0);
                            }
                        }
                        FactorPlan::Product { units, words: pw, .. }
                            if units.len() == 1 && matches!(units[0], ProductUnit::PackedAtoms { word: 0, .. }) =>
                        {
                            let ProductUnit::PackedAtoms { fixed_mask, ref atoms, .. } = units[0] else { unreachable!() };
                            let sw = src[1];
                            let mut w = sw & fixed_mask;
                            for (pos, table) in atoms.iter() {
                                w |= table.map_code(fg, img, (sw >> pos.shift) & pos.mask()) << pos.shift;
                            }
                            dst[1] = w;
                            let end = 1 + *pw;
                            if end < *words {
                                dst[end..*words].fill(0);
                            }
                        }
                        _ => {
                            let end = 1 + arm.words();
                            arm.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, coset, &src[1..end], &mut dst[1..end]);
                            if end < *words {
                                dst[end..*words].fill(0);
                            }
                        }
                    }
                }
                FactorPlan::Dyn(layout) => {
                    let v = if TRUSTED { dynval::lookup_unchecked(src[0]) } else { dynval::lookup(src[0]) };
                    let map_atom = |m: SymAtom| coset.and_then(|c| c.get(&m)).or_else(|| fg.map_atom(m, img)).cloned();
                    let permuted = if layout.has_int_key() {
                        tlx_value::ops::permute_shared_with_layout(&v, layout, &map_atom)
                    } else {
                        tlx_value::ops::permute_shared(&v, &map_atom)
                    };
                    if ORBIT_CANON {
                        dst[0] = match permuted {
                            Ok(Some(p)) => orbit_dyn_digest(&p),
                            _ => orbit_dyn_digest(&v),
                        };
                    } else {
                        dst[0] = match permuted {
                            Ok(Some(p)) => dynval::intern_exact(&p),
                            _ => src[0],
                        };
                    }
                }
                FactorPlan::Ref(store, layout) => {
                    let v = if TRUSTED { store.thaw(src[0]) } else { store.try_thaw(src[0]).expect("valid value store handle") };
                    let map_atom = |m: SymAtom| coset.and_then(|c| c.get(&m)).or_else(|| fg.map_atom(m, img)).cloned();
                    let permuted = if layout.has_int_key() {
                        tlx_value::ops::permute_shared_with_layout(&v, layout, &map_atom)
                    } else {
                        tlx_value::ops::permute_shared(&v, &map_atom)
                    };
                    match permuted {
                        Ok(Some(p)) => {
                            dst[0] = if ORBIT_CANON {
                                crate::store::digest_of_value(&p).unwrap_or_else(|_| store.digest(src[0]))
                            } else {
                                store.freeze(&p).unwrap_or(src[0])
                            };
                        }
                        _ => {
                            dst[0] = if ORBIT_CANON { store.digest(src[0]) } else { src[0] };
                        }
                    }
                }
            }
        }
    }
}

/// Apply a 1-word sub-word `FactorPlan` to `raw` (`0..bits`) directly in registers.
#[inline]
unsafe fn apply_packed_factor<const TRUSTED: bool, const ORBIT_CANON: bool>(
    plan: &FactorPlan,
    fg: &FactorGroupSpec,
    img: &[u16],
    raw: u64,
) -> u64 {
    match plan {
        FactorPlan::Copy(_) => raw,
        FactorPlan::Atom(table) => table.map_code(fg, img, raw),
        _ => {
            let mut tmp = [0u64];
            // SAFETY: sub-word packed plans are witness-free, Dyn/Ref-free 1-word plans.
            unsafe { plan.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, None, &[raw], &mut tmp) };
            tmp[0]
        }
    }
}

fn compile_factor_product(parts: &[(&Shape, &ScalarsetLayout)], fg: &FactorGroupSpec, n: usize) -> Option<FactorPlan> {
    let fl = FieldLayout::of_shapes(parts.iter().map(|(s, _)| *s));
    let plans: Vec<FactorPlan> = parts.iter().map(|(p, l)| FactorPlan::compile_with_layout(p, fg, l)).collect::<Option<_>>()?;
    if plans.iter().all(FactorPlan::is_identity) {
        return Some(FactorPlan::Copy(n));
    }
    let mut units: Vec<ProductUnit> = Vec::new();
    let push_copy = |units: &mut Vec<ProductUnit>, offset: usize, len: usize| {
        if len == 0 {
            return;
        }
        if let Some(ProductUnit::Copy { offset: o0, len: l0 }) = units.last_mut() {
            if *o0 + *l0 == offset {
                *l0 += len;
                return;
            }
        }
        units.push(ProductUnit::Copy { offset, len });
    };
    for group in fl.word_groups() {
        match group {
            FieldGroup::Word { index, offset, words: w } => {
                if plans[*index].is_identity() {
                    push_copy(&mut units, *offset, *w);
                } else if let FactorPlan::Product { units: inner, .. } = &plans[*index] {
                    if inner.iter().all(|u| matches!(u, ProductUnit::Copy { .. } | ProductUnit::PackedAtoms { .. })) {
                        for u in inner.iter() {
                            match u {
                                ProductUnit::Copy { offset: io, len } => push_copy(&mut units, *offset + *io, *len),
                                ProductUnit::PackedAtoms { word, fixed_mask, atoms } => units.push(ProductUnit::PackedAtoms {
                                    word: *offset + *word,
                                    fixed_mask: *fixed_mask,
                                    atoms: atoms.clone(),
                                }),
                                _ => unreachable!(),
                            }
                        }
                    } else {
                        units.push(ProductUnit::Word { field_idx: *index, offset: *offset });
                    }
                } else {
                    units.push(ProductUnit::Word { field_idx: *index, offset: *offset });
                }
            }
            FieldGroup::Packed { word, fields } => {
                let mut fixed_mask = 0u64;
                let mut moved = Vec::new();
                for &(i, pos) in fields.iter() {
                    if plans[i].is_identity() {
                        fixed_mask |= pos.shifted_mask();
                    } else {
                        moved.push((pos, i));
                    }
                }
                if moved.is_empty() {
                    push_copy(&mut units, *word, 1);
                } else {
                    // Store MSB-first so invariant prefix scans traverse packed bitfields in `u64::cmp` order.
                    moved.sort_unstable_by(|a, b| b.0.shift.cmp(&a.0.shift));
                    let can_flatten_atoms = moved.iter().all(|&(_, idx)| match &plans[idx] {
                        FactorPlan::Atom(_) => true,
                        FactorPlan::Product { units: inner, words: 1, .. } => {
                            inner.len() == 1 && matches!(inner[0], ProductUnit::PackedAtoms { word: 0, .. })
                        }
                        _ => false,
                    });
                    if can_flatten_atoms {
                        let mut atoms: Vec<(BitPos, Arc<AtomTable>)> = Vec::with_capacity(moved.len());
                        for &(pos, idx) in &moved {
                            match &plans[idx] {
                                FactorPlan::Atom(table) => atoms.push((pos, Arc::clone(table))),
                                FactorPlan::Product { units: inner, .. } => {
                                    let ProductUnit::PackedAtoms { fixed_mask: sub_fixed, atoms: sub_atoms, .. } = &inner[0] else {
                                        unreachable!()
                                    };
                                    debug_assert_eq!(sub_fixed & !pos.mask(), 0);
                                    fixed_mask |= sub_fixed << pos.shift;
                                    for (sub_pos, table) in sub_atoms.iter() {
                                        debug_assert!(sub_pos.shift + sub_pos.bits <= pos.bits);
                                        atoms.push((BitPos::new(*word, pos.shift + sub_pos.shift, sub_pos.bits), Arc::clone(table)));
                                    }
                                }
                                _ => unreachable!(),
                            }
                        }
                        // Store MSB-first so invariant prefix scans traverse packed bitfields in `u64::cmp` order.
                        atoms.sort_unstable_by(|a, b| b.0.shift.cmp(&a.0.shift));
                        units.push(ProductUnit::PackedAtoms { word: *word, fixed_mask, atoms: atoms.into_boxed_slice() });
                    } else {
                        units.push(ProductUnit::Packed { word: *word, fixed_mask, fields: moved.into() });
                    }
                }
            }
        }
    }
    let fields: Box<[(FieldLoc, FactorPlan)]> = fl.locs.iter().copied().zip(plans).collect();
    Some(FactorPlan::Product { fields, units: units.into(), words: n })
}

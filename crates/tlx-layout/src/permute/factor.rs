//! Factorized symmetric-group product plans.
//!
//! [`FactorPlan`]s apply any element of a disjoint product of symmetric groups
//! to an encoded value without materializing the full group (`|G|` explicit
//! permutation vectors), driven by a flat per-key image table.

use std::sync::Arc;

pub use tlx_value::{FactorDesc, FactorGroupSpec};
use tlx_value::{ScalarsetLayout, SymAtom, Value};

use super::explicit::{sort_elems, sort_entries};
use crate::dynval;
use crate::layout::{
    bitset_universe, dense_map_dims, rank, words, BitPos, FieldGroup, FieldLayout, FieldLoc, MapDims, SlotLayout, SortedMapDims,
};
use crate::shape::{binom, FcnWitness, SetWitness};
use crate::Shape;

/// Compiled atom-code mapping for `Shape::Atom(u)` under a [`FactorGroupSpec`].
#[derive(Clone, Debug)]
pub struct AtomTable {
    /// For each atom code `c in 0..u.len()`: `Some((factor_idx, key_idx))` if
    /// moved by `G`, else `None` (fixed atom).
    pub code_to_key: Box<[Option<(u16, u16)>]>,
    /// Indexed by `factor.offset + key_idx`: atom code in `u` (`u64::MAX` if
    /// that factor does not occur in `u`).
    pub key_to_code: Box<[u64]>,
    /// Factor indices that occur in `u`.
    pub active_factors: Box<[u16]>,
    /// `Some(g)` iff `u` consists solely of factor `g`'s keys with `code == key_idx`.
    pub direct_factor: Option<u16>,
    /// Precomputed `(factor_idx, bit_mask)` for each active factor when
    /// `code_to_key.len() <= 64` (empty for wider universes): bit `code` is set
    /// iff `code_to_key[code] == Some((factor_idx, _))`.
    pub factor_masks_1w: Box<[(u16, u64)]>,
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
        let mut key_to_code = vec![u64::MAX; fg.total_keys];
        let mut counts = vec![0usize; fg.factors.len()];
        for (code, v) in u.iter().enumerate() {
            let atom = if allow_int { SymAtom::from_any_value(v) } else { SymAtom::from_value(v) };
            if let Some(m) = atom {
                if let Some((g, k)) = fg.lookup(m) {
                    code_to_key[code] = Some((g as u16, k as u16));
                    key_to_code[fg.factors[g].offset + k] = code as u64;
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
        let direct_factor = if active_factors.len() == 1 {
            let g = active_factors[0] as usize;
            let f = &fg.factors[g];
            if u.len() == f.keys.len() && (0..f.keys.len()).all(|k| key_to_code[f.offset + k] == k as u64) {
                Some(g as u16)
            } else {
                None
            }
        } else {
            None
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
        Some(Some(Arc::new(AtomTable {
            code_to_key: code_to_key.into(),
            key_to_code: key_to_code.into(),
            active_factors: active_factors.into(),
            direct_factor,
            factor_masks_1w,
        })))
    }

    #[inline]
    pub fn map_code(&self, fg: &FactorGroupSpec, img: &[u16], code: u64) -> u64 {
        if let Some(g) = self.direct_factor {
            return img[fg.factors[g as usize].offset + code as usize] as u64;
        }
        match self.code_to_key[code as usize] {
            None => code,
            Some((g, k)) => {
                let off = fg.factors[g as usize].offset;
                self.key_to_code[off + img[off + k as usize] as usize]
            }
        }
    }
}

/// How a `Shape::Fcn` domain permutes under a [`FactorGroupSpec`].
#[derive(Clone, Debug)]
pub enum DomMap {
    /// Domain contains no moved atoms (slot `i` stays at slot `i`).
    Fixed(usize),
    /// Domain is identically factor `factor`'s sorted key list `K_g`.
    DirectFactor { factor: u16, len: usize },
    /// Domain is a closed set of atoms (multi-factor or mixed with fixed atoms).
    AtomDom(Arc<AtomTable>),
    /// Compound finite domain mapped via a [`RankPlan`].
    Ranked { slot_to_rank: Box<[u64]>, rank_to_slot: Box<[u32]>, plan: Box<RankPlan> },
    /// General compound domain (rare: non-bitset-sized shape) mapped via sorted binary search.
    ValueDom(Arc<[Value]>, ScalarsetLayout),
}

impl DomMap {
    #[inline]
    pub fn len(&self) -> usize {
        match self {
            DomMap::Fixed(n) | DomMap::DirectFactor { len: n, .. } => *n,
            DomMap::AtomDom(t) => t.code_to_key.len(),
            DomMap::Ranked { slot_to_rank, .. } => slot_to_rank.len(),
            DomMap::ValueDom(d, _) => d.len(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn is_identity(&self) -> bool {
        matches!(self, DomMap::Fixed(_))
    }

    #[inline]
    pub fn map_slot(&self, fg: &FactorGroupSpec, img: &[u16], slot: usize) -> usize {
        match self {
            DomMap::Fixed(_) => slot,
            DomMap::DirectFactor { factor, .. } => img[fg.factors[*factor as usize].offset + slot] as usize,
            DomMap::AtomDom(t) => t.map_code(fg, img, slot as u64) as usize,
            DomMap::Ranked { slot_to_rank, rank_to_slot, plan } => {
                let nr = plan.map_rank(fg, img, slot_to_rank[slot]);
                rank_to_slot[nr as usize] as usize
            }
            DomMap::ValueDom(dom, layout) => {
                let v = &dom[slot];
                let res = if layout.has_int_key() {
                    tlx_value::ops::permute_shared_with_layout(v, layout, &|m| fg.map_atom(m, img).cloned())
                } else {
                    tlx_value::ops::permute_shared(v, &|m| fg.map_atom(m, img).cloned())
                };
                match res {
                    Ok(Some(p)) => dom.iter().position(|d| d.exact_eq(&p)).expect("closed domain"),
                    _ => slot,
                }
            }
        }
    }

    pub fn for_each_moved_key(&self, fg: &FactorGroupSpec, f: &mut impl FnMut(usize, usize)) {
        match self {
            DomMap::Fixed(_) => {}
            DomMap::DirectFactor { factor, len } => {
                let g = *factor as usize;
                for k in 0..*len {
                    f(g, k);
                }
            }
            DomMap::AtomDom(t) => {
                for &g in t.active_factors.iter() {
                    let g = g as usize;
                    for k in 0..fg.factors[g].keys.len() {
                        f(g, k);
                    }
                }
            }
            DomMap::Ranked { slot_to_rank, plan, .. } => {
                for &r in slot_to_rank.iter() {
                    plan.for_each_moved_key(fg, r, f);
                }
            }
            DomMap::ValueDom(dom, layout) => {
                for v in dom.iter() {
                    for_each_moved_in_value_with_layout(v, layout, fg, f);
                }
            }
        }
    }

    fn compile_with_layout(dom: &[Value], fg: &FactorGroupSpec, layout: &ScalarsetLayout) -> Option<DomMap> {
        if dom.is_empty() || !dom.iter().any(|d| value_has_moved_with_layout(d, layout, fg)) {
            return Some(DomMap::Fixed(dom.len()));
        }
        if dom.iter().all(|d| matches!(d, Value::ModelValue(_) | Value::Str(_))) {
            let table = AtomTable::compile(dom, fg)?.expect("moved atoms present");
            if let Some(factor) = table.direct_factor {
                return Some(DomMap::DirectFactor { factor, len: dom.len() });
            }
            return Some(DomMap::AtomDom(table));
        }
        if layout.is_int_key() && dom.iter().all(|d| matches!(d, Value::Int(_))) {
            let table = AtomTable::compile_inner(dom, fg, true)?.expect("moved atoms present");
            if let Some(factor) = table.direct_factor {
                return Some(DomMap::DirectFactor { factor, len: dom.len() });
            }
            return Some(DomMap::AtomDom(table));
        }
        // Compound domain keys: closed under prod_g Sym(K_g) iff closed under
        // every adjacent transposition generator (k, k+1) of each factor.
        let mut gen_img = fg.identity_img();
        for factor in fg.factors.iter() {
            let off = factor.offset;
            for k in 0..factor.keys.len() - 1 {
                gen_img[off + k] = (k + 1) as u16;
                gen_img[off + k + 1] = k as u16;
                for d in dom {
                    let pk = if layout.has_int_key() {
                        tlx_value::ops::permute_shared_with_layout(d, layout, &|m| fg.map_atom(m, &gen_img).cloned()).ok()?
                    } else {
                        tlx_value::ops::permute_shared(d, &|m| fg.map_atom(m, &gen_img).cloned()).ok()?
                    };
                    if let Some(pk) = pk {
                        if !dom.iter().any(|x| x.exact_eq(&pk)) {
                            return None;
                        }
                    }
                }
                gen_img[off + k] = k as u16;
                gen_img[off + k + 1] = (k + 1) as u16;
            }
        }
        // Try building an O(1) RankPlan over the domain's joined finite shape.
        let mut joined = Shape::Never;
        for d in dom {
            joined = joined.join(&Shape::of(d));
        }
        if let Some(card) = bitset_universe(&joined) {
            if let Some(plan) = RankPlan::compile_with_layout(&joined, fg, layout) {
                let mut slot_to_rank = Vec::with_capacity(dom.len());
                let mut rank_to_slot = vec![u32::MAX; card as usize];
                let mut ok = true;
                for (i, d) in dom.iter().enumerate() {
                    if let Ok(r) = rank(&joined, d) {
                        if (r as usize) < rank_to_slot.len() && rank_to_slot[r as usize] == u32::MAX {
                            slot_to_rank.push(r);
                            rank_to_slot[r as usize] = i as u32;
                            continue;
                        }
                    }
                    ok = false;
                    break;
                }
                if ok {
                    return Some(DomMap::Ranked {
                        slot_to_rank: slot_to_rank.into(),
                        rank_to_slot: rank_to_slot.into(),
                        plan: Box::new(plan),
                    });
                }
            }
        }
        Some(DomMap::ValueDom(dom.into(), layout.clone()))
    }
}

/// Pure integer permutation of ranks in a finite bitset-sized universe
/// (`<= MAX_BITSET_UNIVERSE`) under a [`FactorGroupSpec`].
#[derive(Clone, Debug)]
pub enum RankPlan {
    Identity,
    Atom(Arc<AtomTable>),
    Product { cards: Box<[u64]>, plans: Box<[RankPlan]> },
    Fcn { dom: DomMap, range_card: u64, range: Box<RankPlan> },
    Map { universe: usize, key: Box<RankPlan>, range_card: u64, range: Box<RankPlan> },
    Seq { elem_card: u64, elem: Box<RankPlan>, shorter: Box<[u64]> },
    SetMask { elem: Box<RankPlan> },
    SetComb { n: u64, by_size: Box<[u64]>, elem: Box<RankPlan> },
    Union { base: Box<[u64]>, arms: Box<[RankPlan]> },
}

impl RankPlan {
    /// Compile a factorized rank permutation plan for finite shape `shape`.
    /// Returns `None` if `shape` has no finite universe or is not closed under `fg`.
    pub fn compile(shape: &Shape, fg: &FactorGroupSpec) -> Option<RankPlan> {
        Self::compile_with_layout(shape, fg, &ScalarsetLayout::Plain)
    }

    /// Like [`Self::compile`], using `layout` to permute `Shape::Int` positions
    /// marked as `ScalarsetLayout::IntKey`.
    pub fn compile_with_layout(shape: &Shape, fg: &FactorGroupSpec, layout: &ScalarsetLayout) -> Option<RankPlan> {
        let _card = shape.cardinality()?;
        Some(match shape {
            Shape::Never | Shape::Bool => RankPlan::Identity,
            Shape::Int { lo, hi } => {
                if !layout.is_int_key() {
                    RankPlan::Identity
                } else {
                    match AtomTable::compile_int_range(*lo, *hi, fg)? {
                        None => RankPlan::Identity,
                        Some(t) => RankPlan::Atom(t),
                    }
                }
            }
            Shape::Atom(u) => match AtomTable::compile(u, fg)? {
                None => RankPlan::Identity,
                Some(t) => RankPlan::Atom(t),
            },
            Shape::Record(fs) => {
                let field_syms: Vec<tlx_value::Sym> = fs.iter().map(|(k, _)| *k).collect();
                let plans: Vec<RankPlan> = fs
                    .iter()
                    .map(|(k, f)| RankPlan::compile_with_layout(f, fg, layout.record_field_by_syms(*k, &field_syms)))
                    .collect::<Option<_>>()?;
                let cards: Vec<u64> = fs.iter().map(|(_, f)| f.cardinality().unwrap()).collect();
                compact_rank_product(cards, plans)
            }
            Shape::Tuple(es) => {
                if let Some(rng_l) = layout.tuple_int_key_range() {
                    if es.is_empty() {
                        RankPlan::Identity
                    } else {
                        if !es.windows(2).all(|w| w[0] == w[1]) {
                            return None;
                        }
                        let dom: Vec<Value> = (1..=es.len()).map(|i| Value::Int(i as i64)).collect();
                        let dm = DomMap::compile_with_layout(&dom, fg, &ScalarsetLayout::IntKey)?;
                        let rp = RankPlan::compile_with_layout(&es[0], fg, rng_l)?;
                        if dm.is_identity() && rp.is_identity() {
                            RankPlan::Identity
                        } else {
                            RankPlan::Fcn { dom: dm, range_card: es[0].cardinality()?, range: Box::new(rp) }
                        }
                    }
                } else {
                    let plans: Vec<RankPlan> = es
                        .iter()
                        .enumerate()
                        .map(|(i, e)| RankPlan::compile_with_layout(e, fg, layout.tuple_elem(i, es.len())))
                        .collect::<Option<_>>()?;
                    let cards: Vec<u64> = es.iter().map(|e| e.cardinality().unwrap()).collect();
                    compact_rank_product(cards, plans)
                }
            }
            Shape::Fcn { dom, range, witness, key_variants } => {
                if *witness == FcnWitness::Dynamic || !key_variants.is_empty() {
                    return None;
                }
                let (dom_l, rng_l) = layout.fcn_parts();
                let dm = DomMap::compile_with_layout(dom, fg, dom_l)?;
                let rp = RankPlan::compile_with_layout(range, fg, rng_l)?;
                if dm.is_identity() && rp.is_identity() {
                    RankPlan::Identity
                } else {
                    RankPlan::Fcn { dom: dm, range_card: range.cardinality()?, range: Box::new(rp) }
                }
            }
            Shape::Map { key, range, max_card, witness } => {
                if *witness == FcnWitness::Dynamic || dense_map_dims(key, range, *witness).is_none() {
                    return None;
                }
                let (dom_l, rng_l) = layout.fcn_parts();
                let universe = bitset_universe(key)? as usize;
                if *max_card < universe {
                    return None;
                }
                let kp = RankPlan::compile_with_layout(key, fg, dom_l)?;
                let rp = RankPlan::compile_with_layout(range, fg, rng_l)?;
                if kp.is_identity() && rp.is_identity() {
                    RankPlan::Identity
                } else {
                    RankPlan::Map { universe, key: Box::new(kp), range_card: range.cardinality()?, range: Box::new(rp) }
                }
            }
            Shape::Seq { elem, max_len } => {
                if layout.tuple_int_key_range().is_some() {
                    return None;
                }
                let ep = RankPlan::compile_with_layout(elem, fg, layout.seq_elem())?;
                if ep.is_identity() || *max_len == 0 {
                    RankPlan::Identity
                } else {
                    let c = elem.cardinality()?;
                    let mut acc = 0u64;
                    let shorter: Box<[u64]> = (0..=*max_len)
                        .map(|l| {
                            let r = acc;
                            if l < *max_len {
                                acc = acc.wrapping_add(c.wrapping_pow(l as u32));
                            }
                            r
                        })
                        .collect();
                    RankPlan::Seq { elem_card: c, elem: Box::new(ep), shorter }
                }
            }
            Shape::Set { elem, max_card, witness } => {
                if *witness == SetWitness::Dynamic {
                    return None;
                }
                let ep = RankPlan::compile_with_layout(elem, fg, layout.set_elem())?;
                if ep.is_identity() || *max_card == 0 {
                    RankPlan::Identity
                } else if *witness != SetWitness::Enumerated {
                    return None;
                } else {
                    let n = elem.cardinality()?;
                    if *max_card as u64 >= n {
                        RankPlan::SetMask { elem: Box::new(ep) }
                    } else {
                        let by_size: Box<[u64]> = (0..=*max_card as u64)
                            .scan(0u64, |acc, k| {
                                let r = *acc;
                                *acc = acc.wrapping_add(binom(n, k).unwrap_or(0));
                                Some(r)
                            })
                            .collect();
                        RankPlan::SetComb { n, by_size, elem: Box::new(ep) }
                    }
                }
            }
            Shape::Union(arms) => {
                let plans: Vec<RankPlan> = arms.iter().map(|a| RankPlan::compile_with_layout(a, fg, layout)).collect::<Option<_>>()?;
                if plans.iter().all(RankPlan::is_identity) {
                    RankPlan::Identity
                } else {
                    let mut acc = 0u64;
                    let base: Box<[u64]> = arms
                        .iter()
                        .map(|a| {
                            let r = acc;
                            acc += a.cardinality().unwrap();
                            r
                        })
                        .collect();
                    RankPlan::Union { base, arms: plans.into() }
                }
            }
            Shape::Dyn | Shape::Ref(_) => return None,
        })
    }

    #[inline]
    pub fn is_identity(&self) -> bool {
        matches!(self, RankPlan::Identity)
    }

    #[inline]
    pub fn atom_table(&self) -> Option<&Arc<AtomTable>> {
        match self {
            RankPlan::Atom(t) => Some(t),
            _ => None,
        }
    }

    /// Map rank `r` under `img` in pure integer arithmetic.
    pub fn map_rank(&self, fg: &FactorGroupSpec, img: &[u16], mut r: u64) -> u64 {
        const INLINE_RANK_SLOTS: usize = 64;
        match self {
            RankPlan::Identity => r,
            RankPlan::Atom(t) => t.map_code(fg, img, r),
            RankPlan::Product { cards, plans } => {
                let n = cards.len();
                let mut inline = [0u64; INLINE_RANK_SLOTS];
                let mut heap = if n > INLINE_RANK_SLOTS { vec![0u64; n] } else { Vec::new() };
                let digits: &mut [u64] = if n <= INLINE_RANK_SLOTS { &mut inline[..n] } else { &mut heap };
                for i in (0..n).rev() {
                    let c = cards[i];
                    digits[i] = r % c;
                    r /= c;
                }
                let mut out = 0u64;
                for i in 0..n {
                    out = out * cards[i] + plans[i].map_rank(fg, img, digits[i]);
                }
                out
            }
            RankPlan::Fcn { dom, range_card, range } => {
                let n = dom.len();
                let c = *range_card;
                if c <= 1 {
                    return 0;
                }
                let mut inline = [0u64; INLINE_RANK_SLOTS];
                let mut heap = if n > INLINE_RANK_SLOTS { vec![0u64; n] } else { Vec::new() };
                let dst: &mut [u64] = if n <= INLINE_RANK_SLOTS { &mut inline[..n] } else { &mut heap };
                for i in (0..n).rev() {
                    let v = r % c;
                    r /= c;
                    let t = dom.map_slot(fg, img, i);
                    dst[t] = range.map_rank(fg, img, v);
                }
                dst.iter().fold(0u64, |acc, &d| acc * c + d)
            }
            RankPlan::Map { universe, key, range_card, range } => {
                let n = *universe;
                let c = *range_card + 1;
                let mut inline = [0u64; INLINE_RANK_SLOTS];
                let mut heap = if n > INLINE_RANK_SLOTS { vec![0u64; n] } else { Vec::new() };
                let dst: &mut [u64] = if n <= INLINE_RANK_SLOTS { &mut inline[..n] } else { &mut heap };
                for i in (0..n).rev() {
                    let d = r % c;
                    r /= c;
                    if d != 0 {
                        let nk = key.map_rank(fg, img, i as u64) as usize;
                        dst[nk] = 1 + range.map_rank(fg, img, d - 1);
                    }
                }
                dst.iter().fold(0u64, |acc, &d| acc * c + d)
            }
            RankPlan::Seq { elem_card, elem, shorter } => {
                let len = shorter.partition_point(|&b| b <= r) - 1;
                let c = *elem_card;
                if len == 0 || c <= 1 {
                    return shorter[len];
                }
                let mut rem = r - shorter[len];
                let mut inline = [0u64; INLINE_RANK_SLOTS];
                let mut heap = if len > INLINE_RANK_SLOTS { vec![0u64; len] } else { Vec::new() };
                let digits: &mut [u64] = if len <= INLINE_RANK_SLOTS { &mut inline[..len] } else { &mut heap };
                for i in (0..len).rev() {
                    digits[i] = rem % c;
                    rem /= c;
                }
                let mut m = 0u64;
                for &d in digits.iter() {
                    m = m * c + elem.map_rank(fg, img, d);
                }
                shorter[len] + m
            }
            RankPlan::SetMask { elem } => {
                let mut out = 0u64;
                while r != 0 {
                    let b = r.trailing_zeros() as u64;
                    r &= r - 1;
                    out |= 1u64 << elem.map_rank(fg, img, b);
                }
                out
            }
            RankPlan::SetComb { n, by_size, elem } => {
                let k = by_size.partition_point(|&b| b <= r) - 1;
                if k == 0 {
                    return by_size[0];
                }
                let mut rem = r - by_size[k];
                let mut inline = [0u64; INLINE_RANK_SLOTS];
                let mut heap = if k > INLINE_RANK_SLOTS { vec![0u64; k] } else { Vec::new() };
                let ranks: &mut [u64] = if k <= INLINE_RANK_SLOTS { &mut inline[..k] } else { &mut heap };
                for (idx, slot) in ranks.iter_mut().enumerate() {
                    let i = (k - idx) as u64;
                    let (mut lo, mut hi) = (i - 1, *n - 1);
                    while lo < hi {
                        let mid = lo + (hi - lo).div_ceil(2);
                        if binom(mid, i).unwrap_or(u64::MAX) <= rem {
                            lo = mid;
                        } else {
                            hi = mid - 1;
                        }
                    }
                    rem -= binom(lo, i).unwrap();
                    *slot = elem.map_rank(fg, img, lo);
                }
                ranks.sort_unstable();
                let mut out = by_size[k];
                for (i, &c) in ranks.iter().enumerate() {
                    out += binom(c, i as u64 + 1).unwrap();
                }
                out
            }
            RankPlan::Union { base, arms } => {
                let i = base.partition_point(|&b| b <= r) - 1;
                base[i] + arms[i].map_rank(fg, img, r - base[i])
            }
        }
    }

    /// Visit every moved `(factor_idx, key_idx)` occurring in the value of rank `r`.
    pub fn for_each_moved_key(&self, fg: &FactorGroupSpec, mut r: u64, f: &mut impl FnMut(usize, usize)) {
        match self {
            RankPlan::Identity => {}
            RankPlan::Atom(t) => {
                if let Some((g, k)) = t.code_to_key[r as usize] {
                    f(g as usize, k as usize);
                }
            }
            RankPlan::Product { cards, plans } => {
                for i in (0..cards.len()).rev() {
                    let c = cards[i];
                    let d = r % c;
                    r /= c;
                    plans[i].for_each_moved_key(fg, d, f);
                }
            }
            RankPlan::Fcn { dom, range_card, range } => {
                let n = dom.len();
                let c = *range_card;
                for _ in 0..n {
                    let d = r % c;
                    r /= c;
                    range.for_each_moved_key(fg, d, f);
                }
                dom.for_each_moved_key(fg, f);
            }
            RankPlan::Map { universe, key, range_card, range } => {
                let c = *range_card + 1;
                for i in (0..*universe).rev() {
                    let d = r % c;
                    r /= c;
                    if d != 0 {
                        key.for_each_moved_key(fg, i as u64, f);
                        range.for_each_moved_key(fg, d - 1, f);
                    }
                }
            }
            RankPlan::Seq { elem_card, elem, shorter } => {
                let len = shorter.partition_point(|&b| b <= r) - 1;
                let mut rem = r - shorter[len];
                let c = *elem_card;
                for _ in 0..len {
                    let d = rem % c;
                    rem /= c;
                    elem.for_each_moved_key(fg, d, f);
                }
            }
            RankPlan::SetMask { elem } => {
                while r != 0 {
                    let b = r.trailing_zeros() as u64;
                    r &= r - 1;
                    elem.for_each_moved_key(fg, b, f);
                }
            }
            RankPlan::SetComb { n, by_size, elem } => {
                let k = by_size.partition_point(|&b| b <= r) - 1;
                let mut rem = r - by_size[k];
                for i in (1..=k as u64).rev() {
                    let (mut lo, mut hi) = (i - 1, *n - 1);
                    while lo < hi {
                        let mid = lo + (hi - lo).div_ceil(2);
                        if binom(mid, i).unwrap_or(u64::MAX) <= rem {
                            lo = mid;
                        } else {
                            hi = mid - 1;
                        }
                    }
                    rem -= binom(lo, i).unwrap();
                    elem.for_each_moved_key(fg, lo, f);
                }
            }
            RankPlan::Union { base, arms } => {
                let i = base.partition_point(|&b| b <= r) - 1;
                arms[i].for_each_moved_key(fg, r - base[i], f);
            }
        }
    }
}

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
        unsafe { self.apply_impl::<false, false>(fg, img, src, dst) }
    }

    /// Apply permutation `img` to trusted encoded words `src` into `dst`.
    ///
    /// # Safety
    /// `src` must be a valid encoding of this plan's shape; active Dyn handles
    /// must satisfy `dynval::lookup_unchecked`'s publication contract.
    pub unsafe fn apply_unchecked(&self, fg: &FactorGroupSpec, img: &[u16], src: &[u64], dst: &mut [u64]) {
        // SAFETY: caller upholds valid encoding and handle publication contract.
        unsafe { self.apply_impl::<true, false>(fg, img, src, dst) }
    }

    /// Apply permutation `img` to trusted encoded words `src` into `dst` in
    /// orbit-canonical form: `Ref` slots write semantic digests directly without
    /// mutating the value store, and trailing dynamic witness words are zeroed.
    ///
    /// # Safety
    /// Same contract as [`Self::apply_unchecked`].
    pub unsafe fn apply_orbit_unchecked(&self, fg: &FactorGroupSpec, img: &[u16], src: &[u64], dst: &mut [u64]) {
        // SAFETY: caller upholds valid encoding and handle publication contract.
        unsafe { self.apply_impl::<true, true>(fg, img, src, dst) }
    }

    unsafe fn apply_impl<const TRUSTED: bool, const ORBIT_CANON: bool>(
        &self,
        fg: &FactorGroupSpec,
        img: &[u16],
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
                        elem.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, &src[o..o + ew], &mut dst[o..o + ew]);
                    }
                    dst[1 + n * ew..*words].fill(0);
                    sort_elems(&mut dst[1..1 + n * ew], ew);
                }
                FactorPlan::Seq { elem, elem_words, words } => {
                    let (n, ew) = (src[0] as usize, *elem_words);
                    dst[0] = src[0];
                    for i in 0..n {
                        let o = 1 + i * ew;
                        elem.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, &src[o..o + ew], &mut dst[o..o + ew]);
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
                                fields[*field_idx].1.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, &src[*offset..], &mut dst[*offset..]);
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
                            for i in 0..len {
                                let t = dom.map_slot(fg, img, i);
                                range.apply_impl::<TRUSTED, ORBIT_CANON>(
                                    fg,
                                    img,
                                    &src[i * rw..(i + 1) * rw],
                                    &mut dst[t * rw..(t + 1) * rw],
                                );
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
                        key.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, &src[ko..ko + kw], &mut dst[ko..ko + kw]);
                        if rw > 0 {
                            range.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, &src[vo..vo + rw], &mut dst[vo..vo + rw]);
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
                    dst[..*words].fill(0);
                    dst[0] = src[0];
                    arms[src[0] as usize].apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, &src[1..*words], &mut dst[1..*words]);
                }
                FactorPlan::Dyn(layout) => {
                    let v = if TRUSTED { dynval::lookup_unchecked(src[0]) } else { dynval::lookup(src[0]) };
                    let permuted = if layout.has_int_key() {
                        tlx_value::ops::permute_shared_with_layout(&v, layout, &|m| fg.map_atom(m, img).cloned())
                    } else {
                        tlx_value::ops::permute_shared(&v, &|m| fg.map_atom(m, img).cloned())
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
                    let permuted = if layout.has_int_key() {
                        tlx_value::ops::permute_shared_with_layout(&v, layout, &|m| fg.map_atom(m, img).cloned())
                    } else {
                        tlx_value::ops::permute_shared(&v, &|m| fg.map_atom(m, img).cloned())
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
            unsafe { plan.apply_impl::<TRUSTED, ORBIT_CANON>(fg, img, &[raw], &mut tmp) };
            tmp[0]
        }
    }
}

/// Merge adjacent `Identity` factors in a `RankPlan::Product` so mixed-radix
/// decomposition does the minimum number of divisions per rank.
fn compact_rank_product(cards: Vec<u64>, plans: Vec<RankPlan>) -> RankPlan {
    if plans.iter().all(RankPlan::is_identity) {
        return RankPlan::Identity;
    }
    let mut out_cards: Vec<u64> = Vec::with_capacity(cards.len());
    let mut out_plans: Vec<RankPlan> = Vec::with_capacity(plans.len());
    for (c, p) in cards.into_iter().zip(plans) {
        if c == 1 && p.is_identity() {
            continue;
        }
        if p.is_identity() && out_plans.last().is_some_and(RankPlan::is_identity) {
            if let Some(prod) = out_cards.last().and_then(|prev| prev.checked_mul(c)) {
                *out_cards.last_mut().unwrap() = prod;
                continue;
            }
        }
        out_cards.push(c);
        out_plans.push(p);
    }
    if out_plans.iter().all(RankPlan::is_identity) {
        return RankPlan::Identity;
    }
    RankPlan::Product { cards: out_cards.into(), plans: out_plans.into() }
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
                    units.push(ProductUnit::Packed { word: *word, fixed_mask, fields: moved.into() });
                }
            }
        }
    }
    let fields: Box<[(FieldLoc, FactorPlan)]> = fl.locs.iter().copied().zip(plans).collect();
    Some(FactorPlan::Product { fields, units: units.into(), words: n })
}

fn value_has_moved_with_layout(v: &Value, layout: &ScalarsetLayout, fg: &FactorGroupSpec) -> bool {
    use std::ops::ControlFlow;
    layout
        .visit_sym_atoms(v, &mut |atom| match atom {
            Some(a) if fg.lookup(a).is_none() => ControlFlow::Continue(()),
            _ => ControlFlow::Break(()),
        })
        .is_break()
}

fn for_each_moved_in_value_with_layout(v: &Value, layout: &ScalarsetLayout, fg: &FactorGroupSpec, f: &mut impl FnMut(usize, usize)) {
    use std::ops::ControlFlow;
    let _ = layout.visit_sym_atoms(v, &mut |atom| match atom {
        Some(a) => {
            if let Some((g, k)) = fg.lookup(a) {
                f(g, k);
            }
            ControlFlow::Continue(())
        }
        None => {
            for (g, factor) in fg.factors.iter().enumerate() {
                for k in 0..factor.keys.len() {
                    f(g, k);
                }
            }
            ControlFlow::Break(())
        }
    });
}

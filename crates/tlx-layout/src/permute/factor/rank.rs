//! Domain-slot ([`DomMap`]) and finite-universe rank ([`RankPlan`])
//! permutation plans for factorized symmetric-group products.

use std::sync::Arc;

use tlx_value::{FactorGroupSpec, ScalarsetLayout, Value};

use super::AtomTable;
use crate::layout::{bitset_universe, dense_map_dims, rank};
use crate::shape::{binom, FcnWitness, SetWitness};
use crate::Shape;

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

    pub(super) fn compile_with_layout(dom: &[Value], fg: &FactorGroupSpec, layout: &ScalarsetLayout) -> Option<DomMap> {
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

pub(super) fn value_has_moved_with_layout(v: &Value, layout: &ScalarsetLayout, fg: &FactorGroupSpec) -> bool {
    use std::ops::ControlFlow;
    layout
        .visit_sym_atoms(v, &mut |atom| match atom {
            Some(a) if fg.lookup(a).is_none() => ControlFlow::Continue(()),
            _ => ControlFlow::Break(()),
        })
        .is_break()
}

pub fn for_each_moved_in_value_with_layout(v: &Value, layout: &ScalarsetLayout, fg: &FactorGroupSpec, f: &mut impl FnMut(usize, usize)) {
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

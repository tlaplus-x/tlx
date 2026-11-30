//! Allocation-free TLC comparison, moved-atom scanning, and orbit-comparison
//! safety checks directly on pinned `Store` handles for `SYMMETRY` and
//! `SymView`.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashMap;

use tlx_base::hash::fmix64;
use tlx_value::{Sym, SymAtom, Value};

use super::ops::RefOpError;
use super::order::{cmp_tlc_mapped_pin, eq_tlc_pin};
use super::{int_handle, is_immediate, tag, Body, StorePin, TAG_BOOL, TAG_INT, TAG_MODEL_VALUE, TAG_STR};
use crate::permute::FactorGroupSpec;

type R<T> = Result<T, RefOpError>;

/// Atom permutation mapping a moved `SymAtom` to its image (`None` when fixed).
pub trait AtomMap {
    /// Compile-time constant: `true` iff every value of this type is
    /// unconditionally the identity map (lets monomorphized comparators drop
    /// permutation and re-sorting paths completely).
    const ALWAYS_IDENTITY: bool = false;

    fn is_identity(&self) -> bool;
    fn map_sym(&self, atom: SymAtom) -> Option<SymAtom>;
    fn eq_map(&self, other: &Self) -> bool;
}

/// Identity atom map (leaves every atom unchanged).
#[derive(Clone, Copy)]
pub struct IdentityAtomMap;

impl AtomMap for IdentityAtomMap {
    const ALWAYS_IDENTITY: bool = true;

    #[inline]
    fn is_identity(&self) -> bool {
        true
    }

    #[inline]
    fn map_sym(&self, _atom: SymAtom) -> Option<SymAtom> {
        None
    }

    #[inline]
    fn eq_map(&self, _other: &Self) -> bool {
        true
    }
}

/// Factorized symmetry permutation backed by a [`FactorGroupSpec`] and flat
/// target-index slice `img` (or identity when `img` is `None`).
#[derive(Clone, Copy)]
pub struct FactorAtomMap<'a> {
    fg: &'a FactorGroupSpec,
    img: Option<&'a [u16]>,
}

impl<'a> FactorAtomMap<'a> {
    #[inline]
    pub fn identity(fg: &'a FactorGroupSpec) -> Self {
        Self { fg, img: None }
    }

    #[inline]
    pub fn new(fg: &'a FactorGroupSpec, img: &'a [u16]) -> Self {
        Self { fg, img: Some(img) }
    }
}

impl AtomMap for FactorAtomMap<'_> {
    #[inline]
    fn is_identity(&self) -> bool {
        self.img.is_none()
    }

    #[inline]
    fn map_sym(&self, atom: SymAtom) -> Option<SymAtom> {
        self.fg.map_sym(atom, self.img?)
    }

    #[inline]
    fn eq_map(&self, other: &Self) -> bool {
        match (self.img, other.img) {
            (None, None) => true,
            (Some(a), Some(b)) => a == b,
            (Some(img), None) | (None, Some(img)) => self.fg.factors.iter().all(|f| {
                let off = f.offset;
                (0..f.keys.len()).all(|k| img[off + k] as usize == k)
            }),
        }
    }
}

/// Explicit subgroup atom map (`None` represents identity; `Some(entries)`
/// maps moved `SymAtom`s to their `SymAtom` images).
#[derive(Clone)]
pub struct ExplicitAtomMap {
    map: Option<HashMap<SymAtom, SymAtom>>,
    id: u64,
}

impl ExplicitAtomMap {
    /// Identity map.
    pub fn identity() -> Self {
        Self { map: None, id: 0 }
    }

    /// Build from an explicit symmetry map (`None` if any moved atom is a
    /// sort-separated `Int` scalarset or maps to a non-`Model`/`Str` `Value`).
    pub fn try_from_perm(perm: &HashMap<SymAtom, Value>, id: u64) -> Option<Self> {
        let mut map = HashMap::with_capacity(perm.len());
        for (&k, v) in perm {
            if matches!(k, SymAtom::Int(_)) {
                return None;
            }
            let img = SymAtom::from_value(v)?;
            if img != k {
                map.insert(k, img);
            }
        }
        if map.is_empty() {
            Some(Self::identity())
        } else {
            Some(Self { map: Some(map), id })
        }
    }
}

impl AtomMap for ExplicitAtomMap {
    #[inline]
    fn is_identity(&self) -> bool {
        self.map.is_none()
    }

    #[inline]
    fn map_sym(&self, atom: SymAtom) -> Option<SymAtom> {
        self.map.as_ref()?.get(&atom).copied()
    }

    #[inline]
    fn eq_map(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

// ---------------------------------------------------------------------------
// Moved-atom inspection & orbit-comparison safety on pinned handles
// ---------------------------------------------------------------------------

/// Cached per-handle orbit facts for a `(store, gc_gen, group_id)` triple.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HandleOrbitFacts {
    pub orbit_cmp_safe: bool,
    pub has_moved: bool,
}

const ORBIT_CACHE_SLOTS: usize = 1024;

#[derive(Clone, Copy, Default)]
struct OrbitCacheEntry {
    store_uid: u64,
    gc_gen: u64,
    group_id: u64,
    handle: u64,
    bits: u8,
}

thread_local! {
    static ORBIT_CACHE: RefCell<[OrbitCacheEntry; ORBIT_CACHE_SLOTS]> =
        const { RefCell::new([OrbitCacheEntry { store_uid: 0, gc_gen: 0, group_id: 0, handle: 0, bits: 0 }; ORBIT_CACHE_SLOTS]) };
}

/// Cached `(orbit_cmp_safe, has_moved)` for handle `h` under `group_id`
/// (`group_id != 0`), keyed by `(store_uid, gc_gen, group_id, h)`.
#[inline]
pub fn handle_orbit_facts_pin(s: &StorePin<'_>, group_id: u64, h: u64, is_moved: &impl Fn(SymAtom) -> bool) -> HandleOrbitFacts {
    debug_assert_ne!(group_id, 0);
    if is_immediate(h) {
        let has_moved = match tag(h) {
            TAG_MODEL_VALUE => super::symbol(h).is_some_and(|sym| is_moved(SymAtom::Model(sym))),
            TAG_STR => super::symbol(h).is_some_and(|sym| is_moved(SymAtom::Str(sym))),
            _ => false,
        };
        return HandleOrbitFacts { orbit_cmp_safe: s.is_valid(h), has_moved };
    }
    let uid = s.store.uid;
    let gen = s.gc_gen;
    let slot = (fmix64(h ^ group_id.rotate_left(19) ^ uid.rotate_left(37)) as usize) & (ORBIT_CACHE_SLOTS - 1);
    let hit = ORBIT_CACHE.with(|c| {
        let e = c.borrow()[slot];
        (e.group_id == group_id && e.store_uid == uid && e.gc_gen == gen && e.handle == h).then_some(e.bits)
    });
    if let Some(bits) = hit {
        return HandleOrbitFacts { orbit_cmp_safe: bits & 1 != 0, has_moved: bits & 2 != 0 };
    }
    let has_moved = has_moved_atom_pin(s, h, is_moved);
    let orbit_cmp_safe = if has_moved { is_orbit_cmp_safe_pin(s, h, is_moved) } else { s.is_valid(h) && self_cmp_inert_pin(s, h) };
    let bits = u8::from(orbit_cmp_safe) | (u8::from(has_moved) << 1);
    ORBIT_CACHE.with(|c| {
        c.borrow_mut()[slot] = OrbitCacheEntry { store_uid: uid, gc_gen: gen, group_id, handle: h, bits };
    });
    HandleOrbitFacts { orbit_cmp_safe, has_moved }
}

/// Visit every `SymAtom` (model value or string) occurring inside handle `h`
/// without thawing into heap `Value`s.
pub fn for_each_moved_atom_pin(s: &StorePin<'_>, h: u64, f: &mut impl FnMut(SymAtom)) {
    if is_immediate(h) {
        match tag(h) {
            TAG_MODEL_VALUE => {
                if let Some(sym) = super::symbol(h) {
                    f(SymAtom::Model(sym));
                }
            }
            TAG_STR => {
                if let Some(sym) = super::symbol(h) {
                    f(SymAtom::Str(sym));
                }
            }
            _ => {}
        }
        return;
    }
    let Some(node) = s.node(h) else { return };
    match &node.body {
        Body::Int(_) | Body::Interval(..) => {}
        Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => {
            for &e in es.iter() {
                for_each_moved_atom_pin(s, e, f);
            }
        }
        Body::Record(fs) => {
            for &(_, e) in fs.iter() {
                for_each_moved_atom_pin(s, e, f);
            }
        }
    }
}

/// Whether handle `h` contains any atom for which `is_moved` returns `true`,
/// inspected directly on `StorePin` without thawing.
pub fn has_moved_atom_pin(s: &StorePin<'_>, h: u64, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    if is_immediate(h) {
        return match tag(h) {
            TAG_MODEL_VALUE => super::symbol(h).is_some_and(|sym| is_moved(SymAtom::Model(sym))),
            TAG_STR => super::symbol(h).is_some_and(|sym| is_moved(SymAtom::Str(sym))),
            _ => false,
        };
    }
    let Some(node) = s.node(h) else { return false };
    match &node.body {
        Body::Int(_) | Body::Interval(..) => false,
        Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => es.iter().any(|&e| has_moved_atom_pin(s, e, is_moved)),
        Body::Record(fs) => fs.iter().any(|&(_, e)| has_moved_atom_pin(s, e, is_moved)),
    }
}

fn self_cmp_inert_pin(s: &StorePin<'_>, h: u64) -> bool {
    if is_immediate(h) {
        return true;
    }
    let Some(node) = s.node(h) else { return false };
    match &node.body {
        Body::Int(_) => true,
        Body::Interval(lo, hi) => tlx_value::order::self_comparison_is_inert(&Value::Interval(*lo, *hi)),
        Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => es.iter().all(|&e| self_cmp_inert_pin(s, e)),
        Body::Record(fs) => fs.iter().all(|&(_, e)| self_cmp_inert_pin(s, e)),
    }
}

struct StoreOrbitView<'a, 's>(&'a StorePin<'s>);

impl<'a, 's> tlx_value::orbit_cmp::OrbitCmpView<'a> for StoreOrbitView<'a, 's> {
    type Item = u64;

    #[inline]
    fn kind(&self, h: u64) -> tlx_value::orbit_cmp::OrbitKind {
        use tlx_value::orbit_cmp::OrbitKind;
        if !self.0.is_valid(h) {
            return OrbitKind::Unsafe;
        }
        if is_immediate(h) {
            return OrbitKind::Scalar;
        }
        let Some(node) = self.0.node(h) else { return OrbitKind::Unsafe };
        match &node.body {
            Body::Int(_) => OrbitKind::Scalar,
            Body::Interval(lo, hi) => {
                if tlx_value::order::self_comparison_is_inert(&Value::Interval(*lo, *hi)) {
                    OrbitKind::Interval { non_empty: lo <= hi }
                } else {
                    OrbitKind::Unsafe
                }
            }
            Body::Set(es) => OrbitKind::Set(es.len()),
            Body::Tuple(es) => OrbitKind::Tuple(es.len()),
            Body::Record(fs) => OrbitKind::Record(fs.len()),
            Body::Fcn(kv, _) => OrbitKind::Fcn(kv.len() / 2),
        }
    }

    #[inline]
    fn cmp_kind(&self, h: u64) -> Option<Option<tlx_value::orbit_cmp::CmpKind>> {
        use tlx_value::orbit_cmp::CmpKind;
        if is_immediate(h) {
            return match tag(h) {
                TAG_BOOL => Some(Some(CmpKind::Bool)),
                TAG_INT => Some(Some(CmpKind::Int)),
                TAG_STR => Some(Some(CmpKind::Str)),
                TAG_MODEL_VALUE => {
                    let sym = super::symbol(h)?;
                    Some(sym.model_value_type().map(CmpKind::TypedMv))
                }
                _ => None,
            };
        }
        let node = self.0.node(h)?;
        Some(Some(match &node.body {
            Body::Int(_) => CmpKind::Int,
            Body::Interval(lo, hi) => {
                if !tlx_value::order::self_comparison_is_inert(&Value::Interval(*lo, *hi)) {
                    return None;
                }
                CmpKind::Set
            }
            Body::Set(_) => CmpKind::Set,
            Body::Tuple(_) => CmpKind::Tuple,
            Body::Record(_) => CmpKind::Record,
            Body::Fcn(..) => CmpKind::Fcn,
        }))
    }

    #[inline]
    fn int_rep(&self) -> u64 {
        int_handle(0).expect("0 fits immediate int")
    }

    #[inline]
    fn has_moved_atom(&self, h: u64, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
        has_moved_atom_pin(self.0, h, is_moved)
    }

    #[inline]
    fn self_cmp_inert(&self, h: u64) -> bool {
        self_cmp_inert_pin(self.0, h)
    }

    #[inline]
    fn eq_tlc(&self, a: u64, b: u64) -> bool {
        eq_tlc_pin(self.0, a, b).ok() == Some(true)
    }

    #[inline]
    fn set_elem(&self, set: u64, idx: usize) -> u64 {
        let Body::Set(es) = &self.0.get(set).body else { unreachable!("expected Set") };
        es[idx]
    }

    #[inline]
    fn tuple_elem(&self, tup: u64, idx: usize) -> u64 {
        let Body::Tuple(es) = &self.0.get(tup).body else { unreachable!("expected Tuple") };
        es[idx]
    }

    #[inline]
    fn record_field(&self, rec: u64, idx: usize) -> (Sym, u64) {
        let Body::Record(fs) = &self.0.get(rec).body else { unreachable!("expected Record") };
        fs[idx]
    }

    #[inline]
    fn fcn_entry(&self, fcn: u64, idx: usize) -> (u64, u64) {
        let Body::Fcn(kv, _) = &self.0.get(fcn).body else { unreachable!("expected Fcn") };
        let half = kv.len() / 2;
        (kv[idx], kv[half + idx])
    }
}

/// Whether `cmp_tlc(p(h), q(h))` is guaranteed to succeed (never raise an
/// incomparable-value error) for every pair of kind-preserving permutations
/// `p, q` moving atoms accepted by `is_moved`, checked directly on `StorePin`
/// without thawing.
pub fn is_orbit_cmp_safe_pin(s: &StorePin<'_>, h: u64, is_moved: &impl Fn(SymAtom) -> bool) -> bool {
    tlx_value::orbit_cmp::is_orbit_cmp_safe(&StoreOrbitView(s), h, is_moved)
}

// ---------------------------------------------------------------------------
// Allocation-free permuted TLC comparison on pinned Store handles
// ---------------------------------------------------------------------------

/// Compare `pa(a)` and `pb(b)` in exact TLC value order (`order::cmp_tlc`)
/// directly on pinned `Store` handles without freezing permuted images into
/// the store or thawing into heap `Value`s.
pub fn cmp_tlc_permuted_pin<M: AtomMap>(s: &StorePin<'_>, a: u64, pa: &M, b: u64, pb: &M) -> R<Ordering> {
    cmp_tlc_mapped_pin(s, a, pa, b, pb, pa.eq_map(pb))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Store;
    use tlx_value::{ops, order, Value};

    fn mv(s: &str) -> Value {
        Value::ModelValue(Sym::new(s))
    }

    #[test]
    fn permuted_store_cmp_matches_value_permute_and_cmp_tlc() {
        let store = Store::new(usize::MAX);
        let mut keys = [Sym::new("sp_a1"), Sym::new("sp_a2"), Sym::new("sp_a3")];
        keys.sort_unstable();
        let atoms: Vec<SymAtom> = keys.iter().copied().map(SymAtom::Model).collect();
        let fg = FactorGroupSpec::new(&[&atoms]);

        let a1 = Value::ModelValue(keys[0]);
        let a2 = Value::ModelValue(keys[1]);
        let a3 = Value::ModelValue(keys[2]);

        let r1 = Value::record(vec![
            (Sym::new("mdest"), a2.clone()),
            (Sym::new("msource"), a1.clone()),
            (Sym::new("mtype"), Value::str("RequestVoteRequest")),
        ]);
        let r2 = Value::record(vec![
            (Sym::new("mdest"), a3.clone()),
            (Sym::new("msource"), a2.clone()),
            (Sym::new("mtype"), Value::str("RequestVoteRequest")),
        ]);
        let r3 = Value::record(vec![(Sym::new("mterm"), Value::Int(1)), (Sym::new("mtype"), Value::str("AppendEntriesRequest"))]);

        let vals = vec![
            a1.clone(),
            a2.clone(),
            Value::Int(7),
            Value::set_from(vec![a1.clone(), a3.clone()]).unwrap(),
            Value::set_from(vec![r1.clone(), r2.clone()]).unwrap(),
            Value::tuple(vec![a2.clone(), a1.clone(), Value::Int(1)]),
            Value::fcn_rcd_from_pairs(vec![(r1.clone(), Value::Int(1)), (r3.clone(), Value::Int(2))]).unwrap(),
            Value::fcn_rcd_from_pairs(vec![(a1.clone(), Value::Int(10)), (a2.clone(), Value::Int(20)), (a3.clone(), Value::Int(30))])
                .unwrap(),
            Value::empty_fcn(),
            Value::tuple(vec![]),
        ];
        let handles: Vec<u64> = vals.iter().map(|v| store.freeze(v).unwrap()).collect();

        let perms: Vec<Vec<u16>> = vec![vec![0, 1, 2], vec![1, 0, 2], vec![2, 0, 1], vec![2, 1, 0]];
        let before_nodes = store.stats().nodes;
        let pin = store.pin();
        for (vi, v) in vals.iter().enumerate() {
            for pa in &perms {
                let fa = FactorAtomMap::new(&fg, pa);
                let va = ops::permute(v, &|m| fg.map_atom(m, pa).cloned()).unwrap();
                for pb in &perms {
                    let fb = FactorAtomMap::new(&fg, pb);
                    let vb = ops::permute(v, &|m| fg.map_atom(m, pb).cloned()).unwrap();
                    let got = cmp_tlc_permuted_pin(&pin, handles[vi], &fa, handles[vi], &fb).ok();
                    let want = order::cmp_tlc(&va, &vb).ok();
                    assert_eq!(got, want, "val={v}, pa={pa:?}, pb={pb:?}");
                }
            }
        }
        drop(pin);
        assert_eq!(store.stats().nodes, before_nodes, "cmp_tlc_permuted_pin must allocate 0 store nodes");
    }

    #[test]
    fn orbit_cmp_safe_pin_distinguishes_homogeneous_tagged_and_incomparable_values() {
        let store = Store::new(usize::MAX);
        let mut keys = [Sym::new("os_s1"), Sym::new("os_s2"), Sym::new("os_s3")];
        keys.sort_unstable();
        let atoms: Vec<SymAtom> = keys.iter().copied().map(SymAtom::Model).collect();
        let fg = FactorGroupSpec::new(&[&atoms]);
        let is_moved = |a: SymAtom| fg.lookup(a).is_some();

        let s1 = Value::ModelValue(keys[0]);
        let s2 = Value::ModelValue(keys[1]);
        let s3 = Value::ModelValue(keys[2]);

        // Safe: etcd-raft-style message bag with distinct record schemas & tagged log entries.
        let msg_a = Value::record(vec![
            (Sym::new("mdest"), s2.clone()),
            (Sym::new("msource"), s1.clone()),
            (Sym::new("mtype"), Value::str("RequestVoteRequest")),
        ]);
        let msg_b = Value::record(vec![
            (Sym::new("mdest"), s3.clone()),
            (Sym::new("mterm"), Value::Int(2)),
            (Sym::new("mtype"), Value::str("AppendEntriesRequest")),
        ]);
        let msg_bag = Value::fcn_rcd_from_pairs(vec![(msg_a, Value::Int(1)), (msg_b, Value::Int(2))]).unwrap();

        let log_cfg = Value::record(vec![
            (Sym::new("term"), Value::Int(1)),
            (Sym::new("type"), Value::str("ConfigEntry")),
            (Sym::new("value"), Value::record(vec![(Sym::new("newconf"), Value::set_from(vec![s1.clone(), s2.clone()]).unwrap())])),
        ]);
        let log_val = Value::record(vec![
            (Sym::new("term"), Value::Int(1)),
            (Sym::new("type"), Value::str("ValueEntry")),
            (Sym::new("value"), Value::Int(42)),
        ]);
        let log_fcn =
            Value::fcn_rcd_from_pairs(vec![(s1.clone(), Value::tuple(vec![log_cfg])), (s2.clone(), Value::tuple(vec![log_val]))]).unwrap();

        // Unsafe: incomparable payloads under moved keys (Bool vs Int).
        let bad_fcn = Value::fcn_rcd_from_pairs(vec![(s1.clone(), Value::Bool(true)), (s2.clone(), Value::Int(1))]).unwrap();
        // Unsafe: typed model value vs string in moved-key tuple domain.
        let bad_key = Value::fcn_rcd_from_pairs(vec![
            (Value::tuple(vec![s1.clone(), mv("t_A")]), Value::Bool(true)),
            (Value::tuple(vec![s2.clone(), Value::str("x")]), Value::Bool(true)),
        ])
        .unwrap();

        let h_bag = store.freeze(&msg_bag).unwrap();
        let h_log = store.freeze(&log_fcn).unwrap();
        let h_bad_fcn = store.freeze(&bad_fcn).unwrap();
        let h_bad_key = store.freeze(&bad_key).unwrap();

        let pin = store.pin();
        assert!(is_orbit_cmp_safe_pin(&pin, h_bag, &is_moved));
        assert!(is_orbit_cmp_safe_pin(&pin, h_log, &is_moved));
        assert!(!is_orbit_cmp_safe_pin(&pin, h_bad_fcn, &is_moved));
        assert!(!is_orbit_cmp_safe_pin(&pin, h_bad_key, &is_moved));

        let facts = handle_orbit_facts_pin(&pin, 1, h_bag, &is_moved);
        assert!(facts.orbit_cmp_safe && facts.has_moved);
        assert_eq!(handle_orbit_facts_pin(&pin, 1, h_bag, &is_moved), facts);
    }

    #[test]
    fn cmp_tlc_pin_and_permuted_pin_parity_across_all_atom_maps_and_alias_record() {
        let store = Store::new(usize::MAX);
        let mut mv_keys = [Sym::new("pr_m1"), Sym::new("pr_m2")];
        mv_keys.sort_unstable();
        let mut str_keys = [Sym::new("pr_fa"), Sym::new("pr_fb")];
        str_keys.sort_unstable();
        let mv_atoms: Vec<SymAtom> = mv_keys.iter().copied().map(SymAtom::Model).collect();
        let str_atoms: Vec<SymAtom> = str_keys.iter().copied().map(SymAtom::Str).collect();
        let fg = FactorGroupSpec::new(&[&mv_atoms, &str_atoms]);

        let m1 = Value::ModelValue(mv_keys[0]);
        let m2 = Value::ModelValue(mv_keys[1]);
        let fa = str_keys[0];
        let fb = str_keys[1];
        let big = Value::Int(1i64 << 61);

        let rec = Value::record(vec![(fa, m1.clone()), (fb, m2.clone())]);
        let alias_rec_fcn = Value::fcn_rcd_from_pairs(vec![(Value::Str(fa), m1.clone()), (Value::Str(fb), m2.clone())]).unwrap();
        let alias_rec_swapped = Value::fcn_rcd_from_pairs(vec![(Value::Str(fa), m2.clone()), (Value::Str(fb), m1.clone())]).unwrap();
        let mv_fcn = Value::fcn_rcd_from_pairs(vec![(m1.clone(), Value::Int(1)), (m2.clone(), Value::Int(2))]).unwrap();
        let vals = vec![
            m1.clone(),
            m2.clone(),
            mv("a_typed1"),
            mv("a_typed2"),
            mv("b_typed1"),
            Value::Bool(false),
            Value::Int(1),
            big.clone(),
            Value::Str(fa),
            Value::Str(fb),
            Value::Interval(1, 2),
            Value::set_from(vec![Value::Int(1), Value::Int(2)]).unwrap(),
            Value::set_from(vec![m1.clone(), m2.clone()]).unwrap(),
            Value::set_from(vec![Value::Str(fa), Value::Str(fb)]).unwrap(),
            Value::tuple(vec![]),
            Value::empty_fcn(),
            Value::tuple(vec![m1.clone(), Value::Int(2)]),
            rec,
            alias_rec_fcn,
            alias_rec_swapped,
            mv_fcn,
        ];
        let handles: Vec<u64> = vals.iter().map(|v| store.freeze(v).unwrap()).collect();

        // 1. IdentityAtomMap and cmp_tlc_pin exact parity across all pairs.
        let before_nodes = store.stats().nodes;
        let pin = store.pin();
        for (i, a) in vals.iter().enumerate() {
            for (j, b) in vals.iter().enumerate() {
                let want = order::cmp_tlc(a, b).ok();
                assert_eq!(super::super::order::cmp_tlc_pin(&pin, handles[i], handles[j]).ok(), want, "cmp_tlc_pin: {a} vs {b}");
                assert_eq!(
                    cmp_tlc_permuted_pin(&pin, handles[i], &IdentityAtomMap, handles[j], &IdentityAtomMap).ok(),
                    want,
                    "IdentityAtomMap: {a} vs {b}"
                );
            }
        }

        // 2. FactorAtomMap swapping both ModelValue and Str (exercising Alias::Record keys).
        let id_img = fg.identity_img();
        let swap_mv = vec![1, 0, 0, 1];
        let swap_str = vec![0, 1, 1, 0];
        let swap_both = vec![1, 0, 1, 0];
        let factor_imgs = [None, Some(id_img.as_slice()), Some(swap_mv.as_slice()), Some(swap_str.as_slice()), Some(swap_both.as_slice())];
        for (i, a) in vals.iter().enumerate() {
            for (j, b) in vals.iter().enumerate() {
                for &ia in &factor_imgs {
                    let pa = ia.map_or_else(|| FactorAtomMap::identity(&fg), |img| FactorAtomMap::new(&fg, img));
                    let va = ia.map_or_else(|| a.clone(), |img| ops::permute(a, &|m| fg.map_atom(m, img).cloned()).unwrap());
                    for &ib in &factor_imgs {
                        let pb = ib.map_or_else(|| FactorAtomMap::identity(&fg), |img| FactorAtomMap::new(&fg, img));
                        let vb = ib.map_or_else(|| b.clone(), |img| ops::permute(b, &|m| fg.map_atom(m, img).cloned()).unwrap());
                        assert_eq!(
                            cmp_tlc_permuted_pin(&pin, handles[i], &pa, handles[j], &pb).ok(),
                            order::cmp_tlc(&va, &vb).ok(),
                            "FactorAtomMap: {a} ({ia:?}) vs {b} ({ib:?})"
                        );
                    }
                }
            }
        }

        // 3. ExplicitAtomMap (identity, swap mv, swap str, and cross-kind Model <-> Str).
        let exp_id = ExplicitAtomMap::identity();
        let perm_mv: HashMap<SymAtom, Value> = HashMap::from([(mv_atoms[0], m2.clone()), (mv_atoms[1], m1.clone())]);
        let perm_str: HashMap<SymAtom, Value> = HashMap::from([(str_atoms[0], Value::Str(fb)), (str_atoms[1], Value::Str(fa))]);
        let perm_cross: HashMap<SymAtom, Value> = HashMap::from([(str_atoms[0], m1.clone()), (mv_atoms[0], Value::Str(fa))]);
        let exp_maps = [
            (&exp_id, None),
            (&ExplicitAtomMap::try_from_perm(&perm_mv, 1).unwrap(), Some(&perm_mv)),
            (&ExplicitAtomMap::try_from_perm(&perm_str, 2).unwrap(), Some(&perm_str)),
            (&ExplicitAtomMap::try_from_perm(&perm_cross, 3).unwrap(), Some(&perm_cross)),
        ];
        for (i, a) in vals.iter().enumerate() {
            for (j, b) in vals.iter().enumerate() {
                for &(pa, ma) in &exp_maps {
                    let va = ma.map_or_else(|| a.clone(), |m| ops::permute(a, &|k| m.get(&k).cloned()).unwrap());
                    for &(pb, mb) in &exp_maps {
                        let vb = mb.map_or_else(|| b.clone(), |m| ops::permute(b, &|k| m.get(&k).cloned()).unwrap());
                        assert_eq!(
                            cmp_tlc_permuted_pin(&pin, handles[i], pa, handles[j], pb).ok(),
                            order::cmp_tlc(&va, &vb).ok(),
                            "ExplicitAtomMap: {a} vs {b}"
                        );
                    }
                }
            }
        }
        drop(pin);
        assert_eq!(store.stats().nodes, before_nodes, "comparisons must allocate 0 store nodes");
    }
}

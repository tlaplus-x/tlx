//! Fixed-width canonical bitset and insertion-ordered particle term set
//! shared by TLC particle-tableau construction and check-trie collection.

use super::check_trie::NO_NODE;

pub(super) type Id = u32;

/// Sentinel for absent arena IDs.
pub(super) const NO_ID: u32 = NO_NODE;

/// Fixed-width canonical bitset over arena term IDs `0..num_ids` (`CODE-13`).
/// All instances belonging to one `PreparedArena` share the same variant and
/// word length, so derived `PartialEq`, `Eq`, and `Hash` are canonical.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum ParBits {
    Inline1(u64),
    Inline2([u64; 2]),
    Heap(Box<[u64]>),
}

impl ParBits {
    #[inline]
    pub(super) fn heap_bytes(num_ids: usize) -> usize {
        let words = num_ids.div_ceil(64);
        if words <= 2 {
            0
        } else {
            words * std::mem::size_of::<u64>()
        }
    }

    pub(super) fn empty(num_ids: usize) -> Self {
        match num_ids.div_ceil(64) {
            0 | 1 => Self::Inline1(0),
            2 => Self::Inline2([0, 0]),
            words => Self::Heap(vec![0u64; words].into_boxed_slice()),
        }
    }

    pub(super) fn from_ids(ids: &[Id], num_ids: usize) -> Self {
        let mut bits = Self::empty(num_ids);
        for &id in ids {
            bits.insert(id);
        }
        bits
    }

    #[inline]
    pub(super) fn contains(&self, id: Id) -> bool {
        let i = id as usize;
        match self {
            Self::Inline1(w) => {
                debug_assert!(i < 64);
                (*w >> i) & 1 != 0
            }
            Self::Inline2(ws) => {
                debug_assert!(i < 128);
                (ws[i >> 6] >> (i & 63)) & 1 != 0
            }
            Self::Heap(ws) => (ws[i >> 6] >> (i & 63)) & 1 != 0,
        }
    }

    #[inline]
    pub(super) fn insert(&mut self, id: Id) -> bool {
        let i = id as usize;
        let mask = 1u64 << (i & 63);
        let word = match self {
            Self::Inline1(w) => {
                debug_assert!(i < 64);
                w
            }
            Self::Inline2(ws) => {
                debug_assert!(i < 128);
                &mut ws[i >> 6]
            }
            Self::Heap(ws) => &mut ws[i >> 6],
        };
        let fresh = (*word & mask) == 0;
        *word |= mask;
        fresh
    }

    #[inline]
    pub(super) fn is_subset_of(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Inline1(a), Self::Inline1(b)) => (a & !b) == 0,
            (Self::Inline2(a), Self::Inline2(b)) => (a[0] & !b[0]) == 0 && (a[1] & !b[1]) == 0,
            (Self::Heap(a), Self::Heap(b)) => a.iter().zip(b.iter()).all(|(&x, &y)| (x & !y) == 0),
            _ => unreachable!("ParBits from the same PreparedArena share width"),
        }
    }

    /// Number of bits set in `self` that are clear in `sub`.
    #[inline]
    pub(super) fn diff_count(&self, sub: &Self) -> usize {
        match (self, sub) {
            (Self::Inline1(a), Self::Inline1(b)) => (a & !b).count_ones() as usize,
            (Self::Inline2(a), Self::Inline2(b)) => ((a[0] & !b[0]).count_ones() + (a[1] & !b[1]).count_ones()) as usize,
            (Self::Heap(a), Self::Heap(b)) => a.iter().zip(b.iter()).map(|(&x, &y)| (x & !y).count_ones() as usize).sum(),
            _ => unreachable!("ParBits from the same PreparedArena share width"),
        }
    }
}

/// Estimated byte cost of retaining a cloned [`ParBits`] key in a hash set or
/// map (used to charge before cloning).
#[inline]
pub(super) fn par_bits_key_bytes(num_ids: usize) -> usize {
    std::mem::size_of::<ParBits>().saturating_add(ParBits::heap_bytes(num_ids))
}

/// Estimated byte cost of a `ParSet` owning `ids_len` IDs in an arena of size
/// `num_ids` (used to bound allocations *before* cloning/retaining).
#[inline]
pub(super) fn par_set_bytes(ids_len: usize, num_ids: usize) -> usize {
    std::mem::size_of::<ParSet>()
        .saturating_add(ids_len.saturating_mul(std::mem::size_of::<Id>()))
        .saturating_add(ParBits::heap_bytes(num_ids))
}

/// Insertion-ordered particle term set paired with its canonical [`ParBits`].
#[derive(Clone, Debug)]
pub(super) struct ParSet {
    pub(super) ids: Vec<Id>,
    pub(super) bits: ParBits,
}

impl ParSet {
    #[inline]
    pub(super) fn push_checked<E>(&mut self, id: Id, opp_lit: &[Id], on_fresh: impl FnOnce() -> Result<(), E>) -> Result<bool, E> {
        if self.bits.contains(id) {
            return Ok(true);
        }
        let opp = opp_lit[id as usize];
        if opp != NO_ID && self.bits.contains(opp) {
            return Ok(false);
        }
        on_fresh()?;
        self.bits.insert(id);
        self.ids.push(id);
        Ok(true)
    }

    #[inline]
    pub(super) fn push(&mut self, id: Id, opp_lit: &[Id]) -> bool {
        self.push_checked(id, opp_lit, || Ok::<(), std::convert::Infallible>(())).unwrap()
    }

    pub(super) fn from_ids(ids: &[Id], num_ids: usize, opp_lit: &[Id]) -> Option<Self> {
        let mut set = Self { ids: Vec::with_capacity(ids.len()), bits: ParBits::empty(num_ids) };
        for &id in ids {
            if !set.push(id, opp_lit) {
                return None;
            }
        }
        Some(set)
    }
}

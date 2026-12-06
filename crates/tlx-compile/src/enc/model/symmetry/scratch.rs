//! Bounded per-worker scratch pools and compact candidate-set accumulators for
//! factorized `SYMMETRY` canonicalization.

use tlx_base::partition::{unpack_img_u64, ImgBuf, Partition};
use tlx_layout::permute::{AtomTable, FactorGroupSpec, FactorPlan};
use tlx_layout::LayoutNode;

use super::order::WorkItem;

const MAX_SCRATCH_POOL: usize = 64;
/// Maximum retained backing capacity across `cand_pool`, `word_pool`, and
/// `img_pool` per worker thread (`256 KiB`): oversized buffers from outlier
/// states are dropped upon recycling instead of staying resident in TLS.
const MAX_SCRATCH_POOL_BYTES: usize = 256 * 1024;

#[derive(Default)]
pub(super) struct FactorScratch {
    pub(super) part: Partition,
    pub(super) sort: Vec<u16>,
    pub(super) img: ImgBuf,
    pub(super) payload_buf: Vec<u64>,
    /// Reusable comparison scratch for complete-candidate fast path.
    pub(super) cand_cur: Vec<u64>,
    pub(super) cand_best: Vec<u64>,
    /// Output canonicalized state buffer (`orbit_fp`) & per-variable canonicalization scratch.
    pub(super) out_buf: Vec<u64>,
    pub(super) var_canon_buf: Vec<u64>,
    /// Reusable active-key buffer for `branch_general_words`.
    pub(super) active_buf: Vec<(usize, usize)>,
    /// Pool of recycled `Vec<Partition>` buffers for branching and candidate minimization.
    cand_pool: Vec<Vec<Partition>>,
    /// Pool of recycled `Vec<u64>` word buffers for wide (`> 16`-word) variables.
    word_pool: Vec<Vec<u64>>,
    /// Pool of recycled `Vec<u64>` packed complete-image buffers (4 bits/key, `<= 16` keys).
    img_pool: Vec<Vec<u64>>,
    /// Total backing bytes currently retained across `cand_pool`, `word_pool`, and `img_pool`.
    pool_bytes: usize,
}

impl FactorScratch {
    #[inline]
    pub(super) fn take_cands(&mut self) -> Vec<Partition> {
        if let Some(v) = self.cand_pool.pop() {
            self.pool_bytes = self.pool_bytes.saturating_sub(v.capacity() * std::mem::size_of::<Partition>());
            v
        } else {
            Vec::new()
        }
    }

    #[inline]
    pub(super) fn take_cand_one(&mut self, part: Partition) -> Vec<Partition> {
        let mut v = self.take_cands();
        v.push(part);
        v
    }

    #[inline]
    pub(super) fn recycle_cands(&mut self, mut v: Vec<Partition>) {
        let bytes = v.capacity().saturating_mul(std::mem::size_of::<Partition>());
        if bytes > 0 && self.cand_pool.len() < MAX_SCRATCH_POOL && self.pool_bytes.saturating_add(bytes) <= MAX_SCRATCH_POOL_BYTES {
            v.clear();
            self.pool_bytes += bytes;
            self.cand_pool.push(v);
        }
    }

    #[inline]
    pub(super) fn take_words(&mut self, len: usize) -> Vec<u64> {
        let mut v = if let Some(v) = self.word_pool.pop() {
            self.pool_bytes = self.pool_bytes.saturating_sub(v.capacity() * std::mem::size_of::<u64>());
            v
        } else {
            Vec::new()
        };
        v.resize(len, 0);
        v
    }

    #[inline]
    pub(super) fn recycle_words(&mut self, mut v: Vec<u64>) {
        let bytes = v.capacity().saturating_mul(std::mem::size_of::<u64>());
        if bytes > 0 && self.word_pool.len() < MAX_SCRATCH_POOL && self.pool_bytes.saturating_add(bytes) <= MAX_SCRATCH_POOL_BYTES {
            v.clear();
            self.pool_bytes += bytes;
            self.word_pool.push(v);
        }
    }

    #[inline]
    pub(super) fn take_imgs(&mut self) -> Vec<u64> {
        if let Some(v) = self.img_pool.pop() {
            self.pool_bytes = self.pool_bytes.saturating_sub(v.capacity() * std::mem::size_of::<u64>());
            v
        } else {
            Vec::new()
        }
    }

    #[inline]
    pub(super) fn recycle_imgs(&mut self, mut v: Vec<u64>) {
        let bytes = v.capacity().saturating_mul(std::mem::size_of::<u64>());
        if bytes > 0 && self.img_pool.len() < MAX_SCRATCH_POOL && self.pool_bytes.saturating_add(bytes) <= MAX_SCRATCH_POOL_BYTES {
            v.clear();
            self.pool_bytes += bytes;
            self.img_pool.push(v);
        }
    }

    #[cfg(test)]
    pub(super) fn pool_caps(&self) -> (Vec<usize>, Vec<usize>) {
        (self.cand_pool.iter().map(Vec::capacity).collect(), self.word_pool.iter().map(Vec::capacity).collect())
    }

    #[cfg(test)]
    pub(super) fn img_pool_caps(&self) -> Vec<usize> {
        self.img_pool.iter().map(Vec::capacity).collect()
    }

    #[cfg(test)]
    pub(super) fn pool_retained_bytes(&self) -> usize {
        self.pool_bytes
    }
}

/// Outcome of refining a single [`Partition`] on one `WorkItem`:
/// - `One`: single stack [`Partition`] on deterministic paths (no pool buffer).
/// - `Many`: pooled `Vec<Partition>` when multiple tied candidates include
///   incomplete partitions (or `total_keys > INLINE_KEYS`).
/// - `Complete`: pooled `Vec<u64>` of 4-bit-per-key packed complete images
///   (`total_keys <= INLINE_KEYS`, 8 bytes/entry vs ~216 bytes/`Partition`),
///   filterable in place on later variables while staying inside the TLS budget.
pub(super) enum RefineResult {
    One(Partition),
    Many(Vec<Partition>),
    Complete(Vec<u64>),
}

impl RefineResult {
    #[inline]
    pub(super) fn from_cands(mut cs: Vec<Partition>, scratch: &mut FactorScratch) -> Self {
        if cs.len() == 1 {
            let p = cs.pop().unwrap();
            scratch.recycle_cands(cs);
            RefineResult::One(p)
        } else {
            RefineResult::Many(cs)
        }
    }

    #[inline]
    pub(super) fn from_complete_imgs(fg: &FactorGroupSpec, mut imgs: Vec<u64>, scratch: &mut FactorScratch) -> Self {
        match imgs.len() {
            0 => {
                scratch.recycle_imgs(imgs);
                RefineResult::Many(Vec::new())
            }
            1 => {
                let p = Partition::from_packed_img_u64(fg, imgs.pop().unwrap());
                scratch.recycle_imgs(imgs);
                RefineResult::One(p)
            }
            _ => RefineResult::Complete(imgs),
        }
    }

    /// Write the first candidate's representative image into `dst`; returns `false` if empty.
    #[inline]
    pub(super) fn fill_first_img(&self, fg: &FactorGroupSpec, dst: &mut ImgBuf) -> bool {
        match self {
            RefineResult::One(p) => {
                p.fill_img_buf(fg, dst);
                true
            }
            RefineResult::Many(cs) => match cs.first() {
                Some(p) => {
                    p.fill_img_buf(fg, dst);
                    true
                }
                None => false,
            },
            RefineResult::Complete(imgs) => match imgs.first() {
                Some(&packed) => {
                    unpack_img_u64(packed, fg.total_keys, dst);
                    true
                }
                None => false,
            },
        }
    }

    #[inline]
    pub(super) fn recycle(self, scratch: &mut FactorScratch) {
        match self {
            RefineResult::One(_) => {}
            RefineResult::Many(cs) => scratch.recycle_cands(cs),
            RefineResult::Complete(imgs) => scratch.recycle_imgs(imgs),
        }
    }
}

/// Accumulator for tied winning candidates during branch-and-bound search and
/// candidate minimization. Stores complete leaves compactly as 4-bit/key `u64`
/// images when `allow_compact` is true, promoting seamlessly to `Vec<Partition>`
/// if any incomplete winner arrives.
pub(super) enum CandStorage {
    Empty,
    Complete(Vec<u64>),
    Parts(Vec<Partition>),
}

impl CandStorage {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        match self {
            Self::Empty => true,
            Self::Complete(v) => v.is_empty(),
            Self::Parts(v) => v.is_empty(),
        }
    }

    #[inline]
    pub(super) fn recycle(&mut self, scratch: &mut FactorScratch) {
        match std::mem::replace(self, Self::Empty) {
            Self::Empty => {}
            Self::Complete(v) => scratch.recycle_imgs(v),
            Self::Parts(v) => scratch.recycle_cands(v),
        }
    }

    #[inline]
    pub(super) fn reset_with(&mut self, fg: &FactorGroupSpec, part: Partition, allow_compact: bool, scratch: &mut FactorScratch) {
        if allow_compact && part.is_complete() {
            let packed = part.pack_complete_img_u64(fg);
            match self {
                Self::Complete(v) => {
                    v.clear();
                    v.push(packed);
                }
                Self::Empty => {
                    let mut v = scratch.take_imgs();
                    v.push(packed);
                    *self = Self::Complete(v);
                }
                Self::Parts(_) => {
                    self.recycle(scratch);
                    let mut v = scratch.take_imgs();
                    v.push(packed);
                    *self = Self::Complete(v);
                }
            }
        } else {
            match self {
                Self::Parts(v) => {
                    v.clear();
                    v.push(part);
                }
                Self::Empty => *self = Self::Parts(scratch.take_cand_one(part)),
                Self::Complete(_) => {
                    self.recycle(scratch);
                    *self = Self::Parts(scratch.take_cand_one(part));
                }
            }
        }
    }

    #[inline]
    pub(super) fn push(&mut self, fg: &FactorGroupSpec, part: Partition, allow_compact: bool, scratch: &mut FactorScratch) {
        match self {
            Self::Empty => self.reset_with(fg, part, allow_compact, scratch),
            Self::Complete(v) => {
                if part.is_complete() {
                    v.push(part.pack_complete_img_u64(fg));
                } else {
                    let imgs = match std::mem::replace(self, Self::Empty) {
                        Self::Complete(v) => v,
                        _ => unreachable!(),
                    };
                    let mut parts = scratch.take_cands();
                    parts.reserve(imgs.len() + 1);
                    for &packed in &imgs {
                        parts.push(Partition::from_packed_img_u64(fg, packed));
                    }
                    scratch.recycle_imgs(imgs);
                    parts.push(part);
                    *self = Self::Parts(parts);
                }
            }
            Self::Parts(v) => v.push(part),
        }
    }

    pub(super) fn reset_with_result(&mut self, fg: &FactorGroupSpec, res: RefineResult, allow_compact: bool, scratch: &mut FactorScratch) {
        match res {
            RefineResult::One(p) => self.reset_with(fg, p, allow_compact, scratch),
            RefineResult::Complete(imgs) => {
                self.recycle(scratch);
                if allow_compact {
                    *self = Self::Complete(imgs);
                } else {
                    let mut parts = scratch.take_cands();
                    for &packed in &imgs {
                        parts.push(Partition::from_packed_img_u64(fg, packed));
                    }
                    scratch.recycle_imgs(imgs);
                    *self = Self::Parts(parts);
                }
            }
            RefineResult::Many(mut cs) => {
                self.recycle(scratch);
                if allow_compact && cs.iter().all(Partition::is_complete) {
                    let mut imgs = scratch.take_imgs();
                    for p in cs.drain(..) {
                        imgs.push(p.pack_complete_img_u64(fg));
                    }
                    scratch.recycle_cands(cs);
                    *self = Self::Complete(imgs);
                } else {
                    *self = Self::Parts(cs);
                }
            }
        }
    }

    pub(super) fn extend_with_result(&mut self, fg: &FactorGroupSpec, res: RefineResult, allow_compact: bool, scratch: &mut FactorScratch) {
        match res {
            RefineResult::One(p) => self.push(fg, p, allow_compact, scratch),
            RefineResult::Complete(imgs) => match self {
                Self::Empty => self.reset_with_result(fg, RefineResult::Complete(imgs), allow_compact, scratch),
                Self::Complete(v) => {
                    v.extend_from_slice(&imgs);
                    scratch.recycle_imgs(imgs);
                }
                Self::Parts(v) => {
                    for &packed in &imgs {
                        v.push(Partition::from_packed_img_u64(fg, packed));
                    }
                    scratch.recycle_imgs(imgs);
                }
            },
            RefineResult::Many(mut cs) => {
                for p in cs.drain(..) {
                    self.push(fg, p, allow_compact, scratch);
                }
                scratch.recycle_cands(cs);
            }
        }
    }

    #[inline]
    pub(super) fn finish(self, fg: &FactorGroupSpec, scratch: &mut FactorScratch) -> RefineResult {
        match self {
            Self::Empty => RefineResult::Many(Vec::new()),
            Self::Complete(v) => RefineResult::from_complete_imgs(fg, v, scratch),
            Self::Parts(v) => RefineResult::from_cands(v, scratch),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum PendingItem<'a> {
    Word(WorkItem<'a>),
    PackedAtom { table: &'a AtomTable, raw_code: u64 },
    PackedSub { plan: &'a FactorPlan, node: &'a LayoutNode, raw_word: u64, group_id: u64 },
}

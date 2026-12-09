//! Compact inline-capable state word storage (`StateWords`) and reusable
//! thread-local flat strided transition buffers (`StateBatch`, `BatchLease`).

use std::cell::RefCell;
use std::ffi::c_int;
use std::ops::{Deref, DerefMut, Range};

use tlx_native::native::{DedupBuffers, DedupFlatResult, DedupNextAllResult, FlatResult, NextAllResult};

/// Maximum number of `u64` words stored inline inside [`StateWords`] without
/// heap allocation (256 bits).
pub const INLINE_WORDS: usize = 4;

/// Maximum retained capacity (in `u64` words; 64 KiB) of a pooled flat batch
/// buffer. Larger transient batches are dropped on release so worker RSS stays
/// bounded under `-maxmem` (`CODE-15`).
pub(super) const MAX_RETAINED_WORDS: usize = 8192;

/// Maximum retained capacity of a pooled run-length action-tag table.
pub(super) const MAX_RETAINED_RUNS: usize = 256;

/// Maximum number of flat batch buffers retained per worker thread.
pub(super) const MAX_POOLED_BUFFERS: usize = 4;

#[derive(Debug)]
enum StateWordsInner {
    Inline { len: u8, words: [u64; INLINE_WORDS] },
    Heap(Box<[u64]>),
}

/// Encoded state words stored inline for `<= 4` `u64` words and on the heap
/// only when `len > 4`.
///
/// Representation invariant: `len <= INLINE_WORDS` always uses the inline
/// variant; `len > INLINE_WORDS` always uses the heap variant.
#[derive(Debug)]
pub struct StateWords(StateWordsInner);

const _: () = {
    assert!(INLINE_WORDS <= u8::MAX as usize);
    assert!(std::mem::size_of::<StateWords>() <= 40, "StateWords must remain <= 40 bytes");
};

impl StateWords {
    /// Copy `src` into inline storage when `src.len() <= INLINE_WORDS`, else
    /// allocate a boxed slice on the heap.
    #[inline]
    pub fn from_slice(src: &[u64]) -> Self {
        if src.len() <= INLINE_WORDS {
            let mut words = [0u64; INLINE_WORDS];
            words[..src.len()].copy_from_slice(src);
            Self(StateWordsInner::Inline { len: src.len() as u8, words })
        } else {
            Self(StateWordsInner::Heap(src.into()))
        }
    }

    /// Construct `len` zeroed words without heap allocation when
    /// `len <= INLINE_WORDS`.
    #[inline]
    pub fn zeros(len: usize) -> Self {
        if len <= INLINE_WORDS {
            Self(StateWordsInner::Inline { len: len as u8, words: [0u64; INLINE_WORDS] })
        } else {
            Self(StateWordsInner::Heap(vec![0u64; len].into_boxed_slice()))
        }
    }

    /// Overwrite `self` with `src`, reusing an existing heap buffer when both
    /// are heap-allocated and share the same length, and avoiding any heap
    /// allocation when `src.len() <= INLINE_WORDS`.
    #[inline]
    pub fn assign_slice(&mut self, src: &[u64]) {
        if src.len() <= INLINE_WORDS {
            *self = Self::from_slice(src);
        } else if let StateWordsInner::Heap(buf) = &mut self.0 {
            if buf.len() == src.len() {
                buf.copy_from_slice(src);
                return;
            }
            *self = Self::from_slice(src);
        } else {
            *self = Self::from_slice(src);
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[u64] {
        match &self.0 {
            StateWordsInner::Inline { len, words } => &words[..usize::from(*len)],
            StateWordsInner::Heap(buf) => buf,
        }
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [u64] {
        match &mut self.0 {
            StateWordsInner::Inline { len, words } => &mut words[..usize::from(*len)],
            StateWordsInner::Heap(buf) => buf,
        }
    }

    #[cfg(test)]
    pub(crate) fn is_inline(&self) -> bool {
        matches!(self.0, StateWordsInner::Inline { .. })
    }
}

impl Clone for StateWords {
    #[inline]
    fn clone(&self) -> Self {
        match &self.0 {
            StateWordsInner::Inline { len, words } => Self(StateWordsInner::Inline { len: *len, words: *words }),
            StateWordsInner::Heap(buf) => Self(StateWordsInner::Heap(buf.clone())),
        }
    }
}

impl Deref for StateWords {
    type Target = [u64];

    #[inline]
    fn deref(&self) -> &[u64] {
        self.as_slice()
    }
}

impl DerefMut for StateWords {
    #[inline]
    fn deref_mut(&mut self) -> &mut [u64] {
        self.as_mut_slice()
    }
}

impl AsRef<[u64]> for StateWords {
    #[inline]
    fn as_ref(&self) -> &[u64] {
        self.as_slice()
    }
}

impl PartialEq for StateWords {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for StateWords {}

impl From<&[u64]> for StateWords {
    #[inline]
    fn from(src: &[u64]) -> Self {
        Self::from_slice(src)
    }
}

impl From<Box<[u64]>> for StateWords {
    #[inline]
    fn from(buf: Box<[u64]>) -> Self {
        if buf.len() <= INLINE_WORDS {
            Self::from_slice(&buf)
        } else {
            Self(StateWordsInner::Heap(buf))
        }
    }
}

impl From<Vec<u64>> for StateWords {
    #[inline]
    fn from(v: Vec<u64>) -> Self {
        if v.len() <= INLINE_WORDS {
            Self::from_slice(&v)
        } else {
            Self(StateWordsInner::Heap(v.into_boxed_slice()))
        }
    }
}

/// Flat strided batch of compiled encoded states (`count` states of `stride`
/// `u64` words each). Tracking `count` explicitly preserves exact multiplicity
/// even for 0-word states (`stride == 0`). For fused multi-action batches
/// (`tlx_next_all`), `runs` holds run-length `(action_id, end_state_idx)` spans.
/// When in-kernel `FpSet` duplicate pre-filtering is active, `fps` stores the
/// precomputed state fingerprint of each kept candidate, `filtered_before`
/// stores how many duplicate successors were dropped immediately before each
/// kept candidate, and `trailing_filtered` stores duplicates dropped after the
/// last kept candidate.
pub(super) struct StateBatch {
    words: Vec<u64>,
    runs: Vec<(u32, usize)>,
    fps: Vec<u64>,
    filtered_before: Vec<u64>,
    trailing_filtered: u64,
    stride: usize,
    count: usize,
}

impl StateBatch {
    #[inline]
    pub(super) fn new(
        stride: usize,
        mut words: Vec<u64>,
        mut runs: Vec<(u32, usize)>,
        mut fps: Vec<u64>,
        mut filtered_before: Vec<u64>,
    ) -> Self {
        words.clear();
        runs.clear();
        fps.clear();
        filtered_before.clear();
        Self { words, runs, fps, filtered_before, trailing_filtered: 0, stride, count: 0 }
    }

    #[inline]
    pub(super) fn len(&self) -> usize {
        self.count
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline]
    pub(super) fn stride(&self) -> usize {
        self.stride
    }

    #[inline]
    pub(super) fn runs(&self) -> &[(u32, usize)] {
        &self.runs
    }

    #[inline]
    pub(super) fn has_dedup(&self) -> bool {
        !self.fps.is_empty() || self.trailing_filtered > 0
    }

    #[inline]
    pub(super) fn fp(&self, idx: usize) -> Option<u64> {
        self.fps.get(idx).copied()
    }

    #[inline]
    pub(super) fn filtered_before(&self, idx: usize) -> u64 {
        self.filtered_before.get(idx).copied().unwrap_or(0)
    }

    #[inline]
    pub(super) fn trailing_filtered(&self) -> u64 {
        self.trailing_filtered
    }

    #[inline]
    pub(super) fn total_filtered(&self) -> u64 {
        self.filtered_before.iter().copied().sum::<u64>() + self.trailing_filtered
    }

    #[inline]
    pub(super) fn clear(&mut self) {
        self.words.clear();
        self.runs.clear();
        self.fps.clear();
        self.filtered_before.clear();
        self.trailing_filtered = 0;
        self.count = 0;
    }

    #[inline]
    pub(super) fn push_dedup(&mut self, w: &[u64], fp: u64, filtered_before: u64) {
        debug_assert_eq!(w.len(), self.stride);
        self.words.extend_from_slice(w);
        self.fps.push(fp);
        self.filtered_before.push(filtered_before);
        self.count += 1;
    }

    #[inline]
    pub(super) fn add_trailing_filtered(&mut self, n: u64) {
        self.trailing_filtered += n;
    }

    #[inline]
    pub(super) fn get(&self, idx: usize) -> &[u64] {
        assert!(idx < self.count, "StateBatch index {idx} out of bounds (len {})", self.count);
        if self.stride == 0 {
            &[]
        } else {
            let start = idx * self.stride;
            &self.words[start..start + self.stride]
        }
    }

    #[inline]
    pub(super) fn push_slice(&mut self, w: &[u64]) {
        debug_assert_eq!(w.len(), self.stride);
        self.words.extend_from_slice(w);
        self.count += 1;
    }

    #[inline]
    pub(super) fn pop(&mut self) -> bool {
        if self.count == 0 {
            return false;
        }
        self.count -= 1;
        self.words.truncate(self.count * self.stride);
        if let Some((_, end)) = self.runs.last_mut() {
            if *end > self.count {
                *end = self.count;
            }
        }
        let prev_end = if self.runs.len() >= 2 { self.runs[self.runs.len() - 2].1 } else { 0 };
        if self.runs.last().is_some_and(|&(_, end)| end <= prev_end) {
            self.runs.pop();
        }
        true
    }

    /// Append a copy of the last state in the batch (`TLX_INJECT_MISMATCH=dup`).
    #[inline]
    pub(super) fn dup_last(&mut self) {
        assert!(self.count > 0, "dup_last on empty StateBatch");
        if self.stride > 0 {
            let start = (self.count - 1) * self.stride;
            self.words.extend_from_within(start..start + self.stride);
        }
        self.count += 1;
        if let Some((_, end)) = self.runs.last_mut() {
            *end = self.count;
        }
    }

    /// Overwrite the last state in the batch (`TLX_INJECT_MISMATCH=stale`).
    #[inline]
    pub(super) fn overwrite_last(&mut self, w: &[u64]) {
        assert!(self.count > 0, "overwrite_last on empty StateBatch");
        assert_eq!(w.len(), self.stride);
        if self.stride > 0 {
            let start = (self.count - 1) * self.stride;
            self.words[start..start + self.stride].copy_from_slice(w);
        }
    }

    /// Run a flat native emitter that appends `res.states` states of `stride`
    /// words directly into the backing slab, maintaining the `count * stride ==
    /// words.len()` invariant.
    #[inline]
    pub(super) fn extend_from_flat(&mut self, f: impl FnOnce(&mut Vec<u64>) -> FlatResult) -> c_int {
        let before = self.words.len();
        let res = f(&mut self.words);
        debug_assert_eq!(
            self.words.len() - before,
            res.states * self.stride,
            "flat native call appended {} words for {} states of stride {}",
            self.words.len() - before,
            res.states,
            self.stride,
        );
        self.count += res.states;
        res.rc
    }

    /// Run a fused multi-action native emitter (`tlx_next_all`) that appends
    /// `res.states` states directly into `words` and records `(action_id, end)`
    /// runs in `runs`.
    #[inline]
    pub(super) fn extend_from_flat_tagged(
        &mut self,
        f: impl FnOnce(&mut Vec<u64>, &mut Vec<(u32, usize)>) -> NextAllResult,
    ) -> NextAllResult {
        let before = self.words.len();
        let res = f(&mut self.words, &mut self.runs);
        debug_assert_eq!(
            self.words.len() - before,
            res.states * self.stride,
            "tagged flat native call appended {} words for {} states of stride {}",
            self.words.len() - before,
            res.states,
            self.stride,
        );
        self.count += res.states;
        debug_assert_eq!(self.runs.last().map_or(0, |&(_, end)| end), self.count);
        res
    }

    /// Run a pre-filtered single-action native emitter (`next_dedup` /
    /// `next_mixed_dedup`), maintaining the `count`, `fps`, `filtered_before`,
    /// and `trailing_filtered` invariants.
    #[inline]
    pub(super) fn extend_from_dedup(&mut self, f: impl FnOnce(DedupBuffers<'_>) -> DedupFlatResult) -> c_int {
        let before_words = self.words.len();
        let before_fps = self.fps.len();
        let res = f(DedupBuffers { words: &mut self.words, fps: &mut self.fps, filtered_before: &mut self.filtered_before });
        debug_assert_eq!(self.words.len() - before_words, res.states * self.stride);
        debug_assert_eq!(self.fps.len() - before_fps, res.states);
        debug_assert_eq!(self.filtered_before.len() - before_fps, res.states);
        self.count += res.states;
        self.trailing_filtered += res.trailing_filtered;
        res.rc
    }

    /// Run a pre-filtered fused multi-action native emitter (`next_all_dedup_bounded`).
    #[inline]
    pub(super) fn extend_from_dedup_tagged(
        &mut self,
        f: impl FnOnce(DedupBuffers<'_>, &mut Vec<(u32, usize)>) -> DedupNextAllResult,
    ) -> DedupNextAllResult {
        let before_words = self.words.len();
        let before_fps = self.fps.len();
        let res =
            f(DedupBuffers { words: &mut self.words, fps: &mut self.fps, filtered_before: &mut self.filtered_before }, &mut self.runs);
        debug_assert_eq!(self.words.len() - before_words, res.states * self.stride);
        debug_assert_eq!(self.fps.len() - before_fps, res.states);
        debug_assert_eq!(self.filtered_before.len() - before_fps, res.states);
        self.count += res.states;
        self.trailing_filtered += res.trailing_filtered;
        debug_assert_eq!(self.runs.last().map_or(0, |&(_, end)| end), self.count);
        res
    }

    #[inline]
    pub(super) fn iter(&self) -> StateBatchIter<'_> {
        self.iter_range(0..self.count)
    }

    #[inline]
    pub(super) fn iter_from(&self, start: usize) -> StateBatchIter<'_> {
        self.iter_range(start.min(self.count)..self.count)
    }

    #[inline]
    pub(super) fn iter_range(&self, range: Range<usize>) -> StateBatchIter<'_> {
        let end = range.end.min(self.count);
        let pos = range.start.min(end);
        StateBatchIter { batch: self, pos, end }
    }

    #[inline]
    pub(super) fn into_buffers(self) -> PooledBatch {
        (self.words, self.runs, self.fps, self.filtered_before)
    }
}

pub(super) struct StateBatchIter<'a> {
    batch: &'a StateBatch,
    pos: usize,
    end: usize,
}

impl<'a> Iterator for StateBatchIter<'a> {
    type Item = &'a [u64];

    #[inline]
    fn next(&mut self) -> Option<&'a [u64]> {
        if self.pos >= self.end {
            return None;
        }
        let w = self.batch.get(self.pos);
        self.pos += 1;
        Some(w)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.end - self.pos;
        (rem, Some(rem))
    }
}

impl ExactSizeIterator for StateBatchIter<'_> {}

type PooledBatch = (Vec<u64>, Vec<(u32, usize)>, Vec<u64>, Vec<u64>);

thread_local! {
    /// Per-worker pool of reusable flat `u64` transition buffers (`BatchLease`).
    static BATCH_POOL: RefCell<Vec<PooledBatch>> = const { RefCell::new(Vec::new()) };
}

/// Return backing batch buffers to the calling thread's `BATCH_POOL` when their
/// capacities are within [`MAX_RETAINED_WORDS`] / [`MAX_RETAINED_RUNS`] and the
/// pool is not full.
#[inline]
pub(super) fn recycle_batch((mut words, mut runs, mut fps, mut filtered_before): PooledBatch) {
    let cap_vec = |v: &mut Vec<u64>| {
        if v.capacity() > MAX_RETAINED_WORDS {
            *v = Vec::new();
        } else {
            v.clear();
        }
    };
    cap_vec(&mut words);
    cap_vec(&mut fps);
    cap_vec(&mut filtered_before);
    if runs.capacity() > MAX_RETAINED_RUNS {
        runs = Vec::new();
    } else {
        runs.clear();
    }
    if words.capacity() == 0 && runs.capacity() == 0 && fps.capacity() == 0 && filtered_before.capacity() == 0 {
        return;
    }
    let _ = BATCH_POOL.try_with(|pool| {
        if let Ok(mut pool) = pool.try_borrow_mut() {
            if pool.len() < MAX_POOLED_BUFFERS {
                pool.push((words, runs, fps, filtered_before));
            }
        }
    });
}

/// RAII lease of a pooled [`StateBatch`]. Popping a buffer on acquisition and
/// pushing it back on `Drop` guarantees zero aliasing even under nested or
/// reentrant calls on the same worker thread.
pub(super) struct BatchLease {
    batch: StateBatch,
}

impl BatchLease {
    #[inline]
    pub(super) fn acquire(stride: usize) -> Self {
        let (words, runs, fps, filtered_before) =
            BATCH_POOL.try_with(|pool| pool.try_borrow_mut().ok().and_then(|mut p| p.pop())).ok().flatten().unwrap_or_default();
        Self { batch: StateBatch::new(stride, words, runs, fps, filtered_before) }
    }

    /// Transfer ownership of the underlying [`StateBatch`] (e.g. into
    /// `EmitGuard`) without returning an empty buffer to the pool.
    #[inline]
    pub(super) fn into_batch(mut self) -> StateBatch {
        let stride = self.batch.stride;
        std::mem::replace(&mut self.batch, StateBatch::new(stride, Vec::new(), Vec::new(), Vec::new(), Vec::new()))
    }

    /// Temporarily move out the [`StateBatch`] (leaving an empty same-stride
    /// placeholder) so it can be rooted in `EmitGuard` across a GC safepoint.
    #[inline]
    pub(super) fn take_batch(&mut self) -> StateBatch {
        let stride = self.batch.stride;
        std::mem::replace(&mut self.batch, StateBatch::new(stride, Vec::new(), Vec::new(), Vec::new(), Vec::new()))
    }

    /// Restore a [`StateBatch`] previously moved out with [`Self::take_batch`].
    #[inline]
    pub(super) fn restore_batch(&mut self, batch: StateBatch) {
        debug_assert_eq!(batch.stride, self.batch.stride);
        self.batch = batch;
    }
}

impl Deref for BatchLease {
    type Target = StateBatch;

    #[inline]
    fn deref(&self) -> &StateBatch {
        &self.batch
    }
}

impl DerefMut for BatchLease {
    #[inline]
    fn deref_mut(&mut self) -> &mut StateBatch {
        &mut self.batch
    }
}

impl Drop for BatchLease {
    #[inline]
    fn drop(&mut self) {
        let words = std::mem::take(&mut self.batch.words);
        let runs = std::mem::take(&mut self.batch.runs);
        let fps = std::mem::take(&mut self.batch.fps);
        let filtered_before = std::mem::take(&mut self.batch.filtered_before);
        recycle_batch((words, runs, fps, filtered_before));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn state_words_inline_and_heap_boundaries() {
        for n in [0usize, 1, 2, 3, 4] {
            let src: Vec<u64> = (0..n as u64).map(|i| i * 17 + 3).collect();
            let mut w = StateWords::from_slice(&src);
            assert!(w.is_inline(), "len {n} must stay inline");
            assert_eq!(&*w, src.as_slice());
            let cloned = w.clone();
            assert!(cloned.is_inline());
            assert_eq!(w, cloned);
            if n > 0 {
                let ptr_before = w.as_ptr();
                w[0] ^= 0x55aa;
                assert_eq!(w.as_ptr(), ptr_before, "DerefMut on inline StateWords must not reallocate");
                assert_ne!(w, cloned);
            }
            let z = StateWords::zeros(n);
            assert!(z.is_inline());
            assert_eq!(&*z, vec![0u64; n].as_slice());
            let from_box: StateWords = src.clone().into_boxed_slice().into();
            assert!(from_box.is_inline());
            assert_eq!(&*from_box, src.as_slice());
        }

        for n in [5usize, 8, 16] {
            let src: Vec<u64> = (0..n as u64).map(|i| i * 31 + 11).collect();
            let mut w = StateWords::from_slice(&src);
            assert!(!w.is_inline(), "len {n} must use heap storage");
            assert_eq!(&*w, src.as_slice());
            let ptr_before = w.as_ptr();
            // Same-length heap overwrite reuses the allocation in place.
            let next: Vec<u64> = (0..n as u64).map(|i| i * 101 + 7).collect();
            w.assign_slice(&next);
            assert!(!w.is_inline());
            assert_eq!(w.as_ptr(), ptr_before, "same-length heap assign_slice must reuse allocation");
            assert_eq!(&*w, next.as_slice());
            // Transition heap -> inline (<= 4) -> heap (> 4).
            w.assign_slice(&[1, 2, 3, 4]);
            assert!(w.is_inline());
            assert_eq!(&*w, &[1, 2, 3, 4]);
            w.assign_slice(&src);
            assert!(!w.is_inline());
            assert_eq!(&*w, src.as_slice());
        }
    }

    #[test]
    fn batch_lease_reentrancy_capacity_bound_and_zero_stride() {
        // Clear any leftover thread-local pool buffers from sibling tests.
        BATCH_POOL.with(|p| p.borrow_mut().clear());

        // Nested leases never alias and return buffers to the pool in LIFO order.
        let mut outer = BatchLease::acquire(2);
        outer.push_slice(&[10, 20]);
        {
            let mut inner = BatchLease::acquire(2);
            inner.push_slice(&[30, 40]);
            inner.push_slice(&[50, 60]);
            assert_eq!(outer.len(), 1);
            assert_eq!(outer.get(0), &[10, 20]);
            assert_eq!(inner.len(), 2);
            assert_eq!(inner.get(1), &[50, 60]);
            inner.dup_last();
            assert_eq!(inner.len(), 3);
            assert_eq!(inner.get(2), &[50, 60]);
            inner.overwrite_last(&[70, 80]);
            assert_eq!(inner.get(2), &[70, 80]);
            assert!(inner.pop());
            assert_eq!(inner.len(), 2);
        }
        assert_eq!(outer.len(), 1);
        assert_eq!(outer.get(0), &[10, 20]);
        drop(outer);

        let pooled_after = BATCH_POOL.with(|p| p.borrow().len());
        assert_eq!(pooled_after, 2);

        // Oversized buffer (> MAX_RETAINED_WORDS) is dropped instead of pooled.
        BATCH_POOL.with(|p| p.borrow_mut().clear());
        {
            let mut huge = BatchLease::acquire(1);
            for k in 0..=(MAX_RETAINED_WORDS as u64) {
                huge.push_slice(&[k]);
            }
            assert!(huge.words.capacity() > MAX_RETAINED_WORDS);
        }
        assert_eq!(BATCH_POOL.with(|p| p.borrow().len()), 0, "oversized batch must not be retained in BATCH_POOL");

        // Zero-stride batch tracks exact state count without division by zero.
        let mut z = BatchLease::acquire(0);
        z.push_slice(&[]);
        z.push_slice(&[]);
        assert_eq!(z.len(), 2);
        let empty: &[u64] = &[];
        assert_eq!(z.iter().collect::<Vec<_>>(), vec![empty, empty]);
        z.dup_last();
        assert_eq!(z.len(), 3);
        z.overwrite_last(&[]);
        assert!(z.pop());
        assert_eq!(z.len(), 2);
    }

    #[test]
    fn inject_successors_drop_dup_and_stale_on_state_batch() {
        use std::sync::Arc;

        use tlx_eval::model::State as VState;
        use tlx_layout::{Layout, Shape};
        use tlx_value::Value;

        use super::super::EncModel;
        use crate::settings::Settings;

        let src =
            "---- MODULE InjectBatch ----\nEXTENDS Integers\nVARIABLES a, b\nInit == a = 0 /\\ b = 0\nNext == a' = a /\\ b' = b\n====\n";
        let base = Arc::new(tlx_testkit::spec::load(src, "INIT Init\nNEXT Next\n"));
        let wide_int = Shape::Int { lo: 0, hi: i64::MAX };
        let layout = Arc::new(Layout::new(vec![wide_int.clone(), wide_int]));
        assert_eq!(layout.words, 2);

        for (kind, expected) in
            [("drop", vec![vec![1u64, 2]]), ("dup", vec![vec![1, 2], vec![3, 4], vec![3, 4]]), ("stale", vec![vec![1, 2], vec![9, 8]])]
        {
            let settings = Settings::from_lookup(|k| match k {
                "TLX_NO_NATIVE" => Some("1".into()),
                "TLX_INJECT_MISMATCH" => Some(format!("{kind}:0")),
                _ => None,
            })
            .unwrap();
            let model = EncModel::new(base.clone(), layout.clone(), vec![], &settings);
            let pred = model.encode(&VState::new(vec![Value::Int(9), Value::Int(8)].into(), 1, 0)).unwrap();
            let mut batch = BatchLease::acquire(2);
            batch.push_slice(&[1, 2]);
            batch.push_slice(&[3, 4]);
            model.inject_successors(&pred, &mut batch);
            let got: Vec<Vec<u64>> = batch.iter().map(|w| w.to_vec()).collect();
            assert_eq!(got, expected, "inject kind {kind}");
        }
    }

    #[test]
    fn pending_emit_roots_survive_mid_action_value_store_gc() {
        use std::sync::Arc;

        use tlx_eval::model::State as VState;
        use tlx_layout::store::StoreRef;
        use tlx_layout::{Layout, Shape};
        use tlx_runtime::{GcEvent, Model, StoreGc};
        use tlx_value::Value;

        use super::super::EncModel;
        use crate::settings::Settings;

        // Branching action emitting 4 successors carrying `Shape::Ref` values.
        // Force a full value-store GC sweep after each emitted state (including
        // while states 1..4 are still un-emitted inside `PENDING_EMIT`) and
        // verify every un-emitted successor remains rooted and decodes cleanly.
        let src = r#"---- MODULE PendingEmitGc ----
EXTENDS Naturals, Sequences, TLC
VARIABLES bag, tag
K(i) == [id |-> i, log |-> <<i, 0..0>>]
Init == bag = (K(0) :> 0) /\ tag = 0
Next == tag = 0 /\ \E k \in 1..4 : bag' = bag @@ (K(k) :> k) /\ tag' = k
====
"#;
        let base = Arc::new(tlx_testkit::spec::load(src, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"));
        let store = StoreRef::new(4 * 1024 * 1024);
        let layout = Arc::new(Layout::new(vec![Shape::Ref(store.clone()), Shape::Int { lo: 0, hi: 4 }]));
        let settings = Settings::from_lookup(|k| match k {
            "TLX_VALUE_STORE" => Some("1".into()),
            "TLX_NATIVE_SYNC" => Some("1".into()),
            "TLX_JIT" => Some("0".into()),
            _ => None,
        })
        .unwrap();
        let model = EncModel::new(base, layout, vec![], &settings);
        let _gc_scope = model.enter_scope();
        let init_state = model
            .encode(&VState::new(
                vec![
                    Value::fcn_from_pairs(vec![(
                        Value::record(vec![
                            (tlx_value::Sym::new("id"), Value::Int(0)),
                            (tlx_value::Sym::new("log"), Value::tuple(vec![Value::Int(0), Value::Interval(0, 0)])),
                        ]),
                        Value::Int(0),
                    )])
                    .unwrap(),
                    Value::Int(0),
                ]
                .into(),
                1,
                0,
            ))
            .unwrap();

        let mut emitted = Vec::new();
        let mut gcs = 0usize;
        let mut saw_pending_roots = false;
        let ok = model
            .action_successors_gc(&init_state, 0, &mut |ev| match ev {
                GcEvent::Emit(st, _) => {
                    emitted.push(st);
                    // Trigger an immediate GC sweep mid-action while remaining
                    // successors are still held in `PENDING_EMIT`.
                    let mut thread_roots = Vec::new();
                    model.take_thread_roots(&mut thread_roots);
                    if !thread_roots.is_empty() {
                        saw_pending_roots = true;
                    }
                    model
                        .collect(&mut |mark| {
                            model.mark_state(&init_state, mark);
                            for s in &emitted {
                                model.mark_state(s, mark);
                            }
                            for &h in &thread_roots {
                                mark(h);
                            }
                            Ok(())
                        })
                        .expect("mid-action GC must succeed");
                    gcs += 1;
                    true
                }
                GcEvent::Collect { .. } => {
                    let mut thread_roots = Vec::new();
                    model.take_thread_roots(&mut thread_roots);
                    model
                        .collect(&mut |mark| {
                            model.mark_state(&init_state, mark);
                            for s in &emitted {
                                model.mark_state(s, mark);
                            }
                            for &h in &thread_roots {
                                mark(h);
                            }
                            Ok(())
                        })
                        .expect("StoreFull GC must succeed");
                    true
                }
            })
            .expect("action_successors_gc must succeed");
        assert!(ok);
        assert_eq!(emitted.len(), 4);
        assert_eq!(gcs, 4);
        assert!(saw_pending_roots, "un-emitted states must be rooted in PENDING_EMIT");
        // Verify every emitted state decodes cleanly with zero stale-handle panics.
        let mut tags: Vec<Value> = emitted.iter().map(|s| model.values(s)[1].clone()).collect();
        tags.sort();
        assert_eq!(tags, vec![Value::Int(1), Value::Int(2), Value::Int(3), Value::Int(4)]);
    }

    #[test]
    fn pending_emit_store_full_retry_keeps_failed_and_remaining_states_rooted() {
        use std::sync::Arc;

        use tlx_eval::model::State as VState;
        use tlx_layout::store::StoreRef;
        use tlx_layout::{Layout, Shape};
        use tlx_runtime::{GcEvent, Model, StoreGc};
        use tlx_value::Value;

        use super::super::EncModel;
        use crate::settings::Settings;

        // Branching action emitting 4 Ref-bearing states with a compiled VIEW
        // that also allocates into the value store during `finish_words`.
        // After state 0 is emitted, we fill the store with unreachable garbage
        // until the budget is exhausted so state 1's `finish_words` genuinely
        // hits `StoreFull`, triggers `GcEvent::Collect`, sweeps the garbage
        // while keeping states 1..4 rooted in `PENDING_EMIT`, and retries cleanly.
        let src = r#"---- MODULE PendingEmitStoreFull ----
EXTENDS Naturals, Sequences, TLC
VARIABLES bag, tag
K(i) == [id |-> i, log |-> <<i, 0..0>>]
Init == bag = (K(0) :> 0) /\ tag = 0
Next == tag = 0 /\ \E k \in 1..4 : bag' = bag @@ (K(k) :> k) /\ tag' = k
V == bag @@ (K(100 + tag) :> tag)
====
"#;
        let base = Arc::new(tlx_testkit::spec::load(src, "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n"));
        let store = StoreRef::new(64 * 1024);
        let view_def = super::super::super::speculate::view_def(&base).expect("VIEW def");
        let layout = Arc::new(Layout::new(vec![Shape::Ref(store.clone()), Shape::Int { lo: 0, hi: 4 }]));
        let settings = Settings::from_lookup(|k| match k {
            "TLX_VALUE_STORE" => Some("1".into()),
            "TLX_NATIVE_SYNC" => Some("1".into()),
            "TLX_JIT" => Some("0".into()),
            _ => None,
        })
        .unwrap();
        let model = EncModel::new(base, layout, vec![(view_def, Shape::Ref(store.clone()))], &settings);
        let _gc_scope = model.enter_scope();
        let init_state = model
            .encode(&VState::new(
                vec![
                    Value::fcn_from_pairs(vec![(
                        Value::record(vec![
                            (tlx_value::Sym::new("id"), Value::Int(0)),
                            (tlx_value::Sym::new("log"), Value::tuple(vec![Value::Int(0), Value::Interval(0, 0)])),
                        ]),
                        Value::Int(0),
                    )])
                    .unwrap(),
                    Value::Int(0),
                ]
                .into(),
                1,
                0,
            ))
            .unwrap();

        let mut emitted = Vec::new();
        let mut collect_calls = 0usize;
        let mut filled_garbage = false;
        let ok = model
            .action_successors_gc(&init_state, 0, &mut |ev| match ev {
                GcEvent::Emit(st, _) => {
                    emitted.push(st);
                    if !filled_garbage {
                        filled_garbage = true;
                        // Fill the store to its budget with unrooted garbage so
                        // the very next state's `finish_words` VIEW hits StoreFull.
                        let mut n = 10_000i64;
                        while store
                            .freeze(&Value::fcn_from_pairs(vec![(Value::Int(n), Value::tuple(vec![Value::Int(n); 16]))]).unwrap())
                            .is_ok()
                        {
                            n += 1;
                        }
                    }
                    true
                }
                GcEvent::Collect { .. } => {
                    collect_calls += 1;
                    let mut thread_roots = Vec::new();
                    model.take_thread_roots(&mut thread_roots);
                    assert_eq!(
                        thread_roots.len(),
                        4 - emitted.len(),
                        "PENDING_EMIT must root the failed state plus all remaining un-emitted states"
                    );
                    model
                        .collect(&mut |mark| {
                            model.mark_state(&init_state, mark);
                            for s in &emitted {
                                model.mark_state(s, mark);
                            }
                            for &h in &thread_roots {
                                mark(h);
                            }
                            Ok(())
                        })
                        .expect("StoreFull GC must succeed");
                    true
                }
            })
            .expect("action_successors_gc must recover from mid-action StoreFull");
        assert!(ok);
        assert!(collect_calls >= 1, "expected mid-action StoreFull GcEvent::Collect");
        assert_eq!(emitted.len(), 4);
        let mut tags: Vec<Value> = emitted.iter().map(|s| model.values(s)[1].clone()).collect();
        tags.sort();
        assert_eq!(tags, vec![Value::Int(1), Value::Int(2), Value::Int(3), Value::Int(4)]);
    }

    #[test]
    fn shape_width_perturbation_zero_one_four_eight_words_across_backends() {
        use std::sync::Arc;

        use tlx_layout::{Layout, Shape};
        use tlx_runtime::{explore, Options, Outcome};

        use super::super::EncModel;
        use crate::settings::Settings;

        struct Case {
            name: &'static str,
            src: &'static str,
            layout: Vec<Shape>,
            expected_words: usize,
            min_distinct: u64,
        }

        let cases = [
            Case {
                name: "0-word",
                src: "---- MODULE ZeroWord ----\nVARIABLE x\nInit == x = <<>>\nNext == x' = <<>> \\/ x' = <<>>\n====\n",
                layout: vec![Shape::Tuple(Arc::from(vec![]))],
                expected_words: 0,
                min_distinct: 1,
            },
            Case {
                name: "1-word",
                src: "---- MODULE OneWord ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4 \\/ x' = x\n====\n",
                layout: vec![Shape::Int { lo: 0, hi: 3 }],
                expected_words: 1,
                min_distinct: 4,
            },
            Case {
                name: "4-var-packed-1-word",
                src: "---- MODULE FourVarPacked ----\nEXTENDS Naturals\nVARIABLES a, b, c, d\nInit == a = 0 /\\ b = 0 /\\ c = 0 /\\ d = 0\nNext == \\E k \\in {0, 1} : /\\ a' = (a + 1) % 3\n                           /\\ b' = (b + k) % 3\n                           /\\ c' = (c + 1) % 2\n                           /\\ d' = (a + b + c + k) % 4\n====\n",
                layout: vec![Shape::Int { lo: 0, hi: 3 }; 4],
                expected_words: 1,
                min_distinct: 10,
            },
            Case {
                name: "4-word-inline-max",
                src: "---- MODULE FourWord ----\nEXTENDS Naturals\nVARIABLES a, b, c, d\nInit == a = 0 /\\ b = 0 /\\ c = 0 /\\ d = 0\nNext == \\E k \\in {0, 1} : /\\ a' = (a + 1) % 3\n                           /\\ b' = (b + k) % 3\n                           /\\ c' = (c + 1) % 2\n                           /\\ d' = (a + b + c + k) % 4\n====\n",
                layout: vec![Shape::Int { lo: 0, hi: i64::MAX }; 4],
                expected_words: 4,
                min_distinct: 10,
            },
            Case {
                name: "8-word-heap",
                src: "---- MODULE EightWord ----\nEXTENDS Naturals\nVARIABLES v0, v1, v2, v3, v4, v5, v6, v7\nInit == v0 = 0 /\\ v1 = 0 /\\ v2 = 0 /\\ v3 = 0 /\\ v4 = 0 /\\ v5 = 0 /\\ v6 = 0 /\\ v7 = 0\nNext == \\E k \\in {0, 1} : /\\ v0' = (v0 + 1) % 3\n                           /\\ v1' = (v1 + k) % 3\n                           /\\ v2' = (v2 + 1) % 2\n                           /\\ v3' = v0\n                           /\\ v4' = v1\n                           /\\ v5' = v2\n                           /\\ v6' = (v0 + v1 + k) % 5\n                           /\\ v7' = (v2 + v6) % 5\n====\n",
                layout: vec![Shape::Int { lo: 0, hi: i64::MAX }; 8],
                expected_words: 8,
                min_distinct: 10,
            },
        ];

        let backends: Vec<(&'static str, Settings)> = {
            let c_settings = Settings::from_lookup(|k| match k {
                "TLX_JIT" => Some("0".into()),
                "TLX_NATIVE_SYNC" | "TLX_PARANOID" => Some("1".into()),
                _ => None,
            })
            .unwrap();
            let ir_settings = Settings::from_lookup(|k| match k {
                "TLX_NO_NATIVE" | "TLX_PARANOID" => Some("1".into()),
                _ => None,
            })
            .unwrap();
            #[cfg(feature = "jit")]
            {
                let jit_settings = Settings::from_lookup(|k| match k {
                    "TLX_JIT" => Some("only".into()),
                    "TLX_PARANOID" => Some("1".into()),
                    _ => None,
                })
                .unwrap();
                vec![("c-paranoid", c_settings), ("ir-paranoid", ir_settings), ("jit-paranoid", jit_settings)]
            }
            #[cfg(not(feature = "jit"))]
            {
                vec![("c-paranoid", c_settings), ("ir-paranoid", ir_settings)]
            }
        };

        for case in &cases {
            let base = Arc::new(tlx_testkit::spec::load(case.src, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"));
            let layout = Arc::new(Layout::new(case.layout.clone()));
            assert_eq!(layout.words, case.expected_words, "{}", case.name);
            let interp = explore(&*base, &Options { check_deadlock: false, ..Default::default() });
            assert_eq!(interp.outcome, Outcome::Ok, "{} interp", case.name);
            assert!(interp.stats.distinct >= case.min_distinct, "{} interp distinct={}", case.name, interp.stats.distinct);
            assert!(interp.stats.generated > interp.stats.distinct, "{} must emit branching/duplicate states", case.name);

            for (backend, settings) in &backends {
                let model = EncModel::new(base.clone(), layout.clone(), vec![], settings);
                let rep = explore(&model, &Options { check_deadlock: false, ..Default::default() });
                assert_eq!(rep.outcome, Outcome::Ok, "{} on {backend}", case.name);
                assert_eq!(rep.stats.distinct, interp.stats.distinct, "{} distinct on {backend}", case.name);
                assert_eq!(rep.stats.generated, interp.stats.generated, "{} generated on {backend}", case.name);
                assert_eq!(rep.stats.depth, interp.stats.depth, "{} depth on {backend}", case.name);
            }
        }

        // Verify a 12-variable narrow scalar/bitset state packs into 1 word and hits
        // StateWords inline storage (zero heap allocation per state).
        let mut vars12 = vec![Shape::Bool; 4];
        let mut atoms = vec![tlx_value::Value::model_value("a"), tlx_value::Value::model_value("b"), tlx_value::Value::model_value("c")];
        atoms.sort();
        vars12.extend(std::iter::repeat_n(Shape::Atom(atoms.into()), 4));
        vars12.extend(std::iter::repeat_n(Shape::Int { lo: -2, hi: 5 }, 4));
        let l12 = Layout::new(vars12);
        assert_eq!(l12.words, 1);
        let sw12 = StateWords::from_slice(&[0u64; 1]);
        assert!(sw12.is_inline(), "12-variable packed state must stay inline in StateWords");
    }
}

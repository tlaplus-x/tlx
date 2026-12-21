//! Frame storage, word-copy helpers, and thread-local buffer pooling for
//! `exec::fast`.
//!
//! Pooled frames and next-state buffers scrub all boxed [`Value`] slots on
//! every return path (including errors and unwinding), cap retained backing
//! capacity per worker thread at [`MAX_TLS_POOL_BYTES`], and participate in
//! `tlx_runtime::cache_mem` Stage 1 pressure relief.

use std::cell::RefCell;

use tlx_value::Value;

/// Maximum retained backing capacity per worker-thread buffer pool (`256 KiB`,
/// matching `FactorScratch::MAX_SCRATCH_POOL_BYTES`).
pub(super) const MAX_TLS_POOL_BYTES: usize = 256 * 1024;

/// Maximum callee frames or nested `ENABLED` next-state buffers retained per
/// pooled [`Bufs`].
const MAX_POOLED_FRAMES: usize = 64;

/// Location of an encoded value: a word offset in the current frame, the
/// current state or the next state (the top two bits select the space).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Loc(pub(super) u32);

pub(super) const SPACE_SHIFT: u32 = 30;
const OFF_MASK: u32 = (1 << SPACE_SHIFT) - 1;
pub(super) const SP_FRAME: u32 = 0;
pub(super) const SP_S0: u32 = 1;
pub(super) const SP_S1: u32 = 2;
pub(super) const SP_CONST: u32 = 3;

impl Loc {
    pub(super) fn frame(off: usize) -> Loc {
        Loc(off as u32)
    }

    pub(super) fn s0(off: usize) -> Loc {
        Loc((SP_S0 << SPACE_SHIFT) | off as u32)
    }

    pub(super) fn s1(off: usize) -> Loc {
        Loc((SP_S1 << SPACE_SHIFT) | off as u32)
    }

    pub(super) fn cnst(off: usize) -> Loc {
        Loc((SP_CONST << SPACE_SHIFT) | off as u32)
    }

    pub(super) fn off(self) -> usize {
        (self.0 & OFF_MASK) as usize
    }

    pub(super) fn space(self) -> u32 {
        self.0 >> SPACE_SHIFT
    }

    /// The same space, `k` words further.
    pub(super) fn plus(self, k: usize) -> Loc {
        Loc(self.0 + k as u32)
    }
}

/// Locals of one activation: encoded temps and scratch slots (`w`),
/// boolean / integer temps (`iv`), boxed temps (`vv`).
#[derive(Default)]
pub(crate) struct Frame {
    pub(super) w: Vec<u64>,
    pub(super) iv: Vec<i64>,
    pub(super) vv: Vec<Option<Value>>,
}

/// Sizes of a function's frame.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct FrameSize {
    pub(super) words: usize,
    pub(super) ints: usize,
    pub(super) vals: usize,
}

#[inline]
fn vec_bytes<T>(v: &Vec<T>) -> usize {
    v.capacity().saturating_mul(std::mem::size_of::<T>())
}

#[inline]
fn trim_vec_bytes<T>(v: &mut Vec<T>, max_bytes: usize) {
    if vec_bytes(v) > max_bytes {
        *v = Vec::new();
    }
}

impl Frame {
    /// Make room for a frame of size `s` (stale contents are never read:
    /// a temp or slot is written before it is read).
    pub(super) fn fit(&mut self, s: FrameSize) {
        if self.w.len() < s.words {
            self.w.resize(s.words, 0);
        }
        if self.iv.len() < s.ints {
            self.iv.resize(s.ints, 0);
        }
        if self.vv.len() < s.vals {
            self.vv.resize(s.vals, None);
        }
    }

    /// Heap backing bytes currently held by this frame's slot vectors.
    #[inline]
    pub(super) fn retained_bytes(&self) -> usize {
        vec_bytes(&self.w).saturating_add(vec_bytes(&self.iv)).saturating_add(vec_bytes(&self.vv))
    }

    /// Drop every boxed [`Value`] held in `vv` and release outlier vector
    /// capacities above [`MAX_TLS_POOL_BYTES`].
    #[inline]
    pub(super) fn clear_values(&mut self) {
        self.vv.clear();
        if self.retained_bytes() > MAX_TLS_POOL_BYTES {
            trim_vec_bytes(&mut self.w, MAX_TLS_POOL_BYTES / 4);
            trim_vec_bytes(&mut self.iv, MAX_TLS_POOL_BYTES / 4);
            trim_vec_bytes(&mut self.vv, MAX_TLS_POOL_BYTES / 4);
        }
    }
}

/// `dst.copy_from_slice(src)`, without a call to memcpy for the short
/// copies that make most of them (encodings of a few words).
#[inline(always)]
pub(crate) fn copy_words(dst: &mut [u64], src: &[u64]) {
    macro_rules! fixed {
        ($n:literal) => {{
            let s: [u64; $n] = src[..$n].try_into().expect("length checked");
            dst[..$n].copy_from_slice(&s);
        }};
    }
    match dst.len() {
        0 => {}
        1 => dst[0] = src[0],
        2 => fixed!(2),
        3 => fixed!(3),
        4 => fixed!(4),
        5 => fixed!(5),
        6 => fixed!(6),
        7 => fixed!(7),
        8 => fixed!(8),
        _ => dst.copy_from_slice(src),
    }
}

/// `w.copy_within(from..from + n, to)`, without a call to memmove for
/// short copies.
#[inline(always)]
pub(crate) fn move_words(w: &mut [u64], from: usize, n: usize, to: usize) {
    if from == to {
        return;
    }
    if n <= 4 && (from + n <= to || to + n <= from) {
        let (lo, hi, rev) = if from < to { (from, to, false) } else { (to, from, true) };
        let (a, b) = w.split_at_mut(hi);
        if rev {
            copy_words(&mut a[lo..lo + n], &b[..n]);
        } else {
            copy_words(&mut b[..n], &a[lo..lo + n]);
        }
        return;
    }
    w.copy_within(from..from + n, to);
}

/// Prepare a reusable next-state buffer `s1` for `layout`: resize to
/// `layout.words` and clear every packed word so stale padding bits from an
/// earlier equal-width layout can never leak into masked `BitPos::insert`
/// writes.
#[inline]
pub(super) fn prep_s1(s1: &mut Vec<u64>, layout: &tlx_layout::Layout) {
    if s1.len() != layout.words {
        s1.clear();
        s1.resize(layout.words, 0);
    } else {
        for &(w, _) in layout.bit_words() {
            s1[w] = 0;
        }
    }
}

/// Next-state buffers of `ENABLED` (encoded words, assigned flags,
/// decoded values).
pub(super) type SpareS1 = (Vec<u64>, Vec<bool>, Vec<Option<Value>>);

#[inline]
fn scrub_spare_s1(sp: &mut SpareS1) {
    sp.1.fill(false);
    sp.2.clear();
}

#[inline]
fn spare_s1_bytes(sp: &SpareS1) -> usize {
    vec_bytes(&sp.0).saturating_add(vec_bytes(&sp.1)).saturating_add(vec_bytes(&sp.2))
}

/// Clear boxed values in a callee [`Frame`] immediately and return it to
/// `pool` if within budget.
#[inline]
pub(super) fn recycle_callee_frame(pool: &mut Vec<Frame>, mut fr: Frame) {
    fr.clear_values();
    let bytes = fr.retained_bytes();
    if bytes > 0 && pool.len() < MAX_POOLED_FRAMES && bytes <= MAX_TLS_POOL_BYTES {
        pool.push(fr);
    }
}

/// Clear boxed values and assignment flags in a nested `ENABLED` next-state
/// buffer immediately and return it to `spare_s1` if within budget.
#[inline]
pub(super) fn recycle_spare_s1(spare_s1: &mut Vec<SpareS1>, mut sp: SpareS1) {
    scrub_spare_s1(&mut sp);
    let bytes = spare_s1_bytes(&sp);
    if bytes > 0 && spare_s1.len() < MAX_POOLED_FRAMES && bytes <= MAX_TLS_POOL_BYTES {
        spare_s1.push(sp);
    }
}

/// Buffers reused across runs on a thread.
#[derive(Default)]
pub(super) struct Bufs {
    pub(super) fr: Frame,
    pub(super) pool: Vec<Frame>,
    pub(super) s1: Vec<u64>,
    pub(super) assigned: Vec<bool>,
    pub(super) s1_dec: Vec<Option<Value>>,
    pub(super) counts: Vec<u64>,
    pub(super) spare_s1: Vec<SpareS1>,
}

impl Bufs {
    pub(super) fn retained_bytes(&self) -> usize {
        let mut total = self
            .fr
            .retained_bytes()
            .saturating_add(vec_bytes(&self.pool))
            .saturating_add(vec_bytes(&self.s1))
            .saturating_add(vec_bytes(&self.assigned))
            .saturating_add(vec_bytes(&self.s1_dec))
            .saturating_add(vec_bytes(&self.counts))
            .saturating_add(vec_bytes(&self.spare_s1));
        for fr in &self.pool {
            total = total.saturating_add(fr.retained_bytes());
        }
        for sp in &self.spare_s1 {
            total = total.saturating_add(spare_s1_bytes(sp));
        }
        total
    }

    /// Drop every boxed [`Value`] and reset per-run flags before returning to
    /// TLS, trimming oversized outlier sub-buffers.
    fn scrub_for_pool(&mut self) {
        self.fr.clear_values();
        for fr in &mut self.pool {
            fr.clear_values();
        }
        self.assigned.fill(false);
        self.s1_dec.clear();
        self.counts.clear();
        for sp in &mut self.spare_s1 {
            scrub_spare_s1(sp);
        }
        while self.pool.len() > MAX_POOLED_FRAMES {
            self.pool.pop();
        }
        while !self.pool.is_empty() && self.retained_bytes() > MAX_TLS_POOL_BYTES {
            self.pool.pop();
        }
        while !self.spare_s1.is_empty() && self.retained_bytes() > MAX_TLS_POOL_BYTES {
            self.spare_s1.pop();
        }
        if self.retained_bytes() > MAX_TLS_POOL_BYTES {
            trim_vec_bytes(&mut self.s1, MAX_TLS_POOL_BYTES / 4);
            trim_vec_bytes(&mut self.assigned, MAX_TLS_POOL_BYTES / 4);
            trim_vec_bytes(&mut self.s1_dec, MAX_TLS_POOL_BYTES / 4);
            trim_vec_bytes(&mut self.counts, MAX_TLS_POOL_BYTES / 4);
            if self.pool.is_empty() {
                self.pool = Vec::new();
            }
            if self.spare_s1.is_empty() {
                self.spare_s1 = Vec::new();
            }
        }
    }
}

/// Which thread-local pool owns an [`super::Fx`]'s buffers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BufKind {
    Main,
    Composition,
}

#[derive(Default)]
struct BufPoolState {
    epoch: u64,
    marked: bool,
    bufs: Vec<Bufs>,
    retained_bytes: usize,
}

impl BufPoolState {
    const fn new() -> Self {
        Self { epoch: 0, marked: false, bufs: Vec::new(), retained_bytes: 0 }
    }

    #[inline]
    fn sync_epoch(&mut self) {
        let cur = tlx_runtime::cache_mem::epoch();
        if self.epoch != cur {
            self.bufs.clear();
            self.bufs.shrink_to_fit();
            self.retained_bytes = 0;
            self.marked = false;
            self.epoch = cur;
        }
    }

    #[inline]
    fn acquire(&mut self) -> Bufs {
        self.sync_epoch();
        match self.bufs.pop() {
            Some(b) => {
                self.retained_bytes = self.retained_bytes.saturating_sub(b.retained_bytes());
                b
            }
            None => Bufs::default(),
        }
    }

    #[inline]
    fn release(&mut self, mut b: Bufs) {
        b.scrub_for_pool();
        self.sync_epoch();
        let bytes = b.retained_bytes();
        if bytes == 0 || self.retained_bytes.saturating_add(bytes) > MAX_TLS_POOL_BYTES {
            return;
        }
        if !self.marked {
            self.marked = true;
            tlx_runtime::cache_mem::mark_populated();
        }
        self.retained_bytes = self.retained_bytes.saturating_add(bytes);
        self.bufs.push(b);
    }
}

thread_local! {
    static BUFS: RefCell<BufPoolState> = const { RefCell::new(BufPoolState::new()) };
    // Composition borrows its parent's temp frame, so keep its partial-state
    // buffers separate from ordinary function frames.
    static COMPOSITION_BUFS: RefCell<BufPoolState> = const { RefCell::new(BufPoolState::new()) };
}

#[inline]
pub(super) fn acquire_bufs(kind: BufKind) -> Bufs {
    let cell = match kind {
        BufKind::Main => &BUFS,
        BufKind::Composition => &COMPOSITION_BUFS,
    };
    cell.with(|b| b.borrow_mut().acquire())
}

#[inline]
pub(super) fn release_bufs(kind: BufKind, b: Bufs) {
    let cell = match kind {
        BufKind::Main => &BUFS,
        BufKind::Composition => &COMPOSITION_BUFS,
    };
    // Use `try_with` because `release_bufs` runs from `Fx::drop`, which may
    // execute during thread-local destruction.
    let _ = cell.try_with(|pool| {
        if let Ok(mut pool) = pool.try_borrow_mut() {
            pool.release(b);
        }
    });
}

#[cfg(test)]
pub(super) fn pool_stats(kind: BufKind) -> (usize, usize) {
    let cell = match kind {
        BufKind::Main => &BUFS,
        BufKind::Composition => &COMPOSITION_BUFS,
    };
    cell.with(|b| {
        let b = b.borrow();
        (b.bufs.len(), b.retained_bytes)
    })
}

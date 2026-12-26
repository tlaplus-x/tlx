//! Two-level radix page table for monotonic `Store` node indices and sparse
//! checkpoint-restore compaction.
//!
//! Inherits `#![forbid(unsafe_code)]` from the parent `store` module.
//!
//! Geometry:
//! - `PAGE = 256` nodes/page (~20 KiB per active dense page),
//! - `DIR = 4096` pages per L2 directory (32 KiB inline `dir0` covers the first
//!   1,048,576 nodes in one indirection),
//! - `ROOT = 16384` L1 directories (`2^34` = 17.18 billion monotonic indices,
//!   fitting within 45 handle bits).
//!
//! Miri initializes every `OnceLock` in the radix table one at a time, so under
//! `cfg!(miri)` the directory grid shrinks to 16×16 (`MAX_NODES = 65,536`);
//! handle packing (`INDEX_SHIFT`) and native geometry are unaffected.
//!
//! Sealed pages with at most `SPARSE_PAGE_MAX` (`PAGE / 2`) survivors compact
//! to `Page::Sparse` during sweep/restore, and sealed overflow directories with
//! at most `SPARSE_DIR_MAX` (`DIR / 8`) live pages compact to `Dir::Sparse`,
//! keeping retained storage proportional to live survivors and accurately
//! accounted against `budget`.

use std::sync::OnceLock;

use super::Node;

pub(super) const PAGE_BITS: u32 = 8;
pub(super) const PAGE: usize = 1 << PAGE_BITS;
pub(super) const DIR_BITS: u32 = if cfg!(miri) { 4 } else { 12 };
pub(super) const DIR: usize = 1 << DIR_BITS;
pub(super) const ROOT_BITS: u32 = if cfg!(miri) { 4 } else { 14 };
pub(super) const ROOT: usize = 1 << ROOT_BITS;
pub(super) const MAX_NODES: u64 = (ROOT as u64) * (DIR as u64) * (PAGE as u64);

/// Maximum live nodes in a sealed page before keeping it as `Page::Dense`.
pub(super) const SPARSE_PAGE_MAX: usize = PAGE / 2;
/// Maximum live pages in a sealed overflow directory before keeping `Dir::Dense`.
pub(super) const SPARSE_DIR_MAX: usize = DIR / 8;

/// Provisional per-node slot charge used only while single-threaded snapshot
/// restoration populates one page before `compact_restored_page` settles its
/// final `Page::Dense` or `Page::Sparse` backing charge.
pub(super) const RESTORE_PROVISIONAL_SLOT: usize = std::mem::size_of::<(u16, Node)>();

const _: () = {
    assert!(PAGE.is_power_of_two() && PAGE.is_multiple_of(64));
    assert!(PAGE <= u16::MAX as usize);
    assert!(DIR.is_power_of_two() && DIR <= u16::MAX as usize);
    assert!(ROOT.is_power_of_two() && ROOT > 1);
    // Compacting a dense page/dir to sparse must never increase backing bytes.
    assert!(
        std::mem::size_of::<Page>() + SPARSE_PAGE_MAX * std::mem::size_of::<(u16, Node)>() <= PAGE * std::mem::size_of::<OnceLock<Node>>()
    );
    assert!(
        std::mem::size_of::<Dir>() + SPARSE_DIR_MAX * std::mem::size_of::<(u16, Box<Page>)>()
            <= DIR * std::mem::size_of::<OnceLock<Box<Page>>>()
    );
    assert!(RESTORE_PROVISIONAL_SLOT <= std::mem::size_of::<OnceLock<Node>>());
};

/// One page of up to `PAGE` node slots: active/dense pages use direct O(1)
/// indexing, while sealed sparse pages compact to sorted `(slot, Node)` pairs
/// so sparse survivors never retain empty 20 KiB pages outside the budget.
pub(super) enum Page {
    Dense(Box<[OnceLock<Node>]>),
    Sparse(Box<[(u16, Node)]>),
}

impl Page {
    pub(super) fn new_dense() -> Box<Page> {
        Box::new(Page::Dense((0..PAGE).map(|_| OnceLock::new()).collect()))
    }

    #[inline]
    pub(super) fn get(&self, s: usize) -> Option<&Node> {
        match self {
            Page::Dense(slots) => slots.get(s)?.get(),
            Page::Sparse(entries) => {
                let key = s as u16;
                entries.binary_search_by_key(&key, |&(k, _)| k).ok().map(|i| &entries[i].1)
            }
        }
    }

    pub(super) fn for_each_live(&self, mut f: impl FnMut(usize, &Node)) {
        match self {
            Page::Dense(slots) => {
                for (s, slot) in slots.iter().enumerate() {
                    if let Some(node) = slot.get() {
                        f(s, node);
                    }
                }
            }
            Page::Sparse(entries) => {
                for &(s, ref node) in entries.iter() {
                    f(s as usize, node);
                }
            }
        }
    }

    pub(super) fn live_count(&self) -> usize {
        match self {
            Page::Dense(slots) => slots.iter().filter(|s| s.get().is_some()).count(),
            Page::Sparse(entries) => entries.len(),
        }
    }

    #[inline]
    pub(super) const fn dense_backing_bytes() -> usize {
        PAGE * std::mem::size_of::<OnceLock<Node>>()
    }

    #[inline]
    pub(super) fn sparse_backing_bytes(len: usize) -> usize {
        std::mem::size_of::<Page>() + len * std::mem::size_of::<(u16, Node)>()
    }

    /// Unified backing-storage charge (excluding child payloads):
    /// - `Page::Dense`: charges the full `PAGE`-slot backing array allocated by
    ///   `Page::new_dense()` (both active tail and sealed dense pages).
    /// - `Page::Sparse`: charges the `Page` header plus compacted entries.
    pub(super) fn backing_bytes(&self) -> usize {
        match self {
            Page::Dense(_) => Self::dense_backing_bytes(),
            Page::Sparse(entries) => Self::sparse_backing_bytes(entries.len()),
        }
    }
}

/// One overflow L2 directory (`d >= 1`): dense while active or well-populated,
/// compacted to sorted `(page_offset, Box<Page>)` pairs when sealed and sparse.
pub(super) enum Dir {
    Dense(Box<[OnceLock<Box<Page>>]>),
    Sparse(Box<[(u16, Box<Page>)]>),
}

impl Dir {
    pub(super) fn new_dense() -> Box<Dir> {
        Box::new(Dir::Dense((0..DIR).map(|_| OnceLock::new()).collect()))
    }

    #[inline]
    pub(super) fn get_page(&self, p: usize) -> Option<&Page> {
        match self {
            Dir::Dense(slots) => slots.get(p)?.get().map(|b| &**b),
            Dir::Sparse(entries) => {
                let key = p as u16;
                entries.binary_search_by_key(&key, |&(k, _)| k).ok().map(|i| &*entries[i].1)
            }
        }
    }

    pub(super) fn for_each_page(&self, mut f: impl FnMut(usize, &Page)) {
        match self {
            Dir::Dense(slots) => {
                for (p, slot) in slots.iter().enumerate() {
                    if let Some(page) = slot.get() {
                        f(p, page);
                    }
                }
            }
            Dir::Sparse(entries) => {
                for &(p, ref page) in entries.iter() {
                    f(p as usize, page);
                }
            }
        }
    }

    pub(super) fn backing_bytes(&self) -> usize {
        match self {
            Dir::Dense(slots) => slots.len() * std::mem::size_of::<OnceLock<Box<Page>>>(),
            Dir::Sparse(entries) => std::mem::size_of::<Dir>() + entries.len() * std::mem::size_of::<(u16, Box<Page>)>(),
        }
    }
}

type RootDir = Box<[OnceLock<Box<Page>>]>;
type OverflowDirs = Box<[OnceLock<Box<Dir>>]>;

/// Two-level radix page table protected by `Store::table`, with directory 0
/// (`dir0`, 32 KiB covering the first 1,048,576 nodes) stored inline for
/// single-indirection lookups on the common path and overflow directories
/// allocated lazily.
pub(super) struct Pages {
    pub(super) dir0: RootDir,
    pub(super) dirs: OnceLock<OverflowDirs>,
}

impl Pages {
    pub(super) fn new() -> Pages {
        Pages { dir0: (0..DIR).map(|_| OnceLock::new()).collect(), dirs: OnceLock::new() }
    }

    #[inline]
    pub(super) fn get_index(&self, i: u64) -> Option<&Node> {
        let page_idx = i >> PAGE_BITS;
        let s = (i as usize) & (PAGE - 1);
        if page_idx < DIR as u64 {
            return self.dir0[page_idx as usize].get()?.get(s);
        }
        let d = (page_idx >> DIR_BITS) as usize;
        let p = (page_idx as usize) & (DIR - 1);
        self.dirs.get()?.get(d - 1)?.get()?.get_page(p)?.get(s)
    }

    pub(super) fn has_overflow_dir(&self, d: usize) -> bool {
        self.dirs.get().and_then(|ds| ds.get(d - 1)).is_some_and(|s| s.get().is_some())
    }

    pub(super) fn init_overflow_dir(&self, d: usize) -> bool {
        let dirs = self.dirs.get_or_init(|| (1..ROOT).map(|_| OnceLock::new()).collect());
        let Some(slot) = dirs.get(d - 1) else { return false };
        slot.set(Dir::new_dense()).is_ok()
    }

    #[inline]
    pub(super) fn has_page(&self, page_idx: u64) -> bool {
        if page_idx < DIR as u64 {
            return self.dir0[page_idx as usize].get().is_some();
        }
        let d = (page_idx >> DIR_BITS) as usize;
        let p = (page_idx as usize) & (DIR - 1);
        self.dirs.get().and_then(|ds| ds.get(d - 1)).and_then(|ds| ds.get()).is_some_and(|dir| match &**dir {
            Dir::Dense(slots) => slots.get(p).is_some_and(|s| s.get().is_some()),
            Dir::Sparse(_) => false,
        })
    }

    pub(super) fn init_dense_page(&self, page_idx: u64) -> bool {
        if page_idx < DIR as u64 {
            return self.dir0[page_idx as usize].set(Page::new_dense()).is_ok();
        }
        let d = (page_idx >> DIR_BITS) as usize;
        let p = (page_idx as usize) & (DIR - 1);
        let Some(dir) = self.dirs.get().and_then(|ds| ds.get(d - 1)).and_then(|ds| ds.get()) else {
            return false;
        };
        let Dir::Dense(slots) = &**dir else {
            unreachable!("value store: writing into sealed sparse directory {d}");
        };
        slots.get(p).is_some_and(|slot| slot.set(Page::new_dense()).is_ok())
    }

    #[inline]
    pub(super) fn get_dense_page(&self, i: u64) -> Option<&[OnceLock<Node>]> {
        let page_idx = i >> PAGE_BITS;
        let page = if page_idx < DIR as u64 {
            self.dir0[page_idx as usize].get()?
        } else {
            let d = (page_idx >> DIR_BITS) as usize;
            let p = (page_idx as usize) & (DIR - 1);
            let dir = self.dirs.get()?.get(d - 1)?.get()?;
            let Dir::Dense(slots) = &**dir else {
                unreachable!("value store: writing into sealed sparse directory {d}");
            };
            slots.get(p)?.get()?
        };
        let Page::Dense(slots) = &**page else {
            unreachable!("value store: writing into sealed sparse page {page_idx}");
        };
        Some(slots)
    }

    pub(super) fn get_or_init_page(&self, i: u64) -> Option<&[OnceLock<Node>]> {
        let page_idx = i >> PAGE_BITS;
        let page = if page_idx < DIR as u64 {
            self.dir0[page_idx as usize].get_or_init(Page::new_dense)
        } else {
            let d = (page_idx >> DIR_BITS) as usize;
            let p = (page_idx as usize) & (DIR - 1);
            let dirs = self.dirs.get_or_init(|| (1..ROOT).map(|_| OnceLock::new()).collect());
            let dir_slot = dirs.get(d - 1)?;
            let dir = dir_slot.get_or_init(Dir::new_dense);
            let Dir::Dense(slots) = &**dir else {
                unreachable!("value store: writing into sealed sparse directory {d}");
            };
            slots[p].get_or_init(Page::new_dense)
        };
        let Page::Dense(slots) = &**page else {
            unreachable!("value store: writing into sealed sparse page {page_idx}");
        };
        Some(slots)
    }

    pub(super) fn for_each_page(&self, mut f: impl FnMut(u64, &Page)) {
        for (p, slot) in self.dir0.iter().enumerate() {
            if let Some(page) = slot.get() {
                f(p as u64, page);
            }
        }
        if let Some(dirs) = self.dirs.get() {
            for (i, dir_slot) in dirs.iter().enumerate() {
                let Some(dir) = dir_slot.get() else { continue };
                let d_base = ((i + 1) as u64) << DIR_BITS;
                dir.for_each_page(|p, page| f(d_base | (p as u64), page));
            }
        }
    }

    /// Finalize one restored page using the unified backing-storage rule:
    /// sealed pages (`page_idx < tail_page`) compact to `Page::Sparse` when
    /// `live <= SPARSE_PAGE_MAX` and otherwise charge `Page::dense_backing_bytes()`;
    /// the active tail page (`page_idx == tail_page`) stays `Page::Dense` and
    /// charges `Page::dense_backing_bytes()`. Returns the net change in backing
    /// bytes (`isize`).
    pub(super) fn compact_restored_page(&mut self, page_idx: u64, tail_page: u64) -> isize {
        if page_idx > tail_page {
            return 0;
        }
        let slot: Option<&mut OnceLock<Box<Page>>> = if page_idx < DIR as u64 {
            self.dir0.get_mut(page_idx as usize)
        } else {
            let d = (page_idx >> DIR_BITS) as usize;
            let p = (page_idx as usize) & (DIR - 1);
            self.dirs.get_mut().and_then(|ds| ds.get_mut(d - 1)).and_then(|ds| ds.get_mut()).and_then(|dir| match &mut **dir {
                Dir::Dense(slots) => slots.get_mut(p),
                Dir::Sparse(_) => None,
            })
        };
        let Some(page_slot) = slot else { return 0 };
        let Some(page) = page_slot.get_mut() else { return 0 };
        let Page::Dense(slots) = &mut **page else { return 0 };
        let live = slots.iter().filter(|s| s.get().is_some()).count();
        let charged_before = live * RESTORE_PROVISIONAL_SLOT;
        if live == 0 {
            page_slot.take();
            return -(charged_before as isize);
        }
        if page_idx == tail_page {
            let after = page.backing_bytes();
            return after as isize - charged_before as isize;
        }
        if live <= SPARSE_PAGE_MAX {
            let mut entries = Vec::with_capacity(live);
            for (s, cell) in slots.iter_mut().enumerate() {
                if let Some(node) = cell.take() {
                    entries.push((s as u16, node));
                }
            }
            let sparse = Page::Sparse(entries.into_boxed_slice());
            let after = sparse.backing_bytes();
            **page = sparse;
            after as isize - charged_before as isize
        } else {
            let after = page.backing_bytes();
            after as isize - charged_before as isize
        }
    }

    /// Compact sealed overflow directories (`d >= 1`, `d < tail_dir`) and
    /// return the total overflow directory backing bytes across all retained
    /// overflow directories.
    pub(super) fn finalize_restored_dirs(&mut self, tail_dir: usize) -> usize {
        let Some(dirs) = self.dirs.get_mut() else { return 0 };
        let mut dir_bytes = 0usize;
        for (i, dir_slot) in dirs.iter_mut().enumerate() {
            let d = i + 1;
            let Some(dir) = dir_slot.get_mut() else { continue };
            let sealed = d < tail_dir;
            if sealed {
                if let Dir::Dense(slots) = &mut **dir {
                    let live_pages = slots.iter().filter(|s| s.get().is_some()).count();
                    if live_pages == 0 {
                        dir_slot.take();
                        continue;
                    }
                    if live_pages <= SPARSE_DIR_MAX {
                        let mut entries = Vec::with_capacity(live_pages);
                        for (p, cell) in slots.iter_mut().enumerate() {
                            if let Some(page) = cell.take() {
                                entries.push((p as u16, page));
                            }
                        }
                        **dir = Dir::Sparse(entries.into_boxed_slice());
                    }
                }
            }
            dir_bytes += dir.backing_bytes();
        }
        dir_bytes
    }
}

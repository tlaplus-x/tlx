//! Sequential and disjoint-range buffered writer backed by a `Spill`
//! `BlockStore`, finalized into an immutable read-only `mmap`-backed slice
//! ([`MappedSlice<T>`]).

use std::marker::PhantomData;
use std::ops::{Deref, Range};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use super::{as_bytes, BlockStore, IoError, Mapping, Plain, Spill, PAGE};

/// Maximum per-writer chunk buffer size (1 MiB).
const MAX_WRITER_BUF_BYTES: usize = 1 << 20;

/// Read-only `mmap`-backed slice of `T: Plain` elements stored in a dedicated
/// `Spill` file.
///
/// Field drop order is load-bearing: `map` is unmapped before `_store` unlinks
/// the spill file and releases its `DirLease`.
pub struct MappedSlice<T: Plain> {
    map: Option<Mapping>,
    len: usize,
    _store: Option<Arc<BlockStore>>,
    _marker: PhantomData<T>,
}

impl<T: Plain> MappedSlice<T> {
    /// An empty slice with no file or mapping.
    pub fn empty() -> Self {
        Self { map: None, len: 0, _store: None, _marker: PhantomData }
    }

    /// Number of elements in the slice.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Borrow the mapped elements as `&[T]`.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        let Some(map) = &self.map else {
            return &[];
        };
        let bytes = map.bytes(0, self.len * std::mem::size_of::<T>());
        // SAFETY: `MappedArrayBuilder` allows at most one disjoint, contiguous
        // writer partition (`partitioned`) with range-checked writes, so
        // `finish`'s `written == self.len` check proves every byte of
        // `0..bytes.len()` was written before mapping; `finish` also verified
        // `align_of::<T>()` alignment, `bytes.len() == self.len * size_of::<T>()`
        // (`<= isize::MAX`), and unique `BlockStore` ownership (`strong_count == 1`).
        // `T: Plain` has no padding or invalid bit patterns, and `_store` is
        // dropped strictly after `map` with no further writes.
        unsafe { std::slice::from_raw_parts(bytes.as_ptr().cast::<T>(), self.len) }
    }
}

impl<T: Plain> AsRef<[T]> for MappedSlice<T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T: Plain> Deref for MappedSlice<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

/// Builder that streams `len` elements of `T: Plain` into a dedicated `Spill`
/// file in bounded buffered chunks and maps the completed file read-only as a
/// [`MappedSlice<T>`].
///
/// Each builder may be partitioned into writers at most once (`partitioned`),
/// ensuring disjoint ranges cannot be rewritten across retries to inflate
/// `written` past the actually initialized file span.
pub struct MappedArrayBuilder<T: Plain> {
    store: Option<Arc<BlockStore>>,
    len: usize,
    written: AtomicUsize,
    partitioned: bool,
    _marker: PhantomData<T>,
}

impl<T: Plain> MappedArrayBuilder<T> {
    /// Allocate a fresh spill file for `len` elements of `T`, enforcing
    /// `-maxdisk`, `fail_after`, and filesystem free-space limits up front.
    /// For `len == 0` no file is created.
    pub fn new(spill: &Spill, name: &str, len: usize) -> Result<Self, IoError> {
        let byte_len = len
            .checked_mul(std::mem::size_of::<T>())
            .filter(|&b| b <= isize::MAX as usize)
            .ok_or_else(|| IoError(format!("mapped spill array {name} exceeds addressable size")))?;
        if byte_len == 0 {
            return Ok(Self { store: None, len: 0, written: AtomicUsize::new(0), partitioned: false, _marker: PhantomData });
        }
        let store = spill.store_cached(name)?;
        store.reserve_mapped(byte_len as u64)?;
        Ok(Self { store: Some(store), len, written: AtomicUsize::new(0), partitioned: false, _marker: PhantomData })
    }

    /// Partition `0..self.len` into disjoint contiguous writers whose combined
    /// write-buffer capacity stays within `max_total_buf_bytes` (subject to a
    /// `PAGE` floor per non-empty writer and a 1 MiB ceiling per writer).
    ///
    /// # Panics
    /// Panics if called more than once on the same builder, or if `ranges` do
    /// not form a contiguous, non-overlapping partition of `0..self.len`.
    pub fn split_ranges(&mut self, ranges: &[Range<usize>], max_total_buf_bytes: usize) -> Vec<MappedWriter<'_, T>> {
        assert!(!self.partitioned, "MappedArrayBuilder may only be partitioned once");
        let mut cursor = 0usize;
        for r in ranges {
            assert_eq!(r.start, cursor, "MappedArrayBuilder::split_ranges must be contiguous from 0");
            assert!(r.start <= r.end, "MappedArrayBuilder::split_ranges got inverted range");
            cursor = r.end;
        }
        assert_eq!(cursor, self.len, "MappedArrayBuilder::split_ranges must cover 0..len");
        self.partitioned = true;

        let elem_size = std::mem::size_of::<T>().max(1);
        let active = ranges.iter().filter(|r| !r.is_empty()).count().max(1);
        let min_bytes = PAGE.max(elem_size);
        let per_writer_bytes = (max_total_buf_bytes / active).clamp(min_bytes, MAX_WRITER_BUF_BYTES);
        let per_writer_elems = (per_writer_bytes / elem_size).max(1);

        let builder: &Self = self;
        ranges
            .iter()
            .map(|r| {
                let chunk_elems = r.len().min(per_writer_elems);
                MappedWriter { builder, buf: Vec::with_capacity(chunk_elems), chunk_elems, next_elem: r.start, end_elem: r.end }
            })
            .collect()
    }

    /// Create a single sequential writer covering `0..self.len`.
    ///
    /// # Panics
    /// Panics if writers were already created for this builder.
    pub fn writer(&mut self, max_buf_bytes: usize) -> MappedWriter<'_, T> {
        let range = 0..self.len;
        self.split_ranges(std::slice::from_ref(&range), max_buf_bytes).pop().expect("single range")
    }

    fn write_at(&self, elem_off: usize, data: &[T]) -> Result<(), IoError> {
        if data.is_empty() {
            return Ok(());
        }
        assert!(elem_off.checked_add(data.len()).is_some_and(|end| end <= self.len), "MappedArrayBuilder::write_at out of bounds");
        let store = self.store.as_ref().expect("non-empty write without store");
        let byte_off = (elem_off * std::mem::size_of::<T>()) as u64;
        store.write_raw_at(byte_off, as_bytes(data))?;
        self.written.fetch_add(data.len(), Ordering::Release);
        Ok(())
    }

    /// Verify that all `len` elements were written and map the file read-only
    /// with `MADV_SEQUENTIAL` advice.
    pub fn finish(self) -> Result<MappedSlice<T>, IoError> {
        if self.len == 0 {
            return Ok(MappedSlice::empty());
        }
        let written = self.written.load(Ordering::Acquire);
        assert_eq!(written, self.len, "MappedArrayBuilder::finish called before all elements were written");
        let store = self.store.expect("non-empty MappedArrayBuilder without store");
        assert_eq!(Arc::strong_count(&store), 1, "mapped spill store must be uniquely owned before mapping");
        let byte_len = self.len * std::mem::size_of::<T>();
        let map = store.map_sequential(0, byte_len as u64)?;
        let bytes = map.bytes(0, byte_len);
        assert!((bytes.as_ptr() as usize).is_multiple_of(std::mem::align_of::<T>()), "mapped spill slice is misaligned for element type");
        Ok(MappedSlice { map: Some(map), len: self.len, _store: Some(store), _marker: PhantomData })
    }
}

/// Buffered sequential writer for one disjoint element range of a
/// [`MappedArrayBuilder<T>`].
pub struct MappedWriter<'a, T: Plain> {
    builder: &'a MappedArrayBuilder<T>,
    buf: Vec<T>,
    chunk_elems: usize,
    next_elem: usize,
    end_elem: usize,
}

impl<T: Plain> MappedWriter<'_, T> {
    /// Buffer `value`, flushing a chunk to disk whenever the buffer reaches
    /// `chunk_elems`.
    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), IoError> {
        assert!(self.next_elem + self.buf.len() < self.end_elem, "MappedWriter::push exceeded assigned range");
        self.buf.push(value);
        if self.buf.len() >= self.chunk_elems {
            self.flush()?;
        }
        Ok(())
    }

    fn flush(&mut self) -> Result<(), IoError> {
        if self.buf.is_empty() {
            return Ok(());
        }
        let n = self.buf.len();
        assert!(self.next_elem + n <= self.end_elem, "MappedWriter::flush exceeded assigned range");
        self.builder.write_at(self.next_elem, &self.buf)?;
        self.next_elem += n;
        self.buf.clear();
        Ok(())
    }

    /// Flush any buffered tail elements and verify that this writer filled its
    /// assigned range completely.
    pub fn finish(mut self) -> Result<(), IoError> {
        self.flush()?;
        assert_eq!(self.next_elem, self.end_elem, "MappedWriter::finish left unwritten elements");
        Ok(())
    }
}

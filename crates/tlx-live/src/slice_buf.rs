//! Read-mostly contiguous slice storage backed either by an owned heap `Vec<T>`
//! or by an immutable shared backing (for example a read-only file mapping
//! supplied by the caller).

use std::fmt;
use std::ops::Deref;
use std::sync::Arc;

/// Contiguous element storage for CSR edge and pattern arrays: either owned on
/// the anonymous heap (`Heap`) or backed by an immutable shared slice
/// (`Mapped`, such as a read-only `mmap` from `tlx-runtime::io`).
pub enum SliceBuf<T> {
    Heap(Vec<T>),
    Mapped(Arc<dyn AsRef<[T]> + Send + Sync>),
}

impl<T> Default for SliceBuf<T> {
    fn default() -> Self {
        Self::Heap(Vec::new())
    }
}

impl<T: Clone> Clone for SliceBuf<T> {
    fn clone(&self) -> Self {
        match self {
            Self::Heap(v) => Self::Heap(v.clone()),
            Self::Mapped(m) => Self::Mapped(Arc::clone(m)),
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for SliceBuf<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Heap(v) => f.debug_tuple("Heap").field(v).finish(),
            Self::Mapped(m) => f.debug_struct("Mapped").field("len", &m.as_ref().as_ref().len()).finish(),
        }
    }
}

impl<T> SliceBuf<T> {
    /// Wrap a read-only shared slice backing (e.g. a read-only file mapping).
    pub fn mapped(backing: Arc<dyn AsRef<[T]> + Send + Sync>) -> Self {
        Self::Mapped(backing)
    }

    /// Whether this buffer is backed by an external immutable mapping rather
    /// than an owned heap `Vec<T>`.
    #[inline]
    pub fn is_mapped(&self) -> bool {
        matches!(self, Self::Mapped(_))
    }

    /// Borrow the underlying slice.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        match self {
            Self::Heap(v) => v.as_slice(),
            Self::Mapped(m) => m.as_ref().as_ref(),
        }
    }

    /// Borrow the underlying heap slice mutably, if this buffer is heap-backed.
    #[inline]
    pub fn as_mut_slice(&mut self) -> Option<&mut [T]> {
        match self {
            Self::Heap(v) => Some(v.as_mut_slice()),
            Self::Mapped(_) => None,
        }
    }

    /// Anonymous heap memory held by this buffer (bytes): `0` for `Mapped`
    /// file-backed slices, and `capacity * size_of::<T>()` for `Heap`.
    pub fn anon_bytes(&self) -> usize {
        match self {
            Self::Heap(v) => v.capacity() * std::mem::size_of::<T>(),
            Self::Mapped(_) => 0,
        }
    }

    /// Logical byte size of this buffer: heap capacity for `Heap`, or mapped
    /// slice length in bytes for `Mapped`.
    pub fn bytes(&self) -> usize {
        match self {
            Self::Heap(v) => v.capacity() * std::mem::size_of::<T>(),
            Self::Mapped(m) => std::mem::size_of_val(m.as_ref().as_ref()),
        }
    }

    /// File-backed mapped bytes held by this buffer (`0` for `Heap`).
    pub fn mapped_bytes(&self) -> usize {
        match self {
            Self::Heap(_) => 0,
            Self::Mapped(m) => std::mem::size_of_val(m.as_ref().as_ref()),
        }
    }
}

impl<T: Clone> SliceBuf<T> {
    /// Ensure this buffer is heap-backed (copying out of a read-only mapping
    /// if necessary) and return a mutable reference to its `Vec<T>`.
    pub fn to_mut_vec(&mut self) -> &mut Vec<T> {
        if let Self::Mapped(m) = self {
            let owned = m.as_ref().as_ref().to_vec();
            *self = Self::Heap(owned);
        }
        match self {
            Self::Heap(v) => v,
            Self::Mapped(_) => unreachable!(),
        }
    }

    /// Append `value`, materializing a heap `Vec<T>` first if mapped.
    #[inline]
    pub fn push(&mut self, value: T) {
        self.to_mut_vec().push(value);
    }
}

impl<T> Deref for SliceBuf<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> AsRef<[T]> for SliceBuf<T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> From<Vec<T>> for SliceBuf<T> {
    fn from(v: Vec<T>) -> Self {
        Self::Heap(v)
    }
}

impl<T: PartialEq> PartialEq for SliceBuf<T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for SliceBuf<T> {}

impl<T: PartialEq> PartialEq<[T]> for SliceBuf<T> {
    fn eq(&self, other: &[T]) -> bool {
        self.as_slice() == other
    }
}

impl<T: PartialEq> PartialEq<&[T]> for SliceBuf<T> {
    fn eq(&self, other: &&[T]) -> bool {
        self.as_slice() == *other
    }
}

impl<T: PartialEq> PartialEq<Vec<T>> for SliceBuf<T> {
    fn eq(&self, other: &Vec<T>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

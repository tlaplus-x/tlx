//! CSR behavior-graph storage: the compact `(state, slot)` adjacency arrays,
//! their interned bit patterns and narrow id/offset tables, and the `SliceBuf`
//! backing that lets `tlx-runtime` map the large edge arrays to read-only
//! files without giving `tlx-live` any OS dependency.

use std::fmt;
use std::ops::{Deref, Range};
use std::sync::Arc;

use super::Graph;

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

/// How stuttering self-loops are represented in a [`Csr`] graph.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Stutter {
    /// Every edge (including any stuttering self-loop) is stored explicitly in
    /// `off`/`tgt`/`edge_pat`.
    #[default]
    Explicit,
    /// Every node `u < nodes` has an implicit trailing stuttering self-loop
    /// `(u -> u)` with action-pattern index `pat` (into `action_pats`); nodes
    /// `>= nodes` (such as a partial-search sink) have no implicit self-loop.
    Implicit { nodes: u32, pat: u32 },
}

/// Heap bytes of an interned pattern vector: `capacity` `Bits` headers plus
/// their boxed words.
fn pats_bytes(p: &[Bits], capacity: usize) -> usize {
    capacity * std::mem::size_of::<Bits>() + p.iter().map(Bits::heap_bytes).sum::<usize>()
}

/// The behavior graph in CSR form, with the bits of states and edges
/// interned: the explicit edges of state `s` are at positions
/// `off[s]..off[s + 1]` of `tgt` (targets) and `edge_pat` (index into
/// `action_pats`); when `stutter` is [`Stutter::Implicit`], each node
/// `s < nodes` also has an implicit trailing stuttering self-loop `(s -> s)`
/// with action pattern `pat`. The bits of state `s` are
/// `state_pats[state_pat.get(s)]`. Same logical conventions as [`Graph`]
/// (a stuttering self-loop in every non-sink state's edges).
#[derive(Clone, Debug, Default)]
pub struct Csr {
    pub init: Vec<u32>,
    pub off: Offsets,
    pub tgt: SliceBuf<u32>,
    pub edge_pat: Ids,
    pub state_pat: Ids,
    pub state_pats: Vec<Bits>,
    pub action_pats: Vec<Bits>,
    pub stutter: Stutter,
}

impl Csr {
    /// The number of states.
    pub fn len(&self) -> usize {
        self.state_pat.len()
    }

    pub fn is_empty(&self) -> bool {
        self.state_pat.is_empty()
    }

    /// Anonymous heap memory held by this CSR graph (bytes): excludes
    /// file-backed `SliceBuf::Mapped` slices (`0` anonymous bytes).
    pub fn anon_bytes(&self) -> usize {
        self.init.capacity() * 4
            + self.off.bytes()
            + self.tgt.anon_bytes()
            + self.edge_pat.anon_bytes()
            + self.state_pat.anon_bytes()
            + pats_bytes(&self.state_pats, self.state_pats.capacity())
            + pats_bytes(&self.action_pats, self.action_pats.capacity())
    }

    /// File-backed mapped bytes held by `tgt`, `edge_pat` and `state_pat`
    /// (`0` when the arrays are on the anonymous heap).
    pub fn mapped_bytes(&self) -> usize {
        self.tgt.mapped_bytes() + self.edge_pat.mapped_bytes() + self.state_pat.mapped_bytes()
    }

    /// Logical byte size of this CSR graph (including file-backed mapped slices).
    pub fn bytes(&self) -> usize {
        self.init.capacity() * 4
            + self.off.bytes()
            + self.tgt.bytes()
            + self.edge_pat.bytes()
            + self.state_pat.bytes()
            + pats_bytes(&self.state_pats, self.state_pats.capacity())
            + pats_bytes(&self.action_pats, self.action_pats.capacity())
    }

    /// Resolve slice backings once into a borrowed view with direct slice
    /// indexing (avoiding per-edge dynamic dispatch for `SliceBuf::Mapped`).
    pub(crate) fn as_view(&self) -> CsrView<'_> {
        CsrView {
            init: &self.init,
            off: &self.off,
            tgt: self.tgt.as_slice(),
            edge_pat: self.edge_pat.as_slice_ref(),
            state_pat: self.state_pat.as_slice_ref(),
            state_pats: &self.state_pats,
            action_pats: &self.action_pats,
            stutter: self.stutter,
        }
    }

    /// Action-pattern id of node `s`'s implicit trailing stuttering self-loop,
    /// if `self.stutter` is [`Stutter::Implicit`] and `s` is not a sink node.
    #[inline]
    pub fn implicit_stutter(&self, s: u32) -> Option<u32> {
        match self.stutter {
            Stutter::Implicit { nodes, pat } if s < nodes => Some(pat),
            _ => None,
        }
    }

    /// Total number of logical edges (explicit plus implicit stuttering).
    pub fn edge_count(&self) -> usize {
        let extra = match self.stutter {
            Stutter::Explicit => 0,
            Stutter::Implicit { nodes, .. } => nodes as usize,
        };
        self.tgt.len() + extra
    }

    /// The number of edges of state `s` (including any implicit stuttering step).
    #[inline]
    pub fn degree(&self, s: u32) -> usize {
        self.off.range(s as usize).len() + usize::from(self.implicit_stutter(s).is_some())
    }

    /// Edge `i` of state `s`: its target node id and action-pattern id.
    #[inline]
    pub fn edge_info(&self, s: u32, i: usize) -> (u32, u32) {
        let r = self.off.range(s as usize);
        let explicit = r.end - r.start;
        if i < explicit {
            let e = r.start + i;
            (self.tgt[e], self.edge_pat.get(e))
        } else {
            debug_assert_eq!(i, explicit);
            let pat = self.implicit_stutter(s).expect("edge index out of bounds");
            (s, pat)
        }
    }

    /// Edge `i` of state `s`: its target and action-atom bits.
    #[inline]
    pub fn edge(&self, s: u32, i: usize) -> (u32, &Bits) {
        let (t, pat) = self.edge_info(s, i);
        (t, &self.action_pats[pat as usize])
    }

    /// The state-atom bits of state `s`.
    #[inline]
    pub fn state_bits(&self, s: u32) -> &Bits {
        &self.state_pats[self.state_pat.get(s as usize) as usize]
    }

    /// The CSR form of `g` (each state's and edge's bits a pattern of their
    /// own).
    pub fn from_graph(g: &Graph) -> Csr {
        let mut c = Csr { init: g.init.clone(), ..Csr::default() };
        c.off.push(0);
        for (s, es) in g.edges.iter().enumerate() {
            c.state_pat.push(c.state_pats.len() as u32);
            c.state_pats.push(g.state_bits[s].clone());
            for (t, b) in es {
                c.tgt.push(*t);
                c.edge_pat.push(c.action_pats.len() as u32);
                c.action_pats.push(b.clone());
            }
            c.off.push(c.tgt.len());
        }
        c
    }
}

/// Small ids (of bit patterns, one per edge of a graph), each stored in the
/// narrowest of `u8`, `u16` and `u32` that holds them all: a behavior graph
/// usually has only a few distinct patterns, and tens of millions of edges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ids {
    U8(SliceBuf<u8>),
    U16(SliceBuf<u16>),
    U32(SliceBuf<u32>),
}

impl Default for Ids {
    fn default() -> Ids {
        Ids::U8(SliceBuf::default())
    }
}

#[derive(Clone, Copy)]
enum IdsRef<'a> {
    U8(&'a [u8]),
    U16(&'a [u16]),
    U32(&'a [u32]),
}

impl IdsRef<'_> {
    #[inline]
    fn get(self, i: usize) -> u32 {
        match self {
            IdsRef::U8(v) => v[i] as u32,
            IdsRef::U16(v) => v[i] as u32,
            IdsRef::U32(v) => v[i],
        }
    }

    #[inline]
    fn len(self) -> usize {
        match self {
            IdsRef::U8(v) => v.len(),
            IdsRef::U16(v) => v.len(),
            IdsRef::U32(v) => v.len(),
        }
    }
}

impl Ids {
    /// `len` zeros, in the narrowest type that holds ids up to `max`.
    pub fn zeros(len: usize, max: u32) -> Ids {
        if max <= u8::MAX as u32 {
            Ids::U8(SliceBuf::Heap(vec![0; len]))
        } else if max <= u16::MAX as u32 {
            Ids::U16(SliceBuf::Heap(vec![0; len]))
        } else {
            Ids::U32(SliceBuf::Heap(vec![0; len]))
        }
    }

    /// Whether the underlying storage is file-backed (`SliceBuf::Mapped`).
    #[inline]
    pub fn is_mapped(&self) -> bool {
        match self {
            Ids::U8(v) => v.is_mapped(),
            Ids::U16(v) => v.is_mapped(),
            Ids::U32(v) => v.is_mapped(),
        }
    }

    #[inline]
    fn as_slice_ref(&self) -> IdsRef<'_> {
        match self {
            Ids::U8(v) => IdsRef::U8(v.as_slice()),
            Ids::U16(v) => IdsRef::U16(v.as_slice()),
            Ids::U32(v) => IdsRef::U32(v.as_slice()),
        }
    }

    #[inline]
    pub fn get(&self, i: usize) -> u32 {
        self.as_slice_ref().get(i)
    }

    /// Append `x`, widening the type (and copying out of a mapped buffer) if needed.
    pub fn push(&mut self, x: u32) {
        match self {
            Ids::U8(v) if x <= u8::MAX as u32 => v.push(x as u8),
            Ids::U16(v) if x <= u16::MAX as u32 => v.push(x as u16),
            Ids::U32(v) => v.push(x),
            Ids::U8(v) if x <= u16::MAX as u32 => *self = Ids::U16(SliceBuf::Heap(v.iter().map(|&y| y as u16).chain([x as u16]).collect())),
            _ => *self = Ids::U32(SliceBuf::Heap((0..self.len()).map(|i| self.get(i)).chain([x]).collect())),
        }
    }

    /// Set entry `i` to `x`, widening the type (and copying out of a mapped buffer) if needed.
    pub fn set(&mut self, i: usize, x: u32) {
        match self {
            Ids::U8(v) if x <= u8::MAX as u32 => v.to_mut_vec()[i] = x as u8,
            Ids::U16(v) if x <= u16::MAX as u32 => v.to_mut_vec()[i] = x as u16,
            Ids::U32(v) => v.to_mut_vec()[i] = x,
            Ids::U8(v) if x <= u16::MAX as u32 => {
                let mut wide: Vec<u16> = v.iter().map(|&y| y as u16).collect();
                wide[i] = x as u16;
                *self = Ids::U16(SliceBuf::Heap(wide));
            }
            _ => {
                let mut wide: Vec<u32> = (0..self.len()).map(|k| self.get(k)).collect();
                wide[i] = x;
                *self = Ids::U32(SliceBuf::Heap(wide));
            }
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Ids::U8(v) => v.len(),
            Ids::U16(v) => v.len(),
            Ids::U32(v) => v.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Anonymous heap memory held (bytes): `0` for `SliceBuf::Mapped`.
    pub fn anon_bytes(&self) -> usize {
        match self {
            Ids::U8(v) => v.anon_bytes(),
            Ids::U16(v) => v.anon_bytes(),
            Ids::U32(v) => v.anon_bytes(),
        }
    }

    /// File-backed mapped bytes held (`0` for heap buffers).
    pub fn mapped_bytes(&self) -> usize {
        match self {
            Ids::U8(v) => v.mapped_bytes(),
            Ids::U16(v) => v.mapped_bytes(),
            Ids::U32(v) => v.mapped_bytes(),
        }
    }

    /// The logical byte size held (heap capacity or mapped byte length).
    pub fn bytes(&self) -> usize {
        match self {
            Ids::U8(v) => v.bytes(),
            Ids::U16(v) => v.bytes(),
            Ids::U32(v) => v.bytes(),
        }
    }
}

/// CSR edge offsets, each stored in `u32` while the graph has at most
/// `u32::MAX` edges (`4 B` per entry) and in `u64` above that (`8 B`): a
/// state space of `2^32` edges already needs over 17 GiB of targets alone, so
/// almost every graph fits the narrow form. [`Offsets::push`] widens the
/// whole table when an offset outgrows `u32`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Offsets {
    U32(Vec<u32>),
    U64(Vec<u64>),
}

impl Default for Offsets {
    fn default() -> Offsets {
        Offsets::U32(Vec::new())
    }
}

impl Offsets {
    /// An empty table for `cap` offsets whose largest offset will be
    /// `max_offset`, in the narrowest type that holds it.
    pub fn with_capacity(cap: usize, max_offset: usize) -> Offsets {
        if max_offset <= u32::MAX as usize {
            Offsets::U32(Vec::with_capacity(cap))
        } else {
            Offsets::U64(Vec::with_capacity(cap))
        }
    }

    /// Offset `i`.
    #[inline]
    pub fn get(&self, i: usize) -> usize {
        match self {
            Offsets::U32(v) => v[i] as usize,
            Offsets::U64(v) => v[i] as usize,
        }
    }

    /// The offsets `v..v + 1` as a range.
    #[inline]
    pub fn range(&self, v: usize) -> Range<usize> {
        let (lo, hi) = match self {
            Offsets::U32(o) => (o[v] as usize, o[v + 1] as usize),
            Offsets::U64(o) => (o[v] as usize, o[v + 1] as usize),
        };
        lo..hi
    }

    /// Append `offset`, widening the table if it no longer fits `u32`.
    pub fn push(&mut self, offset: usize) {
        match self {
            Offsets::U32(v) if offset <= u32::MAX as usize => v.push(offset as u32),
            Offsets::U64(v) => v.push(offset as u64),
            _ => *self = Offsets::U64((0..self.len()).map(|i| self.get(i) as u64).chain([offset as u64]).collect()),
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Offsets::U32(v) => v.len(),
            Offsets::U64(v) => v.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The memory held (bytes).
    pub fn bytes(&self) -> usize {
        match self {
            Offsets::U32(v) => v.capacity() * 4,
            Offsets::U64(v) => v.capacity() * 8,
        }
    }
}

impl From<Vec<usize>> for Offsets {
    /// A table of `v`, narrow unless an offset outgrows `u32`.
    fn from(v: Vec<usize>) -> Offsets {
        if v.iter().any(|&o| o > u32::MAX as usize) {
            Offsets::U64(v.into_iter().map(|o| o as u64).collect())
        } else {
            Offsets::U32(v.into_iter().map(|o| o as u32).collect())
        }
    }
}

impl FromIterator<usize> for Offsets {
    fn from_iter<I: IntoIterator<Item = usize>>(iter: I) -> Offsets {
        let mut o = Offsets::default();
        for x in iter {
            o.push(x);
        }
        o
    }
}

/// Read access to a behavior graph ([`Graph`] or [`Csr`]).
pub(crate) trait GraphView {
    fn init(&self) -> &[u32];
    fn num_states(&self) -> usize;
    fn state_bits(&self, s: u32) -> &Bits;
    fn degree(&self, s: u32) -> usize;
    fn edge(&self, s: u32, i: usize) -> (u32, &Bits);
}

impl GraphView for Graph {
    fn init(&self) -> &[u32] {
        &self.init
    }
    fn num_states(&self) -> usize {
        self.state_bits.len()
    }
    #[inline]
    fn state_bits(&self, s: u32) -> &Bits {
        &self.state_bits[s as usize]
    }
    #[inline]
    fn degree(&self, s: u32) -> usize {
        self.edges[s as usize].len()
    }
    #[inline]
    fn edge(&self, s: u32, i: usize) -> (u32, &Bits) {
        let (t, b) = &self.edges[s as usize][i];
        (*t, b)
    }
}

pub(crate) struct CsrView<'a> {
    init: &'a [u32],
    off: &'a Offsets,
    tgt: &'a [u32],
    edge_pat: IdsRef<'a>,
    state_pat: IdsRef<'a>,
    state_pats: &'a [Bits],
    action_pats: &'a [Bits],
    stutter: Stutter,
}

impl GraphView for CsrView<'_> {
    fn init(&self) -> &[u32] {
        self.init
    }
    fn num_states(&self) -> usize {
        self.state_pat.len()
    }
    #[inline]
    fn state_bits(&self, s: u32) -> &Bits {
        &self.state_pats[self.state_pat.get(s as usize) as usize]
    }
    #[inline]
    fn degree(&self, s: u32) -> usize {
        let extra = match self.stutter {
            Stutter::Implicit { nodes, .. } if s < nodes => 1,
            _ => 0,
        };
        self.off.range(s as usize).len() + extra
    }
    #[inline]
    fn edge(&self, s: u32, i: usize) -> (u32, &Bits) {
        let r = self.off.range(s as usize);
        let explicit = r.end - r.start;
        if i < explicit {
            let e = r.start + i;
            (self.tgt[e], &self.action_pats[self.edge_pat.get(e) as usize])
        } else {
            debug_assert_eq!(i, explicit);
            let Stutter::Implicit { nodes, pat } = self.stutter else {
                panic!("edge index out of bounds");
            };
            assert!(s < nodes, "edge index out of bounds");
            (s, &self.action_pats[pat as usize])
        }
    }
}

/// A compact bitset: up to 64 bits are stored inline, larger sets on the heap.
#[derive(Clone, Debug)]
pub struct Bits(Repr);

#[derive(Clone, Debug)]
enum Repr {
    Inline(u64),
    Heap(Box<[u64]>),
}

impl Default for Bits {
    fn default() -> Self {
        Bits::new()
    }
}

impl PartialEq for Bits {
    fn eq(&self, other: &Bits) -> bool {
        self.words() == other.words()
    }
}

impl Eq for Bits {}

impl Bits {
    /// The empty set.
    pub const fn new() -> Self {
        Bits(Repr::Inline(0))
    }

    /// The set of bits `i` with bit `i` of `w` set.
    pub const fn from_u64(w: u64) -> Self {
        Bits(Repr::Inline(w))
    }

    /// The set of bit `64 * k + j` for each bit j set in word `w[k]`.
    pub fn from_words(w: &[u64]) -> Self {
        match w {
            [] => Bits::new(),
            [x] => Bits::from_u64(*x),
            _ => Bits(Repr::Heap(w.into())),
        }
    }

    /// Like [`Bits::from_words`], reusing an owned multi-word slice without
    /// reallocating.
    pub fn from_boxed_words(w: Box<[u64]>) -> Self {
        match &*w {
            [] => Bits::new(),
            [x] => Bits::from_u64(*x),
            _ => Bits(Repr::Heap(w)),
        }
    }

    /// The set containing exactly `indices`.
    #[cfg(test)]
    pub(crate) fn from_indices(indices: impl IntoIterator<Item = u32>) -> Self {
        let mut b = Bits::new();
        for i in indices {
            b.set(i, true);
        }
        b
    }

    /// The words of the set without trailing zero words (equal sets have
    /// equal words): its canonical form, used by `-coverage` reports and
    /// diagnostics that publish atom bits.
    pub fn words(&self) -> &[u64] {
        let ws: &[u64] = match &self.0 {
            Repr::Inline(w) => std::slice::from_ref(w),
            Repr::Heap(ws) => ws,
        };
        &ws[..ws.iter().rposition(|&w| w != 0).map_or(0, |i| i + 1)]
    }

    /// Whether bit `i` is set.
    #[inline]
    pub fn get(&self, i: u32) -> bool {
        match &self.0 {
            Repr::Inline(w) => i < 64 && (w >> i) & 1 == 1,
            Repr::Heap(ws) => ws.get((i / 64) as usize).is_some_and(|w| (w >> (i % 64)) & 1 == 1),
        }
    }

    /// The memory held on the heap (bytes; `0` when the set fits inline).
    pub(crate) fn heap_bytes(&self) -> usize {
        match &self.0 {
            Repr::Inline(_) => 0,
            Repr::Heap(ws) => ws.len() * 8,
        }
    }

    /// Sets bit `i` to `v`.
    pub fn set(&mut self, i: u32, v: bool) {
        let word = (i / 64) as usize;
        let mask = 1u64 << (i % 64);
        if word > 0 {
            if let Repr::Inline(w) = self.0 {
                if !v {
                    return;
                }
                let mut ws = vec![0u64; word + 1];
                ws[0] = w;
                self.0 = Repr::Heap(ws.into_boxed_slice());
            }
        }
        match &mut self.0 {
            Repr::Inline(w) => {
                if v {
                    *w |= mask
                } else {
                    *w &= !mask
                }
            }
            Repr::Heap(ws) => {
                if word >= ws.len() {
                    if !v {
                        return;
                    }
                    let mut grown = vec![0u64; word + 1];
                    grown[..ws.len()].copy_from_slice(ws);
                    *ws = grown.into_boxed_slice();
                }
                if v {
                    ws[word] |= mask
                } else {
                    ws[word] &= !mask
                }
            }
        }
    }
}

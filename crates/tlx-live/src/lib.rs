//! tlx-live: liveness checking over a pre-computed behavior graph
//! (design.md §7.4).
//!
//! The caller supplies the reachable state graph with all atomic predicates
//! already evaluated (state atoms per state, action atoms per edge) plus a
//! temporal property and fairness constraints. [`check`] decides whether
//! every fair behavior satisfies the property and otherwise returns a lasso
//! counterexample.
//!
//! - `tableau`: ¬property in negation normal form → generalized Büchi
//!   automaton (GPVW-style tableau);
//! - `search`: on-the-fly product with the graph, iterative Tarjan SCCs,
//!   Streett-style refinement for strong fairness and lasso extraction;
//! - `tlc`: TLC's own algorithm, for graphs whose nodes are classes of
//!   states (VIEW, SYMMETRY), where TLC's verdicts depend on it.

use std::ops::Range;

mod normal;
mod recurrence;
mod search;
mod slice_buf;
mod tableau;
mod tlc;

pub use normal::{branches, is_tautology, needs_cycle_conditions};
pub use slice_buf::SliceBuf;
pub use tlc::{
    check_concrete, check_size, check_trace, reports_early, tableau_initial_checks, tableau_state_atoms, CLasso, CStep, Conc,
    ConcreteChecker, Event, Expand, Expansion, Succ, TraceState,
};

/// Temporal formula over pre-evaluated atoms (no `Next` operator: TLA+
/// formulas are stuttering-invariant).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ltl {
    True,
    False,
    /// State atom `i`: holds at a position if bit i of the state's bits is set.
    State(u32),
    /// Action atom `i`: holds at a position if bit i of the bits of the step
    /// (edge) from this position to the next is set.
    Action(u32),
    Not(Box<Ltl>),
    And(Vec<Ltl>),
    Or(Vec<Ltl>),
    Always(Box<Ltl>),
    Eventually(Box<Ltl>),
}

/// Fairness constraint: WF (`strong = false`) or SF (`strong = true`) of an
/// action. `enabled`: state atom = ENABLED <<A>>_v; `taken`: action atom =
/// <<A>>_v.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fairness {
    pub strong: bool,
    pub enabled: u32,
    pub taken: u32,
}

/// The behavior graph. States are `0..n`. `edges[s]` lists the successors of
/// `s` with the action-atom bits of that step. Callers include a stuttering
/// self-loop `s -> s` in `edges[s]` for every state.
#[derive(Clone, Debug, Default)]
pub struct Graph {
    pub init: Vec<u32>,
    /// One per state.
    pub state_bits: Vec<Bits>,
    /// One list per state.
    pub edges: Vec<Vec<(u32, Bits)>>,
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
        let pats = |p: &Vec<Bits>| p.capacity() * std::mem::size_of::<Bits>() + p.iter().map(Bits::heap_bytes).sum::<usize>();
        self.init.capacity() * 4
            + self.off.bytes()
            + self.tgt.anon_bytes()
            + self.edge_pat.anon_bytes()
            + self.state_pat.anon_bytes()
            + pats(&self.state_pats)
            + pats(&self.action_pats)
    }

    /// Logical byte size of this CSR graph (including file-backed mapped slices).
    pub fn bytes(&self) -> usize {
        let pats = |p: &Vec<Bits>| p.capacity() * std::mem::size_of::<Bits>() + p.iter().map(Bits::heap_bytes).sum::<usize>();
        self.init.capacity() * 4
            + self.off.bytes()
            + self.tgt.bytes()
            + self.edge_pat.bytes()
            + self.state_pat.bytes()
            + pats(&self.state_pats)
            + pats(&self.action_pats)
    }

    /// Resolve slice backings once into a borrowed view with direct slice
    /// indexing (avoiding per-edge dynamic dispatch for `SliceBuf::Mapped`).
    fn as_view(&self) -> CsrView<'_> {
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

struct CsrView<'a> {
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
    fn from_indices(indices: impl IntoIterator<Item = u32>) -> Self {
        let mut b = Bits::new();
        for i in indices {
            b.set(i, true);
        }
        b
    }

    /// The words of the set without trailing zero words (equal sets have
    /// equal words).
    pub(crate) fn words(&self) -> &[u64] {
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

/// A behavior violating the property: `prefix` from an initial state, then
/// `cycle` repeated forever (the last state of `cycle` steps back to
/// `cycle[0]`; the last prefix state steps to `cycle[0]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Counterexample {
    pub prefix: Vec<u32>,
    pub cycle: Vec<u32>,
}

/// A counterexample that also names the edge taken at each position:
/// each entry is `(state, i)` where `edges[state][i]` is the step leaving that
/// position (so parallel edges with different action bits are disambiguated).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lasso {
    pub prefix: Vec<(u32, u32)>,
    pub cycle: Vec<(u32, u32)>,
}

impl From<Lasso> for Counterexample {
    fn from(l: Lasso) -> Self {
        Counterexample { prefix: l.prefix.into_iter().map(|(s, _)| s).collect(), cycle: l.cycle.into_iter().map(|(s, _)| s).collect() }
    }
}

/// Like [`check_lasso`], on a graph in CSR form.
pub fn check_lasso_csr(g: &Csr, prop: &Ltl, fairness: &[Fairness]) -> Result<(), Lasso> {
    check_lasso_csr_within(g, prop, fairness, &mut |_, _, _| true).unwrap_or(Ok(()))
}

/// What a check did (for statistics; see [`check_lasso_csr_stats`]).
#[derive(Clone, Copy, Debug, Default)]
pub struct CheckStats {
    /// The states of the tableau automaton (one for a conjunction of
    /// recurrence conditions), and how many of them are waiting states,
    /// whose product nodes are not built.
    pub tableau_states: usize,
    pub waiting_states: usize,
    /// The parts of the product built and searched in turn.
    pub parts: usize,
    /// The product built (all parts): nodes and edges.
    pub product_nodes: usize,
    pub product_edges: usize,
    /// Seconds building the tableau and the product, and searching the
    /// product for a fair accepting cycle (with the counterexample).
    pub build_secs: f64,
    pub search_secs: f64,
}

/// The product graph was too large: the memory check given to
/// [`check_lasso_csr_within`] or [`check_lasso_within`] stopped it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exhausted;

/// [`check_lasso_csr`] with a memory check: `within(nodes, edges, bytes)`
/// runs during tableau construction (nodes and edges are zero then) and
/// as the reachable product grows. Bytes include the automaton, its
/// construction scratch/caches, and the product and search allocations.
/// When the callback returns false, construction stops.
pub fn check_lasso_csr_within(
    g: &Csr,
    prop: &Ltl,
    fairness: &[Fairness],
    within: &mut (dyn FnMut(usize, usize, usize) -> bool + Send),
) -> Result<Result<(), Lasso>, Exhausted> {
    check_lasso_csr_stats(g, prop, fairness, 1, within, &mut CheckStats::default())
}

/// [`check_lasso_csr_within`] on up to `threads` threads (independent parts
/// of the product at once; the result does not depend on `threads`; the
/// memory check is given their memory together), also telling what the
/// check did (`stats`).
pub fn check_lasso_csr_stats(
    g: &Csr,
    prop: &Ltl,
    fairness: &[Fairness],
    threads: usize,
    within: &mut (dyn FnMut(usize, usize, usize) -> bool + Send),
    stats: &mut CheckStats,
) -> Result<Result<(), Lasso>, Exhausted> {
    assert_eq!(g.off.len(), g.state_pat.len() + 1, "one edge range and one bitset per state");
    if let Stutter::Implicit { nodes, pat } = g.stutter {
        assert!(nodes as usize <= g.len(), "implicit stuttering node count exceeds graph size");
        if nodes > 0 {
            assert!((pat as usize) < g.action_pats.len(), "implicit stuttering pattern out of bounds");
        }
    }
    let view = g.as_view();
    match search::find_fair_accepting(&view, prop, fairness, threads, within, stats) {
        Ok(Some(l)) => Ok(Err(l)),
        Ok(None) => Ok(Ok(())),
        Err(()) => Err(Exhausted),
    }
}

/// `Ok(())` if every behavior of the graph (infinite path from an initial
/// state) that satisfies all fairness constraints satisfies `prop`.
pub fn check(g: &Graph, prop: &Ltl, fairness: &[Fairness]) -> Result<(), Counterexample> {
    check_lasso(g, prop, fairness).map_err(Counterexample::from)
}

/// Like [`check`], but the counterexample records the edge taken at every step.
pub fn check_lasso(g: &Graph, prop: &Ltl, fairness: &[Fairness]) -> Result<(), Lasso> {
    check_lasso_within(g, prop, fairness, &mut |_, _, _| true).unwrap_or(Ok(()))
}

/// [`check_lasso`] with a memory check, as [`check_lasso_csr_within`].
pub fn check_lasso_within(
    g: &Graph,
    prop: &Ltl,
    fairness: &[Fairness],
    within: &mut (dyn FnMut(usize, usize, usize) -> bool + Send),
) -> Result<Result<(), Lasso>, Exhausted> {
    assert_eq!(g.state_bits.len(), g.edges.len(), "one bitset and one edge list per state");
    match search::find_fair_accepting(g, prop, fairness, 1, within, &mut CheckStats::default()) {
        Ok(Some(l)) => Ok(Err(l)),
        Ok(None) => Ok(Ok(())),
        Err(()) => Err(Exhausted),
    }
}

/// Whether `prop` holds on the lasso whose position `i` has the state-atom
/// bits `states[i]` and whose step leaving position `i` has the action-atom
/// bits `steps[i]`: positions `0..cycle` are the prefix, `cycle..` the cycle
/// (the step leaving the last position goes back to position `cycle`).
///
/// This is TLC's `LiveExprNode.evalOnLasso`, which TLC uses to tell which
/// properties a counterexample violates (`Liveness.findViolatedProperties`).
pub fn eval_lasso<B1: std::borrow::Borrow<Bits>, B2: std::borrow::Borrow<Bits>>(
    prop: &Ltl,
    states: &[B1],
    steps: &[B2],
    cycle: usize,
) -> bool {
    assert!(cycle < states.len() && states.len() == steps.len(), "a lasso with a cycle");
    eval_at(prop, states, steps, cycle, 0)
}

fn eval_at<B1: std::borrow::Borrow<Bits>, B2: std::borrow::Borrow<Bits>>(
    f: &Ltl,
    states: &[B1],
    steps: &[B2],
    cycle: usize,
    pos: usize,
) -> bool {
    // From a position in the prefix, `[]` and `<>` range over the rest of
    // the prefix and the whole cycle; from one in the cycle, over the cycle.
    let from = |pos: usize| if pos < cycle { pos } else { cycle };
    match f {
        Ltl::True => true,
        Ltl::False => false,
        Ltl::State(i) => states[pos].borrow().get(*i),
        Ltl::Action(i) => steps[pos].borrow().get(*i),
        Ltl::Not(x) => !eval_at(x, states, steps, cycle, pos),
        Ltl::And(xs) => xs.iter().all(|x| eval_at(x, states, steps, cycle, pos)),
        Ltl::Or(xs) => xs.iter().any(|x| eval_at(x, states, steps, cycle, pos)),
        Ltl::Always(x) => (from(pos)..states.len()).all(|i| eval_at(x, states, steps, cycle, i)),
        Ltl::Eventually(x) => (from(pos)..states.len()).any(|i| eval_at(x, states, steps, cycle, i)),
    }
}

#[cfg(test)]
mod tests {
    use super::{eval_lasso, Bits, Ltl, Offsets};

    #[test]
    fn lasso_evaluation() {
        // x = 0, 1, 2, then back to 1: state atom 0 is "x = 0", 1 is
        // "x = 2"; action atom 0 is "x' > x".
        let states = [Bits::from_indices([0]), Bits::new(), Bits::from_indices([1])];
        let steps = [Bits::from_indices([0]), Bits::from_indices([0]), Bits::new()];
        let ev = |f: &Ltl| eval_lasso(f, &states, &steps, 1);
        let s = |i| Box::new(Ltl::State(i));
        assert!(ev(&Ltl::Eventually(s(0))));
        assert!(!ev(&Ltl::Always(Box::new(Ltl::Eventually(s(0))))));
        assert!(ev(&Ltl::Always(Box::new(Ltl::Eventually(s(1))))));
        assert!(!ev(&Ltl::Eventually(Box::new(Ltl::Always(Box::new(Ltl::Action(0)))))));
        assert!(ev(&Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::Not(Box::new(Ltl::Action(0)))))))));
        // A stuttering lasso: the cycle is the last state alone.
        assert!(eval_lasso(&Ltl::Eventually(Box::new(Ltl::Always(s(1)))), &states, &[Bits::new(), Bits::new(), Bits::new()], 2));
    }

    #[test]
    fn bits_inline_and_heap() {
        let mut b = Bits::from_indices([0, 5, 63]);
        assert!(b.get(0) && b.get(5) && b.get(63) && !b.get(1) && !b.get(64) && !b.get(1000));
        b.set(130, true);
        assert!(b.get(0) && b.get(63) && b.get(130) && !b.get(129));
        b.set(5, false);
        b.set(500, false);
        assert!(!b.get(5) && !b.get(500));
        assert!(Bits::from_u64(0b100).get(2));
    }

    #[test]
    fn offsets_narrow_widen_and_account() {
        let mut o = Offsets::with_capacity(4, 3);
        assert!(matches!(o, Offsets::U32(_)), "small offsets are u32");
        for x in [0, 1, 3] {
            o.push(x);
        }
        assert!(matches!(o, Offsets::U32(_)));
        assert_eq!((o.get(0), o.get(2)), (0, 3));
        assert_eq!(o.range(1), 1..3);
        assert_eq!(o.len(), 3);
        assert!(!o.is_empty());
        // The push that first exceeds u32::MAX widens the whole table.
        let wide = u32::MAX as usize + 1;
        o.push(wide);
        assert!(matches!(o, Offsets::U64(_)), "offsets past u32::MAX widen");
        assert_eq!((o.get(0), o.get(3)), (0, wide));
        assert_eq!(o.range(0), 0..1);

        // Pre-sized above u32::MAX: u64 from the start.
        let mut big = Offsets::with_capacity(2, wide);
        assert!(matches!(big, Offsets::U64(_)));
        big.push(0);
        big.push(wide);
        big.push(wide + 1);
        assert_eq!((big.get(1), big.get(2)), (wide, wide + 1));

        // From an iterator, and bytes accounting: capacity times width.
        let from_vec = Offsets::from(vec![0, 1, 3]);
        assert_eq!(from_vec, [0, 1, 3].into_iter().collect::<Offsets>());
        let wide_from_vec = Offsets::from(vec![0, wide]);
        assert!(matches!(wide_from_vec, Offsets::U64(_)));
        for o in [from_vec, wide_from_vec] {
            let bytes = match &o {
                Offsets::U32(v) => v.capacity() * 4,
                Offsets::U64(v) => v.capacity() * 8,
            };
            assert_eq!(o.bytes(), bytes);
        }
        assert!(Offsets::default().is_empty());
        assert_eq!(Offsets::default().bytes(), 0);
    }

    #[test]
    fn slice_buf_and_mapped_csr_accounting_and_parity() {
        use super::{check_lasso_csr, Csr, Fairness, Ids, SliceBuf, Stutter};
        use std::sync::Arc;

        // Ring 0 -> 1 -> 2 -> 0; state 0 has bit 0, non-stutter edges have action bit 0.
        let prop = Ltl::Always(Box::new(Ltl::Eventually(Box::new(Ltl::State(0)))));
        let fair = [Fairness { strong: false, enabled: 1, taken: 0 }];
        let state_pats = vec![Bits::from_indices([0, 1]), Bits::from_indices([1])];
        let action_pats = vec![Bits::new(), Bits::from_indices([0])];

        for stutter in [Stutter::Explicit, Stutter::Implicit { nodes: 3, pat: 0 }] {
            let (off_v, tgt_v, ep_v): (Vec<usize>, Vec<u32>, Vec<u32>) = match stutter {
                Stutter::Explicit => (vec![0, 2, 4, 6], vec![1, 0, 2, 1, 0, 2], vec![1, 0, 1, 0, 1, 0]),
                Stutter::Implicit { .. } => (vec![0, 1, 2, 3], vec![1, 2, 0], vec![1, 1, 1]),
            };
            let sp_v = vec![0u8, 1, 1];
            let heap = Csr {
                init: vec![0],
                off: Offsets::from(off_v.clone()),
                tgt: SliceBuf::Heap(tgt_v.clone()),
                edge_pat: Ids::U8(SliceBuf::Heap(ep_v.iter().map(|&x| x as u8).collect())),
                state_pat: Ids::U8(SliceBuf::Heap(sp_v.clone())),
                state_pats: state_pats.clone(),
                action_pats: action_pats.clone(),
                stutter,
            };
            for width in [8u8, 16, 32] {
                let mapped_ep = match width {
                    8 => Ids::U8(SliceBuf::mapped(Arc::new(ep_v.iter().map(|&x| x as u8).collect::<Vec<_>>()))),
                    16 => Ids::U16(SliceBuf::mapped(Arc::new(ep_v.iter().map(|&x| x as u16).collect::<Vec<_>>()))),
                    _ => Ids::U32(SliceBuf::mapped(Arc::new(ep_v.clone()))),
                };
                assert!(mapped_ep.is_mapped());
                assert_eq!(mapped_ep.anon_bytes(), 0);
                assert_eq!(mapped_ep.mapped_bytes(), ep_v.len() * (width as usize / 8));
                let mapped = Csr {
                    init: vec![0],
                    off: Offsets::from(off_v.clone()),
                    tgt: SliceBuf::mapped(Arc::new(tgt_v.clone())),
                    edge_pat: mapped_ep,
                    state_pat: Ids::U8(SliceBuf::Heap(sp_v.clone())),
                    state_pats: state_pats.clone(),
                    action_pats: action_pats.clone(),
                    stutter,
                };
                assert!(mapped.tgt.is_mapped());
                assert_eq!(mapped.tgt.anon_bytes(), 0);
                assert_eq!(mapped.tgt.mapped_bytes(), tgt_v.len() * 4);
                assert!(mapped.anon_bytes() < heap.anon_bytes(), "mapped CSR must not charge tgt/edge_pat as anonymous heap");
                assert!(mapped.bytes() > mapped.anon_bytes());
                // Identical verdicts and lassos both without fairness (violated) and with fairness (holds).
                assert_eq!(check_lasso_csr(&mapped, &prop, &[]), check_lasso_csr(&heap, &prop, &[]));
                assert!(check_lasso_csr(&mapped, &prop, &[]).is_err());
                assert_eq!(check_lasso_csr(&mapped, &prop, &fair), check_lasso_csr(&heap, &prop, &fair));
                assert!(check_lasso_csr(&mapped, &prop, &fair).is_ok());
            }
        }

        // Copy-on-write mutation on a mapped Ids / SliceBuf preserves values.
        let mut ids = Ids::U8(SliceBuf::mapped(Arc::new(vec![1u8, 2, 3])));
        ids.set(1, 300);
        assert!(!ids.is_mapped());
        assert_eq!((ids.get(0), ids.get(1), ids.get(2)), (1, 300, 3));
        ids.push(70_000);
        assert_eq!(ids.get(3), 70_000);

        // Empty-edge graph with implicit stuttering self-loop.
        let empty_edges = Csr {
            init: vec![0],
            off: Offsets::from(vec![0, 0]),
            tgt: SliceBuf::mapped(Arc::new(Vec::<u32>::new())),
            edge_pat: Ids::U8(SliceBuf::mapped(Arc::new(Vec::<u8>::new()))),
            state_pat: Ids::U8(SliceBuf::Heap(vec![0])),
            state_pats: vec![Bits::from_indices([0])],
            action_pats: vec![Bits::new()],
            stutter: Stutter::Implicit { nodes: 1, pat: 0 },
        };
        assert_eq!(empty_edges.edge_count(), 1);
        assert!(check_lasso_csr(&empty_edges, &prop, &[]).is_ok());
    }
}

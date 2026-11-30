//! What the product needs to know about the automaton (and about the
//! graph): the SCCs of the automaton, its waiting states and the weakly
//! connected parts the product is built and searched part by part, and the
//! BFS of the graph that enters those parts from the waiting states.

use std::collections::hash_map::Entry;

use crate::tableau::Automaton;
use crate::{Bits, GraphView};
use tlx_base::hash::{hash_table_bytes, FxMap};

use super::NONE;

/// Dense `(state, automaton state) -> node` maps up to this many entries
/// (`256 MiB`).
pub(super) const DENSE_LIMIT: usize = 1 << 26;

/// Up to this many entries (`256 KiB`), [`NodeMap::new`] allocates the dense
/// table eagerly so small graphs pay no hashing overhead. Between this and
/// [`DENSE_LIMIT`], `NodeMap` starts sparse with zero upfront allocation and
/// promotes to dense once the hash table nears half the dense table's size
/// (subject to the memory budget).
pub(super) const EAGER_DENSE_LIMIT: usize = 1 << 16;

/// The bytes of the sparse `(state, slot) -> node` table at `capacity`.
#[inline]
fn sparse_bytes(capacity: usize) -> usize {
    hash_table_bytes::<(u64, u32)>(capacity)
}

/// Whether the resize about to happen at `cap` would bring `Sparse` to at
/// least half the size of a `Dense` table of `dense_len` entries (`dense_len * 4` B).
///
/// Promoting right before that resize keeps the transient `sparse + dense`
/// peak below `1.5 * dense_bytes` while avoiding the largest hashbrown rehashes
/// on dense parts.
#[inline]
fn should_promote(cap: usize, dense_len: usize) -> bool {
    let dense_bytes = dense_len * 4;
    let next_bytes = sparse_bytes(cap.saturating_mul(2).max(4));
    next_bytes >= dense_bytes / 2
}

/// Budget hooks for [`NodeMap`] growth: the speculative `Sparse -> Dense`
/// promotion and the mandatory `Sparse` table resize. Both are given the
/// transient peak (the old and new allocations together) and the current
/// footprint.
pub(super) trait NodeGrowth {
    /// `promotion`: this is the sparse-to-dense peak, which may be declined to
    /// keep the map sparse; otherwise it is a sparse resize, which stops
    /// insertion when refused.
    fn grow(&mut self, peak_bytes: usize, current_bytes: usize, promotion: bool) -> bool;
}

impl<F: FnMut(usize, usize, bool) -> bool> NodeGrowth for F {
    #[inline]
    fn grow(&mut self, peak_bytes: usize, current_bytes: usize, promotion: bool) -> bool {
        self(peak_bytes, current_bytes, promotion)
    }
}

/// Map from `(graph state, automaton state slot)` to product node ids.
pub(super) enum NodeMap {
    Dense {
        q: usize,
        ids: Vec<u32>,
    },
    Sparse {
        map: FxMap<u64, u32>,
        /// Number of automaton slots per state (used when promoting to `Dense`).
        q: usize,
        /// Target dense table length `n * q`, or `0` when promotion is disabled
        /// (`n * q > DENSE_LIMIT`, overflow, or previously declined by budget).
        dense_len: usize,
    },
}

impl NodeMap {
    /// Upfront bytes allocated by [`NodeMap::new(n, q)`].
    pub(super) fn initial_bytes(n: usize, q: usize) -> usize {
        match n.checked_mul(q) {
            Some(len) if len <= EAGER_DENSE_LIMIT => len * 4,
            _ => 0,
        }
    }

    pub(super) fn new(n: usize, q: usize) -> Self {
        Self::with_eager_limit(n, q, EAGER_DENSE_LIMIT)
    }

    fn with_eager_limit(n: usize, q: usize, eager_limit: usize) -> Self {
        match n.checked_mul(q) {
            Some(len) if len <= eager_limit.min(DENSE_LIMIT) => NodeMap::Dense { q, ids: vec![NONE; len] },
            Some(len) if len <= DENSE_LIMIT => NodeMap::Sparse { map: FxMap::default(), q, dense_len: len },
            _ => NodeMap::Sparse { map: FxMap::default(), q: 0, dense_len: 0 },
        }
    }

    /// The id of `(s, q)`, inserting `fresh` if absent. Returns `(id,
    /// inserted, resized)` where `resized` reports that a sparse table resize
    /// was admitted (the caller then settles its memory accounting).
    ///
    /// When a promotable `Sparse` table is about to resize to at least half of
    /// the equivalent `Dense` table's size, `growth.grow(peak, cur, true)` is
    /// checked before allocating `Dense`; if it returns `false`, promotion is
    /// permanently disabled on this map. A resize that is still needed then
    /// (and every later one) is checked with `growth.grow(peak, cur, false)`:
    /// `None` stops insertion instead of allocating past the budget.
    #[inline]
    pub(super) fn get_or_insert(&mut self, s: u32, q: u32, fresh: u32, growth: &mut dyn NodeGrowth) -> Option<(u32, bool, bool)> {
        match self {
            NodeMap::Dense { q: nq, ids } => {
                let slot = &mut ids[s as usize * *nq + q as usize];
                if *slot == NONE {
                    *slot = fresh;
                    Some((fresh, true, false))
                } else {
                    Some((*slot, false, false))
                }
            }
            NodeMap::Sparse { map, q: nq, dense_len } => {
                let key = sparse_key(s, q);
                let full = map.len() >= map.capacity();
                // A lookup never needs the table to grow: check for the key
                // before either growth probe, so a back edge to a known node
                // in a full table cannot spuriously exhaust the budget.
                if full {
                    if let Some(&id) = map.get(&key) {
                        return Some((id, false, false));
                    }
                }
                if *dense_len > 0 && full && should_promote(map.capacity(), *dense_len) {
                    let cur_bytes = sparse_bytes(map.capacity());
                    let dense_bytes = *dense_len * 4;
                    if growth.grow(cur_bytes.saturating_add(dense_bytes), cur_bytes, true) {
                        let nq = *nq;
                        let mut ids = vec![NONE; *dense_len];
                        for (&k, &id) in map.iter() {
                            let (ms, mq) = unpack_sparse_key(k);
                            ids[ms * nq + mq] = id;
                        }
                        ids[s as usize * nq + q as usize] = fresh;
                        *self = NodeMap::Dense { q: nq, ids };
                        return Some((fresh, true, false));
                    }
                    *dense_len = 0;
                }
                let resized = full;
                if resized {
                    // A full table's insert rehashes into a table twice the
                    // size: check that transient peak before allocating it.
                    let cur_bytes = sparse_bytes(map.capacity());
                    let grown_bytes = sparse_bytes(map.capacity().saturating_mul(2).max(4));
                    if !growth.grow(cur_bytes.saturating_add(grown_bytes), cur_bytes, false) {
                        return None;
                    }
                }
                match map.entry(key) {
                    Entry::Occupied(e) => Some((*e.get(), false, false)),
                    Entry::Vacant(e) => {
                        e.insert(fresh);
                        Some((fresh, true, resized))
                    }
                }
            }
        }
    }

    pub(super) fn bytes(&self) -> usize {
        match self {
            NodeMap::Dense { ids, .. } => ids.capacity() * 4,
            NodeMap::Sparse { map, .. } => sparse_bytes(map.capacity()),
        }
    }
}

/// The sparse map's key of `(s, q)`: the state in the low half. FxHasher's
/// finishing rotation fills the bucket index's bits past 26 from the key's
/// low bits, so keyed `(s << 32) | q` all states of one slot share at most
/// 2^26 home buckets, and past that many states the probe sequences grow
/// without bound.
#[inline]
fn sparse_key(s: u32, q: u32) -> u64 {
    (u64::from(q) << 32) | u64::from(s)
}

#[inline]
fn unpack_sparse_key(key: u64) -> (usize, usize) {
    ((key as u32) as usize, (key >> 32) as usize)
}

/// What the product needs to know about the states of the automaton.
///
/// A product node can be on an accepting cycle only if its automaton state
/// is in an accepting SCC of the automaton (one with a cycle and a state in
/// every acceptance set): the cycle projects onto one. The nodes of other
/// states are built for reachability and the BFS tree only, and the
/// product keeps only the edges inside an accepting automaton SCC.
///
/// A *waiting* state is initial, has no literals and a self-loop, and is
/// not in an accepting SCC: the "not yet" branch of a `<>` that the
/// negations of `P ~> Q`, `[]<>P` and `<>[]P` start with. Its product
/// nodes are all reachable states of the graph, along the graph's own
/// steps, so they are not built (they would copy the graph once per such
/// state): the steps out of them enter the other states from the graph's
/// BFS tree (`GraphBfs`).
///
/// Without the waiting states, the automaton falls apart into weakly
/// connected components (one per `~>` of a conjunction, say), whose
/// product nodes no edge connects: each `Part` with an accepting SCC is
/// built and searched on its own, in turn.
pub(super) struct AutInfo {
    /// The automaton SCC of each state.
    scc: Vec<u32>,
    /// Whether the state is in an accepting automaton SCC.
    pub(super) live: Vec<bool>,
    /// Whether the state is a waiting state (its nodes are not built).
    pub(super) wait: Vec<bool>,
    /// The index of each state among the states of its part (`NONE` for
    /// waiting states and states of no part).
    pub(super) slot: Vec<u32>,
    /// The parts with an accepting SCC, by their first state.
    pub(super) parts: Vec<Part>,
}

/// A weakly connected component of the automaton without its waiting
/// states (see `AutInfo`).
pub(super) struct Part {
    /// Its states, ascending.
    pub(super) states: Vec<u32>,
    /// Its states that a waiting state steps to, ascending.
    pub(super) entries: Vec<u32>,
}

impl AutInfo {
    pub(super) fn new(aut: &Automaton) -> AutInfo {
        let n = aut.states.len();
        let scc = automaton_sccs(aut);
        let comps = scc.iter().map(|&c| c as usize + 1).max().unwrap_or(0);
        let acc = aut.num_acc;
        let (mut cyclic, mut cover) = (vec![false; comps], vec![false; comps * acc]);
        for (q, a) in aut.states.iter().enumerate() {
            let c = scc[q] as usize;
            cyclic[c] |= a.succ.iter().any(|&q2| scc[q2 as usize] as usize == c);
            for (i, &x) in a.acc.iter().enumerate() {
                cover[c * acc + i] |= x;
            }
        }
        let live: Vec<bool> = scc.iter().map(|&c| cyclic[c as usize] && cover[c as usize * acc..][..acc].iter().all(|&x| x)).collect();
        let wait: Vec<bool> = (0..n)
            .map(|q| {
                let a = &aut.states[q];
                !live[q]
                    && a.state_lits.is_empty()
                    && a.action_lits.is_empty()
                    && a.succ.contains(&(q as u32))
                    && aut.init.contains(&(q as u32))
            })
            .collect();
        // The weakly connected components without the waiting states
        // (union-find).
        let mut up: Vec<u32> = (0..n as u32).collect();
        fn root(up: &mut [u32], mut q: u32) -> u32 {
            while up[q as usize] != q {
                up[q as usize] = up[up[q as usize] as usize];
                q = up[q as usize];
            }
            q
        }
        for (q, a) in aut.states.iter().enumerate() {
            for &q2 in a.succ.iter().filter(|&&q2| !wait[q] && !wait[q2 as usize]) {
                let (r, r2) = (root(&mut up, q as u32), root(&mut up, q2));
                up[r.max(r2) as usize] = r.min(r2);
            }
        }
        let mut slot = vec![NONE; n];
        let mut parts: Vec<Part> = Vec::new();
        let mut part_of = vec![NONE; n];
        for q in (0..n).filter(|&q| !wait[q]) {
            let r = root(&mut up, q as u32) as usize;
            if part_of[r] == NONE {
                part_of[r] = parts.len() as u32;
                parts.push(Part { states: Vec::new(), entries: Vec::new() });
            }
            let part = &mut parts[part_of[r] as usize];
            slot[q] = part.states.len() as u32;
            part.states.push(q as u32);
        }
        for q in (0..n).filter(|&q| wait[q]) {
            for &q2 in aut.states[q].succ.iter().filter(|&&q2| !wait[q2 as usize]) {
                let part = &mut parts[part_of[root(&mut up, q2) as usize] as usize];
                if !part.entries.contains(&q2) {
                    part.entries.push(q2);
                }
            }
        }
        for part in &mut parts {
            part.entries.sort_unstable();
        }
        // (A part without an accepting SCC has no accepting cycle.)
        parts.retain(|part| part.states.iter().any(|&q| live[q as usize]));
        AutInfo { scc, live, wait, slot, parts }
    }

    pub(super) fn bytes(&self) -> usize {
        self.scc.capacity() * 4
            + self.live.capacity()
            + self.wait.capacity()
            + self.slot.capacity() * 4
            + self.parts.iter().map(|p| (p.states.capacity() + p.entries.capacity()) * 4 + std::mem::size_of::<Part>()).sum::<usize>()
    }

    /// Whether some part is entered from a waiting state.
    pub(super) fn waiting(&self) -> bool {
        self.parts.iter().any(|p| !p.entries.is_empty())
    }

    /// Whether the product keeps its edges from automaton state `q` to `q2`
    /// (see `AutInfo`).
    #[inline]
    pub(super) fn keeps(&self, q: u32, q2: u32) -> bool {
        self.live[q as usize] && self.scc[q as usize] == self.scc[q2 as usize]
    }
}

/// The SCC of each state of the automaton (iterative Tarjan).
fn automaton_sccs(aut: &Automaton) -> Vec<u32> {
    let n = aut.states.len();
    let (mut index, mut low, mut comp) = (vec![NONE; n], vec![0u32; n], vec![NONE; n]);
    let (mut counter, mut comps) = (0u32, 0u32);
    let mut stack: Vec<usize> = Vec::new();
    let mut call: Vec<(usize, usize)> = Vec::new();
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        index[root] = counter;
        low[root] = counter;
        counter += 1;
        stack.push(root);
        call.push((root, 0));
        while let Some(&(v, i)) = call.last() {
            if let Some(&w) = aut.states[v].succ.get(i) {
                call.last_mut().expect("frame").1 += 1;
                let w = w as usize;
                if index[w] == NONE {
                    index[w] = counter;
                    low[w] = counter;
                    counter += 1;
                    stack.push(w);
                    call.push((w, 0));
                } else if comp[w] == NONE {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            call.pop();
            if let Some(&(u, _)) = call.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                loop {
                    let w = stack.pop().expect("tarjan stack");
                    comp[w] = comps;
                    if w == v {
                        break;
                    }
                }
                comps += 1;
            }
        }
    }
    comp
}

/// The graph's BFS from its initial states, for the product nodes of
/// waiting states (see `AutInfo`).
pub(super) struct GraphBfs {
    /// For each state with a step into it from a reachable state, such a
    /// step from a nearest one: `(source, edge index)` (`NONE` if none).
    /// For a state that is not initial, its BFS tree parent.
    pub(super) into: Vec<(u32, u32)>,
    /// The states with a step into them, by the distance of that step's
    /// source (ascending).
    pub(super) order: Vec<u32>,
    /// One bit per entry of `order`: set when the entry begins a BFS level,
    /// so the entries are entered at distances `1, 2, ...` in order (every
    /// level that discovers a state adds at least one entry). Fixed at
    /// `0.125 B/state`, whatever the graph's depth.
    level_start: Vec<u64>,
    /// The graph's initial states, the roots of the BFS (for
    /// [`Product::prefix`]).
    init: Bits,
}

impl GraphBfs {
    pub(super) fn new<G: GraphView>(g: &G) -> GraphBfs {
        let n = g.num_states();
        // Pre-sized: `Bits::set` would grow the set word by word.
        let mut visited = vec![0u64; n.div_ceil(64)];
        let mut level_start = vec![0u64; n.div_ceil(64)];
        let mut into = vec![(NONE, 0); n];
        let (mut queue, mut order) = (Vec::with_capacity(n), Vec::with_capacity(n));
        for &s in g.init() {
            let (w, m) = ((s / 64) as usize, 1u64 << (s % 64));
            if visited[w] & m == 0 {
                visited[w] |= m;
                queue.push(s);
            }
        }
        let init = init_bits(g);
        // The distance of the states being expanded (`cur_dist`) and the
        // number of queue entries up to the end of their level; the entries
        // of `order` they add are entered at `cur_dist + 1`.
        let (mut k, mut cur_dist, mut level_end) = (0, 0u32, queue.len());
        let mut last_dist = 0u32;
        while k < queue.len() {
            if k == level_end {
                cur_dist += 1;
                level_end = queue.len();
            }
            let s = queue[k];
            k += 1;
            let entry_dist = cur_dist + 1;
            for li in 0..g.degree(s) {
                let t = g.edge(s, li).0;
                if into[t as usize].0 == NONE {
                    into[t as usize] = (s, li as u32);
                    if entry_dist != last_dist {
                        // (A level that discovers a state adds an entry, so
                        // the distances have no gaps.)
                        debug_assert_eq!(entry_dist, last_dist + 1, "BFS level adds no order entry");
                        last_dist = entry_dist;
                        level_start[order.len() / 64] |= 1 << (order.len() % 64);
                    }
                    order.push(t);
                }
                let (w, m) = ((t / 64) as usize, 1u64 << (t % 64));
                if visited[w] & m == 0 {
                    visited[w] |= m;
                    queue.push(t);
                }
            }
        }
        GraphBfs { into, order, level_start, init }
    }

    /// The memory of the BFS of a graph of `n` states (bytes; with its
    /// temporary queue, visited and level-start bitsets while it runs, and
    /// its initial-state bitset in the worst case): an upper bound for every
    /// graph topology.
    pub(super) fn bytes_for(n: usize) -> usize {
        let words = n.div_ceil(64) * 8;
        n * 16 + words * 2 + if n > 64 { words } else { 0 }
    }

    pub(super) fn bytes(&self) -> usize {
        self.into.capacity() * 8 + self.order.capacity() * 4 + self.level_start.capacity() * 8 + self.init.heap_bytes()
    }

    /// Whether entry `i` of `order` begins a BFS level, i.e. its distance is
    /// one more than the previous entry's (`1` for entry 0).
    #[inline]
    pub(super) fn starts_level(&self, i: usize) -> bool {
        self.level_start.get(i / 64).is_some_and(|w| (w >> (i % 64)) & 1 == 1)
    }

    /// Whether `s` is an initial state of the graph: the root above a step
    /// `into[s]` entered from a waiting state.
    #[inline]
    pub(super) fn is_init(&self, s: u32) -> bool {
        self.init.get(s)
    }
}

/// The set of the graph's initial states, pre-sized for its largest one
/// (inline when they fit one word).
fn init_bits<G: GraphView>(g: &G) -> Bits {
    let words = g.init().iter().map(|&s| s as usize / 64 + 1).max().unwrap_or(0);
    let mut ws = vec![0u64; words];
    for &s in g.init() {
        ws[s as usize / 64] |= 1 << (s % 64);
    }
    Bits::from_boxed_words(ws.into_boxed_slice())
}

#[cfg(test)]
mod tests {
    use super::{sparse_bytes, sparse_key, GraphBfs, NodeMap, DENSE_LIMIT, EAGER_DENSE_LIMIT, NONE};
    use crate::{Bits, Graph, GraphView};
    use std::collections::{HashSet, VecDeque};
    use std::hash::BuildHasher;
    use tlx_base::hash::FxBuildHasher;

    /// The waiting-state BFS keeps a pre-sized visited bitset instead of a
    /// per-state distance array and records where each level begins as one
    /// bit per entry of `order`: it takes about `12.125 B/state` (not `16`),
    /// and its construction peak stays below `16.5 B/state` (not `20`).
    #[test]
    #[cfg_attr(miri, ignore)]
    fn graph_bfs_level_starts_and_bitsets_are_compact() {
        let n = 100_000u32;
        let mut g =
            Graph { init: vec![0, n / 2], state_bits: (0..n).map(|_| Bits::new()).collect(), edges: Vec::with_capacity(n as usize) };
        // A ring with a 1000-state jump: the BFS has a handful of levels, and
        // both initial states are entered by a predecessor (each is on the
        // ring).
        for s in 0..n {
            g.edges.push(vec![((s + 1) % n, Bits::new()), ((s + 1000) % n, Bits::new())]);
        }
        let bfs = GraphBfs::new(&g);

        // The reference distance of each state, by a plain BFS.
        let mut dist = vec![NONE; n as usize];
        let mut queue = VecDeque::new();
        for &s in g.init() {
            dist[s as usize] = 0;
            queue.push_back(s);
        }
        while let Some(s) = queue.pop_front() {
            for li in 0..g.degree(s) {
                let t = g.edge(s, li).0;
                if dist[t as usize] == NONE {
                    dist[t as usize] = dist[s as usize] + 1;
                    queue.push_back(t);
                }
            }
        }

        // Every state is entered (the ring reaches both initial states from a
        // predecessor), and the level-start bits give the distance of the
        // step chain that entered the state.
        assert_eq!(bfs.order.len(), n as usize);
        let mut dt = 1;
        for (i, &t) in bfs.order.iter().enumerate() {
            if i > 0 && bfs.starts_level(i) {
                dt += 1;
            }
            let (u, _) = bfs.into[t as usize];
            assert_ne!(u, NONE, "entered state {t} has no step into it");
            assert_eq!(dt, dist[u as usize] + 1, "entry distance of state {t}");
        }
        assert!(bfs.is_init(0) && bfs.is_init(n / 2));
        assert!(!bfs.is_init(1) && !bfs.is_init(n / 2 + 1));

        let bytes = bfs.bytes();
        assert!(bytes >= 12 * n as usize && bytes < 13 * n as usize, "{bytes} bytes for {n} states");
        let peak = GraphBfs::bytes_for(n as usize);
        assert!(peak >= 16 * n as usize && (peak as f64) < 16.5 * n as f64, "{peak} bytes for {n} states");
    }

    /// The same bounds at maximum BFS depth: a ring's BFS has one level per
    /// state (`n` levels), yet the level starts are one bit per `order`
    /// entry, so the retained size stays about `12.1 B/state` and
    /// `bytes_for` stays below `16.5 B/state`.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn graph_bfs_is_compact_at_maximum_depth() {
        let n = 100_000u32;
        let g = Graph {
            init: vec![0],
            state_bits: (0..n).map(|_| Bits::new()).collect(),
            edges: (0..n).map(|s| vec![((s + 1) % n, Bits::new())]).collect(),
        };
        let bfs = GraphBfs::new(&g);
        // The directed ring enters every state: `1, 2, ..., n - 1`, then `0`
        // from `n - 1`, at one entry per level.
        assert_eq!(bfs.order.len(), n as usize);
        let mut dt = 1;
        let mut levels = 1usize;
        for i in 0..bfs.order.len() {
            if i > 0 && bfs.starts_level(i) {
                dt += 1;
                levels += 1;
            }
            assert_eq!(dt, i as u32 + 1, "one entry per level at index {i}");
        }
        assert_eq!(levels, n as usize, "the ring's BFS depth is its state count");

        let bytes = bfs.bytes();
        assert!(bytes >= 12 * n as usize && bytes <= 12 * n as usize + n as usize / 4 + 64, "{bytes} bytes for {n} states");
        let peak = GraphBfs::bytes_for(n as usize);
        assert!(peak >= 16 * n as usize && (peak as f64) < 16.5 * n as f64, "{peak} bytes for {n} states");
    }

    /// The sparse keys of distinct states spread over a table past 2^26
    /// buckets: 2^20 states of one slot land in about as many 16-bucket
    /// probe groups of a 2^28-bucket table (94%), and the bucket index's
    /// bits 26 and 27 take every value. Keyed `(s << 32) | q`, those bits
    /// were fixed by the slot (82% of the groups), and the liveness check
    /// of a 176M-state graph ran for more than three hours without ending.
    // A pure `FxHasher` statistics check over 2^20 entries (no `unsafe`); a
    // smaller sample would defeat testing bucket bits 26-27.
    // `node_map_keys_by_state_and_slot` still covers `sparse_key` and
    // `NodeMap::Sparse` under Miri.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn sparse_keys_spread_past_two_to_the_26_buckets() {
        let n = 1u32 << 20;
        let mask = (1u64 << 28) - 1;
        let hash = |s: u32| FxBuildHasher::default().hash_one(sparse_key(s, 1));
        let groups: HashSet<u64> = (0..n).map(|s| (hash(s) & mask) >> 4).collect();
        assert!(groups.len() as f64 > 0.9 * f64::from(n), "{} groups", groups.len());
        let high: HashSet<u64> = (0..n).map(|s| (hash(s) & mask) >> 26).collect();
        assert_eq!(high.len(), 4, "bits 26 and 27 of the bucket index: {high:?}");
    }

    /// `NodeMap` keys by `(state, slot)`: an existing pair keeps its id and
    /// reports no insertion, a new one gets the next id once across eager
    /// dense, promotable sparse, permanent sparse, and overflowed sizes.
    #[test]
    fn node_map_keys_by_state_and_slot() {
        assert_eq!(NodeMap::initial_bytes(4, 3), 48);
        assert_eq!(NodeMap::initial_bytes(EAGER_DENSE_LIMIT, 1), EAGER_DENSE_LIMIT * 4);
        assert_eq!(NodeMap::initial_bytes(EAGER_DENSE_LIMIT + 1, 1), 0);
        assert_eq!(NodeMap::initial_bytes(1, DENSE_LIMIT + 1), 0);
        assert_eq!(NodeMap::initial_bytes(usize::MAX, 2), 0);

        let mut dense = NodeMap::new(4, 3);
        let mut promotable = NodeMap::new(EAGER_DENSE_LIMIT, 2);
        let mut sparse = NodeMap::new(1, DENSE_LIMIT + 1);
        let mut overflow = NodeMap::new(usize::MAX, 2);
        assert!(matches!(dense, NodeMap::Dense { .. }));
        assert!(matches!(promotable, NodeMap::Sparse { dense_len, .. } if dense_len == EAGER_DENSE_LIMIT * 2));
        assert!(matches!(sparse, NodeMap::Sparse { dense_len: 0, .. }));
        assert!(matches!(overflow, NodeMap::Sparse { dense_len: 0, .. }));
        assert_eq!(promotable.bytes(), 0);
        assert_eq!(sparse.bytes(), 0);
        assert_eq!(overflow.bytes(), 0);

        let pairs = [(0u32, 0u32), (2, 1), (3, 2), (0, 0), (2, 1), (3, 0)];
        for map in [&mut dense, &mut promotable, &mut sparse, &mut overflow] {
            let mut next = 0u32;
            let mut got = Vec::new();
            for &(s, q) in &pairs {
                let (id, fresh, _) = map.get_or_insert(s, q, next, &mut |_, _, _| true).expect("growth fits");
                if fresh {
                    next += 1;
                }
                got.push((id, fresh));
            }
            assert_eq!(got, [(0, true), (1, true), (2, true), (0, false), (1, false), (3, true)]);
            assert!(map.bytes() > 0);
        }
    }

    /// A promotable `Sparse` map promotes to `Dense` once the next resize
    /// reaches half the dense size, accounting for the transient `sparse +
    /// dense` peak before allocating and preserving every existing id.
    #[test]
    fn node_map_promotes_sparse_to_dense_preserving_ids() {
        let (n, q) = (16usize, 4usize);
        let dense_bytes = n * q * 4;
        let mut map = NodeMap::with_eager_limit(n, q, 0);
        assert!(matches!(map, NodeMap::Sparse { dense_len: 64, .. }));
        assert_eq!(map.bytes(), 0);

        let mut promoted_at = None;
        let mut inserted = Vec::new();
        for id in 0..(n * q) as u32 {
            let s = id / q as u32;
            let slot = id % q as u32;
            let before = map.bytes();
            let (got, fresh, _) = map
                .get_or_insert(s, slot, id, &mut |peak, cur, promotion| {
                    if promotion {
                        assert_eq!(cur, before);
                        assert_eq!(peak, cur + dense_bytes);
                        assert!(promoted_at.is_none(), "promotion runs at most once");
                        promoted_at = Some(id);
                    }
                    true
                })
                .expect("growth fits");
            assert_eq!((got, fresh), (id, true));
            inserted.push((s, slot, id));
            // Re-looking up an existing key right at capacity must not trigger
            // promotion or change its id.
            let (dup, dup_fresh, _) =
                map.get_or_insert(s, slot, u32::MAX - 1, &mut |_, _, _| panic!("duplicate must not promote")).expect("duplicate");
            assert_eq!((dup, dup_fresh), (id, false));
        }

        let trigger = promoted_at.expect("dense table must promote");
        assert!(trigger > 0 && (trigger as usize) < n * q, "promoted after {trigger} entries");
        assert!(matches!(map, NodeMap::Dense { q: 4, .. }));
        assert!(map.bytes() >= dense_bytes);
        for &(s, slot, id) in &inserted {
            let got = map.get_or_insert(s, slot, u32::MAX - 1, &mut |_, _, _| panic!("already dense")).expect("dense lookup");
            assert_eq!((got.0, got.1), (id, false));
        }
    }

    /// When the budget declines the transient `sparse + dense` peak, `NodeMap`
    /// disables promotion permanently and continues in `Sparse` mode without
    /// losing ids or re-probing the budget on later resizes.
    #[test]
    fn node_map_declined_promotion_stays_sparse() {
        let (n, q) = (16usize, 4usize);
        let dense_bytes = n * q * 4;
        let mut map = NodeMap::with_eager_limit(n, q, 0);
        let mut probes = 0usize;

        for id in 0..(n * q) as u32 {
            let s = id / q as u32;
            let slot = id % q as u32;
            let (got, fresh, _) = map
                .get_or_insert(s, slot, id, &mut |peak, cur, promotion| {
                    if promotion {
                        probes += 1;
                        assert_eq!(peak, cur + dense_bytes);
                        false
                    } else {
                        true
                    }
                })
                .expect("sparse growth fits");
            assert_eq!((got, fresh), (id, true));
        }

        assert_eq!(probes, 1, "declined promotion must not re-probe on later resizes");
        assert!(matches!(map, NodeMap::Sparse { dense_len: 0, .. }));
        assert!(map.bytes() > 0);
        for id in 0..(n * q) as u32 {
            let (s, slot) = (id / q as u32, id % q as u32);
            let got = map.get_or_insert(s, slot, u32::MAX - 1, &mut |_, _, _| panic!("promotion disabled")).expect("lookup");
            assert_eq!((got.0, got.1), (id, false));
        }
    }

    /// A lookup of a key already in a full `Sparse` table needs no growth:
    /// the key is found before either budget probe. Only an absent key asks
    /// for the rehash peak.
    #[test]
    fn node_map_full_sparse_lookup_does_not_probe_growth() {
        let (n, q) = (16usize, 4usize);
        let mut map = NodeMap::with_eager_limit(n, q, 0);
        let mut next = 0u32;
        loop {
            let (s, slot) = (next / q as u32, next % q as u32);
            let (got, fresh, _) =
                map.get_or_insert(s, slot, next, &mut |_: usize, _: usize, promotion: bool| !promotion).expect("sparse growth fits");
            assert_eq!((got, fresh), (next, true));
            next += 1;
            if matches!(&map, NodeMap::Sparse { map, dense_len: 0, .. } if map.len() == map.capacity()) {
                break;
            }
            assert!(next < (n * q) as u32 + 64, "must reach a full sparse table");
        }
        for id in 0..next {
            let (s, slot) = (id / q as u32, id % q as u32);
            let got = map.get_or_insert(s, slot, u32::MAX - 1, &mut |_: usize, _: usize, _: bool| {
                panic!("a lookup of a known key must not probe growth")
            });
            assert_eq!(got, Some((id, false, false)), "known key {id}");
        }
        let (s, slot) = (next / q as u32, next % q as u32);
        let mut probed = false;
        let got = map.get_or_insert(s, slot, next, &mut |_: usize, cur: usize, promotion: bool| {
            assert!(!promotion, "promotion is disabled");
            assert!(cur > 0);
            probed = true;
            true
        });
        assert!(probed, "an absent key in a full table must request growth");
        assert_eq!(got, Some((next, true, true)));
    }

    /// After dense promotion is declined, a `Sparse` table resize is a
    /// mandatory growth: when the budget refuses its transient `old + new`
    /// peak, `get_or_insert` returns `None` before the table rehashes, leaving
    /// the map (and its accounted bytes) untouched.
    #[test]
    fn node_map_sparse_resize_is_budget_checked_after_declined_promotion() {
        let (n, q) = (16usize, 4usize);
        let mut map = NodeMap::with_eager_limit(n, q, 0);
        let mut next = 0u32;
        let mut dense_probes = 0usize;
        // Fill to the next full sparse table, declining the promotion and
        // allowing every resize until then.
        loop {
            let (s, slot) = (next / q as u32, next % q as u32);
            let (got, fresh, _) = map
                .get_or_insert(s, slot, next, &mut |_, _, promotion| {
                    if promotion {
                        dense_probes += 1;
                        false
                    } else {
                        true
                    }
                })
                .expect("sparse growth fits");
            assert_eq!((got, fresh), (next, true));
            next += 1;
            if matches!(&map, NodeMap::Sparse { map, dense_len: 0, .. } if map.len() == map.capacity()) {
                break;
            }
            assert!(next < (n * q) as u32 + 64, "must reach a full sparse table");
        }
        assert_eq!(dense_probes, 1);
        let before = map.bytes();
        let (len_before, cap_before) = match &map {
            NodeMap::Sparse { map, .. } => (map.len(), map.capacity()),
            NodeMap::Dense { .. } => unreachable!(),
        };
        let (s, slot) = (next / q as u32, next % q as u32);
        let refused = map.get_or_insert(s, slot, next, &mut |peak: usize, cur: usize, promotion: bool| {
            assert!(!promotion, "promotion is already disabled");
            assert_eq!(cur, before);
            assert_eq!(peak, cur + sparse_bytes(cap_before.saturating_mul(2).max(4)), "the post-resize peak");
            false
        });
        assert!(refused.is_none(), "a refused sparse resize must not insert");
        assert_eq!(map.bytes(), before, "no bytes are allocated");
        assert_eq!(
            match &map {
                NodeMap::Sparse { map, .. } => map.len(),
                NodeMap::Dense { .. } => unreachable!(),
            },
            len_before,
            "the table is unchanged"
        );
        // A passing control admits the same resize and inserts the node.
        let after = map.get_or_insert(s, slot, next, &mut |_: usize, _: usize, promotion: bool| {
            assert!(!promotion);
            true
        });
        let (id, fresh, resized) = after.expect("admitted sparse resize");
        assert_eq!((id, fresh, resized), (next, true, true));
        assert!(map.bytes() > before);
    }

    /// Real default thresholds (`EAGER_DENSE_LIMIT < n * q <= DENSE_LIMIT`)
    /// start sparse with zero upfront bytes and promote once density grows.
    #[test]
    #[cfg_attr(miri, ignore)]
    fn node_map_default_thresholds_promote() {
        let (n, q) = (20_000usize, 4usize); // 80_000 > EAGER_DENSE_LIMIT (65_536)
        assert_eq!(NodeMap::initial_bytes(n, q), 0);
        let mut map = NodeMap::new(n, q);
        assert!(matches!(map, NodeMap::Sparse { dense_len: 80_000, .. }));
        assert_eq!(map.bytes(), 0);

        let mut promoted = false;
        for id in 0..10_000u32 {
            let (s, slot) = (id / q as u32, id % q as u32);
            let (got, fresh, _) = map
                .get_or_insert(s, slot, id, &mut |peak, cur, promotion| {
                    if promotion {
                        assert_eq!(peak, cur + n * q * 4);
                        promoted = true;
                    }
                    true
                })
                .expect("growth fits");
            assert_eq!((got, fresh), (id, true));
        }
        assert!(promoted);
        assert!(matches!(map, NodeMap::Dense { q: 4, .. }));
        assert!(map.bytes() >= n * q * 4);
        for id in 0..10_000u32 {
            let (s, slot) = (id / q as u32, id % q as u32);
            let got = map.get_or_insert(s, slot, u32::MAX - 1, &mut |_, _, _| panic!("already dense")).expect("lookup");
            assert_eq!((got.0, got.1), (id, false));
        }
    }
}

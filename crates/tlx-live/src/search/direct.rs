//! Direct search over the behavior graph for a tableau part with one
//! non-waiting automaton state: the product of such a part is the graph
//! itself, so the search reads the recorded (possibly file-backed) edges in
//! place instead of materializing a `Product` CSR copy of them. Because the
//! graph is its own product, the SCC arrays cover every graph state; every
//! direct allocation (the reachability bitset, a sparse part's SCC arrays and
//! the counterexample prefix tree) is speculative, and a declined one makes
//! the part fall back to the materialized product, whose arrays cover only the
//! reachable states, so a raised budget cannot turn a found counterexample
//! into `Exhausted`.

use std::collections::VecDeque;
use std::ops::Range;

use crate::recurrence::Condition;
use crate::tableau::Automaton;
use crate::{Bits, CheckStats, CsrView, Fairness, Lasso};

use super::accepting::Search;
use super::product::{lits_hold, Budget, Check, GUARD_EVERY, SEARCH_NODE_BYTES};
use super::{Prod, NONE};

/// A part with one non-waiting automaton state `q` as a [`Prod`]: product
/// node `v` is graph state `v` paired with `q`. The automaton state must
/// self-loop (otherwise no product edge exists) and be initial (otherwise no
/// product node is reachable), so an edge of the product is a graph step
/// whose action atoms satisfy `q`'s literals and whose target satisfies its
/// state atoms; only the graph states reached that way from `g.init()` are
/// live.
pub(super) struct DirectProd<'a> {
    g: &'a CsrView<'a>,
    aut: &'a Automaton,
    q: u32,
    recurrence: &'a [Condition],
    persist: &'a [Condition],
    /// The reachable graph states, one bit each.
    reached: Vec<u64>,
}

#[inline]
fn is_set(words: &[u64], v: u32) -> bool {
    words.get(v as usize / 64).is_some_and(|w| (w >> (v % 64)) & 1 == 1)
}

#[inline]
fn set(words: &mut [u64], v: u32) {
    words[v as usize / 64] |= 1 << (v % 64);
}

impl DirectProd<'_> {
    /// The automaton state of every product node.
    #[inline]
    fn a(&self) -> &crate::tableau::AState {
        &self.aut.states[self.q as usize]
    }

    /// The graph step at position `li` of `v`'s out-edges if it satisfies
    /// `q`'s literals on the step and on its target: its target and bits.
    #[inline]
    fn step(&self, v: u32, li: usize) -> Option<(u32, &Bits)> {
        let (t, bits) = self.g.edge(v, li);
        let a = self.a();
        (lits_hold(&a.action_lits, bits) && lits_hold(&a.state_lits, self.g.state_bits(t))).then_some((t, bits))
    }
}

impl Prod for DirectProd<'_> {
    fn len(&self) -> usize {
        self.g.num_states()
    }

    #[inline]
    fn out(&self, v: u32) -> Range<usize> {
        0..self.g.degree(v)
    }

    #[inline]
    fn tgt(&self, v: u32, e: usize) -> u32 {
        self.g.edge(v, e).0
    }

    #[inline]
    fn live(&self, v: u32) -> bool {
        is_set(&self.reached, v)
    }

    #[inline]
    fn acc(&self, _v: u32) -> &[bool] {
        &self.a().acc
    }

    fn num_acc(&self) -> usize {
        self.aut.num_acc
    }

    #[inline]
    fn node_bits(&self, v: u32) -> &Bits {
        self.g.state_bits(v)
    }

    #[inline]
    fn edge_bits(&self, v: u32, e: usize) -> &Bits {
        self.g.edge(v, e).1
    }

    #[inline]
    fn allowed(&self, v: u32, e: usize) -> bool {
        self.step(v, e)
            .is_some_and(|(t, bits)| is_set(&self.reached, t) && self.persist.iter().all(|c| c.holds(self.g.state_bits(v), bits)))
    }

    fn need(&self) -> (usize, usize) {
        (0, self.recurrence.len())
    }

    #[inline]
    fn edge_cond(&self, v: u32, e: usize, i: usize) -> bool {
        self.recurrence[i].holds(self.g.state_bits(v), self.g.edge(v, e).1)
    }
}

/// The outcome of searching a one-state part directly over the graph.
pub(super) enum Run {
    /// Searched: the counterexample, if any.
    Done(Option<Lasso>),
    /// A direct allocation was declined speculatively (the reachability
    /// bitset, a sparse part's graph-sized SCC arrays, or the counterexample
    /// prefix tree): what was allocated has been released and the caller
    /// builds the materialized `Product`, whose arrays cover only the
    /// reachable states. A dense part's product is larger, so the budget will
    /// stop it there if it does not fit.
    Fallback,
    /// The budget stopped the direct search.
    Exhausted,
}

/// Builds and searches part `k` (its one automaton state `q`) directly over
/// `g`. See `Product::build` for the product it replaces.
pub(super) fn run_part<'a, B: Budget + ?Sized>(
    g: &'a CsrView<'a>,
    ck: &'a Check<'_>,
    q: u32,
    fair: &[Fairness],
    budget: &mut B,
    stats: &mut CheckStats,
) -> Run {
    let t0 = std::time::Instant::now();
    let n = g.num_states();
    // A product node exists only for an initial automaton state that keeps
    // its self-loop; otherwise the part has no node or edge.
    if !ck.aut.init.contains(&q) || !ck.info.keeps(q, q) {
        stats.build_secs += t0.elapsed().as_secs_f64();
        return Run::Done(None);
    }
    // Every direct allocation is speculative: when one is declined, the
    // materialized product (whose arrays cover only the reachable states, with
    // no separate bitset or prefix tree) may still fit. Falling back rather
    // than reporting Exhausted keeps a budget increase from losing a
    // counterexample.
    let words = n.div_ceil(64);
    let bitset_bytes = words.saturating_mul(8);
    if !budget.try_reserve(0, 0, bitset_bytes) {
        stats.build_secs += t0.elapsed().as_secs_f64();
        return Run::Fallback;
    }
    let mut reached = vec![0u64; words];
    if bitset_bytes > 0 {
        budget.clear_reserve();
    }
    let Some((reachable, kept)) = reach(g, &ck.aut.states[q as usize], ck.persist, &mut reached, budget) else {
        return Run::Exhausted;
    };

    if reachable == 0 {
        stats.build_secs += t0.elapsed().as_secs_f64();
        return Run::Done(None);
    }
    // The Tarjan SCC search's arrays cover every graph state, since the graph
    // is its own product. For a sparse part the reservation is speculative:
    // when it is declined, the materialized product (whose arrays cover only
    // the reachable states) may still fit, so release the reachability bitset
    // and let the caller build it. For a fully reachable part the product is
    // strictly larger, so the reservation is mandatory: a parallel worker's
    // refusal must stop the whole search (the coordinator then retries
    // serially) instead of leaving the part unsearched.
    let search_bytes = n.saturating_mul(SEARCH_NODE_BYTES);
    if reachable < n {
        if !budget.try_reserve(reachable, kept, search_bytes) {
            drop(reached);
            stats.build_secs += t0.elapsed().as_secs_f64();
            return Run::Fallback;
        }
    } else if !budget.check(reachable, kept, search_bytes) {
        return Run::Exhausted;
    }
    let direct = DirectProd { g, aut: &ck.aut, q, recurrence: ck.recur, persist: ck.persist, reached };
    let mut s = Search::new(fair, &direct, n);
    budget.clear_reserve();
    stats.build_secs += t0.elapsed().as_secs_f64();

    let t0 = std::time::Instant::now();
    let Some((scc, r)) = s.find() else {
        stats.product_nodes += reachable;
        stats.product_edges += kept;
        stats.search_secs += t0.elapsed().as_secs_f64();
        return Run::Done(None);
    };
    // The prefix exists only for a counterexample: reconstruct it then,
    // nearest to the initial states like the product's BFS-ordered nodes. Its
    // two buffers are live for the whole traversal, so the reservation must be
    // released as soon as they are allocated (not after the BFS), or a sibling
    // part would be charged for both the live bytes and the reservation. A
    // declined prefix reservation falls back like the others: the product's
    // counterexample walk is not pre-reserved and remains available.
    let prefix_bytes = n.saturating_mul(8).saturating_add(words.saturating_mul(8));
    if !budget.try_reserve(reachable, kept, prefix_bytes) {
        stats.search_secs += t0.elapsed().as_secs_f64();
        return Run::Fallback;
    }
    let parent = vec![(NONE, 0u32); n];
    let seen = vec![0u64; words];
    budget.clear_reserve();
    let (v0, prefix) = prefix(&direct, &s, r, parent, seen);
    let sparse = reachable < n;
    let raw_cycle = {
        let mut guard = |reserve: usize| {
            if sparse {
                budget.try_reserve(reachable, kept, reserve)
            } else {
                budget.check(reachable, kept, reserve)
            }
        };
        match s.cycle_at_within(&scc, r, v0, &mut guard) {
            Ok(c) => c,
            Err(()) => {
                budget.clear_reserve();
                stats.search_secs += t0.elapsed().as_secs_f64();
                return if sparse { Run::Fallback } else { Run::Exhausted };
            }
        }
    };
    drop(scc);
    drop(s);
    drop(direct);
    budget.clear_reserve();
    let cycle_bytes = raw_cycle.len().saturating_mul(std::mem::size_of::<(u32, u32)>());
    let cycle_ok = if cycle_bytes == 0 {
        true
    } else if sparse {
        budget.try_reserve(reachable, kept, cycle_bytes)
    } else {
        budget.check(reachable, kept, cycle_bytes)
    };
    if !cycle_ok {
        budget.clear_reserve();
        stats.search_secs += t0.elapsed().as_secs_f64();
        return if sparse { Run::Fallback } else { Run::Exhausted };
    }
    let mut cycle = Vec::with_capacity(raw_cycle.len());
    for (v, e) in raw_cycle {
        cycle.push((v, e as u32));
    }
    budget.clear_reserve();
    stats.product_nodes += reachable;
    stats.product_edges += kept;
    stats.search_secs += t0.elapsed().as_secs_f64();
    Run::Done(Some(Lasso { prefix, cycle }))
}

/// Marks the graph states reachable through `a`'s literals from the initial
/// states, in `reached`; returns their number and the number of steps that
/// also satisfy the persistence conditions (the product's edges).
fn reach<B: Budget + ?Sized>(
    g: &CsrView<'_>,
    a: &crate::tableau::AState,
    persist: &[Condition],
    reached: &mut [u64],
    budget: &mut B,
) -> Option<(usize, usize)> {
    let mut queue = VecDeque::new();
    let (mut nodes, mut kept) = (0usize, 0usize);
    for &s in g.init() {
        if lits_hold(&a.state_lits, g.state_bits(s)) && !is_set(reached, s) {
            set(reached, s);
            queue.push_back(s);
            nodes += 1;
        }
    }
    let mut scanned = 0usize;
    while let Some(v) = queue.pop_front() {
        let vbits = g.state_bits(v);
        for li in 0..g.degree(v) {
            scanned += 1;
            if scanned.is_multiple_of(GUARD_EVERY) && !budget.check(nodes, scanned, 0) {
                return None;
            }
            let (t, bits) = g.edge(v, li);
            if !lits_hold(&a.action_lits, bits) || !lits_hold(&a.state_lits, g.state_bits(t)) {
                continue;
            }
            if persist.iter().all(|c| c.holds(vbits, bits)) {
                kept += 1;
            }
            if !is_set(reached, t) {
                set(reached, t);
                queue.push_back(t);
                nodes += 1;
                if nodes.is_multiple_of(GUARD_EVERY) && !budget.check(nodes, scanned, 0) {
                    return None;
                }
            }
        }
    }
    Some((nodes, kept))
}

/// The start of the counterexample cycle and its prefix: a single BFS over
/// the same steps as [`reach`] from the initial states, to the nearest node
/// of region `r`, recording the step into each state (the SCC is reached, so
/// this succeeds).
fn prefix(
    p: &DirectProd<'_>,
    s: &Search<'_, DirectProd<'_>>,
    r: u32,
    mut parent: Vec<(u32, u32)>,
    mut seen: Vec<u64>,
) -> (u32, Vec<(u32, u32)>) {
    let a = p.a();
    let mut queue = VecDeque::new();
    for &s0 in p.g.init() {
        if lits_hold(&a.state_lits, p.g.state_bits(s0)) && !is_set(&seen, s0) {
            set(&mut seen, s0);
            queue.push_back(s0);
        }
    }
    while let Some(v) = queue.pop_front() {
        if s.region_of(v) == r {
            let mut path = Vec::new();
            let mut w = v;
            while parent[w as usize].0 != NONE {
                let (u, li) = parent[w as usize];
                path.push((u, li));
                w = u;
            }
            path.reverse();
            return (v, path);
        }
        for li in 0..p.g.degree(v) {
            let (t, bits) = p.g.edge(v, li);
            if !lits_hold(&a.action_lits, bits) || !lits_hold(&a.state_lits, p.g.state_bits(t)) || is_set(&seen, t) {
                continue;
            }
            set(&mut seen, t);
            parent[t as usize] = (v, li as u32);
            queue.push_back(t);
        }
    }
    unreachable!("a node of the accepting SCC is reachable");
}

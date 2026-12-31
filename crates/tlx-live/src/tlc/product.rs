use std::collections::VecDeque;
use std::ops::Range;
use std::sync::Arc;

use super::*;
use crate::search::{lits_hold, NONE};
use crate::tableau::Automaton;
use crate::Bits;

// ---------------------------------------------------------------------------
// The product, built in TLC's order.

/// The bit sets of the products (state-atom bits of states, action-atom
/// bits of steps), interned: products refer to them by number.
pub(super) struct Pats {
    pats: tlx_base::hash::Interner<Box<[u64]>, Bits, std::collections::hash_map::RandomState>,
}

impl Pats {
    pub(super) fn new() -> Pats {
        let mut p = Pats { pats: Default::default() };
        p.id(&Bits::new());
        p
    }

    /// The number of `b` (0 for the empty set).
    fn id(&mut self, b: &Bits) -> u32 {
        let w = b.words();
        self.pats.intern_with(w, || (w.into(), b.clone()))
    }
}

#[derive(Clone)]
struct TEdge {
    to: u32,
    /// Action-atom bits of the step (`Pats` number).
    step: u32,
    /// The successor index of the step (`Succ::idx`) or, in the product of
    /// a trace, the concrete state it leads to.
    idx: u32,
    label: u32,
}

/// One directed transition of a simulated behavior graph, keyed by interned
/// state/action bit patterns.
#[derive(Clone, Copy)]
struct TraceTrans {
    to_node: u32,
    src_pat: u32,
    step_pat: u32,
    dest_pat: u32,
    to_conc: u32,
    label: u32,
}

/// Outgoing trace transitions per graph node in trace discovery order,
/// deduplicated by `(to_node, src_pat, step_pat, dest_pat)`.
fn trace_adj(trace: &[TraceState], s0_pat: u32, pats: &mut Pats) -> Vec<Vec<TraceTrans>> {
    let max_node = trace.iter().map(|s| s.node).max().unwrap_or(0) as usize;
    let mut adj: Vec<Vec<TraceTrans>> = vec![Vec::new(); max_node + 1];
    let push = |adj: &mut [Vec<TraceTrans>], from: u32, tr: TraceTrans| {
        let list = &mut adj[from as usize];
        if !list
            .iter()
            .any(|e| e.to_node == tr.to_node && e.src_pat == tr.src_pat && e.step_pat == tr.step_pat && e.dest_pat == tr.dest_pat)
        {
            list.push(tr);
        }
    };
    let s0 = &trace[0];
    let mut prev_pat = s0_pat;
    push(
        &mut adj,
        s0.node,
        TraceTrans {
            to_node: s0.node,
            src_pat: s0_pat,
            step_pat: pats.id(&s0.stutter),
            dest_pat: s0_pat,
            to_conc: s0.conc,
            label: STUTTER,
        },
    );
    for (i, s) in trace.iter().enumerate().skip(1) {
        let s_pat = pats.id(&s.bits);
        push(
            &mut adj,
            s.node,
            TraceTrans { to_node: s.node, src_pat: s_pat, step_pat: pats.id(&s.stutter), dest_pat: s_pat, to_conc: s.conc, label: STUTTER },
        );
        push(
            &mut adj,
            trace[i - 1].node,
            TraceTrans { to_node: s.node, src_pat: prev_pat, step_pat: pats.id(&s.step), dest_pat: s_pat, to_conc: s.conc, label: s.label },
        );
        prev_pat = s_pat;
    }
    adj
}

/// A frame of the (iterative) expansion of a product node.
struct Frame<'e> {
    v: u32,
    exp: Cow<'e, Expansion>,
    sidx: usize,
    k: usize,
    /// The `Pats` number of the bits of step `sidx` (`NONE`: not yet known).
    step: u32,
    /// The edges of `v` so far.
    out: Vec<TEdge>,
}

pub(super) struct TProduct {
    aut: Arc<Automaton>,
    /// With a tableau (`TableauLiveChecker`) or without (`LiveChecker`).
    tableau: bool,
    /// The product of a trace (`build_trace`).
    trace: bool,
    // Per product node: graph node, tableau node, the state-atom bits
    // (`Pats` number) and the concrete state of the state that expanded it
    // (`NONE` if none did), the next product node of the same graph node.
    gnode: Vec<u32>,
    aq: Vec<u32>,
    bits: Vec<u32>,
    xconc: Vec<u32>,
    next: Vec<u32>,
    /// Per graph node: its first and last product nodes (`NONE` if none).
    ends: Vec<[u32; 2]>,
    /// The concrete state of each initial node.
    init: Vec<(u32, u32)>,
    /// Graph nodes expanded by the search (TLC: `isDone`).
    done: Vec<bool>,
    /// Graph nodes written to TLC's disk graph (`LiveChecker` only).
    written: Vec<bool>,
    /// The edges of node `v` are `edges[start[v]..start[v] + len[v]]`,
    /// stored when its expansion ends (a node is expanded once).
    start: Vec<usize>,
    len: Vec<u32>,
    edges: Vec<TEdge>,
    /// The state-atom bits (`Pats` number) of the state each edge leaves, in
    /// the product of a trace (otherwise, those of the node: `bits`).
    esrc: Vec<u32>,
    /// The edges of each node of the product of a trace (to which
    /// `build_trace` adds in any order) with their `esrc`, stored by
    /// `finish`.
    pending: Vec<Vec<(TEdge, u32)>>,
    parent: Vec<(u32, usize)>,
    /// Per tableau node: whether it is an accepting sink of a solution with
    /// an error model without cycle conditions (empty if none is).
    pub(super) sinks: Vec<bool>,
    /// The product node whose expansion found such a sink (TLC's
    /// `errorGraphNode`): see `ConcreteChecker::fired`.
    pub(super) fire: Option<u32>,
}

impl TProduct {
    pub(super) fn new(aut: Arc<Automaton>, tableau: bool) -> TProduct {
        TProduct {
            aut,
            tableau,
            trace: false,
            gnode: Vec::new(),
            aq: Vec::new(),
            bits: Vec::new(),
            xconc: Vec::new(),
            next: Vec::new(),
            ends: Vec::new(),
            init: Vec::new(),
            done: Vec::new(),
            written: Vec::new(),
            start: Vec::new(),
            len: Vec::new(),
            edges: Vec::new(),
            esrc: Vec::new(),
            pending: Vec::new(),
            parent: Vec::new(),
            sinks: Vec::new(),
            fire: None,
        }
    }

    /// Adds the nodes and edges of the next event of the search.
    /// When `stop_on_fire` is true (single-slot early-termination replay),
    /// stops expanding as soon as an on-demand stuttering self-loop reaches an
    /// accepting sink (`self.fire.is_some()`), matching TLC's immediate
    /// `InvariantViolatedException` throw in `TableauLiveChecker.addNextState`.
    pub(super) fn event<X: Expand + ?Sized>(
        &mut self,
        ev: &Event,
        ex: &mut X,
        pats: &mut Pats,
        stop_on_fire: bool,
    ) -> Result<(), X::Error> {
        let aut = Arc::clone(&self.aut);
        match ev {
            Event::Init { node, conc, bits } => {
                for &q in &aut.init {
                    if lits_hold(&aut.states[q as usize].state_lits, bits) {
                        let (v, fresh) = self.node(*node, q);
                        if fresh {
                            self.init.push((v, *conc));
                        }
                    }
                }
            }
            Event::Next { node, exp } => {
                self.grow(*node);
                self.done[*node as usize] = true;
                if self.tableau {
                    for v in self.nodes_of(*node) {
                        self.expand(v, Cow::Borrowed(exp), ex, pats, stop_on_fire)?;
                        if stop_on_fire && self.fire.is_some() {
                            break;
                        }
                    }
                } else {
                    let v = self.node(*node, 0).0;
                    self.expand(v, Cow::Borrowed(exp), ex, pats, stop_on_fire)?;
                    self.written[*node as usize] = true;
                }
            }
        }
        Ok(())
    }

    /// The number of product nodes and edges.
    pub(super) fn size(&self) -> (usize, usize) {
        (self.gnode.len(), self.edges.len())
    }

    fn grow(&mut self, g: u32) {
        let n = g as usize + 1;
        if self.ends.len() < n {
            self.ends.resize(n, [NONE, NONE]);
            self.done.resize(n, false);
            self.written.resize(n, false);
        }
    }

    /// The product nodes of graph node `g`, in creation order.
    fn nodes_of(&self, g: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let mut v = self.ends.get(g as usize).map_or(NONE, |e| e[0]);
        while v != NONE {
            out.push(v);
            v = self.next[v as usize];
        }
        out
    }

    /// The complete reachable product of one simulated behavior with `self.aut`.
    pub(super) fn build_trace(&mut self, trace: &[TraceState], pats: &mut Pats) {
        if trace.is_empty() {
            return;
        }
        self.trace = true;
        let aut = Arc::clone(&self.aut);
        let s0 = &trace[0];
        let s0_pat = pats.id(&s0.bits);
        let mut queue = VecDeque::new();
        for &q in &aut.init {
            if lits_hold(&aut.states[q as usize].state_lits, &s0.bits) {
                let (v, fresh) = self.node(s0.node, q);
                if fresh {
                    self.bits[v as usize] = s0_pat;
                    self.init.push((v, s0.conc));
                    queue.push_back(v);
                }
            }
        }
        if queue.is_empty() {
            return;
        }
        let adj = trace_adj(trace, s0_pat, pats);
        while let Some(v) = queue.pop_front() {
            let g = self.gnode[v as usize];
            let a = &aut.states[self.aq[v as usize] as usize];
            for tr in &adj[g as usize] {
                if !lits_hold(&a.action_lits, &pats.pats[tr.step_pat as usize]) {
                    continue;
                }
                for &q1 in &a.succ {
                    if !lits_hold(&aut.states[q1 as usize].state_lits, &pats.pats[tr.dest_pat as usize]) {
                        continue;
                    }
                    let (w, fresh) = self.node(tr.to_node, q1);
                    if fresh {
                        self.bits[w as usize] = tr.dest_pat;
                        queue.push_back(w);
                    }
                    if !self.pending[v as usize].iter().any(|(e, _)| e.to == w) {
                        self.pending[v as usize].push((TEdge { to: w, step: tr.step_pat, idx: tr.to_conc, label: tr.label }, tr.src_pat));
                    }
                }
            }
        }
    }

    /// The product node `(g, q)`, if any.
    fn find(&self, g: u32, q: u32) -> Option<u32> {
        let mut v = self.ends.get(g as usize).map_or(NONE, |e| e[0]);
        while v != NONE {
            if self.aq[v as usize] == q {
                return Some(v);
            }
            v = self.next[v as usize];
        }
        None
    }

    /// The product node `(g, q)`, created if absent; whether it is new.
    fn node(&mut self, g: u32, q: u32) -> (u32, bool) {
        if let Some(v) = self.find(g, q) {
            return (v, false);
        }
        self.grow(g);
        let id = self.gnode.len() as u32;
        self.gnode.push(g);
        self.aq.push(q);
        self.bits.push(0);
        self.xconc.push(NONE);
        self.next.push(NONE);
        self.start.push(0);
        self.len.push(0);
        if self.trace {
            self.pending.push(Vec::new());
        }
        let e = &mut self.ends[g as usize];
        if e[0] == NONE {
            *e = [id, id];
        } else {
            self.next[e[1] as usize] = id;
            e[1] = id;
        }
        (id, true)
    }

    /// Adds the edges of node `v` for the steps of `exp` (TLC's
    /// `addNextState`), expanding new nodes of done graph nodes at once
    /// from their state.
    fn expand<'e, X: Expand + ?Sized>(
        &mut self,
        v: u32,
        exp: Cow<'e, Expansion>,
        ex: &mut X,
        pats: &mut Pats,
        stop_on_fire: bool,
    ) -> Result<(), X::Error> {
        let aut = Arc::clone(&self.aut);
        self.bits[v as usize] = pats.id(&exp.bits);
        self.xconc[v as usize] = exp.conc;
        let mut stack = vec![Frame { v, exp, sidx: 0, k: 0, step: NONE, out: Vec::new() }];
        'frames: while !stack.is_empty() {
            let on_demand = stack.len() > 1;
            let f = stack.last_mut().expect("frame");
            let a = &aut.states[self.aq[f.v as usize] as usize];
            while f.sidx < f.exp.succ.len() {
                let s = &f.exp.succ[f.sidx];
                let step_ok = lits_hold(&a.action_lits, &s.step);
                while f.k < a.succ.len() {
                    let q2 = a.succ[f.k];
                    f.k += 1;
                    if !step_ok || !lits_hold(&aut.states[q2 as usize].state_lits, &s.bits) {
                        continue;
                    }
                    // (In a node expanded on demand, the stuttering step is
                    // the first: TLC's self-loop. When `stop_on_fire` is set,
                    // flush ancestor edges and stop immediately as TLC's
                    // `TableauLiveChecker` throws `InvariantViolatedException`;
                    // otherwise keep the product complete for callers that go on.)
                    if on_demand && f.sidx == 0 && self.fire.is_none() && self.sinks.get(q2 as usize) == Some(&true) {
                        self.fire = Some(f.v);
                        if stop_on_fire {
                            while let Some(f) = stack.pop() {
                                self.start[f.v as usize] = self.edges.len();
                                self.len[f.v as usize] = f.out.len() as u32;
                                self.edges.extend(f.out);
                            }
                            return Ok(());
                        }
                    }
                    let (w, fresh) = self.node(s.node, q2);
                    let add = fresh || (!self.tableau && !self.written[s.node as usize]) || !f.out.iter().any(|e| e.to == w);
                    if add {
                        if f.step == NONE {
                            f.step = pats.id(&s.step);
                        }
                        f.out.push(TEdge { to: w, step: f.step, idx: s.idx, label: s.label });
                    }
                    if fresh && self.tableau && self.done[s.node as usize] {
                        let e2 = ex.expand(f.exp.conc, s.idx)?;
                        self.bits[w as usize] = pats.id(&e2.bits);
                        self.xconc[w as usize] = e2.conc;
                        stack.push(Frame { v: w, exp: Cow::Owned(e2), sidx: 0, k: 0, step: NONE, out: Vec::new() });
                        continue 'frames;
                    }
                }
                f.sidx += 1;
                f.k = 0;
                f.step = NONE;
            }
            let f = stack.pop().expect("frame");
            self.start[f.v as usize] = self.edges.len();
            self.len[f.v as usize] = f.out.len() as u32;
            self.edges.extend(f.out);
        }
        Ok(())
    }

    /// The edges of a trace's product stored, and the BFS tree from the
    /// initial nodes.
    pub(super) fn finish(&mut self) {
        for (v, es) in std::mem::take(&mut self.pending).into_iter().enumerate() {
            self.start[v] = self.edges.len();
            self.len[v] = es.len() as u32;
            for (e, src) in es {
                self.edges.push(e);
                self.esrc.push(src);
            }
        }
        let n = self.gnode.len();
        self.parent = vec![(NONE, 0); n];
        let mut seen = vec![false; n];
        let mut queue = VecDeque::new();
        for &(v, _) in &self.init {
            seen[v as usize] = true;
            queue.push_back(v);
        }
        while let Some(v) = queue.pop_front() {
            for e in self.out(v) {
                let w = self.edges[e].to;
                if !seen[w as usize] {
                    seen[w as usize] = true;
                    self.parent[w as usize] = (v, e);
                    queue.push_back(w);
                }
            }
        }
    }

    #[inline]
    pub(super) fn out(&self, v: u32) -> Range<usize> {
        let s = self.start[v as usize];
        s..s + self.len[v as usize] as usize
    }

    #[inline]
    pub(super) fn has_init(&self) -> bool {
        !self.init.is_empty()
    }

    #[inline]
    pub(super) fn node_count(&self) -> usize {
        self.gnode.len()
    }

    #[inline]
    pub(super) fn edge_count(&self) -> usize {
        self.edges.len()
    }

    #[inline]
    pub(super) fn edge_target(&self, e: usize) -> u32 {
        self.edges[e].to
    }

    #[inline]
    pub(super) fn node_acc(&self, v: u32) -> &[bool] {
        &self.aut.states[self.aq[v as usize] as usize].acc
    }

    #[inline]
    pub(super) fn num_acc(&self) -> usize {
        self.aut.num_acc
    }

    #[inline]
    pub(super) fn node_state_bits<'p>(&self, v: u32, pats: &'p Pats) -> &'p Bits {
        &pats.pats[self.bits[v as usize] as usize]
    }

    #[inline]
    pub(super) fn edge_action_bits<'p>(&self, e: usize, pats: &'p Pats) -> &'p Bits {
        &pats.pats[self.edges[e].step as usize]
    }

    #[inline]
    pub(super) fn edge_eval_bits<'p>(&self, v: u32, e: usize, pats: &'p Pats) -> (&'p Bits, &'p Bits) {
        let src = &pats.pats[if self.trace { self.esrc[e] } else { self.bits[v as usize] } as usize];
        let step = &pats.pats[self.edges[e].step as usize];
        (src, step)
    }

    /// The counterexample of the violation found at product node `fire`: a
    /// shortest path to it from an initial node, then its state stuttering
    /// forever (TLC: `TableauLiveChecker.printErrorTrace`).
    pub(super) fn fire_lasso(&mut self) -> CLasso {
        let v = self.fire.expect("a violation found during the search");
        self.finish();
        let mut path = Vec::new();
        let mut u = v;
        while self.parent[u as usize].0 != NONE {
            let (p, e) = self.parent[u as usize];
            path.push((p, e));
            u = p;
        }
        path.reverse();
        let mut conc = Conc::State(self.init.iter().find(|&&(w, _)| w == u).map_or(0, |&(_, c)| c));
        let mut prefix = Vec::with_capacity(path.len());
        for (w, e) in path {
            prefix.push(CStep { node: self.gnode[w as usize], conc, label: self.edges[e].label });
            conc = Conc::Succ { from: self.xconc[w as usize], idx: self.edges[e].idx };
        }
        CLasso { prefix, cycle: vec![CStep { node: self.gnode[v as usize], conc, label: STUTTER }] }
    }

    /// Convert `(v0, cycle)` into a concrete [`CLasso`], guarding each prefix
    /// and cycle buffer allocation against `within` while the source buffers
    /// remain live (`Err(())` if declined).
    pub(super) fn lasso_from_within(&self, v0: u32, cycle: Vec<(u32, usize)>, within: &mut dyn FnMut(usize) -> bool) -> Result<CLasso, ()> {
        let mut prefix_len = 0usize;
        let mut v = v0;
        while self.parent[v as usize].0 != NONE {
            prefix_len += 1;
            v = self.parent[v as usize].0;
        }
        let prefix_raw_bytes = prefix_len.saturating_mul(std::mem::size_of::<(u32, usize)>());
        if prefix_raw_bytes > 0 && !within(prefix_raw_bytes) {
            return Err(());
        }
        let mut prefix_raw = Vec::with_capacity(prefix_len);
        let mut v = v0;
        while self.parent[v as usize].0 != NONE {
            let (u, e) = self.parent[v as usize];
            prefix_raw.push((u, e));
            v = u;
        }
        prefix_raw.reverse();

        let first = prefix_raw.first().or(cycle.first()).map(|s| s.0);
        let mut conc = Conc::State(self.init.iter().find(|&&(w, _)| Some(w) == first).map_or(0, |&(_, c)| c));
        let mut make_step = |(node, e): (u32, usize)| {
            let s = CStep { node: self.gnode[node as usize], conc, label: self.edges[e].label };
            let idx = self.edges[e].idx;
            conc = if self.trace { Conc::State(idx) } else { Conc::Succ { from: self.xconc[node as usize], idx } };
            s
        };

        let prefix_bytes = prefix_raw.len().saturating_mul(std::mem::size_of::<CStep>());
        if prefix_bytes > 0 && !within(prefix_bytes) {
            return Err(());
        }
        let mut prefix = Vec::with_capacity(prefix_raw.len());
        for pair in prefix_raw {
            prefix.push(make_step(pair));
        }

        let cycle_bytes = cycle.len().saturating_mul(std::mem::size_of::<CStep>());
        if cycle_bytes > 0 && !within(cycle_bytes) {
            return Err(());
        }
        let mut cycle_steps = Vec::with_capacity(cycle.len());
        for pair in cycle {
            cycle_steps.push(make_step(pair));
        }
        Ok(CLasso { prefix, cycle: cycle_steps })
    }
}

/// View of [`TProduct`] with its interned bit-pattern table for shared
/// [`super::pem_search::search_pem`].
pub(super) struct TProductView<'a> {
    pub(super) p: &'a TProduct,
    pub(super) pats: &'a Pats,
}

impl super::pem_search::PemGraph for TProductView<'_> {
    fn has_init(&self) -> bool {
        self.p.has_init()
    }

    fn node_count(&self) -> usize {
        self.p.node_count()
    }

    fn edge_count(&self) -> usize {
        self.p.edge_count()
    }

    #[inline]
    fn out(&self, v: u32) -> Range<usize> {
        self.p.out(v)
    }

    #[inline]
    fn edge_target(&self, e: usize) -> u32 {
        self.p.edge_target(e)
    }

    fn node_acc(&self, v: u32) -> &[bool] {
        self.p.node_acc(v)
    }

    fn num_acc(&self) -> usize {
        self.p.num_acc()
    }

    fn node_state_bits(&self, v: u32) -> &Bits {
        self.p.node_state_bits(v, self.pats)
    }

    fn edge_action_bits(&self, _v: u32, e: usize) -> &Bits {
        self.p.edge_action_bits(e, self.pats)
    }

    fn edge_eval_bits(&self, v: u32, e: usize) -> (&Bits, &Bits) {
        self.p.edge_eval_bits(v, e, self.pats)
    }
}

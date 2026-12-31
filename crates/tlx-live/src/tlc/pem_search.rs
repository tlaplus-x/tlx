//! Compact, pruned, resource-budgeted cycle search for [`PemExpr`] shared
//! across both concrete TLC products ([`super::product::TProduct`] under
//! VIEW/SYMMETRY/simulation) and recorded-graph products ([`crate::search`])
//! (`CODE-08` / `CODE-15`).
//!
//! Before allocating any leaf bitsets or temporary buffers, computes a
//! conservative peak scratch reservation (distinct node/edge masks, initial
//! and `Or`-depth-bounded `Ea` masks, capped per-`Or` subsumption masks,
//! iterative search/undo/cycle stacks, and Tarjan `Search` live buffers) and
//! reserves it against the caller's live memory guard (`-maxmem`) while
//! charging PEM-specific scratch against the static [`CheckBudget`].
//! Traversal and backtracking are fully iterative so wide flat conjunctions
//! and deep trees never overflow a worker stack. Distinct [`PemLeaf`]s are
//! pre-evaluated once into packed `u64` bitsets and searched lazily in exact
//! TLC left-to-right order while preserving separate [`Fairness`] constraints.

use std::ops::Range;

use tlx_base::hash::{FxMap, FxSet};

use super::check_trie::{CheckBudget, LiveLimitError};
use super::formula::{PemExpr, PemLeaf};
use crate::search::{fair_cycle_within, has_fair_cycle, Prod};
use crate::{Bits, Fairness};

/// Conservative peak bytes per product node for `search::fair_cycle`:
/// Tarjan `Search` arrays (`region`, `index`, `low` = 3 × `u32`), `live`
/// (`u32`), `flat` (`u32`), plus dynamically grown `stack` (`u32`), `call`
/// (`(u32, usize)`), and `bounds` (`usize`) with 2× `Vec` capacity rounding
/// (76 B/node on 64-bit hosts, which also bounds `Walk::run`'s single reused
/// `Bfs` scratch after Tarjan drops its locals).
pub(crate) const FAIR_CYCLE_PEAK_BYTES_PER_NODE: usize =
    5 * std::mem::size_of::<u32>() + 2 * (std::mem::size_of::<u32>() + std::mem::size_of::<(u32, usize)>() + std::mem::size_of::<usize>());

/// Cap on remembered failed pure-`Ea` edge masks (and bytes) per `Or` frame so
/// subsumption checks stay strictly bounded even on large product graphs.
const MAX_SUBSUME_MASKS: usize = 16;
const MAX_SUBSUME_BYTES: usize = 4096;

/// Graph view over either a TLC concrete product (`TProduct`) or a recorded
/// behavior-graph product (`search::product::Product`).
pub(crate) trait PemGraph {
    fn has_init(&self) -> bool;
    fn node_count(&self) -> usize;
    fn edge_count(&self) -> usize;
    fn out(&self, v: u32) -> Range<usize>;
    fn edge_target(&self, e: usize) -> u32;
    fn live(&self, _v: u32) -> bool {
        true
    }
    fn node_acc(&self, v: u32) -> &[bool];
    fn num_acc(&self) -> usize;
    fn node_state_bits(&self, v: u32) -> &Bits;
    fn edge_action_bits(&self, v: u32, e: usize) -> &Bits;
    fn edge_eval_bits(&self, v: u32, e: usize) -> (&Bits, &Bits);
}

/// Failure from [`search_pem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PemSearchError {
    /// Static formula/step budget exceeded (`CheckBudget`).
    Limit(LiveLimitError),
    /// Caller's live memory guard (`-maxmem`) refused the peak scratch reservation.
    Memory,
}

#[inline]
fn bit_get(words: &[u64], idx: usize) -> bool {
    (words[idx >> 6] & (1u64 << (idx & 63))) != 0
}

#[inline]
fn bit_set(words: &mut [u64], idx: usize) {
    words[idx >> 6] |= 1u64 << (idx & 63);
}

fn all_ones(len: usize) -> Vec<u64> {
    let mut words = vec![u64::MAX; len.div_ceil(64)];
    let rem = len & 63;
    if rem != 0 {
        if let Some(last) = words.last_mut() {
            *last = (1u64 << rem) - 1;
        }
    }
    words
}

#[inline]
fn is_empty(words: &[u64]) -> bool {
    words.iter().all(|&w| w == 0)
}

#[inline]
fn intersects(a: &[u64], b: &[u64]) -> bool {
    a.iter().zip(b).any(|(&x, &y)| (x & y) != 0)
}

#[inline]
fn is_subset_intersect(a: &[u64], b: &[u64], sup: &[u64]) -> bool {
    a.iter().zip(b).zip(sup).all(|((&x, &y), &s)| ((x & y) & !s) == 0)
}

#[inline]
fn intersect_in_place(dst: &mut [u64], mask: &[u64]) -> (bool, bool) {
    let mut nonempty = false;
    let mut changed = false;
    for (x, &y) in dst.iter_mut().zip(mask) {
        let z = *x & y;
        nonempty |= z != 0;
        changed |= z != *x;
        *x = z;
    }
    (nonempty, changed)
}

#[inline]
fn intersect_into_slice(a: &[u64], b: &[u64], out: &mut [u64]) -> (bool, bool) {
    let mut nonempty = false;
    let mut changed = false;
    for ((dst, &x), &y) in out.iter_mut().zip(a).zip(b) {
        let z = x & y;
        *dst = z;
        nonempty |= z != 0;
        changed |= z != x;
    }
    (nonempty, changed)
}

fn intersect_into_vec(a: &[u64], b: &[u64], out: &mut Vec<u64>) {
    out.clear();
    out.extend(a.iter().zip(b).map(|(&x, &y)| x & y));
}

enum LeafMask {
    AeState(Vec<u64>),
    AeAction(Vec<u64>),
    Ea(Vec<u64>),
}

impl LeafMask {
    #[inline]
    fn node_mask(&self) -> &[u64] {
        match self {
            LeafMask::AeState(m) => m,
            _ => unreachable!("expected AeState leaf mask"),
        }
    }

    #[inline]
    fn edge_mask(&self) -> &[u64] {
        match self {
            LeafMask::AeAction(m) | LeafMask::Ea(m) => m,
            LeafMask::AeState(_) => unreachable!("expected edge leaf mask"),
        }
    }
}

enum EvalExpr {
    True,
    Leaf(usize),
    And { items: Vec<EvalExpr>, has_or: bool },
    Or(Vec<EvalExpr>),
}

impl EvalExpr {
    #[inline]
    fn has_or(&self) -> bool {
        match self {
            EvalExpr::True | EvalExpr::Leaf(_) => false,
            EvalExpr::And { has_or, .. } => *has_or,
            EvalExpr::Or(_) => true,
        }
    }
}

struct ExprStats {
    expr_nodes: usize,
    max_or_depth: usize,
}

/// Iterative measurement of `expr` (distinct leaf sets, node count, and peak
/// simultaneously active `Or` decision frames).
fn measure_expr<'a>(
    root: &'a PemExpr,
    ae_state_set: &mut FxSet<&'a PemLeaf>,
    ae_action_set: &mut FxSet<&'a PemLeaf>,
    ea_set: &mut FxSet<&'a PemLeaf>,
) -> ExprStats {
    enum Step<'a> {
        Enter(&'a PemExpr),
        ExitAnd(usize),
        ExitOr(usize),
    }

    let mut work = vec![Step::Enter(root)];
    let mut vals: Vec<ExprStats> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(PemExpr::True) => vals.push(ExprStats { expr_nodes: 1, max_or_depth: 0 }),
            Step::Enter(PemExpr::Leaf(leaf)) => {
                match leaf {
                    PemLeaf::AeState(_) => {
                        ae_state_set.insert(leaf);
                    }
                    PemLeaf::AeAction(_) => {
                        ae_action_set.insert(leaf);
                    }
                    PemLeaf::Ea(_) => {
                        ea_set.insert(leaf);
                    }
                }
                vals.push(ExprStats { expr_nodes: 1, max_or_depth: 0 });
            }
            Step::Enter(PemExpr::And(xs)) => {
                work.push(Step::ExitAnd(xs.len()));
                for x in xs.iter().rev() {
                    work.push(Step::Enter(x));
                }
            }
            Step::Enter(PemExpr::Or(xs)) => {
                work.push(Step::ExitOr(xs.len()));
                for x in xs.iter().rev() {
                    work.push(Step::Enter(x));
                }
            }
            Step::ExitAnd(k) => {
                let start = vals.len() - k;
                let mut expr_nodes = 1usize;
                let mut max_or_depth = 0usize;
                for c in vals.drain(start..) {
                    expr_nodes = expr_nodes.saturating_add(c.expr_nodes);
                    max_or_depth = max_or_depth.saturating_add(c.max_or_depth);
                }
                vals.push(ExprStats { expr_nodes, max_or_depth });
            }
            Step::ExitOr(k) => {
                let start = vals.len() - k;
                let mut expr_nodes = 1usize;
                let mut child_or = 0usize;
                for c in vals.drain(start..) {
                    expr_nodes = expr_nodes.saturating_add(c.expr_nodes);
                    child_or = child_or.max(c.max_or_depth);
                }
                let max_or_depth = if k >= 2 { child_or.saturating_add(1) } else { child_or };
                vals.push(ExprStats { expr_nodes, max_or_depth });
            }
        }
    }
    vals.pop().unwrap_or(ExprStats { expr_nodes: 0, max_or_depth: 0 })
}

enum PendingUndo<'e> {
    Push,
    Pop(&'e EvalExpr),
}

enum ActiveAlt {
    None,
    True,
    EaUnchanged,
    EaShrunk(usize),
    General,
}

struct OrFrame<'e> {
    items: &'e [EvalExpr],
    next_idx: usize,
    saved_allowed: Vec<u64>,
    saved_undo_len: usize,
    saved_ae_state_len: usize,
    saved_ae_action_len: usize,
    failed_pure_ea: Vec<Vec<u64>>,
    active_alt: ActiveAlt,
}

/// Conservative peak scratch bytes `(pem_scratch_bytes, total_live_reserve_bytes)`
/// for searching `expr` over `g` under `fair`, computed before allocating any
/// bitsets or search buffers.
pub(crate) fn estimate_peak_bytes<G: PemGraph + ?Sized>(g: &G, expr: &PemExpr, fair: &[Fairness]) -> (usize, usize) {
    let mut ae_state_set = FxSet::default();
    let mut ae_action_set = FxSet::default();
    let mut ea_set = FxSet::default();
    let st = measure_expr(expr, &mut ae_state_set, &mut ae_action_set, &mut ea_set);

    let n = g.node_count();
    let m = g.edge_count();
    let nw_bytes = n.div_ceil(64).saturating_mul(std::mem::size_of::<u64>());
    let ew_bytes = m.div_ceil(64).saturating_mul(std::mem::size_of::<u64>());
    let distinct_leaves = ae_state_set.len().saturating_add(ae_action_set.len()).saturating_add(ea_set.len());

    let leaf_bytes = ae_state_set
        .len()
        .saturating_mul(nw_bytes)
        .saturating_add(ae_action_set.len().saturating_add(ea_set.len()).saturating_mul(ew_bytes))
        .saturating_add(distinct_leaves.saturating_mul(std::mem::size_of::<LeafMask>()));
    // Working `allowed` mask + at most `max_or_depth` `saved_allowed` masks across
    // active `OrFrame`s and `mask_pool`.
    let mask_stack_bytes = st.max_or_depth.saturating_add(1).saturating_mul(ew_bytes);
    let per_or_subsume = MAX_SUBSUME_BYTES
        .min(MAX_SUBSUME_MASKS.saturating_mul(ew_bytes))
        .saturating_add(MAX_SUBSUME_MASKS.saturating_mul(std::mem::size_of::<Vec<u64>>()))
        .saturating_add(std::mem::size_of::<OrFrame<'static>>());
    let subsume_bytes = st.max_or_depth.saturating_mul(per_or_subsume);
    let stack_bytes = st
        .expr_nodes
        .saturating_mul(
            std::mem::size_of::<EvalExpr>()
                .saturating_add(std::mem::size_of::<usize>())
                .saturating_add(2usize.saturating_mul(std::mem::size_of::<PendingUndo<'static>>())),
        )
        .saturating_add(ae_state_set.len().saturating_add(ae_action_set.len()).saturating_mul(std::mem::size_of::<usize>()))
        .saturating_add(distinct_leaves);
    let pem_scratch_bytes = leaf_bytes.saturating_add(mask_stack_bytes).saturating_add(subsume_bytes).saturating_add(stack_bytes);

    let has_cycle_bytes = if st.max_or_depth > 0 && fair.is_empty() && g.num_acc() == 0 {
        n.saturating_mul(1usize.saturating_add(2usize.saturating_mul(std::mem::size_of::<(u32, usize)>())))
    } else {
        0
    };
    let fair_cycle_bytes = n.saturating_mul(FAIR_CYCLE_PEAK_BYTES_PER_NODE);
    let total_live_reserve = pem_scratch_bytes.saturating_add(has_cycle_bytes).saturating_add(fair_cycle_bytes);
    (pem_scratch_bytes, total_live_reserve)
}

fn compile_leaf<'a, G: PemGraph + ?Sized>(
    leaf: &'a PemLeaf,
    g: &G,
    intern: &mut FxMap<&'a PemLeaf, usize>,
    leaves: &mut Vec<LeafMask>,
) -> EvalExpr {
    if let Some(&id) = intern.get(leaf) {
        return EvalExpr::Leaf(id);
    }
    let n = g.node_count();
    let m = g.edge_count();
    let mask = match leaf {
        PemLeaf::AeState(f) => {
            let nw = n.div_ceil(64);
            let empty = Bits::new();
            let mut bits = vec![0u64; nw];
            for v in 0..n as u32 {
                if g.live(v) && f.eval(g.node_state_bits(v), &empty) {
                    bit_set(&mut bits, v as usize);
                }
            }
            LeafMask::AeState(bits)
        }
        PemLeaf::AeAction(f) | PemLeaf::Ea(f) => {
            let ew = m.div_ceil(64);
            let mut bits = vec![0u64; ew];
            for v in 0..n as u32 {
                if !g.live(v) {
                    continue;
                }
                for e in g.out(v) {
                    let (src, step) = g.edge_eval_bits(v, e);
                    if f.eval(src, step) {
                        bit_set(&mut bits, e);
                    }
                }
            }
            if matches!(leaf, PemLeaf::AeAction(_)) {
                LeafMask::AeAction(bits)
            } else {
                LeafMask::Ea(bits)
            }
        }
    };
    let id = leaves.len();
    leaves.push(mask);
    intern.insert(leaf, id);
    EvalExpr::Leaf(id)
}

/// Iterative compilation of `PemExpr` into `EvalExpr` + deduplicated leaf
/// bitsets in exact left-to-right order.
fn compile_expr<'a, G: PemGraph + ?Sized>(
    root: &'a PemExpr,
    g: &G,
    intern: &mut FxMap<&'a PemLeaf, usize>,
    leaves: &mut Vec<LeafMask>,
    budget: &mut CheckBudget,
) -> Result<EvalExpr, LiveLimitError> {
    enum Step<'a> {
        Enter(&'a PemExpr),
        ExitAnd(usize),
        ExitOr(usize),
    }

    let mut work = vec![Step::Enter(root)];
    let mut out: Vec<EvalExpr> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(expr) => {
                budget.step()?;
                match expr {
                    PemExpr::True => out.push(EvalExpr::True),
                    PemExpr::Leaf(leaf) => out.push(compile_leaf(leaf, g, intern, leaves)),
                    PemExpr::And(xs) => {
                        work.push(Step::ExitAnd(xs.len()));
                        for x in xs.iter().rev() {
                            work.push(Step::Enter(x));
                        }
                    }
                    PemExpr::Or(xs) => {
                        work.push(Step::ExitOr(xs.len()));
                        for x in xs.iter().rev() {
                            work.push(Step::Enter(x));
                        }
                    }
                }
            }
            Step::ExitAnd(k) => {
                let start = out.len() - k;
                let items: Vec<EvalExpr> = out.drain(start..).collect();
                let has_or = items.iter().any(EvalExpr::has_or);
                out.push(EvalExpr::And { items, has_or });
            }
            Step::ExitOr(k) => {
                let start = out.len() - k;
                let items: Vec<EvalExpr> = out.drain(start..).collect();
                out.push(EvalExpr::Or(items));
            }
        }
    }
    Ok(out.pop().unwrap_or(EvalExpr::True))
}

enum CsFrame<'e> {
    And { items: &'e [EvalExpr], next: usize },
    Or { items: &'e [EvalExpr], next: usize },
}

fn can_satisfy_with<'e>(root: &'e EvalExpr, allowed: &[u64], leaves: &[LeafMask], stack: &mut Vec<CsFrame<'e>>) -> bool {
    stack.clear();
    let mut cur = root;
    'eval: loop {
        let mut val = match cur {
            EvalExpr::True => true,
            EvalExpr::Leaf(id) => match &leaves[*id] {
                LeafMask::AeState(m) => !is_empty(m),
                LeafMask::AeAction(m) | LeafMask::Ea(m) => intersects(m, allowed),
            },
            EvalExpr::And { items, .. } => {
                if items.is_empty() {
                    true
                } else {
                    stack.push(CsFrame::And { items, next: 1 });
                    cur = &items[0];
                    continue 'eval;
                }
            }
            EvalExpr::Or(items) => {
                if items.is_empty() {
                    false
                } else {
                    stack.push(CsFrame::Or { items, next: 1 });
                    cur = &items[0];
                    continue 'eval;
                }
            }
        };
        loop {
            match stack.last_mut() {
                None => return val,
                Some(CsFrame::And { items, next }) => {
                    if !val {
                        stack.pop();
                    } else if *next < items.len() {
                        cur = &items[*next];
                        *next += 1;
                        continue 'eval;
                    } else {
                        stack.pop();
                        val = true;
                    }
                }
                Some(CsFrame::Or { items, next }) => {
                    if val {
                        stack.pop();
                    } else if *next < items.len() {
                        cur = &items[*next];
                        *next += 1;
                        continue 'eval;
                    } else {
                        stack.pop();
                        val = false;
                    }
                }
            }
        }
    }
}

type CycleWitness = (u32, Vec<(u32, usize)>);

enum Drain<'e> {
    Found(CycleWitness),
    Branch(&'e [EvalExpr]),
    Dead,
}

struct PemSearcher<'a, 'e, G: PemGraph + ?Sized> {
    g: &'a G,
    fair: &'a [Fairness],
    leaves: Vec<LeafMask>,
    budget: &'a mut CheckBudget,
    within: &'a mut dyn FnMut(usize) -> bool,
    allowed: Vec<u64>,
    pending: Vec<&'e EvalExpr>,
    undo_pending: Vec<PendingUndo<'e>>,
    ae_state: Vec<usize>,
    ae_action: Vec<usize>,
    ae_present: Vec<bool>,
    /// Reusable `saved_allowed` buffers returned when `OrFrame`s pop.
    mask_pool: Vec<Vec<u64>>,
    cs_stack: Vec<CsFrame<'e>>,
    color: Vec<u8>,
    dfs_stack: Vec<(u32, usize)>,
}

impl<'e, G: PemGraph + ?Sized> PemSearcher<'_, 'e, G> {
    fn charge_graph_work(&mut self) -> Result<(), LiveLimitError> {
        let cost = 1 + (self.g.node_count().saturating_add(self.g.edge_count())) / 4096;
        if cost > self.budget.steps_left {
            self.budget.steps_left = 0;
            return Err(LiveLimitError);
        }
        self.budget.steps_left -= cost;
        Ok(())
    }

    /// Iterative 3-color DFS checking whether `(V, self.allowed)` contains any
    /// directed cycle among `live` nodes (including self-loops).
    fn has_cycle(&mut self) -> Result<bool, LiveLimitError> {
        self.charge_graph_work()?;
        let n = self.g.node_count();
        if self.color.len() < n {
            self.color.resize(n, 0);
        } else {
            self.color[..n].fill(0);
        }
        self.dfs_stack.clear();
        for start in 0..n as u32 {
            if self.color[start as usize] != 0 || !self.g.live(start) {
                continue;
            }
            self.color[start as usize] = 1;
            self.dfs_stack.push((start, self.g.out(start).start));
            while let Some((v, mut pos)) = self.dfs_stack.pop() {
                let end = self.g.out(v).end;
                let mut descended = false;
                while pos < end {
                    let e = pos;
                    pos += 1;
                    if !bit_get(&self.allowed, e) {
                        continue;
                    }
                    let w = self.g.edge_target(e);
                    if !self.g.live(w) {
                        continue;
                    }
                    match self.color[w as usize] {
                        1 => return Ok(true),
                        0 => {
                            self.dfs_stack.push((v, pos));
                            self.color[w as usize] = 1;
                            self.dfs_stack.push((w, self.g.out(w).start));
                            descended = true;
                            break;
                        }
                        _ => {}
                    }
                }
                if !descended {
                    self.color[v as usize] = 2;
                }
            }
        }
        Ok(false)
    }

    /// Whether `self.allowed` contains at least one cycle compatible with
    /// `self.fair` and the automaton's Büchi acceptance sets (ignoring
    /// `ae_state`/`ae_action`), checking `Search::find` alone without
    /// constructing a witness walk.
    fn has_feasible_cycle(&mut self) -> Result<bool, LiveLimitError> {
        if self.fair.is_empty() && self.g.num_acc() == 0 {
            return self.has_cycle();
        }
        self.charge_graph_work()?;
        let view = BitView { g: self.g, allowed: &self.allowed, leaves: &self.leaves, ae_state: &[], ae_action: &[] };
        Ok(has_fair_cycle(&view, self.fair))
    }

    fn pruned_after_ea_shrink(&mut self) -> Result<bool, LiveLimitError> {
        if self.ae_action.iter().any(|&id| !intersects(self.leaves[id].edge_mask(), &self.allowed)) {
            return Ok(true);
        }
        let mut has_or = false;
        for &rem in &self.pending {
            if !can_satisfy_with(rem, &self.allowed, &self.leaves, &mut self.cs_stack) {
                return Ok(true);
            }
            has_or |= rem.has_or();
        }
        if has_or && !self.has_feasible_cycle()? {
            return Ok(true);
        }
        Ok(false)
    }

    /// Process all deterministic obligations (`True`, `Leaf`, `And`, 0/1-way
    /// `Or`) iteratively without pushing an `OrFrame`.
    fn drain_deterministic(&mut self) -> Result<Drain<'e>, PemSearchError> {
        while let Some(item) = self.pending.pop() {
            self.undo_pending.push(PendingUndo::Pop(item));
            self.budget.step().map_err(PemSearchError::Limit)?;
            match item {
                EvalExpr::True => {}
                &EvalExpr::Leaf(id) => match &self.leaves[id] {
                    LeafMask::AeState(mask) => {
                        if is_empty(mask) {
                            return Ok(Drain::Dead);
                        }
                        if !self.ae_present[id] {
                            self.ae_present[id] = true;
                            self.ae_state.push(id);
                        }
                    }
                    LeafMask::AeAction(mask) => {
                        if !intersects(mask, &self.allowed) {
                            return Ok(Drain::Dead);
                        }
                        if !self.ae_present[id] {
                            self.ae_present[id] = true;
                            self.ae_action.push(id);
                        }
                    }
                    LeafMask::Ea(mask) => {
                        let (nonempty, changed) = intersect_in_place(&mut self.allowed, mask);
                        if !nonempty {
                            return Ok(Drain::Dead);
                        }
                        if changed && self.pruned_after_ea_shrink().map_err(PemSearchError::Limit)? {
                            return Ok(Drain::Dead);
                        }
                    }
                },
                EvalExpr::And { items, .. } => {
                    if !self.drain_and(items).map_err(PemSearchError::Limit)? {
                        return Ok(Drain::Dead);
                    }
                }
                EvalExpr::Or(items) => match items.as_slice() {
                    [] => return Ok(Drain::Dead),
                    [only] => {
                        self.pending.push(only);
                        self.undo_pending.push(PendingUndo::Push);
                    }
                    many => return Ok(Drain::Branch(many)),
                },
            }
        }
        if is_empty(&self.allowed)
            || self.ae_action.iter().any(|&id| !intersects(self.leaves[id].edge_mask(), &self.allowed))
            || self.ae_state.iter().any(|&id| is_empty(self.leaves[id].node_mask()))
        {
            return Ok(Drain::Dead);
        }
        self.charge_graph_work().map_err(PemSearchError::Limit)?;
        let view =
            BitView { g: self.g, allowed: &self.allowed, leaves: &self.leaves, ae_state: &self.ae_state, ae_action: &self.ae_action };
        match fair_cycle_within(&view, self.fair, self.within) {
            Ok(Some(w)) => Ok(Drain::Found(w)),
            Ok(None) => Ok(Drain::Dead),
            Err(()) => Err(PemSearchError::Memory),
        }
    }

    /// Process a flat conjunction in place: intersect all `Ea` leaves directly
    /// into `self.allowed`, check and deduplicate `Ae` leaves in `O(1)`, and
    /// push only compound (`And`/`Or`) children onto `self.pending`.
    fn drain_and(&mut self, items: &'e [EvalExpr]) -> Result<bool, LiveLimitError> {
        let mut any_ea_changed = false;
        for x in items {
            if let EvalExpr::Leaf(id) = x {
                if let LeafMask::Ea(mask) = &self.leaves[*id] {
                    self.budget.step()?;
                    let (nonempty, changed) = intersect_in_place(&mut self.allowed, mask);
                    if !nonempty {
                        return Ok(false);
                    }
                    any_ea_changed |= changed;
                }
            }
        }
        if any_ea_changed && self.ae_action.iter().any(|&id| !intersects(self.leaves[id].edge_mask(), &self.allowed)) {
            return Ok(false);
        }
        for x in items {
            if let EvalExpr::Leaf(id) = x {
                match &self.leaves[*id] {
                    LeafMask::AeState(mask) => {
                        self.budget.step()?;
                        if is_empty(mask) {
                            return Ok(false);
                        }
                        if !self.ae_present[*id] {
                            self.ae_present[*id] = true;
                            self.ae_state.push(*id);
                        }
                    }
                    LeafMask::AeAction(mask) => {
                        self.budget.step()?;
                        if !intersects(mask, &self.allowed) {
                            return Ok(false);
                        }
                        if !self.ae_present[*id] {
                            self.ae_present[*id] = true;
                            self.ae_action.push(*id);
                        }
                    }
                    LeafMask::Ea(_) => {}
                }
            }
        }
        for x in items.iter().rev() {
            match x {
                EvalExpr::True | EvalExpr::Leaf(_) => {}
                other => {
                    self.pending.push(other);
                    self.undo_pending.push(PendingUndo::Push);
                }
            }
        }
        if any_ea_changed && self.pruned_after_ea_shrink()? {
            return Ok(false);
        }
        Ok(true)
    }

    fn unwind_to(&mut self, frame: &OrFrame<'e>) {
        while self.undo_pending.len() > frame.saved_undo_len {
            match self.undo_pending.pop().expect("undo entry") {
                PendingUndo::Push => {
                    self.pending.pop();
                }
                PendingUndo::Pop(x) => {
                    self.pending.push(x);
                }
            }
        }
        while self.ae_state.len() > frame.saved_ae_state_len {
            let id = self.ae_state.pop().expect("ae_state entry");
            self.ae_present[id] = false;
        }
        while self.ae_action.len() > frame.saved_ae_action_len {
            let id = self.ae_action.pop().expect("ae_action entry");
            self.ae_present[id] = false;
        }
    }

    fn advance_frames(&mut self, frames: &mut Vec<OrFrame<'e>>, mut unwinding_failed_alt: bool) -> Result<bool, LiveLimitError> {
        let word_bytes = self.allowed.len().saturating_mul(std::mem::size_of::<u64>());
        while let Some(frame) = frames.last_mut() {
            if unwinding_failed_alt {
                self.unwind_to(frame);
                match std::mem::replace(&mut frame.active_alt, ActiveAlt::None) {
                    ActiveAlt::True | ActiveAlt::EaUnchanged => {
                        // Unconstrained disjunct failed: every stricter disjunct also fails.
                        let popped = frames.pop().expect("active frame");
                        self.mask_pool.push(popped.saved_allowed);
                        continue;
                    }
                    ActiveAlt::EaShrunk(id) => {
                        let can_cache = frame.failed_pure_ea.len() < MAX_SUBSUME_MASKS
                            && (frame.failed_pure_ea.len() + 1).saturating_mul(word_bytes) <= MAX_SUBSUME_BYTES;
                        if can_cache {
                            let mut m = Vec::with_capacity(frame.saved_allowed.len());
                            intersect_into_vec(&frame.saved_allowed, self.leaves[id].edge_mask(), &mut m);
                            frame.failed_pure_ea.push(m);
                        }
                    }
                    ActiveAlt::General | ActiveAlt::None => {}
                }
            }
            let mut dispatched = false;
            while frame.next_idx < frame.items.len() {
                self.budget.step()?;
                let alt = &frame.items[frame.next_idx];
                frame.next_idx += 1;
                match alt {
                    EvalExpr::True => {
                        self.allowed.copy_from_slice(&frame.saved_allowed);
                        frame.active_alt = ActiveAlt::True;
                        dispatched = true;
                        break;
                    }
                    &EvalExpr::Leaf(id) if matches!(self.leaves[id], LeafMask::Ea(_)) => {
                        let mask = self.leaves[id].edge_mask();
                        if frame.failed_pure_ea.iter().any(|prev| is_subset_intersect(&frame.saved_allowed, mask, prev)) {
                            continue;
                        }
                        let (nonempty, changed) = intersect_into_slice(&frame.saved_allowed, mask, &mut self.allowed);
                        if !nonempty {
                            continue;
                        }
                        if !changed {
                            frame.active_alt = ActiveAlt::EaUnchanged;
                            dispatched = true;
                            break;
                        }
                        if self.pruned_after_ea_shrink()? {
                            let can_cache = frame.failed_pure_ea.len() < MAX_SUBSUME_MASKS
                                && (frame.failed_pure_ea.len() + 1).saturating_mul(word_bytes) <= MAX_SUBSUME_BYTES;
                            if can_cache {
                                frame.failed_pure_ea.push(self.allowed.clone());
                            }
                            continue;
                        }
                        frame.active_alt = ActiveAlt::EaShrunk(id);
                        dispatched = true;
                        break;
                    }
                    other => {
                        self.allowed.copy_from_slice(&frame.saved_allowed);
                        self.pending.push(other);
                        self.undo_pending.push(PendingUndo::Push);
                        frame.active_alt = ActiveAlt::General;
                        dispatched = true;
                        break;
                    }
                }
            }
            if dispatched {
                return Ok(true);
            }
            let popped = frames.pop().expect("exhausted frame");
            self.mask_pool.push(popped.saved_allowed);
            unwinding_failed_alt = true;
        }
        Ok(false)
    }

    fn search_iter(&mut self, root: &'e EvalExpr) -> Result<Option<CycleWitness>, PemSearchError> {
        self.pending.push(root);
        let mut frames: Vec<OrFrame<'e>> = Vec::new();
        loop {
            match self.drain_deterministic()? {
                Drain::Found(w) => return Ok(Some(w)),
                Drain::Branch(items) => {
                    let mut saved_allowed = self.mask_pool.pop().unwrap_or_else(|| Vec::with_capacity(self.allowed.len()));
                    saved_allowed.clear();
                    saved_allowed.extend_from_slice(&self.allowed);
                    frames.push(OrFrame {
                        items,
                        next_idx: 0,
                        saved_allowed,
                        saved_undo_len: self.undo_pending.len(),
                        saved_ae_state_len: self.ae_state.len(),
                        saved_ae_action_len: self.ae_action.len(),
                        failed_pure_ea: Vec::new(),
                        active_alt: ActiveAlt::None,
                    });
                    if !self.advance_frames(&mut frames, false).map_err(PemSearchError::Limit)? {
                        return Ok(None);
                    }
                }
                Drain::Dead => {
                    if !self.advance_frames(&mut frames, true).map_err(PemSearchError::Limit)? {
                        return Ok(None);
                    }
                }
            }
        }
    }
}

/// Search `g` for a fair accepting cycle satisfying the compact [`PemExpr`]
/// under `fair`, reserving conservative peak scratch against `within` (live
/// `-maxmem` guard) and charging PEM scratch against `budget` before allocating
/// any bitsets.
pub(crate) fn search_pem<G: PemGraph + ?Sized>(
    g: &G,
    expr: &PemExpr,
    fair: &[Fairness],
    budget: &mut CheckBudget,
    within: &mut dyn FnMut(usize) -> bool,
) -> Result<Option<CycleWitness>, PemSearchError> {
    if !g.has_init() || g.edge_count() == 0 {
        return Ok(None);
    }
    let (pem_scratch_bytes, total_live_reserve) = estimate_peak_bytes(g, expr, fair);
    if !within(total_live_reserve) {
        return Err(PemSearchError::Memory);
    }
    budget.charge_bytes(pem_scratch_bytes).map_err(PemSearchError::Limit)?;

    let mut intern = FxMap::default();
    let mut leaves = Vec::new();
    let compiled = compile_expr(expr, g, &mut intern, &mut leaves, budget).map_err(PemSearchError::Limit)?;
    let ae_present = vec![false; leaves.len()];
    let mut searcher = PemSearcher {
        g,
        fair,
        leaves,
        budget,
        within,
        allowed: all_ones(g.edge_count()),
        pending: Vec::new(),
        undo_pending: Vec::new(),
        ae_state: Vec::new(),
        ae_action: Vec::new(),
        ae_present,
        mask_pool: Vec::new(),
        cs_stack: Vec::new(),
        color: Vec::new(),
        dfs_stack: Vec::new(),
    };
    searcher.search_iter(&compiled)
}

/// The product graph with packed bitset conditions of one active PEM branch.
struct BitView<'p, G: PemGraph + ?Sized> {
    g: &'p G,
    allowed: &'p [u64],
    leaves: &'p [LeafMask],
    ae_state: &'p [usize],
    ae_action: &'p [usize],
}

impl<G: PemGraph + ?Sized> Prod for BitView<'_, G> {
    fn len(&self) -> usize {
        self.g.node_count()
    }

    #[inline]
    fn out(&self, v: u32) -> Range<usize> {
        self.g.out(v)
    }

    #[inline]
    fn tgt(&self, _v: u32, e: usize) -> u32 {
        self.g.edge_target(e)
    }

    #[inline]
    fn live(&self, v: u32) -> bool {
        self.g.live(v)
    }

    fn acc(&self, v: u32) -> &[bool] {
        self.g.node_acc(v)
    }

    fn num_acc(&self) -> usize {
        self.g.num_acc()
    }

    fn node_bits(&self, v: u32) -> &Bits {
        self.g.node_state_bits(v)
    }

    fn edge_bits(&self, v: u32, e: usize) -> &Bits {
        self.g.edge_action_bits(v, e)
    }

    #[inline]
    fn allowed(&self, _v: u32, e: usize) -> bool {
        bit_get(self.allowed, e)
    }

    #[inline]
    fn need(&self) -> (usize, usize) {
        (self.ae_state.len(), self.ae_action.len())
    }

    #[inline]
    fn node_cond(&self, v: u32, i: usize) -> bool {
        bit_get(self.leaves[self.ae_state[i]].node_mask(), v as usize)
    }

    #[inline]
    fn edge_cond(&self, _v: u32, e: usize, i: usize) -> bool {
        bit_get(self.leaves[self.ae_action[i]].edge_mask(), e)
    }
}

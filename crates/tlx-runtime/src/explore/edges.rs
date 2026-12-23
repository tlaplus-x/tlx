//! Liveness edges recorded during the search (docs/scale.md §8).
//!
//! When the model has temporal properties to check (`Caps::live_atoms`),
//! every worker records, for each state it expands, the state's fingerprint,
//! the bits of the state atoms and, for each successor in the model (in
//! generation order) and for the stuttering step (last), the target's
//! fingerprint and the bits of the action atoms of the step: the behavior
//! graph of design.md §7.4, without exploring the state space a second time.
//! Bit patterns are interned in per-worker dictionaries (there are usually
//! only a few distinct ones).
//!
//! After a successful search the logs are turned into a compact CSR graph
//! (`LiveGraph`): node `i` is the `i`-th recorded state (worker by worker),
//! edges are target ids and pattern ids, patterns are stored once. States are
//! not kept: a counterexample is rebuilt by re-executing the model along
//! its path (node fingerprints in `LiveGraph::fps`).
//!
//! The graph is isomorphic to the one the search-after-the-search builds
//! (same initial states in the same order, same successors in the same order
//! and the same bits), so the liveness checker, which numbers its product
//! nodes in BFS order from the initial states, finds the same counterexample.

use std::ops::{Deref, DerefMut, Range};
use std::sync::Arc;

use tlx_base::hash::{FpMap, Interner};

pub use tlx_live::{AtomMemo, Bits, Csr, Ids, Offsets, SliceBuf, Stutter};

use super::SourceMemo;
use crate::io::{IoError, MappedArrayBuilder, MappedSlice, MappedWriter, Plain, Spill, SpillMode, SpillVec};
use crate::model::{ErrorKind, ModelError};

/// The bytes of a block of the spilled fingerprints (1 MiB).
pub(crate) const FPS_BLOCK_BYTES: usize = 1 << 20;

/// Target total heap budget for write buffers while streaming CSR edge arrays
/// (`tgt` and `edge_pat`) across worker parts (1 MiB).
pub(crate) const CSR_STREAM_BUF_BYTES: usize = 1 << 20;

/// The fingerprints of the behavior graph's nodes (`8 B` each): in memory,
/// or streamed/spilled to disk so the product search never holds them in RAM —
/// only the nodes of a counterexample lasso are read back on a violation.
pub enum Fps {
    Mem(Vec<u64>),
    Disk(SpillVec<u64>),
}

impl Default for Fps {
    fn default() -> Self {
        Fps::Mem(Vec::new())
    }
}

impl std::fmt::Debug for Fps {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Fps::Mem(v) => f.debug_tuple("Mem").field(v).finish(),
            Fps::Disk(v) => f.debug_struct("Disk").field("len", &v.len()).field("bytes", &v.bytes()).finish(),
        }
    }
}

impl Fps {
    pub fn len(&self) -> usize {
        match self {
            Fps::Mem(v) => v.len(),
            Fps::Disk(v) => v.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn is_disk(&self) -> bool {
        matches!(self, Fps::Disk(_))
    }

    /// Borrow the underlying slice when kept in memory.
    pub fn as_slice(&self) -> Option<&[u64]> {
        match self {
            Fps::Mem(v) => Some(v),
            Fps::Disk(_) => None,
        }
    }

    /// Mutable access when kept in memory.
    pub fn as_mut_vec(&mut self) -> Option<&mut Vec<u64>> {
        match self {
            Fps::Mem(v) => Some(v),
            Fps::Disk(_) => None,
        }
    }

    /// The memory held (bytes).
    pub fn bytes(&self) -> usize {
        match self {
            Fps::Mem(v) => v.capacity() * std::mem::size_of::<u64>(),
            Fps::Disk(v) => v.bytes(),
        }
    }

    /// The fingerprint of node `i`.
    pub fn get(&self, i: usize) -> Result<u64, IoError> {
        match self {
            Fps::Mem(v) => Ok(v[i]),
            Fps::Disk(v) => v.get(i),
        }
    }

    fn new_for_build(n: usize, stream_disk: bool) -> Self {
        if stream_disk && n > 0 {
            Fps::Disk(SpillVec::new(FPS_BLOCK_BYTES, "liveness-fps"))
        } else {
            Fps::Mem(Vec::with_capacity(n))
        }
    }

    #[inline]
    fn push_stream(&mut self, fp: u64, spill: &Spill) -> Result<(), IoError> {
        match self {
            Fps::Mem(v) => {
                v.push(fp);
                Ok(())
            }
            Fps::Disk(disk) => {
                disk.push(fp);
                if disk.len().is_multiple_of(disk.block_len()) {
                    disk.spill(spill, false)?;
                    disk.settle()?;
                }
                Ok(())
            }
        }
    }

    fn finish_stream(&mut self, spill: &Spill) -> Result<(), IoError> {
        if let Fps::Disk(disk) = self {
            if !disk.is_empty() {
                disk.spill(spill, true)?;
                disk.settle()?;
            }
        }
        Ok(())
    }

    /// Move the fingerprints to the spill file, returning the bytes they
    /// held in memory; the values are read back with `get`. Nothing for no
    /// fingerprints, when they are already on disk, or with `-spill off`.
    ///
    /// The blocks are written and freed as they are copied, so that the
    /// spilled copy never adds a whole second vector of fingerprints to the
    /// memory the check is trying to give back.
    pub(crate) fn spill(&mut self, spill: &Spill) -> Result<usize, IoError> {
        if spill.mode() == SpillMode::Off {
            return Ok(0);
        }
        let Self::Mem(fps) = self else { return Ok(0) };
        if fps.is_empty() {
            return Ok(0);
        }
        let freed = fps.capacity() * std::mem::size_of::<u64>();
        let mut disk = SpillVec::new(FPS_BLOCK_BYTES, "liveness-fps");
        let block = disk.block_len();
        for (i, &fp) in fps.iter().enumerate() {
            disk.push(fp);
            if (i + 1) % block == 0 {
                disk.spill(spill, false)?;
                disk.settle()?;
            }
        }
        disk.spill(spill, true)?;
        disk.settle()?;
        // (The vector is freed here; the pages go back before the product.)
        *self = Self::Disk(disk);
        crate::mem::purge();
        Ok(freed)
    }
}

/// Evaluation of the liveness atoms (state predicates and action predicates
/// of the temporal properties and fairness) on the states of a model.
pub trait AtomBits<S> {
    /// Formulas corresponding to this recorder's atom positions, when periodic checks are sound.
    fn live_input(&self) -> Option<crate::liveness::LiveInput<'_>> {
        None
    }

    /// State-atom bits of `s`, given the action-atom bits of its outgoing
    /// steps (for `ENABLED` atoms derived from them).
    fn state(&self, s: &S, out: &[&[u64]]) -> Result<Vec<u64>, ModelError>;
    /// State-atom bits of `s`, reusing and completing per-source-state memoized
    /// state-atom verdicts accumulated across `action_in` / `action_staged_in`.
    fn state_in(&self, memo: &mut SourceMemo, s: &S, out: &[&[u64]]) -> Result<Vec<u64>, ModelError> {
        let _ = memo;
        self.state(s, out)
    }
    /// Action-atom bits of the step `s -> t`.
    fn action(&self, s: &S, t: &S) -> Result<Vec<u64>, ModelError>;
    /// Action-atom bits of the step `s -> t` (with optional `ActionMasks` mask),
    /// caching source-state atom verdicts of `s` across outgoing steps in `memo`.
    fn action_in(&self, memo: &mut SourceMemo, s: &S, t: &S, mask: Option<&[u64]>) -> Result<Vec<u64>, ModelError> {
        let _ = memo;
        match mask {
            Some(m) => self.action_only(s, t, m),
            None => self.action(s, t),
        }
    }
    /// Action-atom bits required for `ENABLED` (`StateAtom::EnabledVia`) on a
    /// constraint-rejected step `s -> t` (with optional `ActionMasks` mask).
    /// Skips non-`ENABLED` atoms and already-witnessed `ENABLED` atoms; records
    /// speculative non-control errors on `memo` for source-order `state_in`
    /// fallback instead of failing eagerly.
    fn rejected_action_in(&self, memo: &mut SourceMemo, s: &S, t: &S, mask: Option<&[u64]>) -> Result<Vec<u64>, ModelError> {
        self.action_in(memo, s, t, mask)
    }
    /// Evaluate the initial-node tableau state atoms on an initial state `t`
    /// (TLC's `LiveCheck.addInitState` checks only initial tableau nodes
    /// `0..initNodeCnt`, not non-initial nodes reachable only after a step).
    fn init_tableau(&self, t: &S) -> Result<(), ModelError> {
        self.tableau(t)
    }
    /// Evaluate the state atoms of the tableaux on `t` (TLC evaluates them
    /// on the successors of each state it expands): only whether that fails.
    fn tableau(&self, _t: &S) -> Result<(), ModelError> {
        Ok(())
    }
    /// State-atom bits of `t` where only the atoms of the tableaux matter
    /// (the others may be 0): what TLC evaluates on the successors of the
    /// states it expands, for the consistency of tableau nodes.
    fn tableau_bits(&self, t: &S) -> Result<Vec<u64>, ModelError> {
        self.state(t, &[])
    }
    /// The action atoms that the action generating a step decides (see
    /// `ActionMasks`), if any.
    fn action_masks(&self) -> Option<&ActionMasks> {
        None
    }
    /// Action-atom bits of the step `s -> t` where only the atoms of `mask`
    /// need to be evaluated (the others may be 0).
    fn action_only(&self, s: &S, t: &S, _mask: &[u64]) -> Result<Vec<u64>, ModelError> {
        self.action(s, t)
    }
    /// Whether this model has any action atoms that must be evaluated on
    /// outgoing admitted/stuttering steps.
    fn has_action_atoms(&self) -> bool {
        true
    }
    /// Whether any state atom derives `ENABLED` from outgoing action-atom bits
    /// (`StateAtom::EnabledVia`), requiring constraint-rejected steps to
    /// evaluate those `ENABLED`-only action atoms.
    fn has_rejected_action_atoms(&self) -> bool {
        self.has_action_atoms()
    }
    /// Whether any state or action atom may evaluate effectful builtins
    /// (`TLCGet`/`TLCSet`, `Print`/`PrintT`, IO, random, `TLCExt!Trace`).
    /// When `true`, workers defer `edges.successor` and `edges.found` until the
    /// source state's entire expansion passes generation and safety checks.
    fn has_effects(&self) -> bool {
        false
    }
    /// Optional store-free staging of `t` so constraint-rejected candidates
    /// can release their value-store handles while preserving `action_staged`
    /// evaluation for `ENABLED` under final `TLCGet("stats")` statistics.
    fn stage_state(&self, _t: &S) -> Option<Box<dyn std::any::Any + Send + Sync>> {
        None
    }
    /// `ENABLED`-required action-atom bits of a constraint-rejected step
    /// `s -> staged` where `staged` came from `stage_state`.
    fn action_staged(&self, _s: &S, _staged: &(dyn std::any::Any + Send + Sync)) -> Result<Vec<u64>, ModelError> {
        unreachable!("action_staged called without stage_state")
    }
    /// `ENABLED`-required action-atom bits of a constraint-rejected step
    /// `s -> staged` (with optional `ActionMasks` mask), reusing `memo` for `s`.
    fn action_staged_in(
        &self,
        memo: &mut SourceMemo,
        s: &S,
        staged: &(dyn std::any::Any + Send + Sync),
        mask: Option<&[u64]>,
    ) -> Result<Vec<u64>, ModelError> {
        let _ = (memo, mask);
        self.action_staged(s, staged)
    }
}

/// The action atoms decided by the action that generates a step: atoms
/// `<<A>>_v` where A is a union of actions of the model (its steps from a
/// state are the successors those actions generate). On a step `s -> t`
/// generated by action `a`, such an atom is evaluated if `a` is one of its
/// actions; otherwise it holds only if one of its actions also generates
/// `t` from `s` (a step to the same fingerprint), and then as on that step.
/// Most atoms are not evaluated on most steps then.
#[derive(Clone, Debug, Default)]
pub struct ActionMasks {
    /// The decided atoms (bits, as the atoms' bits).
    pub decided: Vec<u64>,
    /// Per action of the model: the decided atoms it is one of the actions
    /// of.
    pub per_action: Vec<Vec<u64>>,
    /// Per action: the atoms to evaluate on its steps (`per_action` and the
    /// atoms not decided).
    eval: Vec<Vec<u64>>,
}

impl ActionMasks {
    /// The masks of the decided atoms `decided` (bits) and, per action of
    /// the model, the decided atoms it is one of the actions of.
    pub fn new(decided: Vec<u64>, per_action: Vec<Vec<u64>>) -> ActionMasks {
        let eval = per_action.iter().map(|m| m.iter().zip(&decided).map(|(&a, &d)| a | !d).collect()).collect();
        ActionMasks { decided, per_action, eval }
    }

    /// Whether some atom is decided.
    pub fn any(&self) -> bool {
        self.decided.iter().any(|&w| w != 0)
    }
}

/// The behavior graph recorded during a search: the CSR topology, state and
/// action patterns (all owned by [`Csr`]), and the node fingerprints, which
/// may be streamed to disk because only a counterexample lasso reads them.
#[derive(Debug, Default)]
pub struct LiveGraph {
    /// The fingerprint of each node (in memory or streamed to disk).
    pub fps: Fps,
    /// The CSR graph: initial states, adjacency, interned atom patterns.
    pub csr: Csr,
}

impl Deref for LiveGraph {
    type Target = Csr;

    fn deref(&self) -> &Csr {
        &self.csr
    }
}

impl DerefMut for LiveGraph {
    fn deref_mut(&mut self) -> &mut Csr {
        &mut self.csr
    }
}

impl LiveGraph {
    /// The number of nodes: one fingerprint each (equal to `Csr::len`).
    pub fn len(&self) -> usize {
        self.fps.len()
    }

    pub fn is_empty(&self) -> bool {
        self.fps.is_empty()
    }

    /// Anonymous heap memory held (bytes; excludes disk-spilled `fps` and
    /// file-backed `SliceBuf::Mapped` edge arrays).
    pub fn anon_bytes(&self) -> usize {
        self.fps.bytes() + self.csr.anon_bytes()
    }

    /// File-backed mapped bytes held by `tgt`, `edge_pat`, and `state_pat`
    /// (`0` when fully in-memory).
    pub fn mapped_bytes(&self) -> usize {
        self.csr.mapped_bytes()
    }

    /// The anonymous heap memory held (for `-stats` and `RssGuard`).
    pub fn bytes(&self) -> usize {
        self.anon_bytes()
    }
}

/// Interned bit patterns.
#[derive(Default)]
struct Dict {
    pats: Interner<Box<[u64]>>,
}

impl Dict {
    #[inline]
    fn intern(&mut self, b: Vec<u64>) -> u32 {
        self.pats.intern(b.into())
    }
}

/// One worker's record of the states it expanded (see the module doc).
pub(super) struct EdgeRec<'m, S> {
    atoms: &'m (dyn AtomBits<S> + Sync),
    /// Per state: its fingerprint, then the targets of its edges in the
    /// model.
    fps: SpillVec<u64>,
    /// Per state: its state pattern, the number `n` of its edges in the
    /// model, their action patterns, then the stuttering step's.
    meta: SpillVec<u32>,
    states: Dict,
    actions: Dict,
    /// The states recorded.
    records: u32,
    /// Common local action-pattern id of every recorded state's stuttering
    /// step, if all recorded states so far agree on one.
    stutter_pat: Option<u32>,
    /// True once two recorded states have different stuttering action patterns.
    stutter_varies: bool,
    /// The initial states among them: (trace-log entry, record).
    init: Vec<(u64, u32)>,
    /// The state being expanded: the targets and patterns of its steps in
    /// the model, and the patterns of its steps leaving the model.
    cur_fps: Vec<u64>,
    cur_pats: Vec<u32>,
    cur_cut: Vec<u32>,
    /// Per-source-state memo of evaluated state atoms and witnessed action bits
    /// reused across outgoing steps `(s, t)`, `(s, s)`, and `end(s)`.
    cur_state_memo: SourceMemo,
    /// With `masks`: the actions of the steps in the model, the targets and
    /// actions of the steps leaving it, and scratch space.
    masks: Option<&'m ActionMasks>,
    cur_acts: Vec<u32>,
    cut_fps: Vec<u64>,
    cut_acts: Vec<u32>,
    dups: Vec<(u64, u32)>,
    /// An atom could not be evaluated: nothing more is recorded. The first
    /// error is kept (`take_error`): a non-layout-miss evaluation error halts
    /// primary BFS (at the current state for 1 worker, or at the level barrier
    /// for multiple workers) so liveness reports it where TLC does, while a
    /// non-interrupting layout miss lets exploration finish and falls back to
    /// interpreted liveness. None with `failed`: a record restored from an
    /// older checkpoint, which did not keep the error.
    failed: bool,
    error: Option<ModelError>,
}

impl<'m, S> EdgeRec<'m, S> {
    /// A record in blocks of `block_bytes` (spilled under memory pressure).
    pub(super) fn new(atoms: &'m (dyn AtomBits<S> + Sync), block_bytes: usize) -> Self {
        EdgeRec {
            atoms,
            fps: SpillVec::new(block_bytes, "edges-fps"),
            meta: SpillVec::new(block_bytes, "edges-meta"),
            states: Dict::default(),
            actions: Dict::default(),
            records: 0,
            stutter_pat: None,
            stutter_varies: false,
            init: Vec::new(),
            cur_fps: Vec::new(),
            cur_pats: Vec::new(),
            cur_cut: Vec::new(),
            cur_state_memo: SourceMemo::default(),
            masks: atoms.action_masks().filter(|m| m.any()),
            cur_acts: Vec::new(),
            cut_fps: Vec::new(),
            cut_acts: Vec::new(),
            dups: Vec::new(),
            failed: false,
            error: None,
        }
    }

    pub(super) fn fail(&mut self, e: ModelError) -> Result<(), ModelError> {
        self.record_fail(&e);
        Err(e)
    }

    fn record_fail(&mut self, e: &ModelError) {
        self.failed = true;
        self.error = Some(e.clone());
        let b = self.fps.block_len() * 8;
        self.fps = SpillVec::new(b, "edges-fps");
        self.meta = SpillVec::new(b, "edges-meta");
        self.stutter_pat = None;
        self.stutter_varies = false;
        self.init = Vec::new();
        self.cur_state_memo.clear();
    }

    /// Evaluate one liveness atom: a `StoreFull` error is returned for a
    /// store-GC retry without failing the recorder; any other error latches
    /// the recorder as failed (dropping partial recordings) and is returned.
    #[inline]
    fn eval_atom<T>(&mut self, result: Result<T, ModelError>) -> Result<T, ModelError> {
        match result {
            Ok(value) => Ok(value),
            Err(e) if e.is_store_full() => Err(e),
            Err(e) => {
                self.record_fail(&e);
                Err(e)
            }
        }
    }

    #[inline]
    fn note_stutter(&mut self, stutter: u32) {
        match self.stutter_pat {
            None => self.stutter_pat = Some(stutter),
            Some(prev) if prev != stutter => self.stutter_varies = true,
            Some(_) => {}
        }
    }

    /// Before the successors of a state are generated.
    #[inline]
    pub(super) fn begin(&mut self) {
        self.cur_fps.clear();
        self.cur_pats.clear();
        self.cur_cut.clear();
        self.cur_state_memo.clear();
        self.cur_acts.clear();
        self.cut_fps.clear();
        self.cut_acts.clear();
    }

    /// The step `s -> t` generated by action `action` (`fp`: the
    /// fingerprint of `t`; `in_model`: whether it satisfies the
    /// constraints), in generation order. The error of an atom, the first
    /// time one fails (nothing more is recorded then).
    #[inline]
    pub(super) fn successor(&mut self, s: &S, t: &S, fp: u64, action: u32, in_model: bool) -> Result<(), ModelError> {
        if self.failed || (!in_model && !self.atoms.has_rejected_action_atoms()) {
            return Ok(());
        }
        let mask = self.masks.and_then(|m| m.eval.get(action as usize)).map(Vec::as_slice);
        let r = if in_model {
            self.atoms.action_in(&mut self.cur_state_memo, s, t, mask)
        } else {
            self.atoms.rejected_action_in(&mut self.cur_state_memo, s, t, mask)
        };
        let b = self.eval_atom(r)?;
        self.record_step(b, fp, action, in_model);
        Ok(())
    }

    /// Like `successor`, for a constraint-rejected step (`in_model == false`)
    /// whose target state was staged store-free via `AtomBits::stage_state`.
    pub(super) fn successor_rejected_staged(
        &mut self,
        s: &S,
        staged: &(dyn std::any::Any + Send + Sync),
        fp: u64,
        action: u32,
    ) -> Result<(), ModelError> {
        if self.failed || !self.atoms.has_rejected_action_atoms() {
            return Ok(());
        }
        let mask = self.masks.and_then(|m| m.eval.get(action as usize)).map(Vec::as_slice);
        let r = self.atoms.action_staged_in(&mut self.cur_state_memo, s, staged, mask);
        let b = self.eval_atom(r)?;
        self.record_step(b, fp, action, false);
        Ok(())
    }

    #[inline]
    fn record_step(&mut self, b: Vec<u64>, fp: u64, action: u32, in_model: bool) {
        let p = self.actions.intern(b);
        if in_model {
            self.cur_fps.push(fp);
            self.cur_pats.push(p);
        } else {
            // Steps leaving the model are not in the graph, but count for
            // ENABLED (TLC evaluates it on the spec, not on the graph).
            self.cur_cut.push(p);
        }
        if self.masks.is_some() {
            if in_model {
                self.cur_acts.push(action);
            } else {
                self.cut_fps.push(fp);
                self.cut_acts.push(action);
            }
        }
    }

    /// With `masks`: the decided atoms of the steps to a state that several
    /// actions generate, from the steps whose actions decide them (see
    /// `ActionMasks`).
    fn share_decided(&mut self) {
        let Some(m) = self.masks else { return };
        let n = self.cur_fps.len();
        if n + self.cut_fps.len() < 2 {
            return;
        }
        self.dups.clear();
        self.dups.extend(self.cur_fps.iter().chain(&self.cut_fps).enumerate().map(|(k, &fp)| (fp, k as u32)));
        self.dups.sort_unstable();
        let mut i = 0;
        while i < self.dups.len() {
            let fp = self.dups[i].0;
            let j = i + self.dups[i..].iter().take_while(|d| d.0 == fp).count();
            if j - i > 1 {
                self.share_group(m, n, i, j);
            }
            i = j;
        }
    }

    /// `share_decided` for the steps `dups[i..j]` to one state (`n`: the
    /// number of steps in the model, numbered first).
    fn share_group(&mut self, m: &ActionMasks, n: usize, i: usize, j: usize) {
        let act = |r: &Self, k: usize| if k < n { r.cur_acts[k] } else { r.cut_acts[k - n] };
        let pat = |r: &Self, k: usize| if k < n { r.cur_pats[k] } else { r.cur_cut[k - n] };
        let none = Vec::new();
        let mask = |a: u32| m.per_action.get(a as usize).unwrap_or(&none);
        let mut shared = vec![0u64; m.decided.len()];
        for &(_, k) in &self.dups[i..j] {
            let (a, p) = (act(self, k as usize), pat(self, k as usize));
            for ((x, &b), &w) in shared.iter_mut().zip(self.actions.pats[p as usize].iter()).zip(mask(a)) {
                *x |= b & w;
            }
        }
        for d in i..j {
            let k = self.dups[d].1 as usize;
            let (a, p) = (act(self, k), pat(self, k));
            let old = &self.actions.pats[p as usize];
            let mut bits: Vec<u64> = old.to_vec();
            for (w, (&x, &own)) in bits.iter_mut().zip(shared.iter().zip(mask(a).iter().chain(std::iter::repeat(&0)))) {
                *w |= x & !own;
            }
            if bits[..] != old[..] {
                let p = self.actions.intern(bits);
                if k < n {
                    self.cur_pats[k] = p;
                } else {
                    self.cur_cut[k - n] = p;
                }
            }
        }
    }

    /// A new state `t` in the model, found as a successor: the atoms of the
    /// tableaux on it. The error of an atom, as `successor`.
    #[inline]
    pub(super) fn found(&mut self, t: &S) -> Result<(), ModelError> {
        if self.failed {
            return Ok(());
        }
        let r = self.atoms.tableau(t);
        self.eval_atom(r)
    }

    /// After all successors of `s` (fingerprint `fp`) were generated
    /// successfully. `init`: its trace-log entry if it is an initial state.
    /// The error of an atom, as `successor`.
    pub(super) fn end(&mut self, s: &S, fp: u64, init: Option<u64>) -> Result<(), ModelError> {
        if self.failed {
            return Ok(());
        }
        self.share_decided();
        let r = self.atoms.action_in(&mut self.cur_state_memo, s, s, None);
        let b = self.eval_atom(r)?;
        let stutter = self.actions.intern(b);
        let pats = &self.actions.pats;
        let outs: Vec<&[u64]> =
            self.cur_pats.iter().chain(std::iter::once(&stutter)).chain(&self.cur_cut).map(|&p| &*pats[p as usize]).collect();
        let r = self.atoms.state_in(&mut self.cur_state_memo, s, &outs);
        let b = self.eval_atom(r)?;
        let sp = self.states.intern(b);
        self.fps.push(fp);
        self.meta.push(sp);
        self.meta.push(self.cur_fps.len() as u32);
        for (&t, &p) in self.cur_fps.iter().zip(&self.cur_pats) {
            self.fps.push(t);
            self.meta.push(p);
        }
        self.meta.push(stutter);
        self.note_stutter(stutter);
        if let Some(at) = init {
            self.init.push((at, self.records));
        }
        self.records += 1;
        Ok(())
    }

    /// Whether an atom failed (nothing is recorded): on a state expanded
    /// (its steps, the state), or an atom of the tableaux on a state found.
    pub(super) fn failed(&self) -> bool {
        self.failed
    }

    /// Whether an atom failed with a non-layout-miss evaluation error that
    /// should halt primary BFS (excluding compiled layout misses that fall
    /// back to interpreted liveness after the search and legacy checkpoint
    /// records without a saved error).
    pub(super) fn has_eval_error(&self) -> bool {
        self.failed && self.error.as_ref().is_some_and(|e| !e.is_layout_miss())
    }

    /// The error of the atom that failed (the first one), if the record
    /// knows it.
    pub(super) fn take_error(&mut self) -> Option<ModelError> {
        self.error.take()
    }

    /// Write the full blocks (with `all`, every block) to disk.
    pub(super) fn spill(&mut self, spill: &Spill, all: bool) -> Result<(), IoError> {
        self.fps.spill(spill, all)?;
        self.meta.spill(spill, all)
    }

    /// Wait for the blocks being written.
    pub(super) fn settle(&mut self) -> Result<(), IoError> {
        self.fps.settle()?;
        self.meta.settle()
    }

    /// The numbers of states and edges recorded (an edge per step in the
    /// model and the stuttering step of each state).
    fn counts(&self) -> (usize, usize) {
        (self.records as usize, self.fps.len())
    }

    /// For a checkpoint (between two states: nothing in progress): the
    /// header of the record (counts, failure, initial states, the pattern
    /// dictionaries); its columns are `columns` (only ever appended to).
    pub(super) fn header(&self) -> Vec<u8> {
        let mut w = tlx_value::ser::Writer::new();
        w.u8(self.failed as u8);
        w.uvar(self.records as u64);
        w.uvar(self.fps.len() as u64);
        w.uvar(self.meta.len() as u64);
        w.usize(self.init.len());
        for &(at, r) in &self.init {
            w.uvar(at);
            w.uvar(r as u64);
        }
        for d in [&self.states, &self.actions] {
            w.usize(d.pats.len());
            for p in d.pats.iter() {
                w.usize(p.len());
                for &x in p.iter() {
                    w.uvar(x);
                }
            }
        }
        // (After the rest, so that a header without it still reads.)
        if let (true, Some(e)) = (self.failed, &self.error) {
            w.str(&e.message);
            w.u8(kind_code(e.kind));
        }
        w.into_bytes()
    }

    /// The fingerprint and metadata columns of the record.
    pub(super) fn columns(&self) -> (&SpillVec<u64>, &SpillVec<u32>) {
        (&self.fps, &self.meta)
    }

    /// A record from a checkpoint: its `header`, and the chunks of its
    /// columns (in blocks of `block_bytes`).
    pub(super) fn read_from(
        atoms: &'m (dyn AtomBits<S> + Sync),
        block_bytes: usize,
        head: &[u8],
        fps: &mut dyn FnMut() -> Result<Option<Vec<u8>>, String>,
        meta: &mut dyn FnMut() -> Result<Option<Vec<u8>>, String>,
    ) -> Result<Self, String> {
        let bad = |what: &str| format!("corrupt liveness edge log ({what})");
        let mut r = tlx_value::ser::Reader::new(head);
        let mut rec = EdgeRec::new(atoms, block_bytes);
        let e = |e: tlx_value::ser::DecodeError| bad(&e.to_string());
        rec.failed = r.u8().map_err(e)? != 0;
        rec.records = u32::try_from(r.uvar().map_err(e)?).map_err(|_| bad("records"))?;
        let nfps = r.uvar().map_err(e)? as usize;
        let nmeta = r.uvar().map_err(e)? as usize;
        let ninit = r.count(2).map_err(e)?;
        for _ in 0..ninit {
            let at = r.uvar().map_err(e)?;
            let k = u32::try_from(r.uvar().map_err(e)?).map_err(|_| bad("initial states"))?;
            rec.init.push((at, k));
        }
        for d in [&mut rec.states, &mut rec.actions] {
            let n = r.count(1).map_err(e)?;
            for _ in 0..n {
                let len = r.count(1).map_err(e)?;
                let mut p = Vec::with_capacity(len);
                for _ in 0..len {
                    p.push(r.uvar().map_err(e)?);
                }
                if d.intern(p) as usize != d.pats.len() - 1 {
                    return Err(bad("a pattern occurs twice"));
                }
            }
        }
        if rec.failed && !r.is_empty() {
            let message = r.str().map_err(e)?;
            let kind = kind_of_code(r.u8().map_err(e)?).ok_or_else(|| bad("error kind"))?;
            rec.error = Some(ModelError::of_kind(kind, message));
        }
        r.finish().map_err(e)?;
        super::checkpoint::read_values(&mut rec.fps, nfps, fps).map_err(|m| bad(&m))?;
        super::checkpoint::read_values(&mut rec.meta, nmeta, meta).map_err(|m| bad(&m))?;
        if !rec.failed && rec.records > 0 {
            let (mut stutter_pat, mut stutter_varies) = (None, false);
            {
                let mut mi = rec.meta.iter(None);
                for _ in 0..rec.records {
                    mi.next().ok_or_else(|| bad("truncated metadata"))?;
                    let m = mi.next().ok_or_else(|| bad("truncated metadata"))?;
                    for _ in 0..m {
                        mi.next().ok_or_else(|| bad("truncated metadata"))?;
                    }
                    let stutter = mi.next().ok_or_else(|| bad("truncated metadata"))?;
                    match stutter_pat {
                        None => stutter_pat = Some(stutter),
                        Some(prev) if prev != stutter => stutter_varies = true,
                        Some(_) => {}
                    }
                }
            }
            rec.stutter_pat = stutter_pat;
            rec.stutter_varies = stutter_varies;
        }
        Ok(rec)
    }
}

/// The checkpoint codes of the error kinds (the context of an atom's error
/// is `Other`). Append only: the codes are in checkpoints (`KINDS` order).
fn kind_code(k: ErrorKind) -> u8 {
    KINDS.iter().position(|&x| x == k).expect("error kind in KINDS") as u8
}

fn kind_of_code(c: u8) -> Option<ErrorKind> {
    KINDS.get(c as usize).copied()
}

/// Append only: the codes are in checkpoints (must match `kind_code`).
const KINDS: [ErrorKind; 12] = [
    ErrorKind::General,
    ErrorKind::Unsupported,
    ErrorKind::AssertFailed,
    ErrorKind::DivisionByZero,
    ErrorKind::ArgumentError,
    ErrorKind::Overflow,
    ErrorKind::NullPowerNull,
    ErrorKind::ApplyEmptySeq,
    ErrorKind::IntegerTooBig,
    ErrorKind::LayoutMiss,
    ErrorKind::FunctionDomain,
    ErrorKind::StoreFull,
];

/// Whether every recorded state across `recs` shares one stuttering
/// action-atom pattern (allowing `Stutter::Implicit`).
fn uniform_stutter<'a, 'm: 'a, S: 'm>(recs: impl Iterator<Item = &'a EdgeRec<'m, S>>) -> bool {
    let mut common: Option<&[u64]> = None;
    for r in recs {
        if r.records == 0 {
            continue;
        }
        if r.stutter_varies {
            return false;
        }
        let Some(p) = r.stutter_pat else { return false };
        let bits: &[u64] = &r.actions.pats[p as usize];
        match common {
            None => common = Some(bits),
            Some(prev) if prev != bits => return false,
            Some(_) => {}
        }
    }
    common.is_some()
}

/// Estimated peak anonymous heap allocation (bytes) of `build_graph` for `n`
/// states and `e_total` logical edges (including one stuttering step per state).
///
/// Pass 2a holds `off + fps + tgt + index`; `index` is dropped before Pass 2b
/// populates `edge_pat` and `state_pat`. When `stream_csr` is enabled, `fps`,
/// `tgt`, and `edge_pat` stream through bounded buffers to disk (`tgt` and
/// `edge_pat` are `mmap`-backed read-only with `0` anonymous residency).
fn estimate_build_bytes(n: usize, e_total: usize, implicit: bool, apats: usize, spats: usize, stream_csr: bool) -> usize {
    let e_stored = if implicit { e_total.saturating_sub(n) } else { e_total };
    let index = FpMap::bytes_with_capacity(n);
    let id_bytes = |count: usize| match Ids::zeros(0, count.saturating_sub(1) as u32) {
        Ids::U8(_) => 1,
        Ids::U16(_) => 2,
        Ids::U32(_) => 4,
    };
    let apat_bytes = id_bytes(apats);
    let spat_bytes = id_bytes(spats);
    let off_bytes: usize = if e_stored <= u32::MAX as usize { 4 } else { 8 };
    let off_size = off_bytes.saturating_mul(n + 1);
    let fps_bytes = if stream_csr { FPS_BLOCK_BYTES.min(n.saturating_mul(8)) } else { 8usize.saturating_mul(n) };
    let (pass_2a, pass_2b) = if stream_csr {
        let tgt_buf = CSR_STREAM_BUF_BYTES.min(e_stored.saturating_mul(4));
        let edge_pat_buf = CSR_STREAM_BUF_BYTES.min(e_stored.saturating_mul(apat_bytes));
        let p2a = off_size.saturating_add(fps_bytes).saturating_add(tgt_buf).saturating_add(index);
        let p2b = off_size.saturating_add(fps_bytes).saturating_add(edge_pat_buf).saturating_add(spat_bytes.saturating_mul(n));
        (p2a, p2b)
    } else {
        let base_arrays = off_size.saturating_add(fps_bytes).saturating_add(4usize.saturating_mul(e_stored));
        let p2a = base_arrays.saturating_add(index);
        let p2b = base_arrays.saturating_add(apat_bytes.saturating_mul(e_stored)).saturating_add(spat_bytes.saturating_mul(n));
        (p2a, p2b)
    };
    pass_2a.max(pass_2b)
}

/// Whether `build_graph` should stream `fps` to a [`SpillVec`] and stream
/// `tgt` and `edge_pat` to read-only `mmap`-backed spill files instead of
/// holding them on the anonymous heap.
pub(super) fn should_stream_csr(spill: &Spill, budget: usize, base: usize, limit: usize, mem_bytes: usize, n: usize) -> bool {
    if budget == usize::MAX || n == 0 {
        return false;
    }
    match spill.mode() {
        SpillMode::Off => false,
        SpillMode::Always => true,
        SpillMode::Auto => base.saturating_add(mem_bytes) > limit || mem_bytes > budget / 2,
    }
}

/// The peak memory `build` allocates for the graph of the records `recs`
/// (bytes): the CSR arrays (or bounded stream buffers when `stream_csr` is
/// set) and the fingerprint index (dropped before pattern arrays are
/// allocated), while the records are freed as they are read.
pub(super) fn build_bytes<'a, 'm: 'a, S: 'm>(
    recs: impl Iterator<Item = &'a EdgeRec<'m, S>> + Clone,
    stream_csr: bool,
) -> (usize, usize, usize) {
    let (n, e) = recs.clone().map(|r| r.counts()).fold((0, 0), |(n, e), (a, b)| (n + a, e + b));
    let implicit = uniform_stutter(recs.clone());
    // (At most this many patterns: each record's are distinct.)
    let apats: usize = recs.clone().map(|r| r.actions.pats.len()).sum();
    let spats: usize = recs.map(|r| r.states.pats.len()).sum();
    (n, e, estimate_build_bytes(n, e, implicit, apats, spats, stream_csr))
}

/// The start of the message of `liveness_memory_error`.
pub const LIVENESS_MEMORY: &str = "liveness needs more memory: ";

/// The message of liveness checking stopped by the memory budget: with
/// `what`, the process needs about `need` bytes, over the budget of
/// `budget` bytes. (TLC has no such limit: it keeps its graphs on disk.)
pub fn liveness_memory_error(what: &str, need: usize, budget: usize) -> String {
    let mib = |b: usize| b.div_ceil(1 << 20);
    let phys = crate::mem::physical_bytes();
    let advice = if need <= phys / 10 * 9 {
        format!("rerun with -maxmem {} or more", mib(need).next_multiple_of(64))
    } else {
        format!("more than this machine has ({} MiB)", mib(phys))
    };
    format!(
        "{LIVENESS_MEMORY}with {what}, the process needs about {} MiB, over the memory budget of {} MiB (-maxmem); {advice}.",
        mib(need),
        mib(budget)
    )
}

/// Run `f` over one part per record with at most `workers` threads (never
/// more than the record parts, at least one); true when every part completed
/// (`Some(())`), false when a part stopped early.
fn map_record_parts<P: Send, E: Send>(
    parts: Vec<P>,
    workers: usize,
    f: impl Fn(&tlx_base::par::Abort, P) -> Result<Option<()>, E> + Sync,
) -> Result<bool, E> {
    if parts.is_empty() {
        return Ok(true);
    }
    let threads = parts.len().min(workers.max(1));
    #[cfg(test)]
    tests::note_pool_threads(threads);
    let pool = tlx_base::par::Pool { threads, stack: tlx_base::par::Stack::Default };
    let results = pool.map_owned(parts, f)?;
    Ok(results.into_iter().all(|result| result.is_some()))
}

/// The CSR graph of the records of all workers (in worker order), or None
/// if a record is missing: an atom failed, or a target was not expanded (the
/// search did not explore the whole state space). Spilled records are read
/// back with `spill`; an error reading them.
///
/// `partial`: the search stopped at `TLCSet("exit", TRUE)` and left states
/// unexpanded. TLC then checks the properties on the graph of the states it
/// expanded, where the others have no node (LiveWorker skips them: no
/// behavior goes on from them, not even by stuttering). Here they are one
/// sink node (the last, without edges).
pub(super) fn build<S>(
    mut recs: Vec<EdgeRec<'_, S>>,
    spill: &Spill,
    partial: bool,
    stream_csr: bool,
    workers: usize,
) -> Result<Option<LiveGraph>, IoError> {
    build_graph(recs.iter_mut().collect(), spill, partial, true, stream_csr, workers)
}

/// A periodic snapshot borrows the same logs that final translation drains.
pub(super) fn build_graph<S>(
    mut recs: Vec<&mut EdgeRec<'_, S>>,
    spill: &Spill,
    partial: bool,
    drain: bool,
    stream_csr: bool,
    workers: usize,
) -> Result<Option<LiveGraph>, IoError> {
    if recs.iter().any(|r| r.failed) {
        return Ok(None);
    }
    let n: usize = recs.iter().map(|r| r.records as usize).sum();
    // (Node ids are below u32::MAX, which is not a value of an FpMap.)
    if n + 1 >= u32::MAX as usize {
        return Ok(None);
    }
    // (No sink without states: there are no edges then.)
    let sink = (partial && n > 0).then_some(n as u32);
    // Global pattern dictionaries, and each worker's ids in them.
    let mut states = Dict::default();
    let mut actions = Dict::default();
    let mut remap = Vec::with_capacity(recs.len());
    for r in &recs {
        let s: Vec<u32> = r.states.pats.iter().map(|p| states.intern(p.to_vec())).collect();
        let a: Vec<u32> = r.actions.pats.iter().map(|p| actions.intern(p.to_vec())).collect();
        remap.push((s, a));
    }
    let implicit = uniform_stutter(recs.iter().map(|r| &**r));
    let stutter = if implicit {
        let pat = recs
            .iter()
            .zip(&remap)
            .find_map(|(r, (_, amap))| (r.records > 0).then(|| amap[r.stutter_pat.expect("uniform stutter") as usize]))
            .expect("non-empty graph");
        Stutter::Implicit { nodes: n as u32, pat }
    } else {
        Stutter::Explicit
    };
    let e_total: usize = recs.iter().map(|r| r.fps.len()).sum();
    let e_stored = if implicit { e_total.saturating_sub(n) } else { e_total };
    let extra_edge = usize::from(!implicit);
    let total_nodes = n + usize::from(sink.is_some());
    // Pass 1: node ids, initial states, CSR offsets, and node fingerprints
    // (streamed directly to disk when requested).
    let mut index = FpMap::with_capacity(n);
    let mut fps = Fps::new_for_build(total_nodes, stream_csr);
    let mut init = Vec::new();
    let mut off = Offsets::with_capacity(total_nodes + 1, e_stored);
    off.push(0);
    let mut next = 0usize;
    let mut base = 0u32;
    for (r, (_, amap)) in recs.iter().zip(&remap) {
        init.extend(r.init.iter().map(|&(at, k)| (at, base + k)));
        let mut it = r.fps.iter(Some(spill));
        let mut mi = r.meta.iter(Some(spill));
        let mut write_err = None;
        let ok = (|| -> Option<()> {
            for k in 0..r.records {
                let fp = it.next()?;
                if !index.insert_new(fp, base + k) {
                    return None;
                }
                if let Err(e) = fps.push_stream(fp, spill) {
                    write_err = Some(e);
                    return None;
                }
                mi.next()?;
                let m = mi.next()?;
                next += m as usize + extra_edge;
                off.push(next);
                for _ in 0..m {
                    it.next()?;
                    mi.next()?;
                }
                let stut = mi.next()?;
                if let Stutter::Implicit { pat, .. } = stutter {
                    debug_assert_eq!(amap[stut as usize], pat);
                }
            }
            Some(())
        })();
        if let Some(e) = write_err.or_else(|| it.error().or(mi.error()).cloned()) {
            return Err(e);
        }
        if ok.is_none() {
            return Ok(None);
        }
        base += r.records;
    }
    debug_assert_eq!(next, e_stored);
    if sink.is_some() {
        // (Its state pattern does not matter: no behavior goes through it.)
        fps.push_stream(0, spill)?;
        off.push(e_stored);
    }
    fps.finish_stream(spill)?;
    init.sort_unstable();
    let init: Vec<u32> = init.into_iter().map(|(_, id)| id).collect();
    // Pass 2a: translate target fingerprints into `tgt` (in-memory or
    // streamed to a read-only mapped spill file) using `index`, then drop
    // `index` before Pass 2b populates `edge_pat` and `state_pat`.
    let tgt = build_targets(&mut recs, &index, sink, &off, e_stored, implicit, spill, drain, stream_csr, workers)?;
    let index_bytes = index.bytes();
    drop(index);
    if index_bytes >= 64 << 20 || stream_csr {
        crate::mem::purge();
    }
    let Some(tgt) = tgt else {
        return Ok(None);
    };
    // Pass 2b: populate compact `edge_pat` (in-memory or streamed read-only
    // mapping) and `state_pat` from `r.meta` alone.
    let max_apat = actions.pats.len().saturating_sub(1) as u32;
    let max_spat = states.pats.len().saturating_sub(1) as u32;
    let Some((edge_pat, state_pat)) =
        build_patterns(recs, remap, &off, e_stored, total_nodes, n, max_apat, max_spat, implicit, spill, drain, stream_csr, workers)?
    else {
        return Ok(None);
    };
    let bits = |pats: Vec<Box<[u64]>>| pats.into_iter().map(Bits::from_boxed_words).collect();
    Ok(Some(LiveGraph {
        fps,
        csr: Csr {
            init,
            off,
            tgt,
            edge_pat,
            state_pat,
            state_pats: bits(states.pats.into_values()),
            action_pats: bits(actions.pats.into_values()),
            stutter,
        },
    }))
}

/// A pattern id (`Ids`).
trait PatId: Copy + Send {
    fn of(x: u32) -> Self;
}

impl PatId for u8 {
    #[inline]
    fn of(x: u32) -> u8 {
        x as u8
    }
}

impl PatId for u16 {
    #[inline]
    fn of(x: u32) -> u16 {
        x as u16
    }
}

impl PatId for u32 {
    #[inline]
    fn of(x: u32) -> u32 {
        x
    }
}

/// Output sink for one worker's contiguous CSR edge slice during Pass 2a/2b,
/// abstracting over in-memory `&mut [T]` slices and buffered disk writers.
trait ElemSink<T: Copy>: Send {
    fn push(&mut self, value: T) -> Result<(), IoError>;
    fn finish(self) -> Result<(), IoError>;
}

struct SliceSink<'a, T> {
    buf: &'a mut [T],
    pos: usize,
}

impl<T: Copy + Send> ElemSink<T> for SliceSink<'_, T> {
    #[inline]
    fn push(&mut self, value: T) -> Result<(), IoError> {
        self.buf[self.pos] = value;
        self.pos += 1;
        Ok(())
    }

    fn finish(self) -> Result<(), IoError> {
        debug_assert_eq!(self.pos, self.buf.len());
        Ok(())
    }
}

impl<T: Plain> ElemSink<T> for MappedWriter<'_, T> {
    #[inline]
    fn push(&mut self, value: T) -> Result<(), IoError> {
        MappedWriter::push(self, value)
    }

    fn finish(self) -> Result<(), IoError> {
        MappedWriter::finish(self)
    }
}

fn slice_buf_from_mapped<T: Plain>(mapped: MappedSlice<T>) -> SliceBuf<T> {
    if mapped.is_empty() {
        SliceBuf::Heap(Vec::new())
    } else {
        SliceBuf::mapped(Arc::new(mapped))
    }
}

fn worker_edge_ranges<S>(recs: &[&mut EdgeRec<'_, S>], off: &Offsets) -> Vec<Range<usize>> {
    let mut ranges = Vec::with_capacity(recs.len());
    let mut base = 0usize;
    for r in recs {
        let records = r.records as usize;
        ranges.push(off.get(base)..off.get(base + records));
        base += records;
    }
    ranges
}

fn split_slice_sinks<'a, S, T>(mut slice: &'a mut [T], recs: &[&mut EdgeRec<'_, S>], off: &Offsets) -> Vec<SliceSink<'a, T>> {
    let mut sinks = Vec::with_capacity(recs.len());
    let mut base = 0usize;
    for r in recs {
        let records = r.records as usize;
        let (lo, hi) = (off.get(base), off.get(base + records));
        let (head, rest) = slice.split_at_mut(hi - lo);
        slice = rest;
        base += records;
        sinks.push(SliceSink { buf: head, pos: 0 });
    }
    sinks
}

#[allow(clippy::too_many_arguments)]
fn build_targets<S>(
    recs: &mut [&mut EdgeRec<'_, S>],
    index: &FpMap,
    sink: Option<u32>,
    off: &Offsets,
    e_stored: usize,
    implicit: bool,
    spill: &Spill,
    drain: bool,
    stream_csr: bool,
    workers: usize,
) -> Result<Option<SliceBuf<u32>>, IoError> {
    if stream_csr {
        let mut builder = MappedArrayBuilder::<u32>::new(spill, "liveness-tgt", e_stored)?;
        let ranges = worker_edge_ranges(recs, off);
        let writers = builder.split_ranges(&ranges, CSR_STREAM_BUF_BYTES);
        let ok = translate_targets_into(recs, index, sink, off, writers, implicit, spill, drain, workers)?;
        if !ok {
            return Ok(None);
        }
        return Ok(Some(slice_buf_from_mapped(builder.finish()?)));
    }
    let mut tgt = vec![0u32; e_stored];
    let sinks = split_slice_sinks(&mut tgt, recs, off);
    let ok = translate_targets_into(recs, index, sink, off, sinks, implicit, spill, drain, workers)?;
    Ok(ok.then_some(SliceBuf::Heap(tgt)))
}

/// Pass 2a of `build_graph`: translate edge target fingerprints from `r.fps`
/// into node ids in `sinks` using `index` (in parallel, one record per thread).
#[allow(clippy::too_many_arguments)]
fn translate_targets_into<S, W: ElemSink<u32>>(
    recs: &mut [&mut EdgeRec<'_, S>],
    index: &FpMap,
    sink: Option<u32>,
    off: &Offsets,
    sinks: Vec<W>,
    implicit: bool,
    spill: &Spill,
    drain: bool,
    workers: usize,
) -> Result<bool, IoError> {
    let extra_edge = usize::from(!implicit);
    let mut parts = Vec::with_capacity(recs.len());
    let mut base = 0usize;
    for (r, out) in recs.iter_mut().zip(sinks) {
        let records = r.records as usize;
        let first = base as u32;
        base += records;
        parts.push((&mut **r, out, first, records));
    }
    map_record_parts(parts, workers, |abort, (r, mut out, first, records)| {
        let EdgeRec { fps, .. } = r;
        let mut it =
            if drain { std::mem::replace(fps, SpillVec::new(4096, "edges-fps")).drain(Some(spill)) } else { fps.iter(Some(spill)) };
        let mut write_err = None;
        let ok = (|| -> Option<()> {
            for k in 0..records {
                if abort.requested() {
                    return None;
                }
                let u = first as usize + k;
                let m = (off.get(u + 1) - off.get(u)) - extra_edge;
                it.next()?;
                for _ in 0..m {
                    let target = index.get(it.next()?).or(sink)?;
                    if let Err(e) = out.push(target) {
                        write_err = Some(e);
                        return None;
                    }
                }
                if !implicit {
                    if let Err(e) = out.push(first + k as u32) {
                        write_err = Some(e);
                        return None;
                    }
                }
            }
            if let Err(e) = out.finish() {
                write_err = Some(e);
                return None;
            }
            Some(())
        })();
        match write_err.or_else(|| it.error().cloned()) {
            Some(e) => Err(e),
            None => Ok(ok),
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn build_patterns<S>(
    recs: Vec<&mut EdgeRec<'_, S>>,
    remap: Vec<(Vec<u32>, Vec<u32>)>,
    off: &Offsets,
    e_stored: usize,
    total_nodes: usize,
    n: usize,
    max_apat: u32,
    max_spat: u32,
    implicit: bool,
    spill: &Spill,
    drain: bool,
    stream_csr: bool,
    workers: usize,
) -> Result<Option<(Ids, Ids)>, IoError> {
    let mut state_pat = Ids::zeros(total_nodes, max_spat);
    if stream_csr {
        let edge_pat = if max_apat <= u8::MAX as u32 {
            build_patterns_streamed::<S, u8>(recs, remap, off, e_stored, &mut state_pat, n, implicit, spill, drain, workers)?
                .map(|m| Ids::U8(slice_buf_from_mapped(m)))
        } else if max_apat <= u16::MAX as u32 {
            build_patterns_streamed::<S, u16>(recs, remap, off, e_stored, &mut state_pat, n, implicit, spill, drain, workers)?
                .map(|m| Ids::U16(slice_buf_from_mapped(m)))
        } else {
            build_patterns_streamed::<S, u32>(recs, remap, off, e_stored, &mut state_pat, n, implicit, spill, drain, workers)?
                .map(|m| Ids::U32(slice_buf_from_mapped(m)))
        };
        return Ok(edge_pat.map(|ep| (ep, state_pat)));
    }
    let mut edge_pat = Ids::zeros(e_stored, max_apat);
    macro_rules! dispatch {
        ($ep:expr, $e:ty) => {{
            let ep = $ep.as_mut_slice().expect("in-memory edge_pat");
            let sinks = split_slice_sinks(ep, &recs, off);
            translate_patterns_state::<S, $e, _>(recs, remap, sinks, &mut state_pat, n, implicit, spill, drain, workers)?
        }};
    }
    let ok = match &mut edge_pat {
        Ids::U8(ep) => dispatch!(ep, u8),
        Ids::U16(ep) => dispatch!(ep, u16),
        Ids::U32(ep) => dispatch!(ep, u32),
    };
    Ok(ok.then_some((edge_pat, state_pat)))
}

#[allow(clippy::too_many_arguments)]
fn build_patterns_streamed<S, E: PatId + Plain>(
    recs: Vec<&mut EdgeRec<'_, S>>,
    remap: Vec<(Vec<u32>, Vec<u32>)>,
    off: &Offsets,
    e_stored: usize,
    state_pat: &mut Ids,
    n: usize,
    implicit: bool,
    spill: &Spill,
    drain: bool,
    workers: usize,
) -> Result<Option<MappedSlice<E>>, IoError> {
    let mut builder = MappedArrayBuilder::<E>::new(spill, "liveness-edge-pat", e_stored)?;
    let ranges = worker_edge_ranges(&recs, off);
    let writers = builder.split_ranges(&ranges, CSR_STREAM_BUF_BYTES);
    let ok = translate_patterns_state::<S, E, _>(recs, remap, writers, state_pat, n, implicit, spill, drain, workers)?;
    if !ok {
        return Ok(None);
    }
    Ok(Some(builder.finish()?))
}

/// Dispatch on the width of `state_pat`'s `Ids` slice, filling it and the
/// `sinks` from `r.meta` after `index` is dropped.
#[allow(clippy::too_many_arguments)]
fn translate_patterns_state<S, E: PatId, W: ElemSink<E>>(
    recs: Vec<&mut EdgeRec<'_, S>>,
    remap: Vec<(Vec<u32>, Vec<u32>)>,
    sinks: Vec<W>,
    state_pat: &mut Ids,
    n: usize,
    implicit: bool,
    spill: &Spill,
    drain: bool,
    workers: usize,
) -> Result<bool, IoError> {
    macro_rules! dispatch {
        ($sp:expr) => {{
            let sp = $sp.as_mut_slice().expect("in-memory state_pat");
            translate_patterns_into(recs, remap, sinks, &mut sp[..n], implicit, spill, drain, workers)
        }};
    }
    match state_pat {
        Ids::U8(sp) => dispatch!(sp),
        Ids::U16(sp) => dispatch!(sp),
        Ids::U32(sp) => dispatch!(sp),
    }
}

#[allow(clippy::too_many_arguments)]
fn translate_patterns_into<S, E: PatId, P: PatId, W: ElemSink<E>>(
    recs: Vec<&mut EdgeRec<'_, S>>,
    remap: Vec<(Vec<u32>, Vec<u32>)>,
    sinks: Vec<W>,
    state_pat: &mut [P],
    implicit: bool,
    spill: &Spill,
    drain: bool,
    workers: usize,
) -> Result<bool, IoError> {
    let mut parts = Vec::with_capacity(recs.len());
    let mut sp_rest = state_pat;
    for ((r, (smap, amap)), out) in recs.into_iter().zip(remap).zip(sinks) {
        let records = r.records as usize;
        let (s, sr) = sp_rest.split_at_mut(records);
        sp_rest = sr;
        parts.push((r, smap, amap, out, s));
    }
    map_record_parts(parts, workers, |abort, (r, smap, amap, mut out, s)| {
        let EdgeRec { meta, .. } = r;
        let mut mi =
            if drain { std::mem::replace(meta, SpillVec::new(4096, "edges-meta")).drain(Some(spill)) } else { meta.iter(Some(spill)) };
        let mut write_err = None;
        let ok = (|| -> Option<()> {
            for sk in s.iter_mut() {
                if abort.requested() {
                    return None;
                }
                *sk = P::of(smap[mi.next()? as usize]);
                let m = mi.next()?;
                for _ in 0..m {
                    if let Err(e) = out.push(E::of(amap[mi.next()? as usize])) {
                        write_err = Some(e);
                        return None;
                    }
                }
                let stut = mi.next()?;
                if !implicit {
                    if let Err(e) = out.push(E::of(amap[stut as usize])) {
                        write_err = Some(e);
                        return None;
                    }
                }
            }
            if let Err(e) = out.finish() {
                write_err = Some(e);
                return None;
            }
            Some(())
        })();
        match write_err.or_else(|| mi.error().cloned()) {
            Some(e) => Err(e),
            None => Ok(ok),
        }
    })
}

#[cfg(test)]
mod tests;

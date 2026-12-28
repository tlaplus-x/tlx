//! Writing the next level, one `Writer` per worker (docs/scale.md §5.1).
//!
//! A writer appends the states a worker finds: blocks of objects by default,
//! or encoded blocks in segments under memory pressure (`Queue::squeeze`), as
//! `Config::kinds` says. The segments are handed to the disk by the queue once
//! they are closed (`Queue::spill_writer`).

use std::sync::atomic::Ordering;
use std::sync::Arc;

use super::block::{Block, Kind, Segment, Task};
use super::codec::{self, XorPrev};
use super::seg::Seg;
use super::{BlockKinds, Queue, StateCodec, BLOCK};
use crate::model::{Persist, StateFormat};

/// An encoded block being written: from `start` in the open segment.
struct Open {
    start: usize,
    n: u32,
    kind: Kind,
    depth: u32,
}

/// The blocks a worker writes (the new states of the next level), in
/// order: blocks of objects and encoded blocks (with a `StateFormat`: see
/// `BlockKinds`).
pub(crate) struct Writer<S> {
    /// Finished blocks.
    pub(super) blocks: Vec<Block<S>>,
    /// The states written (in all blocks).
    len: usize,
    /// The open block of objects.
    tasks: Vec<Task<S>>,
    /// Whether `tasks` holds fallback objects from failed `Persist::write_state`
    /// or `u32` offset overflow rather than a deliberate `Objects` block.
    fallback_objects: bool,
    /// The open segment, its finished blocks and its open block.
    seg: Vec<u8>,
    seg_blocks: Vec<Open>,
    open: Option<Open>,
    /// A segment was filled: start the next ones at full size.
    filled: bool,
    /// The previous record of the open XOR block; scratch words.
    prev: XorPrev,
    cur: Vec<u64>,
    /// Reusable serialization scratch buffer for `StateFormat::Bytes`.
    scratch: Vec<u8>,
    /// The blocks before this one were spilled, or offered to be, or kept
    /// (`Queue::spill_writer`); the segments kept in memory.
    pub(super) spilled: usize,
    pub(super) kept: usize,
}

impl<S> Writer<S> {
    pub(super) fn new(words: usize) -> Writer<S> {
        Writer {
            blocks: Vec::new(),
            len: 0,
            tasks: Vec::new(),
            fallback_objects: false,
            seg: Vec::new(),
            seg_blocks: Vec::new(),
            open: None,
            filled: false,
            prev: XorPrev::new(words),
            cur: vec![0; words],
            scratch: Vec::new(),
            spilled: 0,
            kept: 0,
        }
    }

    /// The states written.
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// Number of sealed blocks (encoded or object) finished by this writer.
    #[inline]
    pub(crate) fn sealed_blocks(&self) -> usize {
        self.blocks.len()
    }

    /// Move all already-sealed blocks out of this writer without closing its
    /// currently open block or segment.
    pub(crate) fn take_sealed(&mut self) -> Vec<Block<S>> {
        self.spilled = 0;
        std::mem::take(&mut self.blocks)
    }

    /// Append `t` (with its precomputed fingerprint `fp` for `StateFormat::Bytes`).
    #[inline]
    pub(super) fn push(&mut self, q: &Queue<'_, S>, t: Task<S>, fp: u64) {
        self.len += 1;
        match q.format {
            Some(StateFormat::Words(codec)) if self.encode_next(q, t.depth) => self.push_encoded(q, codec, &t),
            Some(StateFormat::Bytes(persist)) if self.encode_next(q, t.depth) => self.push_bytes(q, persist, t, fp),
            _ => self.push_object(q, t),
        }
    }

    /// Append the state of `t` encoded (with a word codec: `push` without
    /// taking the state).
    #[inline]
    pub(super) fn push_ref(&mut self, q: &Queue<'_, S>, t: &Task<S>) {
        self.len += 1;
        let Some(StateFormat::Words(codec)) = q.format else {
            unreachable!("encoding a state by reference without a word codec");
        };
        self.push_encoded(q, codec, t);
    }

    /// Append the record `(log, fp, words)` in an XOR-varint block (a state
    /// already encoded, see `ResumePoint::transcode`).
    pub(super) fn push_words(&mut self, q: &Queue<'_, S>, log: u64, fp: u64, depth: u32, words: &[u64]) {
        self.len += 1;
        let kind = self.begin_record(q, Kind::Xor, depth);
        debug_assert_eq!(kind, Kind::Xor);
        codec::put_xor(&mut self.seg, &mut self.prev, log, fp, words);
    }

    /// Append the finished block `b` (after the states written so far).
    pub(super) fn append(&mut self, q: &Queue<'_, S>, b: Block<S>) {
        self.close_objects();
        self.close_block();
        self.freeze(q);
        self.len += b.len();
        self.blocks.push(b);
    }

    /// With a state format: whether to encode the next state (of depth
    /// `depth`): as the open block if it has room, else as `Config::kinds`
    /// says. Fallback `Objects` blocks do not suppress re-entering `Bytes`
    /// encoding for subsequent serializable states.
    #[inline]
    fn encode_next(&mut self, q: &Queue<'_, S>, depth: u32) -> bool {
        if let Some(o) = &self.open {
            if (o.n as usize) < BLOCK && o.depth == depth {
                return true;
            }
        } else if !self.fallback_objects {
            if let Some(l) = self.tasks.last() {
                if self.tasks.len() < BLOCK && (q.mixed_depth_objects || l.depth == depth) {
                    return false;
                }
            }
        }
        match q.cfg.kinds {
            BlockKinds::Raw | BlockKinds::Xor => true,
            BlockKinds::Objects => false,
            BlockKinds::Auto => q.squeeze.load(Ordering::Relaxed),
        }
    }

    fn push_object(&mut self, q: &Queue<'_, S>, t: Task<S>) {
        if self.open.is_some() || !self.seg_blocks.is_empty() {
            // (The encoded blocks come first.)
            self.close_block();
            self.freeze_and_spill(q);
        }
        if self.tasks.len() == BLOCK || (!q.mixed_depth_objects && self.tasks.last().is_some_and(|l| l.depth != t.depth)) {
            self.close_objects();
        }
        if !q.mixed_depth_objects && self.tasks.capacity() == 0 {
            self.tasks.reserve_exact(BLOCK);
        }
        self.fallback_objects = false;
        self.tasks.push(t);
    }

    fn push_fallback_object(&mut self, q: &Queue<'_, S>, t: Task<S>) {
        if self.open.is_some() || !self.seg_blocks.is_empty() {
            self.close_block();
            self.freeze_and_spill(q);
        }
        if self.tasks.len() == BLOCK || (!q.mixed_depth_objects && self.tasks.last().is_some_and(|l| l.depth != t.depth)) {
            self.close_objects();
        }
        self.fallback_objects = true;
        self.tasks.push(t);
    }

    pub(super) fn close_objects(&mut self) {
        self.fallback_objects = false;
        if !self.tasks.is_empty() {
            let tasks = std::mem::take(&mut self.tasks);
            self.blocks.push(Block::Objects { tasks });
        }
    }

    fn push_encoded(&mut self, q: &Queue<'_, S>, codec: &dyn StateCodec<S>, t: &Task<S>) {
        let kind = self.begin_record(q, if q.cfg.kinds == BlockKinds::Raw { Kind::Raw } else { Kind::Xor }, t.depth);
        // (A raw record is encoded through `prev.words`, unused by raw
        // blocks; an XOR one through `cur`.)
        match kind {
            Kind::Raw => {
                let fp = codec.encode(&t.state, &mut self.prev.words);
                codec::put_raw(&mut self.seg, t.log, fp, &self.prev.words);
            }
            Kind::Xor => {
                let at = self.seg.len();
                let fp = codec.encode(&t.state, &mut self.cur);
                codec::put_xor(&mut self.seg, &mut self.prev, t.log, fp, &self.cur);
                debug_assert!(self.seg.len() - at <= codec::xor_max_size(self.cur.len()));
            }
            Kind::Bytes => unreachable!("word codec opened a byte block"),
        }
    }

    fn push_bytes(&mut self, q: &Queue<'_, S>, persist: &dyn Persist<S>, t: Task<S>, fp: u64) {
        self.scratch.clear();
        if persist.write_state(&t.state, &mut self.scratch).is_err() {
            self.push_fallback_object(q, t);
            return;
        }
        let Some(rec_len) = codec::bytes_record_len(t.log, self.scratch.len()) else {
            self.push_fallback_object(q, t);
            return;
        };
        // (Any preceding object blocks come first.)
        self.close_objects();
        if self.open.as_ref().is_some_and(|o| o.n as usize == BLOCK || o.depth != t.depth || o.kind != Kind::Bytes) {
            self.close_block();
        }
        let limit = q.cfg.seg_bytes.min(u32::MAX as usize);
        let oversized = rec_len > limit;
        if !self.seg.is_empty() && (oversized || self.seg.len().saturating_add(rec_len) > limit) {
            self.close_block();
            self.filled = true;
            self.freeze_and_spill(q);
        }
        if self.open.is_none() {
            if self.seg.capacity() == 0 {
                if oversized {
                    self.seg.reserve_exact(rec_len);
                } else {
                    match q.mem.reuse() {
                        Some(buf) => self.seg = buf,
                        None => {
                            let cap = if self.filled { limit } else { limit.min(4096).max(rec_len) };
                            self.seg.reserve_exact(cap);
                        }
                    }
                }
            }
            self.open = Some(Open { start: self.seg.len(), n: 0, kind: Kind::Bytes, depth: t.depth });
        }
        if !oversized && self.seg.capacity() < self.seg.len() + rec_len {
            let target = (self.seg.len() + rec_len).max(self.seg.capacity().saturating_mul(2)).min(limit);
            self.seg.reserve_exact(target - self.seg.len());
        }
        let before = self.seg.len();
        codec::put_bytes(&mut self.seg, t.log, fp, &self.scratch);
        debug_assert_eq!(self.seg.len() - before, rec_len);
        self.open.as_mut().unwrap().n += 1;
        if oversized {
            // Standalone segment for an oversized state: freeze and offer to
            // disk immediately so it does not stay pinned in the writer.
            self.close_block();
            self.filled = true;
            self.freeze_and_spill(q);
            if self.scratch.capacity() > q.cfg.seg_bytes.max(64 << 10) {
                self.scratch = Vec::new();
            }
        }
    }

    /// Make room for a record of depth `depth` in the open encoded block
    /// (opening one of kind `new` if needed, and a segment): the kind of
    /// the open block.
    fn begin_record(&mut self, q: &Queue<'_, S>, new: Kind, depth: u32) -> Kind {
        // (The objects come first.)
        self.close_objects();
        if self.open.as_ref().is_some_and(|o| o.n as usize == BLOCK || o.depth != depth) {
            self.close_block();
        }
        let w = self.prev.words.len();
        let kind = self.open.as_ref().map_or(new, |o| o.kind);
        let max = if kind == Kind::Raw { codec::raw_size(w) } else { codec::xor_max_size(w) };
        if !self.seg.is_empty() && self.seg.len() + max > q.cfg.seg_bytes {
            self.close_block();
            self.filled = true;
            self.freeze_and_spill(q);
        }
        if self.open.is_none() {
            if self.seg.capacity() == 0 {
                match q.mem.reuse() {
                    Some(buf) => self.seg = buf,
                    None => {
                        let cap = if self.filled { q.cfg.seg_bytes } else { q.cfg.seg_bytes.min(4096) };
                        self.seg.reserve_exact(cap);
                    }
                }
                self.seg.reserve(max);
            }
            if kind == Kind::Xor {
                self.prev.reset();
            }
            self.open = Some(Open { start: self.seg.len(), n: 0, kind, depth });
        }
        self.open.as_mut().unwrap().n += 1;
        kind
    }

    /// Close the open encoded block.
    pub(super) fn close_block(&mut self) {
        if let Some(o) = self.open.take() {
            self.seg_blocks.push(o);
        }
    }

    /// Turn the open segment's blocks into `Block`s and offer newly sealed
    /// segments to disk immediately when spilling is active.
    fn freeze_and_spill(&mut self, q: &Queue<'_, S>) {
        self.freeze(q);
        if q.spilling() {
            q.spill_writer(self);
        }
    }

    /// Turn the open segment's blocks into `Block`s.
    pub(super) fn freeze(&mut self, q: &Queue<'_, S>) {
        if self.seg_blocks.is_empty() {
            return;
        }
        let data = std::mem::take(&mut self.seg);
        debug_assert!(data.len() <= u32::MAX as usize, "segment length exceeds u32 offsets");
        let ends: Vec<usize> = self.seg_blocks.iter().skip(1).map(|o| o.start).chain([data.len()]).collect();
        let seg = Seg::new(Segment { data, mem: Arc::downgrade(&q.mem) });
        for (o, end) in self.seg_blocks.drain(..).zip(ends) {
            self.blocks.push(Block::Encoded {
                seg: seg.clone(),
                start: o.start as u32,
                end: end as u32,
                n: o.n,
                kind: o.kind,
                depth: o.depth,
            });
        }
    }

    /// Take all blocks written (closing the open ones).
    pub(crate) fn take(&mut self, q: &Queue<'_, S>) -> Vec<Block<S>> {
        self.close_objects();
        self.close_block();
        self.freeze(q);
        if q.mixed_depth_objects {
            if let Some(last) = self.blocks.last_mut() {
                last.shrink_objects();
            }
        }
        self.len = 0;
        self.spilled = 0;
        self.kept = 0;
        std::mem::take(&mut self.blocks)
    }

    /// Non-destructively visit every state held by this writer (sealed blocks,
    /// open object block, and open encoded segment blocks) for safepoint root
    /// scanning.
    pub(crate) fn visit_states(
        &self,
        cache: &mut super::SegCache,
        prev: &mut XorPrev,
        visit: &mut dyn FnMut(super::StateRef<'_, S>),
    ) -> Result<(), crate::io::IoError> {
        for b in &self.blocks {
            b.visit_states(cache, prev, visit)?;
        }
        for t in &self.tasks {
            visit(super::StateRef::Obj(&t.state));
        }
        for o in self.seg_blocks.iter().chain(self.open.iter()) {
            let mut pos = o.start;
            prev.reset();
            for _ in 0..o.n {
                match o.kind {
                    Kind::Raw => {
                        let size = codec::raw_size(prev.words.len());
                        let _ = codec::get_raw(&self.seg[pos..pos + size], &mut prev.words);
                        pos += size;
                    }
                    Kind::Xor => {
                        let _ = codec::get_xor(&self.seg, &mut pos, prev);
                    }
                    Kind::Bytes => {
                        return Err(crate::io::IoError("byte-encoded queue blocks do not support value-store root scanning".into()));
                    }
                }
                visit(super::StateRef::Words(&prev.words));
            }
        }
        Ok(())
    }
}

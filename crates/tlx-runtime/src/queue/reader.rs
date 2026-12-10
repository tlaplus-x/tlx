//! Reading a claimed block, state by state (`docs/scale.md` §5.2).
//!
//! A worker claims a block and reads its states through a `Reader`: objects
//! are taken from the end of the vector, encoded records are decoded with
//! the queue's `StateFormat` (`StateCodec` or `Persist`) out of the block's
//! segment bytes (read back from disk first if it was spilled).

use std::sync::Arc;

use super::block::{Block, Kind, Segment};
use super::codec::{self, XorPrev};
use super::Task;
use crate::io::IoError;
use crate::model::StateFormat;

/// A block claimed by a worker, read state by state.
pub(crate) struct Reader<S> {
    block: Block<S>,
    /// Encoded: the bytes of the block's segment, once loaded (`load`).
    pub(super) data: Option<Arc<Segment>>,
    /// Encoded: the byte offset of the next record, and the records left.
    pos: usize,
    pub(super) left: usize,
}

impl<S> Reader<S> {
    /// A reader of `block` (whose segment is not loaded yet).
    pub(super) fn new(mut block: Block<S>, prev: &mut XorPrev) -> Reader<S> {
        let (pos, left) = match &mut block {
            Block::Objects { tasks, .. } => {
                // (Taken from the end.)
                tasks.reverse();
                (0, tasks.len())
            }
            Block::Encoded { start, n, .. } => {
                prev.reset();
                (*start as usize, *n as usize)
            }
        };
        Reader { block, data: None, pos, left }
    }

    /// Have the bytes of an encoded block in memory (reading its segment
    /// back if spilled).
    pub(crate) fn load(&mut self) -> Result<(), IoError> {
        if let (Some(seg), None) = (self.block.seg(), &self.data) {
            self.data = Some(seg.get()?);
        }
        Ok(())
    }

    /// The states left.
    pub(crate) fn left(&self) -> usize {
        self.left
    }

    /// Whether the block is a compressed one (moved to the archive whole
    /// once read, see `Queue::append`).
    #[inline]
    pub(crate) fn compressed(&self) -> bool {
        matches!(self.block, Block::Encoded { kind: Kind::Xor, .. })
    }

    /// The block read (all of it, also the states already read, if encoded).
    pub(crate) fn into_block(self) -> Block<S> {
        // (The segment's bytes are released: it may be spilled.)
        self.block
    }

    /// Non-destructively visit states held by this reader for safepoint root
    /// scanning. When `include_consumed` is true (a compressed block destined
    /// for a retained whole-block archive), visits the entire block; otherwise
    /// visits only the last `self.left` unread records so already-consumed
    /// frontier states can be reclaimed immediately.
    pub(crate) fn visit_states(
        &self,
        include_consumed: bool,
        cache: &mut super::SegCache,
        prev: &mut XorPrev,
        visit: &mut dyn FnMut(super::StateRef<'_, S>),
    ) -> Result<(), IoError> {
        if include_consumed {
            self.block.visit_states(cache, prev, visit)
        } else {
            self.block.visit_suffix(self.left, cache, prev, visit)
        }
    }

    /// Approximate decoded byte size per state in this block, used to cap
    /// staged steal batches (`STAGED_BATCH_BYTES`) for wide states.
    pub(crate) fn approx_state_bytes(&self, words: usize) -> usize {
        match &self.block {
            Block::Objects { .. } => 1,
            Block::Encoded { kind: Kind::Raw | Kind::Xor, .. } => (8 * words).max(1),
            Block::Encoded { start, end, n, kind: Kind::Bytes, .. } => ((end - start) as usize / (*n as usize).max(1)).max(1),
        }
    }

    /// The next state, decoded with `format` (with `prev` the scratch of
    /// this reader, reusing `spare` if given). On decode error for a
    /// `Kind::Bytes` block, `self.left` and `self.pos` remain unchanged.
    #[inline]
    pub(super) fn next(
        &mut self,
        format: Option<StateFormat<'_, S>>,
        prev: &mut XorPrev,
        spare: &mut Option<S>,
    ) -> Result<Option<Task<S>>, IoError> {
        if self.left == 0 {
            return Ok(None);
        }
        match &mut self.block {
            Block::Objects { tasks, .. } => {
                self.left -= 1;
                Ok(tasks.pop())
            }
            Block::Encoded { kind, depth, end, .. } => {
                let data = &self.data.as_ref().expect("reading a block not loaded").data;
                match kind {
                    Kind::Raw => {
                        let Some(StateFormat::Words(codec)) = format else {
                            unreachable!("word-encoded block without a codec");
                        };
                        self.left -= 1;
                        let size = codec::raw_size(prev.words.len());
                        let (log, fp) = codec::get_raw(&data[self.pos..self.pos + size], &mut prev.words);
                        self.pos += size;
                        // SAFETY: records originate in encode (or validate at recovery).
                        // Seg::get verifies spilled bytes against the original BlockRef's
                        // in-memory checksums before they reach this reader.
                        let state = unsafe {
                            match spare.take() {
                                Some(old) => codec.decode_into_trusted(&prev.words, *depth, fp, old),
                                None => codec.decode_trusted(&prev.words, *depth, fp),
                            }
                        };
                        Ok(Some(Task { state, log, depth: *depth }))
                    }
                    Kind::Xor => {
                        let Some(StateFormat::Words(codec)) = format else {
                            unreachable!("word-encoded block without a codec");
                        };
                        self.left -= 1;
                        let fp = codec::get_xor(data, &mut self.pos, prev);
                        let log = prev.log;
                        // SAFETY: records originate in encode (or validate at recovery).
                        // Seg::get verifies spilled bytes against the original BlockRef's
                        // in-memory checksums before they reach this reader.
                        let state = unsafe {
                            match spare.take() {
                                Some(old) => codec.decode_into_trusted(&prev.words, *depth, fp, old),
                                None => codec.decode_trusted(&prev.words, *depth, fp),
                            }
                        };
                        Ok(Some(Task { state, log, depth: *depth }))
                    }
                    Kind::Bytes => {
                        let Some(StateFormat::Bytes(persist)) = format else {
                            unreachable!("byte-encoded block without a persist codec");
                        };
                        let saved_pos = self.pos;
                        let (log, fp, payload) = match codec::get_bytes(data, &mut self.pos, *end as usize) {
                            Ok(r) => r,
                            Err(msg) => {
                                self.pos = saved_pos;
                                return Err(IoError(msg));
                            }
                        };
                        match persist.read_state(payload, *depth, fp) {
                            Ok(state) => {
                                self.left -= 1;
                                Ok(Some(Task { state, log, depth: *depth }))
                            }
                            Err(msg) => {
                                self.pos = saved_pos;
                                Err(IoError(msg))
                            }
                        }
                    }
                }
            }
        }
    }
}

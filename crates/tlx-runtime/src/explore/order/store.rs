//! Candidate state storage for multi-worker BFS representative selection:
//! XOR-varint encoding, Stage 4 disk spilling/prefetching, and non-destructive
//! GC root scanning.

use std::sync::Arc;

use super::super::tracelog::LogRef;
use crate::io::{BlockRef, BlockStore, IoError, Pending, Prefetch, Spill};
use crate::queue::codec::{self, XorPrev};
use crate::queue::StateCodec;
use tlx_base::bytes::{get_uvar_trusted, put_uvar};

/// What a candidate kept needs besides its state (stored with the state).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::explore) struct Meta {
    /// The parent's trace-log entry.
    pub(super) parent: LogRef,
    pub(super) depth: u32,
    /// The action that generated it.
    pub(super) action: u32,
}

/// The states of the candidates one worker buffered, in the order they were
/// offered (see the parent module).
///
/// Every candidate's state is needed until the level is resolved (only then
/// is the representative of its class known), so a whole level of states is
/// held at a time. For a model with wide states and wide levels that is the
/// search's memory: MultiPaxos_MC buffers 335 words for each of more than
/// ten million candidates at its widest level, tens of GiB against the
/// 2 GiB the whole single-worker search needs, which the machine pays for
/// in page faults, memory traffic and cache misses (docs/scale.md). The
/// states of a level are alike, so with a state codec (the compiled tier)
/// each is stored XOR-varint encoded against the previous one, as the
/// queue's blocks are: the same candidates cost a few percent of that. A
/// model whose states are not words (the interpreter) keeps them, as
/// before.
///
/// Encoded, the records are appended to segments (`seg_bytes`, whole
/// records each, as the queue's); under memory pressure (`Order::spill`)
/// each full segment goes to disk as it rolls over, and `resolve` reads
/// them back in order, the next one read ahead. Even encoded, a wide level
/// is too much for a small budget: MultiPaxos_MC's candidates took 1.5 GiB
/// with 8 or 16 workers, whatever the budget, and a run in a control group
/// of 1.7 GiB (budget 857 MiB) was killed.
///
/// A state stored encoded is decoded after the ones before it, so `resolve`
/// visits the candidates in the order they were offered. Which state of a
/// class represents it, the counts, the BFS positions (from the keys) and
/// the outdegrees do not depend on that order; which of several violations
/// of the level is reported first does (docs/compat.md, tier 3).
pub(in crate::explore) enum CandStore<'m, S> {
    /// The states as words, XOR-varint encoded against the previous one.
    Words(Box<Words<'m, S>>),
    /// The states themselves.
    Objects(Vec<Option<(S, Meta)>>),
}

/// A full segment of encoded candidates.
enum CandSeg {
    Mem(Vec<u8>),
    /// Handed to the writer thread.
    Pending(Arc<Pending>),
    Disk(BlockRef),
}

pub(in crate::explore) struct Words<'m, S> {
    codec: &'m dyn StateCodec<S>,
    /// The full segments, in order, and the one appended to (records are
    /// only appended).
    segs: Vec<CandSeg>,
    /// Full segments before this index have already been submitted to disk
    /// (`spill` starts scanning for `CandSeg::Mem` here).
    first_mem: usize,
    /// Indices in `segs` currently holding `CandSeg::Pending`.
    pending: Vec<usize>,
    cur: Vec<u8>,
    seg_bytes: usize,
    /// The store of the segments spilled (created with the first one).
    store: Option<Arc<BlockStore>>,
    /// The state `codec.encode` writes before it is encoded.
    scratch: Vec<u64>,
    /// The last state pushed (the record the next one is relative to).
    enc: XorPrev,
    /// The last state decoded; the segment being decoded (`rd`, the
    /// `next` one in `segs`) and where in it the next record starts; the
    /// read ahead of a spilled segment.
    dec: XorPrev,
    rd: Vec<u8>,
    next: usize,
    pos: usize,
    ahead: Option<(usize, Arc<Prefetch>)>,
    /// How many records were pushed, and how many of them have been
    /// decoded (in order).
    pushed: usize,
    decoded: usize,
}

impl<S> Words<'_, S> {
    /// Make the next segment the one decoded (`rd`), reading it back if it
    /// was spilled (and reading the one after it ahead).
    fn load_next(&mut self, spill: &Spill) -> Result<(), IoError> {
        let k = self.next;
        self.next += 1;
        self.pos = 0;
        if k >= self.segs.len() {
            // (The last records: the segment appended to.)
            self.rd = std::mem::take(&mut self.cur);
            return Ok(());
        }
        let seg = std::mem::replace(&mut self.segs[k], CandSeg::Mem(Vec::new()));
        let bytes = match seg {
            CandSeg::Mem(v) => v,
            CandSeg::Pending(p) => {
                self.pending.retain(|&idx| idx != k);
                match p.settle::<Vec<u8>>() {
                    Ok(r) => self.read_back(k, r)?,
                    // (The write failed, recorded in the spill directory: the
                    // data came back.)
                    Err((v, _)) => v,
                }
            }
            CandSeg::Disk(r) => self.read_back(k, r)?,
        };
        if let (Some(CandSeg::Disk(r)), Some(store)) = (self.segs.get(k + 1), &self.store) {
            self.ahead = Some((k + 1, spill.prefetch(store, r)));
        }
        self.rd = bytes;
        Ok(())
    }

    /// Settle completed async writes in `pending`. A finished write frees its
    /// buffer into `CandSeg::Disk`; a failed write returns the buffer to
    /// `CandSeg::Mem`, rewinds `first_mem`, and surfaces the first error.
    fn poll_pending(&mut self) -> Result<(), IoError> {
        let mut err = None;
        let mut i = 0;
        while i < self.pending.len() {
            let k = self.pending[i];
            let settled = match &self.segs[k] {
                CandSeg::Pending(p) => p.try_settle::<Vec<u8>>(),
                CandSeg::Mem(_) | CandSeg::Disk(_) => {
                    unreachable!("pending index {k} does not hold CandSeg::Pending");
                }
            };
            match settled {
                Some(Ok(r)) => self.segs[k] = CandSeg::Disk(r),
                Some(Err((v, e))) => {
                    self.segs[k] = CandSeg::Mem(v);
                    self.first_mem = self.first_mem.min(k);
                    err.get_or_insert(e);
                }
                None => {
                    i += 1;
                    continue;
                }
            }
            self.pending.swap_remove(i);
        }
        err.map_or(Ok(()), Err)
    }

    /// The bytes of spilled segment `k` (at `r`), deleted from the disk
    /// (an IO error is recorded in the spill directory by the store).
    fn read_back(&mut self, k: usize, r: BlockRef) -> Result<Vec<u8>, IoError> {
        let store = self.store.as_ref().expect("a store of the spilled candidates");
        let bytes = match self.ahead.take() {
            Some((at, p)) if at == k => p.wait(),
            Some((_, p)) => {
                // Drain any prior prefetch before deleting a block from `store`.
                let _ = p.wait();
                store.read(&r)
            }
            None => store.read(&r),
        };
        store.delete(r);
        bytes
    }
}

impl<'m, S> CandStore<'m, S> {
    /// The store of a worker, with `codec` if the model's states are words,
    /// in segments of `seg_bytes`.
    pub(super) fn new(codec: Option<&'m dyn StateCodec<S>>, seg_bytes: usize) -> CandStore<'m, S> {
        match codec {
            Some(codec) => CandStore::Words(Box::new(Words {
                codec,
                segs: Vec::new(),
                first_mem: 0,
                pending: Vec::new(),
                cur: Vec::new(),
                seg_bytes: seg_bytes.max(1),
                store: None,
                scratch: vec![0; codec.words()],
                enc: XorPrev::new(codec.words()),
                dec: XorPrev::new(codec.words()),
                rd: Vec::new(),
                next: 0,
                pos: 0,
                ahead: None,
                pushed: 0,
                decoded: 0,
            })),
            None => CandStore::Objects(Vec::new()),
        }
    }

    /// Buffer the state of `s` (`fp` its fingerprint) and `meta`: where it
    /// is (stored in `CandBuf::ats`). The state is encoded, not kept: a
    /// record is the action and depth (varints) and the XOR record of the
    /// state, whose log reference is the parent's.
    ///
    /// With `spill` (memory pressure: `Order::spill`), a segment goes to the
    /// disk as soon as it rolls over, and the writes finished settle to their
    /// block references, so a worker keeps at most the segment it appends to
    /// in memory instead of every full segment until its next tick.
    pub(super) fn push(&mut self, s: S, fp: u64, meta: Meta, spill: Option<&Spill>) -> Result<u32, IoError> {
        let (at, rolled) = match self {
            CandStore::Words(w) => {
                w.codec.encode(&s, &mut w.scratch);
                // (A segment holds whole records, within its capacity.)
                let most = codec::xor_max_size(w.scratch.len()) + 2 * 10;
                let full = w.cur.len() + most > w.cur.capacity();
                let rolled = full && !w.cur.is_empty();
                if full {
                    if rolled {
                        let seg = std::mem::take(&mut w.cur);
                        w.segs.push(CandSeg::Mem(seg));
                    }
                    w.cur.reserve_exact(w.seg_bytes.max(most));
                }
                put_uvar(&mut w.cur, meta.action as u64);
                put_uvar(&mut w.cur, meta.depth as u64);
                codec::put_xor(&mut w.cur, &mut w.enc, meta.parent, fp, &w.scratch);
                let at = w.pushed;
                w.pushed += 1;
                (at as u32, rolled)
            }
            CandStore::Objects(v) => {
                v.push(Some((s, meta)));
                ((v.len() - 1) as u32, false)
            }
        };
        if let (true, Some(spill)) = (rolled, spill) {
            self.spill(spill)?;
        }
        Ok(at)
    }

    /// The state at `at` (from `CandBuf::ats`), which must not be before the
    /// last one passed: the records before it are decoded (the states of a
    /// level are stored encoded, see the type). An IO error reading a spilled
    /// segment back stops the search.
    pub(super) fn get(&mut self, at: u32, fp: u64, spill: &Spill) -> Result<(S, Meta), IoError> {
        match self {
            CandStore::Words(w) => {
                debug_assert!(at as usize >= w.decoded && (at as usize) < w.pushed, "candidates decoded in order");
                let (mut action, mut depth) = (0, 0);
                while w.decoded <= at as usize {
                    while w.pos >= w.rd.len() {
                        w.load_next(spill)?;
                    }
                    action = get_uvar_trusted(&w.rd, &mut w.pos) as u32;
                    depth = get_uvar_trusted(&w.rd, &mut w.pos) as u32;
                    codec::get_xor(&w.rd, &mut w.pos, &mut w.dec);
                    w.decoded += 1;
                }
                let meta = Meta { parent: w.dec.log, depth, action };
                // SAFETY: the records were written only by this codec's
                // encode in push, kept in memory or read back from disk with
                // their checksums verified; the XOR codec preserves the words.
                Ok((unsafe { w.codec.decode_trusted(&w.dec.words, depth, fp) }, meta))
            }
            CandStore::Objects(v) => Ok(v[at as usize].take().expect("the state of a candidate")),
        }
    }

    /// Hand any unsubmitted full segments in memory to the disk and settle
    /// completed writes (memory pressure: `Order::spill`).
    ///
    /// Incremental across calls (shared by segment rollover in `push` and
    /// periodic `tick` calls): starts at `first_mem` so already-submitted
    /// segments are never rescanned, and polls only `pending` indices.
    pub(super) fn spill(&mut self, spill: &Spill) -> Result<(), IoError> {
        let CandStore::Words(w) = self else { return Ok(()) };
        let n = w.segs.len();
        for k in w.first_mem..n {
            if let CandSeg::Mem(v) = &mut w.segs[k] {
                if v.is_empty() {
                    continue;
                }
                let store = match &w.store {
                    Some(s) => s,
                    None => match spill.store("cands") {
                        Ok(s) => w.store.insert(s),
                        Err(e) => {
                            w.first_mem = k;
                            return Err(e);
                        }
                    },
                };
                let p = spill.write_async(store, Box::new(std::mem::take(v)));
                w.segs[k] = CandSeg::Pending(p);
                w.pending.push(k);
            }
        }
        w.first_mem = n;
        w.poll_pending()
    }

    /// Forget the states of the level resolved (the buffers are reused;
    /// spilled segments are deleted).
    pub(super) fn clear(&mut self) {
        match self {
            CandStore::Words(w) => {
                // Wait for any in-flight prefetch before deleting its block
                // (otherwise `BlockStore::delete` can punch or truncate the
                // spill file while the reader thread is still reading it).
                if let Some((_, p)) = w.ahead.take() {
                    let _ = p.wait();
                }
                w.first_mem = 0;
                w.pending.clear();
                for seg in w.segs.drain(..) {
                    let r = match seg {
                        CandSeg::Mem(_) => continue,
                        CandSeg::Pending(p) => match p.settle::<Vec<u8>>() {
                            Ok(r) => r,
                            Err(_) => continue,
                        },
                        CandSeg::Disk(r) => r,
                    };
                    w.store.as_ref().expect("a store of the spilled candidates").delete(r);
                }
                // (The buffer appended to stays: the segment last decoded, or
                // the one appended to if none was full.)
                if w.cur.capacity() == 0 {
                    w.cur = std::mem::take(&mut w.rd);
                }
                w.cur.clear();
                w.rd = Vec::new();
                w.enc.reset();
                w.dec.reset();
                w.pushed = 0;
                w.decoded = 0;
                w.next = 0;
                w.pos = 0;
            }
            CandStore::Objects(v) => v.clear(),
        }
    }

    pub(super) fn shrink(&mut self) {
        match self {
            CandStore::Words(w) => {
                w.segs.shrink_to_fit();
                w.pending.shrink_to_fit();
                w.cur.shrink_to_fit();
                w.rd.shrink_to_fit();
            }
            CandStore::Objects(v) => v.shrink_to_fit(),
        }
    }

    #[cfg(test)]
    pub(super) fn cur_capacity(&self) -> usize {
        match self {
            CandStore::Words(w) => w.cur.capacity() + w.rd.capacity(),
            CandStore::Objects(v) => v.capacity(),
        }
    }

    /// Non-destructively visit every unconsumed candidate state in this store
    /// for safepoint GC root scanning (safe both before and during `resolve`).
    pub(in crate::explore) fn visit_states(&mut self, visit: &mut dyn FnMut(crate::queue::StateRef<'_, S>)) -> Result<(), IoError> {
        match self {
            CandStore::Objects(v) => {
                for (s, _) in v.iter().flatten() {
                    visit(crate::queue::StateRef::Obj(s));
                }
                Ok(())
            }
            CandStore::Words(w) => {
                let mut rem = w.pushed.saturating_sub(w.decoded);
                if rem == 0 {
                    return Ok(());
                }
                let mut dec = w.dec.clone();
                let mut scan_buf = |buf: &[u8], start: usize, rem: &mut usize, dec: &mut XorPrev| {
                    let mut pos = start;
                    while *rem > 0 && pos < buf.len() {
                        let _action = get_uvar_trusted(buf, &mut pos);
                        let _depth = get_uvar_trusted(buf, &mut pos);
                        let _fp = codec::get_xor(buf, &mut pos, dec);
                        visit(crate::queue::StateRef::Words(&dec.words));
                        *rem -= 1;
                    }
                };
                if w.pos < w.rd.len() {
                    scan_buf(&w.rd, w.pos, &mut rem, &mut dec);
                }
                for (k, seg) in w.segs.iter_mut().enumerate().skip(w.next) {
                    if rem == 0 {
                        break;
                    }
                    match seg {
                        CandSeg::Mem(v) => scan_buf(v, 0, &mut rem, &mut dec),
                        CandSeg::Pending(p) => {
                            w.pending.retain(|&idx| idx != k);
                            match p.settle::<Vec<u8>>() {
                                Ok(r) => {
                                    let store = w.store.as_ref().expect("a store of the spilled candidates");
                                    *seg = CandSeg::Disk(r);
                                    let CandSeg::Disk(r) = seg else { unreachable!() };
                                    let bytes = store.read(r)?;
                                    scan_buf(&bytes, 0, &mut rem, &mut dec);
                                }
                                Err((v, _)) => {
                                    scan_buf(&v, 0, &mut rem, &mut dec);
                                    *seg = CandSeg::Mem(v);
                                    w.first_mem = w.first_mem.min(k);
                                }
                            }
                        }
                        CandSeg::Disk(r) => {
                            let store = w.store.as_ref().expect("a store of the spilled candidates");
                            let bytes = store.read(r)?;
                            scan_buf(&bytes, 0, &mut rem, &mut dec);
                        }
                    }
                }
                if rem > 0 && !w.cur.is_empty() {
                    scan_buf(&w.cur, 0, &mut rem, &mut dec);
                }
                debug_assert_eq!(rem, 0, "CandStore::visit_states missed {rem} candidates");
                Ok(())
            }
        }
    }
}

#[cfg(test)]
pub(super) struct Words3;

#[cfg(test)]
impl StateCodec<Vec<u64>> for Words3 {
    fn words(&self) -> usize {
        3
    }
    fn encode(&self, s: &Vec<u64>, out: &mut [u64]) -> u64 {
        out.copy_from_slice(s);
        0
    }
    fn decode(&self, w: &[u64], _depth: u32, _fp: u64) -> Vec<u64> {
        w.to_vec()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The states come back as pushed, skipping some, and again after
    /// `clear`: in memory, and with segments of a few records written to
    /// disk while being pushed (and read back ahead).
    #[test]
    fn encoded_candidates_roundtrip() {
        let codec = Words3;
        // (Parents that go up and down, actions and depths of any size.)
        let meta =
            |x: u64| Meta { parent: x.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (x % 40), depth: (x % 1000) as u32, action: (x * 7) as u32 };
        let scratch = tlx_testkit::TempDir::new("cands");
        let dir = scratch.child_path("spill");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(dir.clone()), ..Default::default() });
        for spilling in [false, true] {
            let mut store = CandStore::new(Some(&codec as &dyn StateCodec<Vec<u64>>), 64);
            for _ in 0..2 {
                let states: Vec<Vec<u64>> = (0..50u64).map(|i| vec![i / 7, i * i, if i % 3 == 0 { 0 } else { u64::MAX - i }]).collect();
                let at: Vec<u32> = states
                    .iter()
                    .map(|s| {
                        let at = store.push(s.clone(), 0, meta(s[1]), None).expect("in-memory push");
                        if spilling {
                            store.spill(&spill).unwrap();
                        }
                        at
                    })
                    .collect();
                assert_eq!(at, (0..50).collect::<Vec<u32>>());
                if spilling {
                    let CandStore::Words(w) = &store else { unreachable!() };
                    assert!(w.segs.len() > 5, "segments of a few records");
                    // (Some written, some still pending or in memory.)
                    store.spill(&spill).unwrap();
                }
                for i in (0..50).step_by(3).chain([49]) {
                    assert_eq!(store.get(i as u32, 0, &spill).unwrap(), (states[i].clone(), meta(states[i][1])));
                }
                store.clear();
            }
            assert_eq!(spill.counters().used, 0, "spilled segments deleted");
        }
        assert!(spill.counters().written > 0);
    }

    /// Under memory pressure (`push`'s `spill`), a full segment goes to the
    /// disk as soon as it rolls over: a worker holds only the segment it
    /// appends to in memory, and the records decode back in the order they
    /// were pushed (through the pending writes and from the disk) with the
    /// same metadata.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn eager_spill_rolls_full_segments_to_disk_as_they_fill() {
        let codec = Words3;
        let scratch = tlx_testkit::TempDir::new("cands-rollover");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(scratch.child_path("spill")), ..Default::default() });
        let meta = |x: u64| Meta { parent: x / 5, depth: 2, action: (x % 3) as u32 };
        let states: Vec<Vec<u64>> = (0..300u64).map(|i| vec![i, i * 3, i ^ (i >> 3)]).collect();
        // (One record per segment, and several.)
        for (spilling, seg_bytes) in [(false, 64usize), (true, 64), (true, 1)] {
            let mut store = CandStore::new(Some(&codec as &dyn StateCodec<Vec<u64>>), seg_bytes);
            for (i, s) in states.iter().enumerate() {
                let spill = spilling.then_some(&spill);
                store.push(s.clone(), 0, meta(i as u64), spill).expect("push");
                if spilling {
                    let CandStore::Words(w) = &store else { unreachable!() };
                    assert!(
                        w.segs.iter().all(|seg| !matches!(seg, CandSeg::Mem(_))),
                        "seg_bytes={seg_bytes}: a full segment stayed in memory at record {i}"
                    );
                }
            }
            {
                let CandStore::Words(w) = &store else { unreachable!() };
                if spilling {
                    assert!(w.segs.len() > 5, "seg_bytes={seg_bytes}: several full segments");
                } else {
                    assert!(w.segs.iter().any(|seg| matches!(seg, CandSeg::Mem(_))), "unpressured: full segments stay in memory");
                }
            }
            // (The finished writes settle to their block references; the last
            // ones may still be in flight.)
            store.spill(&spill).expect("settle");
            {
                let CandStore::Words(w) = &store else { unreachable!() };
                assert!(w.segs.iter().all(|seg| !matches!(seg, CandSeg::Mem(_))), "seg_bytes={seg_bytes}: a settled segment came back");
            }
            spill.wait_for_writes();
            store.spill(&spill).expect("settle");
            {
                let CandStore::Words(w) = &store else { unreachable!() };
                assert!(w.segs.iter().all(|seg| matches!(seg, CandSeg::Disk(_))), "seg_bytes={seg_bytes}: segments on disk");
                assert_eq!(w.first_mem, w.segs.len());
                assert!(w.pending.is_empty());
            }
            for (i, s) in states.iter().enumerate() {
                assert_eq!(store.get(i as u32, 0, &spill).expect("decode"), (s.clone(), meta(i as u64)), "seg_bytes={seg_bytes}");
            }
            store.clear();
            {
                let CandStore::Words(w) = &store else { unreachable!() };
                assert_eq!(w.first_mem, 0);
                assert!(w.pending.is_empty());
            }
        }
        assert!(spill.counters().written > 0);
        assert_eq!(spill.counters().used, 0, "spilled segments deleted");
    }

    /// Incremental spill cursor (`first_mem`) and `pending` tracking:
    /// segments accumulated before pressure starts are submitted once when
    /// spilling begins, settled `Disk` segments drop out of `pending`,
    /// `visit_states` preserves the cursor/pending invariants, and an async
    /// write failure rewinds `first_mem` cleanly without losing candidates.
    #[cfg_attr(miri, ignore)]
    #[test]
    fn incremental_spill_tracks_cursor_pending_gc_and_write_failure() {
        let codec = Words3;
        let scratch = tlx_testkit::TempDir::new("cands-incremental");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(scratch.child_path("spill")), ..Default::default() });
        let meta = |x: u64| Meta { parent: x / 3, depth: 1, action: (x % 4) as u32 };
        let states: Vec<Vec<u64>> = (0..60u64).map(|i| vec![i, i * 5, i ^ 0x55]).collect();

        // 1. Accumulate segments before pressure starts (`spill = None`).
        let mut store = CandStore::new(Some(&codec as &dyn StateCodec<Vec<u64>>), 1);
        for (i, s) in states[..20].iter().enumerate() {
            store.push(s.clone(), 0, meta(i as u64), None).expect("unpressured push");
        }
        {
            let CandStore::Words(w) = &store else { unreachable!() };
            assert_eq!(w.first_mem, 0);
            assert!(w.pending.is_empty());
            assert_eq!(w.segs.len(), 19);
        }

        // 2. Pressure begins mid-level: one rollover submits all prior Mem
        // segments plus the newly rolled one, advancing `first_mem`.
        store.push(states[20].clone(), 0, meta(20), Some(&spill)).expect("pressure onset push");
        {
            let CandStore::Words(w) = &store else { unreachable!() };
            assert_eq!(w.segs.len(), 20);
            assert_eq!(w.first_mem, 20);
            assert!(w.segs.iter().all(|seg| !matches!(seg, CandSeg::Mem(_))));
        }

        // 3. Settling drains `pending` so earlier Disk segments are never polled again.
        spill.wait_for_writes();
        store.spill(&spill).expect("settle first batch");
        {
            let CandStore::Words(w) = &store else { unreachable!() };
            assert!(w.pending.is_empty());
            assert!(w.segs.iter().all(|seg| matches!(seg, CandSeg::Disk(_))));
        }

        // 4. Further rollovers add only new pending entries, and GC root
        // scanning (`visit_states`) keeps `pending` in sync with `segs`.
        for (i, s) in states[21..40].iter().enumerate() {
            store.push(s.clone(), 0, meta((21 + i) as u64), Some(&spill)).expect("pressured push");
        }
        let mut visited = Vec::new();
        store
            .visit_states(&mut |sr| match sr {
                crate::queue::StateRef::Words(words) => visited.push(words.to_vec()),
                crate::queue::StateRef::Obj(_) => unreachable!(),
            })
            .expect("visit_states");
        assert_eq!(visited, states[..40]);
        {
            let CandStore::Words(w) = &store else { unreachable!() };
            assert!(w.pending.is_empty(), "visit_states settled every pending segment");
            assert!(w.segs.iter().all(|seg| matches!(seg, CandSeg::Disk(_))));
        }

        // Subsequent rollovers and decode work cleanly after visit_states.
        for (i, s) in states[40..].iter().enumerate() {
            store.push(s.clone(), 0, meta((40 + i) as u64), Some(&spill)).expect("post-gc push");
        }
        for (i, s) in states.iter().enumerate() {
            assert_eq!(store.get(i as u32, 0, &spill).expect("decode"), (s.clone(), meta(i as u64)));
        }
        store.clear();
        assert_eq!(spill.counters().used, 0);

        // 5. Async write failure returns the segment to Mem, rewinds
        // `first_mem`, drops it from `pending`, and preserves every record.
        let failing =
            Spill::new(crate::io::SpillConfig { dir: Some(scratch.child_path("fail")), fail_after: Some(1), ..Default::default() });
        let mut store = CandStore::new(Some(&codec as &dyn StateCodec<Vec<u64>>), 1);
        let mut saw_err = false;
        for (i, s) in states[..15].iter().enumerate() {
            if store.push(s.clone(), 0, meta(i as u64), Some(&failing)).is_err() {
                saw_err = true;
            }
        }
        failing.wait_for_writes();
        {
            let CandStore::Words(w) = &mut store else { unreachable!() };
            if w.poll_pending().is_err() {
                saw_err = true;
            }
        }
        assert!(saw_err, "fail_after must trigger an async write failure");
        {
            let CandStore::Words(w) = &store else { unreachable!() };
            assert!(w.pending.is_empty());
            let first_failed = w.segs.iter().position(|seg| matches!(seg, CandSeg::Mem(_))).expect("failed segment restored to Mem");
            assert!(w.first_mem <= first_failed, "first_mem ({}) must rewind to <= {first_failed}", w.first_mem);
        }
        for (i, s) in states[..15].iter().enumerate() {
            assert_eq!(store.get(i as u32, 0, &failing).expect("decode after write failure"), (s.clone(), meta(i as u64)));
        }
        store.clear();
    }

    /// Clearing a store that has already prefetched the next spilled segment
    /// must wait for that prefetch to complete before deleting blocks (which
    /// can truncate the spill file while the reader thread is still reading).
    #[cfg_attr(miri, ignore)]
    #[test]
    fn clear_waits_for_in_flight_prefetch_before_deleting_segments() {
        let codec = Words3;
        let scratch = tlx_testkit::TempDir::new("cands-clear-prefetch");
        let spill = Spill::new(crate::io::SpillConfig { dir: Some(scratch.child_path("spill")), ..Default::default() });
        let meta = |x: u64| Meta { parent: x, depth: 1, action: 0 };
        let mut store = CandStore::new(Some(&codec as &dyn StateCodec<Vec<u64>>), 1);
        for round in 0..40u64 {
            for i in 0..8u64 {
                store.push(vec![round, i, i ^ round], 0, meta(i), Some(&spill)).expect("push");
            }
            spill.wait_for_writes();
            store.spill(&spill).expect("settle");
            // Decoding record 0 loads segment 0 and prefetches segment 1 (`CandSeg::Disk`).
            let (s, _) = store.get(0, 0, &spill).expect("decode record 0");
            assert_eq!(s, vec![round, 0, round]);
            // Clearing immediately without decoding segment 1 must not race
            // `BlockStore::delete` / truncation against the queued prefetch.
            store.clear();
        }
        spill.wait_for_reads();
        assert!(spill.error().is_none(), "abandoned prefetch raced with clear/delete: {:?}", spill.error());
        assert_eq!(spill.counters().used, 0);
    }
}

//! Deterministic binary serialization and checked restoration of a `Store`'s
//! live node table (`model-store`, docs/value-store.md §7).
//!
//! Inherits `#![forbid(unsafe_code)]` from the parent `store` module.
//!
//! Format (`tlx_value::ser` varints inside a framed `model-store` file):
//! - `uvar` format version (`STORE_VERSION = 2`)
//! - `uvar` monotonic `next` index watermark (`<= MAX_NODES`)
//! - `uvar` live node count `live_count` (`<= next`)
//! - `live_count` live nodes in strictly ascending index order; each entry starts
//!   with `uvar` index `delta` (first entry: `idx = delta`; subsequent entries:
//!   `idx = prev + 1 + delta`), followed by a 1-byte body kind tag + payload:
//!   - `1` (`Body::Int`): `ivar` integer (must be outside the immediate range)
//!   - `2` (`Body::Set`): `uvar` len, `len` child handles (strictly TLC-sorted)
//!   - `3` (`Body::Interval`): `ivar` lo, `ivar` hi
//!   - `4` (`Body::Tuple`): `uvar` len, `len` child handles
//!   - `5` (`Body::Record`): `uvar` len (`>= 1`), `len` × (`uvar` `Sym` id, child handle) in strict `Sym` order
//!   - `6` (`Body::Fcn(_, Enumerated)`): `uvar` len, `len` key handles (strictly TLC-sorted), `len` value handles
//!   - `7` (`Body::Fcn(_, Interval)`): `uvar` len, `len` key handles (contiguous immediate ints), `len` value handles
//!
//! Preserving each surviving node's original monotonic index across sparse
//! post-GC checkpoints ensures hard-linked incremental `archive-*` files keep
//! valid handles without rewriting them.
//!
//! Each child handle is one `uvar`:
//! - `TAG_STR`, `TAG_MODEL_VALUE`, `TAG_BOOL`: the raw scalar handle word
//! - `TAG_INT`: `(zigzag(i) << TAG_BITS) | TAG_INT`
//! - `TAG_NODE`: `(index << TAG_BITS) | TAG_NODE` (0-based index, strictly `< idx`
//!   and referring to an already-restored live node)
//!
//! Restoring always allocates a fresh process-unique `Store` via `Store::new`
//! (`NEXT_UID`), never reusing an on-disk store id, checks each node's byte
//! charge against the remaining budget before allocating its body, and
//! publishes each validated body through `StorePin::intern_at` while rejecting
//! invalid tags, unpublished `Sym` ids, forward/cyclic/swept-hole/out-of-range
//! node references, malformed or duplicate bodies, and budget overflow.

use std::cmp::Ordering;
use std::sync::atomic::Ordering as AtomicOrdering;
use std::sync::Arc;

use tlx_base::bytes::{unzigzag, zigzag};
use tlx_value::ser::{Reader, Writer};
use tlx_value::{FcnDom, Sym};

use super::order::cmp_tlc_pin;
use super::pages::{DIR_BITS, MAX_NODES, PAGE_BITS, RESTORE_PROVISIONAL_SLOT};
use super::{
    as_bool, as_int, bool_handle, compute_soft_limit, immediate_value, int_handle, tag, Body, Store, StoreError, StorePin, INDEX_SHIFT,
    STORE_BITS, TAG_BITS, TAG_BOOL, TAG_INT, TAG_MASK, TAG_MODEL_VALUE, TAG_NODE, TAG_STR,
};

/// Binary format version of `model-store` (sparse ascending live nodes).
const STORE_VERSION: u64 = 2;

const STORE_MASK: u64 = (1 << STORE_BITS) - 1;

const B_INT: u8 = 1;
const B_SET: u8 = 2;
const B_INTERVAL: u8 = 3;
const B_TUPLE: u8 = 4;
const B_RECORD: u8 = 5;
const B_FCN_ENUM: u8 = 6;
const B_FCN_INTERVAL: u8 = 7;

impl Store {
    /// Convert a live handle of this store into its store-id-neutral
    /// checkpoint word (`store_id = 0` for `TAG_NODE`; immediates unchanged).
    pub fn checkpoint_handle(&self, h: u64) -> u64 {
        if tag(h) != TAG_NODE {
            return h;
        }
        assert_eq!((h >> TAG_BITS) & STORE_MASK, self.id, "value store {}: foreign handle {h:#x}", self.uid);
        h & !(STORE_MASK << TAG_BITS)
    }

    /// Convert a store-id-neutral checkpoint word into a live handle of this
    /// store (`store_id = 0 -> self.id` for `TAG_NODE`; immediates unchanged),
    /// rejecting non-zero checkpoint store ids, out-of-range or swept node
    /// indices, invalid scalar tags/payloads, and unpublished `Sym` ids.
    pub fn recover_handle(&self, h: u64) -> Result<u64, String> {
        if tag(h) == TAG_NODE {
            if ((h >> TAG_BITS) & STORE_MASK) != 0 {
                return Err(format!("corrupt value store handle {h:#x}: non-zero checkpoint store id"));
            }
            let rewritten = h | (self.id << TAG_BITS);
            if !self.has_node(rewritten) {
                return Err(format!("corrupt value store handle {h:#x}: node out of range"));
            }
            return Ok(rewritten);
        }
        if immediate_value(h).is_none() {
            return Err(format!("corrupt value store handle {h:#x}: invalid immediate handle"));
        }
        Ok(h)
    }

    fn write_child(&self, w: &mut Writer, h: u64) -> Result<(), String> {
        match tag(h) {
            TAG_NODE => {
                if ((h >> TAG_BITS) & STORE_MASK) != self.id {
                    return Err(format!("value store {}: foreign child handle {h:#x}", self.uid));
                }
                let Some(idx) = (h >> INDEX_SHIFT).checked_sub(1) else {
                    return Err(format!("value store {}: zero node index in handle {h:#x}", self.uid));
                };
                w.uvar((idx << TAG_BITS) | TAG_NODE);
            }
            TAG_INT => {
                let i = as_int(h).expect("immediate integer handle");
                w.uvar((zigzag(i) << TAG_BITS) | TAG_INT);
            }
            TAG_BOOL | TAG_STR | TAG_MODEL_VALUE => w.uvar(h),
            t => return Err(format!("value store {}: invalid handle tag {t} in {h:#x}", self.uid)),
        }
        Ok(())
    }

    /// Serialize every live node of this store deterministically in ascending
    /// index order. Must be called at a safepoint (no concurrent interning).
    pub(crate) fn write_snapshot(&self, w: &mut Writer) -> Result<(), String> {
        if self.is_full() {
            return Err("the value store exceeded its budget".into());
        }
        let pin = self.pin();
        let next = self.next.load(AtomicOrdering::Acquire);
        let mut live_count: u64 = 0;
        pin.pages.for_each_page(|_, page| {
            live_count += page.live_count() as u64;
        });
        w.uvar(STORE_VERSION);
        w.uvar(next);
        w.uvar(live_count);
        let mut prev_idx: Option<u64> = None;
        let mut write_err: Option<String> = None;
        pin.pages.for_each_page(|page_idx, page| {
            if write_err.is_some() {
                return;
            }
            let base_idx = page_idx << PAGE_BITS;
            page.for_each_live(|s, node| {
                if write_err.is_some() {
                    return;
                }
                let idx = base_idx | (s as u64);
                let delta = match prev_idx {
                    None => idx,
                    Some(prev) => idx - prev - 1,
                };
                prev_idx = Some(idx);
                w.uvar(delta);
                let res = match &node.body {
                    Body::Int(v) => {
                        w.u8(B_INT);
                        w.ivar(*v);
                        Ok(())
                    }
                    Body::Set(es) => {
                        w.u8(B_SET);
                        w.usize(es.len());
                        es.iter().try_for_each(|&h| self.write_child(w, h))
                    }
                    Body::Interval(lo, hi) => {
                        w.u8(B_INTERVAL);
                        w.ivar(*lo);
                        w.ivar(*hi);
                        Ok(())
                    }
                    Body::Tuple(es) => {
                        w.u8(B_TUPLE);
                        w.usize(es.len());
                        es.iter().try_for_each(|&h| self.write_child(w, h))
                    }
                    Body::Record(fs) => {
                        w.u8(B_RECORD);
                        w.usize(fs.len());
                        fs.iter().try_for_each(|&(k, h)| {
                            w.uvar(k.id() as u64);
                            self.write_child(w, h)
                        })
                    }
                    Body::Fcn(kv, dom) => {
                        w.u8(if *dom == FcnDom::Interval { B_FCN_INTERVAL } else { B_FCN_ENUM });
                        let len = kv.len() / 2;
                        w.usize(len);
                        kv.iter().try_for_each(|&h| self.write_child(w, h))
                    }
                };
                if let Err(e) = res {
                    write_err = Some(e);
                }
            });
        });
        if let Some(e) = write_err {
            return Err(e);
        }
        Ok(())
    }

    /// Restore a `Store` from bytes written by `write_snapshot`, allocating a
    /// fresh process-unique `uid` (`NEXT_UID`), preserving every live node's
    /// original index, rewriting all child node handles to the new store's id,
    /// validating every node invariant and symbol id (`Sym::try_from_id`),
    /// checking each node's size against the remaining budget before
    /// allocating its body, and publishing through `StorePin::intern_at`.
    pub(crate) fn read_snapshot(r: &mut Reader<'_>, budget: usize) -> Result<Arc<Store>, String> {
        let version = r.uvar().map_err(snapshot_decode_err)?;
        if version != STORE_VERSION {
            return Err(format!("the checkpoint's value store is of version {version}, this tlx reads version {STORE_VERSION}"));
        }
        let next = r.uvar().map_err(snapshot_decode_err)?;
        if next > MAX_NODES {
            return Err(snapshot_corrupt("node index watermark exceeds store capacity"));
        }
        let live_count = r.count(2).map_err(snapshot_decode_err)?;
        if (live_count as u64) > next {
            return Err(snapshot_corrupt("live node count exceeds index watermark"));
        }
        let store = Store::new(budget);
        let tail_page = next >> PAGE_BITS;
        let tail_dir = (tail_page >> DIR_BITS) as usize;
        {
            let mut pin = Some(store.pin());
            let mut prev_idx: Option<u64> = None;
            let mut cur_page: Option<u64> = None;

            for _ in 0..live_count {
                let delta = r.uvar().map_err(snapshot_decode_err)?;
                let idx = match prev_idx {
                    None => delta,
                    Some(prev) => {
                        prev.checked_add(1).and_then(|p| p.checked_add(delta)).ok_or_else(|| snapshot_corrupt("node index overflow"))?
                    }
                };
                if idx >= next {
                    return Err(snapshot_corrupt(&format!("node index {idx} exceeds stored watermark {next}")));
                }
                prev_idx = Some(idx);

                let page_idx = idx >> PAGE_BITS;
                if let Some(prev_page) = cur_page {
                    if prev_page != page_idx {
                        drop(pin.take());
                        compact_restored_page_budget(&store, prev_page, tail_page)?;
                        pin = Some(store.pin());
                    }
                }
                cur_page = Some(page_idx);
                let pin_ref = pin.as_ref().expect("store pin");

                let kind = r.u8().map_err(snapshot_decode_err)?;
                let body = read_snapshot_body(r, &store, pin_ref, idx, kind)?;

                let handle = match pin_ref.intern_at(idx, body) {
                    Ok(h) => h,
                    Err(StoreError::Full) => return Err(snapshot_budget_err(store.budget)),
                    Err(StoreError::InvalidHandle(h)) => return Err(snapshot_corrupt(&format!("node {idx}: invalid child handle {h:#x}"))),
                    Err(StoreError::NotFinite(e)) => return Err(snapshot_corrupt(&format!("node {idx}: {e}"))),
                };
                if handle != store.handle_of(idx) {
                    return Err(snapshot_corrupt(&format!("node {idx}: duplicate node body")));
                }
            }
            drop(pin);
            if let Some(last_page) = cur_page {
                compact_restored_page_budget(&store, last_page, tail_page)?;
            }
        }

        let dir_bytes = store.table.write().finalize_restored_dirs(tail_dir);
        let cur_total = store.held_bytes();
        let Some(held) = cur_total.checked_add(dir_bytes).filter(|&b| b <= store.budget) else {
            return Err(snapshot_budget_err(store.budget));
        };
        store.bytes.fetch_add(dir_bytes, AtomicOrdering::Relaxed);
        store.total_bytes.store(held, AtomicOrdering::Relaxed);
        store.last_gc_live_bytes.store(held, AtomicOrdering::Relaxed);
        store.next.store(next, AtomicOrdering::Release);
        store.soft_limit.store(compute_soft_limit(held, store.budget), AtomicOrdering::Relaxed);

        r.finish().map_err(snapshot_decode_err)?;
        Ok(store)
    }
}

fn snapshot_corrupt(msg: &str) -> String {
    format!("corrupt value store: {msg}")
}

fn snapshot_decode_err(e: tlx_value::ser::DecodeError) -> String {
    format!("corrupt value store: {e}")
}

fn snapshot_budget_err(budget: usize) -> String {
    format!("the checkpoint's value store exceeds its budget of {} MiB (-maxmem): raise -maxmem", budget >> 20)
}

fn check_snapshot_budget(store: &Store, payload_bytes: Option<usize>) -> Result<(), String> {
    let used = store.held_bytes();
    let node_size =
        payload_bytes.and_then(|p| RESTORE_PROVISIONAL_SLOT.checked_add(p)).and_then(|sz| sz.checked_add(std::mem::size_of::<u64>()));
    let total = node_size.and_then(|sz| used.checked_add(sz));
    if total.is_none_or(|t| t > store.budget) {
        return Err(snapshot_budget_err(store.budget));
    }
    Ok(())
}

fn compact_restored_page_budget(store: &Store, finished_page: u64, tail_page: u64) -> Result<(), String> {
    let delta = store.table.write().compact_restored_page(finished_page, tail_page);
    let cur_total = store.held_bytes();
    let updated_total =
        if delta >= 0 { cur_total.checked_add(delta as usize) } else { Some(cur_total.saturating_sub(delta.unsigned_abs())) };
    let Some(updated_total) = updated_total.filter(|&b| b <= store.budget) else {
        return Err(snapshot_budget_err(store.budget));
    };
    let cur_bytes = store.bytes.load(AtomicOrdering::Relaxed);
    let updated_bytes = if delta >= 0 { cur_bytes + delta as usize } else { cur_bytes.saturating_sub(delta.unsigned_abs()) };
    store.bytes.store(updated_bytes, AtomicOrdering::Relaxed);
    store.total_bytes.store(updated_total, AtomicOrdering::Relaxed);
    Ok(())
}

fn read_snapshot_body(r: &mut Reader<'_>, store: &Store, pin: &StorePin<'_>, idx: u64, kind: u8) -> Result<Body, String> {
    match kind {
        B_INT => {
            check_snapshot_budget(store, Some(0))?;
            let v = r.ivar().map_err(snapshot_decode_err)?;
            if int_handle(v).is_some() {
                return Err(snapshot_corrupt(&format!("node {idx}: immediate integer {v} stored as Body::Int")));
            }
            Ok(Body::Int(v))
        }
        B_SET => {
            let len = r.count(1).map_err(snapshot_decode_err)?;
            check_snapshot_budget(store, len.checked_mul(8))?;
            let mut es = Vec::with_capacity(len);
            for _ in 0..len {
                es.push(read_child(r, pin, idx)?);
            }
            for w in es.windows(2) {
                if cmp_tlc_pin(pin, w[0], w[1]) != Ok(Ordering::Less) {
                    return Err(snapshot_corrupt(&format!("node {idx}: set elements not in strict canonical order")));
                }
            }
            Ok(Body::Set(es.into()))
        }
        B_INTERVAL => {
            check_snapshot_budget(store, Some(0))?;
            let lo = r.ivar().map_err(snapshot_decode_err)?;
            let hi = r.ivar().map_err(snapshot_decode_err)?;
            if lo <= hi {
                let len = hi as i128 - lo as i128 + 1;
                if len > i32::MAX as i128 {
                    return Err(snapshot_corrupt(&format!("node {idx}: interval length exceeds 32-bit limit")));
                }
            }
            Ok(Body::Interval(lo, hi))
        }
        B_TUPLE => {
            let len = r.count(1).map_err(snapshot_decode_err)?;
            check_snapshot_budget(store, len.checked_mul(8))?;
            let mut es = Vec::with_capacity(len);
            for _ in 0..len {
                es.push(read_child(r, pin, idx)?);
            }
            Ok(Body::Tuple(es.into()))
        }
        B_RECORD => {
            let len = r.count(2).map_err(snapshot_decode_err)?;
            if len == 0 {
                return Err(snapshot_corrupt(&format!("node {idx}: empty record")));
            }
            check_snapshot_budget(store, len.checked_mul(std::mem::size_of::<(Sym, u64)>()))?;
            let mut fs: Vec<(Sym, u64)> = Vec::with_capacity(len);
            for _ in 0..len {
                let raw_id = r.uvar().map_err(snapshot_decode_err)?;
                let id = u32::try_from(raw_id).map_err(|_| snapshot_corrupt(&format!("node {idx}: symbol id {raw_id} out of range")))?;
                let k = Sym::try_from_id(id).ok_or_else(|| snapshot_corrupt(&format!("node {idx}: unpublished symbol id {id}")))?;
                if fs.last().is_some_and(|(prev, _)| *prev >= k) {
                    return Err(snapshot_corrupt(&format!("node {idx}: record fields not in strict symbol order")));
                }
                let v = read_child(r, pin, idx)?;
                fs.push((k, v));
            }
            Ok(Body::Record(fs.into()))
        }
        B_FCN_ENUM | B_FCN_INTERVAL => {
            let dom = if kind == B_FCN_INTERVAL { FcnDom::Interval } else { FcnDom::Enumerated };
            let len = r.count(2).map_err(snapshot_decode_err)?;
            check_snapshot_budget(store, len.checked_mul(16))?;
            let mut kv = Vec::with_capacity(len * 2);
            for _ in 0..len * 2 {
                kv.push(read_child(r, pin, idx)?);
            }
            let keys = &kv[..len];
            if dom == FcnDom::Interval {
                if let Some(&first) = keys.first() {
                    let lo = int_of(pin, first)
                        .ok_or_else(|| snapshot_corrupt(&format!("node {idx}: interval function key is not an integer")))?;
                    for (k, &kh) in keys.iter().enumerate() {
                        let want = lo.checked_add(k as i64);
                        if want.is_none() || int_of(pin, kh) != want {
                            return Err(snapshot_corrupt(&format!("node {idx}: interval function keys are not contiguous integers")));
                        }
                    }
                }
            } else {
                for w in keys.windows(2) {
                    if cmp_tlc_pin(pin, w[0], w[1]) != Ok(Ordering::Less) {
                        return Err(snapshot_corrupt(&format!("node {idx}: function keys not in strict canonical order")));
                    }
                }
                if keys.first().is_some_and(|k| tag(*k) == TAG_STR) && !keys.iter().all(|k| tag(*k) == TAG_STR) {
                    return Err(snapshot_corrupt(&format!("node {idx}: mixed string and non-string function keys")));
                }
            }
            Ok(Body::Fcn(kv.into(), dom))
        }
        _ => Err(snapshot_corrupt(&format!("node {idx}: unknown body tag {kind}"))),
    }
}

fn int_of(pin: &StorePin<'_>, h: u64) -> Option<i64> {
    if let Some(i) = as_int(h) {
        return Some(i);
    }
    match &pin.node(h)?.body {
        Body::Int(i) => Some(*i),
        _ => None,
    }
}

fn read_child(r: &mut Reader<'_>, pin: &StorePin<'_>, current_node: u64) -> Result<u64, String> {
    let raw = r.uvar().map_err(|e| format!("corrupt value store: {e}"))?;
    match raw & TAG_MASK {
        TAG_NODE => {
            let idx = raw >> TAG_BITS;
            if idx >= current_node {
                return Err(format!("corrupt value store: node {current_node} references out-of-range/forward node {idx}"));
            }
            let handle = pin.store.handle_of(idx);
            if pin.node(handle).is_none() {
                return Err(format!("corrupt value store: node {current_node} references absent node {idx}"));
            }
            Ok(handle)
        }
        TAG_INT => {
            let i = unzigzag(raw >> TAG_BITS);
            int_handle(i).ok_or_else(|| format!("corrupt value store: immediate integer {i} out of range"))
        }
        TAG_BOOL => as_bool(raw).map(bool_handle).ok_or_else(|| format!("corrupt value store: invalid boolean handle {raw:#x}")),
        TAG_STR | TAG_MODEL_VALUE => {
            let raw_id = raw >> TAG_BITS;
            let id = u32::try_from(raw_id).map_err(|_| format!("corrupt value store: symbol id {raw_id} out of range"))?;
            Sym::try_from_id(id).ok_or_else(|| format!("corrupt value store: unpublished symbol id {id}"))?;
            Ok(raw)
        }
        t => Err(format!("corrupt value store: unknown child handle tag {t}")),
    }
}

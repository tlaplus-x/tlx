//! The run-owned value store of the compiled tier's `Ref` slots
//! (docs/value-store.md §1): behind `TLX_VALUE_STORE`, the slots whose
//! speculated shape has a `Dyn` part (the driver's `enc::driver` turns the
//! store off when `TLX_ESCAPE` replaces its layout).
//!
//! A *handle* (`u64`, the word of a `Ref` slot) is either an immediate
//! scalar (strings and model values by `Sym` id, Booleans, integers of at
//! most 61 bits: the same encodings as `dynval`) or a reference to an
//! immutable node of one `Store`. A node keeps the exact representation of
//! a finite value: its kind and, for functions, how TLC built it (tuple,
//! record, function over an enumerated domain or over an interval; the
//! *witness*, `tlx_value::plan::Witness`), with its children as handles.
//! Thawing a node gives back exactly the value that was frozen.
//!
//! Two identities:
//! - interning is by the exact representation (kind, witness and child
//!   handles): equal handles mean the same representation; equal values
//!   with different witnesses (`<<1, 2>>` and `[i \in {1, 2} |-> i]`) get
//!   different handles;
//! - every node caches a 64-bit *semantic digest* computed from its
//!   children's digests, the same for all values TLC considers equal (the
//!   tuple / record / function aliases of `tlx_value::Value`'s equality),
//!   and independent of handle numbers, allocation order and threads. State
//!   fingerprints use digests instead of handles. A digest is a filter:
//!   equality is decided structurally (thaw and compare).
//!
//! Nodes are published once and never change or move while live; node indices
//! are monotonic and never reused. Readers and interners hold a shared
//! recursive read pin (`StorePin`, a `parking_lot::RwLock` read guard over
//! the two-level radix page table in `pages.rs`); interning additionally takes
//! a short lock of one of `SHARDS` index shards. At a safepoint (no active
//! pins), `Store::collect_with` (`gc.rs`) takes the exclusive table lock,
//! marks all nodes reachable from live roots, sweeps unreachable nodes, index
//! entries, and empty pages/directories, and advances `gc_gen` so per-thread
//! caches drop stale entries without cross-thread synchronization.

#![forbid(unsafe_code)]

mod digest;
mod gc;
mod ops;
mod order;
mod pages;
mod ser;
mod symmetry;

#[cfg(test)]
mod tests;

pub use self::digest::digest_of_value;
pub(crate) use self::digest::{fcn_alias, Alias};
pub use self::gc::{GcStats, StoreGcGuard};
pub use self::ops::{witness, Absent, RefOpError};
pub use self::order::{cmp_tlc, cmp_tlc_pin, eq_tlc, eq_tlc_pin};
pub use self::symmetry::{
    cmp_tlc_permuted_pin, for_each_moved_atom_pin, handle_orbit_facts_pin, has_moved_atom_pin, is_orbit_cmp_safe_pin, AtomMap,
    ExplicitAtomMap, FactorAtomMap, HandleOrbitFacts, IdentityAtomMap,
};

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::hash::BuildHasherDefault;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use tlx_base::hash::{fmix64, IdHasher};
use tlx_base::sync::{RwLock, RwLockReadGuard};
use tlx_value::{FcnDom, Sym, Value};

use self::digest::{exact_hash, scalar_digest};
use self::pages::{Page, Pages, DIR, DIR_BITS, MAX_NODES, PAGE, PAGE_BITS, RESTORE_PROVISIONAL_SLOT};

/// The immediate scalar schema (tags, mask, payload, integer range, encode
/// and checked decode) lives in `crate::scalar`, its one owner; `store`
/// re-exports it so this store, the `dynval` interner and the C/JIT
/// backends that inline the scalar operations all derive from the same
/// constants (ARCH-07). Only the node format below is this store's own.
pub use crate::scalar::{
    as_bool, as_int, bool_handle, immediate, int_handle, is_immediate, model_value_handle, str_handle, tag, TAG_BITS, TAG_BOOL, TAG_INT,
    TAG_MASK, TAG_MODEL_VALUE, TAG_STR,
};

/// The tag of a node handle: this store's own composite format, with the
/// store id and the node index above the tag (`STORE_BITS`), separate from
/// the immediate scalar schema (and from `dynval`'s table tag).
pub(crate) const TAG_NODE: u64 = 5;
/// Bits of a node handle holding the store id (above the tag).
const STORE_BITS: u32 = 16;
const INDEX_SHIFT: u32 = TAG_BITS + STORE_BITS;

const SHARD_BITS: u32 = 6;
const SHARDS: usize = 1 << SHARD_BITS;

// `ARCH-07`: pin the node-handle tag and bit-packing boundaries at compile time.
const _: () = {
    assert!(TAG_NODE > 0 && TAG_NODE <= TAG_MASK);
    assert!(TAG_NODE != TAG_STR && TAG_NODE != TAG_MODEL_VALUE && TAG_NODE != TAG_BOOL && TAG_NODE != TAG_INT);
    assert!(STORE_BITS > 0 && INDEX_SHIFT < 64);
    // `(index + 1) << INDEX_SHIFT` must never overflow `u64` for any `index < MAX_NODES`.
    assert!(MAX_NODES < (1u64 << (64 - INDEX_SHIFT)));
};

/// Checked symbol decoding. A cached `Sym` is a publication proof: only
/// `try_from_id` populates it, and published entries live for the process.
/// The full payload is checked before indexing, so wide ids cannot alias.
fn symbol(h: u64) -> Option<Sym> {
    if !matches!(tag(h), TAG_STR | TAG_MODEL_VALUE) {
        return None;
    }
    let id = u32::try_from(h >> TAG_BITS).ok()?;
    SYMBOLS.with(|c| {
        let mut c = c.borrow_mut();
        let slot = id as usize & (c.len() - 1);
        if let Some(s) = c[slot].filter(|s| s.id() == id) {
            return Some(s);
        }
        let s = Sym::try_from_id(id)?;
        c[slot] = Some(s);
        Some(s)
    })
}

const THAW_SLOTS: usize = 1024;
const ROOT_SLOTS: usize = 2048;

/// Epoch-tracked direct-mapped per-thread cache of thawed `Value` trees.
///
/// Every populated entry belongs to `epoch == (store_uid, gc_gen)`. Whenever a
/// thread observes a different `(store_uid, gc_gen)` (after a GC sweep or when
/// switching to a new `Store`), every stale slot is dropped immediately so dead
/// `Arc` subtrees never linger across epochs (`CODE-11`, `CODE-15`).
struct ThawCache {
    epoch: (u64, u64),
    occupied: bool,
    slots: Box<[Option<(u64, Value)>]>,
}

impl ThawCache {
    fn new(len: usize) -> Self {
        Self { epoch: (0, 0), occupied: false, slots: vec![None; len].into_boxed_slice() }
    }

    fn clear(&mut self) {
        if self.occupied {
            self.slots.fill(None);
            self.occupied = false;
        }
        self.epoch = (0, 0);
    }

    fn evict_store(&mut self, store_uid: u64) {
        if self.epoch.0 == store_uid {
            self.clear();
        }
    }

    fn sync_epoch(&mut self, epoch: (u64, u64)) -> bool {
        if self.epoch == epoch {
            return false;
        }
        if self.occupied {
            self.slots.fill(None);
            self.occupied = false;
        }
        self.epoch = epoch;
        true
    }

    fn get(&mut self, epoch: (u64, u64), slot: usize, h: u64) -> (Option<Value>, bool) {
        if self.sync_epoch(epoch) {
            return (None, true);
        }
        let hit = match &self.slots[slot] {
            Some((k, v)) if *k == h => Some(v.clone()),
            _ => None,
        };
        (hit, false)
    }

    fn insert(&mut self, epoch: (u64, u64), slot: usize, h: u64, v: Value) -> bool {
        let changed = self.sync_epoch(epoch);
        self.slots[slot] = Some((h, v));
        self.occupied = true;
        changed
    }
}

thread_local! {
    static SYMBOLS: RefCell<[Option<Sym>; 1024]> = const { RefCell::new([None; 1024]) };
    /// Set on the calling thread whenever `Store::intern` returns
    /// `Err(StoreError::Full)`, so compiled/native/VIEW/symmetry callers can
    /// distinguish a recoverable store budget hit from a layout miss or
    /// evaluation error.
    static STORE_FULL_HIT: Cell<bool> = const { Cell::new(false) };
    /// Direct-mapped per-thread cache by `(store uid, gc_gen)` and handle.
    static THAWED: RefCell<ThawCache> = RefCell::new(ThawCache::new(THAW_SLOTS));
    /// Thawed slot values (`StorePin::thaw_slot`), direct-mapped like `THAWED`.
    static ROOTS: RefCell<ThawCache> = RefCell::new(ThawCache::new(ROOT_SLOTS));
}

#[inline]
fn mark_full_hit() {
    STORE_FULL_HIT.with(|f| f.set(true));
}

struct FullHitGuard(bool);

impl Drop for FullHitGuard {
    #[inline]
    fn drop(&mut self) {
        STORE_FULL_HIT.with(|f| f.set(self.0));
    }
}

/// Inspect whether this thread hit `StoreError::Full` within the active
/// `Store::with_full_hit` scope.
#[inline]
pub fn peek_full_hit() -> bool {
    STORE_FULL_HIT.with(|f| f.get())
}

/// Drop all cached thawed `Value` entries in this thread's `THAWED` and `ROOTS`
/// caches immediately (`CODE-15`).
#[cfg(test)]
pub(crate) fn clear_thaw_caches() {
    THAWED.with(|c| c.borrow_mut().clear());
    ROOTS.with(|c| c.borrow_mut().clear());
}

pub(super) fn evict_thaw_caches_for_store(store_uid: u64) {
    THAWED.with(|c| c.borrow_mut().evict_store(store_uid));
    ROOTS.with(|c| c.borrow_mut().evict_store(store_uid));
}

fn thawed_get(epoch: (u64, u64), h: u64) -> Option<Value> {
    let slot = (fmix64(h ^ epoch.0.rotate_left(17)) as usize) & (THAW_SLOTS - 1);
    let (hit, changed) = THAWED.with(|c| c.borrow_mut().get(epoch, slot, h));
    if changed {
        ROOTS.with(|r| r.borrow_mut().sync_epoch(epoch));
    }
    hit
}

fn thawed_insert(epoch: (u64, u64), h: u64, v: Value) {
    let slot = (fmix64(h ^ epoch.0.rotate_left(17)) as usize) & (THAW_SLOTS - 1);
    let changed = THAWED.with(|c| c.borrow_mut().insert(epoch, slot, h, v));
    if changed {
        ROOTS.with(|r| r.borrow_mut().sync_epoch(epoch));
    }
}

fn roots_get(epoch: (u64, u64), h: u64) -> Option<Value> {
    let slot = (fmix64(h ^ epoch.0.rotate_left(29)) as usize) & (ROOT_SLOTS - 1);
    let (hit, changed) = ROOTS.with(|c| c.borrow_mut().get(epoch, slot, h));
    if changed {
        THAWED.with(|t| t.borrow_mut().sync_epoch(epoch));
    }
    hit
}

fn roots_insert(epoch: (u64, u64), h: u64, v: Value) {
    let slot = (fmix64(h ^ epoch.0.rotate_left(29)) as usize) & (ROOT_SLOTS - 1);
    let changed = ROOTS.with(|c| c.borrow_mut().insert(epoch, slot, h, v));
    if changed {
        THAWED.with(|t| t.borrow_mut().sync_epoch(epoch));
    }
}

/// The checked scalar value of an arbitrary immediate word (`None`: a
/// node handle, an invalid tag, or an unpublished symbol). The tag and
/// payload checks are the shared schema's (`crate::scalar`); only the
/// symbol publication check (`symbol`) is this store's.
fn immediate_value(h: u64) -> Option<Value> {
    crate::scalar::scalar_value(h, symbol)
}

/// The payload of a node: a finite value's exact representation.
#[derive(Debug, PartialEq, Eq)]
pub enum Body {
    /// An integer outside the immediate range.
    Int(i64),
    /// A set: its elements in TLC's normalized order (sorted, distinct).
    Set(Box<[u64]>),
    /// `lo..hi`, kept as an interval (`Value::Interval`).
    Interval(i64, i64),
    /// A function with domain `1..n` built as a tuple (`Value::Tuple`).
    Tuple(Box<[u64]>),
    /// A record (`Value::Record`): fields sorted by `Sym` order.
    Record(Box<[(Sym, u64)]>),
    /// Any other function (`Value::Fcn`): the keys (sorted in TLC order)
    /// then the values, and how keys are looked up.
    Fcn(Box<[u64]>, FcnDom),
}

impl Body {
    pub(super) fn kind_tag(&self) -> u64 {
        match self {
            Body::Int(_) => 1,
            Body::Set(_) => 2,
            Body::Interval(..) => 3,
            Body::Tuple(_) => 4,
            Body::Record(_) => 5,
            Body::Fcn(_, FcnDom::Enumerated) => 6,
            Body::Fcn(_, FcnDom::Interval) => 7,
        }
    }

    /// Payload bytes (for the budget).
    pub(super) fn bytes(&self) -> usize {
        match self {
            Body::Int(_) | Body::Interval(..) => 0,
            Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => es.len() * 8,
            Body::Record(fs) => fs.len() * std::mem::size_of::<(Sym, u64)>(),
        }
    }
}

/// An immutable published node.
#[derive(Debug)]
pub struct Node {
    /// The semantic digest (see the module comment).
    pub digest: u64,
    pub body: Body,
    /// Whether comparing this node with itself cannot fail
    /// (`tlx_value::order::self_comparison_is_inert`), computed once at
    /// publication from its immediate children so `self_cmp_inert_pin` is O(1)
    /// on shared DAGs.
    pub(super) self_cmp_inert: bool,
    /// `DOMAIN` of a function node, computed on first use (cleared on GC; the
    /// domain node itself is interned and accounted by `intern_impl`).
    pub(super) domain: OnceLock<u64>,
    /// The elements of an interval node as handles, for iteration (cleared on
    /// GC; its heap slice bytes are charged to `Store::bytes` on population
    /// and reclaimed in `store/gc.rs`).
    pub(super) elems: OnceLock<Box<[u64]>>,
}

impl Node {
    /// The (key, value) pairs of a function node by index.
    pub fn fcn_len(&self) -> usize {
        match &self.body {
            Body::Tuple(vs) => vs.len(),
            Body::Record(fs) => fs.len(),
            Body::Fcn(kv, _) => kv.len() / 2,
            _ => 0,
        }
    }
}

/// Why a value could not be stored.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreError {
    /// A raw child word is not a published handle of this store.
    InvalidHandle(u64),
    /// The store's byte budget is exhausted.
    Full,
    /// The value is not a finite value TLC can store in a state (an
    /// infinite or non-enumerable set), with the evaluation error.
    NotFinite(String),
}

/// Indices (into the node table) of the nodes with one exact hash.
pub(super) enum Ids {
    One(u64),
    Many(Vec<u64>),
}

pub(super) type Shard = tlx_base::padded::Padded<Mutex<HashMap<u64, Ids, BuildHasherDefault<IdHasher>>>>;

/// Accounted bytes per intern-shard hash entry (`(u64, Ids)`), plus
/// `len * size_of::<u64>()` for `Ids::Many` collision vectors.
pub(super) const INDEX_BUCKET_BYTES: usize = std::mem::size_of::<(u64, Ids)>();

#[inline]
pub(super) fn bucket_index_bytes(ids: &Ids) -> usize {
    match ids {
        Ids::One(_) => INDEX_BUCKET_BYTES,
        Ids::Many(is) => INDEX_BUCKET_BYTES + is.len() * std::mem::size_of::<u64>(),
    }
}

/// Statistics of a store.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StoreStats {
    /// Currently live nodes.
    pub nodes: u64,
    /// Bytes of live nodes and their payloads.
    pub node_bytes: u64,
    /// Estimated bytes of the intern index.
    pub index_bytes: u64,
    pub budget: u64,
    /// Completed safepoint GC cycles.
    pub gc_cycles: u64,
    /// Cumulative nodes reclaimed across GC cycles.
    pub reclaimed_nodes: u64,
    /// Cumulative node bytes reclaimed across GC cycles.
    pub reclaimed_bytes: u64,
}

/// Shared recursive read guard pinning a `Store`'s page table against
/// concurrent safepoint sweeps. Holding one pin across a batch of reads or
/// native operations avoids per-operation locking.
pub struct StorePin<'a> {
    pub(crate) store: &'a Store,
    pages: RwLockReadGuard<'a, Pages>,
    gc_gen: u64,
}

/// A run-owned store of immutable value nodes (see the module comment).
pub struct Store {
    /// Unique in the process (never reused); `id` is its low 16 bits, in
    /// the handles.
    uid: u64,
    id: u64,
    table: RwLock<Pages>,
    next: AtomicU64,
    live_nodes: AtomicU64,
    shards: Box<[Shard]>,
    /// Accounted node/page/overflow-dir backing, body payloads, and cached `elems`.
    bytes: AtomicUsize,
    /// Accounted intern-shard index entries and collision vectors.
    index_bytes: AtomicUsize,
    /// Single atomic reservation counter (`bytes + index_bytes`) enforcing `budget`.
    total_bytes: AtomicUsize,
    /// Post-sweep `held_bytes()` recorded after the most recent GC (or restore).
    last_gc_live_bytes: AtomicUsize,
    budget: usize,
    /// Serializes lazy dense page and overflow directory (`d >= 1`) budget
    /// reservation & initialization (taken at most once per `PAGE` nodes).
    table_init: Mutex<()>,
    soft_limit: AtomicUsize,
    full: AtomicBool,
    gc_active: AtomicUsize,
    gc_requested: AtomicBool,
    gc_gen: AtomicU64,
    gc_cycles: AtomicU64,
    reclaimed_nodes: AtomicU64,
    reclaimed_bytes: AtomicU64,
}

static NEXT_UID: AtomicU64 = AtomicU64::new(1);

fn allocate_uid(next: &AtomicU64) -> u64 {
    // Never reuse the store-id bits: old handles can outlive their store.
    next.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| (n < 1 << STORE_BITS).then_some(n + 1)).expect("value store ids exhausted")
}

pub(super) fn compute_soft_limit(live: usize, budget: usize) -> usize {
    let half = budget / 2;
    let headroom = budget.saturating_sub(live);
    let max_soft = live.saturating_add(headroom.max(2) / 2).min(budget);
    live.saturating_mul(2).max(half).min(max_soft)
}

impl std::fmt::Debug for Store {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Store#{}", self.uid)
    }
}

impl Store {
    /// Run `f` in a fresh `STORE_FULL_HIT` scope, returning `(result, hit)`.
    /// Restores the enclosing scope's flag on return or panic unwind (`CODE-12`).
    #[inline]
    pub fn with_full_hit<R>(f: impl FnOnce() -> R) -> (R, bool) {
        let _guard = FullHitGuard(STORE_FULL_HIT.with(|f| f.replace(false)));
        let res = f();
        (res, STORE_FULL_HIT.with(|f| f.get()))
    }

    /// A new, empty store holding at most `budget` bytes of nodes.
    ///
    /// # Panics
    /// After 65535 stores have been created in this process: the handle's
    /// store-id field must never wrap and accept another store's handles.
    pub fn new(budget: usize) -> Arc<Store> {
        let uid = allocate_uid(&NEXT_UID);
        Arc::new(Store {
            uid,
            id: uid & ((1 << STORE_BITS) - 1),
            table: RwLock::new(Pages::new()),
            next: AtomicU64::new(0),
            live_nodes: AtomicU64::new(0),
            shards: (0..SHARDS).map(|_| Shard::default()).collect(),
            bytes: AtomicUsize::new(0),
            index_bytes: AtomicUsize::new(0),
            total_bytes: AtomicUsize::new(0),
            last_gc_live_bytes: AtomicUsize::new(0),
            budget,
            table_init: Mutex::new(()),
            soft_limit: AtomicUsize::new(compute_soft_limit(0, budget)),
            full: AtomicBool::new(false),
            gc_active: AtomicUsize::new(0),
            gc_requested: AtomicBool::new(false),
            gc_gen: AtomicU64::new(0),
            gc_cycles: AtomicU64::new(0),
            reclaimed_nodes: AtomicU64::new(0),
            reclaimed_bytes: AtomicU64::new(0),
        })
    }

    /// Pin the page table for reads and interning. Uses recursive read
    /// locking so nested pins on the same thread never deadlock.
    #[inline]
    pub fn pin(&self) -> StorePin<'_> {
        let pages = self.table.read_recursive();
        let gc_gen = self.gc_gen.load(Ordering::Relaxed);
        StorePin { store: self, pages, gc_gen }
    }

    /// Whether the store has crossed its soft limit (or hit its budget while
    /// GC-managed) and wants a safepoint collection.
    #[inline]
    pub fn needs_gc(&self) -> bool {
        self.gc_requested.load(Ordering::Acquire)
    }

    /// Monotonically incremented on every completed GC sweep; used to
    /// invalidate per-thread handle caches lazily.
    #[inline]
    pub fn gc_gen(&self) -> u64 {
        self.gc_gen.load(Ordering::Acquire)
    }

    /// Permanently mark this store exhausted after a GC-backed retry still
    /// could not fit the live root set within `budget`.
    pub fn mark_full(&self) {
        self.full.store(true, Ordering::Relaxed);
    }

    /// The process-unique id of this store.
    pub fn uid(&self) -> u64 {
        self.uid
    }

    /// Whether an insertion was permanently refused because the budget was
    /// exhausted.
    pub fn is_full(&self) -> bool {
        self.full.load(Ordering::Relaxed)
    }

    pub fn budget(&self) -> usize {
        self.budget
    }

    /// Total accounted bytes currently held by this store (node/page backing,
    /// payloads, cached interval elements, and intern-index entries).
    #[inline]
    pub fn held_bytes(&self) -> usize {
        self.total_bytes.load(Ordering::Relaxed)
    }

    /// Bytes added to this store since the end of its last GC sweep (or since
    /// creation/restoration if no sweep has run yet).
    #[inline]
    pub fn uncollected_growth_bytes(&self) -> usize {
        self.held_bytes().saturating_sub(self.last_gc_live_bytes.load(Ordering::Relaxed))
    }

    #[inline]
    pub(super) fn reserve_total_bytes(&self, charge: usize) -> Result<usize, ()> {
        self.total_bytes
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |cur| cur.checked_add(charge).filter(|&n| n <= self.budget))
            .map_err(|_| ())
    }

    pub fn stats(&self) -> StoreStats {
        StoreStats {
            nodes: self.live_nodes.load(Ordering::Relaxed),
            node_bytes: self.bytes.load(Ordering::Relaxed) as u64,
            index_bytes: self.index_bytes.load(Ordering::Relaxed) as u64,
            budget: self.budget as u64,
            gc_cycles: self.gc_cycles.load(Ordering::Relaxed),
            reclaimed_nodes: self.reclaimed_nodes.load(Ordering::Relaxed),
            reclaimed_bytes: self.reclaimed_bytes.load(Ordering::Relaxed),
        }
    }

    pub(crate) fn handle_of(&self, index: u64) -> u64 {
        (index + 1) << INDEX_SHIFT | self.id << TAG_BITS | TAG_NODE
    }

    /// Whether `h` names a currently published live node of this store.
    #[inline]
    pub fn has_node(&self, h: u64) -> bool {
        self.pin().node(h).is_some()
    }

    /// Whether `h` is a valid handle of this store (an immediate with a
    /// published symbol, or a live node of this store).
    #[inline]
    pub fn is_valid(&self, h: u64) -> bool {
        match tag(h) {
            TAG_NODE => self.pin().node(h).is_some(),
            _ => immediate_value(h).is_some(),
        }
    }

    /// The semantic digest of a handle.
    #[inline]
    pub fn digest(&self, h: u64) -> u64 {
        if is_immediate(h) {
            assert!(immediate_value(h).is_some(), "value store {}: invalid handle {h:#x}", self.uid);
            return scalar_digest(h);
        }
        self.pin().digest(h)
    }

    /// Store a finite value (lazy values are normalized first, as states
    /// store them).
    pub fn freeze(&self, v: &Value) -> Result<u64, StoreError> {
        if let Some(h) = immediate(v) {
            return Ok(h);
        }
        self.pin().freeze(v)
    }

    /// The value of a slot word (see `StorePin::thaw_slot`).
    pub fn thaw_slot(&self, h: u64) -> Value {
        if h == 0 {
            return Value::Bool(false);
        }
        if is_immediate(h) {
            return immediate_value(h).expect("invalid immediate handle");
        }
        let epoch = (self.uid, self.gc_gen.load(Ordering::Acquire));
        if let Some(v) = roots_get(epoch, h) {
            return v;
        }
        self.pin().thaw_slot(h)
    }

    /// The value of a handle of this store: exactly the value frozen.
    pub fn thaw(&self, h: u64) -> Value {
        if is_immediate(h) {
            return immediate_value(h).expect("invalid immediate handle");
        }
        let epoch = (self.uid, self.gc_gen.load(Ordering::Acquire));
        if let Some(v) = thawed_get(epoch, h) {
            return v;
        }
        self.pin().thaw(h)
    }

    /// The value of an arbitrary word (None: not a valid handle of this
    /// store). For words from outside the compiled code.
    pub fn try_thaw(&self, h: u64) -> Option<Value> {
        match tag(h) {
            TAG_NODE => self.pin().try_thaw(h),
            _ => immediate_value(h),
        }
    }

    /// Test-only seam (`store/tests.rs`): whether two handles denote equal
    /// values (`Value`'s equality: the aliases are equal). Digests decide
    /// unequal values; equal digests are checked structurally. Production
    /// code compares thawed values directly, so this is not exported.
    #[cfg(test)]
    pub fn same_value(&self, a: u64, b: u64) -> bool {
        let pin = self.pin();
        pin.assert_valid(a);
        pin.assert_valid(b);
        a == b || (pin.digest(a) == pin.digest(b) && pin.thaw(a) == pin.thaw(b))
    }
}

impl<'a> StorePin<'a> {
    /// The underlying store.
    #[inline]
    pub fn store(&self) -> &'a Store {
        self.store
    }

    /// The node of a handle of this store (None: an immediate, a handle of
    /// another store, or no such live node).
    #[inline]
    pub fn node(&self, h: u64) -> Option<&Node> {
        if tag(h) != TAG_NODE || (h >> TAG_BITS) & ((1 << STORE_BITS) - 1) != self.store.id {
            return None;
        }
        let i = (h >> INDEX_SHIFT).checked_sub(1)?;
        self.pages.get_index(i)
    }

    /// The node of a handle this store produced (panics otherwise: a
    /// compiler defect).
    #[inline]
    pub(crate) fn get(&self, h: u64) -> &Node {
        self.node(h).unwrap_or_else(|| panic!("value store {}: invalid handle {h:#x}", self.store.uid))
    }

    /// Whether `h` is a valid handle of this store (an immediate with a
    /// published symbol, or a live node of this store).
    #[inline]
    pub fn is_valid(&self, h: u64) -> bool {
        match tag(h) {
            TAG_NODE => self.node(h).is_some(),
            _ => immediate_value(h).is_some(),
        }
    }

    fn assert_valid(&self, h: u64) {
        assert!(self.is_valid(h), "value store {}: invalid handle {h:#x}", self.store.uid);
    }

    /// The semantic digest of a handle.
    #[inline]
    pub fn digest(&self, h: u64) -> u64 {
        self.assert_valid(h);
        if is_immediate(h) {
            return scalar_digest(h);
        }
        self.get(h).digest
    }

    /// Store a finite value (lazy values are normalized first, as states
    /// store them).
    pub fn freeze(&self, v: &Value) -> Result<u64, StoreError> {
        if let Some(h) = immediate(v) {
            return Ok(h);
        }
        let body = match v {
            Value::Int(i) => Body::Int(*i),
            Value::Set(es) => Body::Set(es.iter().map(|e| self.freeze(e)).collect::<Result<_, _>>()?),
            Value::Interval(lo, hi) => Body::Interval(*lo, *hi),
            Value::Tuple(es) => Body::Tuple(es.iter().map(|e| self.freeze(e)).collect::<Result<_, _>>()?),
            Value::Record(fs) => Body::Record(fs.iter().map(|(k, e)| Ok((*k, self.freeze(e)?))).collect::<Result<_, StoreError>>()?),
            Value::Fcn(ps, dom) => {
                let mut kv = Vec::with_capacity(ps.len() * 2);
                for (k, _) in ps.iter() {
                    kv.push(self.freeze(k)?);
                }
                for (_, x) in ps.iter() {
                    kv.push(self.freeze(x)?);
                }
                Body::Fcn(kv.into(), *dom)
            }
            Value::LazySet(_) | Value::LazyFcn(_) => {
                let n = v.normalize().map_err(|e| StoreError::NotFinite(e.to_string()))?;
                if !n.is_normal() {
                    return Err(StoreError::NotFinite(format!("{v}")));
                }
                return self.freeze(&n);
            }
            Value::Bool(_) | Value::Str(_) | Value::ModelValue(_) => unreachable!("immediate"),
        };
        self.intern(body)
    }

    /// The value of a slot word: `thaw`, except that word 0 (an unassigned
    /// slot of a state being built, never a handle) is `FALSE`, as zero
    /// words decode as some value of every fixed encoding: nothing reads
    /// an unassigned slot.
    ///
    /// Slot values have a cache of their own (`ROOTS`): the thawing of
    /// their children does not evict them, so states that share a slot's
    /// value share one `Value` as with the `Dyn` interner (consumers such
    /// as the symmetry reduction's caches key on the value's identity).
    pub fn thaw_slot(&self, h: u64) -> Value {
        if h == 0 {
            return Value::Bool(false);
        }
        if is_immediate(h) {
            return immediate_value(h).expect("invalid immediate handle");
        }
        self.assert_valid(h);
        let epoch = (self.store.uid, self.gc_gen);
        if let Some(v) = roots_get(epoch, h) {
            return v;
        }
        let v = thaw_cached(self, h);
        roots_insert(epoch, h, v.clone());
        v
    }

    /// The value of a handle of this store: exactly the value frozen.
    pub fn thaw(&self, h: u64) -> Value {
        if is_immediate(h) {
            return immediate_value(h).expect("invalid immediate handle");
        }
        self.assert_valid(h);
        thaw_cached(self, h)
    }

    fn thaw_node(&self, h: u64) -> Value {
        match &self.get(h).body {
            Body::Int(i) => Value::Int(*i),
            Body::Set(es) => Value::Set(es.iter().map(|e| self.thaw(*e)).collect()),
            Body::Interval(lo, hi) => Value::Interval(*lo, *hi),
            Body::Tuple(es) => Value::Tuple(es.iter().map(|e| self.thaw(*e)).collect()),
            Body::Record(fs) => Value::Record(fs.iter().map(|(k, e)| (*k, self.thaw(*e))).collect()),
            Body::Fcn(kv, dom) => {
                let n = kv.len() / 2;
                Value::Fcn((0..n).map(|i| (self.thaw(kv[i]), self.thaw(kv[n + i]))).collect(), *dom)
            }
        }
    }

    /// The value of an arbitrary word (None: not a valid handle of this
    /// store). For words from outside the compiled code.
    pub fn try_thaw(&self, h: u64) -> Option<Value> {
        match tag(h) {
            TAG_NODE => self.node(h).map(|_| self.thaw(h)),
            _ => immediate_value(h),
        }
    }

    /// Intern a node body (its children are handles of this store).
    pub(crate) fn intern(&self, body: Body) -> Result<u64, StoreError> {
        self.intern_impl(body, None)
    }

    /// Publish a validated node body at exact index `idx` (used by sparse
    /// snapshot restoration). Returns an existing handle if an identical
    /// body is already present.
    pub(crate) fn intern_at(&self, idx: u64, body: Body) -> Result<u64, StoreError> {
        self.intern_impl(body, Some(idx))
    }

    fn intern_impl(&self, body: Body, fixed_index: Option<u64>) -> Result<u64, StoreError> {
        // Publication is the trust boundary for recursive readers. No
        // public constructor may hide an unchecked word inside a node.
        let check = |h: &u64| if self.is_valid(*h) { Ok(()) } else { Err(StoreError::InvalidHandle(*h)) };
        match &body {
            Body::Set(es) | Body::Tuple(es) | Body::Fcn(es, _) => es.iter().try_for_each(check)?,
            Body::Record(fs) => fs.iter().map(|(_, h)| h).try_for_each(check)?,
            Body::Int(_) | Body::Interval(..) => {}
        }
        let exact = exact_hash(&body);
        let shard = &self.store.shards[(exact >> (64 - SHARD_BITS)) as usize];
        if fixed_index.is_none() {
            if let Some(h) = self.find(shard, exact, &body) {
                return Ok(h);
            }
        }
        // (Outside the lock: digest and inertness read only published children.)
        let digest = self.body_digest(&body);
        let self_cmp_inert = order::body_self_cmp_inert_pin(self, &body);
        let mut index = shard.0.lock().unwrap_or_else(|e| e.into_inner());
        let candidates = |index: &HashMap<u64, Ids, _>| -> Option<u64> {
            let ids: &[u64] = match index.get(&exact)? {
                Ids::One(i) => std::slice::from_ref(i),
                Ids::Many(is) => is,
            };
            ids.iter().map(|&i| self.store.handle_of(i)).find(|&h| self.get(h).body == body)
        };
        if let Some(h) = candidates(&index) {
            return Ok(h);
        }
        let index_delta = match index.get(&exact) {
            None => INDEX_BUCKET_BYTES,
            Some(Ids::One(_)) => 2 * std::mem::size_of::<u64>(),
            Some(Ids::Many(_)) => std::mem::size_of::<u64>(),
        };
        let node_charge = if fixed_index.is_some() { RESTORE_PROVISIONAL_SLOT + body.bytes() } else { body.bytes() };
        let total_charge = node_charge + index_delta;
        let Ok(prev) = self.store.reserve_total_bytes(total_charge) else {
            mark_full_hit();
            if self.store.gc_active.load(Ordering::Relaxed) > 0 {
                self.store.gc_requested.store(true, Ordering::Release);
            } else {
                self.store.full.store(true, Ordering::Relaxed);
            }
            return Err(StoreError::Full);
        };
        let i = match fixed_index {
            Some(idx) => idx,
            None => match self.claim_index() {
                Ok(idx) => idx,
                Err(e) => {
                    self.store.total_bytes.fetch_sub(total_charge, Ordering::Relaxed);
                    mark_full_hit();
                    if self.store.gc_active.load(Ordering::Relaxed) > 0 {
                        self.store.gc_requested.store(true, Ordering::Release);
                    } else {
                        self.store.full.store(true, Ordering::Relaxed);
                    }
                    return Err(e);
                }
            },
        };
        let page = match fixed_index {
            Some(_) => self.pages.get_or_init_page(i),
            None => self.pages.get_dense_page(i),
        };
        let Some(page) = page else {
            self.store.total_bytes.fetch_sub(total_charge, Ordering::Relaxed);
            mark_full_hit();
            self.store.full.store(true, Ordering::Relaxed);
            return Err(StoreError::Full);
        };
        let s = (i as usize) & (PAGE - 1);
        let node = Node { digest, body, self_cmp_inert, domain: OnceLock::new(), elems: OnceLock::new() };
        assert!(page[s].set(node).is_ok(), "value store: node slot {i} written twice");
        match index.get_mut(&exact) {
            None => {
                index.insert(exact, Ids::One(i));
            }
            Some(Ids::Many(is)) => is.push(i),
            Some(ids @ Ids::One(_)) => {
                let Ids::One(j) = *ids else { unreachable!() };
                *ids = Ids::Many(vec![j, i]);
            }
        }
        self.store.bytes.fetch_add(node_charge, Ordering::Relaxed);
        self.store.index_bytes.fetch_add(index_delta, Ordering::Relaxed);
        self.store.live_nodes.fetch_add(1, Ordering::Relaxed);
        if fixed_index.is_none() && prev + total_charge > self.store.soft_limit.load(Ordering::Relaxed) {
            self.store.gc_requested.store(true, Ordering::Release);
        }
        Ok(self.store.handle_of(i))
    }

    /// Claim the next monotonic node index, reserving and initializing any new
    /// overflow directory (`d >= 1`) and dense page *before* advancing
    /// `self.store.next` so a failed reservation never consumes an index or
    /// leaves an uncharged hole under concurrent insertion.
    fn claim_index(&self) -> Result<u64, StoreError> {
        loop {
            let cur = self.store.next.load(Ordering::Relaxed);
            if cur >= MAX_NODES {
                return Err(StoreError::Full);
            }
            let page_idx = cur >> PAGE_BITS;
            if self.pages.has_page(page_idx) {
                if self.store.next.compare_exchange_weak(cur, cur + 1, Ordering::Relaxed, Ordering::Relaxed).is_ok() {
                    return Ok(cur);
                }
                continue;
            }
            if !self.reserve_page(page_idx) {
                return Err(StoreError::Full);
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn reserve_page(&self, page_idx: u64) -> bool {
        let _guard = self.store.table_init.lock().unwrap_or_else(|e| e.into_inner());
        if self.pages.has_page(page_idx) {
            return true;
        }
        let d = (page_idx >> DIR_BITS) as usize;
        let need_dir = d > 0 && !self.pages.has_overflow_dir(d);
        let dir_bytes = if need_dir { DIR * std::mem::size_of::<OnceLock<Box<Page>>>() } else { 0 };
        let page_bytes = Page::dense_backing_bytes();
        let charge = dir_bytes + page_bytes;
        let Ok(prev) = self.store.reserve_total_bytes(charge) else {
            return false;
        };
        if need_dir && !self.pages.init_overflow_dir(d) {
            self.store.total_bytes.fetch_sub(charge, Ordering::Relaxed);
            return false;
        }
        if !self.pages.init_dense_page(page_idx) {
            self.store.total_bytes.fetch_sub(page_bytes, Ordering::Relaxed);
            if need_dir {
                self.store.bytes.fetch_add(dir_bytes, Ordering::Relaxed);
            }
            return false;
        }
        self.store.bytes.fetch_add(charge, Ordering::Relaxed);
        if prev + charge > self.store.soft_limit.load(Ordering::Relaxed) {
            self.store.gc_requested.store(true, Ordering::Release);
        }
        true
    }

    fn find(&self, shard: &Shard, exact: u64, body: &Body) -> Option<u64> {
        let index = shard.0.lock().unwrap_or_else(|e| e.into_inner());
        let ids: &[u64] = match index.get(&exact)? {
            Ids::One(i) => std::slice::from_ref(i),
            Ids::Many(is) => is,
        };
        ids.iter().map(|&i| self.store.handle_of(i)).find(|&h| self.get(h).body == *body)
    }

    /// `DOMAIN` of a function node, cached on the node.
    pub(crate) fn cached_domain(&self, f: u64, make: impl FnOnce() -> Result<u64, StoreError>) -> Result<u64, StoreError> {
        let node = self.get(f);
        if let Some(d) = node.domain.get() {
            return Ok(*d);
        }
        let d = make()?;
        Ok(*node.domain.get_or_init(|| d))
    }

    /// Maximum number of interval elements lazily materialized into `Node::elems`
    /// by [`StorePin::set_elems`]. Larger intervals return `None` so callers stream
    /// or fall back cleanly without huge allocations (`CODE-15`).
    const MAX_INTERVAL_ELEMS: u128 = tlx_value::limits::DEFAULT_MAX_SET_SIZE as u128;

    /// The elements of a set handle as handles, in normalized order (an
    /// interval's are materialized once, bounded by `MAX_INTERVAL_ELEMS` /
    /// `max_set_size()` and charged against `Store::budget`). Returns `None`
    /// if `s` is not a set node, or is a non-empty interval whose endpoints do
    /// not fit immediate integer handles, exceeds the materialization cap, or
    /// would exceed the store's byte budget.
    pub fn set_elems(&self, s: u64) -> Option<&[u64]> {
        let node = self.node(s)?;
        match &node.body {
            Body::Set(es) => Some(es),
            Body::Interval(lo, hi) => {
                if let Some(es) = node.elems.get() {
                    return Some(es);
                }
                if hi < lo {
                    return Some(&[]);
                }
                if int_handle(*lo).is_none() || int_handle(*hi).is_none() {
                    return None;
                }
                let len_u128 = ((*hi as i128) - (*lo as i128) + 1) as u128;
                let max_elems = (tlx_value::limits::max_set_size().max(1) as u128).min(Self::MAX_INTERVAL_ELEMS);
                if len_u128 > max_elems {
                    return None;
                }
                let len = usize::try_from(len_u128).ok()?;
                let elem_bytes = len.checked_mul(std::mem::size_of::<u64>())?;
                let Ok(prev) = self.store.reserve_total_bytes(elem_bytes) else {
                    if elem_bytes <= self.store.budget && self.store.gc_active.load(Ordering::Relaxed) > 0 {
                        self.store.gc_requested.store(true, Ordering::Release);
                    }
                    return None;
                };
                let elems: Box<[u64]> = (*lo..=*hi).map(|i| int_handle(i).expect("interval of immediate integers")).collect();
                match node.elems.set(elems) {
                    Ok(()) => {
                        self.store.bytes.fetch_add(elem_bytes, Ordering::Relaxed);
                        if prev + elem_bytes > self.store.soft_limit.load(Ordering::Relaxed) {
                            self.store.gc_requested.store(true, Ordering::Release);
                        }
                    }
                    Err(_) => {
                        self.store.total_bytes.fetch_sub(elem_bytes, Ordering::Relaxed);
                    }
                }
                node.elems.get().map(Box::as_ref)
            }
            _ => None,
        }
    }
}

/// `thaw_node`, with a direct-mapped per-thread cache by `(store, gc_gen)` and handle.
fn thaw_cached(pin: &StorePin<'_>, h: u64) -> Value {
    let epoch = (pin.store.uid, pin.gc_gen);
    if let Some(v) = thawed_get(epoch, h) {
        return v;
    }
    let v = pin.thaw_node(h);
    thawed_insert(epoch, h, v.clone());
    v
}

/// A shared store handle carried by `Shape::Ref`: one store per run.
/// Shapes compare and hash it by the store's id, and print it as `Ref`
/// (the generated code does not depend on the store).
#[derive(Clone)]
pub struct StoreRef(pub Arc<Store>);

impl StoreRef {
    pub fn new(budget: usize) -> StoreRef {
        StoreRef(Store::new(budget))
    }
}

impl std::ops::Deref for StoreRef {
    type Target = Store;
    fn deref(&self) -> &Store {
        &self.0
    }
}

impl PartialEq for StoreRef {
    fn eq(&self, other: &StoreRef) -> bool {
        self.0.uid == other.0.uid
    }
}

impl Eq for StoreRef {}

impl std::hash::Hash for StoreRef {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.uid.hash(h)
    }
}

impl std::fmt::Debug for StoreRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Store")
    }
}

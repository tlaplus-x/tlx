//! Memoization of constant-level operator applications in constant
//! contexts (ASSUME, constant definitions, the cfg): a pure operator's value
//! depends only on its arguments, and constant-level tests often apply the
//! same operator to the same arguments many times (MCReachabilityTest:
//! `ReachableFrom(T)` for every pair `S, T \in SUBSET Nodes`). TLC does not
//! memoize; the values are the same, so results are unchanged.
//!
//! Per thread, keyed by the interpreter, the definition, KeepLazy and the
//! argument values compared by representation (not TLC equality: `<<>>`
//! and the empty function of an enumerated domain behave differently).
//! Only small, fully built arguments (no lazy values) are keys, and only
//! small values are kept. Errors are not memoized. A definition whose lookups rarely hit is no longer
//! memoized on that thread; the table is cleared when it is full.
//!
//! The same table is also reached from the parallel search loop
//! (`call_primed_def_memo`), so its bytes are bounded and published like the
//! IR executor's memo tables: the table estimates the heap bytes it retains
//! (a lazy result is charged through what it retains, not through what it
//! denotes), publishes them to `tlx_runtime::cache_mem` (the memory budget
//! accounts for them and `-stats` reports the peak), and clears itself —
//! releasing the bucket allocation too — when an access finds it over the
//! per-thread share or the combined allowance it shares with the read-only
//! input cache. Memory pressure halves that allowance (`cache_mem::shrink`).
//! `CacheBudget` owns the policy both caches share and publishes their exact
//! size, so the combined check is exact between the two.

use std::borrow::Borrow;
use std::cell::RefCell;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use tlx_base::hash::FxMap;
use tlx_runtime::cache_mem;
use tlx_runtime::mem::Part;
use tlx_sema::hir::{DefId, Span, VarId};
use tlx_value::{LazySet, Value};

use crate::apply::Cow;
use crate::env::{Binding, Env};
use crate::error::EResult;
use crate::eval::{count_def_eval, Ctx};
use crate::interp::Interp;

/// Most entries per thread (cleared when full).
const MAX_ENTRIES: usize = 1 << 16;
/// Most nodes of the arguments of a memoized application.
const MAX_ARG_NODES: usize = 256;
/// Most nodes of a cached value (`small`; a lazy value counts as one). The
/// memo's `memo_value_bytes` applies the same node bound while walking the
/// values a lazy value retains.
pub(crate) const MAX_VALUE_NODES: usize = 4096;
/// Approximate bytes a value node retains (cache accounting).
const NODE_BYTES: usize = 32;
/// After this many lookups of a definition, it is no longer memoized if
/// fewer than 1 in `MIN_HIT_RATIO` hit.
const PROBATION: u32 = 1024;
const MIN_HIT_RATIO: u32 = 8;

/// Trait-object lookup key so `TABLE.entries` can be probed from borrowed
/// `&[&Value]` arguments without allocating a `Vec<Value>` or cloning args.
trait MemoKey {
    fn uid(&self) -> u64;
    fn def(&self) -> DefId;
    fn keep_lazy(&self) -> bool;
    fn arg_len(&self) -> usize;
    fn arg(&self, i: usize) -> &Value;
}

fn hash_key<H: Hasher>(k: &dyn MemoKey, state: &mut H) {
    k.uid().hash(state);
    k.def().hash(state);
    k.keep_lazy().hash(state);
    for i in 0..k.arg_len() {
        hash_repr(k.arg(i), state);
    }
}

fn eq_key(a: &dyn MemoKey, b: &dyn MemoKey) -> bool {
    a.uid() == b.uid()
        && a.def() == b.def()
        && a.keep_lazy() == b.keep_lazy()
        && a.arg_len() == b.arg_len()
        && (0..a.arg_len()).all(|i| same(a.arg(i), b.arg(i)))
}

struct Key {
    uid: u64,
    def: DefId,
    keep_lazy: bool,
    args: Vec<Value>,
}

impl MemoKey for Key {
    #[inline]
    fn uid(&self) -> u64 {
        self.uid
    }
    #[inline]
    fn def(&self) -> DefId {
        self.def
    }
    #[inline]
    fn keep_lazy(&self) -> bool {
        self.keep_lazy
    }
    #[inline]
    fn arg_len(&self) -> usize {
        self.args.len()
    }
    #[inline]
    fn arg(&self, i: usize) -> &Value {
        &self.args[i]
    }
}

struct BorrowedKey<'a> {
    uid: u64,
    def: DefId,
    keep_lazy: bool,
    args: &'a [&'a Value],
}

impl MemoKey for BorrowedKey<'_> {
    #[inline]
    fn uid(&self) -> u64 {
        self.uid
    }
    #[inline]
    fn def(&self) -> DefId {
        self.def
    }
    #[inline]
    fn keep_lazy(&self) -> bool {
        self.keep_lazy
    }
    #[inline]
    fn arg_len(&self) -> usize {
        self.args.len()
    }
    #[inline]
    fn arg(&self, i: usize) -> &Value {
        self.args[i]
    }
}

impl<'a> Borrow<dyn MemoKey + 'a> for Key {
    fn borrow(&self) -> &(dyn MemoKey + 'a) {
        self
    }
}

impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_key(self, state);
    }
}

impl PartialEq for Key {
    fn eq(&self, o: &Key) -> bool {
        eq_key(self, o)
    }
}

impl Eq for Key {}

impl Hash for dyn MemoKey + '_ {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_key(self, state);
    }
}

impl PartialEq for dyn MemoKey + '_ {
    fn eq(&self, o: &Self) -> bool {
        eq_key(self, o)
    }
}

impl Eq for dyn MemoKey + '_ {}

/// A hash of `v` consistent with `same`: by representation, so that an
/// interval costs O(1) (a fingerprint enumerates it, e.g. `1..2147483647`).
fn hash_repr<H: Hasher>(v: &Value, state: &mut H) {
    std::mem::discriminant(v).hash(state);
    match v {
        Value::Bool(b) => b.hash(state),
        Value::Int(i) => i.hash(state),
        Value::Str(s) | Value::ModelValue(s) => s.hash(state),
        Value::Interval(lo, hi) => (lo, hi).hash(state),
        Value::Set(es) | Value::Tuple(es) => {
            es.len().hash(state);
            es.iter().for_each(|e| hash_repr(e, state));
        }
        Value::Record(fs) => fs.iter().for_each(|(k, e)| {
            k.hash(state);
            hash_repr(e, state);
        }),
        Value::Fcn(ps, _) => ps.iter().for_each(|(k, e)| {
            hash_repr(k, state);
            hash_repr(e, state);
        }),
        // (Not keys: see `plain`.)
        Value::LazySet(_) | Value::LazyFcn(_) => {}
    }
}

/// Equal values with the same representation.
fn same(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Str(x), Value::Str(y)) | (Value::ModelValue(x), Value::ModelValue(y)) => x == y,
        (Value::Interval(a, b), Value::Interval(c, d)) => a == c && b == d,
        (Value::Set(x), Value::Set(y)) | (Value::Tuple(x), Value::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| same(p, q))
        }
        (Value::Record(x), Value::Record(y)) => x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| p.0 == q.0 && same(&p.1, &q.1)),
        (Value::Fcn(x, dx), Value::Fcn(y, dy)) => {
            dx == dy && x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| same(&p.0, &q.0) && same(&p.1, &q.1))
        }
        _ => false,
    }
}

/// Whether `v` is fully built (no lazy value) and small enough to be part
/// of a key; counts its nodes against `budget`.
pub(crate) fn plain(v: &Value, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_) | Value::Interval(..) => true,
        Value::Set(es) | Value::Tuple(es) => es.iter().all(|e| plain(e, budget)),
        Value::Record(fs) => fs.iter().all(|(_, e)| plain(e, budget)),
        Value::Fcn(ps, _) => ps.iter().all(|(k, e)| plain(k, budget) && plain(e, budget)),
        Value::LazySet(_) | Value::LazyFcn(_) => false,
    }
}

/// Whether `v` has at most `budget` nodes (a lazy value counts as one).
pub(crate) fn small(v: &Value, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match v {
        Value::Set(es) | Value::Tuple(es) => es.iter().all(|e| small(e, budget)),
        Value::Record(fs) => fs.iter().all(|(_, e)| small(e, budget)),
        Value::Fcn(ps, _) => ps.iter().all(|(k, e)| small(k, budget) && small(e, budget)),
        _ => true,
    }
}

/// Approximate heap bytes of `v`, at most `cap`: a bounded node-byte
/// estimate over the same walk as `small` (32 bytes a node; shared parts
/// are counted as if they were not shared, and a lazy value as one node).
/// Only the input cache's keys and results use it, so a coarse estimate is
/// enough; the bound keeps it linear in `cap` for an oversized value.
pub(crate) fn approx_bytes(v: &Value, cap: usize) -> usize {
    let total = cap.div_ceil(NODE_BYTES);
    let mut budget = total;
    let _ = small(v, &mut budget);
    (total - budget) * NODE_BYTES
}

/// The approximate heap bytes a memoized *value* retains: `NODE_BYTES` for
/// every visited node, so a compound value's slots are charged even when its
/// children are scalars (a tuple of 4,000 integers retains 96 KiB, not a few
/// dozen bytes). A lazy set is followed through the values it retains — e.g.
/// the base of `SUBSET base` — without enumerating what it denotes.
///
/// `None` if the value has more than `MAX_VALUE_NODES` nodes or holds a lazy
/// value whose retained state cannot be bounded here: a lazy function or
/// `LazySet::Custom` owns opaque state.
fn memo_value_bytes(v: &Value) -> Option<usize> {
    let mut nodes = 0usize;
    let mut stack: Vec<&Value> = vec![v];
    while let Some(v) = stack.pop() {
        nodes += 1;
        if nodes > MAX_VALUE_NODES {
            return None;
        }
        match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_) | Value::Interval(..) => {}
            Value::Set(es) | Value::Tuple(es) => push_nodes(&mut stack, nodes, es.len(), es.iter())?,
            Value::Record(fs) => push_nodes(&mut stack, nodes, fs.len(), fs.iter().map(|(_, x)| x))?,
            Value::Fcn(ps, _) => push_nodes(&mut stack, nodes, ps.len().saturating_mul(2), ps.iter().flat_map(|(k, x)| [k, x]))?,
            Value::LazySet(l) => lazy_set_operands(l, &mut stack, nodes)?,
            Value::LazyFcn(_) => return None,
        }
    }
    Some(nodes * NODE_BYTES)
}

/// Push `extra` children of a value already counted in `nodes`, or `None` if
/// the value cannot fit the memo's node bound (an oversized value is not
/// materialized on the stack at all).
fn push_nodes<'a>(stack: &mut Vec<&'a Value>, nodes: usize, extra: usize, children: impl Iterator<Item = &'a Value>) -> Option<()> {
    if nodes.saturating_add(extra) > MAX_VALUE_NODES {
        return None;
    }
    stack.extend(children);
    Some(())
}

/// Push the values `l` retains onto `stack` (`None` for state that cannot be
/// bounded here).
fn lazy_set_operands<'a>(l: &'a LazySet, stack: &mut Vec<&'a Value>, nodes: usize) -> Option<()> {
    match l {
        LazySet::Enum(vs) | LazySet::Product(vs) => push_nodes(stack, nodes, vs.len(), vs.iter()),
        LazySet::RecordSet(fs) => push_nodes(stack, nodes, fs.len(), fs.iter().map(|(_, v)| v)),
        LazySet::Subset(a) | LazySet::Seq(a) | LazySet::Union(a) | LazySet::KSubset(_, a) => {
            push_nodes(stack, nodes, 1, std::iter::once(a))
        }
        LazySet::FcnSet(a, b) | LazySet::Cup(a, b) | LazySet::Cap(a, b) | LazySet::Diff(a, b) => {
            push_nodes(stack, nodes, 2, [a, b].into_iter())
        }
        LazySet::Nat | LazySet::Int | LazySet::StringSet | LazySet::Any => Some(()),
        LazySet::Custom(_) => None,
    }
}

/// Whether borrowed arguments `args` can be a key.
fn keyable_refs(args: &[&Value]) -> bool {
    let mut budget = MAX_ARG_NODES;
    args.iter().all(|a| plain(a, &mut budget))
}

/// The byte-budget policy shared by the interpreter's two evaluation caches:
/// the constant-context memo table and the read-only input cache. Each cache
/// owns its map, its entry estimator and its bucket release; this type owns
/// what they must agree on — this thread's share, the single-entry cutoff,
/// eviction, admission against the combined `cache_mem` gauge, and the
/// cache's exact part of that gauge.
///
/// The gauged peers such as the mixed-mode memo publish in 1 MiB steps
/// (`cache_mem::Published`); this type publishes exactly through `mem::Part`,
/// so the combined check never discounts a peer's published bytes because the
/// admitting cache grew by less than such a step.
#[derive(Default)]
pub(crate) struct CacheBudget {
    /// The approximate heap bytes the owning cache accounts.
    bytes: usize,
    /// The bytes the owning cache has published to `cache_mem`'s gauge.
    part: Part,
}

impl CacheBudget {
    /// A single entry may take at most a sixteenth of the thread's share.
    const ENTRY_FRACTION: usize = 16;

    /// The bytes the owning cache accounts (tests and diagnostics).
    #[cfg(test)]
    pub(crate) fn bytes(&self) -> usize {
        self.bytes
    }

    /// This thread's share of the evaluation caches' allowance (the entry
    /// estimator may bound its walk by it).
    #[inline]
    pub(crate) fn cap(&self) -> usize {
        cache_mem::share()
    }

    /// Whether an access must first drop the owning cache: it is over this
    /// thread's share, or the combined published bytes are over the allowance.
    /// (Peers publish in steps and bound their own admissions; this is the
    /// reclamation check, including hits and disabled definitions.)
    pub(crate) fn must_evict(&self) -> bool {
        self.bytes > cache_mem::share() || cache_mem::gauge().bytes() > cache_mem::allowance()
    }

    /// Admit an entry of `bytes` bytes for the owning cache. When it would
    /// take the cache over this thread's share or the combined allowance,
    /// `evict` drops the owning cache's entries first; the caller inserts the
    /// entry only when this returns `true`. An entry over the single-entry
    /// cutoff, or one that does not fit even after the cache is dropped, is
    /// rejected.
    pub(crate) fn admit(&mut self, bytes: usize, evict: impl FnOnce()) -> bool {
        if bytes > cache_mem::share() / Self::ENTRY_FRACTION {
            return false;
        }
        if self.bytes.saturating_add(bytes) > cache_mem::share() || self.combined_over(bytes) {
            evict();
            self.cleared();
        }
        if self.combined_over(bytes) {
            return false;
        }
        self.bytes = self.bytes.saturating_add(bytes);
        self.part.set(cache_mem::gauge(), self.bytes);
        true
    }

    /// Forget the entries the owner dropped.
    pub(crate) fn cleared(&mut self) {
        self.bytes = 0;
        self.part.set(cache_mem::gauge(), 0);
    }

    /// Whether `bytes` more would take the combined published bytes over the
    /// allowance the interpreter caches share. `part` is exact, so this is
    /// exact about this cache's own share of the gauge.
    fn combined_over(&self, bytes: usize) -> bool {
        let peers = cache_mem::gauge().bytes().saturating_sub(self.part.get());
        peers.saturating_add(self.bytes).saturating_add(bytes) > cache_mem::allowance()
    }
}

impl Drop for CacheBudget {
    fn drop(&mut self) {
        self.part.set(cache_mem::gauge(), 0);
    }
}

#[derive(Default)]
struct Table {
    entries: FxMap<Key, Value>,
    /// Per (interpreter, definition): lookups and hits.
    stats: FxMap<(u64, DefId), (u32, u32)>,
    /// The table's bytes and its policy against the evaluation caches'
    /// shared allowance.
    budget: CacheBudget,
}

impl Table {
    /// Drop every entry and its bucket allocation (keeping the probation
    /// statistics, which are cheap and do not hold values): the table is
    /// full, or the memory budget's allowance for caches shrank below what
    /// it holds.
    fn clear(&mut self) {
        self.entries = FxMap::default();
        self.budget.cleared();
    }

    /// Enforce the current allowance on an accessed table: a shrunken
    /// allowance (`cache_mem::shrink`) must be honored on the next access,
    /// including a hit and an admission that is rejected as oversized.
    fn enforce(&mut self) {
        if self.budget.must_evict() {
            self.clear();
        }
    }
}

thread_local! {
    static TABLE: RefCell<Table> = RefCell::new(Table::default());
}

/// The `cache_mem` allowance and gauge are process-wide; the unit tests that
/// change or read them (here and in `builtins`) serialize on this lock.
#[cfg(test)]
pub(crate) static CACHE_MEM_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Result of a borrowed memo lookup.
enum Lookup {
    Hit(Value),
    Miss,
    Disabled,
}

/// Whether memoization of `def` has been disabled on this thread after
/// failing probation (fewer than 1 in `MIN_HIT_RATIO` hits). A disabled
/// definition never reaches `lookup`, so the current allowance is enforced
/// here too: otherwise a table that grew past a shrunken share could be kept
/// for the rest of the run once every definition that filled it is disabled.
#[inline]
pub(crate) fn is_disabled(uid: u64, def: DefId) -> bool {
    TABLE.with(|t| {
        let mut t = t.borrow_mut();
        t.enforce();
        let Some(&(lookups, hits)) = t.stats.get(&(uid, def)) else {
            return false;
        };
        lookups >= PROBATION && (hits as u64) * (MIN_HIT_RATIO as u64) < lookups as u64
    })
}

/// Probe the memo table with borrowed arguments (zero allocation on hit).
fn lookup(uid: u64, def: DefId, keep_lazy: bool, args: &[&Value]) -> Lookup {
    TABLE.with(|t| {
        let mut t = t.borrow_mut();
        t.enforce();
        let (lookups, hits) = *t.stats.get(&(uid, def)).unwrap_or(&(0, 0));
        if lookups >= PROBATION && (hits as u64) * (MIN_HIT_RATIO as u64) < lookups as u64 {
            return Lookup::Disabled;
        }
        let q = BorrowedKey { uid, def, keep_lazy, args };
        let v = t.entries.get(&q as &dyn MemoKey).cloned();
        let s = t.stats.entry((uid, def)).or_default();
        s.0 = s.0.saturating_add(1);
        if let Some(v) = v {
            s.1 = s.1.saturating_add(1);
            Lookup::Hit(v)
        } else {
            Lookup::Miss
        }
    })
}

/// The approximate heap bytes of the entry for arguments `args` and a value
/// of `value_bytes` (its key and result).
fn entry_bytes(args: &[Value], value_bytes: usize) -> usize {
    const ENTRY: usize = 64;
    let keys: usize = args.iter().map(|a| approx_bytes(a, MAX_ARG_NODES * NODE_BYTES)).sum();
    ENTRY + keys + args.len() * 16 + value_bytes
}

/// Record a computed value for `(uid, def, keep_lazy, args)` if it is small
/// and the shared budget admits it (dropping the table's buckets when needed).
fn insert(uid: u64, def: DefId, keep_lazy: bool, args: Vec<Value>, v: &Value) {
    let Some(value_bytes) = memo_value_bytes(v) else {
        return;
    };
    let bytes = entry_bytes(&args, value_bytes);
    let key = Key { uid, def, keep_lazy, args };
    TABLE.with(|t| {
        let mut t = t.borrow_mut();
        t.enforce();
        if t.entries.len() >= MAX_ENTRIES {
            t.clear();
        }
        let Table { entries, budget, .. } = &mut *t;
        if budget.admit(bytes, || *entries = FxMap::default()) {
            entries.insert(key, v.clone());
        }
    });
}

impl Interp {
    /// Shared constant-context memoized call protocol across the AST and
    /// compiled-`Code` interpreter tiers. Evaluates arguments left to right as
    /// borrowed `Cow`s (stack-allocated for arity `<= 4`, avoiding heap
    /// allocation and `Value` clones on cache hits), defers non-depth argument
    /// errors when `self.def_defer_errors[d]` is set, and probes/populates the
    /// thread-local memo table.
    pub(crate) fn call_def_memo_with<'a>(
        self: &'a Arc<Self>,
        d: DefId,
        cx: &Ctx<'a>,
        span: Span,
        mut eval_arg: impl FnMut(usize) -> EResult<Cow<'a>>,
        bind_arg: impl Fn(usize) -> Binding,
    ) -> EResult<Value> {
        const MEMO_INLINE: usize = 4;
        let params = &self.prog.defs[d.idx()].params;
        let defer_errors = self.def_defer_errors[d.idx()];
        let n = params.len();
        let mut inline: [Option<Cow<'a>>; MEMO_INLINE] = [const { None }; MEMO_INLINE];
        let mut heap: Vec<Cow<'a>> = if n > MEMO_INLINE { Vec::with_capacity(n) } else { Vec::new() };
        let mut deferred: Option<Vec<Binding>> = None;
        for i in 0..n {
            match eval_arg(i) {
                Ok(v) => match &mut deferred {
                    Some(bs) => bs.push(Binding::Val(v.into_owned())),
                    None if n <= MEMO_INLINE => inline[i] = Some(v),
                    None => heap.push(v),
                },
                Err(err) if defer_errors && !crate::depth::is_depth_error(&err) => {
                    let bs = deferred.get_or_insert_with(|| {
                        if n <= MEMO_INLINE {
                            inline[..i].iter_mut().map(|x| Binding::Val(x.take().unwrap().into_owned())).collect()
                        } else {
                            heap.drain(..).map(|x| Binding::Val(x.into_owned())).collect()
                        }
                    });
                    bs.push(bind_arg(i));
                }
                Err(err) => return Err(err),
            }
        }
        if let Some(bs) = deferred {
            let env2 = Env::default().bind_all(params.iter().copied().zip(bs));
            return self.def_body(d, &env2, cx, span);
        }
        let mut inline_refs: [&Value; MEMO_INLINE] = [&Value::Bool(false); MEMO_INLINE];
        let heap_refs: Vec<&Value>;
        let refs: &[&Value] = if n <= MEMO_INLINE {
            for i in 0..n {
                inline_refs[i] = &**inline[i].as_ref().unwrap();
            }
            &inline_refs[..n]
        } else {
            heap_refs = heap.iter().map(|x| &**x).collect();
            &heap_refs
        };
        let res = if keyable_refs(refs) { lookup(self.uid, d, cx.keep_lazy, refs) } else { Lookup::Disabled };
        if let Lookup::Hit(v) = res {
            return Ok(v);
        }
        let owned: Vec<Value> = if n <= MEMO_INLINE {
            inline[..n].iter_mut().map(|x| x.take().unwrap().into_owned()).collect()
        } else {
            heap.into_iter().map(Cow::into_owned).collect()
        };
        if matches!(res, Lookup::Miss) {
            let env2 = Env::default().bind_all(params.iter().copied().zip(owned.iter().cloned().map(Binding::Val)));
            let v = self.def_body(d, &env2, cx, span)?;
            insert(self.uid, d, cx.keep_lazy, owned, &v);
            return Ok(v);
        }
        let env2 = Env::default().bind_all(params.iter().copied().zip(owned.into_iter().map(Binding::Val)));
        self.def_body(d, &env2, cx, span)
    }

    /// Memoized evaluation of a strictly effect-free, 0-ary `def_state_cacheable`
    /// definition `d` in primed context (`cx.primed && !cx.init`) where no
    /// complete next-state `StateMemo` is available (e.g. inside `Enumerator`
    /// variable loops or compiled-tier action host regions).
    ///
    /// Keyed by `(uid, d, keep_lazy, s1[vars])` where `vars` is the exact
    /// transitive read set of `d`. Shares the thread-local memo table (zero
    /// allocation on cache hit for `<= 4` read variables, automatic probation
    /// disable if hit rate is low).
    pub(crate) fn call_primed_def_memo(
        self: &Arc<Self>,
        d: DefId,
        vars: &[VarId],
        s1: &[Option<Value>],
        cx: &Ctx<'_>,
        span: Span,
    ) -> EResult<Value> {
        const MEMO_INLINE: usize = 4;
        let n = vars.len();
        let mut inline_refs: [&Value; MEMO_INLINE] = [&Value::Bool(false); MEMO_INLINE];
        let mut heap_refs: Vec<&Value> = Vec::new();
        if n <= MEMO_INLINE {
            for (i, v) in vars.iter().enumerate() {
                let Some(val) = s1.get(v.idx()).and_then(Option::as_ref) else {
                    count_def_eval(cx);
                    return self.def_body(d, &Env::default(), cx, span);
                };
                inline_refs[i] = val;
            }
        } else {
            heap_refs.reserve(n);
            for v in vars {
                let Some(val) = s1.get(v.idx()).and_then(Option::as_ref) else {
                    count_def_eval(cx);
                    return self.def_body(d, &Env::default(), cx, span);
                };
                heap_refs.push(val);
            }
        }
        let refs: &[&Value] = if n <= MEMO_INLINE { &inline_refs[..n] } else { &heap_refs };
        let res = if keyable_refs(refs) { lookup(self.uid, d, cx.keep_lazy, refs) } else { Lookup::Disabled };
        if let Lookup::Hit(v) = res {
            return Ok(v);
        }
        count_def_eval(cx);
        let v = self.def_body(d, &Env::default(), cx, span)?;
        if matches!(res, Lookup::Miss) {
            let owned: Vec<Value> = refs.iter().map(|r| (*r).clone()).collect();
            insert(self.uid, d, cx.keep_lazy, owned, &v);
        }
        Ok(v)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::MutexGuard;

    use super::*;

    /// Restores the default allowance when a test finishes.
    struct ResetAllowance;

    impl Drop for ResetAllowance {
        fn drop(&mut self) {
            cache_mem::set_allowance(usize::MAX, 1);
        }
    }

    /// Holds the test's lock and resets the allowance (the caller binds both
    /// to `_` names so they live until the test ends).
    fn cache_mem_test() -> (MutexGuard<'static, ()>, ResetAllowance) {
        let guard = CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        cache_mem::set_allowance(usize::MAX, 1);
        (guard, ResetAllowance)
    }

    /// A tuple of `n` integers: `n + 1` nodes.
    fn tuple_of(n: usize) -> Value {
        Value::tuple((0..n as i64).map(Value::Int).collect())
    }

    #[test]
    fn approx_bytes_is_bounded_by_its_cap() {
        let v = tuple_of(100);
        assert_eq!(approx_bytes(&v, 0), 0);
        assert_eq!(approx_bytes(&v, 32 * 10), 32 * 10, "the walk stops at the cap");
        assert_eq!(approx_bytes(&v, 32 * 1000), 32 * 101, "the tuple and its 100 elements");
        assert_eq!(approx_bytes(&Value::Int(7), 32), 32);
    }

    #[test]
    fn bytes_are_published_and_a_shrunken_allowance_releases_them() {
        let (_guard, _reset) = cache_mem_test();
        let before = cache_mem::gauge().bytes();
        // ~96 KiB an entry: 60 entries pass the 1 MiB publishing step.
        let big = tuple_of(4000);
        for i in 0..60 {
            insert(0, DefId(i), false, vec![Value::Int(i.into())], &big);
        }
        let held = TABLE.with(|t| t.borrow().budget.bytes());
        assert!(held >= 4 << 20, "the table accounts its entries: {held}");
        let peak = cache_mem::gauge().bytes();
        assert!(peak >= before + (4 << 20), "the table published its bytes: {peak} vs {before}");
        // A shrunken allowance clears the table on the next access, releasing
        // both the values and the bucket allocation (here through an admission
        // that is then rejected as oversized).
        cache_mem::set_allowance(cache_mem::MIN_SHARE, 1);
        insert(0, DefId(99), false, vec![], &big);
        let (held, capacity) = TABLE.with(|t| {
            let t = t.borrow();
            (t.budget.bytes(), t.entries.capacity())
        });
        assert_eq!((held, capacity), (0, 0), "the table was cleared and its buckets released");
        assert_eq!(cache_mem::gauge().bytes(), before, "clearing released the published bytes");
    }

    #[test]
    fn a_shrunken_allowance_is_enforced_on_hits_and_rejections() {
        let (_guard, _reset) = cache_mem_test();
        let big = tuple_of(4000);
        for i in 0..60 {
            insert(0, DefId(i), false, vec![Value::Int(i.into())], &big);
        }
        let key = [Value::Int(0)];
        let refs: Vec<&Value> = key.iter().collect();
        assert!(matches!(lookup(0, DefId(0), false, &refs), Lookup::Hit(_)));
        // A hit is not served once the allowance no longer covers the table.
        cache_mem::set_allowance(cache_mem::MIN_SHARE, 1);
        assert!(matches!(lookup(0, DefId(0), false, &refs), Lookup::Miss), "an over-allowance hit is dropped");
        assert_eq!(TABLE.with(|t| t.borrow().budget.bytes()), 0);
        // The same holds for an admission that is rejected as oversized: the
        // table under the old allowance is still cleared.
        cache_mem::set_allowance(usize::MAX, 1);
        for i in 0..60 {
            insert(0, DefId(i), false, vec![Value::Int(i.into())], &big);
        }
        cache_mem::set_allowance(cache_mem::MIN_SHARE, 1);
        insert(0, DefId(99), false, vec![], &big);
        assert_eq!(TABLE.with(|t| t.borrow().budget.bytes()), 0, "a rejected admission enforces the allowance");
    }

    #[test]
    fn a_large_tuple_is_charged_near_its_node_size() {
        let (_guard, _reset) = cache_mem_test();
        // Every visited node is charged, so the 4,000 integer slots of the
        // tuple are not free: ~128 KiB, not a few dozen bytes.
        let big = tuple_of(4000);
        assert_eq!(memo_value_bytes(&big), Some((4000 + 1) * NODE_BYTES), "each visited node is charged");
        // A 1 MiB share takes at most 64 KiB an entry: the tuple is rejected
        // and a small value is still cached.
        cache_mem::set_allowance(cache_mem::MIN_SHARE, 1);
        insert(0, DefId(0), false, vec![], &big);
        assert_eq!(TABLE.with(|t| t.borrow().entries.len()), 0, "the oversized tuple is not cached");
        insert(0, DefId(1), false, vec![], &tuple_of(10));
        assert_eq!(TABLE.with(|t| t.borrow().entries.len()), 1, "a small value is cached");
    }

    #[test]
    fn a_disabled_definition_still_enforces_a_shrunken_allowance() {
        let (_guard, _reset) = cache_mem_test();
        let before = cache_mem::gauge().bytes();
        let (uid, def) = (7, DefId(0));
        // Probation has disabled this definition: its calls never reach
        // `lookup`, which is why `is_disabled` enforces the allowance itself.
        TABLE.with(|t| {
            t.borrow_mut().stats.insert((uid, def), (PROBATION, 0));
        });
        assert!(is_disabled(uid, def), "probation disabled the definition");
        let big = tuple_of(4000);
        for i in 0..60 {
            insert(uid, DefId(i), false, vec![Value::Int(i.into())], &big);
        }
        cache_mem::set_allowance(cache_mem::MIN_SHARE, 1);
        assert!(is_disabled(uid, def), "the definition stays disabled");
        let (held, capacity) = TABLE.with(|t| {
            let t = t.borrow();
            (t.budget.bytes(), t.entries.capacity())
        });
        assert_eq!((held, capacity), (0, 0), "the disabled path released the table and its buckets");
        assert_eq!(cache_mem::gauge().bytes(), before, "the disabled path released the published bytes");
    }

    /// A simulated peer's part of the `cache_mem` gauge that is released on
    /// drop (so a failing assertion cannot leak it into another test).
    struct Peer(Part);

    impl Peer {
        fn publish(bytes: usize) -> Peer {
            let part = Part::default();
            part.set(cache_mem::gauge(), bytes);
            Peer(part)
        }
    }

    impl Drop for Peer {
        fn drop(&mut self) {
            self.0.set(cache_mem::gauge(), 0);
        }
    }

    /// A peer's published bytes are not discounted when this table grew by
    /// less than one publishing step: `CacheBudget` publishes its exact size
    /// through `mem::Part`, where the last requested size and the size
    /// `Published` actually published could differ by up to its 1 MiB step.
    #[test]
    fn a_peer_within_one_publishing_step_is_not_discounted() {
        let (_guard, _reset) = cache_mem_test();
        const ALLOWANCE: usize = 5 << 19; // 2.5 MiB
        cache_mem::set_allowance(ALLOWANCE, 1);
        // A peer that publishes in 1 MiB steps holds 2 MiB.
        let _peer = Peer::publish(2 << 20);
        let big = tuple_of(4000); // ~128 KiB an entry
        for i in 0..4 {
            insert(0, DefId(i), false, vec![Value::Int(i.into())], &big);
        }
        // This table grew by less than a publishing step, but its part of the
        // gauge is exact and the peer's bytes are still visible.
        let held = TABLE.with(|t| t.borrow().budget.bytes());
        assert!(held > 0 && held < (1 << 20), "the table grew by less than a step: {held}");
        assert!(cache_mem::gauge().bytes() >= (2 << 20) + held, "the peer is not discounted");
        // The next admission would cross the combined allowance: it drops the
        // table (which alone could not make room) and retries against the peer.
        insert(0, DefId(99), false, vec![Value::Int(99)], &big);
        let entries = TABLE.with(|t| t.borrow().entries.len());
        assert_eq!(entries, 1, "the over-allowance table was dropped and one entry admitted");
        let combined = cache_mem::gauge().bytes();
        assert!(combined <= ALLOWANCE, "the combined allowance holds: {combined} vs {ALLOWANCE}");
        TABLE.with(|t| t.borrow_mut().clear());
    }

    #[test]
    fn a_lazy_result_is_charged_through_what_it_retains() {
        let (_guard, _reset) = cache_mem_test();
        // `SUBSET base` denotes 2^|base| values but retains only `base`: a
        // base too large for the memo is charged (and the result skipped)
        // instead of counting the lazy wrapper as one node.
        let big = Value::LazySet(Arc::new(LazySet::Subset(tuple_of(10_000))));
        insert(0, DefId(0), false, vec![], &big);
        assert_eq!(TABLE.with(|t| t.borrow().entries.len()), 0, "an unbounded power set base is not cached");
        // A bounded lazy set is still cached.
        insert(0, DefId(1), false, vec![], &Value::LazySet(Arc::new(LazySet::Nat)));
        insert(0, DefId(2), false, vec![], &Value::LazySet(Arc::new(LazySet::Subset(tuple_of(300)))));
        assert_eq!(TABLE.with(|t| t.borrow().entries.len()), 2);
    }
}

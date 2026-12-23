//! Memoization of strictly effect-free, constant-level operator applications
//! (`def_memo`): a pure constant-level operator's value depends only on its
//! arguments, so repeated calls across constant contexts (ASSUME, constant
//! definitions, the cfg) and — outside `TLX_PARANOID=1` and `Init` — across
//! state invariants, actions, and mixed-mode host regions (`code.rs`) return
//! identical values without re-evaluating the body. TLC does not memoize; the
//! values are identical, so results are unchanged.
//!
//! Per thread, keyed by the interpreter (`uid`), the definition, `KeepLazy`,
//! and the argument values compared by representation (not TLC equality:
//! `<<>>` and the empty function of an enumerated domain behave differently,
//! and `FcnDom::Enumerated` differs from `FcnDom::Interval`). Only small,
//! fully built arguments (no lazy values) are keys, and only small values are
//! kept. Errors are not memoized. On a cache miss, the operator body runs
//! under a state-detached `Ctx::NONE.lazy(cx.keep_lazy())` so any returned
//! lazy value (`FilterSet`, `LambdaFcn`, `RecursiveFcn`) never pins `s0`/`s1`
//! state buffers and can reuse its internal cache across states. A definition
//! whose lookups rarely hit is no longer memoized on that thread; the table is
//! cleared when it is full.
//!
//! The same table is also reached from the parallel search loop
//! (`call_def_memo_with` in `code.rs` and `call_primed_def_memo`), so it stays
//! bounded per thread (`MAX_ENTRIES`, halved under Stage 1 pressure via
//! `cache_mem::shrink_shift()` down to `MIN_ENTRIES`) and polls
//! `cache_mem::epoch()` on every access: when Stage 1 memory pressure fires
//! (`cache_mem::shrink`), the next access clears the table and drops its
//! bucket allocation immediately. Total heap usage is tracked automatically
//! via global live-heap accounting.

use std::borrow::Borrow;
use std::cell::RefCell;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Weak};

use tlx_base::hash::FxMap;
use tlx_runtime::cache_mem;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{ConstId, DefId, DefKind, Expr, ExprKind, LocalId, OpRef, Span, VarId};
use tlx_value::Value;

use crate::apply::Cow;
use crate::env::{Binding, Env};
use crate::error::EResult;
use crate::eval::{count_def_eval, Ctx};
use crate::interp::{ConstVal, Interp};

/// Most entries per thread at baseline (cleared when full; halved per Stage 1
/// pressure shrink step down to `MIN_ENTRIES`).
const MAX_ENTRIES: usize = 1 << 16;
/// Floor for per-thread entry cap under repeated Stage 1 pressure shrinks.
const MIN_ENTRIES: usize = 1024;
/// Most nodes of the arguments of a memoized application.
const MAX_ARG_NODES: usize = 256;
/// Most nodes of a cached value (`small`; a lazy value counts as one).
pub(crate) const MAX_VALUE_NODES: usize = 4096;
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
        Value::Record(fs) => {
            fs.len().hash(state);
            fs.iter().for_each(|(k, e)| {
                k.hash(state);
                hash_repr(e, state);
            });
        }
        Value::Fcn(ps, dom) => {
            dom.hash(state);
            ps.len().hash(state);
            ps.iter().for_each(|(k, e)| {
                hash_repr(k, state);
                hash_repr(e, state);
            });
        }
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

/// Whether `v` is fully built (no lazy value) and within `budget` nodes;
/// when `bound_intervals` is set, also rejects `Value::Interval` spans of
/// `MAX_ARG_NODES` or more elements whose set algebra would materialize large
/// sets eagerly.
fn plain_in(v: &Value, budget: &mut usize, bound_intervals: bool) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::ModelValue(_) => true,
        Value::Interval(lo, hi) => !bound_intervals || hi.saturating_sub(*lo) < MAX_ARG_NODES as i64,
        Value::Set(es) | Value::Tuple(es) => es.iter().all(|e| plain_in(e, budget, bound_intervals)),
        Value::Record(fs) => fs.iter().all(|(_, e)| plain_in(e, budget, bound_intervals)),
        Value::Fcn(ps, _) => ps.iter().all(|(k, e)| plain_in(k, budget, bound_intervals) && plain_in(e, budget, bound_intervals)),
        Value::LazySet(_) | Value::LazyFcn(_) => false,
    }
}

/// Whether `v` is fully built (no lazy value) and small enough to be part
/// of a key; counts its nodes against `budget`.
pub(crate) fn plain(v: &Value, budget: &mut usize) -> bool {
    plain_in(v, budget, false)
}

/// Whether `v` is fully materialized (no `LazySet` or `LazyFcn`, including
/// nested elements), bounded in interval span, and within `MAX_ARG_NODES`
/// nodes so referencing it inside a `def_by_name` actual cannot trigger
/// lazy-set enumeration, lazy-function evaluation, or large-interval
/// materialization.
pub(crate) fn is_cheap_value(v: &Value) -> bool {
    let mut budget = MAX_ARG_NODES;
    plain_in(v, &mut budget, true)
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

/// Whether borrowed arguments `args` can be a key.
fn keyable_refs(args: &[&Value]) -> bool {
    let mut budget = MAX_ARG_NODES;
    args.iter().all(|a| plain(a, &mut budget))
}

/// Current per-thread entry cap: `MAX_ENTRIES` halved per Stage 1 pressure
/// shrink step down to `MIN_ENTRIES`, resetting automatically when a new
/// search calls `cache_mem::reset_pressure()`.
#[inline]
fn max_entries() -> usize {
    let shift = cache_mem::shrink_shift().min(usize::BITS - 1);
    (MAX_ENTRIES >> shift).max(MIN_ENTRIES)
}

struct Table {
    entries: FxMap<Key, Value>,
    /// Per (interpreter, definition): lookups and hits.
    stats: FxMap<(u64, DefId), (u32, u32)>,
    /// Liveness tokens of interpreters cached on this thread so entries and
    /// stats of dropped interpreters are pruned automatically across worker
    /// threads without retaining `Interp` (`CODE-11`, `CODE-15`).
    live: FxMap<u64, Weak<()>>,
    /// Last observed `cache_mem::epoch()`.
    epoch: u64,
}

impl Table {
    fn new() -> Self {
        Self { entries: FxMap::default(), stats: FxMap::default(), live: FxMap::default(), epoch: cache_mem::epoch() }
    }

    /// Drop every entry and its bucket allocation (keeping probation
    /// statistics for live interpreters, which are cheap and hold no values).
    fn clear(&mut self) {
        self.entries = FxMap::default();
        self.prune_dead();
    }

    /// Drop entries and stats belonging to dropped interpreters (`CODE-11`).
    fn prune_dead(&mut self) {
        let before = self.live.len();
        self.live.retain(|_, w| w.strong_count() > 0);
        if self.live.len() != before {
            self.entries.retain(|k, _| self.live.contains_key(&k.uid));
            self.stats.retain(|(uid, _), _| self.live.contains_key(uid));
            self.release_empty_maps();
        }
    }

    fn release_empty_maps(&mut self) {
        if self.entries.is_empty() && self.entries.capacity() > 0 {
            self.entries = FxMap::default();
        }
        if self.stats.is_empty() && self.stats.capacity() > 0 {
            self.stats = FxMap::default();
        }
        if self.live.is_empty() && self.live.capacity() > 0 {
            self.live = FxMap::default();
        }
    }

    /// Poll `cache_mem::epoch()` (one relaxed load); when Stage 1 pressure
    /// advanced it, clear the table and release its bucket allocation.
    #[inline]
    fn sync_epoch(&mut self) {
        let cur = cache_mem::epoch();
        if self.epoch != cur {
            self.epoch = cur;
            self.clear();
        }
    }
}

thread_local! {
    static TABLE: RefCell<Table> = RefCell::new(Table::new());
}

/// Evict all memo entries and probation stats belonging to a dropped
/// interpreter (`Drop for Interp`), also pruning any other dead interpreters
/// cached on this thread. Safe during TLS teardown (`try_with`).
pub(crate) fn evict(uid: u64) {
    let _ = TABLE.try_with(|t| {
        if let Ok(mut guard) = t.try_borrow_mut() {
            let t = &mut *guard;
            t.live.remove(&uid);
            t.live.retain(|_, w| w.strong_count() > 0);
            t.entries.retain(|k, _| k.uid != uid && t.live.contains_key(&k.uid));
            t.stats.retain(|(u, _), _| *u != uid && t.live.contains_key(u));
            t.release_empty_maps();
        }
    });
}

/// Process-wide `cache_mem` epoch/shrink state is shared across unit tests in
/// `tlx-eval`; serialize epoch/shrink tests on this lock.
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
/// definition never reaches `lookup`, so `cache_mem::epoch()` is polled here
/// too: otherwise a populated table could be kept for the rest of the run
/// once every definition that filled it is disabled.
#[inline]
pub(crate) fn is_disabled(uid: u64, def: DefId) -> bool {
    TABLE.with(|t| {
        let mut t = t.borrow_mut();
        t.sync_epoch();
        let Some(&(lookups, hits)) = t.stats.get(&(uid, def)) else {
            return false;
        };
        lookups >= PROBATION && (hits as u64) * (MIN_HIT_RATIO as u64) < lookups as u64
    })
}

/// Probe the memo table with borrowed arguments (zero allocation on hit).
fn lookup(uid: u64, live: &Arc<()>, def: DefId, keep_lazy: bool, args: &[&Value]) -> Lookup {
    TABLE.with(|t| {
        let mut t = t.borrow_mut();
        t.sync_epoch();
        let (lookups, hits) = *t.stats.get(&(uid, def)).unwrap_or(&(0, 0));
        if lookups >= PROBATION && (hits as u64) * (MIN_HIT_RATIO as u64) < lookups as u64 {
            return Lookup::Disabled;
        }
        if !t.live.contains_key(&uid) {
            t.prune_dead();
            t.live.insert(uid, Arc::downgrade(live));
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

/// Record a computed value for `(uid, def, keep_lazy, args)` if it passes
/// `small` (including `LazyFcn` and `LazySet` values). Enforces pressure epoch
/// eviction even when `v` is rejected as oversized.
fn insert(uid: u64, live: &Arc<()>, def: DefId, keep_lazy: bool, args: Vec<Value>, v: &Value) {
    let mut budget = MAX_VALUE_NODES;
    let admissible = small(v, &mut budget);
    TABLE.with(|t| {
        let mut t = t.borrow_mut();
        t.sync_epoch();
        if t.live.len() > 1 || !t.live.contains_key(&uid) {
            t.prune_dead();
        }
        if !admissible {
            return;
        }
        t.live.entry(uid).or_insert_with(|| Arc::downgrade(live));
        if t.entries.len() >= max_entries() {
            t.clear();
        }
        let was_empty = t.entries.is_empty();
        t.entries.insert(Key { uid, def, keep_lazy, args }, v.clone());
        if was_empty {
            cache_mem::mark_populated();
        }
    });
}

/// Whether builtin `b` is pure, non-combinatorial, and cheap enough to
/// evaluate eagerly as an actual argument of a `def_by_name` `def_memo` call
/// (explicit allowlist: excludes powersets, permutations, Cartesian products,
/// `UNION`, higher-order folds, graph searches, `ENABLED`, temporal ops, and
/// volatile builtins).
pub(crate) fn builtin_is_cheap_actual(b: B) -> bool {
    matches!(
        b,
        B::Eq
            | B::Neq
            | B::In
            | B::NotIn
            | B::Not
            | B::Implies
            | B::Equiv
            | B::Prime
            | B::Domain
            | B::Cup
            | B::Cap
            | B::SetMinus
            | B::SubsetEq
            | B::Boolean
            | B::StringSet
            | B::Nat
            | B::Int
            | B::Plus
            | B::Minus
            | B::Mul
            | B::Pow
            | B::Lt
            | B::Gt
            | B::Le
            | B::Ge
            | B::Div
            | B::Mod
            | B::Neg
            | B::Len
            | B::Concat
            | B::Append
            | B::Head
            | B::Tail
            | B::SubSeq
            | B::IsFiniteSet
            | B::Cardinality
            | B::ColonGt
            | B::AtAt
            | B::Gcd
            | B::EmptyBag
            | B::IsABag
            | B::BagCardinality
            | B::BagIn
            | B::CopiesIn
            | B::BagCup
            | B::BagDiff
            | B::SqSubseteq
            | B::BagToSet
            | B::SetToBag
            | B::IsInjective
    )
}

/// Whether expression node `kind` is syntactically allowed inside a cheap
/// actual argument (excluding quantifiers, `CHOOSE`, filters, arbitrary set
/// maps, function/record sets, function constructions, lambdas, and action /
/// temporal wrappers). Single-binder `DOMAIN` set maps are handled separately
/// by [`Interp::domain_set_map`].
pub(crate) fn expr_kind_is_cheap_actual(kind: &ExprKind) -> bool {
    !matches!(
        kind,
        ExprKind::Quant { .. }
            | ExprKind::QuantUnbounded { .. }
            | ExprKind::TemporalQuant { .. }
            | ExprKind::Choose { .. }
            | ExprKind::SetFilter { .. }
            | ExprKind::SetMap { .. }
            | ExprKind::FnSet { .. }
            | ExprKind::RecordSet { .. }
            | ExprKind::FnConstruct { .. }
            | ExprKind::Lambda { .. }
            | ExprKind::BoxAction { .. }
            | ExprKind::AngleAction { .. }
            | ExprKind::Fairness { .. }
    )
}

impl Interp {
    /// If `e` is a single-binder `SetMap` over `DOMAIN <target>` (such as
    /// `Functions!Range(f) == { f[x] : x \in DOMAIN f }`) with unoverridden
    /// `DOMAIN`, return `(target, body)`.
    pub(crate) fn domain_set_map<'a>(&self, e: &'a Expr) -> Option<(&'a Expr, &'a Expr)> {
        let ExprKind::SetMap { bounds, expr } = &*e.kind else {
            return None;
        };
        if bounds.len() != 1 || self.builtin_override(B::Domain).is_some() {
            return None;
        }
        let target = match &*bounds[0].set.kind {
            ExprKind::Builtin { op: B::Domain, args } | ExprKind::Apply { op: OpRef::Builtin(B::Domain), args } if args.len() == 1 => {
                &args[0]
            }
            _ => return None,
        };
        Some((target, expr))
    }

    /// Whether it is sound and cheap to evaluate `args` eagerly once (with
    /// error deferral) before probing `def_memo` for `d`.
    ///
    /// Under `cx.keep_lazy() && self.def_defer_errors[d]`, eager evaluation is
    /// sound only when every actual argument is mode-invariant
    /// (`is_keep_lazy_invariant_arg`: atomic literal, concrete config constant,
    /// defined non-`Init` state variable, or already-evaluated `Binding::Val`
    /// local), so `call_def_memo_with` never forces a non-trivial argument
    /// under `keep_lazy = true`.
    ///
    /// Definitions with `def_by_name == false` otherwise evaluate arguments
    /// eagerly in both `eval.rs` and `code.rs`. When `def_by_name == true`
    /// (first-order pure constant-level callers of higher-order helpers),
    /// eager evaluation preserves call-by-name semantics only when every
    /// actual is proven non-impure in its live environment (`expr_purity_in`
    /// when `program_has_effects`) and guaranteed terminating and cheap
    /// (`expr_is_cheap_actual`: no recursion, quantifiers, `CHOOSE`, filters,
    /// combinatorial builtins, or uncached function constructions).
    #[inline]
    pub(crate) fn memo_args_safe(&self, d: DefId, args: &[Expr], env: &Env, cx: &Ctx) -> bool {
        if cx.keep_lazy() && self.def_defer_errors[d.idx()] && !args.iter().all(|a| self.is_keep_lazy_invariant_arg(a, env, cx)) {
            return false;
        }
        if !self.def_by_name[d.idx()] {
            return true;
        }
        if self.program_has_effects && args.iter().any(|a| self.expr_purity_in(a, env, cx).is_impure()) {
            return false;
        }
        args.iter().all(|a| self.expr_is_cheap_actual(a, env, cx))
    }

    /// Conservative check whether eagerly evaluating `e` in `(env, cx)` is
    /// guaranteed terminating and cheap (no recursion, quantifiers, `CHOOSE`,
    /// filters, function constructions, combinatorial builtins, higher-order
    /// parameter calls, or lazy/oversized values; permits fully materialized
    /// small cached 0-ary `def_const`s, top-level `lo..hi`, and single-binder
    /// `DOMAIN` set maps such as `Functions!Range`).
    fn expr_is_cheap_actual(&self, e: &Expr, env: &Env, cx: &Ctx) -> bool {
        #[derive(Clone, Copy)]
        struct Flags {
            domain_map: bool,
            dotdot: bool,
        }
        struct Checker<'a> {
            ip: &'a Interp,
            seen: Vec<DefId>,
        }
        impl Checker<'_> {
            fn check_def(&mut self, d: DefId, env: &Env, cx: &Ctx, depth: usize, flags: Flags) -> bool {
                if depth > 16 {
                    return false;
                }
                if let Some(v) = self.ip.def_value.get(&d) {
                    return is_cheap_value(v);
                }
                let t = self.ip.redirect_def(d);
                if let Some(v) = self.ip.def_value.get(&t) {
                    return is_cheap_value(v);
                }
                if let Some(b) = self.ip.prog.defs[t.idx()].builtin {
                    return match self.ip.builtin_override(b) {
                        Some(ov) if ov != t => self.check_def(ov, env, cx, depth + 1, Flags { dotdot: false, ..flags }),
                        _ => self.ip.def_cheap_actual[t.idx()],
                    };
                }
                if self.ip.def_const[t.idx()] {
                    if let Some(res) = self.ip.const_cache[t.idx()].get() {
                        return res.as_ref().is_ok_and(is_cheap_value);
                    }
                }
                let is_let = self.ip.prog.def_is_let(t);
                if is_let || !self.ip.def_pure[t.idx()] {
                    if !self.ip.def_cheap_actual[t.idx()] || self.seen.contains(&t) {
                        return false;
                    }
                    self.seen.push(t);
                    let body_env = if is_let { env } else { &Env::EMPTY };
                    let body_flags = if is_let { flags } else { Flags { dotdot: false, ..flags } };
                    let ok = match &self.ip.prog.defs[t.idx()].kind {
                        DefKind::Op(body) => self.check(body, body_env, cx, depth + 1, body_flags),
                        DefKind::Fn { .. } | DefKind::Pending => false,
                    };
                    self.seen.pop();
                    return ok;
                }
                self.ip.def_cheap_actual[t.idx()]
            }
            fn check_builtin(&mut self, b: B, env: &Env, cx: &Ctx, depth: usize, flags: Flags) -> bool {
                match self.ip.builtin_override(b) {
                    Some(ov) => self.check_def(ov, env, cx, depth + 1, Flags { dotdot: false, ..flags }),
                    None => builtin_is_cheap_actual(b),
                }
            }
            fn check_const(&mut self, c: ConstId, env: &Env, cx: &Ctx, depth: usize, flags: Flags) -> bool {
                match &self.ip.consts[c.idx()] {
                    None => true,
                    Some(ConstVal::Value(v)) => is_cheap_value(v),
                    Some(ConstVal::Def(d) | ConstVal::Op(OpRef::Def(d))) => self.check_def(*d, env, cx, depth, flags),
                    Some(ConstVal::Op(OpRef::Builtin(b))) => self.check_builtin(*b, env, cx, depth, flags),
                    Some(ConstVal::Op(OpRef::Param(_) | OpRef::Const(_)) | ConstVal::Table(_)) => false,
                }
            }
            fn check_local(&self, l: LocalId, env: &Env, cx: &Ctx, depth: usize, flags: Flags) -> bool {
                match env.lookup(l) {
                    None => true,
                    Some(Binding::Val(v)) => is_cheap_value(v),
                    Some(Binding::Name(id, aenv)) => {
                        let mut sub = Checker { ip: self.ip, seen: Vec::new() };
                        sub.check(self.ip.prog.arena_expr(*id), aenv, cx, depth + 1, flags)
                    }
                    Some(Binding::Thunk(t)) => {
                        !t.memo.as_ref().is_some_and(|m| m.any_ok(|v| !is_cheap_value(v))) && {
                            let mut sub = Checker { ip: self.ip, seen: Vec::new() };
                            sub.check(&t.expr, &t.env, cx, depth + 1, flags)
                        }
                    }
                    Some(Binding::Op(_) | Binding::LetCache(_)) => false,
                }
            }
            fn check(&mut self, e: &Expr, env: &Env, cx: &Ctx, depth: usize, flags: Flags) -> bool {
                if depth > 16 {
                    return false;
                }
                if let Some((target, body)) = self.ip.domain_set_map(e) {
                    let inner = Flags { domain_map: false, dotdot: false };
                    return flags.domain_map && self.check(target, env, cx, depth, inner) && self.check(body, env, cx, depth, inner);
                }
                if let ExprKind::Builtin { op: B::DotDot, args } | ExprKind::Apply { op: OpRef::Builtin(B::DotDot), args } = &*e.kind {
                    if flags.dotdot && args.len() == 2 && self.ip.builtin_override(B::DotDot).is_none() {
                        let inner = Flags { dotdot: false, ..flags };
                        return self.check(&args[0], env, cx, depth, inner) && self.check(&args[1], env, cx, depth, inner);
                    }
                }
                if let ExprKind::Builtin { op: B::Prime, args } | ExprKind::Apply { op: OpRef::Builtin(B::Prime), args } = &*e.kind {
                    if args.len() == 1 && self.ip.builtin_override(B::Prime).is_none() {
                        return self.check(&args[0], env, &cx.primed(), depth + 1, flags);
                    }
                }
                if !expr_kind_is_cheap_actual(&e.kind) {
                    return false;
                }
                let here = match &*e.kind {
                    ExprKind::Apply { op, .. } | ExprKind::OpArg(op) => match *op {
                        OpRef::Def(d) => self.check_def(d, env, cx, depth, flags),
                        OpRef::Const(c) => self.check_const(c, env, cx, depth, flags),
                        OpRef::Builtin(b) => self.check_builtin(b, env, cx, depth, flags),
                        OpRef::Param(_) => false,
                    },
                    ExprKind::Builtin { op, .. } => self.check_builtin(*op, env, cx, depth, flags),
                    ExprKind::Const(c) => self.check_const(*c, env, cx, depth, flags),
                    ExprKind::Local(l) => self.check_local(*l, env, cx, depth, flags),
                    ExprKind::At => self.check_local(crate::env::AT, env, cx, depth, flags),
                    ExprKind::Var(v) => cx.var_value(*v).is_none_or(is_cheap_value),
                    ExprKind::InstVar { slot, .. } => cx.var_value(self.ip.inst_var(*slot)).is_none_or(is_cheap_value),
                    _ => true,
                };
                if !here {
                    return false;
                }
                let child_flags = Flags { dotdot: false, ..flags };
                let mut ok = true;
                tlx_sema::visit::children(e, &mut |c| {
                    if ok {
                        ok = self.check(c, env, cx, depth, child_flags);
                    }
                });
                ok
            }
        }
        let mut checker = Checker { ip: self, seen: Vec::new() };
        checker.check(e, env, cx, 0, Flags { domain_map: true, dotdot: true })
    }

    /// Shared memoized call protocol for strictly effect-free, constant-level
    /// operators (`def_memo`) across the AST (`eval.rs`, constant contexts
    /// only) and compiled-`Code` (`code.rs`, constant and non-`Init`
    /// non-paranoid contexts) interpreter tiers.
    ///
    /// Evaluates arguments left to right as borrowed `Cow`s (stack-allocated
    /// for arity `<= 4`, avoiding heap allocation and `Value` clones on cache
    /// hits), pre-defers poisoned arguments and defers non-depth argument
    /// errors via `bind_deferred_err` when `self.def_defer_errors[d]` is set
    /// (bypassing the cache and evaluating in the caller's `cx`), and
    /// probes/populates the thread-local memo table. On a cache miss, the body
    /// runs under a state-detached `Ctx::NONE.lazy(cx.keep_lazy())` so
    /// returned lazy values capture no state buffers.
    pub(crate) fn call_def_memo_with<'a>(
        self: &'a Arc<Self>,
        d: DefId,
        args: &[Expr],
        env: &Env,
        cx: &Ctx<'a>,
        span: Span,
        mut eval_arg: impl FnMut(usize) -> EResult<Cow<'a>>,
    ) -> EResult<Value> {
        const MEMO_INLINE: usize = 4;
        debug_assert!(!cx.is_init());
        let params = &self.prog.defs[d.idx()].params;
        let defer_errors = self.def_defer_errors[d.idx()];
        debug_assert!(!cx.keep_lazy() || !defer_errors || args.iter().all(|a| self.is_keep_lazy_invariant_arg(a, env, cx)));
        let n = params.len();
        let mut inline: [Option<Cow<'a>>; MEMO_INLINE] = [const { None }; MEMO_INLINE];
        let mut heap: Vec<Cow<'a>> = if n > MEMO_INLINE { Vec::with_capacity(n) } else { Vec::new() };
        let mut deferred: Option<Vec<Binding>> = None;
        let push_deferred =
            |deferred: &mut Option<Vec<Binding>>, inline: &mut [Option<Cow<'a>>], heap: &mut Vec<Cow<'a>>, i: usize, b: Binding| {
                let bs = deferred.get_or_insert_with(|| {
                    if n <= MEMO_INLINE {
                        inline[..i].iter_mut().map(|x| Binding::Val(x.take().unwrap().into_owned())).collect()
                    } else {
                        heap.drain(..).map(|x| Binding::Val(x.into_owned())).collect()
                    }
                });
                bs.push(b);
            };
        for i in 0..n {
            if defer_errors {
                if let Some(b) = self.pre_defer_poisoned_arg(&args[i], env, cx) {
                    push_deferred(&mut deferred, &mut inline, &mut heap, i, b);
                    continue;
                }
                if let Some(b) = self.forward_effect_free_thunk(&args[i], env, cx) {
                    match b {
                        Binding::Val(v) => match &mut deferred {
                            Some(bs) => bs.push(Binding::Val(v)),
                            None if n <= MEMO_INLINE => inline[i] = Some(Cow::Own(v)),
                            None => heap.push(Cow::Own(v)),
                        },
                        other => push_deferred(&mut deferred, &mut inline, &mut heap, i, other),
                    }
                    continue;
                }
            }
            match eval_arg(i) {
                Ok(v) => match &mut deferred {
                    Some(bs) => bs.push(Binding::Val(v.into_owned())),
                    None if n <= MEMO_INLINE => inline[i] = Some(v),
                    None => heap.push(v),
                },
                Err(err) if defer_errors && !err.is_non_cacheable_abort() => {
                    let b = self.bind_deferred_err(&args[i], env, cx, err);
                    push_deferred(&mut deferred, &mut inline, &mut heap, i, b);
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
        let res = if keyable_refs(refs) { lookup(self.uid, &self.live_token, d, cx.keep_lazy(), refs) } else { Lookup::Disabled };
        if let Lookup::Hit(v) = res {
            return Ok(self.lazy_handles.reattach_value(self, v));
        }
        let owned: Vec<Value> = if n <= MEMO_INLINE {
            inline[..n].iter_mut().map(|x| x.take().unwrap().into_owned()).collect()
        } else {
            heap.into_iter().map(Cow::into_owned).collect()
        };
        if matches!(res, Lookup::Miss) {
            let env2 = Env::default().bind_all(params.iter().copied().zip(owned.iter().cloned().map(Binding::Val)));
            let pure_cx = Ctx::NONE.lazy(cx.keep_lazy());
            let v = self.def_body(d, &env2, &pure_cx, span)?;
            let stored = self.lazy_handles.detach_value(v.clone());
            insert(self.uid, &self.live_token, d, cx.keep_lazy(), owned, &stored);
            return Ok(v);
        }
        let env2 = Env::default().bind_all(params.iter().copied().zip(owned.into_iter().map(Binding::Val)));
        self.def_body(d, &env2, cx, span)
    }

    /// Whether `d` is eligible for operator-call memoization (`def_memo`).
    #[doc(hidden)]
    pub fn is_memo_def(&self, d: DefId) -> bool {
        self.def_memo[d.idx()]
    }

    /// Thread-local memo `(lookups, hits)` counters for `d` on this
    /// interpreter (reads existing probation stats; zero hot-path overhead).
    #[doc(hidden)]
    pub fn memo_stats(&self, d: DefId) -> (u32, u32) {
        TABLE.with(|t| t.borrow().stats.get(&(self.uid, d)).copied().unwrap_or((0, 0)))
    }

    /// Number of entries currently stored in this thread's memo table for
    /// this interpreter.
    #[doc(hidden)]
    pub fn memo_entry_count(&self) -> usize {
        TABLE.with(|t| t.borrow().entries.keys().filter(|k| k.uid == self.uid).count())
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
        let res = if keyable_refs(refs) { lookup(self.uid, &self.live_token, d, cx.keep_lazy(), refs) } else { Lookup::Disabled };
        if let Lookup::Hit(v) = res {
            return Ok(self.lazy_handles.reattach_value(self, v));
        }
        count_def_eval(cx);
        let v = self.def_body(d, &Env::default(), cx, span)?;
        if matches!(res, Lookup::Miss) {
            let owned: Vec<Value> = refs.iter().map(|r| (*r).clone()).collect();
            let stored = self.lazy_handles.detach_value(v.clone());
            insert(self.uid, &self.live_token, d, cx.keep_lazy(), owned, &stored);
        }
        Ok(v)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::MutexGuard;

    use tlx_sema::hir::{Expr, ExprKind, OpRef, RootSymbol};
    use tlx_sema::Program;
    use tlx_value::LazySet;

    use super::*;

    /// Restores process-wide `cache_mem` pressure state and clears the
    /// thread-local memo table when a test finishes (`CODE-12`).
    struct ResetPressure;

    impl Drop for ResetPressure {
        fn drop(&mut self) {
            TABLE.with(|t| {
                let mut t = t.borrow_mut();
                t.clear();
                t.stats.clear();
            });
            cache_mem::reset_pressure();
        }
    }

    /// Holds the test lock and resets pressure state and the thread-local table.
    fn cache_mem_test() -> (MutexGuard<'static, ()>, ResetPressure) {
        let guard = CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        cache_mem::reset_pressure();
        let _ = cache_mem::shrink();
        cache_mem::reset_pressure();
        TABLE.with(|t| {
            let mut t = t.borrow_mut();
            t.clear();
            t.stats.clear();
            t.epoch = cache_mem::epoch();
        });
        (guard, ResetPressure)
    }

    /// A tuple of `n` integers: `n + 1` nodes.
    fn tuple_of(n: usize) -> Value {
        Value::tuple((0..n as i64).map(Value::Int).collect())
    }

    fn load_spec(body: &str) -> (tlx_testkit::TempDir, Arc<Interp>) {
        let dir = tlx_testkit::TempDir::new("eval_memo");
        let path = dir.write("MemoSpec.tla", &tlx_testkit::module("MemoSpec", body));
        let prog = Program::load(&path, &[]).unwrap_or_else(|e| panic!("{e:?}"));
        let ip = Interp::new(prog, Default::default()).unwrap_or_else(|e| panic!("{e}"));
        (dir, ip)
    }

    fn def_id(ip: &Interp, name: &str) -> DefId {
        match ip.prog.lookup_resolved_root(name) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("missing root def {name}"),
        }
    }

    fn apply_ints(ip: &Arc<Interp>, d: DefId, args: &[i64], cx: &Ctx<'_>) -> Value {
        let exprs = args.iter().map(|&n| Expr::new(ExprKind::Num(n.into()), Default::default())).collect();
        ip.eval(&Expr::new(ExprKind::Apply { op: OpRef::Def(d), args: exprs }, Default::default()), &Env::default(), cx)
            .unwrap_or_else(|e| panic!("{e}"))
    }

    fn stats_of(uid: u64, d: DefId) -> (u32, u32) {
        TABLE.with(|t| t.borrow().stats.get(&(uid, d)).copied().unwrap_or((0, 0)))
    }

    #[test]
    fn pressure_shrink_clears_table_releases_buckets_and_halves_entry_cap() {
        let (_guard, _reset) = cache_mem_test();
        assert_eq!(max_entries(), MAX_ENTRIES);

        let live = Arc::new(());
        let v = tuple_of(100);
        for i in 0..64 {
            insert(1, &live, DefId(i), false, vec![Value::Int(i.into())], &v);
        }
        assert!(cache_mem::has_populated());
        assert_eq!(TABLE.with(|t| t.borrow().entries.len()), 64);

        let key = [Value::Int(0)];
        let refs: Vec<&Value> = key.iter().collect();
        assert!(matches!(lookup(1, &live, DefId(0), false, &refs), Lookup::Hit(_)));

        // Stage 1 pressure advances epoch and halves max_entries.
        assert!(cache_mem::shrink());
        assert_eq!(max_entries(), MAX_ENTRIES / 2);
        assert!(matches!(lookup(1, &live, DefId(0), false, &refs), Lookup::Miss), "post-shrink lookup must miss");
        let (len, cap) = TABLE.with(|t| {
            let t = t.borrow();
            (t.entries.len(), t.entries.capacity())
        });
        assert_eq!((len, cap), (0, 0), "pressure epoch must release hashbrown buckets");

        // Rejected oversized insertion (> MAX_VALUE_NODES) must also enforce pressure epoch.
        insert(1, &live, DefId(0), false, vec![Value::Int(0)], &v);
        assert!(cache_mem::shrink());
        let oversized = tuple_of(MAX_VALUE_NODES + 5);
        insert(1, &live, DefId(99), false, vec![], &oversized);
        let (len, cap) = TABLE.with(|t| {
            let t = t.borrow();
            (t.entries.len(), t.entries.capacity())
        });
        assert_eq!((len, cap), (0, 0), "rejected insert must still clear stale entries");

        // Repeated shrinks halve down to MIN_ENTRIES and reset_pressure restores MAX_ENTRIES.
        for _ in 0..16 {
            cache_mem::mark_populated();
            assert!(cache_mem::shrink());
        }
        assert_eq!(max_entries(), MIN_ENTRIES);
        cache_mem::reset_pressure();
        assert_eq!(max_entries(), MAX_ENTRIES);
    }

    #[test]
    fn disabled_definition_still_enforces_pressure_epoch() {
        let (_guard, _reset) = cache_mem_test();
        let live = Arc::new(());
        let (uid, def) = (7, DefId(0));
        TABLE.with(|t| {
            let mut t = t.borrow_mut();
            t.live.insert(uid, Arc::downgrade(&live));
            t.stats.insert((uid, def), (PROBATION, 0));
        });
        assert!(is_disabled(uid, def), "probation disabled the definition");

        let v = tuple_of(100);
        for i in 1..64 {
            insert(uid, &live, DefId(i), false, vec![Value::Int(i.into())], &v);
        }
        assert!(cache_mem::shrink());
        assert!(is_disabled(uid, def), "the definition stays disabled");
        let (len, cap) = TABLE.with(|t| {
            let t = t.borrow();
            (t.entries.len(), t.entries.capacity())
        });
        assert_eq!((len, cap), (0, 0), "the disabled path released the table and its buckets");
    }

    #[test]
    fn lazy_fcn_and_lazy_set_results_are_memoized_and_cleared_on_shrink() {
        let (_guard, _reset) = cache_mem_test();
        let (_dir, ip) = load_spec(
            r#"EXTENDS Integers
MkLazyFcn(k) == [x \in 1..10 |-> x + k]
MkInfFcn(k) == [x \in Nat |-> x + k]
MkCustomSet(k) == {x \in SUBSET (1..8) : k \in x}
MkSubset(k) == SUBSET (k..(k + 3))
"#,
        );
        let d_fcn = def_id(&ip, "MkLazyFcn");
        let d_inf = def_id(&ip, "MkInfFcn");
        let d_custom = def_id(&ip, "MkCustomSet");
        let d_sub = def_id(&ip, "MkSubset");

        // 1. Finite-domain function kept lazy under keep_lazy = true.
        let lazy_cx = Ctx::NONE.lazy(true);
        let f1 = apply_ints(&ip, d_fcn, &[5], &lazy_cx);
        let f2 = apply_ints(&ip, d_fcn, &[5], &lazy_cx);
        let (Value::LazyFcn(a1), Value::LazyFcn(a2)) = (&f1, &f2) else {
            panic!("expected LazyFcn under keep_lazy, got {f1:?} / {f2:?}");
        };
        assert!(Arc::ptr_eq(a1, a2), "repeated LazyFcn call must hit memo");
        assert_eq!(stats_of(ip.uid, d_fcn), (2, 1));

        // 2. Infinite-domain LazyFcn under default Ctx::NONE.
        let i1 = apply_ints(&ip, d_inf, &[3], &Ctx::NONE);
        let i2 = apply_ints(&ip, d_inf, &[3], &Ctx::NONE);
        let (Value::LazyFcn(ia1), Value::LazyFcn(ia2)) = (&i1, &i2) else {
            panic!("expected LazyFcn for Nat domain, got {i1:?} / {i2:?}");
        };
        assert!(Arc::ptr_eq(ia1, ia2), "repeated infinite-domain LazyFcn call must hit memo");
        assert_eq!(stats_of(ip.uid, d_inf), (2, 1));

        // 3. LazySet::Custom filter set.
        let c1 = apply_ints(&ip, d_custom, &[2], &Ctx::NONE);
        let c2 = apply_ints(&ip, d_custom, &[2], &Ctx::NONE);
        let (Value::LazySet(ca1), Value::LazySet(ca2)) = (&c1, &c2) else {
            panic!("expected LazySet::Custom, got {c1:?} / {c2:?}");
        };
        assert!(matches!(&**ca1, LazySet::Custom(_)));
        assert!(Arc::ptr_eq(ca1, ca2), "repeated LazySet::Custom call must hit memo");
        assert_eq!(stats_of(ip.uid, d_custom), (2, 1));

        // 4. LazySet::Subset.
        let s1 = apply_ints(&ip, d_sub, &[1], &Ctx::NONE);
        let s2 = apply_ints(&ip, d_sub, &[1], &Ctx::NONE);
        let (Value::LazySet(sa1), Value::LazySet(sa2)) = (&s1, &s2) else {
            panic!("expected LazySet::Subset, got {s1:?} / {s2:?}");
        };
        assert!(Arc::ptr_eq(sa1, sa2), "repeated LazySet::Subset call must hit memo");
        assert_eq!(stats_of(ip.uid, d_sub), (2, 1));

        // Pressure shrink clears all cached lazy values on next access.
        assert!(cache_mem::shrink());
        let f3 = apply_ints(&ip, d_fcn, &[5], &lazy_cx);
        let Value::LazyFcn(a3) = &f3 else { panic!("expected LazyFcn") };
        assert!(!Arc::ptr_eq(a1, a3), "post-shrink LazyFcn call must recompute");
        assert_eq!(stats_of(ip.uid, d_fcn), (3, 1));

        let c3 = apply_ints(&ip, d_custom, &[2], &Ctx::NONE);
        let Value::LazySet(ca3) = &c3 else { panic!("expected LazySet") };
        assert!(!Arc::ptr_eq(ca1, ca3), "post-shrink LazySet::Custom call must recompute");
        assert_eq!(stats_of(ip.uid, d_custom), (3, 1));
    }

    #[test]
    fn syntactic_perturbation_invariance_and_primed_memo() {
        let (_guard, _reset) = cache_mem_test();
        let (_dir, ip) = load_spec(
            r#"EXTENDS Integers
VARIABLES x, y
Op1One(n) == [i \in 1..n |-> i * 2]
Op1Zero(n) == [i \in 0..(n - 1) |-> (i + 1) * 2]
Op2(a, b) == [i \in 0..(a - 1) |-> i + b]
Op5(a, b, c, d, e) == <<a + b, b + c, c + d, d + e, a + e>>
PrimedSum == x + y
"#,
        );
        let d1_one = def_id(&ip, "Op1One");
        let d1_zero = def_id(&ip, "Op1Zero");
        let d2 = def_id(&ip, "Op2");
        let d5 = def_id(&ip, "Op5");
        let d_primed = def_id(&ip, "PrimedSum");

        // 1-arg (1..n vs 0..n-1), 2-arg, and 5-arg (> MEMO_INLINE = 4).
        let r1_one = apply_ints(&ip, d1_one, &[4], &Ctx::NONE);
        assert_eq!(apply_ints(&ip, d1_one, &[4], &Ctx::NONE), r1_one);
        assert_eq!(stats_of(ip.uid, d1_one), (2, 1));

        let r1_zero = apply_ints(&ip, d1_zero, &[4], &Ctx::NONE);
        assert_eq!(apply_ints(&ip, d1_zero, &[4], &Ctx::NONE), r1_zero);
        assert_eq!(stats_of(ip.uid, d1_zero), (2, 1));

        let r2 = apply_ints(&ip, d2, &[4, 10], &Ctx::NONE);
        assert_eq!(apply_ints(&ip, d2, &[4, 10], &Ctx::NONE), r2);
        assert_eq!(stats_of(ip.uid, d2), (2, 1));

        let r5 = apply_ints(&ip, d5, &[1, 2, 3, 4, 5], &Ctx::NONE);
        assert_eq!(apply_ints(&ip, d5, &[1, 2, 3, 4, 5], &Ctx::NONE), r5);
        assert_eq!(stats_of(ip.uid, d5), (2, 1));

        // Primed state-cacheable call (call_primed_def_memo).
        let vars: Vec<VarId> = (0..ip.prog.vars.len() as u32).map(VarId).collect();
        let s0 = vec![Value::Int(0), Value::Int(0)];
        let s1 = vec![Some(Value::Int(10)), Some(Value::Int(32))];
        let cx = Ctx::action(&s0, &s1, 0).primed();
        let p1 = ip.call_primed_def_memo(d_primed, &vars, &s1, &cx, Default::default()).unwrap();
        let p2 = ip.call_primed_def_memo(d_primed, &vars, &s1, &cx, Default::default()).unwrap();
        assert_eq!(p1, Value::Int(42));
        assert_eq!(p2, Value::Int(42));
        assert_eq!(stats_of(ip.uid, d_primed), (2, 1));

        // Pressure shrink clears every arity and primed memo entry.
        assert!(cache_mem::shrink());
        assert_eq!(apply_ints(&ip, d1_one, &[4], &Ctx::NONE), r1_one);
        assert_eq!(stats_of(ip.uid, d1_one), (3, 1));
        assert_eq!(apply_ints(&ip, d1_zero, &[4], &Ctx::NONE), r1_zero);
        assert_eq!(stats_of(ip.uid, d1_zero), (3, 1));
        assert_eq!(apply_ints(&ip, d2, &[4, 10], &Ctx::NONE), r2);
        assert_eq!(stats_of(ip.uid, d2), (3, 1));
        assert_eq!(apply_ints(&ip, d5, &[1, 2, 3, 4, 5], &Ctx::NONE), r5);
        assert_eq!(stats_of(ip.uid, d5), (3, 1));
        let p3 = ip.call_primed_def_memo(d_primed, &vars, &s1, &cx, Default::default()).unwrap();
        assert_eq!(p3, Value::Int(42));
        assert_eq!(stats_of(ip.uid, d_primed), (3, 1));
    }

    #[test]
    fn hash_repr_distinguishes_fcn_dom_witness() {
        let pairs: Arc<[(Value, Value)]> = Arc::from([(Value::Int(2), Value::Int(10)), (Value::Int(3), Value::Int(20))]);
        let enumerated = Value::Fcn(pairs.clone(), tlx_value::FcnDom::Enumerated);
        let interval = Value::Fcn(pairs, tlx_value::FcnDom::Interval);
        assert!(!same(&enumerated, &interval));

        let hash_of = |v: &Value| {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            hash_repr(v, &mut h);
            h.finish()
        };
        assert_ne!(hash_of(&enumerated), hash_of(&interval), "FcnDom must participate in hash_repr");
    }

    #[test]
    fn large_interval_args_still_memoize_in_unlimited_eval() {
        let (_guard, _reset) = cache_mem_test();
        let (_dir, ip) = load_spec(
            r#"EXTENDS Integers, FiniteSets
RECURSIVE Fib(_, _)
Fib(i, S) == IF i <= 1 THEN Cardinality(S) ELSE Fib(i - 1, 1..65537) + Fib(i - 2, 1..65537)
A == Fib(16, 1..65537)
"#,
        );
        let fib = def_id(&ip, "Fib");
        let a_def = def_id(&ip, "A");
        let val = apply_ints(&ip, a_def, &[], &Ctx::NONE);
        assert_eq!(val, Value::Int(1597 * 65537));
        let (lookups, hits) = stats_of(ip.uid, fib);
        assert!(lookups > 0 && hits > 0, "large compact interval keys must remain memoizable, got lookups={lookups}, hits={hits}");
        assert_eq!((lookups, hits), (31, 14));
        // The separate cheap-argument check still rejects large intervals.
        assert!(!is_cheap_value(&Value::Interval(1, 65_537)));
    }

    #[test]
    fn drop_evicts_memo_table_and_weak_prunes_dead_interpreters_across_threads() {
        let (_guard, _reset) = cache_mem_test();
        let (_dir1, ip1) = load_spec("EXTENDS Integers\nF(n) == n + 1\n");
        let uid1 = ip1.uid;
        let d1 = def_id(&ip1, "F");
        assert_eq!(apply_ints(&ip1, d1, &[5], &Ctx::NONE), Value::Int(6));
        assert!(ip1.memo_entry_count() > 0);
        drop(ip1);
        TABLE.with(|t| {
            let t = t.borrow();
            assert!(!t.entries.keys().any(|k| k.uid == uid1), "Drop for Interp must evict memo entries");
            assert!(!t.stats.keys().any(|(u, _)| *u == uid1), "Drop for Interp must evict memo stats");
        });

        // Cross-thread pruning: a dead interpreter's token is pruned when another interpreter uses `TABLE`.
        let dead_token = Arc::new(());
        let dead_uid = 999_991;
        insert(dead_uid, &dead_token, DefId(0), false, vec![Value::Int(1)], &Value::Int(2));
        assert!(TABLE.with(|t| t.borrow().entries.keys().any(|k| k.uid == dead_uid)));
        drop(dead_token);
        let live_token = Arc::new(());
        insert(999_992, &live_token, DefId(0), false, vec![Value::Int(1)], &Value::Int(3));
        TABLE.with(|t| {
            let t = t.borrow();
            assert!(!t.entries.keys().any(|k| k.uid == dead_uid), "dead Weak<()> entry must be pruned on next insert");
            assert!(t.entries.keys().any(|k| k.uid == 999_992));
        });
    }
}

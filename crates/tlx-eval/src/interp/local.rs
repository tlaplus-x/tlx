//! Per-thread copies of constant values.
//!
//! Constants (CONSTANT values, cfg-assigned definitions and cached
//! constant-level definitions) are read all the time by every worker. Cloning
//! a shared compound value touches its reference count, and with several
//! workers that cache line bounces between cores. Each thread therefore
//! reads constants from its own deep copy (separate reference counts).

use std::cell::RefCell;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Weak};

use tlx_runtime::cache_mem;
use tlx_sema::hir::{DefKind, ExceptKey, Expr, ExprKind};
use tlx_value::{Sym, Value};

/// Source of unique interpreter ids (keys of the per-thread tables; unlike
/// addresses they are never reused).
static NEXT_UID: AtomicU64 = AtomicU64::new(1);

pub(crate) fn fresh_uid() -> u64 {
    NEXT_UID.fetch_add(1, Ordering::Relaxed)
}

/// Which table of an interpreter a constant lives in.
#[derive(Clone, Copy)]
pub(crate) enum Slot {
    /// `ConstId` index.
    Const(usize),
    /// `DefId` index (cfg-assigned or cached constant-level definition).
    Def(usize),
    /// Enumerated closed constant domain of a bound variable
    /// (`Interp::bound_elems`).
    Bound(usize),
    /// Value of a closed constant expression (`code::Node::Hoist`,
    /// `code::Node::Shared`).
    Hoist(usize),
}

#[derive(Default)]
struct Tables {
    consts: Vec<Option<Value>>,
    defs: Vec<Option<Value>>,
    bounds: Vec<Option<Value>>,
    hoisted: Vec<Option<Value>>,
}

impl Tables {
    fn slot(&mut self, s: Slot) -> &mut Option<Value> {
        let (v, i) = match s {
            Slot::Const(i) => (&mut self.consts, i),
            Slot::Def(i) => (&mut self.defs, i),
            Slot::Bound(i) => (&mut self.bounds, i),
            Slot::Hoist(i) => (&mut self.hoisted, i),
        };
        if v.len() <= i {
            v.resize(i + 1, None);
        }
        &mut v[i]
    }
}

/// Interpreters with tables on this thread (few: usually one).
const MAX_INTERPS: usize = 4;

struct LocalState {
    epoch: u64,
    entries: Vec<(u64, Weak<()>, Tables)>,
}

impl LocalState {
    fn new() -> Self {
        Self { epoch: cache_mem::epoch(), entries: Vec::new() }
    }

    #[inline]
    fn sync_epoch(&mut self) {
        let cur = cache_mem::epoch();
        if self.epoch != cur {
            self.epoch = cur;
            self.entries = Vec::new();
        }
    }

    fn prune_dead(&mut self) {
        self.entries.retain(|(_, live, _)| live.strong_count() > 0);
        if self.entries.is_empty() && self.entries.capacity() > 0 {
            self.entries = Vec::new();
        }
    }
}

thread_local! {
    static LOCAL: RefCell<LocalState> = RefCell::new(LocalState::new());
}

/// This thread's copy of the constant in `slot` of interpreter `uid`;
/// `shared` gives the shared value on first use (errors are not kept).
#[inline]
pub(crate) fn get<E>(uid: u64, live: &Arc<()>, slot: Slot, shared: impl FnOnce() -> Result<Value, E>) -> Result<Value, E> {
    if let Some(v) = peek(uid, slot) {
        return Ok(v);
    }
    // Not under the borrow: computing the shared value may read constants.
    let v = shared()?;
    let mut budget = COPY_BUDGET;
    let copy = deep_copy(&v, &mut budget);
    put(uid, live, slot, copy.clone());
    Ok(copy)
}

/// This thread's value in `slot` of interpreter `uid`, if set.
#[inline]
pub(crate) fn peek(uid: u64, slot: Slot) -> Option<Value> {
    LOCAL.with(|l| {
        let mut l = l.borrow_mut();
        l.sync_epoch();
        let t = l.entries.iter_mut().find(|(u, _, _)| *u == uid)?;
        t.2.slot(slot).clone()
    })
}

/// Set this thread's value in `slot` of interpreter `uid` (computed by this
/// thread: not copied).
pub(crate) fn put(uid: u64, live: &Arc<()>, slot: Slot, v: Value) {
    LOCAL.with(|l| {
        let mut l = l.borrow_mut();
        l.sync_epoch();
        let i = match l.entries.iter().position(|(u, _, _)| *u == uid) {
            Some(i) => i,
            None => {
                l.prune_dead();
                let was_empty = l.entries.is_empty();
                if l.entries.len() == MAX_INTERPS {
                    l.entries.remove(0);
                }
                l.entries.push((uid, Arc::downgrade(live), Tables::default()));
                if was_empty {
                    cache_mem::mark_populated();
                }
                l.entries.len() - 1
            }
        };
        *l.entries[i].2.slot(slot) = Some(v);
    });
}

/// Remove this thread's cached constant tables for a dropped interpreter
/// (`Drop for Interp`). Safe during TLS teardown (`try_with`).
pub(crate) fn evict(uid: u64) {
    let _ = LOCAL.try_with(|l| {
        if let Ok(mut l) = l.try_borrow_mut() {
            l.entries.retain(|(u, live, _)| *u != uid && live.strong_count() > 0);
            if l.entries.is_empty() && l.entries.capacity() > 0 {
                l.entries = Vec::new();
            }
        }
    });
}

/// A map keyed by addresses.
pub(crate) type AddrMap<T> = std::collections::HashMap<usize, T, tlx_base::hash::IntegerBuildHasher>;

/// The symbols of the string literals, field names and record fields of a
/// program, keyed by the address of their text (interning the text again
/// on every evaluation hashes and compares it).
#[derive(Default)]
pub(crate) struct SymTable(AddrMap<Sym>);

impl SymTable {
    pub(crate) fn new(prog: &tlx_sema::Program) -> SymTable {
        let mut t = SymTable::default();
        for def in &prog.defs {
            match &def.kind {
                DefKind::Op(e) => t.add_expr(e),
                DefKind::Fn { bounds, body } => {
                    for b in bounds {
                        t.add_expr(&b.set);
                    }
                    t.add_expr(body);
                }
                DefKind::Pending => {}
            }
        }
        for a in &prog.assumes {
            t.add_expr(&a.expr);
        }
        t
    }

    fn add(&mut self, s: &Arc<str>) {
        self.0.insert(key(s), Sym::new(s));
    }

    fn add_expr(&mut self, e: &Expr) {
        match &*e.kind {
            ExprKind::Str(s) | ExprKind::Field { field: s, .. } => self.add(s),
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
                for (n, _) in fs {
                    self.add(n);
                }
            }
            ExprKind::Except { updates, .. } => {
                for (keys, _) in updates {
                    for k in keys {
                        if let ExceptKey::Field(f) = k {
                            self.add(f);
                        }
                    }
                }
            }
            _ => {}
        }
        tlx_sema::visit::children(e, &mut |c| self.add_expr(c));
    }

    /// The symbol of `s`.
    #[inline]
    pub(crate) fn get(&self, s: &Arc<str>) -> Sym {
        match self.0.get(&key(s)) {
            Some(&sym) => sym,
            None => Sym::new(s),
        }
    }
}

fn key(s: &Arc<str>) -> usize {
    Arc::as_ptr(s) as *const u8 as usize
}

/// Nodes copied per constant at most (larger constants share the rest).
const COPY_BUDGET: usize = 1 << 16;

/// A copy of `v` with fresh reference counts (up to `budget` nodes; lazy
/// values stay shared).
fn deep_copy(v: &Value, budget: &mut usize) -> Value {
    if *budget == 0 {
        return v.clone();
    }
    *budget -= 1;
    match v {
        Value::Set(es) => Value::Set(es.iter().map(|e| deep_copy(e, budget)).collect::<Arc<[Value]>>()),
        Value::Tuple(es) => Value::Tuple(es.iter().map(|e| deep_copy(e, budget)).collect::<Arc<[Value]>>()),
        Value::Record(fs) => Value::Record(fs.iter().map(|(k, e)| (*k, deep_copy(e, budget))).collect::<Arc<[_]>>()),
        Value::Fcn(ps, d) => Value::Fcn(ps.iter().map(|(k, e)| (deep_copy(k, budget), deep_copy(e, budget))).collect::<Arc<[_]>>(), *d),
        _ => v.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_cache_clears_on_shrink_and_prunes_dead_tokens() {
        let _lock = crate::memo::CACHE_MEM_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        struct ResetPressure;
        impl Drop for ResetPressure {
            fn drop(&mut self) {
                cache_mem::reset_pressure();
            }
        }
        let _reset = ResetPressure;
        cache_mem::reset_pressure();

        let dead_live = Arc::new(());
        let uid1 = fresh_uid();
        put(uid1, &dead_live, Slot::Const(0), Value::Int(11));
        assert_eq!(peek(uid1, Slot::Const(0)), Some(Value::Int(11)));

        // Stage 1 memory pressure clears `LOCAL` on next access.
        assert!(cache_mem::shrink());
        assert_eq!(peek(uid1, Slot::Const(0)), None);

        // Re-insert, drop the owner's live token, and verify dead entry is pruned on next insert.
        put(uid1, &dead_live, Slot::Const(0), Value::Int(22));
        drop(dead_live);
        let live2 = Arc::new(());
        let uid2 = fresh_uid();
        put(uid2, &live2, Slot::Const(0), Value::Int(33));
        LOCAL.with(|l| {
            let l = l.borrow();
            assert!(!l.entries.iter().any(|(u, _, _)| *u == uid1), "dropped live_token must be pruned");
            assert!(l.entries.iter().any(|(u, _, _)| *u == uid2));
        });
        evict(uid2);
        LOCAL.with(|l| assert!(l.borrow().entries.is_empty()));
    }
}

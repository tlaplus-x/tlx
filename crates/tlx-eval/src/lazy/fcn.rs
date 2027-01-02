//! Lazy function values (`LambdaFcn`, `RecursiveFcn`) and cycle-free
//! `const_lazy_cache` templates (`ConstLazyFcn`, `ConstLazyEntry`).

use std::cell::RefCell;
use std::fmt;
use std::sync::{Arc, Weak};

use tlx_sema::hir::*;
use tlx_value::{ops, LazyFcn, Value, ValueError};

use crate::env::{let_cache_key, Binding, Env, LetCell, LetFrameBlock, LetScope};
use crate::error::{EResult, EvalError};
use crate::eval::{fn_domain, Ctx, Snap};
use crate::interp::Interp;

use super::memo::LazyMemo;
use super::{verr, InterpRef};

/// Cycle-free template stored in `Interp::const_lazy_cache` for a constant
/// `kept` [`LambdaFcn`]. Holds zero `Arc<Interp>` handles while sharing
/// `memo: Arc<LazyMemo>` across every materialized `LambdaFcn` so dropping
/// the last external `Arc<Interp>` tears down the interpreter immediately.
pub(crate) struct ConstLazyFcn {
    bounds: Vec<Bound>,
    body: Expr,
    domain: Value,
    env: Env,
    snap: Snap,
    pub(super) memo: Arc<LazyMemo>,
}

thread_local! {
    /// Most recently constructed cycle-free `kept` [`LambdaFcn`] wrapper on
    /// this thread (held weakly so it never extends any lifetime). Holding a
    /// `Weak<LambdaFcn>` to the wrapper itself guarantees `upgrade()` succeeds
    /// only while that exact wrapper allocation is still live, preventing
    /// allocator-reuse ABA aliasing (`CODE-11`).
    static LAST_CYCLE_FREE_KEPT_FCN: RefCell<Option<Weak<LambdaFcn>>> = const { RefCell::new(None) };
}

/// Cycle-free cache entry stored in `Interp::const_lazy_cache`.
///
/// Every variant is structurally guaranteed to retain zero strong
/// `Arc<Interp>` handles so dropping the last external `Arc<Interp>` always
/// tears down the interpreter and its caches immediately.
pub(crate) enum ConstLazyEntry {
    /// A value with `!v.has_lazy_callable()`.
    Plain(Value),
    /// A cycle-free constant `kept` `LambdaFcn` template whose `domain`,
    /// `env`, `snap`, and `LazyMemo` entries hold zero lazy callables.
    LazyFcn(Arc<ConstLazyFcn>),
    /// A constant-level non-depth evaluation error.
    Err(EvalError),
    /// Result may contain a strong `Arc<Interp>` (e.g. an infinite-domain
    /// `LambdaFcn`, `FilterSet`, or a closure capturing one); omit caching on
    /// `Interp` to prevent ownership cycles.
    Uncacheable,
}

impl ConstLazyEntry {
    pub(crate) fn from_result(res: &EResult<Value>) -> Self {
        match res {
            Ok(v) if !v.has_lazy_callable() => Self::Plain(v.clone()),
            Ok(Value::LazyFcn(f)) => match matching_cycle_free_kept_fcn(f) {
                Some(tmpl) => {
                    tmpl.memo.forbid_lazy_callables();
                    Self::LazyFcn(tmpl)
                }
                None => Self::Uncacheable,
            },
            Ok(_) => Self::Uncacheable,
            Err(e) => Self::Err(e.clone()),
        }
    }

    pub(crate) fn to_result(&self, ip: &Arc<Interp>) -> Option<EResult<Value>> {
        match self {
            Self::Plain(v) => Some(Ok(v.clone())),
            Self::LazyFcn(tmpl) => {
                let fcn = LambdaFcn::from_const_template(ip.clone(), tmpl);
                Some(Ok(Value::LazyFcn(fcn)))
            }
            Self::Err(e) => Some(Err(e.clone())),
            Self::Uncacheable => None,
        }
    }
}

fn matching_cycle_free_kept_fcn(f: &Arc<dyn LazyFcn>) -> Option<Arc<ConstLazyFcn>> {
    LAST_CYCLE_FREE_KEPT_FCN.with(|slot| {
        let cand: Arc<LambdaFcn> = slot.borrow().as_ref()?.upgrade()?;
        // Both `cand` and `f` are live strong `Arc`s here; their data pointers
        // match iff they refer to the exact same `LambdaFcn` allocation.
        let same = std::ptr::eq(Arc::as_ptr(&cand) as *const (), Arc::as_ptr(f) as *const ());
        same.then(|| cand.const_template.clone()).flatten()
    })
}

/// `[x \in S |-> body]` with an infinite domain (or kept lazy under `KeepLazy`).
///
/// External instances hold `InterpRef::Strong(Arc<Interp>)`; copies stored in
/// `Interp`-owned caches or registers are cloned selectively with
/// `InterpRef::Weak(Weak<Interp>)` via `Interp::lazy_handles` (`CODE-12`,
/// `CODE-15`).
pub(crate) struct LambdaFcn {
    ip: InterpRef,
    bounds: Vec<Bound>,
    body: Expr,
    domain: Value,
    env: Env,
    snap: Snap,
    /// Lazy only because of KeepLazy (the domain is enumerable).
    kept: bool,
    /// Values of the points applied so far (kept-lazy functions only: one
    /// may be applied repeatedly, e.g. a row computed by a memoized
    /// recursive function; TLC re-evaluates the point each time).
    memo: Arc<LazyMemo>,
    /// Cycle-free [`ConstLazyFcn`] template when this wrapper holds no lazy
    /// callables in its domain, environment, or snapshot.
    const_template: Option<Arc<ConstLazyFcn>>,
}

impl LambdaFcn {
    /// `[x \in domain |-> body]`; `kept`: the domain is enumerable and the
    /// function is lazy only because it is constructed under KeepLazy.
    pub(crate) fn new(ip: Arc<Interp>, bounds: Vec<Bound>, body: Expr, domain: Value, env: Env, cx: &Ctx, kept: bool) -> Arc<LambdaFcn> {
        let snap = Snap::of(cx);
        let memo = Arc::new(LazyMemo::new());
        let tmpl = if kept && !domain.has_lazy_callable() && !env.has_lazy_callable() && !snap.has_lazy_callable() {
            Some(Arc::new(ConstLazyFcn {
                bounds: bounds.clone(),
                body: body.clone(),
                domain: domain.clone(),
                env: env.clone(),
                snap: snap.clone(),
                memo: memo.clone(),
            }))
        } else {
            None
        };
        let is_cycle_free = tmpl.is_some();
        let fcn = Arc::new(LambdaFcn {
            ip: InterpRef::Strong(Arc::clone(&ip)),
            bounds,
            body,
            domain,
            env,
            snap,
            kept,
            memo,
            const_template: tmpl,
        });
        ip.lazy_handles.register_lambda(&fcn);
        LAST_CYCLE_FREE_KEPT_FCN.with(|slot| {
            *slot.borrow_mut() = is_cycle_free.then(|| Arc::downgrade(&fcn));
        });
        fcn
    }

    fn from_const_template(ip: Arc<Interp>, tmpl: &Arc<ConstLazyFcn>) -> Arc<LambdaFcn> {
        let fcn = Arc::new(LambdaFcn {
            ip: InterpRef::Strong(Arc::clone(&ip)),
            bounds: tmpl.bounds.clone(),
            body: tmpl.body.clone(),
            domain: tmpl.domain.clone(),
            env: tmpl.env.clone(),
            snap: tmpl.snap.clone(),
            kept: true,
            memo: tmpl.memo.clone(),
            const_template: Some(tmpl.clone()),
        });
        ip.lazy_handles.register_lambda(&fcn);
        LAST_CYCLE_FREE_KEPT_FCN.with(|slot| *slot.borrow_mut() = Some(Arc::downgrade(&fcn)));
        fcn
    }

    pub(super) fn interp_ref(&self) -> &InterpRef {
        &self.ip
    }

    pub(super) fn domain_ref(&self) -> &Value {
        &self.domain
    }

    pub(super) fn env_ref(&self) -> &Env {
        &self.env
    }

    pub(super) fn snap_ref(&self) -> &Snap {
        &self.snap
    }

    pub(super) fn clone_with_ref(&self, ip: InterpRef, domain: Value, env: Env, snap: Snap) -> Arc<LambdaFcn> {
        Arc::new(LambdaFcn {
            ip,
            bounds: self.bounds.clone(),
            body: self.body.clone(),
            domain,
            env,
            snap,
            kept: self.kept,
            memo: Arc::clone(&self.memo),
            const_template: self.const_template.clone(),
        })
    }

    fn interp(&self) -> tlx_value::Result<Arc<Interp>> {
        self.ip.upgrade("lazy function")
    }
}

impl fmt::Debug for LambdaFcn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[x \\in {} |-> ...]", self.domain)
    }
}

impl LazyFcn for LambdaFcn {
    fn apply(&self, arg: &Value) -> tlx_value::Result<Value> {
        self.apply_with_lazy(arg, false)
    }

    fn apply_with_lazy(&self, arg: &Value, keep_lazy: bool) -> tlx_value::Result<Value> {
        let _depth = crate::depth::Guard::enter(self.body.span).map_err(verr)?;
        if !ops::member(arg, &self.domain)? {
            return Err(ValueError::new(format!("Attempted to apply function to argument {arg}, which is not in its domain.")));
        }
        if self.kept {
            if let Some(res) = self.memo.get(arg, keep_lazy)? {
                return match res {
                    Ok(v) if v.has_lazy_callable() => {
                        let ip = self.interp()?;
                        Ok(ip.lazy_handles.reattach_value(&ip, v))
                    }
                    other => other,
                };
            }
        }
        let ip = self.interp()?;
        let env = ip.bind_fn_args(&self.bounds, arg, &self.env).map_err(verr)?;
        let cx = self.snap.ctx().lazy(keep_lazy);
        let res = ip.eval(&self.body, &env, &cx);
        if self.kept {
            match &res {
                Ok(v) => {
                    let stored_arg = ip.lazy_handles.detach_value(arg.clone());
                    let stored_val = ip.lazy_handles.detach_value(v.clone());
                    self.memo.insert(&ip, &self.body, &self.env, &self.snap, stored_arg, keep_lazy, Ok(stored_val))?;
                }
                Err(e) if !e.is_non_cacheable_abort() && !self.memo.sensitive(&ip, &self.body, &self.env) => {
                    let stored_arg = ip.lazy_handles.detach_value(arg.clone());
                    self.memo.insert(&ip, &self.body, &self.env, &self.snap, stored_arg, keep_lazy, Err(verr(e.clone())))?;
                }
                Err(_) => {}
            }
        }
        res.map_err(verr)
    }

    fn domain(&self) -> tlx_value::Result<Value> {
        Ok(self.domain.clone())
    }

    fn kept_lazy(&self) -> bool {
        self.kept
    }

    fn materialize_in_fingerprint(&self) -> bool {
        self.kept || ops::is_plain_fcn_domain(&self.domain)
    }
}

/// A recursive function definition `f[x \in S] == body` (memoized).
///
/// External instances hold `InterpRef::Strong(Arc<Interp>)`; copies stored in
/// `Interp`-owned caches or registers are cloned selectively with
/// `InterpRef::Weak(Weak<Interp>)` via `Interp::lazy_handles`.
pub(crate) struct RecursiveFcn {
    ip: InterpRef,
    def: DefId,
    bounds: Vec<Bound>,
    pub(super) body: Expr,
    domain: Value,
    /// Whether materializing the domain into a concrete function for
    /// fingerprinting wraps body errors in `FingerprintException` (plain
    /// reducible domains and their Cartesian products).
    plain: bool,
    /// The environment of the definition, without the value cache of `f`
    /// if `f` is a LET definition (`rebind`): that cache holds this
    /// function, which would then hold itself and never be freed (with its
    /// memo and the state it was made in, once per evaluation of the LET).
    pub(super) env: Env,
    /// Whether the body sees `f` through a LET cache, bound to this
    /// function (`me`) for each evaluation of the body instead.
    rebind: bool,
    me: Weak<RecursiveFcn>,
    pub(super) snap: Snap,
    pub(super) memo: Arc<LazyMemo>,
}

impl RecursiveFcn {
    pub(crate) fn new(ip: Arc<Interp>, def: DefId, bounds: Vec<Bound>, body: Expr, env: Env, cx: &Ctx) -> EResult<Arc<RecursiveFcn>> {
        let sets = ip.bound_sets(&bounds, &env, cx)?;
        let plain = sets.iter().all(ops::is_plain_fcn_domain);
        let domain = fn_domain(sets)?;
        let snap = Snap::of(&cx.lazy(false));
        let (env, rebind) = match env.without(let_cache_key(def)) {
            Some(env) => (env, true),
            None => (env, false),
        };
        let memo = Arc::new(LazyMemo::new());
        let fcn = Arc::new_cyclic(|me| RecursiveFcn {
            ip: InterpRef::Strong(Arc::clone(&ip)),
            def,
            bounds,
            body,
            domain,
            plain,
            env,
            rebind,
            me: me.clone(),
            snap,
            memo,
        });
        ip.lazy_handles.register_recursive(&fcn);
        Ok(fcn)
    }

    pub(super) fn interp_ref(&self) -> &InterpRef {
        &self.ip
    }

    pub(super) fn domain_ref(&self) -> &Value {
        &self.domain
    }

    pub(super) fn clone_with_ref(&self, ip: InterpRef, domain: Value, env: Env, snap: Snap) -> Arc<RecursiveFcn> {
        Arc::new_cyclic(|me| RecursiveFcn {
            ip,
            def: self.def,
            bounds: self.bounds.clone(),
            body: self.body.clone(),
            domain,
            plain: self.plain,
            env,
            rebind: self.rebind,
            me: me.clone(),
            snap,
            memo: Arc::clone(&self.memo),
        })
    }

    fn interp(&self) -> tlx_value::Result<Arc<Interp>> {
        self.ip.upgrade("recursive function")
    }
}

impl fmt::Debug for RecursiveFcn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Ok(ip) = self.ip.upgrade("recursive function") {
            write!(f, "{}[x \\in {}]", ip.prog.defs[self.def.idx()].name, self.domain)
        } else {
            write!(f, "<dropped-interp-fn>[x \\in {}]", self.domain)
        }
    }
}

impl LazyFcn for RecursiveFcn {
    fn apply(&self, arg: &Value) -> tlx_value::Result<Value> {
        self.apply_with_lazy(arg, false)
    }

    fn apply_with_lazy(&self, arg: &Value, keep_lazy: bool) -> tlx_value::Result<Value> {
        let _depth = crate::depth::Guard::enter(self.body.span).map_err(verr)?;
        if let Some(res) = self.memo.get(arg, keep_lazy)? {
            return match res {
                Ok(v) if v.has_lazy_callable() => {
                    let ip = self.interp()?;
                    Ok(ip.lazy_handles.reattach_value(&ip, v))
                }
                other => other,
            };
        }
        if !ops::member(arg, &self.domain)? {
            return Err(ValueError::new(format!("Attempted to apply function to argument {arg}, which is not in its domain.")));
        }
        let ip = self.interp()?;
        // (The cache made here holds this function only while the body is
        // evaluated, scoped to `self.snap`'s frozen `state_frame_id`: a value
        // that captures the environment refers to it weakly, see
        // `LetCell::Frame` and `LetScope::ExactFrame`.)
        let cx = self.snap.ctx().lazy(keep_lazy);
        let me = if self.rebind { self.me.upgrade() } else { None };
        let frame: Option<Arc<LetFrameBlock>> =
            me.map(|me| Arc::new(LetFrameBlock::single_strict(LetScope::ExactFrame(cx.state_frame_id()), Value::LazyFcn(me))));
        let env = match &frame {
            Some(block) => self.env.bind(let_cache_key(self.def), Binding::LetCache(LetCell::Frame(Arc::downgrade(block), 0))),
            None => self.env.clone(),
        };
        let env = ip.bind_fn_args(&self.bounds, arg, &env).map_err(verr)?;
        let v = ip.eval(&self.body, &env, &cx).map_err(verr)?;
        let stored_arg = ip.lazy_handles.detach_value(arg.clone());
        let stored_val = ip.lazy_handles.detach_value(v.clone());
        self.memo.insert(&ip, &self.body, &self.env, &self.snap, stored_arg, keep_lazy, Ok(stored_val))?;
        Ok(v)
    }

    fn domain(&self) -> tlx_value::Result<Value> {
        Ok(self.domain.clone())
    }

    fn materialize_in_fingerprint(&self) -> bool {
        self.plain
    }
}

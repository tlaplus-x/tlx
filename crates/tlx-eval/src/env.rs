//! Evaluation environments: persistent linked lists of local bindings.
//! `LocalId`s are unique per binding site, so lookup finds the innermost
//! binding even under recursion.

use std::collections::HashSet;
use std::sync::Arc;

use tlx_sema::hir::{DefId, DefKind, Expr, ExprId, ExprKind, LocalId, OpRef};
use tlx_sema::Program;
use tlx_value::Value;

#[derive(Clone, Default)]
pub struct Env(Option<Arc<Frame<[Slot]>>>);

impl Env {
    /// A shared empty environment (for syntax-only traversal of operator
    /// bodies whose parameters are bound elsewhere).
    pub(crate) const EMPTY: Env = Env(None);

    /// Whether this environment has no local bindings.
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    /// Frame identity for deduplicating shared environments during a single
    /// synchronous traversal (not for cross-lifetime caches).
    pub fn ptr_id(&self) -> usize {
        self.0.as_ref().map_or(0, |f| Arc::as_ptr(f) as *const () as usize)
    }
}

/// Bindings made together (`Env::bind_all`: a call's parameters, a tuple
/// binder's variables, a LET's caches) in one allocation, the innermost
/// last; a single binding is a frame of one.
struct Frame<S: ?Sized> {
    next: Env,
    /// Bitmask of thunk flags reachable in this frame or an enclosing frame:
    /// - `0b001` (`STRICT_MODE_BIT`): poisoned deferred-error thunk in strict mode.
    /// - `0b010` (`LAZY_MODE_BIT`): poisoned deferred-error thunk in `keep_lazy` mode.
    /// - `0b100` (`PROVEN_EFFECT_FREE_BIT`): proven-effect-free call-by-need `Thunk`.
    ///
    /// Allows normal calls to skip poisoned-arg and thunk-forwarding checks in O(1).
    thunk_flags: u8,
    slots: S,
}

struct Slot {
    id: LocalId,
    binding: Binding,
}

#[derive(Clone)]
pub enum Binding {
    Val(Value),
    /// Higher-order operator argument.
    Op(OpVal),
    /// Call-by-name argument (used when expanding operators inside actions, so
    /// that `x' = e` is still recognized through operator parameters).
    Thunk(Arc<Thunk>),
    /// Call-by-name argument that is an expression of the program (the
    /// common case of `Thunk`, without reference counting the expression).
    Name(ExprId, Env),
    /// The value of a 0-ary LET definition, computed at most once per
    /// evaluation of the LET (bound under `let_cache_key`).
    LetCache(LetCell),
}

/// Per-definition value cache inside a `LetFrame`, separating strict
/// (`!keep_lazy`) and `KeepLazy` evaluations so a `KeepLazy` value never leaks
/// into a strict reader while repeated `KeepLazy` reads share one computed
/// value or `LambdaFcn` memo table within the LET evaluation.
#[derive(Default)]
pub struct LetSlot {
    strict: std::sync::OnceLock<Value>,
    lazy: std::sync::OnceLock<Value>,
}

impl LetSlot {
    pub(crate) fn with_strict(v: Value) -> Self {
        Self { strict: std::sync::OnceLock::from(v), lazy: std::sync::OnceLock::new() }
    }

    #[inline]
    pub(crate) fn has_lazy_callable(&self) -> bool {
        self.strict.get().is_some_and(Value::has_lazy_callable) || self.lazy.get().is_some_and(Value::has_lazy_callable)
    }

    fn map_values(&self, f: &impl Fn(&Value) -> Value) -> Self {
        let strict = match self.strict.get() {
            Some(v) => std::sync::OnceLock::from(f(v)),
            None => std::sync::OnceLock::new(),
        };
        let lazy = match self.lazy.get() {
            Some(v) => std::sync::OnceLock::from(f(v)),
            None => std::sync::OnceLock::new(),
        };
        Self { strict, lazy }
    }
}

/// Scope governing when a [`LetFrameBlock`]'s cached values apply.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LetScope {
    /// Fixed enclosing unprimed state (`Ctx::can_memo_unprimed_env()`):
    /// constant, state, or unprimed/unshifted `Next` action, where `s0` stays
    /// fixed even as `Enumerator` advances `state_frame_id` across `s1`
    /// assignments.
    UnprimedEnv,
    /// Exact state valuation (`cx.state_frame_id() == id`): used for `LET`
    /// frames opened in `Init`, primed, or shifted contexts (sharing
    /// expression-local `LET`s within one valuation while rejecting reads and
    /// writes across `Init` assignments/backtracks) and for `RecursiveFcn`
    /// self-bindings scoped to their captured `Snap`.
    ExactFrame(u64),
}

impl LetScope {
    #[inline]
    pub(crate) fn matches(self, cx: &crate::eval::Ctx) -> bool {
        match self {
            LetScope::UnprimedEnv => cx.can_memo_unprimed_env(),
            LetScope::ExactFrame(id) => cx.state_frame_id() == id && (id != 0 || cx.is_const()),
        }
    }
}

enum LetSlots {
    One(LetSlot),
    Many(Box<[LetSlot]>),
}

impl LetSlots {
    #[inline]
    fn get(&self, idx: u32) -> &LetSlot {
        match self {
            LetSlots::One(s) => {
                debug_assert_eq!(idx, 0);
                s
            }
            LetSlots::Many(s) => &s[idx as usize],
        }
    }
}

/// Shared backing storage for a `LetFrame` or `RecursiveFcn` self-binding:
/// one [`LetScope`] plus the `LetSlot`s of its cacheable definitions.
pub struct LetFrameBlock {
    scope: LetScope,
    slots: LetSlots,
}

impl LetFrameBlock {
    pub(crate) fn new(scope: LetScope, count: usize) -> Self {
        let slots =
            if count == 1 { LetSlots::One(LetSlot::default()) } else { LetSlots::Many((0..count).map(|_| LetSlot::default()).collect()) };
        Self { scope, slots }
    }

    pub(crate) fn single_strict(scope: LetScope, v: Value) -> Self {
        Self { scope, slots: LetSlots::One(LetSlot::with_strict(v)) }
    }
}

/// The value cache of a 0-ary LET definition (`Binding::LetCache`): a cell
/// of the caches of the definitions of its LET (allocated together).
#[derive(Clone)]
pub enum LetCell {
    /// A fixed value the environment owns (e.g. a compiler-hoisted LET value
    /// passed to an interpreter fallback or constant folder).
    Owned(Arc<LetSlot>),
    /// Cell `i` of caches owned by the evaluation of their LET (`LetFrame`)
    /// or a `RecursiveFcn` body evaluation (`lazy/fcn.rs`), which environments
    /// only refer to weakly: a lazy value cached there captures the environment
    /// (`{x \in S : P}`, `[x \in S |-> e]`), which would otherwise keep its
    /// own cache, and so itself, alive (an `Arc` cycle, leaked). Once the
    /// evaluation of the LET has ended, the definition is evaluated again
    /// where a lazy value uses it (it is deterministic).
    Frame(std::sync::Weak<LetFrameBlock>, u32),
}

impl LetCell {
    /// A cache holding `v` (strict value).
    pub fn with_value(v: Value) -> LetCell {
        LetCell::Owned(Arc::new(LetSlot::with_strict(v)))
    }

    /// The cache, unless the evaluation of its LET has ended.
    pub fn get(&self) -> Option<LetRef> {
        match self {
            LetCell::Owned(s) => Some(LetRef(LetRefInner::Owned(s.clone()))),
            LetCell::Frame(w, i) => w.upgrade().map(|b| LetRef(LetRefInner::Frame(b, *i))),
        }
    }

    /// The cache usable in `cx`, enforcing state-stability and frame-identity
    /// rules in one place for both strict and `KeepLazy` definition calls:
    /// - `Owned`: fixed pre-evaluated value; valid whenever
    ///   `cx.can_read_fixed_let()` (`!primed && !shifted`), including delegated
    ///   `Init` expressions where the partial state is fixed.
    /// - `Frame`: owned by a [`LetFrameBlock`]; valid only while alive and
    ///   matching its [`LetScope`] (`UnprimedEnv` or `ExactFrame`).
    pub(crate) fn get_in(&self, cx: &crate::eval::Ctx) -> Option<LetRef> {
        match self {
            LetCell::Owned(s) => cx.can_read_fixed_let().then(|| LetRef(LetRefInner::Owned(s.clone()))),
            LetCell::Frame(w, i) => w.upgrade().filter(|b| b.scope.matches(cx)).map(|b| LetRef(LetRefInner::Frame(b, *i))),
        }
    }
}

enum LetRefInner {
    Owned(Arc<LetSlot>),
    Frame(Arc<LetFrameBlock>, u32),
}

/// A LET definition's cache (`LetCell::get`). Dereferences to the strict
/// `OnceLock<Value>` cell; use [`Self::get_lazy`] / [`Self::set_lazy`] for
/// `KeepLazy` evaluations.
pub struct LetRef(LetRefInner);

impl LetRef {
    #[inline]
    fn slot(&self) -> &LetSlot {
        match &self.0 {
            LetRefInner::Owned(s) => s,
            LetRefInner::Frame(b, i) => b.slots.get(*i),
        }
    }

    /// The cached value usable under `KeepLazy` (strict if populated, else
    /// `lazy`).
    #[inline]
    pub fn get_lazy(&self) -> Option<&Value> {
        let slot = self.slot();
        slot.strict.get().or_else(|| slot.lazy.get())
    }

    /// Record a `KeepLazy` value (if not already populated).
    #[inline]
    pub fn set_lazy(&self, v: Value) {
        let _ = self.slot().lazy.set(v);
    }

    /// Whether either the strict or `KeepLazy` cell holds a lazy callable.
    #[inline]
    pub(crate) fn has_lazy_callable(&self) -> bool {
        self.slot().has_lazy_callable()
    }
}

impl std::ops::Deref for LetRef {
    type Target = std::sync::OnceLock<Value>;

    fn deref(&self) -> &std::sync::OnceLock<Value> {
        &self.slot().strict
    }
}

/// The caches of the definitions of a LET (`Interp::let_env`), alive while
/// its body is evaluated.
pub struct LetFrame {
    _block: Option<Arc<LetFrameBlock>>,
}

impl LetFrame {
    pub(crate) fn new(block: Option<Arc<LetFrameBlock>>) -> LetFrame {
        LetFrame { _block: block }
    }
}

/// Pseudo-local holding the value of `@` inside an EXCEPT update.
///
/// Reserved `LocalId` key layout (all five ranges are disjoint):
/// - `0 ..= u32::MAX / 8`: ordinary HIR local variables (`LocalId`).
/// - `(u32::MAX / 8 + 1) ..= (u32::MAX / 4)`: primed `def_value_key(d, true)`,
///   counting down from `u32::MAX / 4`.
/// - `(u32::MAX / 4 + 1) ..= (u32::MAX / 2)`: unprimed `def_value_key(d, false)`,
///   counting down from `u32::MAX / 2`.
/// - `(u32::MAX / 2 + 1) ..= (u32::MAX - 1)`: `let_cache_key(d)`, counting down
///   from `u32::MAX - 1`.
/// - `u32::MAX`: `AT` (`@` inside `EXCEPT`).
pub(crate) const AT: LocalId = LocalId(u32::MAX);

/// Top of the ordinary HIR `LocalId` range. `ARCH-07`: the five packed
/// `LocalId` namespaces below are defined once, as contiguous half-open
/// boundaries, and a compile-time check refuses an overlap or a gap.
const LOCAL_TOP: u32 = u32::MAX / 8;
const DEF_PRIMED_MIN: u32 = LOCAL_TOP + 1;
const DEF_PRIMED_TOP: u32 = u32::MAX / 4;
const DEF_UNPRIMED_MIN: u32 = DEF_PRIMED_TOP + 1;
const DEF_UNPRIMED_TOP: u32 = u32::MAX / 2;
const LET_CACHE_MIN: u32 = DEF_UNPRIMED_TOP + 1;
const LET_CACHE_TOP: u32 = u32::MAX - 1;

const _: () = {
    // Ordinary locals sit below every reserved namespace.
    assert!(LOCAL_TOP < DEF_PRIMED_MIN);
    assert!(DEF_PRIMED_MIN <= DEF_PRIMED_TOP);
    // Primed `def_value_key` (counts down from its top) ends exactly where
    // unprimed `def_value_key` begins, and so on to `let_cache_key` and `AT`.
    assert!(DEF_PRIMED_TOP + 1 == DEF_UNPRIMED_MIN);
    assert!(DEF_UNPRIMED_MIN <= DEF_UNPRIMED_TOP);
    assert!(DEF_UNPRIMED_TOP + 1 == LET_CACHE_MIN);
    assert!(LET_CACHE_MIN <= LET_CACHE_TOP);
    assert!(LET_CACHE_TOP + 1 == AT.0);
    assert!(AT.0 == u32::MAX);
    // Every namespace is nonempty: a `DefId` at either end still fits.
    assert!(DEF_PRIMED_TOP - DEF_PRIMED_MIN + 1 >= 1);
    assert!(DEF_UNPRIMED_TOP - DEF_UNPRIMED_MIN + 1 >= 1);
    assert!(LET_CACHE_TOP - LET_CACHE_MIN + 1 >= 1);
};

/// The environment key of the value cache of LET definition `d` (a reserved
/// range of local ids, counted down from `u32::MAX - 1` below `AT`).
pub fn let_cache_key(d: tlx_sema::hir::DefId) -> LocalId {
    let raw = LET_CACHE_TOP.checked_sub(d.0).expect("DefId exceeds let_cache_key range");
    assert!(raw >= LET_CACHE_MIN, "DefId({}) overflows let_cache_key range", d.0);
    LocalId(raw)
}

/// Whether `l` is a `let_cache_key` (excludes `AT` at `u32::MAX`).
pub fn is_let_cache_key(l: LocalId) -> bool {
    (LET_CACHE_MIN..=LET_CACHE_TOP).contains(&l.0)
}

/// The environment key under which the compiled tier hands the value of
/// 0-ary state-level definition `d` in the current state (or, `primed`, in
/// the complete next state) to an interpreter fallback: it seeds the
/// context's `DefCache`. Reserved ranges below the LET cache keys.
pub fn def_value_key(d: tlx_sema::hir::DefId, primed: bool) -> LocalId {
    let (min, top) = if primed { (DEF_PRIMED_MIN, DEF_PRIMED_TOP) } else { (DEF_UNPRIMED_MIN, DEF_UNPRIMED_TOP) };
    let raw = top.checked_sub(d.0).expect("DefId exceeds def_value_key range");
    assert!(raw >= min, "DefId({}) overflows def_value_key range", d.0);
    LocalId(raw)
}

/// The definition (and whether primed) of a `def_value_key`, if `l` is one.
pub fn def_of_value_key(l: LocalId) -> Option<(tlx_sema::hir::DefId, bool)> {
    use tlx_sema::hir::DefId;
    if (DEF_UNPRIMED_MIN..=DEF_UNPRIMED_TOP).contains(&l.0) {
        Some((DefId(DEF_UNPRIMED_TOP - l.0), false))
    } else if (DEF_PRIMED_MIN..=DEF_PRIMED_TOP).contains(&l.0) {
        Some((DefId(DEF_PRIMED_TOP - l.0), true))
    } else {
        None
    }
}

impl Binding {
    /// The expression and environment of a call-by-name argument.
    pub fn by_name<'a>(&'a self, prog: &'a Program) -> Option<(&'a Expr, &'a Env)> {
        match self {
            Binding::Thunk(t) => Some((&t.expr, &t.env)),
            Binding::Name(id, env) => Some((prog.arena_expr(*id), env)),
            _ => None,
        }
    }

    /// Bitmask of thunk flags (`STRICT_MODE_BIT`, `LAZY_MODE_BIT`,
    /// `PROVEN_EFFECT_FREE_BIT`) directly held by this binding or reachable
    /// through an environment it captures.
    #[inline]
    pub(crate) fn thunk_flags(&self) -> u8 {
        match self {
            Binding::Thunk(t) => t.thunk_flags(),
            Binding::Name(_, env) => env.thunk_flags(),
            Binding::Op(OpVal::Lambda(lam)) => lam.env.thunk_flags(),
            _ => 0,
        }
    }
}

/// Options for [`expr_depends_on_local`]: each caller keeps its own treatment
/// of unresolved definitions and cycle guards.
#[derive(Clone, Copy)]
pub(crate) struct LocalDependencyOptions {
    /// Whether a `DefKind::Pending` definition counts as a dependency.
    pub pending_matches: bool,
    /// `true`: remember visited definitions globally for the traversal;
    /// `false`: only the active recursion path (allowing a definition to be
    /// re-entered through another binding environment).
    pub global_def_guard: bool,
    /// Guard call-by-name local chains against cycles.
    pub guard_local_cycles: bool,
}

/// Whether `e` depends on a local accepted by `target`, following call-by-name
/// bindings through `env` and traversing LET definitions reached by
/// declaration, application or operator argument.
pub(crate) fn expr_depends_on_local(
    prog: &Program,
    e: &Expr,
    env: &Env,
    target: &mut impl FnMut(LocalId) -> bool,
    options: LocalDependencyOptions,
) -> bool {
    struct Query<'a> {
        prog: &'a Program,
        target: &'a mut dyn FnMut(LocalId) -> bool,
        options: LocalDependencyOptions,
        seen_defs_path: Vec<DefId>,
        seen_defs_global: HashSet<DefId>,
        seen_locals: Vec<LocalId>,
    }

    impl Query<'_> {
        fn expr(&mut self, e: &Expr, env: &Env) -> bool {
            match &*e.kind {
                ExprKind::Local(l) => {
                    if (self.target)(*l) {
                        return true;
                    }
                    if self.options.guard_local_cycles && self.seen_locals.contains(l) {
                        return false;
                    }
                    let Some((a, aenv)) = env.lookup(*l).and_then(|b| b.by_name(self.prog)) else { return false };
                    if self.options.guard_local_cycles {
                        self.seen_locals.push(*l);
                    }
                    let found = self.expr(a, aenv);
                    if self.options.guard_local_cycles {
                        self.seen_locals.pop();
                    }
                    found
                }
                ExprKind::Let { defs, body } => defs.iter().any(|&d| self.def(d, env)) || self.expr(body, env),
                ExprKind::Apply { op: OpRef::Def(d), args } if self.prog.def_is_let(*d) => {
                    self.def(*d, env) || args.iter().any(|a| self.expr(a, env))
                }
                ExprKind::OpArg(OpRef::Def(d)) if self.prog.def_is_let(*d) => self.def(*d, env),
                _ => {
                    let mut found = false;
                    tlx_sema::visit::children(e, &mut |c| {
                        if !found {
                            found = self.expr(c, env);
                        }
                    });
                    found
                }
            }
        }

        fn def(&mut self, d: DefId, env: &Env) -> bool {
            if self.options.global_def_guard {
                if !self.seen_defs_global.insert(d) {
                    return false;
                }
            } else {
                if self.seen_defs_path.contains(&d) {
                    return false;
                }
                self.seen_defs_path.push(d);
            }
            let found = match &self.prog.defs[d.idx()].kind {
                DefKind::Op(body) => self.expr(body, env),
                DefKind::Fn { bounds, body } => bounds.iter().any(|b| self.expr(&b.set, env)) || self.expr(body, env),
                DefKind::Pending => self.options.pending_matches,
            };
            if !self.options.global_def_guard {
                self.seen_defs_path.pop();
            }
            found
        }
    }

    let mut q = Query { prog, target, options, seen_defs_path: Vec::new(), seen_defs_global: HashSet::new(), seen_locals: Vec::new() };
    q.expr(e, env)
}

/// Classification of an expression for single-frame `ThunkMemo` vs.
/// state-level (`!has_action_ops`) checks (`CODE-03`).
///
/// Ordered from strictest to loosest so combining subexpressions is simply
/// `a.max(b)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum DeferPurity {
    /// Deterministic, effect-free, and independent of state/action contexts
    /// (constant-level: safe to reuse across any `state_frame_id`).
    Constant = 1,
    /// Deterministic and effect-free within a fixed state `s0`, with no free
    /// outer action operators (`Prime`, `Unchanged`, `Compose`, `InstVar`,
    /// `BoxAction`, `AngleAction` outside `ENABLED`).
    StateLevel = 2,
    /// Deterministic and effect-free within a fixed `(s0, s1)` frame
    /// (`state_frame_id`), reading non-overridden `Prime` / `Unchanged`.
    /// Must always carry a non-zero `owner_frame_id` (never `0`).
    FrameAction = 3,
    /// Effectful, nondeterministic, temporal, or unsupported outer-action
    /// construct (`Compose`, `InstVar`, `BoxAction`, `AngleAction` outside
    /// `ENABLED`) — must not be cached in `ThunkMemo`.
    Impure = 4,
}

impl DeferPurity {
    /// Whether this expression has side effects, nondeterminism, temporal
    /// constructs, or unsupported outer-action operators that disallow
    /// single-frame `ThunkMemo` caching.
    #[inline]
    pub(crate) const fn is_impure(self) -> bool {
        matches!(self, Self::Impure)
    }

    /// Whether this expression has outer action operators (`Prime`,
    /// `Unchanged`, `Compose`, `InstVar`, `BoxAction`, `AngleAction`) or is
    /// impure, so it is not state-level (`s0`-only) pure.
    #[cfg(test)]
    #[inline]
    pub(crate) const fn has_action_ops_or_effects(self) -> bool {
        matches!(self, Self::FrameAction | Self::Impure)
    }
}

/// Bitmask bit for strict (`!keep_lazy`) memoization / poison tracking.
const STRICT_MODE_BIT: u8 = 0b001;
/// Bitmask bit for `keep_lazy` memoization / poison tracking.
const LAZY_MODE_BIT: u8 = 0b010;
/// Flag bit in `Frame::thunk_flags` marking a proven-effect-free call-by-need
/// `ThunkMemo`.
const PROVEN_EFFECT_FREE_BIT: u8 = 0b100;

/// Packed 2-bit proven-purity field in [`ThunkMemo::flags`] (bits `2..4`):
/// - `0b00`: unproven (`ThunkMemo::new`)
/// - `0b01`: [`DeferPurity::Constant`]
/// - `0b10`: [`DeferPurity::StateLevel`]
/// - `0b11`: [`DeferPurity::FrameAction`]
const THUNK_PURITY_SHIFT: u8 = 2;
const THUNK_PURITY_MASK: u8 = 0b11 << THUNK_PURITY_SHIFT;
const THUNK_PURITY_CONST: u8 = 0b01 << THUNK_PURITY_SHIFT;
const THUNK_PURITY_STATE: u8 = 0b10 << THUNK_PURITY_SHIFT;
const THUNK_PURITY_FRAME_ACTION: u8 = 0b11 << THUNK_PURITY_SHIFT;

const _: () = {
    assert!(STRICT_MODE_BIT == (1u8 << (false as u8)));
    assert!(LAZY_MODE_BIT == (1u8 << (true as u8)));
    assert!((STRICT_MODE_BIT & LAZY_MODE_BIT) == 0);
    assert!(((STRICT_MODE_BIT | LAZY_MODE_BIT) & PROVEN_EFFECT_FREE_BIT) == 0);
    assert!(((STRICT_MODE_BIT | LAZY_MODE_BIT) & THUNK_PURITY_MASK) == 0);
    assert!(THUNK_PURITY_CONST != 0 && (THUNK_PURITY_CONST & !THUNK_PURITY_MASK) == 0);
    assert!(THUNK_PURITY_STATE != 0 && (THUNK_PURITY_STATE & !THUNK_PURITY_MASK) == 0);
    assert!(THUNK_PURITY_FRAME_ACTION != 0 && (THUNK_PURITY_FRAME_ACTION & !THUNK_PURITY_MASK) == 0);
    assert!(THUNK_PURITY_CONST != THUNK_PURITY_STATE);
    assert!(THUNK_PURITY_STATE != THUNK_PURITY_FRAME_ACTION);
    assert!(THUNK_PURITY_CONST != THUNK_PURITY_FRAME_ACTION);
};

#[inline]
const fn mode_bit(keep_lazy: bool) -> u8 {
    1u8 << (keep_lazy as u8)
}

#[inline]
const fn purity_bits(purity: DeferPurity) -> u8 {
    match purity {
        DeferPurity::Constant => THUNK_PURITY_CONST,
        DeferPurity::StateLevel => THUNK_PURITY_STATE,
        DeferPurity::FrameAction => THUNK_PURITY_FRAME_ACTION,
        DeferPurity::Impure => 0,
    }
}

#[inline]
fn read_slot(cells: [Option<&crate::error::EResult<Value>>; 2], keep_lazy: bool) -> Option<&crate::error::EResult<Value>> {
    if !keep_lazy {
        if let Some(res @ Ok(v)) = cells[1] {
            if !v.has_lazy_callable() {
                return Some(res);
            }
        }
        return cells[0];
    }
    if let Some(res) = cells[1] {
        return Some(res);
    }
    match cells[0] {
        Some(res @ Ok(_)) => Some(res),
        _ => None,
    }
}

struct ActiveFrameSlot {
    frame_id: u64,
    cells: [Option<crate::error::EResult<Value>>; 2],
}

enum MemoStorage {
    /// Fixed-frame (`owner_frame_id == 0` for constant, or a fixed non-zero
    /// `state_frame_id`): lock-free write-once cells for strict (`[0]`) and
    /// `keep_lazy` (`[1]`) outcomes.
    Fixed { cells: [std::sync::OnceLock<crate::error::EResult<Value>>; 2], owner_frame_id: u64 },
    /// Active-frame call-by-need cache for action state arguments (matching
    /// TLC's `LazyValue`): stamped on first unprimed read with the active
    /// `cx.state_frame_id()`, shared across reads in that exact frame even when
    /// binding happened before an earlier assignment, and reset when a new
    /// unprimed frame (such as an independent branch) reads the binding.
    Active(std::sync::Mutex<ActiveFrameSlot>),
}

/// Two-mode (`!keep_lazy` and `keep_lazy`), frame-isolated memo cell attached
/// to a [`Thunk`].
///
/// Fixed-frame cells are stamped with `owner_frame_id`:
/// - `0` when the thunk's expression was proven constant-level (state- and
///   action-independent), valid in every `Ctx::state_frame_id`,
/// - a non-zero monotonic `Ctx::state_frame_id` otherwise, valid only while
///   reading in that exact state valuation (`matches_frame`).
///
/// Active-frame cells ([`Self::active_frame`]) are used for action-level
/// call-by-need state arguments whose binding occurs before assignments or
/// disjunction branches advance `Ctx::state_frame_id`: they key their cached
/// strict/lazy slots on the active unprimed `state_frame_id` at read time,
/// keeping primed reads and independent branches isolated.
///
/// Slot `0` caches strict (`!keep_lazy`) outcomes (`Ok(v)` or non-depth
/// `Err(e)`); slot `1` caches `keep_lazy` outcomes.
///
/// Cross-mode soundness rules (enforced uniformly by `read_slot`):
/// - `get(false)` reuses a concrete non-lazy `Ok(v)` (`!v.has_lazy_callable()`)
///   already resolved in slot `1` (matching TLC's `LazyValue.getCachedValue`),
///   and otherwise reads slot `0`, so a `LazyFcn` / `CustomSet` cached under
///   `keep_lazy = true` never leaks into a strict reader.
/// - `get(true)` returns slot `1` if populated, or slot `0`'s `Ok(v)` (a
///   strictly materialized value is also valid lazily), and never returns
///   slot `0`'s `Err(e)` so partial `LazyFcn` values (e.g.
///   `[x \in {1, 2} |-> IF x = 1 THEN 10 ELSE <<>>[1]]`) still evaluate lazily
///   when read under `keep_lazy = true`.
///
/// `flags` tracks pending poison bits (`0b001` strict, `0b010` `keep_lazy`)
/// for pre-deferred thunks whose expression references a poisoned local before
/// evaluation (each bit clears automatically once evaluation resolves to
/// `Ok(_)`), plus a 2-bit proven purity code in bits `2..4` so subsequent fold
/// steps skip walking the thunk chain in O(1) without losing `StateLevel` /
/// `FrameAction` distinctions.
#[derive(Clone)]
pub struct ThunkMemo {
    /// Shared via `Arc` so `Env::map_values` (detaching/reattaching lazy
    /// callables in enclosing environments) preserves single-`LazyValue` memo
    /// identity; cached lazy callables are stored detached (`Weak<Interp>`) so
    /// sharing never creates an `Arc<Interp>` cycle.
    storage: Arc<MemoStorage>,
    flags: u8,
}

impl ThunkMemo {
    /// An empty, non-poisoned fixed-frame memo cell scoped to `owner_frame_id`
    /// without a `DeferPurity` proof.
    pub fn new(owner_frame_id: u64) -> Self {
        Self { storage: Arc::new(MemoStorage::Fixed { cells: Default::default(), owner_frame_id }), flags: 0 }
    }

    /// An empty, non-poisoned active-frame memo cell for action state
    /// arguments, keyed by the active unprimed `Ctx::state_frame_id` at read
    /// time.
    pub(crate) fn active_frame() -> Self {
        Self {
            storage: Arc::new(MemoStorage::Active(std::sync::Mutex::new(ActiveFrameSlot { frame_id: 0, cells: [None, None] }))),
            flags: 0,
        }
    }

    /// Whether this memo cell is an active-frame cache (`Self::active_frame`).
    #[inline]
    pub(crate) fn is_active_frame(&self) -> bool {
        matches!(&*self.storage, MemoStorage::Active(_))
    }

    /// An empty, non-poisoned memo cell whose expression has already been
    /// proven effect-free with classification `purity`.
    pub(crate) fn effect_free(owner_frame_id: u64, purity: DeferPurity) -> Self {
        debug_assert!(!purity.is_impure());
        debug_assert!(owner_frame_id != 0 || purity == DeferPurity::Constant);
        Self { storage: Arc::new(MemoStorage::Fixed { cells: Default::default(), owner_frame_id }), flags: purity_bits(purity) }
    }

    /// A memo cell pre-populated with a non-depth evaluation error in mode
    /// `keep_lazy`, scoped to `owner_frame_id`.
    pub(crate) fn from_err(owner_frame_id: u64, keep_lazy: bool, err: crate::error::EvalError, purity: DeferPurity) -> Self {
        debug_assert!(!purity.is_impure());
        debug_assert!(owner_frame_id != 0 || purity == DeferPurity::Constant);
        let cells: [std::sync::OnceLock<crate::error::EResult<Value>>; 2] = Default::default();
        let _ = cells[keep_lazy as usize].set(Err(err));
        Self { storage: Arc::new(MemoStorage::Fixed { cells, owner_frame_id }), flags: mode_bit(keep_lazy) | purity_bits(purity) }
    }

    /// An empty memo cell marked poisoned in mode `keep_lazy` because its
    /// effect-free expression mentions an already-poisoned local in that mode
    /// and frame.
    pub(crate) fn poisoned_pending(owner_frame_id: u64, keep_lazy: bool, purity: DeferPurity) -> Self {
        debug_assert!(!purity.is_impure());
        debug_assert!(owner_frame_id != 0 || purity == DeferPurity::Constant);
        Self {
            storage: Arc::new(MemoStorage::Fixed { cells: Default::default(), owner_frame_id }),
            flags: mode_bit(keep_lazy) | purity_bits(purity),
        }
    }

    /// Whether this fixed-frame memo cell is valid for reading/populating in
    /// `frame_id`: constant-level memos (`owner_frame_id == 0`) match every
    /// frame, fixed frame-scoped memos match only their originating
    /// `state_frame_id`, and active-frame memos return `false` (they are read
    /// via [`Self::get_active`] / [`Self::store_active`]).
    #[inline]
    pub fn matches_frame(&self, frame_id: u64) -> bool {
        match &*self.storage {
            MemoStorage::Fixed { owner_frame_id, .. } => *owner_frame_id == 0 || *owner_frame_id == frame_id,
            MemoStorage::Active(_) => false,
        }
    }

    /// The originating `state_frame_id` (`0` for constant-level or unpopulated
    /// active-frame memos).
    #[inline]
    pub fn owner_frame_id(&self) -> u64 {
        match &*self.storage {
            MemoStorage::Fixed { owner_frame_id, .. } => *owner_frame_id,
            MemoStorage::Active(lock) => lock.lock().unwrap_or_else(|e| e.into_inner()).frame_id,
        }
    }

    /// The cached evaluation outcome usable in mode `keep_lazy`, if already
    /// populated in this fixed-frame memo. Callers must check
    /// [`Self::matches_frame`] first.
    #[inline]
    pub fn get(&self, keep_lazy: bool) -> Option<&crate::error::EResult<Value>> {
        match &*self.storage {
            MemoStorage::Fixed { cells, .. } => read_slot([cells[0].get(), cells[1].get()], keep_lazy),
            MemoStorage::Active(_) => None,
        }
    }

    /// Populate mode `keep_lazy`'s slot if empty in this fixed-frame memo and
    /// return a reference to the stored result. Callers must check
    /// [`Self::matches_frame`] first.
    #[inline]
    pub fn get_or_init(&self, keep_lazy: bool, f: impl FnOnce() -> crate::error::EResult<Value>) -> &crate::error::EResult<Value> {
        match &*self.storage {
            MemoStorage::Fixed { cells, .. } => cells[keep_lazy as usize].get_or_init(f),
            MemoStorage::Active(_) => unreachable!("get_or_init called on active-frame ThunkMemo"),
        }
    }

    /// Look up the cached outcome for `frame_id` and `keep_lazy` in an
    /// active-frame memo. Returns `None` on frame mismatch or cache miss.
    #[inline]
    pub(crate) fn get_active(&self, frame_id: u64, keep_lazy: bool) -> Option<crate::error::EResult<Value>> {
        let MemoStorage::Active(lock) = &*self.storage else { return None };
        let slot = lock.lock().unwrap_or_else(|e| e.into_inner());
        if slot.frame_id != frame_id {
            return None;
        }
        read_slot([slot.cells[0].as_ref(), slot.cells[1].as_ref()], keep_lazy).cloned()
    }

    /// Store `res` for `(frame_id, keep_lazy)` in an active-frame memo,
    /// resetting any cached entries from an earlier frame so independent
    /// branches stay isolated while reads in the same active frame share.
    #[inline]
    pub(crate) fn store_active(&self, frame_id: u64, keep_lazy: bool, res: crate::error::EResult<Value>) -> crate::error::EResult<Value> {
        let MemoStorage::Active(lock) = &*self.storage else {
            unreachable!("store_active called on fixed-frame ThunkMemo");
        };
        let mut slot = lock.lock().unwrap_or_else(|e| e.into_inner());
        if slot.frame_id != frame_id {
            slot.frame_id = frame_id;
            slot.cells = [None, None];
        }
        slot.cells[keep_lazy as usize].get_or_insert(res).clone()
    }

    /// Whether any populated mode slot currently holds an `Ok(v)` matching
    /// `pred`.
    #[inline]
    pub(crate) fn any_ok(&self, pred: impl Fn(&Value) -> bool) -> bool {
        match &*self.storage {
            MemoStorage::Fixed { cells, .. } => cells.iter().any(|c| c.get().is_some_and(|r| r.as_ref().is_ok_and(&pred))),
            MemoStorage::Active(lock) => {
                let slot = lock.lock().unwrap_or_else(|e| e.into_inner());
                slot.cells.iter().any(|c| c.as_ref().is_some_and(|r| r.as_ref().is_ok_and(&pred)))
            }
        }
    }

    /// Bitmask of modes (`0b01` strict, `0b10` `keep_lazy`) in which this cell
    /// currently holds `Err(_)` or was pre-deferred on a poisoned local and
    /// has not yet resolved to `Ok(_)`.
    #[inline]
    pub fn poisoned_mask(&self) -> u8 {
        let MemoStorage::Fixed { cells, .. } = &*self.storage else {
            return 0;
        };
        let concrete_lazy_ok = matches!(cells[1].get(), Some(Ok(v)) if !v.has_lazy_callable());
        let strict = if concrete_lazy_ok {
            false
        } else {
            match cells[0].get() {
                Some(Ok(_)) => false,
                Some(Err(_)) => true,
                None => (self.flags & STRICT_MODE_BIT) != 0,
            }
        };
        let lazy = match cells[1].get() {
            Some(Ok(_)) => false,
            Some(Err(_)) => true,
            None => !matches!(cells[0].get(), Some(Ok(_))) && (self.flags & LAZY_MODE_BIT) != 0,
        };
        ((strict as u8) * STRICT_MODE_BIT) | ((lazy as u8) * LAZY_MODE_BIT)
    }

    /// Whether this cell is poisoned in mode `keep_lazy` (ignoring frame).
    #[inline]
    pub fn is_poisoned_in(&self, keep_lazy: bool) -> bool {
        (self.poisoned_mask() & mode_bit(keep_lazy)) != 0
    }

    /// Whether this cell is poisoned in mode `keep_lazy` and valid for `frame_id`.
    #[inline]
    pub fn is_poisoned_in_frame(&self, keep_lazy: bool, frame_id: u64) -> bool {
        self.matches_frame(frame_id) && self.is_poisoned_in(keep_lazy)
    }

    /// Whether this cell already holds a cached `Err(_)` usable in mode
    /// `keep_lazy` (ignoring frame).
    #[inline]
    pub fn has_err_in(&self, keep_lazy: bool) -> bool {
        self.get(keep_lazy).is_some_and(Result::is_err)
    }

    /// Whether this cell already holds a cached `Err(_)` usable in mode
    /// `keep_lazy` and valid for `frame_id`.
    #[inline]
    pub fn has_err_in_frame(&self, keep_lazy: bool, frame_id: u64) -> bool {
        self.matches_frame(frame_id) && self.has_err_in(keep_lazy)
    }

    /// The proven [`DeferPurity`] recorded at construction, if any.
    #[inline]
    pub(crate) fn proven_purity(&self) -> Option<DeferPurity> {
        match self.flags & THUNK_PURITY_MASK {
            THUNK_PURITY_CONST => Some(DeferPurity::Constant),
            THUNK_PURITY_STATE => Some(DeferPurity::StateLevel),
            THUNK_PURITY_FRAME_ACTION => Some(DeferPurity::FrameAction),
            _ => None,
        }
    }

    /// Whether this cell was constructed after proving its expression
    /// deterministic and effect-free within its owning frame.
    #[inline]
    pub(crate) fn is_proven_effect_free(&self) -> bool {
        (self.flags & THUNK_PURITY_MASK) != 0
    }

    /// Combined `poisoned_mask()` and `PROVEN_EFFECT_FREE_BIT` flags for
    /// `Frame::thunk_flags`.
    #[inline]
    pub(crate) fn thunk_flags(&self) -> u8 {
        self.poisoned_mask() | if self.is_proven_effect_free() { PROVEN_EFFECT_FREE_BIT } else { 0 }
    }
}

pub struct Thunk {
    pub expr: Expr,
    pub env: Env,
    /// Some: the argument has one deterministic outcome per `(state_frame_id,
    /// keep_lazy)` (constant-level when `owner_frame_id == 0`, or valid within
    /// its originating `state_frame_id` otherwise), so its first strict
    /// (`!keep_lazy`) and/or `keep_lazy` evaluation (`Ok(v)` or non-depth
    /// `Err(e)`) is kept here.
    pub memo: Option<ThunkMemo>,
}

impl Thunk {
    /// Combined poison and proven-effect-free flags for `Frame::thunk_flags`.
    #[inline]
    pub(crate) fn thunk_flags(&self) -> u8 {
        self.memo.as_ref().map_or(0, ThunkMemo::thunk_flags)
    }

    /// Whether this thunk holds a cached error or was pre-deferred because it
    /// references a poisoned local in mode `keep_lazy` (ignoring frame).
    #[inline]
    pub fn is_poisoned_in(&self, keep_lazy: bool) -> bool {
        self.memo.as_ref().is_some_and(|m| m.is_poisoned_in(keep_lazy))
    }

    /// Whether this thunk is poisoned in mode `keep_lazy` and valid for `frame_id`.
    #[inline]
    pub fn is_poisoned_in_frame(&self, keep_lazy: bool, frame_id: u64) -> bool {
        self.memo.as_ref().is_some_and(|m| m.is_poisoned_in_frame(keep_lazy, frame_id))
    }

    /// Whether this thunk already holds a cached evaluation error usable in
    /// mode `keep_lazy` (ignoring frame).
    #[inline]
    pub fn has_err_in(&self, keep_lazy: bool) -> bool {
        self.memo.as_ref().is_some_and(|m| m.has_err_in(keep_lazy))
    }

    /// Whether this thunk already holds a cached evaluation error usable in
    /// mode `keep_lazy` and valid for `frame_id`.
    #[inline]
    pub fn has_err_in_frame(&self, keep_lazy: bool, frame_id: u64) -> bool {
        self.memo.as_ref().is_some_and(|m| m.has_err_in_frame(keep_lazy, frame_id))
    }
}

/// Packed 3-bit slot encoding for [`Lambda::effect_cache`]:
/// - bits `0..3` (`LAMBDA_EFF_OUTER_SHIFT`): outside `ENABLED` (`in_enabled = false`)
/// - bits `3..6` (`LAMBDA_EFF_ENABLED_SHIFT`): inside `ENABLED` (`in_enabled = true`)
///
/// Each 3-bit slot stores `0` (unknown) or `DeferPurity as u8` (`1..=4`).
const LAMBDA_EFF_SLOT_MASK: u8 = 0b111;
const LAMBDA_EFF_OUTER_SHIFT: u8 = 0;
const LAMBDA_EFF_ENABLED_SHIFT: u8 = 3;

const _: () = {
    assert!((DeferPurity::Constant as u8) == 1);
    assert!((DeferPurity::StateLevel as u8) == 2);
    assert!((DeferPurity::FrameAction as u8) == 3);
    assert!((DeferPurity::Impure as u8) == 4);
    assert!((DeferPurity::Impure as u8) <= LAMBDA_EFF_SLOT_MASK);
    assert!(((LAMBDA_EFF_SLOT_MASK << LAMBDA_EFF_OUTER_SHIFT) & (LAMBDA_EFF_SLOT_MASK << LAMBDA_EFF_ENABLED_SHIFT)) == 0);
    assert!(((LAMBDA_EFF_SLOT_MASK as u16) << LAMBDA_EFF_ENABLED_SHIFT) <= u8::MAX as u16);
};

/// A lexical operator closure (`LAMBDA` or parameterized `LET` operator passed
/// as a higher-order argument).
pub struct Lambda {
    pub params: Arc<[LocalId]>,
    pub body: Expr,
    pub env: Env,
    /// Two-mode `Ctx`-independent purity scan cache of `body` in `env`
    /// (bits `0..3` for `in_enabled = false`, bits `3..6` for `in_enabled = true`;
    /// each 3-bit slot is `0` unknown or `DeferPurity as u8` `1..=4`),
    /// populated by `Interp::op_ref_purity` so repeated fold steps stay O(1).
    pub(crate) effect_cache: std::sync::atomic::AtomicU8,
}

impl Lambda {
    #[inline]
    const fn effect_slot_shift(in_enabled: bool) -> u8 {
        if in_enabled {
            LAMBDA_EFF_ENABLED_SHIFT
        } else {
            LAMBDA_EFF_OUTER_SHIFT
        }
    }

    /// Cached `Ctx`-independent purity scan result of `body` in `env` for mode
    /// `in_enabled`, or `None` if that 3-bit slot is still unpopulated.
    #[inline]
    pub(crate) fn cached_purity(&self, in_enabled: bool) -> Option<DeferPurity> {
        let shift = Self::effect_slot_shift(in_enabled);
        match (self.effect_cache.load(std::sync::atomic::Ordering::Relaxed) >> shift) & LAMBDA_EFF_SLOT_MASK {
            1 => Some(DeferPurity::Constant),
            2 => Some(DeferPurity::StateLevel),
            3 => Some(DeferPurity::FrameAction),
            4 => Some(DeferPurity::Impure),
            _ => None,
        }
    }

    /// Populate the 3-bit slot for `in_enabled` if it is currently empty
    /// (`0b000`), leaving the sibling mode's slot intact and preventing
    /// concurrent writers from corrupting adjacent bits.
    #[inline]
    pub(crate) fn store_cached_purity(&self, in_enabled: bool, purity: DeferPurity) {
        let shift = Self::effect_slot_shift(in_enabled);
        let code = purity as u8;
        let slot_mask = LAMBDA_EFF_SLOT_MASK << shift;
        let bits = code << shift;
        let mut cur = self.effect_cache.load(std::sync::atomic::Ordering::Relaxed);
        while (cur & slot_mask) == 0 {
            match self.effect_cache.compare_exchange_weak(
                cur,
                cur | bits,
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(next) => cur = next,
            }
        }
    }
}

#[derive(Clone)]
pub enum OpVal {
    Ref(OpRef),
    Lambda(Arc<Lambda>),
}

impl OpVal {
    /// Construct a lexical operator closure with an unpopulated effect cache.
    pub fn lambda(params: Arc<[LocalId]>, body: Expr, env: Env) -> Self {
        OpVal::Lambda(Arc::new(Lambda { params, body, env, effect_cache: std::sync::atomic::AtomicU8::new(0) }))
    }
}

impl std::fmt::Debug for Env {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Env(..)")
    }
}

impl Frame<[Slot]> {
    #[inline]
    fn refresh_thunk_flags(&mut self) {
        let next_flags = self.next.thunk_flags();
        if (self.thunk_flags & !next_flags) != 0 {
            self.thunk_flags = next_flags | self.slots.iter().fold(0, |m, s| m | s.binding.thunk_flags());
        }
    }
}

impl Env {
    /// Combined thunk flags (`STRICT_MODE_BIT`, `LAZY_MODE_BIT`,
    /// `PROVEN_EFFECT_FREE_BIT`) reachable in this environment.
    #[inline]
    pub(crate) fn thunk_flags(&self) -> u8 {
        self.0.as_ref().map_or(0, |f| f.thunk_flags)
    }

    /// Whether any binding reachable in this environment holds a poisoned
    /// deferred-error thunk (or a closure/name reaching one) in mode
    /// `keep_lazy`.
    #[inline]
    pub(crate) fn has_poisoned_thunk_in(&self, keep_lazy: bool) -> bool {
        (self.thunk_flags() & mode_bit(keep_lazy)) != 0
    }

    /// Whether any binding reachable in this environment holds a
    /// proven-effect-free call-by-need `Thunk` (or a closure/name reaching
    /// one).
    #[inline]
    pub(crate) fn has_effect_free_thunk(&self) -> bool {
        (self.thunk_flags() & PROVEN_EFFECT_FREE_BIT) != 0
    }

    pub fn bind(&self, id: LocalId, binding: Binding) -> Env {
        self.clone().frame([Slot { id, binding }])
    }

    fn frame<const N: usize>(self, slots: [Slot; N]) -> Env {
        debug_assert!((1..N).all(|i| slots[..i].iter().all(|s| s.id != slots[i].id)), "a frame binds a local twice");
        let thunk_flags = self.thunk_flags() | slots.iter().fold(0, |m, s| m | s.binding.thunk_flags());
        Env(Some(Arc::new(Frame { next: self, thunk_flags, slots })))
    }

    /// `self` extended with `entries`, whose ids are distinct (parameters,
    /// the variables of a binder, the definitions of a LET), in one
    /// allocation per four.
    pub fn bind_all(&self, entries: impl IntoIterator<Item = (LocalId, Binding)>) -> Env {
        let mut out = self.clone();
        let mut it = entries.into_iter().map(|(id, binding)| Slot { id, binding });
        loop {
            let Some(a) = it.next() else { return out };
            let Some(b) = it.next() else { return out.frame([a]) };
            let Some(c) = it.next() else { return out.frame([a, b]) };
            let Some(d) = it.next() else { return out.frame([a, b, c]) };
            out = out.frame([a, b, c, d]);
        }
    }

    /// `self` without its innermost binding of `id` (the bindings above it
    /// are copied, the ones below it shared), or `None` if `id` is not
    /// bound.
    pub(crate) fn without(&self, id: LocalId) -> Option<Env> {
        let mut above = Vec::new();
        let mut cur = &self.0;
        while let Some(f) = cur {
            if let Some(i) = f.slots.iter().rposition(|s| s.id == id) {
                let copy = |s: &Slot| (s.id, s.binding.clone());
                let mut out = f.next.bind_all(f.slots[..i].iter().chain(&f.slots[i + 1..]).map(copy));
                for g in above.into_iter().rev() {
                    let g: &Frame<[Slot]> = g;
                    out = out.bind_all(g.slots.iter().map(copy));
                }
                return Some(out);
            }
            above.push(&**f);
            cur = &f.next.0;
        }
        None
    }

    pub fn bind_val(&self, id: LocalId, v: Value) -> Env {
        self.bind(id, Binding::Val(v))
    }

    /// The most single-variable slots of a multi-variable binder that
    /// `bind_all` puts in one frame (`Interp::for_each_binding`'s flat path).
    pub(crate) const FLAT_SLOTS: usize = 4;

    /// Rebind slot `i` (0: the first, innermost variable) of the frame
    /// `bind_all` made for a multi-variable binder in place, if nothing else
    /// refers to this environment; otherwise give `v` back.
    pub(crate) fn rebind_slot(&mut self, i: usize, v: Value) -> Result<(), Value> {
        match self.0.as_mut().and_then(Arc::get_mut) {
            Some(f) if i < f.slots.len() => {
                f.slots[i].binding = Binding::Val(v);
                f.refresh_thunk_flags();
                Ok(())
            }
            _ => Err(v),
        }
    }

    /// Bind the innermost local to `v` instead, in place, if nothing else
    /// refers to this environment; otherwise give `v` back.
    pub(crate) fn rebind_head(&mut self, v: Value) -> Result<(), Value> {
        match self.0.as_mut().and_then(Arc::get_mut) {
            Some(f) if !f.slots.is_empty() => {
                let last = f.slots.len() - 1;
                f.slots[last].binding = Binding::Val(v);
                f.refresh_thunk_flags();
                Ok(())
            }
            _ => Err(v),
        }
    }

    /// `self` extended with all bindings of `other` (oldest first). Safe to
    /// combine environments because local ids are unique per binding site.
    pub fn extend_from(&self, other: &Env) -> Env {
        let mut entries = Vec::new();
        other.for_each_slot(&mut |s| entries.push((s.id, s.binding.clone())));
        let mut out = self.clone();
        for (id, b) in entries.into_iter().rev() {
            if out.lookup(id).is_none() {
                out = out.bind(id, b);
            }
        }
        out
    }

    /// Whether any binding reachable in `self` satisfies `pred`.
    pub(crate) fn any_binding(&self, pred: &mut impl FnMut(&Binding) -> bool) -> bool {
        let mut cur = &self.0;
        while let Some(f) = cur {
            for s in f.slots.iter().rev() {
                if pred(&s.binding) {
                    return true;
                }
            }
            cur = &f.next.0;
        }
        false
    }

    /// Whether any binding reachable in `self` may hold a strong `Value`
    /// lazy callable (`LazyFcn` / `LazySet::Custom`), failing closed at depth
    /// 8. Used to verify that cached `ConstLazyEntry::LazyFcn` closures hold
    /// zero strong `Arc<Interp>` references.
    pub(crate) fn has_lazy_callable(&self) -> bool {
        self.has_lazy_callable_at(0)
    }

    fn has_lazy_callable_at(&self, depth: usize) -> bool {
        if depth >= 8 {
            return true;
        }
        self.any_binding(&mut |b| match b {
            Binding::Val(v) => v.has_lazy_callable(),
            Binding::Thunk(t) => {
                t.env.has_lazy_callable_at(depth + 1) || t.memo.as_ref().is_some_and(|m| m.any_ok(Value::has_lazy_callable))
            }
            Binding::Name(_, env) => env.has_lazy_callable_at(depth + 1),
            Binding::Op(OpVal::Lambda(lam)) => lam.env.has_lazy_callable_at(depth + 1),
            Binding::Op(OpVal::Ref(_)) => false,
            Binding::LetCache(LetCell::Owned(slot)) => slot.has_lazy_callable(),
            // `LetCell::Frame` holds only a `Weak` owned by the enclosing
            // `LetFrame` or `RecursiveFcn::apply_with_lazy`.
            Binding::LetCache(LetCell::Frame(..)) => false,
        })
    }

    /// Return a copy of `self` with every reachable `Value` transformed by `f`.
    ///
    /// Uses the bounded [`Self::has_lazy_callable`] probe strictly as a fast
    /// path (skipping environments proven free of lazy callables in O(1)) and
    /// transforms all potentially live captures iteratively with
    /// frame-identity memoization (`ptr_id`) so arbitrarily deep
    /// `Thunk`/`Name`/`Lambda` bindings are always detached and shared frames
    /// stay shared (`CODE-15`).
    pub(crate) fn map_values(&self, f: &impl Fn(&Value) -> Value) -> Env {
        if self.is_empty() || !self.has_lazy_callable() {
            return self.clone();
        }
        let mut memo: tlx_base::hash::FxMap<usize, Env> = tlx_base::hash::FxMap::default();
        let mut stack: Vec<(Env, bool)> = vec![(self.clone(), false)];
        while let Some((env, ready)) = stack.pop() {
            let id = env.ptr_id();
            if id == 0 || memo.contains_key(&id) {
                continue;
            }
            let Some(fr) = env.0.as_ref() else {
                continue;
            };
            if !ready {
                if !env.has_lazy_callable() {
                    memo.insert(id, env);
                    continue;
                }
                stack.push((env.clone(), true));
                if !fr.next.is_empty() && !memo.contains_key(&fr.next.ptr_id()) {
                    stack.push((fr.next.clone(), false));
                }
                for s in &fr.slots {
                    let child = match &s.binding {
                        Binding::Thunk(t) => Some(&t.env),
                        Binding::Name(_, e) => Some(e),
                        Binding::Op(OpVal::Lambda(lam)) => Some(&lam.env),
                        _ => None,
                    };
                    if let Some(c) = child {
                        if !c.is_empty() && !memo.contains_key(&c.ptr_id()) {
                            stack.push((c.clone(), false));
                        }
                    }
                }
                continue;
            }
            let resolve = |e: &Env, memo: &tlx_base::hash::FxMap<usize, Env>| -> Env {
                if e.is_empty() {
                    Env::default()
                } else {
                    memo.get(&e.ptr_id()).cloned().unwrap_or_else(|| e.clone())
                }
            };
            let next = resolve(&fr.next, &memo);
            let entries = fr.slots.iter().map(|s| {
                let b = match &s.binding {
                    Binding::Val(v) => Binding::Val(f(v)),
                    Binding::Thunk(t) => {
                        let new_env = resolve(&t.env, &memo);
                        if new_env.ptr_id() == t.env.ptr_id() {
                            Binding::Thunk(Arc::clone(t))
                        } else {
                            // `ThunkMemo` stores detached (`Weak<Interp>`) lazy
                            // callables and is shared via `Arc`, so detaching
                            // or reattaching `t.env` preserves memo identity.
                            Binding::Thunk(Arc::new(Thunk { expr: t.expr.clone(), env: new_env, memo: t.memo.clone() }))
                        }
                    }
                    Binding::Name(expr_id, e) => Binding::Name(*expr_id, resolve(e, &memo)),
                    Binding::Op(OpVal::Lambda(lam)) => Binding::Op(OpVal::Lambda(Arc::new(Lambda {
                        params: lam.params.clone(),
                        body: lam.body.clone(),
                        env: resolve(&lam.env, &memo),
                        effect_cache: std::sync::atomic::AtomicU8::new(lam.effect_cache.load(std::sync::atomic::Ordering::Relaxed)),
                    }))),
                    Binding::Op(OpVal::Ref(r)) => Binding::Op(OpVal::Ref(*r)),
                    Binding::LetCache(LetCell::Owned(slot)) => Binding::LetCache(LetCell::Owned(Arc::new(slot.map_values(f)))),
                    Binding::LetCache(LetCell::Frame(w, i)) => Binding::LetCache(LetCell::Frame(w.clone(), *i)),
                };
                (s.id, b)
            });
            let built = next.bind_all(entries);
            memo.insert(id, built);
        }
        memo.get(&self.ptr_id()).cloned().unwrap_or_else(|| self.clone())
    }

    /// Whether `self` and `other` certainly bind the same locals the same
    /// way: the same ids in the same order (and frames), representation-exact
    /// inert values (declining lazy values without forcing them), and by-name
    /// arguments of the same expression node in such environments. False when
    /// unsure (operator arguments, LET caches, lazy values).
    pub fn same_bindings(&self, other: &Env, prog: &Program) -> bool {
        let (mut a, mut b) = (&self.0, &other.0);
        loop {
            match (a, b) {
                (None, None) => return true,
                (Some(x), Some(y)) => {
                    if std::ptr::addr_eq(Arc::as_ptr(x), Arc::as_ptr(y)) {
                        return true;
                    }
                    let same = x.slots.len() == y.slots.len()
                        && x.slots.iter().zip(y.slots.iter()).all(|(s, t)| {
                            s.id == t.id
                                && match (&s.binding, &t.binding) {
                                    (Binding::Val(v), Binding::Val(w)) => {
                                        tlx_value::order::self_comparison_is_inert(v)
                                            && tlx_value::order::self_comparison_is_inert(w)
                                            && v.exact_eq(w)
                                    }
                                    (p, q) => match (p.by_name(prog), q.by_name(prog)) {
                                        (Some((e, env)), Some((f, fenv))) => Arc::ptr_eq(&e.kind, &f.kind) && env.same_bindings(fenv, prog),
                                        _ => false,
                                    },
                                }
                        });
                    if !same {
                        return false;
                    }
                    (a, b) = (&x.next.0, &y.next.0);
                }
                _ => return false,
            }
        }
    }

    /// Visits the bindings, innermost first.
    pub fn for_each_binding(&self, f: &mut dyn FnMut(&Binding)) {
        self.for_each_slot(&mut |s| f(&s.binding));
    }

    /// Collect all non-cache local bindings (innermost wins), failing closed
    /// (`None`) if any active binding is not a concrete `Binding::Val`.
    pub(crate) fn value_bindings(&self) -> Option<Vec<(LocalId, Value)>> {
        let mut seen = std::collections::HashSet::new();
        let mut out = Vec::new();
        let mut ok = true;
        self.for_each_slot(&mut |s| {
            if !ok || is_let_cache_key(s.id) || !seen.insert(s.id) {
                return;
            }
            match &s.binding {
                Binding::Val(v) => out.push((s.id, v.clone())),
                _ => ok = false,
            }
        });
        ok.then_some(out)
    }

    fn for_each_slot(&self, f: &mut dyn FnMut(&Slot)) {
        let mut cur = &self.0;
        while let Some(n) = cur {
            n.slots.iter().rev().for_each(&mut *f);
            cur = &n.next.0;
        }
    }

    /// The identity of this environment (of its innermost frame).
    pub(crate) fn id(&self) -> usize {
        self.0.as_ref().map_or(0, |n| Arc::as_ptr(n) as *const () as usize)
    }

    pub fn lookup(&self, id: LocalId) -> Option<&Binding> {
        let mut cur = &self.0;
        while let Some(n) = cur {
            // (A single binding, the common case, without a loop; the ids
            // of a frame are distinct.)
            match &n.slots {
                [s] if s.id == id => return Some(&s.binding),
                [_] => {}
                slots => {
                    if let Some(s) = slots.iter().find(|s| s.id == id) {
                        return Some(&s.binding);
                    }
                }
            }
            cur = &n.next.0;
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use tlx_sema::hir::DefId;

    use super::*;

    #[test]
    fn reserved_local_id_ranges_are_disjoint() {
        let l0 = LocalId(0);
        let l_max = LocalId(DEF_PRIMED_MIN - 1);
        let dp0 = def_value_key(DefId(0), true);
        let du0 = def_value_key(DefId(0), false);
        let lc0 = let_cache_key(DefId(0));
        let lc1 = let_cache_key(DefId(1));

        assert_ne!(lc0, AT);
        assert_ne!(lc0, lc1);
        assert!(!is_let_cache_key(AT));
        assert!(!is_let_cache_key(l0));
        assert!(!is_let_cache_key(l_max));
        assert!(!is_let_cache_key(dp0));
        assert!(!is_let_cache_key(du0));
        assert!(is_let_cache_key(lc0));
        assert!(is_let_cache_key(lc1));

        assert_eq!(def_of_value_key(AT), None);
        assert_eq!(def_of_value_key(lc0), None);
        assert_eq!(def_of_value_key(l0), None);
        assert_eq!(def_of_value_key(l_max), None);
        assert_eq!(def_of_value_key(dp0), Some((DefId(0), true)));
        assert_eq!(def_of_value_key(du0), Some((DefId(0), false)));
        assert_eq!(def_of_value_key(LocalId(DEF_PRIMED_MIN)), Some((DefId(DEF_PRIMED_TOP - DEF_PRIMED_MIN), true)));
        assert_eq!(def_of_value_key(LocalId(DEF_UNPRIMED_MIN)), Some((DefId(DEF_UNPRIMED_TOP - DEF_UNPRIMED_MIN), false)));

        // Both AT and DefId(0)'s LET cache coexist in either nesting order.
        let e1 = Env::default().bind_val(AT, Value::Int(2)).bind(lc0, Binding::LetCache(LetCell::with_value(Value::Int(10))));
        assert!(matches!(e1.lookup(AT), Some(Binding::Val(Value::Int(2)))));
        assert!(matches!(e1.lookup(lc0), Some(Binding::LetCache(_))));

        let e2 = Env::default().bind(lc0, Binding::LetCache(LetCell::with_value(Value::Int(10)))).bind_val(AT, Value::Int(2));
        assert!(matches!(e2.lookup(AT), Some(Binding::Val(Value::Int(2)))));
        assert!(matches!(e2.lookup(lc0), Some(Binding::LetCache(_))));
    }

    #[test]
    fn same_bindings_preserves_witnesses_and_declines_lazy_values_without_forcing() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use tlx_value::{LazyFcn, LazySet};

        #[derive(Debug)]
        struct NonEnumLazy(Arc<AtomicUsize>);
        impl LazyFcn for NonEnumLazy {
            fn domain(&self) -> tlx_value::Result<Value> {
                self.0.fetch_add(1, Ordering::Relaxed);
                Ok(Value::LazySet(Arc::new(LazySet::Seq(Value::set_from(vec![Value::Int(1)]).unwrap()))))
            }
            fn apply(&self, _: &Value) -> tlx_value::Result<Value> {
                self.0.fetch_add(1, Ordering::Relaxed);
                Ok(Value::FALSE)
            }
        }

        let dir = tlx_testkit::TempDir::with_spec("EnvSameBindings", "---- MODULE EnvSameBindings ----\n====\n", "");
        let prog = Program::load(&dir.join("EnvSameBindings.tla"), &[]).unwrap();
        let l0 = LocalId(0);
        let calls = Arc::new(AtomicUsize::new(0));
        let lazy_a = Value::LazyFcn(Arc::new(NonEnumLazy(calls.clone())));
        let lazy_b = Value::LazyFcn(Arc::new(NonEnumLazy(calls.clone())));
        let f_iv = Value::fcn_over(&Value::Interval(1, 2), vec![(Value::Int(1), Value::Int(10)), (Value::Int(2), Value::Int(20))]).unwrap();
        let f_enum = Value::fcn_rcd_from_pairs(vec![(Value::Int(1), Value::Int(10)), (Value::Int(2), Value::Int(20))]).unwrap();

        // Identical inert concrete values match.
        let e_iv1 = Env::default().bind_val(l0, f_iv.clone());
        let e_iv2 = Env::default().bind_val(l0, f_iv);
        assert!(e_iv1.same_bindings(&e_iv2, &prog));

        // Extensionally equal functions with different domain witnesses must not merge.
        let e_enum = Env::default().bind_val(l0, f_enum);
        assert!(!e_iv1.same_bindings(&e_enum, &prog));

        // Comparing lazy values (against concrete or lazy) declines reuse with zero forcing.
        let e_lazy1 = Env::default().bind_val(l0, lazy_a);
        let e_lazy2 = Env::default().bind_val(l0, lazy_b);
        assert!(!e_enum.same_bindings(&e_lazy1, &prog));
        assert!(!e_lazy1.same_bindings(&e_lazy2, &prog));
        assert_eq!(calls.load(Ordering::Relaxed), 0);
    }
}

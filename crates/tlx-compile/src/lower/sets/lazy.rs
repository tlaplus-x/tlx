//! Syntactic eager-set and lazy-preservation analysis for set lowering.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, ExprKind as H};

use super::super::*;

/// Traversal budget for syntactic eager-set checks.
pub(in crate::lower) const EAGER_DEPTH: usize = 8;
/// Traversal budget for `preserves_lazy_into` (deeper than `EAGER_DEPTH`
/// because wrapper operators around recursive `EXCEPT` mappers traverse
/// several AST layers while `seen` prevents cyclic expansion).
const LAZY_DEPTH: usize = 16;

/// Active `@` binding context during lazy-preservation analysis.
#[derive(Clone, Copy)]
enum AtLazy<'a> {
    /// Inherit `self.at` from an enclosing `except_path`.
    Outer,
    /// Inside a nested `H::Except` whose base already preserves lazy into its
    /// target shape; `@` carries the selected sub-shape.
    Inner(&'a Shape),
    /// Inside a nested `H::Except` whose base was already proved free of lazy
    /// sets and intervals (`expr_free_of_lazy_in`), so any sub-slot `@` is
    /// likewise free of lazy sets and intervals.
    Free,
}

/// Active operator expansion recorded on `seen` to prevent infinite recursion
/// and validate inductive `Shape::Seq` self-calls.
struct SeenDef {
    def: hir::DefId,
    params: Vec<LocalId>,
    /// Target `Shape::Seq` when `def` was entered at a sequence shape with at
    /// least one non-self-calling base branch.
    seq_shape: Option<Shape>,
}

/// Resolution outcome for a 0-ary `H::Apply { op: OpRef::Def(d), args: [] }`
/// under `(primed, st)`, owning the single precedence order shared across
/// lazy-preservation analyses: unprimed `LET`-cached IR, materialized
/// predicate shape (`Typing::def_sid`), or expandable operator body.
enum ZeroAryDef<'a> {
    Cached(Expr),
    Materialized(&'a Shape),
    Body { body: hir::Expr, env: LEnv, def: hir::DefId },
}

fn shape_has_interval_set(s: &Shape) -> bool {
    if matches!(s, Shape::Set { witness, .. } if *witness != tlx_layout::SetWitness::Enumerated) {
        return true;
    }
    let mut found = false;
    s.for_each_child(|c| found |= shape_has_interval_set(c));
    found
}

fn shape_free_of_lazy(s: &Shape) -> bool {
    !s.has_dynamic_witness() && !tlx_layout::layout::has_ref(s) && !shape_has_interval_set(s)
}

fn shape_preserves_lazy(src: &Shape, target: &Shape, mode: expr::SetMode) -> bool {
    if matches!(target, Shape::Ref(_)) {
        return true;
    }
    if src == target && !select::has_dyn_or_ref(src) {
        return true;
    }
    if let (Shape::Set { elem: se, witness: sw, .. }, Shape::Set { elem: te, witness: tw, .. }) = (src, target) {
        return (mode.is_extensional() || tw.accepts(*sw)) && shape_preserves_lazy(se, te, expr::SetMode::Exact);
    }
    shape_free_of_lazy(src) && !matches!(target, Shape::Set { .. })
}

fn mentions_def(e: &hir::Expr, def: hir::DefId, ip: &tlx_eval::Interp) -> bool {
    match &*e.kind {
        H::Apply { op: hir::OpRef::Def(d), .. } | H::OpArg(hir::OpRef::Def(d)) if ip.redirect_def(*d) == def => return true,
        H::Let { defs, body } => {
            if defs.iter().any(|d| match &ip.prog.defs[d.idx()].kind {
                hir::DefKind::Op(b) => mentions_def(b, def, ip),
                hir::DefKind::Fn { bounds, body } => bounds.iter().any(|b| mentions_def(&b.set, def, ip)) || mentions_def(body, def, ip),
                hir::DefKind::Pending => true,
            }) {
                return true;
            }
            return mentions_def(body, def, ip);
        }
        _ => {}
    }
    let mut found = false;
    tlx_sema::visit::children(e, &mut |c| {
        if !found && mentions_def(c, def, ip) {
            found = true;
        }
    });
    found
}

/// Whether `e` (peeling leading `LET` wrappers) has at least one syntactic
/// branch (`IF` / `CASE`) that does not self-call `def`.
fn has_non_self_branch(mut e: &hir::Expr, def: hir::DefId, ip: &tlx_eval::Interp) -> bool {
    while let H::Let { body, .. } = &*e.kind {
        e = body;
    }
    match &*e.kind {
        H::If { then, els, .. } => !mentions_def(then, def, ip) || !mentions_def(els, def, ip),
        H::Case { arms, other } => {
            arms.iter().any(|(_, v)| !mentions_def(v, def, ip)) || other.as_ref().is_some_and(|o| !mentions_def(o, def, ip))
        }
        _ => false,
    }
}

fn is_eager_set_depth(v: &Value, levels: usize) -> bool {
    levels == 0 || v.enum_elements().is_some_and(|es| es.iter().all(|x| is_eager_set_depth(x, levels - 1)))
}

fn shape_may_hold_set(s: &Shape) -> bool {
    let mut found = matches!(s, Shape::Set { .. } | Shape::Dyn | Shape::Ref(_));
    if !found {
        s.for_each_child(|c| found |= shape_may_hold_set(c));
    }
    found
}

fn value_has_lazy_or_interval(v: &Value) -> bool {
    match v {
        Value::Interval(..) | Value::LazySet(_) | Value::LazyFcn(_) => true,
        Value::Set(es) | Value::Tuple(es) => es.iter().any(value_has_lazy_or_interval),
        Value::Record(fs) => fs.iter().any(|(_, x)| value_has_lazy_or_interval(x)),
        Value::Fcn(ps, _) => ps.iter().any(|(k, x)| value_has_lazy_or_interval(k) || value_has_lazy_or_interval(x)),
        _ => false,
    }
}

/// Whether `v` contains a non-reducible `LazySet` whose normalization into a
/// `Shape::Set` would lose its lazy-set operand semantics under `\cap`/`\cup`/`\`.
pub(in crate::lower) fn has_non_reducible_lazy_set(v: &Value) -> bool {
    match v {
        Value::LazySet(ls) => match ls.as_ref() {
            tlx_value::LazySet::Enum(es) => es.iter().any(has_non_reducible_lazy_set),
            _ => !tlx_value::ops::is_reducible(v),
        },
        Value::Set(es) | Value::Tuple(es) => es.iter().any(has_non_reducible_lazy_set),
        Value::Record(fs) => fs.iter().any(|(_, x)| has_non_reducible_lazy_set(x)),
        Value::Fcn(ps, _) => ps.iter().any(|(k, x)| has_non_reducible_lazy_set(k) || has_non_reducible_lazy_set(x)),
        _ => false,
    }
}

/// Whether encoding constant `v` preserves all observable non-reducible
/// `LazySet` values under `mode`: `Exact` rejects any non-reducible lazy set;
/// `ActionIter` permits duplicate-free outer lazy containers (rejecting `Cup`
/// and `Union` to preserve enumeration multiplicity); `SetExt` also permits
/// `Cup` and finite `Union` whose elements contain no non-reducible lazy set.
pub(in crate::lower) fn const_preserves_lazy(v: &Value, mode: expr::SetMode) -> bool {
    const_preserves_lazy_at(v, mode, 0)
}

fn const_preserves_lazy_at(v: &Value, mode: expr::SetMode, depth: usize) -> bool {
    if mode == expr::SetMode::Exact {
        return !has_non_reducible_lazy_set(v);
    }
    if depth > 16 {
        return false;
    }
    match v {
        Value::Set(es) => !es.iter().any(has_non_reducible_lazy_set),
        Value::Interval(..) => true,
        Value::LazySet(ls) => match ls.as_ref() {
            tlx_value::LazySet::Enum(es) => !es.iter().any(has_non_reducible_lazy_set),
            tlx_value::LazySet::Subset(s) | tlx_value::LazySet::KSubset(_, s) | tlx_value::LazySet::Seq(s) => {
                const_preserves_lazy_at(s, mode, depth + 1)
            }
            tlx_value::LazySet::Product(ss) => ss.iter().all(|s| const_preserves_lazy_at(s, mode, depth + 1)),
            tlx_value::LazySet::RecordSet(fs) => fs.iter().all(|(_, s)| const_preserves_lazy_at(s, mode, depth + 1)),
            tlx_value::LazySet::FcnSet(dom, cod) => {
                const_preserves_lazy_at(dom, mode, depth + 1) && const_preserves_lazy_at(cod, mode, depth + 1)
            }
            tlx_value::LazySet::Cap(a, b) | tlx_value::LazySet::Diff(a, b) => {
                const_preserves_lazy_at(a, mode, depth + 1) && const_preserves_lazy_at(b, mode, depth + 1)
            }
            tlx_value::LazySet::Cup(a, b) if mode == expr::SetMode::SetExt => {
                a.is_set() && b.is_set() && const_preserves_lazy_at(a, mode, depth + 1) && const_preserves_lazy_at(b, mode, depth + 1)
            }
            tlx_value::LazySet::Union(outer) if mode == expr::SetMode::SetExt => union_outer_preserves_lazy(outer, depth + 1),
            tlx_value::LazySet::Nat | tlx_value::LazySet::Int | tlx_value::LazySet::StringSet => true,
            tlx_value::LazySet::Cup(_, _) | tlx_value::LazySet::Union(_) | tlx_value::LazySet::Any | tlx_value::LazySet::Custom(_) => false,
        },
        _ => !has_non_reducible_lazy_set(v),
    }
}

fn union_outer_preserves_lazy(outer: &Value, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match outer {
        Value::Set(es) => es.iter().all(|s| s.is_set() && const_preserves_lazy_at(s, expr::SetMode::SetExt, depth + 1)),
        Value::LazySet(ls) => match ls.as_ref() {
            tlx_value::LazySet::Enum(es) => es.iter().all(|s| s.is_set() && const_preserves_lazy_at(s, expr::SetMode::SetExt, depth + 1)),
            tlx_value::LazySet::Cup(a, b) | tlx_value::LazySet::Cap(a, b) | tlx_value::LazySet::Diff(a, b) => {
                union_outer_preserves_lazy(a, depth + 1) && union_outer_preserves_lazy(b, depth + 1)
            }
            tlx_value::LazySet::Subset(s) | tlx_value::LazySet::KSubset(_, s) => {
                const_preserves_lazy_at(s, expr::SetMode::SetExt, depth + 1)
            }
            _ => false,
        },
        _ => false,
    }
}

impl Lowerer<'_> {
    /// Whether `e` syntactically evaluates to an eager `Value::Set` on every
    /// path within `depth` steps (returning `false` when the budget expires,
    /// e.g. on recursive operators).
    pub(in crate::lower) fn constructs_eager_set(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        self.constructs_eager_levels(e, env, 1, depth)
    }

    /// Whether `e` evaluates to `levels` nested sets with `enum_elements()`
    /// (for `levels == 1`, a top-level `Value::Set`; each unary `UNION` adds a
    /// required eager-set level, matching `tlx_value::ops::big_union`).
    fn constructs_eager_levels(&self, e: &hir::Expr, env: &LEnv, levels: usize, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        if let Some(v) = self.const_value(e, env) {
            return (levels > 1 || matches!(v, Value::Set(_))) && is_eager_set_depth(&v, levels) && !typed::has_non_reducible_lazy_set(&v);
        }
        let (p, penv) = self.peel(e, env).unwrap_or_else(|| (e.clone(), env.clone()));
        match &*p.kind {
            H::SetEnum(es) => levels == 1 || es.iter().all(|x| self.constructs_eager_levels(x, &penv, levels - 1, depth - 1)),
            H::SetMap { expr: f, .. } => levels == 1 || self.constructs_eager_levels(f, &penv, levels - 1, depth - 1),
            H::Builtin { op: B::Union, args } if !self.ip.is_builtin_overridden(B::Union) => {
                self.constructs_eager_levels(&args[0], &penv, levels + 1, depth - 1)
            }
            H::SetFilter { bound, .. } => {
                (levels == 1
                    && (self
                        .const_value(&bound.set, &penv)
                        .is_some_and(|v| tlx_value::ops::is_reducible(&v) && !typed::has_non_reducible_lazy_set(&v))
                        || (matches!(&*bound.set.kind, H::Builtin { op: B::DotDot, .. }) && !self.ip.is_builtin_overridden(B::DotDot))))
                    || self.constructs_eager_levels(&bound.set, &penv, levels, depth - 1)
            }
            H::If { then, els, .. } => {
                self.constructs_eager_levels(then, &penv, levels, depth - 1) && self.constructs_eager_levels(els, &penv, levels, depth - 1)
            }
            H::Case { arms, other } => {
                arms.iter().all(|(_, v)| self.constructs_eager_levels(v, &penv, levels, depth - 1))
                    && other.as_ref().is_none_or(|o| self.constructs_eager_levels(o, &penv, levels, depth - 1))
            }
            H::Let { body, .. } => self.constructs_eager_levels(body, &penv, levels, depth - 1),
            H::Apply { op: hir::OpRef::Def(d), args } if !args.is_empty() => {
                self.def_target(*d, &penv).is_some_and(|(_, body, base, _)| self.constructs_eager_levels(&body, &base, levels, depth - 1))
            }
            _ => false,
        }
    }

    /// Whether building `e` into `shape` via `expr_into` / `ref_expr` is
    /// guaranteed not to normalize any nested or top-level non-reducible
    /// `LazySet` into `Value::Set`.
    pub(in crate::lower) fn preserves_lazy_into(&self, e: &hir::Expr, env: &LEnv, shape: &Shape, st: &St) -> bool {
        self.preserves_lazy_into_mode(e, env, shape, expr::SetMode::Exact, st)
    }

    /// Like `preserves_lazy_into`, parameterized by `mode`:
    /// - `SetMode::SetExt` relaxes only the outermost `Shape::Set` container
    ///   (including multiplicity), while every nested element still requires
    ///   `SetMode::Exact` and lazy-domain `SetFilter`s stay out of `expr_into`
    ///   so `typed_filter` enforces predicate totality.
    /// - `SetMode::ActionIter` allows duplicate-free outer `Times` while
    ///   rejecting lazy `UNION`/`\cup` deduplication, lazy-domain `SetFilter`
    ///   materialization, and requiring `SetMode::Exact` for elements.
    pub(in crate::lower) fn preserves_lazy_into_mode(
        &self,
        e: &hir::Expr,
        env: &LEnv,
        shape: &Shape,
        mode: expr::SetMode,
        st: &St,
    ) -> bool {
        let mut seen = Vec::new();
        self.preserves_lazy_into_in(e, env, shape, LAZY_DEPTH, mode, self.primed, st, AtLazy::Outer, &mut seen)
    }

    /// Encoded shape of state variable `v` when readable under `(primed, st)`.
    /// Unassigned primed reads (and unassigned/primed reads in `Init`) return
    /// `None` so they still delegate to the interpreter's error reporting.
    fn readable_var_shape(&self, v: hir::VarId, primed: bool, st: &St) -> Option<&Shape> {
        let readable = if st.init { !primed && st.assigned[v.idx()] } else { !primed || st.assigned[v.idx()] };
        readable.then(|| self.shape_of(self.var_ty(v.idx()))).flatten()
    }

    /// Encoded shape of a materialized 0-ary predicate definition `d` when
    /// lowered via `Lowerer::materialized` under `(primed, st)`.
    fn materialized_def_shape(&self, d: hir::DefId, primed: bool, st: &St) -> Option<&Shape> {
        self.mat.as_ref()?;
        if st.init || (primed && !st.all_assigned()) {
            return None;
        }
        let d = self.ip.redirect_def(d);
        if self.inline_stack.contains(&d) {
            return None;
        }
        let sid = *self.typing.def_sid.get(&d)?;
        let def = &self.ip.prog.defs[d.idx()];
        (def.params.is_empty() && matches!(def.kind, hir::DefKind::Op(_))).then(|| self.typing.shape(sid))
    }

    /// Resolve by-name parameter thunks (`LBind::Thunk`) without expanding
    /// 0-ary definitions, so lazy analysis checks `LET` caches, materialized
    /// definitions, and recursion guards at every 0-ary definition step.
    fn peel_thunks(&self, e: &hir::Expr, env: &LEnv) -> Option<(hir::Expr, LEnv)> {
        let (mut e, mut env) = (e.clone(), env.clone());
        for _ in 0..16 {
            match &*e.kind {
                H::Local(l) => match env.lookup(*l, &self.ip.prog) {
                    Some(LBind::Thunk(x, xenv)) => (e, env) = (x, xenv),
                    _ => return Some((e, env)),
                },
                _ => return Some((e, env)),
            }
        }
        None
    }

    /// Resolve a 0-ary definition `d` under `(primed, st)` in precedence order:
    /// 1. Unprimed `LET`-cached IR local (`let_cache_key`),
    /// 2. Materialized predicate definition (`Lowerer::materialized`),
    /// 3. Expandable 0-ary operator body (excluding active `inline_stack`).
    fn resolve_zero_ary_def(&self, d: hir::DefId, env: &LEnv, primed: bool, st: &St) -> Option<ZeroAryDef<'_>> {
        if !primed {
            if let Some(LBind::Ir(x)) = env.lookup(tlx_eval::env::let_cache_key(d), &self.ip.prog) {
                return Some(ZeroAryDef::Cached(x));
            }
        }
        if let Some(ds) = self.materialized_def_shape(d, primed, st) {
            return Some(ZeroAryDef::Materialized(ds));
        }
        let (params, body, base, def) = self.def_target(d, env)?;
        let def = def?;
        if !params.is_empty() || self.inline_stack.contains(&def) {
            return None;
        }
        Some(ZeroAryDef::Body { body, env: base, def })
    }

    /// Whether an already-lowered IR expression `x` cannot hold any lazy set
    /// or interval whose representation `target` would lose.
    fn ir_preserves_lazy(&self, x: &Expr, target: &Shape, mode: expr::SetMode) -> bool {
        match x.ty {
            Ty::Bool | Ty::Int => true,
            Ty::Enc(xsid) => shape_preserves_lazy(self.typing.shape(xsid), target, mode),
            Ty::Val => match &*x.kind {
                ExprKind::Const(v) => {
                    let is_set = matches!(target, Shape::Set { .. });
                    let cmode = if is_set { mode } else { expr::SetMode::Exact };
                    let ok_witness = match target {
                        Shape::Set { witness, .. } => mode.is_extensional() || witness.accepts_value(v),
                        _ => true,
                    };
                    const_preserves_lazy(v, cmode) && ok_witness
                }
                _ => false,
            },
        }
    }

    /// Whether `x` is guaranteed to hold no `LazySet` or `Value::Interval`
    /// anywhere inside it (so any field/element projection or sequence slice
    /// of it is also free of lazy sets and intervals).
    fn ir_free_of_lazy(&self, x: &Expr) -> bool {
        match x.ty {
            Ty::Bool | Ty::Int => true,
            Ty::Enc(xsid) => shape_free_of_lazy(self.typing.shape(xsid)),
            Ty::Val => matches!(&*x.kind, ExprKind::Const(v) if !value_has_lazy_or_interval(v)),
        }
    }

    /// Whether `e` is guaranteed to evaluate to a value containing no
    /// `LazySet` or `Value::Interval` anywhere inside it.
    fn expr_free_of_lazy(&self, e: &hir::Expr, env: &LEnv, depth: usize, primed: bool, st: &St, at: AtLazy<'_>) -> bool {
        let mut seen = Vec::new();
        self.expr_free_of_lazy_in(e, env, depth, primed, st, at, &mut seen)
    }

    #[allow(clippy::too_many_arguments)]
    fn expr_free_of_lazy_in(
        &self,
        e: &hir::Expr,
        env: &LEnv,
        depth: usize,
        primed: bool,
        st: &St,
        at: AtLazy<'_>,
        seen: &mut Vec<hir::DefId>,
    ) -> bool {
        if depth == 0 {
            return false;
        }
        if let Some(v) = self.const_value(e, env) {
            return !value_has_lazy_or_interval(&v);
        }
        let Some((p, penv)) = self.peel_thunks(e, env) else {
            return false;
        };
        match &*p.kind {
            H::Var(v) => self.readable_var_shape(*v, primed, st).is_some_and(shape_free_of_lazy),
            H::Builtin { op: B::Prime, args } if !st.init && !primed && args.len() == 1 => {
                self.expr_free_of_lazy_in(&args[0], &penv, depth - 1, true, st, at, seen)
            }
            H::Local(l) => matches!(penv.lookup(*l, &self.ip.prog), Some(LBind::Ir(x)) if self.ir_free_of_lazy(&x)),
            H::Apply { op: hir::OpRef::Def(d), args } if args.is_empty() => match self.resolve_zero_ary_def(*d, &penv, primed, st) {
                Some(ZeroAryDef::Cached(x)) => self.ir_free_of_lazy(&x),
                Some(ZeroAryDef::Materialized(ds)) => shape_free_of_lazy(ds),
                Some(ZeroAryDef::Body { body, env: base, def }) => {
                    if seen.contains(&def) {
                        return false;
                    }
                    seen.push(def);
                    let ok = self.expr_free_of_lazy_in(&body, &base, depth - 1, primed, st, at, seen);
                    seen.pop();
                    ok
                }
                None => false,
            },
            H::At => match at {
                AtLazy::Outer => self.at.as_ref().is_some_and(|x| self.ir_free_of_lazy(x)),
                AtLazy::Inner(s) => shape_free_of_lazy(s),
                AtLazy::Free => true,
            },
            H::Field { record, .. } | H::FnApp { func: record, .. } => {
                self.expr_free_of_lazy_in(record, &penv, depth - 1, primed, st, at, seen)
            }
            H::Builtin { op: op @ (B::Head | B::Tail | B::SubSeq), args } if !self.ip.is_builtin_overridden(*op) && !args.is_empty() => {
                self.expr_free_of_lazy_in(&args[0], &penv, depth - 1, primed, st, at, seen)
            }
            H::Builtin { op: op @ (B::Concat | B::Append | B::Cup | B::Cap | B::SetMinus), args }
                if !self.ip.is_builtin_overridden(*op) && args.len() == 2 =>
            {
                self.expr_free_of_lazy_in(&args[0], &penv, depth - 1, primed, st, at, seen)
                    && self.expr_free_of_lazy_in(&args[1], &penv, depth - 1, primed, st, at, seen)
            }
            H::Builtin { op: op @ (B::EmptyBag | B::BagCardinality | B::CopiesIn | B::BagIn | B::IsABag | B::SqSubseteq), .. }
                if !self.ip.is_builtin_overridden(*op) =>
            {
                true
            }
            H::Builtin { op: B::SetToBag, args } if !self.ip.is_builtin_overridden(B::SetToBag) && args.len() == 1 => {
                self.expr_free_of_lazy_in(&args[0], &penv, depth - 1, primed, st, at, seen)
            }
            H::Builtin { op: op @ (B::BagCup | B::BagDiff), args } if !self.ip.is_builtin_overridden(*op) && args.len() == 2 => {
                self.expr_free_of_lazy_in(&args[0], &penv, depth - 1, primed, st, at, seen)
                    && self.expr_free_of_lazy_in(&args[1], &penv, depth - 1, primed, st, at, seen)
            }
            H::Record(fs) => fs.iter().all(|(_, fe)| self.expr_free_of_lazy_in(fe, &penv, depth - 1, primed, st, at, seen)),
            H::Tuple(es) | H::SetEnum(es) => es.iter().all(|x| self.expr_free_of_lazy_in(x, &penv, depth - 1, primed, st, at, seen)),
            H::Except { base, updates } => {
                self.expr_free_of_lazy_in(base, &penv, depth - 1, primed, st, at, seen)
                    && updates.iter().all(|(_, val)| self.expr_free_of_lazy_in(val, &penv, depth - 1, primed, st, AtLazy::Free, seen))
            }
            H::If { then, els, .. } => {
                self.expr_free_of_lazy_in(then, &penv, depth - 1, primed, st, at, seen)
                    && self.expr_free_of_lazy_in(els, &penv, depth - 1, primed, st, at, seen)
            }
            H::Case { arms, other } => {
                arms.iter().all(|(_, v)| self.expr_free_of_lazy_in(v, &penv, depth - 1, primed, st, at, seen))
                    && other.as_ref().is_none_or(|o| self.expr_free_of_lazy_in(o, &penv, depth - 1, primed, st, at, seen))
            }
            H::Let { body, .. } => self.expr_free_of_lazy_in(body, &penv, depth - 1, primed, st, at, seen),
            _ => false,
        }
    }

    /// Project the static layout shape of a variable/field/application chain
    /// (returns `None` when the base has no static encoded shape).
    fn projected_shape(&self, e: &hir::Expr, env: &LEnv, depth: usize, primed: bool, st: &St, at: AtLazy<'_>) -> Option<Shape> {
        if depth == 0 {
            return None;
        }
        let (p, penv) = self.peel_thunks(e, env)?;
        match &*p.kind {
            H::Var(v) => self.readable_var_shape(*v, primed, st).cloned(),
            H::Builtin { op: B::Prime, args } if !st.init && !primed && args.len() == 1 => {
                self.projected_shape(&args[0], &penv, depth - 1, true, st, at)
            }
            H::Local(l) => match penv.lookup(*l, &self.ip.prog) {
                Some(LBind::Ir(x)) => self.shape_of(x.ty).cloned(),
                _ => None,
            },
            H::At => match at {
                AtLazy::Outer => self.at.as_ref().and_then(|x| self.shape_of(x.ty).cloned()),
                AtLazy::Inner(s) => Some(s.clone()),
                AtLazy::Free => None,
            },
            H::Field { record, field } => match self.projected_shape(record, &penv, depth - 1, primed, st, at)? {
                Shape::Record(fs) => {
                    let sym = tlx_value::Sym::new(field);
                    fs.iter().find(|(n, _)| *n == sym).map(|(_, s)| s.clone())
                }
                _ => None,
            },
            H::FnApp { func, .. } => match self.projected_shape(func, &penv, depth - 1, primed, st, at)? {
                Shape::Fcn { range, .. } | Shape::Map { range, .. } => Some(*range),
                Shape::Seq { elem, .. } => Some(*elem),
                Shape::Tuple(es) if !es.is_empty() && es.windows(2).all(|w| w[0] == w[1]) => Some(es[0].clone()),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether applying `func` (when it expands through primes, thunks, and
    /// 0-ary definitions to an `[x \in S |-> body]` constructor) produces a
    /// value preserving `shape` in `Exact` mode.
    #[allow(clippy::too_many_arguments)]
    fn fn_construct_app_preserves_lazy(
        &self,
        func: &hir::Expr,
        env: &LEnv,
        shape: &Shape,
        depth: usize,
        mut primed: bool,
        st: &St,
        at: AtLazy<'_>,
        seen: &mut Vec<SeenDef>,
    ) -> bool {
        if depth == 0 {
            return false;
        }
        let mut cur = func.clone();
        let mut cur_env = env.clone();
        let pushed = seen.len();
        let ok = 'resolve: {
            for _ in 0..16 {
                let Some((p, penv)) = self.peel_thunks(&cur, &cur_env) else {
                    break 'resolve false;
                };
                match &*p.kind {
                    H::Builtin { op: B::Prime, args } if !st.init && !primed && args.len() == 1 => {
                        primed = true;
                        cur = args[0].clone();
                        cur_env = penv;
                    }
                    H::Apply { op: hir::OpRef::Def(d), args } if args.is_empty() => {
                        let Some(ZeroAryDef::Body { body, env: base, def }) = self.resolve_zero_ary_def(*d, &penv, primed, st) else {
                            break 'resolve false;
                        };
                        if seen.iter().any(|s| s.def == def) {
                            break 'resolve false;
                        }
                        seen.push(SeenDef { def, params: Vec::new(), seq_shape: None });
                        cur = body;
                        cur_env = base;
                    }
                    H::FnConstruct { bounds, body } => {
                        if !bounds.iter().all(|b| b.vars.locals().iter().all(|l| penv.lookup(*l, &self.ip.prog).is_none())) {
                            break 'resolve false;
                        }
                        break 'resolve self.preserves_lazy_into_in(
                            body,
                            &penv,
                            shape,
                            depth - 1,
                            expr::SetMode::Exact,
                            primed,
                            st,
                            at,
                            seen,
                        );
                    }
                    _ => break 'resolve false,
                }
            }
            false
        };
        seen.truncate(pushed);
        ok
    }

    #[allow(clippy::too_many_arguments)]
    fn preserves_lazy_into_in(
        &self,
        e: &hir::Expr,
        env: &LEnv,
        shape: &Shape,
        depth: usize,
        mode: expr::SetMode,
        primed: bool,
        st: &St,
        at: AtLazy<'_>,
        seen: &mut Vec<SeenDef>,
    ) -> bool {
        let extensional = mode.is_extensional();
        if !shape_may_hold_set(shape) {
            return true;
        }
        if depth == 0 {
            return false;
        }
        if let Some(v) = self.const_value(e, env) {
            let is_set = matches!(shape, Shape::Set { .. });
            let cmode = if is_set { mode } else { expr::SetMode::Exact };
            let ok_witness = match shape {
                Shape::Set { witness, .. } => extensional || witness.accepts_value(&v),
                _ => true,
            };
            return const_preserves_lazy(&v, cmode) && ok_witness;
        }
        let Some((p, penv)) = self.peel_thunks(e, env) else {
            return false;
        };
        match &*p.kind {
            H::Var(v) => return self.readable_var_shape(*v, primed, st).is_some_and(|vs| shape_preserves_lazy(vs, shape, mode)),
            H::Builtin { op: B::Prime, args } if !st.init && !primed && args.len() == 1 => {
                return self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, mode, true, st, at, seen);
            }
            H::Local(l) => {
                if let Some(LBind::Ir(x)) = penv.lookup(*l, &self.ip.prog) {
                    return self.ir_preserves_lazy(&x, shape, mode);
                }
            }
            H::Apply { op: hir::OpRef::Def(d), args } if args.is_empty() => {
                return match self.resolve_zero_ary_def(*d, &penv, primed, st) {
                    Some(ZeroAryDef::Cached(x)) => self.ir_preserves_lazy(&x, shape, mode),
                    Some(ZeroAryDef::Materialized(ds)) => shape_preserves_lazy(ds, shape, mode),
                    Some(ZeroAryDef::Body { body, env: base, def }) => {
                        if seen.iter().any(|s| s.def == def) {
                            return false;
                        }
                        seen.push(SeenDef { def, params: Vec::new(), seq_shape: None });
                        let ok = self.preserves_lazy_into_in(&body, &base, shape, depth - 1, mode, primed, st, at, seen);
                        seen.pop();
                        ok
                    }
                    None => false,
                };
            }
            H::At => match at {
                AtLazy::Outer => {
                    if let Some(at_ir) = &self.at {
                        return self.ir_preserves_lazy(at_ir, shape, mode);
                    }
                }
                AtLazy::Inner(s) => return shape_preserves_lazy(s, shape, mode),
                AtLazy::Free => return false,
            },
            H::Field { .. } | H::FnApp { .. } => {
                if self.expr_free_of_lazy(&p, &penv, depth, primed, st, at) {
                    return true;
                }
                if let Some(proj) = self.projected_shape(&p, &penv, depth, primed, st, at) {
                    if shape_preserves_lazy(&proj, shape, mode) {
                        return true;
                    }
                }
                if let H::FnApp { func, .. } = &*p.kind {
                    if self.fn_construct_app_preserves_lazy(func, &penv, shape, depth - 1, primed, st, at, seen) {
                        return true;
                    }
                }
            }
            H::Except { base, updates } => {
                return self.preserves_lazy_except(base, updates, &penv, shape, depth - 1, primed, st, at, seen);
            }
            H::If { then, els, .. } => {
                return self.preserves_lazy_into_in(then, &penv, shape, depth - 1, mode, primed, st, at, seen)
                    && self.preserves_lazy_into_in(els, &penv, shape, depth - 1, mode, primed, st, at, seen);
            }
            H::Case { arms, other } => {
                return arms.iter().all(|(_, v)| self.preserves_lazy_into_in(v, &penv, shape, depth - 1, mode, primed, st, at, seen))
                    && other.as_ref().is_none_or(|o| self.preserves_lazy_into_in(o, &penv, shape, depth - 1, mode, primed, st, at, seen));
            }
            H::Let { body, .. } => return self.preserves_lazy_into_in(body, &penv, shape, depth - 1, mode, primed, st, at, seen),
            H::Apply { op: hir::OpRef::Def(d), args } if !args.is_empty() => {
                let def = self.ip.redirect_def(*d);
                if let Some(entry) = seen.iter().find(|s| s.def == def) {
                    if mode == expr::SetMode::SetExt && matches!(shape, Shape::Set { elem, .. } if !shape_may_hold_set(elem)) {
                        return true;
                    }
                    // Inductive `Shape::Seq` recursion: every recursive argument
                    // must stay unchanged or provably free of lazy sets/intervals
                    // so the base/step induction holds across all call depths.
                    return entry.seq_shape.as_ref().is_some_and(|s| s == shape)
                        && args.len() == entry.params.len()
                        && args.iter().zip(&entry.params).all(|(a, p)| {
                            matches!(&*a.kind, H::Local(l) if l == p) || self.expr_free_of_lazy(a, &penv, depth - 1, primed, st, at)
                        });
                }
                return self.def_target(*d, &penv).is_some_and(|(params, body, base, _)| {
                    if params.len() != args.len() {
                        return false;
                    }
                    let mut env2 = base;
                    for (param, arg) in params.iter().zip(args) {
                        if self.ip.prog.locals[param.idx()].arity == 0 {
                            env2 = env2.bind(*param, LBind::Thunk(arg.clone(), penv.clone()));
                        }
                    }
                    let seq_shape = (matches!(shape, Shape::Seq { .. }) && has_non_self_branch(&body, def, self.ip)).then(|| shape.clone());
                    seen.push(SeenDef { def, params, seq_shape });
                    let ok = self.preserves_lazy_into_in(&body, &env2, shape, depth - 1, mode, primed, st, at, seen);
                    seen.pop();
                    ok
                });
            }
            _ => {}
        }
        let exact = expr::SetMode::Exact;
        match (&*p.kind, shape) {
            (H::SetEnum(es), Shape::Set { elem, .. }) => {
                es.iter().all(|x| self.preserves_lazy_into_in(x, &penv, elem, depth - 1, exact, primed, st, at, seen))
            }
            (H::SetMap { expr: f, .. }, Shape::Set { elem, .. }) => {
                self.preserves_lazy_into_in(f, &penv, elem, depth - 1, exact, primed, st, at, seen)
            }
            (H::SetFilter { bound, .. }, Shape::Set { .. }) => {
                // Only filters over provably reducible domains are eager in TLC;
                // lazy-domain filters (`SUBSET`, `\X`, non-reducible constants)
                // fall through to `typed_filter`, which gates materialization on
                // `total_filter_predicate` and otherwise keeps the branch boxed.
                self.const_value(&bound.set, &penv)
                    .is_some_and(|v| tlx_value::ops::is_reducible(&v) && !typed::has_non_reducible_lazy_set(&v))
                    || (matches!(&*bound.set.kind, H::Builtin { op: B::DotDot, .. }) && !self.ip.is_builtin_overridden(B::DotDot))
                    || self.preserves_lazy_into_in(&bound.set, &penv, shape, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::DotDot, args }, Shape::Set { elem, witness, .. })
                if (extensional || *witness != tlx_layout::SetWitness::Enumerated)
                    && !self.ip.is_builtin_overridden(B::DotDot)
                    && args.len() == 2
                    && matches!(&**elem, Shape::Never | Shape::Int { .. }) =>
            {
                true
            }
            (H::Builtin { op: B::Times, args }, Shape::Set { elem, .. }) if extensional && !self.ip.is_builtin_overridden(B::Times) => {
                let [a, b] = args.as_slice() else { return false };
                matches!(&**elem, Shape::Tuple(parts) if parts.len() == 2
                    && self.preserves_lazy_into_in(a, &penv, &Shape::Set { elem: Box::new(parts[0].clone()), max_card: usize::MAX, witness: tlx_layout::SetWitness::Enumerated }, depth - 1, mode, primed, st, at, seen)
                    && self.preserves_lazy_into_in(b, &penv, &Shape::Set { elem: Box::new(parts[1].clone()), max_card: usize::MAX, witness: tlx_layout::SetWitness::Enumerated }, depth - 1, mode, primed, st, at, seen))
            }
            (H::Builtin { op: B::Union, args }, Shape::Set { .. }) if !self.ip.is_builtin_overridden(B::Union) => {
                // Lazy `UNION` preserves enumeration multiplicity (e.g.
                // `UNION {a \X a, a \X b}` in assignment bounds), so only relax
                // inner members under `SetExt` while keeping element witness
                // checks intact.
                if mode == expr::SetMode::SetExt {
                    let (ap, apenv) = self.peel_in(&args[0], &penv, primed).unwrap_or_else(|| (args[0].clone(), penv.clone()));
                    match &*ap.kind {
                        H::SetEnum(es) => {
                            es.iter().all(|x| self.preserves_lazy_into_in(x, &apenv, shape, depth - 1, mode, primed, st, at, seen))
                        }
                        H::SetMap { expr: f, .. } => self.preserves_lazy_into_in(f, &apenv, shape, depth - 1, mode, primed, st, at, seen),
                        _ => {
                            let outer = Shape::Set {
                                elem: Box::new(shape.clone()),
                                max_card: usize::MAX,
                                witness: tlx_layout::SetWitness::Enumerated,
                            };
                            self.preserves_lazy_into_in(&args[0], &penv, &outer, depth - 1, exact, primed, st, at, seen)
                        }
                    }
                } else {
                    let inner = match shape {
                        Shape::Set { elem, max_card, .. } => {
                            Shape::Set { elem: elem.clone(), max_card: *max_card, witness: tlx_layout::SetWitness::Enumerated }
                        }
                        _ => shape.clone(),
                    };
                    let outer = Shape::Set { elem: Box::new(inner), max_card: usize::MAX, witness: tlx_layout::SetWitness::Enumerated };
                    self.preserves_lazy_into_in(&args[0], &penv, &outer, depth - 1, exact, primed, st, at, seen)
                }
            }
            (H::Builtin { op: op @ (B::Cap | B::SetMinus), args }, Shape::Set { witness, .. })
                if (extensional || *witness != tlx_layout::SetWitness::Interval)
                    && !self.ip.is_builtin_overridden(*op)
                    && args.len() == 2 =>
            {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, expr::SetMode::SetExt, primed, st, at, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, shape, depth - 1, expr::SetMode::SetExt, primed, st, at, seen)
            }
            (H::Builtin { op: B::Cup, args }, Shape::Set { .. }) if !self.ip.is_builtin_overridden(B::Cup) && args.len() == 2 => {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, exact, primed, st, at, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, shape, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::Concat, args }, Shape::Seq { .. }) if !self.ip.is_builtin_overridden(B::Concat) && args.len() == 2 => {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, exact, primed, st, at, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, shape, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: op @ (B::SubSeq | B::Tail), args }, Shape::Seq { .. })
                if !self.ip.is_builtin_overridden(*op) && !args.is_empty() =>
            {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::Append, args }, Shape::Seq { elem, .. })
                if !self.ip.is_builtin_overridden(B::Append) && args.len() == 2 =>
            {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, exact, primed, st, at, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, elem, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::Head, args }, _) if !self.ip.is_builtin_overridden(B::Head) && args.len() == 1 => {
                self.expr_free_of_lazy(&args[0], &penv, depth - 1, primed, st, at)
            }
            (H::Record(fields), Shape::Record(fs)) if fields.len() == fs.len() => fs.iter().all(|(name, fshape)| {
                fields
                    .iter()
                    .find(|(n, _)| tlx_value::Sym::new(n) == *name)
                    .is_some_and(|(_, fe)| self.preserves_lazy_into_in(fe, &penv, fshape, depth - 1, exact, primed, st, at, seen))
            }),
            (H::Record(fields), Shape::Union(arms)) => {
                let mut names: Vec<tlx_value::Sym> = fields.iter().map(|(n, _)| tlx_value::Sym::new(n)).collect();
                names.sort();
                arms.iter()
                    .find(|a| matches!(a, Shape::Record(fs) if fs.len() == names.len() && fs.iter().map(|f| f.0).eq(names.iter().copied())))
                    .is_some_and(|arm| self.preserves_lazy_into_in(&p, &penv, arm, depth - 1, exact, primed, st, at, seen))
            }
            (H::Tuple(es), Shape::Tuple(shapes)) if es.len() == shapes.len() => es
                .iter()
                .zip(shapes.iter())
                .all(|(x, xs)| self.preserves_lazy_into_in(x, &penv, xs, depth - 1, exact, primed, st, at, seen)),
            (H::Tuple(es), Shape::Seq { elem, .. }) => {
                es.iter().all(|x| self.preserves_lazy_into_in(x, &penv, elem, depth - 1, exact, primed, st, at, seen))
            }
            (H::FnConstruct { body, .. }, Shape::Tuple(shapes)) => {
                shapes.iter().all(|xs| self.preserves_lazy_into_in(body, &penv, xs, depth - 1, exact, primed, st, at, seen))
            }
            (H::FnConstruct { body, .. }, Shape::Seq { elem, .. }) => {
                self.preserves_lazy_into_in(body, &penv, elem, depth - 1, exact, primed, st, at, seen)
            }
            (H::FnConstruct { body, .. }, Shape::Fcn { range, .. }) => {
                self.preserves_lazy_into_in(body, &penv, range, depth - 1, exact, primed, st, at, seen)
            }
            (H::FnConstruct { bounds, body }, Shape::Map { key, range, .. }) => {
                let dom_ok = !shape_may_hold_set(key)
                    || matches!(bounds.as_slice(), [b] if self.preserves_lazy_into_in(&b.set, &penv, &Shape::Set { elem: key.clone(), max_card: usize::MAX, witness: tlx_layout::SetWitness::Enumerated }, depth - 1, exact, primed, st, at, seen));
                dom_ok && self.preserves_lazy_into_in(body, &penv, range, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::ColonGt, args }, Shape::Map { key, range, .. }) if !self.ip.is_builtin_overridden(B::ColonGt) => {
                self.preserves_lazy_into_in(&args[0], &penv, key, depth - 1, exact, primed, st, at, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, range, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::AtAt, args }, Shape::Map { .. } | Shape::Fcn { .. }) if !self.ip.is_builtin_overridden(B::AtAt) => {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, exact, primed, st, at, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, shape, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::EmptyBag, .. }, Shape::Map { .. } | Shape::Ref(_)) if !self.ip.is_builtin_overridden(B::EmptyBag) => true,
            (H::Builtin { op: B::SetToBag, args }, Shape::Map { key, .. })
                if !self.ip.is_builtin_overridden(B::SetToBag) && args.len() == 1 =>
            {
                !shape_may_hold_set(key)
                    || self.preserves_lazy_into_in(
                        &args[0],
                        &penv,
                        &Shape::Set { elem: key.clone(), max_card: usize::MAX, witness: tlx_layout::SetWitness::Enumerated },
                        depth - 1,
                        expr::SetMode::SetExt,
                        primed,
                        st,
                        at,
                        seen,
                    )
            }
            (H::Builtin { op: op @ (B::BagCup | B::BagDiff), args }, Shape::Map { .. })
                if !self.ip.is_builtin_overridden(*op) && args.len() == 2 =>
            {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, exact, primed, st, at, seen)
                    && self.preserves_lazy_into_in(&args[1], &penv, shape, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::BagToSet, args }, Shape::Set { elem, .. })
                if !self.ip.is_builtin_overridden(B::BagToSet) && args.len() == 1 =>
            {
                !shape_may_hold_set(elem) || self.expr_free_of_lazy(&args[0], &penv, depth - 1, primed, st, at)
            }
            (H::Record(fs), Shape::Ref(_)) => {
                fs.iter().all(|(_, fe)| self.preserves_lazy_into_in(fe, &penv, shape, depth - 1, exact, primed, st, at, seen))
            }
            (H::Tuple(es) | H::SetEnum(es), Shape::Ref(_)) => {
                es.iter().all(|x| self.preserves_lazy_into_in(x, &penv, shape, depth - 1, exact, primed, st, at, seen))
            }
            (
                H::Builtin { op: op @ (B::ColonGt | B::AtAt | B::SetToBag | B::BagCup | B::BagDiff | B::Concat | B::Append), args },
                Shape::Ref(_),
            ) if !self.ip.is_builtin_overridden(*op) => {
                args.iter().all(|x| self.preserves_lazy_into_in(x, &penv, shape, depth - 1, exact, primed, st, at, seen))
            }
            (H::Builtin { op: op @ (B::Head | B::Tail), args }, Shape::Ref(_))
                if !self.ip.is_builtin_overridden(*op) && args.len() == 1 =>
            {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, exact, primed, st, at, seen)
            }
            (H::Builtin { op: B::SubSeq, args }, Shape::Ref(_)) if !self.ip.is_builtin_overridden(B::SubSeq) && args.len() == 3 => {
                self.preserves_lazy_into_in(&args[0], &penv, shape, depth - 1, exact, primed, st, at, seen)
            }
            (
                H::At
                | H::Num(_)
                | H::Str(_)
                | H::And(_)
                | H::Or(_)
                | H::Builtin {
                    op:
                        B::Plus
                        | B::Minus
                        | B::Mul
                        | B::Div
                        | B::Mod
                        | B::Pow
                        | B::Gcd
                        | B::Neg
                        | B::Cardinality
                        | B::Len
                        | B::Not
                        | B::Implies
                        | B::Equiv
                        | B::Eq
                        | B::Neq
                        | B::Lt
                        | B::Le
                        | B::Gt
                        | B::Ge
                        | B::In
                        | B::NotIn
                        | B::SubsetEq
                        | B::IsFiniteSet,
                    ..
                },
                Shape::Ref(_),
            ) => true,
            (H::Builtin { op: op @ (B::BagCardinality | B::CopiesIn | B::BagIn | B::IsABag | B::SqSubseteq), .. }, Shape::Ref(_))
                if !self.ip.is_builtin_overridden(*op) =>
            {
                true
            }
            _ => false,
        }
    }

    /// Lazy-preservation check for `[base EXCEPT !k... = val, ...]`.
    #[allow(clippy::too_many_arguments)]
    fn preserves_lazy_except(
        &self,
        base: &hir::Expr,
        updates: &[(Vec<hir::ExceptKey>, hir::Expr)],
        env: &LEnv,
        shape: &Shape,
        depth: usize,
        primed: bool,
        st: &St,
        at: AtLazy<'_>,
        seen: &mut Vec<SeenDef>,
    ) -> bool {
        if !self.preserves_lazy_into_in(base, env, shape, depth, expr::SetMode::Exact, primed, st, at, seen) {
            return false;
        }
        for (keys, val) in updates {
            let mut targets = Vec::new();
            if !self.collect_except_targets(shape, keys, env, &mut targets) {
                return false;
            }
            for target in targets {
                if !self.preserves_lazy_into_in(val, env, target, depth, expr::SetMode::Exact, primed, st, AtLazy::Inner(target), seen) {
                    return false;
                }
            }
        }
        true
    }

    /// Collect all sub-shapes reachable along `keys` from `shape`. Returns
    /// `false` if any path step cannot be statically resolved to sub-shapes.
    fn collect_except_targets<'a>(&self, shape: &'a Shape, keys: &[hir::ExceptKey], env: &LEnv, out: &mut Vec<&'a Shape>) -> bool {
        let Some((first, rest)) = keys.split_first() else {
            out.push(shape);
            return true;
        };
        match shape {
            Shape::Ref(_) => {
                out.push(shape);
                true
            }
            Shape::Union(arms) => {
                if arms.iter().any(|a| matches!(a, Shape::Dyn | Shape::Ref(_) | Shape::Union(_))) {
                    return false;
                }
                let mut any_fn = false;
                for arm in arms.iter() {
                    if !matches!(arm, Shape::Record(_) | Shape::Tuple(_) | Shape::Seq { .. } | Shape::Fcn { .. } | Shape::Map { .. }) {
                        continue;
                    }
                    any_fn = true;
                    if !self.collect_except_targets(arm, keys, env, out) {
                        return false;
                    }
                }
                any_fn
            }
            Shape::Record(fields) => match first {
                hir::ExceptKey::Field(f) => {
                    let sym = tlx_value::Sym::new(f);
                    match fields.iter().find(|(n, _)| *n == sym) {
                        Some((_, fs)) => self.collect_except_targets(fs, rest, env, out),
                        None => true,
                    }
                }
                hir::ExceptKey::Index(ix) if ix.len() == 1 => match self.const_value(&ix[0], env) {
                    Some(Value::Str(sym)) => match fields.iter().find(|(n, _)| *n == sym) {
                        Some((_, fs)) => self.collect_except_targets(fs, rest, env, out),
                        None => true,
                    },
                    Some(_) => false,
                    None => fields.iter().all(|(_, fs)| self.collect_except_targets(fs, rest, env, out)),
                },
                hir::ExceptKey::Index(_) => false,
            },
            Shape::Fcn { range, .. } | Shape::Map { range, .. } => self.collect_except_targets(range, rest, env, out),
            Shape::Seq { elem, .. } => match first {
                hir::ExceptKey::Index(ix) if ix.len() == 1 => self.collect_except_targets(elem, rest, env, out),
                _ => false,
            },
            Shape::Tuple(elems) => match first {
                hir::ExceptKey::Index(ix) if ix.len() == 1 => match self.const_value(&ix[0], env) {
                    Some(Value::Int(k)) => {
                        if k >= 1 && (k as usize) <= elems.len() {
                            self.collect_except_targets(&elems[k as usize - 1], rest, env, out)
                        } else {
                            true
                        }
                    }
                    Some(_) => false,
                    None => elems.iter().all(|es| self.collect_except_targets(es, rest, env, out)),
                },
                _ => false,
            },
            _ => false,
        }
    }
}

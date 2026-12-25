//! Structural set `CHOOSE` recursion lowered to iterative IR loops.
//!
//! Specifications frequently reduce a finite set `T` by repeatedly picking an
//! element with `LET x == CHOOSE y \in T : TRUE` and recursing on `T \ {x}`
//! (with zero or more invariant extra parameters passed through unchanged):
//!
//! ```tla
//! Sum(S, f) == LET RECURSIVE S2(_)
//!                  S2(T) == IF T = {} THEN 0
//!                           ELSE LET x == CHOOSE y \in T : TRUE IN f[x] + S2(T \ {x})
//!              IN S2(S)
//!
//! OrderSet(S) == IF S = {} THEN <<>>
//!                ELSE LET e == CHOOSE e \in S : TRUE
//!                     IN Append(OrderSet(S \ {e}), e)
//! ```
//!
//! Both shapes visit every element of `T` once in TLC's `CHOOSE` order. The
//! general recursive path either unrolls `RECURSION_UNROLL` levels and hands
//! the rest to the interpreter, or executes O(|T|^2) `T \ {x}` set allocations
//! and fails to infer a sequence capacity from `<<>>`.
//!
//! This module lowers two structural set-recursion families onto existing IR
//! loops (`Fold` and `Collect` / `SeqIndex` / `IntRange` — no new IR opcodes):
//!
//! - **`SetStep::Sum`**: base `0`, step `G + d(..., T \ {x}, ...)` or
//!   `d(..., T \ {x}, ...) + G` for pure, single-sign, non-action-level addends
//!   independent of `T` and `d` (`Fold`, matching `lower/fold.rs`).
//! - **`SetStep::SeqCollect`**: base `<<>>`, forward step
//!   `<<G>> \o d(..., T \ {x}, ...)` (`Collect` in TLC order) or reverse step
//!   `Append(d(..., T \ {x}, ...), G)` / `d(..., T \ {x}, ...) \o <<G>>`
//!   (forward `Collect` into a bounded sequence followed by a reversing
//!   `Collect` over `1..Len(all)`, requiring `G` to create no strings so
//!   string-ID interning order is preserved; any runtime error in `G` fails and
//!   delegates back to the interpreter for exact TLC error order).

use tlx_base::hash::FxSet;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefId, DefKind, ExprKind as H, LocalId, OpRef};

use super::seq_rec::{is_empty_seq, is_param, peel_lets, split_recursion};
use super::*;

/// Maximum HIR nodes inspected while checking element/addend stability (bounds
/// repeated thunk/operator expansions in addition to `seen_defs` DAG sharing).
const STABILITY_BUDGET: usize = 4_096;

/// Maximum sequence capacity materialized by a structural set-to-sequence
/// `Collect` loop (bounds per-frame sequence buffers in native backends).
const MAX_SET_SEQ_COLLECT_CAP: usize = 1_024;

/// Maximum peeled outer/step `LET` definitions inspected when attaching used
/// local helpers to a step expression.
const MAX_PEELED_LETS: usize = 64;

/// Matched structural set `CHOOSE` recursion shape.
struct SetRecMatch {
    /// Index of the stepping set parameter in `params`.
    set_idx: usize,
    /// The 0-ary `LET` definition `x == CHOOSE y \in params[set_idx] : TRUE`.
    x_def: DefId,
    /// The matched recursion step family.
    step: SetStep,
}

/// The iterative loop family a structural set recursion reduces to.
enum SetStep {
    /// Base `0`; step `addend + d(..., T \ {x}, ...)` (`rec_first = false`)
    /// or `d(..., T \ {x}, ...) + addend` (`rec_first = true`).
    Sum { addend: hir::Expr, rec_first: bool },
    /// Base `<<>>`; forward `<<elem>> \o d(..., T \ {x}, ...)` (`reverse = false`)
    /// or reverse `Append(d(..., T \ {x}, ...), elem)` /
    /// `d(..., T \ {x}, ...) \o <<elem>>` (`reverse = true`).
    SeqCollect { elem: hir::Expr, reverse: bool, op: B },
}

#[derive(Clone, Copy)]
struct AddendCtx {
    p: LocalId,
    d: DefId,
    x_def: DefId,
    rec_first: bool,
}

/// Per-environment traversal state sharing one cumulative node budget across
/// thunk/operator expansions.
struct StabilityWalk<'a> {
    bound: Vec<LocalId>,
    seen_defs: FxSet<DefId>,
    budget: &'a mut usize,
}

impl<'a> StabilityWalk<'a> {
    fn new(bound: Vec<LocalId>, budget: &'a mut usize) -> Self {
        Self { bound, seen_defs: FxSet::default(), budget }
    }
}

impl Lowerer<'_> {
    /// The application `d(args...)` of a structural set `CHOOSE` recursion
    /// (sum or sequence collection) over one stepping set parameter and zero or
    /// more invariant extra parameters; `None` keeps the general path.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn set_rec_call(
        &mut self,
        d: DefId,
        params: &[LocalId],
        body: &hir::Expr,
        base: &LEnv,
        args: &[hir::Expr],
        env: &LEnv,
        st: &St,
        into: Option<ShapeId>,
    ) -> Option<Expr> {
        // A primed context reads `x` through the prime, not the LET cache.
        if self.primed || !self.ip.is_recursive(d) || self.ip.is_action_level(d) || self.calls.compiling(d) {
            return None;
        }
        if params.is_empty() || params.len() != args.len() {
            return None;
        }
        if params.iter().any(|p| self.ip.prog.locals[p.idx()].arity > 0) {
            return None;
        }
        // Constant applications are unrolled and folded by the general path.
        if self.const_driven_call(args, env) {
            return None;
        }
        if self.hir_volatile(body, base, 0) || args.iter().any(|a| self.hir_volatile(a, env, 0)) {
            return None;
        }
        let matched = match_set_recursion(body, d, params, &self.ip.prog)?;
        // Only the standard operators: the lowerer never specializes an
        // overridden builtin (`lower/typed.rs`).
        match &matched.step {
            SetStep::Sum { .. } => {
                if into.is_some() || [B::Plus, B::SetMinus, B::Eq, B::Neq].into_iter().any(|op| self.ip.is_builtin_overridden(op)) {
                    return None;
                }
            }
            SetStep::SeqCollect { op, .. } => {
                if [*op, B::SetMinus, B::Eq, B::Neq].into_iter().any(|b| self.ip.is_builtin_overridden(b)) {
                    return None;
                }
            }
        }
        let mark = self.frame.snapshot();
        let out = self.set_rec_attempt(d, params, base, args, env, st, into, matched);
        if out.is_none() {
            self.frame.restore(mark);
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn set_rec_attempt(
        &mut self,
        d: DefId,
        params: &[LocalId],
        base: &LEnv,
        args: &[hir::Expr],
        env: &LEnv,
        st: &St,
        into: Option<ShapeId>,
        matched: SetRecMatch,
    ) -> Option<Expr> {
        let (s, extra_env, arg_binds) = self.lower_rec_args(d, params, base, args, env, st, matched.set_idx)?;
        if self.expr_unwind {
            return None;
        }
        let (elem_expr, rec_first, is_seq) = match &matched.step {
            SetStep::Sum { addend, rec_first } => (addend, *rec_first, false),
            SetStep::SeqCollect { elem, reverse, .. } => (elem, *reverse, true),
        };
        let ctx = AddendCtx { p: params[matched.set_idx], d, x_def: matched.x_def, rec_first };
        if !self.addend_stable(elem_expr, &extra_env, ctx) {
            return None;
        }
        let (src, ety) = self.lower_set_rec_source(s, is_seq)?;
        let result = match matched.step {
            SetStep::Sum { addend, .. } => self.lower_set_sum(matched.x_def, &addend, &extra_env, src, ety, st)?,
            SetStep::SeqCollect { elem, reverse, .. } => {
                self.lower_set_seq_collect(matched.x_def, &elem, reverse, &extra_env, src, ety, st, into)?
            }
        };
        Some(let_in(arg_binds.into_iter().rev(), result))
    }

    /// Lower the stepping set argument into a duplicate-free, TLC-ordered typed
    /// iteration source.
    fn lower_set_rec_source(&mut self, s: Expr, allow_general_sources: bool) -> Option<(Expr, Ty)> {
        let s = self.set_operand(s);
        if self.is_ref(s.ty) {
            return None;
        }
        let ok_input = matches!(self.shape_of(s.ty), Some(Shape::Set { .. }))
            || (allow_general_sources
                && (self.peel_sorted_map_domain(&s).is_some()
                    || matches!(&*s.kind, ExprKind::ValOp { op: B::DotDot, .. })
                    || matches!(&*s.kind, ExprKind::Const(Value::Set(_) | Value::Interval(..)))));
        if !ok_input {
            return None;
        }
        let (src, ety) = self.typed_iter_in(s, false);
        if !src.is_typed_source() {
            return None;
        }
        // `const_iter` falls back to `ConstWords` of a `Shape::Set` without
        // wrapping in `OrderedSet`; accept that fallback only when encoded
        // order is TLC order.
        if matches!(&*src.kind, ExprKind::ConstWords(_)) {
            let Some(Shape::Set { elem, .. }) = self.shape_of(src.ty) else { return None };
            if !crate::encoded_order::order_safe(elem) {
                return None;
            }
        }
        Some((src, ety))
    }

    fn lower_set_sum(&mut self, x_def: DefId, addend: &hir::Expr, extra_env: &LEnv, src: Expr, ety: Ty, st: &St) -> Option<Expr> {
        let t = self.iter_temp(ety, &src);
        // `x` is the element: bound where the LET cache of `x` is looked up.
        let env2 = extra_env.bind(tlx_eval::env::let_cache_key(x_def), LBind::Ir(temp_ref(ety, t)));
        let g = self.with_guarded_branch(true, |this| this.expr(addend, &env2, st));
        if self.expr_unwind {
            return None;
        }
        let g = self.as_int(g).ok()?;
        let r = self.int_range(&g)?;
        if !fold::same_sign_sum((0, 0), r) {
            return None;
        }
        Some(Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: t, set: src, body: g }))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_set_seq_collect(
        &mut self,
        x_def: DefId,
        elem: &hir::Expr,
        reverse: bool,
        extra_env: &LEnv,
        src: Expr,
        ety: Ty,
        st: &St,
        into: Option<ShapeId>,
    ) -> Option<Expr> {
        let cap = self.iter_bound(&src)?;
        if cap > MAX_SET_SEQ_COLLECT_CAP || cap as i64 > tlx_value::limits::growth_limit() {
            return None;
        }
        let t = self.iter_temp(ety, &src);
        // `x` is the element: bound where the LET cache of `x` is looked up.
        let env2 = extra_env.bind(tlx_eval::env::let_cache_key(x_def), LBind::Ir(temp_ref(ety, t)));
        let dest_elem = into.and_then(|sid| match self.typing.shape(sid) {
            Shape::Seq { elem: de, .. } if !select::has_dyn_or_ref(de) && !matches!(de.as_ref(), Shape::Never) => Some(de.as_ref().clone()),
            _ => None,
        });
        let g = self.with_guarded_branch(true, |this| match dest_elem {
            Some(de) if this.preserves_lazy_into(elem, &env2, &de, st) => {
                let dsid = this.sid(&de);
                this.expr_into(elem, &env2, st, dsid)
            }
            _ => this.expr(elem, &env2, st),
        });
        if self.expr_unwind {
            return None;
        }
        let (elem_sid, g) = self.encode_element(g)?;
        let gshape = self.typing.shape(elem_sid).clone();
        if select::has_dyn_or_ref(&gshape) || matches!(gshape, Shape::Never) {
            return None;
        }
        let computed = self.sid(&Shape::Seq { elem: Box::new(gshape.clone()), max_len: cap });
        let direct_ty = self.destination(into, computed, &gshape, cap);
        let collect_ty = direct_ty.unwrap_or(Ty::Enc(computed));
        let collected = if !reverse {
            Expr::new(collect_ty, ExprKind::Collect { bind: t, set: src, elem: g })
        } else {
            let fwd = Expr::new(Ty::Enc(computed), ExprKind::Collect { bind: t, set: src, elem: g });
            let (all, all_bind) = self.share(fwd);
            let (len, len_bind) = self.share(Expr::new(Ty::Int, ExprKind::SeqLen(all.clone())));
            let idx = self.temp(Ty::Int);
            let len_plus_1 = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Add, len.clone(), int_lit(1)));
            let rev_idx = Expr::new(Ty::Int, ExprKind::IntBin(IntOp::Sub, len_plus_1, temp_ref(Ty::Int, idx)));
            let slot = SlotLayout::of(&gshape);
            let item = Expr::new(Ty::Enc(elem_sid), ExprKind::SeqIndex { base: all, arg: rev_idx, slot });
            let range = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), len));
            let rev = Expr::new(collect_ty, ExprKind::Collect { bind: idx, set: range, elem: item });
            let_in(all_bind, let_in(len_bind, rev))
        };
        Some(match (direct_ty, into) {
            (None, Some(sid)) => self.coerce_enc(collected, sid),
            _ => collected,
        })
    }

    /// Whether `addend` (evaluated in `base`, transitively through nested and
    /// enclosing `LET` definitions, local function bounds, and referenced
    /// `LEnv` thunks/operators) is independent of `p` and `d`, pure
    /// (non-volatile), non-action-level (so a thunk or operator argument
    /// cannot shift state or bypass the `LET` cache of `x_def`), and — when
    /// `rec_first` is true (`d(..., T \ {x}, ...) + addend` or reverse
    /// sequence collection) — creates no strings.
    fn addend_stable(&self, addend: &hir::Expr, base: &LEnv, ctx: AddendCtx) -> bool {
        let mut budget = STABILITY_BUDGET;
        self.addend_stable_with_budget(addend, base, ctx, &mut budget)
    }

    fn addend_stable_with_budget(&self, addend: &hir::Expr, base: &LEnv, ctx: AddendCtx, budget: &mut usize) -> bool {
        let mut walk = StabilityWalk::new(Vec::new(), budget);
        self.addend_stable_in(addend, base, ctx, 0, &mut walk)
    }

    fn addend_stable_in(&self, e: &hir::Expr, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        if depth > 8 || mentions(&self.ip.prog, e, ctx.p, ctx.d) || self.hir_volatile(e, env, 0) {
            return false;
        }
        if ctx.rec_first && self.expr_makes_strings(e, env) {
            return false;
        }
        self.addend_node_stable(e, env, ctx, depth, walk)
    }

    fn addend_node_stable(&self, e: &hir::Expr, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        let Some(next) = walk.budget.checked_sub(1) else {
            return false;
        };
        *walk.budget = next;
        match &*e.kind {
            H::Builtin { op, .. } | H::Apply { op: OpRef::Builtin(op), .. } | H::OpArg(OpRef::Builtin(op))
                if !self.builtin_stable(*op, ctx.rec_first) =>
            {
                return false;
            }
            H::BoxAction { .. } | H::AngleAction { .. } | H::Fairness { .. } | H::TemporalQuant { .. } => return false,
            H::Local(l) if !walk.bound.contains(l) => {
                if *l == ctx.p {
                    return false;
                }
                match env.lookup(*l, &self.ip.prog) {
                    None | Some(LBind::Ir(_)) => {}
                    Some(LBind::Thunk(te, tenv)) => {
                        let mut inner = StabilityWalk::new(Vec::new(), walk.budget);
                        if !self.addend_stable_in(&te, &tenv, ctx, depth + 1, &mut inner) {
                            return false;
                        }
                    }
                    Some(LBind::Op(_)) => return false,
                }
            }
            H::Apply { op: OpRef::Param(l), .. } | H::OpArg(OpRef::Param(l)) if !walk.bound.contains(l) => {
                let Some(LBind::Op(op)) = env.lookup(*l, &self.ip.prog) else {
                    return false;
                };
                if !self.op_arg_stable(&op, env, ctx, depth + 1, walk) {
                    return false;
                }
            }
            H::Apply { op: OpRef::Def(fd), .. } | H::OpArg(OpRef::Def(fd)) => {
                if !self.def_ref_stable(*fd, env, ctx, depth, walk) {
                    return false;
                }
            }
            H::Apply { op: OpRef::Const(c), .. } | H::OpArg(OpRef::Const(c)) => {
                if !self.const_op_stable(*c, env, ctx, depth, walk) {
                    return false;
                }
            }
            H::Let { defs, body } => {
                for &ld in defs {
                    if !self.let_def_stable(ld, env, ctx, depth, walk) {
                        return false;
                    }
                }
                return self.addend_node_stable(body, env, ctx, depth, walk);
            }
            _ => {}
        }
        let mut bound = std::mem::take(&mut walk.bound);
        let ok = tlx_sema::visit::for_each_scoped_child(e, &mut bound, &mut |c, bp| {
            walk.bound = std::mem::take(bp);
            let res = self.addend_node_stable(c, env, ctx, depth, walk);
            *bp = std::mem::take(&mut walk.bound);
            res
        });
        walk.bound = bound;
        ok
    }

    fn let_def_stable(&self, ld: DefId, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        if ld == ctx.d || self.ip.is_action_level(ld) || self.def_volatile(ld) {
            return false;
        }
        // Retain completed defs in `seen_defs` for the current `env` so a
        // shared flat-LET DAG (`v1` referencing `v0` twice, ..., `v30`) visits
        // each definition at most once instead of exponentially. Any `false`
        // short-circuits the whole check, so `seen_defs` never caches a failed
        // definition as valid.
        if !walk.seen_defs.insert(ld) {
            return true;
        }
        let def = &self.ip.prog.defs[ld.idx()];
        let mark = walk.bound.len();
        walk.bound.extend_from_slice(&def.params);
        let ok = match &def.kind {
            DefKind::Op(body) => self.addend_node_stable(body, env, ctx, depth, walk),
            DefKind::Fn { bounds, body } => {
                let mut ok = true;
                for b in bounds {
                    if !self.addend_node_stable(&b.set, env, ctx, depth, walk) {
                        ok = false;
                        break;
                    }
                    walk.bound.extend_from_slice(b.vars.locals());
                }
                ok && self.addend_node_stable(body, env, ctx, depth, walk)
            }
            DefKind::Pending => false,
        };
        walk.bound.truncate(mark);
        ok
    }

    fn def_ref_stable(&self, fd: DefId, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        let rfd = self.ip.redirect_def(fd);
        if rfd == ctx.x_def {
            return true;
        }
        if rfd == ctx.d || self.ip.is_action_level(rfd) || self.def_volatile(rfd) {
            return false;
        }
        if ctx.rec_first && self.strings.applied(rfd) {
            return false;
        }
        if self.ip.prog.def_is_let(rfd) {
            // A 0-ary outer LET already hoisted to an IR temp in `env` does not
            // re-evaluate its body inside the fold.
            if matches!(env.lookup(tlx_eval::env::let_cache_key(rfd), &self.ip.prog), Some(LBind::Ir(_))) {
                return true;
            }
            return self.let_def_stable(rfd, env, ctx, depth, walk);
        }
        true
    }

    fn builtin_stable(&self, b: B, rec_first: bool) -> bool {
        self.ip.constant_level_builtin(b) && !(rec_first && tlx_eval::strings::makes_strings(b))
    }

    fn const_op_stable(&self, c: tlx_sema::hir::ConstId, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        match self.ip.const_op_ref(c) {
            Some(OpRef::Def(fd)) => self.def_ref_stable(fd, env, ctx, depth, walk),
            Some(OpRef::Builtin(b)) => self.builtin_stable(b, ctx.rec_first),
            _ => false,
        }
    }

    fn op_arg_stable(&self, op: &LOp, env: &LEnv, ctx: AddendCtx, depth: usize, walk: &mut StabilityWalk<'_>) -> bool {
        if depth > 8 {
            return false;
        }
        match op {
            LOp::Ref(OpRef::Def(fd)) => self.def_ref_stable(*fd, env, ctx, depth, walk),
            LOp::Ref(OpRef::Const(c)) => self.const_op_stable(*c, env, ctx, depth, walk),
            LOp::Ref(OpRef::Builtin(b)) => self.builtin_stable(*b, ctx.rec_first),
            LOp::Ref(OpRef::Param(_)) => false,
            LOp::Lambda(params, body, lenv) => {
                let mut inner = StabilityWalk::new(params.to_vec(), walk.budget);
                self.addend_stable_in(body, lenv, ctx, depth, &mut inner)
            }
        }
    }
}

/// Match a structural set `CHOOSE` recursion on `body`:
/// - `SetStep::Sum`: `IF T = {} THEN 0 ELSE LET x == CHOOSE y \in T : TRUE IN G + d(..., T \ {x}, ...)`
///   (or `d(...) + G`, or negated/swapped empty test / `CASE`),
/// - `SetStep::SeqCollect`: `IF T = {} THEN <<>> ELSE LET x == CHOOSE y \in T : TRUE IN ...`
///   with `<<G>> \o d(..., T \ {x}, ...)` (forward), `Append(d(..., T \ {x}, ...), G)` or
///   `d(..., T \ {x}, ...) \o <<G>>` (reverse).
///
/// Outer and step `LET` helpers used by `G` are attached to `G` via `H::Let`,
/// and `G` must read `T` only through `x` and never refer to `d`.
fn match_set_recursion(body: &hir::Expr, d: DefId, params: &[LocalId], prog: &tlx_sema::Program) -> Option<SetRecMatch> {
    let (outer_lets, core_body) = peel_lets(body);
    let (set_idx, base, step_expr) = split_recursion(core_body, params, empty_set_test)?;
    let p = params[set_idx];
    let (step_lets, step_body) = peel_lets(step_expr);
    let mut all_lets = outer_lets;
    all_lets.extend(step_lets);
    if all_lets.len() > MAX_PEELED_LETS {
        return None;
    }

    for &x_def in &all_lets {
        if !is_choose_true_in(x_def, p, prog) {
            continue;
        }
        let x_aliases = collect_zero_ary_aliases(&all_lets, x_def, prog);
        let rest_aliases = collect_rest_aliases(&all_lets, p, &x_aliases, prog);
        if let Some(step) = classify_set_step(base, step_body, d, params, set_idx, x_def, &all_lets, &x_aliases, &rest_aliases, prog) {
            return Some(SetRecMatch { set_idx, x_def, step });
        }
    }
    None
}

/// Classify `(base, step_body)` as `SetStep::Sum` or `SetStep::SeqCollect`,
/// wrapping any used outer/step `LET` helpers onto the element/addend and
/// rejecting references to `p` or `d`.
#[allow(clippy::too_many_arguments)]
fn classify_set_step(
    base: &hir::Expr,
    step_body: &hir::Expr,
    d: DefId,
    params: &[LocalId],
    set_idx: usize,
    x_def: DefId,
    all_lets: &[DefId],
    x_aliases: &[DefId],
    rest_aliases: &[DefId],
    prog: &tlx_sema::Program,
) -> Option<SetStep> {
    let p = params[set_idx];
    if matches!(&*base.kind, H::Num(0)) {
        let H::Builtin { op: B::Plus, args } = &*step_body.kind else { return None };
        let [a, b] = args.as_slice() else { return None };
        let (raw_addend, rec_first) = if is_step_call(b, d, params, set_idx, x_aliases, rest_aliases) {
            (a, false)
        } else if is_step_call(a, d, params, set_idx, x_aliases, rest_aliases) {
            (b, true)
        } else {
            return None;
        };
        let addend = wrap_used_lets(raw_addend, all_lets, x_def, prog);
        return (!mentions(prog, &addend, p, d)).then_some(SetStep::Sum { addend, rec_first });
    }
    if is_empty_seq(base) {
        let (raw_elem, reverse, op) = match &*step_body.kind {
            H::Builtin { op: B::Concat, args } => {
                let [a, b] = args.as_slice() else { return None };
                if let Some(g) = singleton_tuple(a).filter(|_| is_step_call(b, d, params, set_idx, x_aliases, rest_aliases)) {
                    (g, false, B::Concat)
                } else if let Some(g) = singleton_tuple(b).filter(|_| is_step_call(a, d, params, set_idx, x_aliases, rest_aliases)) {
                    (g, true, B::Concat)
                } else {
                    return None;
                }
            }
            H::Builtin { op: B::Append, args } => {
                let [a, b] = args.as_slice() else { return None };
                if !is_step_call(a, d, params, set_idx, x_aliases, rest_aliases) {
                    return None;
                }
                (b, true, B::Append)
            }
            _ => return None,
        };
        let elem = wrap_used_lets(raw_elem, all_lets, x_def, prog);
        return (!mentions(prog, &elem, p, d)).then_some(SetStep::SeqCollect { elem, reverse, op });
    }
    None
}

/// Whether `ld` is a 0-ary `LET` definition `x == CHOOSE y \in p : TRUE`.
fn is_choose_true_in(ld: DefId, p: LocalId, prog: &tlx_sema::Program) -> bool {
    let def = &prog.defs[ld.idx()];
    if !def.params.is_empty() {
        return false;
    }
    let DefKind::Op(choose) = &def.kind else { return false };
    let H::Choose { vars: hir::BoundVars::Many(vs), set: Some(set), body: pred } = &*choose.kind else { return false };
    vs.len() == 1 && is_param(set, p) && matches!(&*pred.kind, H::Bool(true))
}

/// Collect `x_def` plus any 0-ary `LET` definitions in `all_lets` that directly
/// alias `x_def` (or an earlier alias).
fn collect_zero_ary_aliases(all_lets: &[DefId], x_def: DefId, prog: &tlx_sema::Program) -> Vec<DefId> {
    let mut aliases = vec![x_def];
    for &ld in all_lets {
        if ld == x_def {
            continue;
        }
        let def = &prog.defs[ld.idx()];
        if def.params.is_empty() && matches!(&def.kind, DefKind::Op(b) if is_zero_ary_def_call_in(b, &aliases)) {
            aliases.push(ld);
        }
    }
    aliases
}

/// Collect 0-ary `LET` definitions in `all_lets` that alias `p \ {x}` (for `x`
/// in `x_aliases`) or an earlier such alias.
fn collect_rest_aliases(all_lets: &[DefId], p: LocalId, x_aliases: &[DefId], prog: &tlx_sema::Program) -> Vec<DefId> {
    let mut aliases = Vec::new();
    for &ld in all_lets {
        let def = &prog.defs[ld.idx()];
        if !def.params.is_empty() {
            continue;
        }
        if let DefKind::Op(b) = &def.kind {
            if is_set_minus_singleton(b, p, x_aliases) || is_zero_ary_def_call_in(b, &aliases) {
                aliases.push(ld);
            }
        }
    }
    aliases
}

/// Attach the subset of `available` (excluding `x_def`) transitively referenced
/// by `expr`, preserving declaration order.
fn wrap_used_lets(expr: &hir::Expr, available: &[DefId], x_def: DefId, prog: &tlx_sema::Program) -> hir::Expr {
    let mut needed = FxSet::default();
    let mut stack = Vec::new();
    for &ld in available {
        if ld != x_def && tlx_sema::visit::def_calls(prog, expr, ld) > 0 && needed.insert(ld) {
            stack.push(ld);
        }
    }
    while let Some(cur) = stack.pop() {
        let def = &prog.defs[cur.idx()];
        let mut scan = |e: &hir::Expr| {
            for &ld in available {
                if ld != x_def && !needed.contains(&ld) && tlx_sema::visit::def_calls(prog, e, ld) > 0 {
                    needed.insert(ld);
                    stack.push(ld);
                }
            }
        };
        match &def.kind {
            DefKind::Op(b) => scan(b),
            DefKind::Fn { bounds, body } => {
                for b in bounds {
                    scan(&b.set);
                }
                scan(body);
            }
            DefKind::Pending => {}
        }
    }
    let defs: Vec<DefId> = available.iter().copied().filter(|ld| needed.contains(ld)).collect();
    if defs.is_empty() {
        expr.clone()
    } else {
        hir::Expr::new(H::Let { defs, body: expr.clone() }, expr.span)
    }
}

/// `Some(true)` for `T = {}` / `{} = T`, `Some(false)` for `T # {}` / `{} # T`.
fn empty_set_test(e: &hir::Expr, p: LocalId) -> Option<bool> {
    let H::Builtin { op, args } = &*e.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let empty = |x: &hir::Expr| matches!(&*x.kind, H::SetEnum(es) if es.is_empty());
    if !(is_param(a, p) && empty(b) || is_param(b, p) && empty(a)) {
        return None;
    }
    match op {
        B::Eq => Some(true),
        B::Neq => Some(false),
        _ => None,
    }
}

/// Whether `e` is `d(p_0, ..., T \ {x}, ..., p_{n-1})` with every non-set
/// parameter passed through unchanged.
fn is_step_call(e: &hir::Expr, d: DefId, params: &[LocalId], set_idx: usize, x_aliases: &[DefId], rest_aliases: &[DefId]) -> bool {
    let H::Apply { op: OpRef::Def(f), args } = &*e.kind else { return false };
    if *f != d || args.len() != params.len() {
        return false;
    }
    args.iter().enumerate().all(|(i, a)| {
        if i == set_idx {
            is_set_minus_singleton(a, params[i], x_aliases) || is_zero_ary_def_call_in(a, rest_aliases)
        } else {
            is_param(a, params[i])
        }
    })
}

/// Whether `e` is `p \ {x}` for some `x` in `x_aliases`.
fn is_set_minus_singleton(e: &hir::Expr, p: LocalId, x_aliases: &[DefId]) -> bool {
    let H::Builtin { op: B::SetMinus, args: sm } = &*e.kind else { return false };
    let [t, single] = sm.as_slice() else { return false };
    let H::SetEnum(es) = &*single.kind else { return false };
    is_param(t, p) && matches!(es.as_slice(), [x] if is_zero_ary_def_call_in(x, x_aliases))
}

fn is_zero_ary_def_call_in(e: &hir::Expr, defs: &[DefId]) -> bool {
    matches!(&*e.kind, H::Apply { op: OpRef::Def(d), args } if args.is_empty() && defs.contains(d))
}

fn singleton_tuple(e: &hir::Expr) -> Option<&hir::Expr> {
    let H::Tuple(es) = &*e.kind else { return None };
    let [x] = es.as_slice() else { return None };
    Some(x)
}

/// Whether `e` (including nested `LET` definitions and local function bounds)
/// reads parameter `p` or refers to definition `d`.
fn mentions(prog: &tlx_sema::Program, e: &hir::Expr, p: LocalId, d: DefId) -> bool {
    tlx_sema::visit::local_uses(prog, e, p) > 0 || tlx_sema::visit::def_calls(prog, e, d) > 0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn flat_let_diamond_source(levels: usize, leaf: &str) -> String {
        let mut defs = format!("v0 == {leaf}");
        for i in 1..=levels {
            let prev = i - 1;
            defs.push_str(&format!("\n                         v{i} == IF v{prev} > 0 THEN v{prev} ELSE 0"));
        }
        tlx_testkit::module(
            "FlatLetDiamond",
            &format!(
                r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
W == [p \in P |-> 2]
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {{}} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET {defs}
                          IN v{levels}) + S2(T \ {{x}})
    IN S2(S)
Init == on = {{}}
Next == \E p \in P : on' = on \cup {{p}}
Inv == Sum(on, W) >= 0
"#
            ),
        )
    }

    #[test]
    fn shared_flat_let_diamond_visits_linearly_and_respects_budget() {
        let cfg = "CONSTANT P = {a}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        let src = flat_let_diamond_source(30, "f[x]");
        let model = tlx_testkit::spec::load(&src, cfg);
        let lowerer = Lowerer::with_typing(&model.ip, crate::types::Typing::new(Arc::new(tlx_layout::Layout::new(vec![Shape::Dyn]))));
        let (s2_idx, s2_def) = model.ip.prog.defs.iter().enumerate().find(|(_, d)| &*d.name == "S2").expect("S2 def");
        let s2_id = DefId(s2_idx as u32);
        let p = s2_def.params[0];
        let DefKind::Op(body) = &s2_def.kind else { panic!("S2 op") };
        let matched = match_set_recursion(body, s2_id, &s2_def.params, &model.ip.prog).expect("matches set sum");
        let SetStep::Sum { addend, rec_first } = matched.step else { panic!("expected Sum step") };
        let ctx = AddendCtx { p, d: s2_id, x_def: matched.x_def, rec_first };
        let env = LEnv::new(Env::default());

        let mut budget = STABILITY_BUDGET;
        assert!(lowerer.addend_stable_with_budget(&addend, &env, ctx, &mut budget), "30-level flat LET diamond should be stable");
        let visits = STABILITY_BUDGET - budget;
        assert!(visits < 512, "expected linear visit bound on 30-level flat LET diamond, got {visits}");

        // Exhausting a tight shared budget declines the fold cleanly.
        let mut tight = 10;
        assert!(!lowerer.addend_stable_with_budget(&addend, &env, ctx, &mut tight));
        assert_eq!(tight, 0);
    }

    #[test]
    fn shared_flat_let_diamond_with_action_leaf_rejects_within_linear_bound() {
        let cfg = "CONSTANT P = {a}\nINIT Init\nNEXT Next\n";
        let mut defs = String::from("v0 == f[x] + (IF on' = on THEN 1 ELSE 0)");
        for i in 1..=30 {
            let prev = i - 1;
            defs.push_str(&format!("\n                         v{i} == IF v{prev} > 0 THEN v{prev} ELSE 0"));
        }
        let src = tlx_testkit::module(
            "FlatLetDiamondActionLeaf",
            &format!(
                r#"EXTENDS Integers, FiniteSets
CONSTANT P
VARIABLE on
W == [p \in P |-> 2]
Sum(S, f) ==
    LET RECURSIVE S2(_)
        S2(T) == IF T = {{}} THEN 0
                 ELSE LET x == CHOOSE y \in T : TRUE
                      IN (LET {defs}
                          IN v30) + S2(T \ {{x}})
    IN S2(S)
Init == on = {{}}
Next == \E p \in P : on' = on \cup {{p}} /\ Sum(on, W) >= 0
"#
            ),
        );
        let model = tlx_testkit::spec::load(&src, cfg);
        let lowerer = Lowerer::with_typing(&model.ip, crate::types::Typing::new(Arc::new(tlx_layout::Layout::new(vec![Shape::Dyn]))));
        let (s2_idx, s2_def) = model.ip.prog.defs.iter().enumerate().find(|(_, d)| &*d.name == "S2").expect("S2 def");
        let s2_id = DefId(s2_idx as u32);
        let p = s2_def.params[0];
        let DefKind::Op(body) = &s2_def.kind else { panic!("S2 op") };
        let matched = match_set_recursion(body, s2_id, &s2_def.params, &model.ip.prog).expect("matches set sum");
        let SetStep::Sum { addend, rec_first } = matched.step else { panic!("expected Sum step") };
        let ctx = AddendCtx { p, d: s2_id, x_def: matched.x_def, rec_first };
        let env = LEnv::new(Env::default());

        let mut budget = STABILITY_BUDGET;
        assert!(!lowerer.addend_stable_with_budget(&addend, &env, ctx, &mut budget));
        let visits = STABILITY_BUDGET - budget;
        assert!(visits < 512, "expected linear rejection bound, got {visits}");
    }
}

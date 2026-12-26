//! Structural sequence recursion lowered to iterative IR loops.
//!
//! A `RECURSIVE` operator of `n >= 1` value parameters that steps exactly one
//! sequence parameter `s` via `Tail(s)` while passing all other parameters
//! through unchanged (`F(p_0, ..., s, ..., p_{n-1}) == IF s = <<>> THEN ...
//! ELSE ... F(p_0, ..., Tail(s), ..., p_{n-1}) ...`) is a filter, map or
//! additive fold over the elements of `s`. Compiling it as a general recursive
//! function makes every application a host call (the sequence builders in
//! `construct` refuse a self-application), so specs that filter or fold a
//! queue on each transition would run the whole action in the interpreter.
//!
//! This module recognizes the three structural sequence-recursion shapes and
//! lowers them to the iterative loops the rest of the lowerer already emits:
//! `SelectSeq`'s `SeqFilter` for a filter, a `Collect` over `1..Len(s)` for a
//! map, and the integer `Fold` used by `SumSet` for an additive fold. The
//! native backends and the closure executor already run those nodes, so no new
//! IR opcodes or backend code are needed (`CODE-08`, `CODE-19`).
//!
//! Each step binds a fresh synthetic `LocalId` for `Head(s)` / `s[1]` (never
//! overloading the sequence parameter itself) and supports pure inner `LET`
//! bindings whose definitions do not read raw `s` outside `Head(s)` / `s[1]`.
//! A bare `s`, `Len(s)` in the step body, a `Tail(s)` outside the recursive
//! self-call, a non-invariant extra parameter, a second self-application, or a
//! branch that keeps a transformed element keeps the operator on the general
//! path.

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefId, DefKind, ExprKind as H, LocalId, OpRef};

use super::*;

/// The loop a structural sequence recursion reduces to.
enum Step {
    /// `IF P(Head(s)) THEN F(..., Tail(s), ...) ELSE <<Head(s)>> \o F(..., Tail(s), ...)`
    /// (or the branches swapped): keep the elements for which `keep` holds.
    Filter { keep: hir::Expr, negate: bool },
    /// `<<G(Head(s))>> \o F(..., Tail(s), ...)`: map every element.
    Map { elem: hir::Expr },
    /// `G(Head(s)) + F(..., Tail(s), ...)` (or reversed, `rec_first = true`)
    /// over the empty sum.
    Sum { elem: hir::Expr, rec_first: bool },
}

/// State threaded through [`Lowerer::rewrite_seq_expr`]: replaces `Head(s)` /
/// `s[1]` with the fresh synthetic `elem_local`, validates that no bare `s` or
/// extra self-call remains, and rewrites pure 0-ary `LET` bindings that depend
/// on `Head(s)` / `s[1]` into fresh synthetic locals bound lazily in `LEnv`.
struct RewriteCtx {
    seq_param: LocalId,
    elem_local: LocalId,
    /// Definitions forbidden inside the step (the recursive operator itself
    /// plus any outer `Len(s)` alias used only in the empty-sequence test).
    forbidden_defs: Vec<DefId>,
    /// In-scope 0-ary `LET` definitions rewritten to synthetic locals.
    let_map: Vec<(DefId, LocalId)>,
    /// Collected `(synthetic_local, rewritten_body)` pairs in dependency order.
    let_defs: Vec<(LocalId, hir::Expr)>,
    /// Depth inside inner HIR binders (quantifiers, set comprehensions, etc.).
    bound_depth: usize,
}

impl Lowerer<'_> {
    /// The application `d(args...)` of a structural sequence recursion over
    /// one stepping sequence parameter and zero or more invariant extra
    /// parameters, lowered to an iterative loop (`into` is the destination
    /// encoding of the call, like `recursive_call`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn seq_rec_call(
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
        // (`recursive_call` already checked that `d` is a module-level,
        // non-action recursive operator with value-only parameters.)
        if params.is_empty() || params.len() != args.len() {
            return None;
        }
        if params.iter().any(|p| self.ip.prog.locals[p.idx()].arity > 0) {
            return None;
        }
        // A recursive application inside the compilation of `d` itself is the
        // general path's (this hook already declined the outer one).
        if self.calls.compiling(d) {
            return None;
        }
        // Constant applications are unrolled and folded by the general path.
        if self.const_driven_call(args, env) {
            return None;
        }
        // Only the standard operators: the lowerer never specializes an
        // overridden builtin (`lower/typed.rs`).
        if [B::Head, B::Tail, B::SubSeq, B::Len, B::Concat, B::Eq, B::Neq, B::Plus].into_iter().any(|op| self.ip.is_builtin_overridden(op))
        {
            return None;
        }
        // Preserve effect order and multiplicity: decline volatile bodies/args.
        if self.hir_volatile(body, base, 0) || args.iter().any(|a| self.hir_volatile(a, env, 0)) {
            return None;
        }
        let mark = self.frame.snapshot();
        let out = self.seq_rec_attempt(d, params, body, base, args, env, st, into);
        if out.is_none() {
            self.frame.restore(mark);
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn seq_rec_attempt(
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
        let (outer_lets, core_body) = peel_lets(body);
        let (seq_idx, empty, step_expr) = split_recursion(core_body, params, |cond, p| empty_test(cond, p, &outer_lets, &self.ip.prog))?;
        let seq_param = params[seq_idx];
        let (step_lets, step_body) = peel_lets(step_expr);
        let head_aliases = self.collect_head_aliases(outer_lets.iter().chain(&step_lets).copied(), seq_param);
        let step = classify(step_body, d, params, seq_idx, &head_aliases)?;

        // Rewrite and validate the step expression before lowering arguments so
        // unsupported shapes decline cheaply.
        let elem_local = self.fresh_local()?;
        let mut rctx =
            RewriteCtx { seq_param, elem_local, forbidden_defs: vec![d], let_map: Vec::new(), let_defs: Vec::new(), bound_depth: 0 };
        // Outer LET definitions (around `IF s = <<>>`) may define `Len(s)`
        // aliases for the empty test (forbidden in the step) or pure helpers
        // over invariant params / `Head(s)`.
        for &ld in &outer_lets {
            if self.is_len_alias(ld, seq_param) {
                rctx.forbidden_defs.push(ld);
                continue;
            }
            self.register_let_def(ld, &mut rctx)?;
        }
        for &ld in &step_lets {
            self.register_let_def(ld, &mut rctx)?;
        }

        let (src, extra_env, arg_binds) = self.lower_rec_args(d, params, base, args, env, st, seq_idx)?;
        if self.is_ref(src.ty) {
            return None;
        }
        let Some(Shape::Seq { elem, max_len }) = self.shape_of(src.ty).cloned() else { return None };
        let Ty::Enc(src_sid) = src.ty else { return None };
        let esid = self.sid(&elem);
        let slot = SlotLayout::of(&elem);

        let result = match step {
            Step::Filter { keep, negate } => {
                if !is_empty_seq(empty) || into.is_some_and(|sid| sid != src_sid) {
                    return None;
                }
                let keep = self.rewrite_seq_expr(&keep, &mut rctx)?;
                let t = self.temp(Ty::Enc(esid));
                let env2 = bind_elem_and_lets(&extra_env, elem_local, temp_ref(Ty::Enc(esid), t), &rctx.let_defs);
                let pred = to_bool(self.expr(&keep, &env2, st));
                let pred = if negate { not(pred) } else { pred };
                Expr::new(src.ty, ExprKind::SeqFilter { bind: t, seq: src, pred, slot })
            }
            Step::Map { elem: g } => {
                if !is_empty_seq(empty) {
                    return None;
                }
                let g = self.rewrite_seq_expr(&g, &mut rctx)?;
                let (src, src_bind) = self.share(src);
                let idx = self.temp(Ty::Int);
                let slice = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: src.clone(), arg: temp_ref(Ty::Int, idx), slot });
                let (elem_ref, elem_bind) = self.share(slice);
                let env2 = bind_elem_and_lets(&extra_env, elem_local, elem_ref, &rctx.let_defs);
                let dest_elem = into.and_then(|sid| match self.typing.shape(sid) {
                    Shape::Seq { elem: de, max_len: dm } if *dm >= max_len => Some(de.as_ref().clone()),
                    _ => None,
                });
                let g = match dest_elem {
                    Some(de) if self.preserves_lazy_into(&g, &env2, &de, st) => {
                        let dsid = self.sid(&de);
                        let_in(elem_bind, self.expr_into(&g, &env2, st, dsid))
                    }
                    _ => let_in(elem_bind, self.expr(&g, &env2, st)),
                };
                let (elem_sid, g) = self.encode_element(g)?;
                let gshape = self.typing.shape(elem_sid).clone();
                let computed = self.sid(&Shape::Seq { elem: Box::new(gshape.clone()), max_len });
                let out_ty = self.destination(into, computed, &gshape, max_len)?;
                let set = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), Expr::new(Ty::Int, ExprKind::SeqLen(src))));
                let collect = Expr::new(out_ty, ExprKind::Collect { bind: idx, set, elem: g });
                let_in(src_bind, collect)
            }
            Step::Sum { elem: g, rec_first } => {
                if !matches!(&*empty.kind, H::Num(0)) || into.is_some() {
                    return None;
                }
                let g = self.rewrite_seq_expr(&g, &mut rctx)?;
                let (src, src_bind) = self.share(src);
                let idx = self.temp(Ty::Int);
                let slice = Expr::new(Ty::Enc(esid), ExprKind::SeqIndex { base: src.clone(), arg: temp_ref(Ty::Int, idx), slot });
                let (elem_ref, elem_bind) = self.share(slice);
                let env2 = bind_elem_and_lets(&extra_env, elem_local, elem_ref, &rctx.let_defs);
                if rec_first && self.expr_makes_strings(&g, &env2) {
                    return None;
                }
                let g = self.expr(&g, &env2, st);
                let g = self.as_int(g).ok()?;
                let g = let_in(elem_bind, g);
                // A fold over `1..Len(s)` evaluates the element expressions in
                // the recursion's order. The accumulation order differs, so
                // only addends of one sign are folded (no partial sum can
                // overflow before the total does).
                let r = self.int_range(&g)?;
                if !fold::same_sign_sum((0, 0), r) {
                    return None;
                }
                let set = Expr::new(Ty::Val, ExprKind::IntRange(int_lit(1), Expr::new(Ty::Int, ExprKind::SeqLen(src))));
                let_in(src_bind, Expr::new(Ty::Int, ExprKind::Fold { product: false, bind: idx, set, body: g }))
            }
        };
        Some(let_in(arg_binds.into_iter().rev(), result))
    }

    /// Lower the call arguments of a structural recursion: the stepping
    /// argument at `step_idx` is always evaluated eagerly; invariant extra
    /// parameters are shared outside the loop when infallible and string-free
    /// (or when the operator is eager), and otherwise passed as lazy thunks so
    /// an error or string interning in an unused argument on the base case
    /// matches TLC.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_rec_args(
        &mut self,
        d: DefId,
        params: &[LocalId],
        base: &LEnv,
        args: &[hir::Expr],
        env: &LEnv,
        st: &St,
        step_idx: usize,
    ) -> Option<(Expr, LEnv, Vec<(Temp, Expr)>)> {
        let defer = self.ip.defers_arg_errors(d);
        let mut env2 = base.clone();
        let mut binds = Vec::new();
        let mut src = None;
        for (idx, (&p, a)) in params.iter().zip(args).enumerate() {
            if idx == step_idx {
                let x = self.expr(a, env, st);
                if !defer && idx + 1 < args.len() {
                    let (x, b) = self.share(x);
                    binds.extend(b);
                    src = Some(x);
                } else {
                    src = Some(x);
                }
                continue;
            }
            if !defer {
                let x = self.expr(a, env, st);
                let (x, b) = self.share(x);
                binds.extend(b);
                env2 = env2.bind(p, LBind::Ir(x));
            } else if !self.expr_makes_strings(a, env) {
                let mark = self.frame.snapshot();
                let x = self.with_guarded_branch(true, |this| this.expr(a, env, st));
                if !self.expr_unwind && self.cannot_fail(&x) {
                    let (x, b) = self.share(x);
                    binds.extend(b);
                    env2 = env2.bind(p, LBind::Ir(x));
                } else {
                    self.frame.restore(mark);
                    env2 = env2.bind(p, LBind::Thunk(a.clone(), env.clone()));
                }
            } else {
                env2 = env2.bind(p, LBind::Thunk(a.clone(), env.clone()));
            }
        }
        Some((src?, env2, binds))
    }

    /// Collect 0-ary `LET` definitions in `defs` that alias `Head(s)` / `s[1]`
    /// (directly or through an earlier alias).
    fn collect_head_aliases(&self, defs: impl IntoIterator<Item = DefId>, seq_param: LocalId) -> Vec<DefId> {
        let mut aliases = Vec::new();
        for d in defs {
            let def = &self.ip.prog.defs[d.idx()];
            if !def.params.is_empty() || self.ip.is_recursive(d) || self.ip.is_action_level(d) {
                continue;
            }
            if let DefKind::Op(b) = &def.kind {
                if is_head_or_alias(b, seq_param, &aliases) {
                    aliases.push(d);
                }
            }
        }
        aliases
    }

    /// Whether `d` is a 0-ary `LET` definition whose body is `Len(seq_param)`.
    fn is_len_alias(&self, d: DefId, seq_param: LocalId) -> bool {
        let def = &self.ip.prog.defs[d.idx()];
        def.params.is_empty()
            && !self.ip.is_recursive(d)
            && !self.ip.is_action_level(d)
            && matches!(&def.kind, DefKind::Op(b) if is_len_of(b, seq_param))
    }

    /// Validate and register a `LET` definition from `outer_lets` or
    /// `step_lets`: 0-ary pure definitions are rewritten into `ctx.let_defs`;
    /// parameterized or function definitions are accepted only if they never
    /// touch `seq_param`, `self_def`, or any rewritten `LET` definition.
    fn register_let_def(&mut self, d: DefId, ctx: &mut RewriteCtx) -> Option<()> {
        if self.ip.is_recursive(d) || self.ip.is_action_level(d) {
            return None;
        }
        let def = &self.ip.prog.defs[d.idx()];
        if def.params.is_empty() {
            if let DefKind::Op(b) = &def.kind {
                let b = b.clone();
                let rw = self.rewrite_seq_expr(&b, ctx)?;
                let l_syn = self.fresh_local()?;
                ctx.let_defs.push((l_syn, rw));
                ctx.let_map.push((d, l_syn));
                return Some(());
            }
        }
        if self.def_mentions_seq_or_rewritten(d, ctx) {
            return None;
        }
        Some(())
    }

    /// Rewrite `e` so every `Head(s)` / `s[1]` becomes `Local(elem_local)` and
    /// every rewritten `LET` definition reference becomes its synthetic local.
    /// Returns `None` if raw `s`, `Tail(s)`, `SubSeq(s, ...)`, `Len(s)`, or
    /// another call to `self_def` remains.
    fn rewrite_seq_expr(&mut self, e: &hir::Expr, ctx: &mut RewriteCtx) -> Option<hir::Expr> {
        if is_head(e, ctx.seq_param) {
            return Some(hir::Expr::new(H::Local(ctx.elem_local), e.span));
        }
        match &*e.kind {
            H::Local(l) if *l == ctx.seq_param => return None,
            H::Builtin { op: B::Tail | B::SubSeq, args } if !args.is_empty() && is_param(&args[0], ctx.seq_param) => return None,
            H::Apply { op: OpRef::Def(x), args } => {
                if ctx.forbidden_defs.contains(x) {
                    return None;
                }
                if args.is_empty() {
                    if let Some(&(_, l_syn)) = ctx.let_map.iter().rev().find(|(d, _)| d == x) {
                        return Some(hir::Expr::new(H::Local(l_syn), e.span));
                    }
                }
            }
            H::OpArg(OpRef::Def(x)) if ctx.forbidden_defs.contains(x) => return None,
            H::Let { defs, body } => {
                let map_len = ctx.let_map.len();
                let mut kept = Vec::new();
                for &ld in defs.iter() {
                    if self.ip.is_recursive(ld) || self.ip.is_action_level(ld) {
                        ctx.let_map.truncate(map_len);
                        return None;
                    }
                    let mentions = self.def_mentions_seq_or_rewritten(ld, ctx);
                    if !mentions {
                        kept.push(ld);
                        continue;
                    }
                    // A LET def inside an inner quantifier/comprehension that
                    // references `Head(s)` cannot be hoisted above the inner
                    // binder; decline cleanly so the general path runs it.
                    if ctx.bound_depth > 0 {
                        ctx.let_map.truncate(map_len);
                        return None;
                    }
                    let def = &self.ip.prog.defs[ld.idx()];
                    if !def.params.is_empty() {
                        ctx.let_map.truncate(map_len);
                        return None;
                    }
                    let DefKind::Op(b) = &def.kind else {
                        ctx.let_map.truncate(map_len);
                        return None;
                    };
                    let b = b.clone();
                    let Some(rw) = self.rewrite_seq_expr(&b, ctx) else {
                        ctx.let_map.truncate(map_len);
                        return None;
                    };
                    let Some(l_syn) = self.fresh_local() else {
                        ctx.let_map.truncate(map_len);
                        return None;
                    };
                    ctx.let_defs.push((l_syn, rw));
                    ctx.let_map.push((ld, l_syn));
                }
                let rw_body = self.rewrite_seq_expr(body, ctx);
                ctx.let_map.truncate(map_len);
                let rw_body = rw_body?;
                return Some(if kept.is_empty() { rw_body } else { hir::Expr::new(H::Let { defs: kept, body: rw_body }, e.span) });
            }
            _ => {}
        }
        let introduces_binder = matches!(
            &*e.kind,
            H::Quant { .. }
                | H::QuantUnbounded { .. }
                | H::TemporalQuant { .. }
                | H::Choose { .. }
                | H::SetFilter { .. }
                | H::SetMap { .. }
                | H::FnConstruct { .. }
                | H::Lambda { .. }
                | H::Except { .. }
        );
        if introduces_binder {
            ctx.bound_depth += 1;
        }
        let mut out = e.clone();
        let mut ok = true;
        tlx_sema::visit::children_mut(&mut out, &mut |c| {
            if ok {
                match self.rewrite_seq_expr(c, ctx) {
                    Some(rw) => *c = rw,
                    None => ok = false,
                }
            }
        });
        if introduces_binder {
            ctx.bound_depth -= 1;
        }
        ok.then_some(out)
    }

    /// Whether definition `d` mentions `seq_param`, `self_def`, or any
    /// rewritten `LET` definition (transitively through nested `LET`s).
    fn def_mentions_seq_or_rewritten(&self, d: DefId, ctx: &RewriteCtx) -> bool {
        match &self.ip.prog.defs[d.idx()].kind {
            DefKind::Op(b) => self.expr_mentions_seq_or_rewritten(b, ctx),
            DefKind::Fn { bounds, body } => {
                bounds.iter().any(|b| self.expr_mentions_seq_or_rewritten(&b.set, ctx)) || self.expr_mentions_seq_or_rewritten(body, ctx)
            }
            DefKind::Pending => true,
        }
    }

    fn expr_mentions_seq_or_rewritten(&self, e: &hir::Expr, ctx: &RewriteCtx) -> bool {
        match &*e.kind {
            H::Local(l) if *l == ctx.seq_param => return true,
            H::Apply { op: OpRef::Def(x), .. } | H::OpArg(OpRef::Def(x)) => {
                if ctx.forbidden_defs.contains(x) || ctx.let_map.iter().any(|(d, _)| d == x) {
                    return true;
                }
            }
            H::Let { defs, body } => {
                return defs.iter().any(|d| self.def_mentions_seq_or_rewritten(*d, ctx)) || self.expr_mentions_seq_or_rewritten(body, ctx);
            }
            _ => {}
        }
        let mut found = false;
        tlx_sema::visit::children(e, &mut |c| {
            if !found && self.expr_mentions_seq_or_rewritten(c, ctx) {
                found = true;
            }
        });
        found
    }

    /// The result type of a map/collect loop: the computed encoding when the
    /// call has no destination, else the destination's when it is a sequence of
    /// the same element shape with room for every element.
    pub(super) fn destination(&self, into: Option<ShapeId>, computed: ShapeId, elem: &Shape, max_len: usize) -> Option<Ty> {
        let Some(sid) = into else { return Some(Ty::Enc(computed)) };
        let Shape::Seq { elem: de, max_len: dm } = self.typing.shape(sid) else { return None };
        (de.as_ref() == elem && *dm >= max_len).then_some(Ty::Enc(sid))
    }

    /// `x` in an encoded element shape: a `Collect` element is a value
    /// pointer in every backend, so a scalar is encoded in its shape.
    pub(super) fn encode_element(&mut self, x: Expr) -> Option<(ShapeId, Expr)> {
        match x.ty {
            Ty::Enc(id) => Some((id, x)),
            Ty::Bool => {
                let id = self.sid(&Shape::Bool);
                Some((id, self.coerce_enc(x, id)))
            }
            Ty::Int => {
                let (lo, hi) = self.int_range(&x)?;
                let id = self.sid(&Shape::Int { lo, hi });
                Some((id, self.coerce_enc(x, id)))
            }
            Ty::Val => None,
        }
    }
}

/// Bind `elem_local` to `elem_val` and every rewritten `LET` definition to a
/// lazy thunk capturing the environment built up to its point of declaration.
fn bind_elem_and_lets(base: &LEnv, elem_local: LocalId, elem_val: Expr, let_defs: &[(LocalId, hir::Expr)]) -> LEnv {
    let mut env = base.bind(elem_local, LBind::Ir(elem_val));
    for (l_syn, body) in let_defs {
        env = env.bind(*l_syn, LBind::Thunk(body.clone(), env.clone()));
    }
    env
}

/// Peel leading `LET` wrappers from `e`, collecting their definitions in order.
pub(super) fn peel_lets(mut e: &hir::Expr) -> (Vec<DefId>, &hir::Expr) {
    let mut defs = Vec::new();
    while let H::Let { defs: ds, body } = &*e.kind {
        defs.extend_from_slice(ds);
        e = body;
    }
    (defs, e)
}

/// Whether `e` is the empty sequence literal `<<>>`.
pub(super) fn is_empty_seq(e: &hir::Expr) -> bool {
    matches!(&*e.kind, H::Tuple(es) if es.is_empty())
}

/// Find the unique stepping parameter `idx` and split `body` into
/// `(idx, empty_base, recursive_step)` using `empty_test`.
pub(super) fn split_recursion<'a>(
    body: &'a hir::Expr,
    params: &[LocalId],
    empty_test: impl Fn(&hir::Expr, LocalId) -> Option<bool>,
) -> Option<(usize, &'a hir::Expr, &'a hir::Expr)> {
    let match_cond = |cond: &hir::Expr| -> Option<(usize, bool)> {
        let mut found = None;
        for (i, &p) in params.iter().enumerate() {
            if let Some(is_empty) = empty_test(cond, p) {
                if found.is_some() {
                    return None;
                }
                found = Some((i, is_empty));
            }
        }
        found
    };
    match &*body.kind {
        H::If { cond, then, els } => {
            let (i, is_empty) = match_cond(cond)?;
            Some(if is_empty { (i, then, els) } else { (i, els, then) })
        }
        H::Case { arms, other } => match other {
            Some(o) => {
                let [(g, v)] = arms.as_slice() else { return None };
                let (i, is_empty) = match_cond(g)?;
                Some(if is_empty { (i, v, o) } else { (i, o, v) })
            }
            None => {
                let [a, b] = arms.as_slice() else { return None };
                let (ia, ta) = match_cond(&a.0)?;
                let (ib, tb) = match_cond(&b.0)?;
                (ia == ib && ta != tb).then_some(if ta { (ia, &a.1, &b.1) } else { (ia, &b.1, &a.1) })
            }
        },
        _ => None,
    }
}

/// Classify the recursive step, if it is a filter, map or additive fold.
fn classify(step: &hir::Expr, d: DefId, params: &[LocalId], seq_idx: usize, head_aliases: &[DefId]) -> Option<Step> {
    let seq_param = params[seq_idx];
    if let H::If { cond, then, els } = &*step.kind {
        // `IF P THEN <<Head(s)>> \o F(..., Tail(s), ...) ELSE F(..., Tail(s), ...)`
        // keeps where P holds; the swapped branches keep where it does not.
        if is_id_cons(then, d, params, seq_idx, head_aliases) && is_self(els, d, params, seq_idx) {
            return Some(Step::Filter { keep: cond.clone(), negate: false });
        }
        if is_id_cons(els, d, params, seq_idx, head_aliases) && is_self(then, d, params, seq_idx) {
            return Some(Step::Filter { keep: cond.clone(), negate: true });
        }
        return None;
    }
    if let Some(elem) = cons(step, d, params, seq_idx) {
        return Some(Step::Map { elem });
    }
    if let H::Builtin { op: B::Plus, args } = &*step.kind {
        if let [a, b] = args.as_slice() {
            if is_self(b, d, params, seq_idx) {
                return Some(Step::Sum { elem: a.clone(), rec_first: false });
            }
            if is_self(a, d, params, seq_idx) && !matches!(&*b.kind, H::Local(l) if *l == seq_param) {
                return Some(Step::Sum { elem: b.clone(), rec_first: true });
            }
        }
    }
    None
}

/// The element expression of `<<H>> \o F(..., Tail(s), ...)`.
fn cons(e: &hir::Expr, d: DefId, params: &[LocalId], seq_idx: usize) -> Option<hir::Expr> {
    let H::Builtin { op: B::Concat, args } = &*e.kind else { return None };
    let [head, tail] = args.as_slice() else { return None };
    let H::Tuple(es) = &*head.kind else { return None };
    let [x] = es.as_slice() else { return None };
    is_self(tail, d, params, seq_idx).then(|| x.clone())
}

/// Whether `e` is `<<Head(s)>> \o F(..., Tail(s), ...)`: the kept element is
/// the element itself, as `SelectSeq` keeps it.
fn is_id_cons(e: &hir::Expr, d: DefId, params: &[LocalId], seq_idx: usize, head_aliases: &[DefId]) -> bool {
    cons(e, d, params, seq_idx).is_some_and(|x| is_head_or_alias(&x, params[seq_idx], head_aliases))
}

/// Whether `e` is `F(p_0, ..., Tail(s), ..., p_{n-1})` with every non-sequence
/// parameter passed through unchanged.
fn is_self(e: &hir::Expr, d: DefId, params: &[LocalId], seq_idx: usize) -> bool {
    let H::Apply { op: OpRef::Def(x), args } = &*e.kind else { return false };
    if *x != d || args.len() != params.len() {
        return false;
    }
    args.iter().enumerate().all(|(i, a)| if i == seq_idx { is_tail(a, params[i]) } else { is_param(a, params[i]) })
}

/// Whether `e` is `Head(s)` or `s[1]`.
fn is_head(e: &hir::Expr, p: LocalId) -> bool {
    match &*e.kind {
        H::Builtin { op: B::Head, args } if args.len() == 1 => is_param(&args[0], p),
        H::FnApp { func, args } if args.len() == 1 => is_param(func, p) && matches!(&*args[0].kind, H::Num(1)),
        _ => false,
    }
}

/// Whether `e` is `Head(s)`, `s[1]`, or a 0-ary `LET` alias of one.
fn is_head_or_alias(e: &hir::Expr, p: LocalId, aliases: &[DefId]) -> bool {
    is_head(e, p) || matches!(&*e.kind, H::Apply { op: OpRef::Def(d), args } if args.is_empty() && aliases.contains(d))
}

/// Whether `e` is `Len(p)`.
fn is_len_of(e: &hir::Expr, p: LocalId) -> bool {
    matches!(&*e.kind, H::Builtin { op: B::Len, args } if args.len() == 1 && is_param(&args[0], p))
}

/// Whether `e` is `Tail(s)` or `SubSeq(s, 2, Len(s))`.
fn is_tail(e: &hir::Expr, p: LocalId) -> bool {
    match &*e.kind {
        H::Builtin { op: B::Tail, args } if args.len() == 1 => is_param(&args[0], p),
        H::Builtin { op: B::SubSeq, args } if args.len() == 3 => {
            is_param(&args[0], p) && matches!(&*args[1].kind, H::Num(2)) && is_len_of(&args[2], p)
        }
        _ => false,
    }
}

/// Whether `e` is parameter `p`.
pub(super) fn is_param(e: &hir::Expr, p: LocalId) -> bool {
    matches!(&*e.kind, H::Local(l) if *l == p)
}

/// `Some(true)` if condition `e` holds exactly for the empty sequence `p`,
/// `Some(false)` if exactly for the non-empty ones.
fn empty_test(e: &hir::Expr, p: LocalId, outer_lets: &[DefId], prog: &tlx_sema::Program) -> Option<bool> {
    let H::Builtin { op, args } = &*e.kind else { return None };
    let [a, b] = args.as_slice() else { return None };
    let neg = match op {
        B::Eq => false,
        B::Neq => true,
        _ => return None,
    };
    let len_of = |x: &hir::Expr| {
        is_len_of(x, p)
            || matches!(&*x.kind, H::Apply { op: OpRef::Def(d), args }
                if args.is_empty()
                    && outer_lets.contains(d)
                    && matches!(&prog.defs[d.idx()].kind, DefKind::Op(b) if is_len_of(b, p)))
    };
    let zero = |x: &hir::Expr| matches!(&*x.kind, H::Num(0));
    let holds =
        (is_param(a, p) && is_empty_seq(b)) || (is_param(b, p) && is_empty_seq(a)) || (len_of(a) && zero(b)) || (len_of(b) && zero(a));
    holds.then_some(!neg)
}

//! Interpreter fallback (`ExprKind::Interp`) and environment capture.
//!
//! Binds every IR-bound local an expression uses (transitively through `LET`
//! definitions, call-by-name arguments, and operator arguments). When `env`
//! shadows a `LocalId` across distinct bindings that one flat
//! `ExprKind::Interp` cannot represent—or when an `EXCEPT` RHS mentions `@`
//! while `self.at` is active—[`Lowerer::try_interp`] declines so the caller
//! can unwind to an enclosing clean expression boundary.

use tlx_eval::env::Env;
use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::{self, DefKind, ExprKind as H, LocalId, OpRef};

use super::*;

impl Lowerer<'_> {
    /// Interpreter fallback: binds every IR-bound local the expression uses
    /// (transitively through LET definitions, call-by-name arguments and
    /// operator arguments). If `env` shadows a `LocalId` across distinct
    /// bindings that one flat `ExprKind::Interp` cannot represent, triggers
    /// unwinding to an enclosing clean expression boundary.
    pub(super) fn interp(&mut self, e: &hir::Expr, env: &LEnv) -> Expr {
        if self.expr_unwind {
            return Expr::new(Ty::Val, ExprKind::Fail("expression lowering unwind".into()));
        }
        if let Some(x) = self.try_interp(e, env) {
            return x;
        }
        self.expr_unwind = true;
        Expr::new(Ty::Val, ExprKind::Fail("expression lowering unwind".into()))
    }

    /// Fallible `interp`: returns `None` if `self.keep_lazy` is active
    /// (`ExprKind::Interp` evaluates its root with `keep_lazy = false`, so the
    /// enclosing `FnApp` must fall back as a whole), if `capture()` detects a
    /// shadowed `LocalId` binding conflict across nested environments, or if
    /// `e` (or a captured deferred expression) reads `@` while `self.at` is
    /// active.
    pub(super) fn try_interp(&mut self, e: &hir::Expr, env: &LEnv) -> Option<Expr> {
        if self.keep_lazy {
            return None;
        }
        if self.primed {
            // Inside a primed expression: the interpreter evaluates `e'`.
            let p = hir::Expr::new(H::Builtin { op: B::Prime, args: vec![e.clone()] }, e.span);
            self.primed = false;
            let x = self.try_interp(&p, env);
            self.primed = true;
            return x;
        }
        let mut c = Captures {
            binds: Vec::new(),
            deferred: Vec::new(),
            base: env.base.clone(),
            done: Vec::new(),
            active: Vec::new(),
            shadow_conflict: false,
        };
        let mut used = Vec::new();
        self.free_locals_in_env(e, env, false, &mut used);
        for (l, shifted) in used {
            self.capture(l, env, shifted, &mut c);
            if c.shadow_conflict {
                return None;
            }
        }
        if self.at.is_some() && self.expr_mentions_at(e, &c.deferred) {
            return None;
        }
        Some(Expr::new(Ty::Val, ExprKind::Interp { expr: e.clone(), binds: c.binds, deferred: c.deferred, env: c.base }))
    }

    /// Capture local `l` (and, for by-name and operator arguments, the
    /// locals they use) for an interpreter fallback.
    fn capture(&self, l: LocalId, env: &LEnv, shifted: bool, c: &mut Captures) {
        if c.shadow_conflict {
            return;
        }
        if c.active.contains(&l) {
            c.shadow_conflict = true;
            return;
        }
        let cur = env.binds.iter().rev().find(|(x, _)| *x == l).map(|(_, b)| b.clone());
        if let Some((_, prev, prev_shifted)) = c.done.iter_mut().find(|(x, _, _)| *x == l) {
            if !same_opt_lbind(prev.as_ref(), cur.as_ref()) {
                c.shadow_conflict = true;
                return;
            }
            if !shifted || *prev_shifted {
                return;
            }
            // Previously captured only unshifted; now also reached under a
            // shifted-state construct, so capture any unshifted LET-body
            // dependencies of this thunk/lambda as well.
            *prev_shifted = true;
            c.active.push(l);
            let pos = c.deferred.iter().position(|d| deferred_local(d) == l);
            let before = c.deferred.len();
            match cur.as_ref() {
                Some(LBind::Thunk(te, tenv)) => self.capture_free(te, tenv, true, c),
                Some(LBind::Op(LOp::Ref(OpRef::Def(d)))) if self.ip.prog.def_is_let(*d) => {
                    if let DefKind::Op(body) = &self.ip.prog.defs[d.idx()].kind {
                        self.capture_free(body, env, true, c);
                    }
                }
                Some(LBind::Op(LOp::Lambda(_, body, lenv))) => self.capture_free(body, lenv, true, c),
                _ => {}
            }
            if let Some(pos) = pos {
                let added = c.deferred.len() - before;
                if added > 0 {
                    c.deferred[pos..].rotate_right(added);
                }
            }
            c.active.pop();
            return;
        }
        let Some(b) = cur.clone() else {
            c.done.push((l, None, shifted));
            return; // bound in the constant base environment (or inside the expression)
        };
        c.active.push(l);
        match b {
            LBind::Ir(x) => c.binds.push((l, to_val(x))),
            LBind::Thunk(te, tenv) => {
                self.capture_free(&te, &tenv, shifted, c);
                let once = self.single_valued(&te, &tenv, 0);
                c.deferred.push(if once { Deferred::Once(l, te) } else { Deferred::Thunk(l, te) });
            }
            LBind::Op(LOp::Ref(OpRef::Def(d))) if self.ip.prog.def_is_let(d) => {
                if let DefKind::Op(body) = &self.ip.prog.defs[d.idx()].kind {
                    let params: Arc<[LocalId]> = self.ip.prog.defs[d.idx()].params.clone().into();
                    self.capture_free(body, env, shifted, c);
                    c.deferred.push(Deferred::Lambda(l, params, body.clone()));
                } else {
                    c.deferred.push(Deferred::OpRef(l, OpRef::Def(d)));
                }
            }
            LBind::Op(LOp::Ref(r)) => c.deferred.push(Deferred::OpRef(l, r)),
            LBind::Op(LOp::Lambda(params, body, lenv)) => {
                self.capture_free(&body, &lenv, shifted, c);
                c.deferred.push(Deferred::Lambda(l, params, body));
            }
        }
        c.active.pop();
        c.done.push((l, cur, shifted));
    }

    /// Whether by-name argument `e` (bound in `env`) has one value in a
    /// given (unprimed) context: deterministic, without effects and not
    /// action-level, also through the LET definitions it calls and the
    /// by-name arguments it reads. Its first evaluation can then serve every
    /// use, as when the interpreter evaluates the argument at the call.
    fn single_valued(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        if depth > 8 || self.expr_volatile(e) || self.action_level_expr(e) {
            return false;
        }
        let mut used = Vec::new();
        self.free_locals(e, &mut used, &mut Vec::new());
        used.iter().all(|l| {
            if tlx_eval::env::is_let_cache_key(*l) {
                return true;
            }
            match env.lookup(*l, &self.ip.prog) {
                None | Some(LBind::Ir(_)) => true,
                Some(LBind::Thunk(te, tenv)) => self.single_valued(&te, &tenv, depth + 1),
                Some(LBind::Op(_)) => false,
            }
        })
    }

    /// Whether `e` (with the LET definitions it calls) may observe the next
    /// state or apply an operator argument.
    fn action_level_expr(&self, e: &hir::Expr) -> bool {
        let here = match &*e.kind {
            H::Builtin { op: B::Prime | B::Unchanged | B::Enabled | B::Always | B::Eventually | B::LeadsTo, .. }
            | H::BoxAction { .. }
            | H::AngleAction { .. }
            | H::Fairness { .. }
            | H::TemporalQuant { .. }
            | H::Apply { op: OpRef::Param(_), .. } => true,
            H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) => self.ip.is_action_level(*d),
            H::Apply { op: OpRef::Const(c), .. } => match self.ip.const_op_ref(*c) {
                Some(OpRef::Def(d)) => self.ip.is_action_level(d),
                Some(OpRef::Builtin(_)) => false,
                _ => true,
            },
            H::Let { defs, .. } => defs.iter().any(|d| self.ip.is_action_level(*d)),
            _ => false,
        };
        let mut found = here;
        if !found {
            tlx_sema::visit::children(e, &mut |c| found = found || self.action_level_expr(c));
        }
        found
    }

    /// Capture the locals of deferred expression `e` (bound in `env`).
    fn capture_free(&self, e: &hir::Expr, env: &LEnv, shifted: bool, c: &mut Captures) {
        c.base = c.base.extend_from(&env.base);
        let mut used = Vec::new();
        self.free_locals_in_env(e, env, shifted, &mut used);
        for (u, s) in used {
            self.capture(u, env, s, c);
        }
    }

    /// Locals referenced by `e` in `env` for `try_interp` capture (tracking
    /// shifted-state contexts and skipping bodies of already-cached unshifted
    /// 0-ary `LET` definitions).
    fn free_locals_in_env(&self, e: &hir::Expr, env: &LEnv, shifted: bool, out: &mut Vec<(LocalId, bool)>) {
        self.walk_free_locals(e, Some(env), shifted, &mut Vec::new(), out, &mut Vec::new());
    }

    /// Locals referenced by `e`, conservatively traversing all applied or
    /// passed `LET` definitions (used by `single_valued`, `calls::captures`,
    /// `unrolled_quant`, and `sort_seq`).
    pub(super) fn free_locals(&self, e: &hir::Expr, out: &mut Vec<LocalId>, seen: &mut Vec<hir::DefId>) {
        let mut pairs: Vec<(LocalId, bool)> = out.iter().map(|&l| (l, false)).collect();
        let mut seen_pairs: Vec<(hir::DefId, bool)> = seen.iter().map(|&d| (d, false)).collect();
        self.walk_free_locals(e, None, false, &mut Vec::new(), &mut pairs, &mut seen_pairs);
        out.clear();
        out.extend(pairs.into_iter().map(|(l, _)| l));
        seen.clear();
        seen.extend(seen_pairs.into_iter().map(|(d, _)| d));
    }

    /// Shared free-local walker across `free_locals_in_env` (`env = Some(..)`)
    /// and conservative syntactic `free_locals` (`env = None`).
    fn walk_free_locals(
        &self,
        e: &hir::Expr,
        env: Option<&LEnv>,
        shifted: bool,
        shadowed_lets: &mut Vec<hir::DefId>,
        out: &mut Vec<(LocalId, bool)>,
        seen: &mut Vec<(hir::DefId, bool)>,
    ) {
        let mut child_shifted = shifted;
        match &*e.kind {
            H::Let { defs, body } if env.is_some() => {
                let prev = shadowed_lets.len();
                shadowed_lets.extend_from_slice(defs);
                self.walk_free_locals(body, env, shifted, shadowed_lets, out, seen);
                shadowed_lets.truncate(prev);
                return;
            }
            H::Local(l) | H::Apply { op: OpRef::Param(l), .. } | H::OpArg(OpRef::Param(l)) => {
                record_free_local(out, *l, shifted);
            }
            H::Builtin { op: B::Prime | B::Unchanged | B::Enabled | B::Compose, .. } | H::BoxAction { .. } | H::AngleAction { .. }
                if env.is_some() =>
            {
                child_shifted = true;
            }
            H::Apply { op: OpRef::Def(d), args } if self.ip.prog.def_is_let(*d) => {
                let k = tlx_eval::env::let_cache_key(*d);
                if let Some(env_ref) = env {
                    if !shifted
                        && !shadowed_lets.contains(d)
                        && args.is_empty()
                        && self.ip.is_let_cacheable(*d)
                        && matches!(env_ref.lookup(k, &self.ip.prog), Some(LBind::Ir(_)))
                    {
                        record_free_local(out, k, false);
                        return;
                    }
                }
                self.walk_let_def_free_locals(*d, env, shifted, shadowed_lets, out, seen);
            }
            H::OpArg(OpRef::Def(d)) if self.ip.prog.def_is_let(*d) => {
                self.walk_let_def_free_locals(*d, env, shifted, shadowed_lets, out, seen);
            }
            _ => {}
        }
        tlx_sema::visit::children(e, &mut |c| self.walk_free_locals(c, env, child_shifted, shadowed_lets, out, seen));
    }

    /// Single owner for recording a referenced `LET` definition's cache key
    /// and descending into its operator body or function bounds/body.
    fn walk_let_def_free_locals(
        &self,
        d: hir::DefId,
        env: Option<&LEnv>,
        shifted: bool,
        shadowed_lets: &mut Vec<hir::DefId>,
        out: &mut Vec<(LocalId, bool)>,
        seen: &mut Vec<(hir::DefId, bool)>,
    ) {
        if seen.contains(&(d, shifted)) {
            return;
        }
        seen.push((d, shifted));
        if !shadowed_lets.contains(&d) {
            record_free_local(out, tlx_eval::env::let_cache_key(d), shifted);
        }
        match &self.ip.prog.defs[d.idx()].kind {
            DefKind::Op(body) => self.walk_free_locals(body, env, shifted, shadowed_lets, out, seen),
            DefKind::Fn { bounds, body } => {
                for b in bounds {
                    self.walk_free_locals(&b.set, env, shifted, shadowed_lets, out, seen);
                }
                self.walk_free_locals(body, env, shifted, shadowed_lets, out, seen);
            }
            DefKind::Pending => {}
        }
    }

    /// Whether `e` or any deferred expression in `deferred` may read `@`
    /// (`H::At`), including inside `LET` definitions they apply.
    fn expr_mentions_at(&self, e: &hir::Expr, deferred: &[Deferred]) -> bool {
        fn has_at(ip: &Interp, e: &hir::Expr, seen: &mut Vec<hir::DefId>) -> bool {
            match &*e.kind {
                H::At => return true,
                // Inner EXCEPT rebinds `@` inside its update RHS, while base/keys still read outer `@`.
                H::Except { base, updates } => {
                    return has_at(ip, base, seen)
                        || updates.iter().any(|(keys, _)| {
                            keys.iter().any(|k| match k {
                                hir::ExceptKey::Index(es) => es.iter().any(|x| has_at(ip, x, seen)),
                                hir::ExceptKey::Field(_) => false,
                            })
                        });
                }
                H::Apply { op: OpRef::Def(d), .. } | H::OpArg(OpRef::Def(d)) if ip.prog.def_is_let(*d) && !seen.contains(d) => {
                    seen.push(*d);
                    let in_def = match &ip.prog.defs[d.idx()].kind {
                        DefKind::Op(body) => has_at(ip, body, seen),
                        DefKind::Fn { bounds, body } => bounds.iter().any(|b| has_at(ip, &b.set, seen)) || has_at(ip, body, seen),
                        DefKind::Pending => false,
                    };
                    if in_def {
                        return true;
                    }
                }
                _ => {}
            }
            let mut found = false;
            tlx_sema::visit::children(e, &mut |c| found = found || has_at(ip, c, seen));
            found
        }
        let mut seen = Vec::new();
        has_at(self.ip, e, &mut seen)
            || deferred.iter().any(|d| match d {
                Deferred::Thunk(_, x) | Deferred::Once(_, x) | Deferred::Lambda(_, _, x) => has_at(self.ip, x, &mut seen),
                Deferred::OpRef(_, OpRef::Def(d)) if self.ip.prog.def_is_let(*d) => match &self.ip.prog.defs[d.idx()].kind {
                    DefKind::Op(body) => has_at(self.ip, body, &mut seen),
                    _ => false,
                },
                Deferred::OpRef(..) => false,
            })
    }
}

/// What an interpreter fallback captures from the lowering environment.
struct Captures {
    /// IR values of locals.
    binds: Vec<(LocalId, Expr)>,
    /// By-name and operator arguments, bound lazily in this order.
    deferred: Vec<Deferred>,
    /// The constant environment (extended by those of deferred arguments).
    base: Env,
    /// Locals already captured, together with their resolved binding and
    /// whether shifted-state dependencies were already traversed.
    done: Vec<(LocalId, Option<LBind>, bool)>,
    /// Locals currently being captured (detects recursive `LocalId` shadowing).
    active: Vec<LocalId>,
    /// Set when two references to the same `LocalId` resolve to distinct
    /// bindings that one flat `ExprKind::Interp` cannot represent.
    shadow_conflict: bool,
}

fn record_free_local(out: &mut Vec<(LocalId, bool)>, l: LocalId, shifted: bool) {
    if let Some((_, prev)) = out.iter_mut().find(|(x, _)| *x == l) {
        *prev |= shifted;
    } else {
        out.push((l, shifted));
    }
}

fn deferred_local(d: &Deferred) -> LocalId {
    match d {
        Deferred::Thunk(l, _) | Deferred::Once(l, _) | Deferred::OpRef(l, _) | Deferred::Lambda(l, _, _) => *l,
    }
}

fn same_opt_lbind(a: Option<&LBind>, b: Option<&LBind>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(LBind::Ir(x)), Some(LBind::Ir(y))) => same_simple_ir(x, y),
        (Some(LBind::Thunk(ae, aenv)), Some(LBind::Thunk(be, benv))) => {
            Arc::ptr_eq(&ae.kind, &be.kind) && Arc::ptr_eq(&aenv.binds, &benv.binds)
        }
        (Some(LBind::Op(LOp::Ref(x))), Some(LBind::Op(LOp::Ref(y)))) => x == y,
        (Some(LBind::Op(LOp::Lambda(_, ab, aenv))), Some(LBind::Op(LOp::Lambda(_, bb, benv)))) => {
            Arc::ptr_eq(&ab.kind, &bb.kind) && Arc::ptr_eq(&aenv.binds, &benv.binds)
        }
        _ => false,
    }
}

fn same_simple_ir(a: &Expr, b: &Expr) -> bool {
    a.ty == b.ty
        && match (&*a.kind, &*b.kind) {
            (ExprKind::Temp(x), ExprKind::Temp(y)) => x == y,
            (ExprKind::Var(x), ExprKind::Var(y)) | (ExprKind::NextVar(x), ExprKind::NextVar(y)) => x == y,
            (ExprKind::Const(x), ExprKind::Const(y)) => x == y,
            (ExprKind::ConstWords(x), ExprKind::ConstWords(y)) => x == y,
            (ExprKind::Convert(x), ExprKind::Convert(y)) => same_simple_ir(x, y),
            (ExprKind::Slice { base: x, loc: i }, ExprKind::Slice { base: y, loc: j }) => i == j && same_simple_ir(x, y),
            (ExprKind::ValOp { op: ox, args: ax }, ExprKind::ValOp { op: oy, args: ay }) => {
                ox == oy && ax.len() == ay.len() && ax.iter().zip(ay).all(|(x, y)| same_simple_ir(x, y))
            }
            _ => false,
        }
}

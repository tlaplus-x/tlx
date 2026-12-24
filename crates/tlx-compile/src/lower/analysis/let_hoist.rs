//! Entry-point hoisting for multi-use 0-ary `LET` definitions (`let_temps` /
//! `let_temps_stmt`) gated on purity, string-creation absence, and either
//! strict left-to-right spine evaluation or speculative IR totality
//! (`total_filter_predicate`).

use tlx_sema::builtins::{Arguments, Builtin as B};
use tlx_sema::hir::{self, DefKind, ExprKind as H, OpRef};

use super::super::calls::DemandCtx;
use super::super::expr::SetMode;
use super::super::{temp_ref, LBind, LEnv, Lowerer, St};
use super::strict::{strict_expr_prefix, strict_op_arg_limit, strict_stmt_entry, ExprPrefix, StmtEntry};
use crate::ir::{Expr, ExprKind, Temp};

/// Read-only context and monotonic state for collecting 0-ary `LET`
/// definitions guaranteed to evaluate unconditionally on the strict
/// left-to-right spine of a `LET` body in strictly increasing `defs` order.
struct StrictLetWalk<'a, 'b> {
    lw: &'a Lowerer<'b>,
    defs: &'a [hir::DefId],
    hoistable: &'a [(usize, hir::DefId)],
    env: &'a LEnv,
    st: &'a St,
    min_idx: usize,
    /// Pure, string-free local already evaluated on the strict spine whose
    /// thunk may still fail; a candidate `LET` def encountered immediately
    /// after it may be hoisted only if its own body strictly evaluates this
    /// exact same local before any other fallible expression.
    pending_local: Option<hir::LocalId>,
    out: Vec<hir::DefId>,
}

impl StrictLetWalk<'_, '_> {
    fn walk_stmt(&mut self, max_idx: usize, e: &hir::Expr, depth: usize) {
        if depth > 12 {
            return;
        }
        match strict_stmt_entry(e) {
            StmtEntry::AndFirst(inner) | StmtEntry::LetBody(inner) => self.walk_stmt(max_idx, inner, depth + 1),
            StmtEntry::Expr(x) => {
                let _ = self.walk_expr(max_idx, x, depth + 1);
            }
            StmtEntry::Implies(lhs) if !self.lw.ip.is_builtin_overridden(B::Implies) => {
                let _ = self.walk_expr(max_idx, lhs, depth + 1);
            }
            StmtEntry::AssignOrRel { op, lhs, rhs } if !self.lw.ip.is_builtin_overridden(op) => {
                let unassigned_lhs = if self.st.init {
                    matches!(&*lhs.kind, H::Var(v) if !self.st.assigned[v.idx()])
                } else {
                    matches!(
                        &*lhs.kind,
                        H::Builtin { op: B::Prime, args: p }
                            if matches!(p.first().map(|x| &*x.kind), Some(H::Var(v)) if !self.st.assigned[v.idx()])
                    )
                };
                if unassigned_lhs {
                    let _ = self.walk_expr(max_idx, rhs, depth + 1);
                } else if self.lw.unassigned_target(lhs, self.env, self.st).is_none() {
                    let _ = self.walk_expr(max_idx, e, depth + 1);
                }
            }
            StmtEntry::StrictBuiltin(op) if !self.lw.ip.is_builtin_overridden(op) => {
                let _ = self.walk_expr(max_idx, e, depth + 1);
            }
            StmtEntry::None => {
                if let H::Apply { op: OpRef::Def(d), args } = &*e.kind {
                    let rd = self.lw.ip.redirect_def(*d);
                    let def = &self.lw.ip.prog.defs[rd.idx()];
                    if !args.is_empty()
                        && def.builtin.is_none()
                        && !self.lw.ip.has_def_value(rd)
                        && !self.lw.ip.is_const_def(rd)
                        && def.params.len() == args.len()
                    {
                        if let DefKind::Op(cbody) = &def.kind {
                            for i in self.lw.strict_entry_params(cbody, &def.params, self.st) {
                                if !self.walk_expr(max_idx, &args[i], depth + 1) {
                                    break;
                                }
                            }
                        }
                    }
                }
            }
            StmtEntry::Implies(_) | StmtEntry::AssignOrRel { .. } | StmtEntry::StrictBuiltin(_) => {}
        }
    }

    /// Walk the strict left-to-right evaluation prefix of `e`, returning `true`
    /// only when `e` is trivially infallible or is a `hoistable` `LET` def
    /// already scheduled in `out` in monotonically increasing `defs` order so
    /// subsequent sibling operands may safely follow it in `lets`.
    fn walk_expr(&mut self, max_idx: usize, e: &hir::Expr, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        match &*e.kind {
            H::Bool(_) | H::Str(_) | H::OpArg(_) | H::Lambda { .. } => return true,
            H::Num(n) => return i32::try_from(*n).is_ok(),
            H::Var(v) => return !self.st.init || self.st.assigned[v.idx()],
            H::Local(l) => {
                return match self.env.lookup(*l, &self.lw.ip.prog) {
                    Some(LBind::Ir(x)) => matches!(&*x.kind, ExprKind::Temp(_) | ExprKind::Const(_) | ExprKind::ConstWords(_)),
                    Some(LBind::Thunk(te, tenv)) => self.thunk_infallible(&te, &tenv, depth + 1),
                    _ => false,
                };
            }
            H::Apply { op: OpRef::Def(d), args } => return self.walk_apply(max_idx, e, *d, args, depth),
            H::Let { body, .. } => {
                let _ = self.walk_expr(max_idx, body, depth + 1);
                return false;
            }
            _ => {}
        }
        match strict_expr_prefix(e) {
            ExprPrefix::Single(child) => {
                let _ = self.walk_expr(max_idx, child, depth + 1);
                false
            }
            ExprPrefix::Field { record, field } => {
                let rec_ok = self.walk_expr(max_idx, record, depth + 1);
                rec_ok && self.field_known_present(record, field)
            }
            ExprPrefix::Implies(lhs) if !self.lw.ip.is_builtin_overridden(B::Implies) => {
                let _ = self.walk_expr(max_idx, lhs, depth + 1);
                false
            }
            ExprPrefix::Builtin { op, args } if !self.lw.ip.is_builtin_overridden(op) => {
                match op.metadata().arguments {
                    Arguments::Values => {
                        let saved_pending = self.pending_local;
                        for a in args {
                            if !self.walk_expr(max_idx, a, depth + 1) {
                                if self.pending_local.is_none() {
                                    if let H::Local(l) = &*a.kind {
                                        if !self.lw.hir_volatile(a, self.env, 0) && !self.lw.expr_makes_strings(a, self.env) {
                                            self.pending_local = Some(*l);
                                            continue;
                                        }
                                    }
                                }
                                break;
                            }
                        }
                        self.pending_local = saved_pending;
                    }
                    Arguments::Operator(mask) => {
                        let limit = strict_op_arg_limit(op, args.len());
                        for (i, a) in args[..limit].iter().enumerate() {
                            if i < 8 && (mask & (1u8 << i)) != 0 {
                                continue;
                            }
                            if !self.walk_expr(max_idx, a, depth + 1) {
                                break;
                            }
                        }
                    }
                    Arguments::Special => {}
                }
                false
            }
            ExprPrefix::FnApp { func, args } => {
                // `func` is evaluated under `KeepLazy = true`, so do not walk
                // into `func`; only continue into `args` when `func` is a
                // trivially total already-bound value.
                let func_total = match &*func.kind {
                    H::Var(v) => !self.st.init || self.st.assigned[v.idx()],
                    H::Local(l) => matches!(
                        self.env.lookup(*l, &self.lw.ip.prog),
                        Some(LBind::Ir(x)) if matches!(&*x.kind, ExprKind::Temp(_) | ExprKind::Const(_) | ExprKind::ConstWords(_))
                    ),
                    _ => false,
                };
                if func_total {
                    for a in args {
                        if !self.walk_expr(max_idx, a, depth + 1) {
                            break;
                        }
                    }
                }
                false
            }
            // First-only literal traversal: subsequent elements are skipped so
            // a multi-element literal does not hoist a later `LET` past a
            // potentially failing earlier element.
            ExprPrefix::SeqLiteral(es) => {
                let _ = self.walk_expr(max_idx, &es[0], depth + 1);
                false
            }
            ExprPrefix::RecordLiteral(fs) => {
                let _ = self.walk_expr(max_idx, &fs[0].1, depth + 1);
                false
            }
            ExprPrefix::Implies(_) | ExprPrefix::Builtin { .. } | ExprPrefix::None => false,
        }
    }

    fn walk_apply(&mut self, max_idx: usize, e: &hir::Expr, d: hir::DefId, args: &[hir::Expr], depth: usize) -> bool {
        let rd = self.lw.ip.redirect_def(d);
        if args.is_empty() {
            if let Some(d_idx) = self.defs[..max_idx].iter().position(|&cand| self.lw.ip.redirect_def(cand) == rd) {
                let raw = self.defs[d_idx];
                if self.out.contains(&raw) {
                    return true;
                }
                let is_hoistable = self.hoistable.iter().any(|&(idx, _)| idx == d_idx);
                if d_idx < self.min_idx {
                    return false;
                }
                if let DefKind::Op(b) = &self.lw.ip.prog.defs[rd.idx()].kind {
                    if let Some(req_l) = self.pending_local {
                        if is_hoistable && self.strictly_forces_local_first(b, req_l, 0) {
                            self.out.push(raw);
                            self.min_idx = d_idx + 1;
                        }
                        return false;
                    }
                    // Stepping to an earlier `LET` def strictly decreases
                    // `max_idx`, so resetting `depth` preserves termination
                    // via the lexicographic measure `(max_idx, 12 - depth)`
                    // while supporting arbitrarily deep flat `LET` chains.
                    let _ = self.walk_expr(d_idx, b, 0);
                    if is_hoistable {
                        self.out.push(raw);
                        self.min_idx = d_idx + 1;
                        return true;
                    }
                }
                return false;
            }
            if matches!(
                self.env.lookup(tlx_eval::env::let_cache_key(rd), &self.lw.ip.prog),
                Some(LBind::Ir(x)) if matches!(&*x.kind, ExprKind::Temp(_) | ExprKind::Const(_) | ExprKind::ConstWords(_))
            ) {
                return true;
            }
            if self.lw.ip.prog.def_is_let(rd) && !self.lw.ip.is_recursive(rd) && !self.lw.ip.has_def_value(rd) {
                if let DefKind::Op(b) = &self.lw.ip.prog.defs[rd.idx()].kind {
                    let _ = self.walk_expr(max_idx, b, depth + 1);
                }
                return false;
            }
            return !self.lw.hir_volatile(e, self.env, 0)
                && !self.lw.expr_makes_strings(e, self.env)
                && self.lw.const_value(e, self.env).is_some();
        }
        let def = &self.lw.ip.prog.defs[rd.idx()];
        if !self.lw.ip.defers_arg_errors(rd) && !self.lw.ip.has_def_value(rd) && def.params.len() == args.len() {
            let limit = def.builtin.map_or(args.len(), |b| strict_op_arg_limit(b, args.len()));
            for (p, a) in def.params.iter().zip(&args[..limit]) {
                if self.lw.ip.prog.locals[p.idx()].arity > 0 {
                    continue;
                }
                if !self.walk_expr(max_idx, a, depth + 1) {
                    break;
                }
            }
        } else if def.builtin.is_none() && !self.lw.ip.has_def_value(rd) && !self.lw.ip.is_const_def(rd) && def.params.len() == args.len() {
            if let DefKind::Op(cbody) = &def.kind {
                for i in self.lw.strict_entry_params(cbody, &def.params, self.st) {
                    if !self.walk_expr(max_idx, &args[i], depth + 1) {
                        break;
                    }
                }
            }
        }
        false
    }

    /// Whether `record.field` is guaranteed not to fail because `record` is
    /// already bound to a typed `Shape::Record` containing `field`.
    fn field_known_present(&self, record: &hir::Expr, field: &str) -> bool {
        let H::Local(l) = &*record.kind else { return false };
        let Some(LBind::Ir(x)) = self.env.lookup(*l, &self.lw.ip.prog) else { return false };
        matches!(self.lw.shape_of(x.ty), Some(tlx_layout::Shape::Record(fs)) if fs.iter().any(|(f, _)| f.as_str() == field))
    }

    /// Whether a call-by-name thunk `e` in `env` is trivially infallible
    /// (never raises a runtime error when forced).
    fn thunk_infallible(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        match &*e.kind {
            H::Bool(_) | H::Str(_) | H::OpArg(_) | H::Lambda { .. } => true,
            H::Num(n) => i32::try_from(*n).is_ok(),
            H::Var(v) => !self.st.init || self.st.assigned[v.idx()],
            H::Local(l) => match env.lookup(*l, &self.lw.ip.prog) {
                Some(LBind::Ir(x)) => matches!(&*x.kind, ExprKind::Temp(_) | ExprKind::Const(_) | ExprKind::ConstWords(_)),
                Some(LBind::Thunk(te, tenv)) => self.thunk_infallible(&te, &tenv, depth + 1),
                _ => false,
            },
            // `a..b` is infallible (`ops::interval`) whenever both bounds are
            // guaranteed to evaluate to integers without error.
            H::Builtin { op: B::DotDot, args } if args.len() == 2 && !self.lw.ip.is_builtin_overridden(B::DotDot) => {
                self.int_expr_infallible(&args[0], env, depth + 1) && self.int_expr_infallible(&args[1], env, depth + 1)
            }
            _ => false,
        }
    }

    /// Whether `e` in `env` is guaranteed to evaluate to a TLC integer
    /// without error.
    fn int_expr_infallible(&self, e: &hir::Expr, env: &LEnv, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        match &*e.kind {
            H::Num(n) => i32::try_from(*n).is_ok(),
            H::Var(v) if !self.st.init || self.st.assigned[v.idx()] => {
                matches!(self.lw.shape_of(self.lw.var_ty(v.idx())), Some(tlx_layout::Shape::Int { .. }))
            }
            H::Local(l) => match env.lookup(*l, &self.lw.ip.prog) {
                Some(LBind::Ir(x)) => {
                    matches!(&*x.kind, ExprKind::Temp(_) | ExprKind::Const(_) | ExprKind::ConstWords(_))
                        && (x.ty == crate::ir::Ty::Int
                            || matches!(self.lw.shape_of(x.ty), Some(tlx_layout::Shape::Int { .. }))
                            || matches!(&*x.kind, ExprKind::Const(tlx_value::Value::Int(_))))
                }
                Some(LBind::Thunk(te, tenv)) => self.int_expr_infallible(&te, &tenv, depth + 1),
                _ => false,
            },
            _ => false,
        }
    }
    /// Whether `e` strictly evaluates `H::Local(target)` as its very first
    /// operation before any other potentially failing subexpression.
    fn strictly_forces_local_first(&self, e: &hir::Expr, target: hir::LocalId, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        if let H::Local(l) = &*e.kind {
            return *l == target;
        }
        let next = match strict_expr_prefix(e) {
            ExprPrefix::Single(child) | ExprPrefix::Field { record: child, .. } => Some(child),
            ExprPrefix::Implies(lhs) if !self.lw.ip.is_builtin_overridden(B::Implies) => Some(lhs),
            ExprPrefix::Builtin { op, args }
                if !args.is_empty() && !self.lw.ip.is_builtin_overridden(op) && matches!(op.metadata().arguments, Arguments::Values) =>
            {
                Some(&args[0])
            }
            ExprPrefix::SeqLiteral(es) => es.first(),
            ExprPrefix::RecordLiteral(fs) => fs.first().map(|(_, v)| v),
            ExprPrefix::FnApp { .. } | ExprPrefix::Implies(_) | ExprPrefix::Builtin { .. } | ExprPrefix::None => None,
        };
        next.is_some_and(|c| self.strictly_forces_local_first(c, target, depth + 1))
    }
}

impl Lowerer<'_> {
    /// LET definitions that are used more than once and whose value cannot
    /// depend on the next state, computed once at the LET: the extended
    /// environment and the temp bindings (in order). When `expr_mode` is
    /// `Some(mode)` (pure expression position, never an action statement),
    /// each cached 0-arity LET is lowered under the loosest `SetMode` allowed
    /// by all of its syntactic uses (`Exact < ActionIter < SetExt`).
    pub(in crate::lower) fn let_temps(
        &mut self,
        defs: &[hir::DefId],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        expr_mode: Option<SetMode>,
    ) -> (LEnv, Vec<(Temp, Expr)>) {
        self.let_temps_in(defs, body, env, st, expr_mode.map(DemandCtx::Expr))
    }

    /// Statement-position counterpart to [`Self::let_temps`] (`go`, `H::Let`),
    /// propagating `SetMode::ActionIter` / `SetMode::SetExt` across action
    /// quantifiers, unassigned `\in` bounds, guards, and helper calls while
    /// keeping value-escaping / assignment uses in `SetMode::Exact`.
    pub(in crate::lower) fn let_temps_stmt(
        &mut self,
        defs: &[hir::DefId],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
    ) -> (LEnv, Vec<(Temp, Expr)>) {
        self.let_temps_in(defs, body, env, st, Some(DemandCtx::Stmt))
    }

    fn let_temps_in(
        &mut self,
        defs: &[hir::DefId],
        body: &hir::Expr,
        env: &LEnv,
        st: &St,
        ctx: Option<DemandCtx>,
    ) -> (LEnv, Vec<(Temp, Expr)>) {
        let mut env2 = env.clone();
        let mut lets = Vec::new();
        if self.primed || self.keep_lazy {
            return (env2, lets);
        }
        let mut cacheable = Vec::new();
        for (idx, d) in defs.iter().enumerate() {
            if !self.ip.is_let_cacheable(*d) {
                continue;
            }
            let mut uses = tlx_sema::visit::zero_ary_def_uses(&self.ip.prog, body, *d);
            for o in defs {
                uses += tlx_sema::visit::zero_ary_def_uses_in_def(&self.ip.prog, *o, *d);
            }
            if uses >= 2 {
                cacheable.push((idx, *d));
            }
        }
        if cacheable.is_empty() {
            return (env2, lets);
        }
        let let_modes = ctx.map(|c| self.let_set_modes_for(defs, body, env, st, c));
        let mut hoistable = Vec::new();
        for (idx, d) in cacheable {
            let DefKind::Op(b) = &self.ip.prog.defs[d.idx()].kind else { continue };
            if self.hir_volatile(b, &env2, 0) || self.expr_makes_strings(b, &env2) {
                continue;
            }
            if (self.is_const_table_spine(b, &env2, st) || matches!(&*b.kind, H::FnConstruct { .. }))
                && self.let_def_all_projected(d, defs, body)
            {
                continue;
            }
            hoistable.push((idx, d));
        }
        if hoistable.is_empty() {
            return (env2, lets);
        }
        let mut walk =
            StrictLetWalk { lw: self, defs, hoistable: &hoistable, env: &env2, st, min_idx: 0, pending_local: None, out: Vec::new() };
        if ctx == Some(DemandCtx::Stmt) {
            walk.walk_stmt(defs.len(), body, 0);
        } else {
            let _ = walk.walk_expr(defs.len(), body, 0);
        }
        let strict_defs = walk.out;
        for (idx, d) in hoistable {
            let DefKind::Op(b) = &self.ip.prog.defs[d.idx()].kind else { continue };
            let b = b.clone();
            let mode = let_modes.as_ref().map_or(SetMode::Exact, |ms| ms[idx]);
            let v = if strict_defs.contains(&d) {
                let v = self.expr_with_mode(&b, &env2, st, mode);
                if self.expr_unwind {
                    return (env2, lets);
                }
                v
            } else {
                let Some(v) = self.try_speculative(|this| {
                    let v = this.with_guarded_branch(true, |this| this.expr_with_mode(&b, &env2, st, mode));
                    (!this.expr_unwind && this.total_filter_predicate(&v)).then_some(v)
                }) else {
                    continue;
                };
                v
            };
            if matches!(&*v.kind, ExprKind::Const(_) | ExprKind::ConstWords(_)) {
                env2 = env2.bind(tlx_eval::env::let_cache_key(d), LBind::Ir(v));
                continue;
            }
            let t = self.temp(v.ty);
            self.note_temp(t, &v);
            env2 = env2.bind(tlx_eval::env::let_cache_key(d), LBind::Ir(temp_ref(v.ty, t)));
            lets.push((t, v));
        }
        (env2, lets)
    }
}

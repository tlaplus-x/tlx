//! Scoped RAII frame management for temporary [`LowerCtx`] state (`CODE-12`).
//!
//! Temporary lowering state (`locals`, `check_env`, `in_verified_quant`,
//! `active_rec`, and speculative `used_groups` marks) is owned by [`LowerScope`]
//! and restored automatically on every exit path — normal return, early `?`,
//! and stack unwinding — while persistent interning registries and budgets
//! remain outside the frame.

use std::ops::{Deref, DerefMut};

use super::{AtomKind, GroupMask, LowerCtx, Slot};
use crate::hir::{Bound, BoundVars, DefId, Expr, LocalId};
use crate::optimize::phase::sym_totality::{CheckEnv, MvType, Shape};
use crate::optimize::phase::SymGroupKind;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeExitMode {
    /// Restore all frame fields including `used_groups` (default on `None` or unwind).
    RollbackAll,
    /// Restore lexical frame fields (`locals`, `check_env`, `in_verified_quant`, `active_rec`)
    /// while keeping `used_groups` marks (set on `Some` in lexical scopes).
    KeepUsedGroups,
    /// Retain all frame mutations including pushed locals and `used_groups` (set on `Some`
    /// in transactional binder helpers such as `lower_step_bounds` and `lower_witness_bounds`).
    CommitAll,
}

/// RAII guard owning one lexical or transactional frame of temporary [`LowerCtx`] state.
pub(in crate::optimize::phase) struct LowerScope<'ctx, 'a> {
    ctx: &'ctx mut LowerCtx<'a>,
    locals_len: usize,
    check_env: Option<CheckEnv>,
    used_groups: GroupMask,
    in_verified_quant: bool,
    active_rec: Option<DefId>,
    mode: ScopeExitMode,
}

impl<'a> Deref for LowerScope<'_, 'a> {
    type Target = LowerCtx<'a>;

    fn deref(&self) -> &Self::Target {
        self.ctx
    }
}

impl DerefMut for LowerScope<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.ctx
    }
}

impl Drop for LowerScope<'_, '_> {
    fn drop(&mut self) {
        if self.mode == ScopeExitMode::CommitAll {
            return;
        }
        self.ctx.locals.truncate(self.locals_len);
        if let Some(env) = self.check_env.take() {
            self.ctx.check_env = env;
        }
        self.ctx.in_verified_quant = self.in_verified_quant;
        self.ctx.active_rec = self.active_rec;
        if self.mode == ScopeExitMode::RollbackAll {
            self.ctx.used_groups = self.used_groups;
        }
    }
}

impl<'a> LowerScope<'_, 'a> {
    pub(in crate::optimize::phase) fn bind_local(&mut self, id: LocalId, set_expr: Option<&Expr>) {
        self.ctx.push_bound_local_inner(id, set_expr);
    }

    pub(in crate::optimize::phase) fn bind_sym_key(&mut self, id: LocalId, group_idx: usize) {
        self.ctx.push_sym_key_local_inner(id, group_idx);
    }

    pub(super) fn bind_local_raw(&mut self, id: LocalId, ak: AtomKind, shape: Shape, dom_origin: Option<(Expr, bool)>) {
        self.ctx.locals.push(Slot::Local(id, ak));
        self.ctx.check_env.bind_local(id, shape, dom_origin);
    }

    /// Push a `Slot::Local` onto the De Bruijn stack when `check_env` already
    /// carries the local's binding (e.g. `IterRec`/`LetRec` `body_env`).
    pub(super) fn push_local_slot_only(&mut self, id: LocalId, ak: AtomKind) {
        self.ctx.locals.push(Slot::Local(id, ak));
    }

    pub(in crate::optimize::phase) fn push_at(&mut self) {
        self.ctx.locals.push(Slot::At);
    }

    pub(super) fn push_at_with_shape(&mut self, at_shape: Option<Shape>) {
        self.ctx.locals.push(Slot::At);
        self.ctx.check_env.replace_at_shape(at_shape);
    }

    pub(super) fn push_temp(&mut self) -> usize {
        self.ctx.locals.push(Slot::Temp);
        self.ctx.locals.len() - 1
    }

    pub(super) fn enter_verified_quant(&mut self) {
        self.ctx.in_verified_quant = true;
    }

    pub(super) fn set_partial_key_free(&mut self, partial: bool) {
        self.ctx.check_env.set_partial_key_free(partial);
    }

    pub(super) fn replace_check_env(&mut self, env: CheckEnv) {
        self.ctx.check_env = env;
    }

    pub(super) fn set_active_rec(&mut self, id: DefId) {
        self.ctx.active_rec = Some(id);
    }

    pub(super) fn apply_positive_fact_at(&mut self, fact: &Expr, in_prime: bool) {
        self.ctx.totality.apply_positive_fact(fact, in_prime, &mut self.ctx.check_env);
    }

    pub(super) fn apply_negative_fact_at(&mut self, fact: &Expr, in_prime: bool) {
        self.ctx.totality.apply_negative_fact(fact, in_prime, &mut self.ctx.check_env);
    }

    /// Reset `check_env` to the snapshot captured when this scope was entered.
    pub(super) fn reset_check_env_to_entry(&mut self) {
        if let Some(ref saved) = self.check_env {
            self.ctx.check_env = saved.clone();
        }
    }

    /// Snapshot the current `check_env` for intra-scope branching (e.g. `CASE` arms).
    pub(super) fn snapshot_check_env(&self) -> CheckEnv {
        self.ctx.check_env.clone()
    }
}

impl<'a> LowerCtx<'a> {
    fn enter_scope(&mut self) -> LowerScope<'_, 'a> {
        let locals_len = self.locals.len();
        let check_env = Some(self.check_env.clone());
        let used_groups = self.used_groups;
        let in_verified_quant = self.in_verified_quant;
        let active_rec = self.active_rec;
        LowerScope { ctx: self, locals_len, check_env, used_groups, in_verified_quant, active_rec, mode: ScopeExitMode::RollbackAll }
    }

    /// Run `f` inside a lexical scope.
    ///
    /// On `Some`, restores `locals`, `check_env`, `in_verified_quant`, and
    /// `active_rec` while preserving any `used_groups` bits marked during `f`.
    /// On `None` or unwinding, restores all of the above *and* `used_groups`.
    pub(in crate::optimize::phase) fn with_scope<T>(&mut self, f: impl FnOnce(&mut LowerScope<'_, 'a>) -> Option<T>) -> Option<T> {
        let mut scope = self.enter_scope();
        let res = f(&mut scope);
        if res.is_some() {
            scope.mode = ScopeExitMode::KeepUsedGroups;
        }
        res
    }

    /// Run `f` inside a transactional scope that keeps pushed locals and
    /// `check_env` mutations on `Some` (for binder helpers whose bindings live
    /// in an enclosing `with_scope`) and rolls back all frame state — including
    /// `locals`, `check_env`, and `used_groups` — on `None` or unwinding.
    pub(in crate::optimize::phase) fn with_rollback_on_none<T>(
        &mut self,
        f: impl FnOnce(&mut LowerScope<'_, 'a>) -> Option<T>,
    ) -> Option<T> {
        let mut scope = self.enter_scope();
        let res = f(&mut scope);
        if res.is_some() {
            scope.mode = ScopeExitMode::CommitAll;
        }
        res
    }

    /// Roll back `used_groups` if `f` returns `None` or unwinds, without
    /// cloning `check_env` (used around speculative leaf/subexpression fallbacks).
    pub(super) fn with_used_groups_rollback<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        struct UsedGroupsGuard<'ctx, 'a> {
            ctx: &'ctx mut LowerCtx<'a>,
            saved: GroupMask,
            committed: bool,
        }
        impl Drop for UsedGroupsGuard<'_, '_> {
            fn drop(&mut self) {
                if !self.committed {
                    self.ctx.used_groups = self.saved;
                }
            }
        }
        let saved = self.used_groups;
        let mut guard = UsedGroupsGuard { ctx: self, saved, committed: false };
        let res = f(guard.ctx);
        if res.is_some() {
            guard.committed = true;
        }
        res
    }

    pub(super) fn with_temp_local<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        self.with_scope(|scope| {
            scope.push_temp();
            f(scope)
        })
    }

    pub(in crate::optimize::phase) fn with_at_local<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        self.with_scope(|scope| {
            scope.push_at();
            f(scope)
        })
    }

    pub(super) fn with_at_local_shape<T>(&mut self, at_shape: Option<Shape>, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        self.with_scope(|scope| {
            scope.push_at_with_shape(at_shape);
            f(scope)
        })
    }

    pub(in crate::optimize::phase) fn with_sym_key_local<T>(
        &mut self,
        id: LocalId,
        group_idx: usize,
        f: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        self.with_scope(|scope| {
            scope.bind_sym_key(id, group_idx);
            f(scope)
        })
    }

    pub(super) fn with_local_slot<T>(
        &mut self,
        id: LocalId,
        ak: AtomKind,
        shape: Shape,
        dom_origin: Option<(Expr, bool)>,
        f: impl FnOnce(&mut Self) -> Option<T>,
    ) -> Option<T> {
        self.with_scope(|scope| {
            scope.bind_local_raw(id, ak, shape, dom_origin);
            f(scope)
        })
    }

    pub(in crate::optimize::phase) fn lower_empty_var_expr(&mut self, e: &Expr) -> Option<String> {
        struct EmptyVarGuard<'ctx, 'a> {
            ctx: &'ctx mut LowerCtx<'a>,
            var_map: Vec<Option<usize>>,
            locals: Vec<Slot>,
            check_env: CheckEnv,
            used_groups: GroupMask,
            in_verified_quant: bool,
            active_rec: Option<DefId>,
            committed: bool,
        }
        impl Drop for EmptyVarGuard<'_, '_> {
            fn drop(&mut self) {
                self.ctx.var_map = std::mem::take(&mut self.var_map);
                self.ctx.locals = std::mem::take(&mut self.locals);
                self.ctx.check_env = std::mem::take(&mut self.check_env);
                self.ctx.in_verified_quant = self.in_verified_quant;
                self.ctx.active_rec = self.active_rec;
                if !self.committed {
                    self.ctx.used_groups = self.used_groups;
                }
            }
        }
        let len = self.var_map.len();
        let var_map = std::mem::replace(&mut self.var_map, vec![None; len]);
        let locals = std::mem::take(&mut self.locals);
        let check_env = std::mem::take(&mut self.check_env);
        let used_groups = self.used_groups;
        let in_verified_quant = std::mem::replace(&mut self.in_verified_quant, false);
        let active_rec = self.active_rec.take();
        let mut guard =
            EmptyVarGuard { ctx: self, var_map, locals, check_env, used_groups, in_verified_quant, active_rec, committed: false };
        let out = guard.ctx.lower_expr_rec(e, false, false)?;
        let out = guard.ctx.commit_bytes(out)?;
        guard.committed = true;
        Some(out)
    }

    pub(in crate::optimize::phase) fn lower_witness_bounds(
        &mut self,
        bounds: &[Bound],
        allow_prime: bool,
        skip_local: Option<LocalId>,
    ) -> Option<(Vec<String>, Vec<LocalId>)> {
        self.with_rollback_on_none(|scope| {
            let mut doms = Vec::new();
            let mut pushed = Vec::new();
            for b in bounds {
                let BoundVars::Many(ids) = &b.vars else {
                    return None;
                };
                for &id in ids {
                    if Some(id) == skip_local {
                        continue;
                    }
                    let dom = scope.lower_set_pred_rec(&b.set, allow_prime, false)?;
                    doms.push(dom);
                    scope.bind_local(id, Some(&b.set));
                    pushed.push(id);
                }
            }
            Some((doms, pushed))
        })
    }

    fn push_bound_local_inner(&mut self, id: LocalId, set_expr: Option<&Expr>) {
        let ak = set_expr.map_or(AtomKind::Unknown, |s| self.elem_atom_kind(s));
        let (shape, origin) = set_expr.map(|s| self.totality.bound_elem_info(s, false, &self.check_env)).unwrap_or((Shape::Top, None));
        self.locals.push(Slot::Local(id, ak));
        self.check_env.bind_local(id, shape, origin);
    }

    fn push_sym_key_local_inner(&mut self, id: LocalId, group_idx: usize) {
        let mask: GroupMask = 1u16 << group_idx;
        let g = &self.groups[group_idx];
        let shape = match g.kind {
            SymGroupKind::Model => {
                let mut mv_type: Option<MvType> = None;
                for k in &g.keys {
                    let t = MvType::of_name(k);
                    mv_type = Some(match mv_type {
                        None => t,
                        Some(prev) if prev == t => prev,
                        Some(_) => MvType::Unknown,
                    });
                }
                Shape::Model { groups: mask, mv_type: mv_type.unwrap_or(MvType::Untyped), unmoved: Some(Shape::empty_str_set()) }
            }
            SymGroupKind::Str => Shape::Str { groups: mask, unmoved: Some(Shape::empty_str_set()) },
            SymGroupKind::Int => Shape::IntKey { groups: mask },
        };
        self.used_groups |= mask;
        self.locals.push(Slot::Local(id, AtomKind::Unknown));
        self.check_env.bind_local(id, shape, None);
    }

    // Legacy imperative frame helpers retained exclusively for untouched sibling
    // phase modules (`choose_sym::keyed_fd`, `confluence::sym_compose`,
    // `liveness::sym`, `threshold::sym`). Prefer `with_scope` / `LowerScope`
    // in all new or refactored callers.

    pub(in crate::optimize::phase) fn check_env_snapshot(&self) -> CheckEnv {
        self.check_env.clone()
    }

    pub(in crate::optimize::phase) fn restore_check_env(&mut self, env: CheckEnv) {
        self.check_env = env;
    }

    pub(in crate::optimize::phase) fn push_local_with_shape(&mut self, id: LocalId, shape: Shape) {
        let ak = match &shape {
            Shape::Bool | Shape::Int(_) => AtomKind::Atom,
            Shape::Str { groups: 0, .. } | Shape::Model { groups: 0, .. } => AtomKind::Atom,
            _ => AtomKind::Unknown,
        };
        self.locals.push(Slot::Local(id, ak));
        self.check_env.bind_local(id, shape, None);
    }

    pub(in crate::optimize::phase) fn push_bound_local(&mut self, id: LocalId, set_expr: Option<&Expr>) {
        self.push_bound_local_inner(id, set_expr);
    }

    pub(in crate::optimize::phase) fn push_sym_key_local(&mut self, id: LocalId, group_idx: usize) {
        self.push_sym_key_local_inner(id, group_idx);
    }

    pub(in crate::optimize::phase) fn push_temp_local(&mut self) {
        self.locals.push(Slot::Temp);
    }

    pub(in crate::optimize::phase) fn pop_temp_local(&mut self) {
        self.locals.pop();
    }

    pub(in crate::optimize::phase) fn pop_bound_local(&mut self, id: LocalId) {
        self.locals.pop();
        self.check_env.unbind_local(id);
    }
}

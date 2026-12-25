//! Shared scope-aware HIR walker across `LET` declarations, calls, and
//! operator arguments (`CODE-08`, `ARCH-02`).
//!
//! Used by both `tlx-eval` (guarded action-splitting free-local capture checks)
//! and `tlx-compile` (template free-local collection, `LET`-cache keys, and
//! parameter taint/subset checks).

use tlx_sema::hir::{self, DefId, DefKind, ExprKind as H, LocalId, OpRef};
use tlx_sema::visit;

use crate::interp::Interp;

/// Caller-supplied bounds for [`check_let_scoped`] and [`check_let_scoped_slice`].
#[derive(Clone, Copy, Debug, Default)]
pub struct LetWalkLimits {
    /// Maximum nested `LET` expansion depth (incremented on entering a `LET`
    /// definition body and descending into `ExprKind::Let`'s body).
    pub max_let_depth: Option<usize>,
    /// Maximum total AST/definition recursion depth (incremented on every
    /// expression and `LET` definition step).
    pub max_expr_depth: Option<usize>,
    /// Maximum total expression/definition visits across the entire walk.
    pub max_visits: Option<usize>,
    /// Whether to fail closed when thread stack headroom is low.
    pub check_stack: bool,
}

impl LetWalkLimits {
    /// Compiler policy: bound only nested `LET` depth (`None` = unbounded).
    pub const fn let_depth(max_let_depth: Option<usize>) -> Self {
        Self { max_let_depth, max_expr_depth: None, max_visits: None, check_stack: false }
    }
}

/// Check that every free local/operator-parameter and every reachable `LET`
/// definition in `e` satisfies `check_local` / `check_def`, traversing nested
/// HIR binders with [`visit::for_each_scoped_child`] and following redirected
/// `LET` definitions through `H::Let`, `H::Apply { op: OpRef::Def, .. }`, and
/// `H::OpArg(OpRef::Def)`.
///
/// Fails closed (`false`) on `DefKind::Pending`, cyclic `LET` definitions,
/// any configured limit in `limits`, or when `allow_node` rejects a node.
pub fn check_let_scoped(
    ip: &Interp,
    e: &hir::Expr,
    limits: LetWalkLimits,
    allow_node: &mut impl FnMut(&hir::Expr) -> bool,
    check_def: &mut impl FnMut(DefId) -> bool,
    check_local: &mut impl FnMut(LocalId) -> bool,
) -> bool {
    check_let_scoped_slice(ip, std::slice::from_ref(e), limits, allow_node, check_def, check_local)
}

/// Slice counterpart of [`check_let_scoped`], sharing scoped `LET` memoization
/// and any `limits.max_visits` budget across all expressions in `exprs`.
pub fn check_let_scoped_slice(
    ip: &Interp,
    exprs: &[hir::Expr],
    limits: LetWalkLimits,
    allow_node: &mut impl FnMut(&hir::Expr) -> bool,
    check_def: &mut impl FnMut(DefId) -> bool,
    check_local: &mut impl FnMut(LocalId) -> bool,
) -> bool {
    struct Walker<'a, N, D, L> {
        ip: &'a Interp,
        limits: LetWalkLimits,
        visits_left: Option<usize>,
        allow_node: &'a mut N,
        check_def: &'a mut D,
        check_local: &'a mut L,
        seen: Vec<DefId>,
        /// Verified `LET` definitions mapped to the minimum `shadowed.len()`
        /// prefix required for the cached result to remain valid (`0` = closed
        /// with respect to outer binders).
        clean: tlx_base::hash::FxMap<DefId, usize>,
        /// Scoped undo buckets indexed by `req > 0` so exiting a binder evicts
        /// only the `clean` entries that depended on it in amortized O(1).
        clean_buckets: Vec<Vec<DefId>>,
    }

    impl<N, D, L> Walker<'_, N, D, L>
    where
        N: FnMut(&hir::Expr) -> bool,
        D: FnMut(DefId) -> bool,
        L: FnMut(LocalId) -> bool,
    {
        fn charge_visit(&mut self) -> bool {
            if let Some(rem) = &mut self.visits_left {
                if *rem == 0 {
                    return false;
                }
                *rem -= 1;
            }
            true
        }

        fn evict_clean_above(&mut self, shadowed_len: usize) {
            while self.clean_buckets.len() > shadowed_len + 1 {
                if let Some(bucket) = self.clean_buckets.pop() {
                    for rd in bucket {
                        self.clean.remove(&rd);
                    }
                }
            }
        }

        fn check_var(&mut self, l: LocalId, shadowed: &[LocalId], scope_mark: usize, req: &mut usize) -> bool {
            if let Some(pos) = shadowed.iter().rposition(|x| *x == l) {
                if pos < scope_mark {
                    *req = (*req).max(pos + 1);
                }
                return true;
            }
            (self.check_local)(l)
        }

        fn walk_def(
            &mut self,
            d: DefId,
            shadowed: &mut Vec<LocalId>,
            scope_mark: usize,
            let_depth: usize,
            expr_depth: usize,
            parent_req: &mut usize,
        ) -> bool {
            let rd = self.ip.redirect_def(d);
            if !(self.check_def)(rd) {
                return false;
            }
            if !self.ip.prog.def_is_let(rd) {
                return true;
            }
            if let Some(&cached_req) = self.clean.get(&rd) {
                *parent_req = (*parent_req).max(cached_req.min(scope_mark));
                return true;
            }
            if (self.limits.check_stack && tlx_base::stack::low())
                || self.limits.max_let_depth.is_some_and(|lim| let_depth >= lim)
                || self.limits.max_expr_depth.is_some_and(|lim| expr_depth >= lim)
                || self.seen.contains(&rd)
                || !self.charge_visit()
            {
                return false;
            }
            self.seen.push(rd);
            let def = &self.ip.prog.defs[rd.idx()];
            let mark = shadowed.len();
            shadowed.extend_from_slice(&def.params);
            let mut def_req = 0usize;
            let ok = match &def.kind {
                DefKind::Op(body) => self.walk_expr(body, shadowed, mark, let_depth + 1, expr_depth + 1, &mut def_req),
                DefKind::Fn { bounds, body } => {
                    let mut b_ok = true;
                    for b in bounds {
                        if !self.walk_expr(&b.set, shadowed, mark, let_depth + 1, expr_depth + 1, &mut def_req) {
                            b_ok = false;
                            break;
                        }
                        shadowed.extend_from_slice(b.vars.locals());
                    }
                    b_ok && self.walk_expr(body, shadowed, mark, let_depth + 1, expr_depth + 1, &mut def_req)
                }
                DefKind::Pending => false,
            };
            shadowed.truncate(mark);
            self.evict_clean_above(mark);
            self.seen.pop();
            if ok {
                debug_assert!(def_req <= mark);
                self.clean.insert(rd, def_req);
                if def_req > 0 {
                    if self.clean_buckets.len() <= def_req {
                        self.clean_buckets.resize_with(def_req + 1, Vec::new);
                    }
                    self.clean_buckets[def_req].push(rd);
                }
                *parent_req = (*parent_req).max(def_req.min(scope_mark));
            }
            ok
        }

        fn walk_expr(
            &mut self,
            e: &hir::Expr,
            shadowed: &mut Vec<LocalId>,
            scope_mark: usize,
            let_depth: usize,
            expr_depth: usize,
            req: &mut usize,
        ) -> bool {
            if (self.limits.check_stack && tlx_base::stack::low())
                || self.limits.max_let_depth.is_some_and(|lim| let_depth > lim)
                || self.limits.max_expr_depth.is_some_and(|lim| expr_depth >= lim)
                || !self.charge_visit()
                || !(self.allow_node)(e)
            {
                return false;
            }
            let ok = match &*e.kind {
                H::Local(l) | H::OpArg(OpRef::Param(l)) => self.check_var(*l, shadowed, scope_mark, req),
                H::OpArg(OpRef::Def(d)) => self.walk_def(*d, shadowed, scope_mark, let_depth, expr_depth, req),
                H::Apply { op, .. } => match op {
                    OpRef::Param(l) => self.check_var(*l, shadowed, scope_mark, req),
                    OpRef::Def(d) => self.walk_def(*d, shadowed, scope_mark, let_depth, expr_depth, req),
                    OpRef::Const(_) | OpRef::Builtin(_) => true,
                },
                H::Let { defs, .. } => defs.iter().all(|&d| self.walk_def(d, shadowed, scope_mark, let_depth, expr_depth, req)),
                _ => true,
            };
            if !ok {
                return false;
            }
            let child_let_depth = if matches!(&*e.kind, H::Let { .. }) { let_depth + 1 } else { let_depth };
            let res = visit::for_each_scoped_child(e, shadowed, &mut |c, sh| {
                self.walk_expr(c, sh, scope_mark, child_let_depth, expr_depth + 1, req)
            });
            self.evict_clean_above(shadowed.len());
            res
        }
    }

    let mut walker = Walker {
        ip,
        limits,
        visits_left: limits.max_visits,
        allow_node,
        check_def,
        check_local,
        seen: Vec::new(),
        clean: tlx_base::hash::FxMap::default(),
        clean_buckets: Vec::new(),
    };
    let mut shadowed = Vec::new();
    let mut root_req = 0usize;
    for e in exprs {
        if !walker.walk_expr(e, &mut shadowed, 0, 0, 0, &mut root_req) {
            return false;
        }
    }
    true
}

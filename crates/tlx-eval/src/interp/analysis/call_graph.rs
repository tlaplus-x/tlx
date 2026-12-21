//! Whole-program call-graph fixpoints and per-definition classification tables
//! built once during `Interp::new` (`analyze_defs`).

use std::sync::atomic::AtomicU8;
use std::sync::{Arc, OnceLock};

use tlx_sema::builtins::Builtin as B;
use tlx_sema::hir::*;
use tlx_value::Value;

use super::{any_expr, for_each_def_expr, is_action_builtin, walk_expr, ExprRef, ResolvedTarget};
use crate::interp::{local, ConstVal, Interp};

/// Mark definition `i` with `to` whenever one of its dependencies (in any of
/// the dependency lists) is marked `to`, until nothing changes.
fn propagate(flags: &mut [bool], deps: &[&[Vec<DefId>]], to: bool) {
    loop {
        let mut changed = false;
        for i in 0..flags.len() {
            if flags[i] != to && deps.iter().any(|ds| ds[i].iter().any(|d| flags[d.idx()] == to)) {
                flags[i] = to;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

/// The definitions that lie on a cycle of the static call graph `deps` --
/// i.e. that can call themselves (a recursive operator, or a mutually
/// recursive group). Only these can recurse forever, so only they need the
/// interpreter's recursion-depth guard. Higher-order cycles (through an
/// operator argument or LAMBDA) are not visible here and are covered by the
/// guard on operator-argument application; self-referential function
/// definitions are covered where they are applied.
fn recursive_defs(deps: &[Vec<DefId>]) -> Vec<bool> {
    let n = deps.len();
    let adj: Vec<Vec<usize>> = deps.iter().map(|ds| ds.iter().map(|d| d.idx()).filter(|&j| j < n).collect()).collect();
    let mut radj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, ds) in adj.iter().enumerate() {
        for &j in ds {
            radj[j].push(i);
        }
    }
    // Kosaraju: finishing order, then components of the reverse graph.
    let mut seen = vec![false; n];
    let mut order = Vec::with_capacity(n);
    for s in 0..n {
        if seen[s] {
            continue;
        }
        seen[s] = true;
        let mut stack = vec![(s, 0usize)];
        while let Some((v, k)) = stack.pop() {
            if k < adj[v].len() {
                stack.push((v, k + 1));
                let w = adj[v][k];
                if !seen[w] {
                    seen[w] = true;
                    stack.push((w, 0));
                }
            } else {
                order.push(v);
            }
        }
    }
    let mut comp = vec![usize::MAX; n];
    let mut sizes: Vec<usize> = Vec::new();
    for &s in order.iter().rev() {
        if comp[s] != usize::MAX {
            continue;
        }
        let cid = sizes.len();
        comp[s] = cid;
        let mut size = 0;
        let mut stack = vec![s];
        while let Some(v) = stack.pop() {
            size += 1;
            for &w in &radj[v] {
                if comp[w] == usize::MAX {
                    comp[w] = cid;
                    stack.push(w);
                }
            }
        }
        sizes.push(size);
    }
    (0..n).map(|i| sizes[comp[i]] > 1 || adj[i].contains(&i)).collect()
}

impl Interp {
    /// Fill the per-definition classification tables.
    pub(in crate::interp) fn analyze_defs(&mut self) {
        self.inputs_immutable = !self.program_mutates_inputs();
        let n = self.prog.defs.len();
        let override_deps = self.builtin_override_deps();
        let (is_const, const_deps) = self.constness(false, &override_deps);
        let (act, act_deps) = self.action_levels(true, &override_deps);
        // TLC evaluates the 0-ary constant-level module definitions once, at
        // startup (SpecProcessor.processConstantDefns), even when they make
        // random choices (e.g. a random graph), print or read files.
        let (const_level, _) = self.constness(true, &override_deps);
        self.def_const =
            (0..n).map(|i| const_level[i] && self.prog.defs[i].params.is_empty() && !self.prog.def_is_let(DefId(i as u32))).collect();
        let eff = self.effects(&const_deps, &act_deps, &override_deps, true);
        // Closed module-level definitions without operator parameters: ignore
        // `OpRef::Param` so calling a higher-order helper (`MapSeq`, `FoldFunction`)
        // with a pure lambda/op does not mark the caller action-level or effectful.
        let (act_ho, act_deps_ho) = self.action_levels(false, &override_deps);
        let eff_ho = self.effects(&const_deps, &act_deps_ho, &override_deps, false);
        self.def_effectful_strict = self.strict_effects(&const_deps, &act_deps, &override_deps, true);
        let eff_strict_ho = self.strict_effects(&const_deps, &act_deps_ho, &override_deps, false);
        self.def_memo = (0..n)
            .map(|i| {
                let d = DefId(i as u32);
                let def = &self.prog.defs[i];
                is_const[i]
                    && !act_ho[i]
                    && !eff_strict_ho[i]
                    && !def.params.is_empty()
                    && def.params.iter().all(|p| self.prog.locals[p.idx()].arity == 0)
                    && matches!(def.kind, DefKind::Op(_))
                    && def.builtin.is_none()
                    && !self.prog.def_is_let(d)
                    && !self.def_value.contains_key(&d)
                    && !self.def_redirect.contains_key(&d)
            })
            .collect();
        self.uses_trace =
            self.any_prog_expr(false, |e| any_expr(e, &mut |node| matches!(self.expr_ref(node), Some(ExprRef::Builtin(B::Trace)))));
        self.def_pure = is_const;
        self.def_effectful = eff_ho.clone();
        self.program_has_effects = self.compute_program_has_effects();
        self.const_cache = (0..n).map(|_| OnceLock::new()).collect();
        self.const_lazy_cache = (0..n).map(|_| OnceLock::new()).collect();
        self.def_state_cacheable = (0..n)
            .map(|i| {
                let d = DefId(i as u32);
                let def = &self.prog.defs[i];
                !eff_ho[i]
                    && !act_ho[i]
                    && !self.def_const[i]
                    && def.params.is_empty()
                    && def.builtin.is_none()
                    && !self.prog.def_is_let(d)
                    && !self.def_value.contains_key(&d)
                    && !self.def_redirect.contains_key(&d)
                    && matches!(def.kind, DefKind::Op(_))
            })
            .collect();
        // Compute call-graph cycles before `def_recursive_fn` and
        // `let_cacheable` so self-reference through local `Let.defs`,
        // `ConstVal`, `def_redirect`, or mutual recursion is never missed.
        let call_deps = self.build_call_deps();
        self.def_recursive = recursive_defs(&call_deps);
        self.def_recursive_fn = (0..n).map(|i| matches!(self.prog.defs[i].kind, DefKind::Fn { .. }) && self.def_recursive[i]).collect();
        // LET definitions whose value can be kept for one evaluation of the
        // LET (TLC's LazyValue caching): 0-ary, deterministic, no next-state
        // access. Recursive function definitions are included so their body's
        // recursive applications share one memoized `RecursiveFcn`.
        self.let_cacheable = (0..n)
            .map(|i| {
                let def = &self.prog.defs[i];
                !eff[i]
                    && !act[i]
                    && def.params.is_empty()
                    && self.prog.def_is_let(DefId(i as u32))
                    && (matches!(def.kind, DefKind::Op(_)) || self.def_recursive_fn[i])
            })
            .collect();
        self.def_by_name = act;
        self.def_defer_errors = (0..n).map(|i| !self.prog.is_strict_call_def(DefId(i as u32))).collect();
        self.file_lazy_args = (0..self.prog.files.len()).map(|f| self.lazy_args_in(tlx_front::ast::FileId(f as u32), None)).collect();
        self.lambda_action = (0..self.prog.arena_len()).map(|_| AtomicU8::new(0)).collect();
        self.def_cheap_actual = self.compute_def_cheap_actual(&const_deps, &override_deps);
        self.def_ho_recursive = (0..n)
            .map(|i| {
                let d = DefId(i as u32);
                self.def_recursive[i]
                    && self.def_defer_errors[i]
                    && (self.prog.defs[i].params.iter().any(|p| self.prog.locals[p.idx()].arity > 0)
                        || (self.prog.def_is_let(d) && self.def_uses_enclosing_op_param(d)))
            })
            .collect();
        self.def_read_vars = self.compute_def_read_vars();
        self.closed_bounds = self.find_closed_bounds();
    }

    /// Build the static call-dependency adjacency list over all definitions
    /// (including `ExprKind::Let { defs, .. }`, `ConstVal`, `def_redirect`, and
    /// `builtin_override` edges).
    fn build_call_deps(&self) -> Vec<Vec<DefId>> {
        let n = self.prog.defs.len();
        (0..n)
            .map(|i| {
                let d = DefId(i as u32);
                if self.def_value.contains_key(&d) {
                    return Vec::new();
                }
                if let Some(&t) = self.def_redirect.get(&d) {
                    return vec![t];
                }
                let mut ds = Vec::new();
                let def = &self.prog.defs[i];
                if let Some(b) = def.builtin {
                    if let Some(ov) = self.builtin_override(b) {
                        if ov != d {
                            ds.push(ov);
                        }
                    }
                }
                for_each_def_expr(&def.kind, |e| self.collect_def_refs(e, &mut ds));
                ds
            })
            .collect()
    }

    /// Collect the definitions `e` statically references (calls, operator
    /// arguments, constant bindings, builtin overrides, and `LET` local defs).
    fn collect_def_refs(&self, e: &Expr, deps: &mut Vec<DefId>) {
        walk_expr(e, &mut |node| match &*node.kind {
            ExprKind::Let { defs, .. } => deps.extend(defs.iter().copied()),
            _ => match self.expr_ref(node) {
                Some(ExprRef::Def(d)) => deps.push(d),
                Some(ExprRef::Builtin(b)) => {
                    if let Some(ov) = self.builtin_override(b) {
                        deps.push(ov);
                    }
                }
                _ => {}
            },
        });
    }

    /// Whether any definition or constant of the program can write a file or
    /// run an external command (`Builtin::mutates_inputs`): a read-only
    /// external input (`Builtin::is_read_only_input`) is then not fixed for
    /// the run.
    fn program_mutates_inputs(&self) -> bool {
        let target_mutates = |t: ResolvedTarget<'_>| matches!(t, ResolvedTarget::Builtin(b) if b.mutates_inputs());
        let bound = |c: &ConstVal| match c {
            ConstVal::Op(OpRef::Builtin(b)) => target_mutates(self.resolve_builtin_target(*b)),
            ConstVal::Op(OpRef::Def(d)) | ConstVal::Def(d) => target_mutates(self.resolve_def_target(*d)),
            _ => false,
        };
        self.consts.iter().flatten().any(bound)
            || self.any_prog_expr(true, |e| {
                any_expr(e, &mut |node| match self.expr_ref(node) {
                    Some(ExprRef::Builtin(b)) => target_mutates(self.resolve_builtin_target(b)),
                    Some(ExprRef::Def(d)) => target_mutates(self.resolve_def_target(d)),
                    _ => false,
                })
            })
    }

    /// Whether any resolved definition, `ASSUME`, constant binding, or cfg
    /// override in the program references an effectful/volatile builtin
    /// (`Interp::is_effectful_builtin`) or an unresolved non-builtin
    /// `DefKind::Pending`.
    fn compute_program_has_effects(&self) -> bool {
        let bound = |c: &ConstVal| match c {
            ConstVal::Op(OpRef::Builtin(b)) => self.target_is_effectful_or_pending(self.resolve_builtin_target(*b)),
            ConstVal::Op(OpRef::Def(d)) | ConstVal::Def(d) => self.target_is_effectful_or_pending(self.resolve_def_target(*d)),
            ConstVal::Op(OpRef::Const(_)) => false,
            ConstVal::Op(OpRef::Param(_)) => true,
            ConstVal::Value(v) => v.has_lazy_callable(),
            ConstVal::Table(rows) => rows.iter().any(|(ks, v)| v.has_lazy_callable() || ks.iter().any(Value::has_lazy_callable)),
        };
        self.consts.iter().flatten().any(bound)
            || self.def_value.values().any(Value::has_lazy_callable)
            || self.def_redirect.values().any(|&t| self.target_is_effectful_or_pending(self.resolve_def_target(t)))
            || self.any_prog_expr(true, |e| {
                any_expr(e, &mut |node| match self.expr_ref(node) {
                    Some(ExprRef::Builtin(b)) => self.target_is_effectful_or_pending(self.resolve_builtin_target(b)),
                    Some(ExprRef::Def(d)) => self.target_is_effectful_or_pending(self.resolve_def_target(d)),
                    _ => false,
                })
            })
    }

    fn target_is_effectful_or_pending(&self, t: ResolvedTarget<'_>) -> bool {
        match t {
            ResolvedTarget::Value(v) => v.has_lazy_callable(),
            ResolvedTarget::Builtin(b) => self.is_effectful_builtin(b),
            ResolvedTarget::Def(d) => matches!(self.prog.defs[d.idx()].kind, DefKind::Pending),
        }
    }

    /// The domains of bound variables of quantifiers (also `\E` in actions)
    /// and set maps `{e : x \in S}` in the program that are closed constant
    /// expressions, numbered (see `closed_bounds`).
    fn find_closed_bounds(&self) -> local::AddrMap<u32> {
        let mut out = local::AddrMap::default();
        self.for_each_prog_expr(true, |root| {
            walk_expr(root, &mut |node| match &*node.kind {
                ExprKind::Quant { bounds, .. } | ExprKind::SetMap { bounds, .. } => {
                    for b in bounds {
                        let key = Arc::as_ptr(&b.set.kind) as usize;
                        if !out.contains_key(&key) && self.is_closed_constant(&b.set) {
                            let n = out.len() as u32;
                            out.insert(key, n);
                        }
                    }
                }
                _ => {}
            });
        });
        out
    }

    /// Configuration builtin-override dependencies (`builtin_override`) per
    /// definition: collects override edges from `def.builtin` (when overridden
    /// to another definition) and from every builtin reference in the
    /// definition's body and bounds.
    fn builtin_override_deps(&self) -> Vec<Vec<DefId>> {
        let n = self.prog.defs.len();
        let mut deps: Vec<Vec<DefId>> = vec![Vec::new(); n];
        if self.builtin_override.is_empty() {
            return deps;
        }
        for (i, ov_deps) in deps.iter_mut().enumerate() {
            let d = DefId(i as u32);
            if self.def_value.contains_key(&d) || self.def_redirect.contains_key(&d) {
                continue;
            }
            let def = &self.prog.defs[i];
            if let Some(b) = def.builtin {
                if let Some(ov) = self.builtin_override(b) {
                    if ov != d {
                        ov_deps.push(ov);
                    }
                }
            }
            for_each_def_expr(&def.kind, |e| {
                walk_expr(e, &mut |node| {
                    if let Some(ExprRef::Builtin(op)) = self.expr_ref(node) {
                        if let Some(ov) = self.builtin_override(op) {
                            ov_deps.push(ov);
                        }
                    }
                });
            });
        }
        deps
    }

    /// Constant-level definitions (any arity): the body is locally constant
    /// and so is every definition it uses (`startup`: see `scan_const`).
    /// Also returns, per definition, the definitions it uses.
    fn constness(&self, startup: bool, override_deps: &[Vec<DefId>]) -> (Vec<bool>, Vec<Vec<DefId>>) {
        let n = self.prog.defs.len();
        let mut is_const = vec![true; n];
        let mut deps: Vec<Vec<DefId>> = vec![Vec::new(); n];
        for i in 0..n {
            let d = DefId(i as u32);
            if self.def_value.contains_key(&d) {
                continue;
            }
            if let Some(&t) = self.def_redirect.get(&d) {
                deps[i].push(t);
                continue;
            }
            if let Some(b) = self.prog.defs[i].builtin {
                if !matches!(self.builtin_override(b), Some(ov) if ov != d) {
                    is_const[i] = self.builtin_is_const(b, startup);
                }
                continue;
            }
            let ds = &mut deps[i];
            let mut ok = true;
            for_each_def_expr(&self.prog.defs[i].kind, |e| ok &= self.scan_const(e, ds, startup));
            is_const[i] = ok;
        }
        propagate(&mut is_const, &[&deps, override_deps], false);
        (is_const, deps)
    }

    /// Whether `e` is locally constant-level; collects the definitions it uses
    /// (configuration builtin-override edges are supplied separately by
    /// `builtin_override_deps`).
    fn scan_const(&self, e: &Expr, deps: &mut Vec<DefId>, startup: bool) -> bool {
        let mut ok = true;
        walk_expr(e, &mut |node| {
            let here = match &*node.kind {
                ExprKind::Var(_)
                | ExprKind::InstVar { .. }
                | ExprKind::BoxAction { .. }
                | ExprKind::AngleAction { .. }
                | ExprKind::Fairness { .. }
                | ExprKind::TemporalQuant { .. } => false,
                ExprKind::Let { defs, .. } => {
                    deps.extend(defs.iter().copied());
                    true
                }
                _ => match self.expr_ref(node) {
                    Some(ExprRef::Builtin(op)) => self.builtin_override(op).is_some() || self.builtin_is_const(op, startup),
                    Some(ExprRef::Def(d)) => {
                        deps.push(d);
                        true
                    }
                    Some(ExprRef::Param | ExprRef::ConstValue(_) | ExprRef::OpaqueConst(_)) | None => true,
                },
            };
            ok &= here;
        });
        ok
    }

    /// Action-level definitions (can observe the next state). Also returns
    /// the dependency lists. `params`: an application or operator-argument
    /// reference of an operator parameter counts as action-level.
    fn action_levels(&self, params: bool, override_deps: &[Vec<DefId>]) -> (Vec<bool>, Vec<Vec<DefId>>) {
        let n = self.prog.defs.len();
        let mut act = vec![false; n];
        let mut deps: Vec<Vec<DefId>> = vec![Vec::new(); n];
        for i in 0..n {
            let d = DefId(i as u32);
            if self.def_value.contains_key(&d) {
                continue;
            }
            let ds = &mut deps[i];
            if let Some(&t) = self.def_redirect.get(&d) {
                ds.push(t);
                continue;
            }
            let mut found = false;
            for_each_def_expr(&self.prog.defs[i].kind, |e| found |= self.scan_action_in(e, ds, params));
            act[i] = found;
        }
        propagate(&mut act, &[&deps, override_deps], true);
        (act, deps)
    }

    /// Whether `e` itself can observe the next state; collects called
    /// definitions. `params`: an operator parameter counts (its argument may
    /// be action-level).
    pub(super) fn scan_action_in(&self, e: &Expr, deps: &mut Vec<DefId>, params: bool) -> bool {
        let mut found = false;
        walk_expr(e, &mut |node| {
            let here = match &*node.kind {
                ExprKind::BoxAction { .. } | ExprKind::AngleAction { .. } => true,
                ExprKind::Let { defs, .. } => {
                    deps.extend(defs.iter().copied());
                    false
                }
                _ => match self.expr_ref(node) {
                    Some(ExprRef::Builtin(b)) => match self.builtin_override(b) {
                        Some(ov) => {
                            deps.push(ov);
                            false
                        }
                        None => is_action_builtin(b),
                    },
                    Some(ExprRef::Def(d)) => {
                        deps.push(d);
                        false
                    }
                    Some(ExprRef::Param) => params,
                    Some(ExprRef::ConstValue(_) | ExprRef::OpaqueConst(_)) | None => false,
                },
            };
            found |= here;
        });
        found
    }

    /// Nondeterministic / effectful definitions (TLCGet, RandomElement, ...),
    /// propagated along dependency relations (excluding `def_const` edges,
    /// whose effects run once at startup). `params`: an operator parameter
    /// counts as effectful.
    fn effects(&self, const_deps: &[Vec<DefId>], act_deps: &[Vec<DefId>], override_deps: &[Vec<DefId>], params: bool) -> Vec<bool> {
        let mut eff: Vec<bool> = (0..self.prog.defs.len())
            .map(|i| {
                let d = DefId(i as u32);
                if self.def_value.contains_key(&d) || self.def_redirect.contains_key(&d) {
                    return false;
                }
                let def = &self.prog.defs[i];
                let local = match &def.kind {
                    DefKind::Pending => true,
                    _ => {
                        let mut found = false;
                        for_each_def_expr(&def.kind, |e| {
                            if !found {
                                found = self.scan_effects(e, params);
                            }
                        });
                        found
                    }
                };
                let builtin_eff =
                    def.builtin.is_some_and(|b| !matches!(self.builtin_override(b), Some(ov) if ov != d) && self.is_effectful_builtin(b));
                local || builtin_eff
            })
            .collect();
        // A definition evaluated once at startup (`def_const`) has its
        // effects then: those that use it only read its value.
        let once = |deps: &[Vec<DefId>]| -> Vec<Vec<DefId>> {
            deps.iter().map(|ds| ds.iter().copied().filter(|d| !self.def_const[d.idx()]).collect()).collect()
        };
        propagate(&mut eff, &[&once(const_deps), &once(act_deps), &once(override_deps)], true);
        eff
    }

    /// Whether `e` (not counting called user definitions) directly or
    /// indirectly references an un-overridden effectful builtin, or (`params`)
    /// an operator parameter.
    fn scan_effects(&self, e: &Expr, params: bool) -> bool {
        any_expr(e, &mut |node| match self.expr_ref(node) {
            Some(ExprRef::Builtin(op)) => self.builtin_override(op).is_none() && self.is_effectful_builtin(op),
            Some(ExprRef::Param) => params,
            _ => false,
        })
    }

    /// Strict effect classification: unlike `effects`, does not exclude
    /// `def_const` dependencies (a cached constant may hold a `LazyFcn` or
    /// `FilterSet` whose body contains a volatile builtin), follows cfg builtin
    /// overrides (`override_deps`), and fails closed on lazy-callable constant
    /// values (`Value::has_lazy_callable`).
    fn strict_effects(&self, const_deps: &[Vec<DefId>], act_deps: &[Vec<DefId>], override_deps: &[Vec<DefId>], params: bool) -> Vec<bool> {
        let n = self.prog.defs.len();
        let mut eff: Vec<bool> = Vec::with_capacity(n);
        for i in 0..n {
            let d = DefId(i as u32);
            if let Some(v) = self.def_value.get(&d) {
                eff.push(v.has_lazy_callable());
                continue;
            }
            if self.def_redirect.contains_key(&d) {
                eff.push(false);
                continue;
            }
            let def = &self.prog.defs[i];
            let local = match &def.kind {
                DefKind::Pending => true,
                _ => {
                    let mut found = false;
                    for_each_def_expr(&def.kind, |e| {
                        if !found {
                            found = self.scan_strict_effects(e, params);
                        }
                    });
                    found
                }
            };
            let builtin_eff =
                def.builtin.is_some_and(|b| !matches!(self.builtin_override(b), Some(ov) if ov != d) && self.is_effectful_builtin(b));
            eff.push(local || builtin_eff);
        }
        propagate(&mut eff, &[const_deps, act_deps, override_deps], true);
        eff
    }

    fn scan_strict_effects(&self, e: &Expr, params: bool) -> bool {
        any_expr(e, &mut |node| match self.expr_ref(node) {
            Some(ExprRef::Builtin(op)) => self.builtin_override(op).is_none() && self.is_effectful_builtin(op),
            Some(ExprRef::Param) => params,
            Some(ExprRef::ConstValue(v)) => v.has_lazy_callable(),
            Some(ExprRef::OpaqueConst(Some(ConstVal::Op(OpRef::Param(_) | OpRef::Const(_)) | ConstVal::Table(_)))) => true,
            _ => false,
        })
    }

    /// Compute the sorted, deduplicated set of state variables transitively
    /// read by each strictly effect-free, non-recursive `def_state_cacheable`
    /// definition (`None` if ineligible or variable reads are not statically
    /// closed over `VarId`).
    fn compute_def_read_vars(&self) -> Vec<Option<Box<[VarId]>>> {
        let n = self.prog.defs.len();
        let mut vars: Vec<Vec<VarId>> = vec![Vec::new(); n];
        let mut deps: Vec<Vec<DefId>> = vec![Vec::new(); n];
        let mut closed_ok = vec![true; n];
        for i in 0..n {
            let d = DefId(i as u32);
            if self.def_value.contains_key(&d) {
                continue;
            }
            if let Some(&t) = self.def_redirect.get(&d) {
                deps[i].push(t);
                continue;
            }
            if let Some(b) = self.prog.defs[i].builtin {
                if let Some(ov) = self.builtin_override(b) {
                    if ov != d {
                        deps[i].push(ov);
                    }
                } else if !self.constant_level_builtin(b) {
                    closed_ok[i] = false;
                }
                continue;
            }
            closed_ok[i] = match &self.prog.defs[i].kind {
                DefKind::Pending => false,
                kind => {
                    let mut ok = true;
                    for_each_def_expr(kind, |e| ok &= self.scan_read_vars(e, &mut vars[i], &mut deps[i]));
                    ok
                }
            };
            vars[i].sort_unstable();
            vars[i].dedup();
        }
        propagate(&mut closed_ok, &[&deps], false);
        loop {
            let mut changed = false;
            for i in 0..n {
                if !closed_ok[i] || self.def_effectful_strict[i] {
                    continue;
                }
                let mut cur = std::mem::take(&mut vars[i]);
                let before = cur.len();
                for &dep in &deps[i] {
                    cur.extend_from_slice(&vars[dep.idx()]);
                }
                if cur.len() > before {
                    cur.sort_unstable();
                    cur.dedup();
                    if cur.len() > before {
                        changed = true;
                    }
                }
                vars[i] = cur;
            }
            if !changed {
                break;
            }
        }
        (0..n)
            .map(|i| {
                if self.def_state_cacheable[i]
                    && !self.def_effectful_strict[i]
                    && !self.def_recursive[i]
                    && closed_ok[i]
                    && !vars[i].is_empty()
                {
                    Some(vars[i].clone().into_boxed_slice())
                } else {
                    None
                }
            })
            .collect()
    }

    fn scan_read_vars(&self, e: &Expr, vars: &mut Vec<VarId>, deps: &mut Vec<DefId>) -> bool {
        let mut ok = true;
        walk_expr(e, &mut |node| {
            let resolve_target = |t: ResolvedTarget<'_>, deps: &mut Vec<DefId>| match t {
                ResolvedTarget::Value(_) => true,
                ResolvedTarget::Builtin(b) => self.constant_level_builtin(b),
                ResolvedTarget::Def(d) => {
                    deps.push(d);
                    true
                }
            };
            let here = match &*node.kind {
                ExprKind::Var(v) => {
                    vars.push(*v);
                    true
                }
                ExprKind::InstVar { .. }
                | ExprKind::BoxAction { .. }
                | ExprKind::AngleAction { .. }
                | ExprKind::Fairness { .. }
                | ExprKind::TemporalQuant { .. } => false,
                ExprKind::Let { defs, .. } => {
                    deps.extend(defs.iter().copied());
                    true
                }
                _ => match self.expr_ref(node) {
                    Some(ExprRef::Param | ExprRef::OpaqueConst(_)) => false,
                    Some(ExprRef::ConstValue(_)) => true,
                    Some(ExprRef::Builtin(op)) => resolve_target(self.resolve_builtin_target(op), deps),
                    Some(ExprRef::Def(d)) => resolve_target(self.resolve_def_target(d), deps),
                    None => true,
                },
            };
            ok &= here;
        });
        ok
    }

    /// Definitions that are guaranteed terminating and cheap to evaluate
    /// eagerly as actual arguments of `def_by_name` `def_memo` calls: acyclic,
    /// non-recursive `DefKind::Op`s without quantifiers, `CHOOSE`, filters,
    /// function constructions, combinatorial builtins, or higher-order
    /// parameter calls, propagated along `const_deps` and `override_deps`.
    fn compute_def_cheap_actual(&self, const_deps: &[Vec<DefId>], override_deps: &[Vec<DefId>]) -> Vec<bool> {
        let n = self.prog.defs.len();
        let mut cheap = Vec::with_capacity(n);
        for i in 0..n {
            let d = DefId(i as u32);
            if let Some(v) = self.def_value.get(&d) {
                cheap.push(crate::memo::is_cheap_value(v));
                continue;
            }
            if self.def_redirect.contains_key(&d) {
                cheap.push(true);
                continue;
            }
            let def = &self.prog.defs[i];
            if let Some(b) = def.builtin {
                let ok = matches!(self.builtin_override(b), Some(ov) if ov != d)
                    || (def.params.iter().all(|p| self.prog.locals[p.idx()].arity == 0) && crate::memo::builtin_is_cheap_actual(b));
                cheap.push(ok);
                continue;
            }
            let local = !self.def_recursive[i]
                && !self.def_recursive_fn[i]
                && match &def.kind {
                    DefKind::Op(e) => self.scan_local_cheap_actual(e, true),
                    DefKind::Fn { .. } | DefKind::Pending => false,
                };
            cheap.push(local);
        }
        propagate(&mut cheap, &[const_deps, override_deps], false);
        cheap
    }

    fn scan_local_cheap_actual(&self, e: &Expr, allow_domain_map: bool) -> bool {
        if let Some((target, body)) = self.domain_set_map(e) {
            return allow_domain_map && self.scan_local_cheap_actual(target, false) && self.scan_local_cheap_actual(body, false);
        }
        let here = match self.expr_ref(e) {
            Some(ExprRef::Builtin(op)) => self.builtin_override(op).is_some() || crate::memo::builtin_is_cheap_actual(op),
            Some(ExprRef::Param) => false,
            Some(ExprRef::ConstValue(v)) => crate::memo::expr_kind_is_cheap_actual(&e.kind) && crate::memo::is_cheap_value(v),
            Some(ExprRef::OpaqueConst(Some(ConstVal::Op(OpRef::Param(_) | OpRef::Const(_)) | ConstVal::Table(_)))) => false,
            _ => crate::memo::expr_kind_is_cheap_actual(&e.kind),
        };
        if !here {
            return false;
        }
        let mut ok = true;
        tlx_sema::visit::children(e, &mut |c| {
            if ok {
                ok = self.scan_local_cheap_actual(c, allow_domain_map);
            }
        });
        ok
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn defs(deps: &[&[usize]]) -> Vec<bool> {
        let d: Vec<Vec<DefId>> = deps.iter().map(|ds| ds.iter().map(|&i| DefId(i as u32)).collect()).collect();
        recursive_defs(&d)
    }

    #[test]
    fn recursive_defs_on_cycles() {
        assert_eq!(defs(&[&[], &[], &[]]), [false, false, false]);
        assert_eq!(defs(&[&[0]]), [true]); // self-recursive operator
        assert_eq!(defs(&[&[1], &[0]]), [true, true]); // mutually recursive
        assert_eq!(defs(&[&[1], &[]]), [false, false]); // acyclic call
        assert_eq!(defs(&[&[1], &[2], &[1]]), [false, true, true]); // chain into a cycle
        assert_eq!(defs(&[&[9]]), [false]); // out-of-range edge is ignored
    }

    #[test]
    fn strict_effects_fails_closed_on_lazy_values_and_const_op_variants() {
        let dir = tlx_testkit::TempDir::new("strict_eff_closed");
        let body = r#"EXTENDS Integers
CONSTANTS LazyVal, BuiltinOp(_), IndirOp(_), OtherOp(_)
ApplyHO(op(_), x) == op(x)
DefVal == 0
UseConstVal(k) == LazyVal[k]
UseDefVal(k) == DefVal[k]
UseBuiltinOp(S) == ApplyHO(BuiltinOp, S)
UseIndirOp(k) == ApplyHO(IndirOp, k)
SeedLazy == [i \in Nat |-> i]
"#;
        let path = dir.write("StrictEff.tla", &tlx_testkit::module("StrictEff", body));
        let seed_prog = tlx_sema::Program::load(&path, &[]).expect("load seed");
        let seed_ip = Interp::new(seed_prog, Default::default()).expect("seed interp");
        let def_of = |ip: &Interp, name: &str| match ip.prog.lookup_resolved_root(name) {
            Some(RootSymbol::Def(d)) => d,
            _ => panic!("missing def {name}"),
        };
        let const_of = |ip: &Interp, name: &str| match ip.prog.lookup_resolved_root(name) {
            Some(RootSymbol::Const(c)) => c,
            _ => panic!("missing const {name}"),
        };
        let seed_call = Expr::new(ExprKind::Apply { op: OpRef::Def(def_of(&seed_ip, "SeedLazy")), args: vec![] }, Default::default());
        let lazy_fcn = seed_ip.eval(&seed_call, &crate::env::Env::default(), &crate::eval::Ctx::NONE).expect("lazy fcn");
        assert!(lazy_fcn.has_lazy_callable());

        let prog = tlx_sema::Program::load(&path, &[]).expect("load");
        let mut ip = Interp::new(prog, Default::default()).expect("interp");

        let c_lazy = const_of(&ip, "LazyVal");
        let c_builtin = const_of(&ip, "BuiltinOp");
        let c_indir = const_of(&ip, "IndirOp");
        let c_other = const_of(&ip, "OtherOp");
        let d_def_val = def_of(&ip, "DefVal");

        let ip_mut = Arc::get_mut(&mut ip).expect("unique");
        ip_mut.consts[c_lazy.idx()] = Some(ConstVal::Value(lazy_fcn.clone()));
        ip_mut.consts[c_builtin.idx()] = Some(ConstVal::Op(OpRef::Builtin(B::RandomElement)));
        ip_mut.consts[c_indir.idx()] = Some(ConstVal::Op(OpRef::Const(c_other)));
        let mut def_vals = std::collections::HashMap::new();
        def_vals.insert(d_def_val, lazy_fcn);
        ip_mut.def_value = crate::interp::DefTable::new(ip_mut.prog.defs.len(), def_vals);
        ip_mut.analyze_defs();

        for name in ["UseConstVal", "UseDefVal", "UseBuiltinOp", "UseIndirOp"] {
            let d = def_of(&ip, name);
            assert!(!ip.is_memo_def(d), "{name} must fail closed and stay excluded from def_memo");
            assert!(ip.def_effectful_strict[d.idx()], "{name} must be strictly effectful");
        }
        // `UseBuiltinOp` passes a volatile builtin through `ConstVal::Op(Builtin)`
        // as an `OpArg`: `scan_effects` must classify it as effectful too.
        assert!(ip.def_effectful(def_of(&ip, "UseBuiltinOp")));
    }

    #[test]
    fn scan_effects_catches_indirect_builtins_and_op_arg_params() {
        let dir = tlx_testkit::TempDir::new("scan_eff_indirect");
        let body = r#"EXTENDS Integers, Sequences, TLC
CONSTANTS RandOp(_)
VARIABLE x
PassRand == SelectSeq(<<1, 2>>, LAMBDA a : a = RandOp({1, 2}))
PassParam(Op(_)) == SelectSeq(<<1, 2>>, Op)
"#;
        let path = dir.write("ScanEff.tla", &tlx_testkit::module("ScanEff", body));
        let prog = tlx_sema::Program::load(&path, &[]).expect("load");
        let mut ip = Interp::new(prog, Default::default()).expect("interp");
        let c_rand = match ip.prog.lookup_resolved_root("RandOp") {
            Some(RootSymbol::Const(c)) => c,
            _ => panic!("missing RandOp"),
        };
        let ip_mut = Arc::get_mut(&mut ip).expect("unique");
        ip_mut.consts[c_rand.idx()] = Some(ConstVal::Op(OpRef::Builtin(B::RandomElement)));
        ip_mut.analyze_defs();

        let pass_rand = ip.root_def("PassRand").expect("PassRand");
        assert!(ip.def_effectful(pass_rand), "ConstVal::Op(Builtin(RandomElement)) must mark def effectful");

        let pass_param = ip.root_def("PassParam").expect("PassParam");
        let DefKind::Op(param_body) = &ip.prog.defs[pass_param.idx()].kind else { panic!("expected Op") };
        assert!(ip.scan_effects(param_body, true), "OpArg(OpRef::Param) must count when params=true");
        assert!(!ip.scan_effects(param_body, false), "OpArg(OpRef::Param) must not count when params=false");
    }
}

//! Configuration constant-binding collection, substitution-chain acyclicity
//! checking, and transitive definition purity validation for `sym_totality`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config, ConstBinding};

use crate::{builtins::Builtin as B, hir::*, Program};

pub(super) const MAX_SUBST_DEPTH: usize = 32;
const MAX_SUBST_WORK: usize = 100_000;

/// Constant binding values (supports literal `CfgValue`, pure builtin targets
/// such as `C <- Nat`, and non-builtin `C <- Def` substitutions).
#[derive(Clone)]
pub(crate) enum ConstInfo<'a> {
    Value(&'a CfgValue),
    Builtin(B),
    Subst(DefId),
}

pub(super) fn collect_raw_const_info<'a>(program: &Program, cfg: &'a Config) -> BTreeMap<ConstId, ConstInfo<'a>> {
    use super::super::ConstSubstTarget;
    use tlx_front::cfg::EffectiveConst;
    let mut out = BTreeMap::new();
    for (i, c) in program.consts.iter().enumerate() {
        if c.arity != 0 {
            continue;
        }
        let id = ConstId(i as u32);
        match cfg.effective_constant(&c.name) {
            Some(EffectiveConst::Value(value)) => {
                out.insert(id, ConstInfo::Value(value));
            }
            Some(EffectiveConst::Subst(target)) => match super::super::resolve_const_subst_name(program, target) {
                Some(ConstSubstTarget::PureBuiltin(op, _)) => {
                    out.insert(id, ConstInfo::Builtin(op));
                }
                Some(ConstSubstTarget::Def(def_id)) => {
                    out.insert(id, ConstInfo::Subst(def_id));
                }
                Some(ConstSubstTarget::Const(_)) | None => {}
            },
            None => {}
        }
    }
    out
}

pub(crate) fn collect_const_info<'a>(program: &Program, cfg: &'a Config) -> BTreeMap<ConstId, ConstInfo<'a>> {
    let mut out = collect_raw_const_info(program, cfg);
    // Drop cyclic or overly deep `ConstInfo::Subst` chains so downstream
    // checkers (`infer_expr`, `check_expr`, `const_exact_i32`, `is_exact_static_set`)
    // never diverge on cyclic constant substitutions.
    let mut checker = SubstAcyclicity::new(program, &out);
    let cyclic: Vec<ConstId> =
        out.keys().copied().filter(|&id| matches!(out.get(&id), Some(ConstInfo::Subst(_))) && !checker.is_acyclic(id)).collect();
    for id in cyclic {
        out.remove(&id);
    }
    out
}

struct ConstFrame {
    c: ConstId,
    deps: Arc<[ConstId]>,
    next_idx: usize,
    max_child: usize,
}

pub(super) struct SubstAcyclicity<'a> {
    program: &'a Program,
    info: &'a BTreeMap<ConstId, ConstInfo<'a>>,
    /// Cached deduplicated constant references reachable from each `DefId`, shared across DFS frames.
    def_const_deps: HashMap<DefId, Option<Arc<[ConstId]>>>,
    /// Memoized maximum substitution-chain height (`0` for non-subst leaf,
    /// `Some(h)` with `h < MAX_SUBST_DEPTH` for valid acyclic subst, `None` for
    /// cyclic, non-op, or too-deep subst). Never caches budget exhaustion.
    heights: HashMap<ConstId, Option<usize>>,
    /// Initial work budget (used for deterministic work accounting in tests).
    #[cfg(test)]
    initial_budget: usize,
    /// Bounded remaining work budget across AST visits, cached set merges, and DFS edges.
    pub(super) budget: usize,
}

impl<'a> SubstAcyclicity<'a> {
    pub(super) fn new(program: &'a Program, info: &'a BTreeMap<ConstId, ConstInfo<'a>>) -> Self {
        Self::with_budget(program, info, MAX_SUBST_WORK)
    }

    pub(super) fn with_budget(program: &'a Program, info: &'a BTreeMap<ConstId, ConstInfo<'a>>, budget: usize) -> Self {
        Self {
            program,
            info,
            def_const_deps: HashMap::new(),
            heights: HashMap::new(),
            #[cfg(test)]
            initial_budget: budget,
            budget,
        }
    }

    #[cfg(test)]
    pub(super) fn work_used(&self) -> usize {
        self.initial_budget - self.budget
    }

    fn debit(&mut self, cost: usize) -> bool {
        let Some(rem) = self.budget.checked_sub(cost) else {
            self.budget = 0;
            return false;
        };
        self.budget = rem;
        true
    }

    fn collect_expr_const_refs(&mut self, root: &Expr, seen_defs: &mut BTreeSet<DefId>, out: &mut BTreeSet<ConstId>) -> bool {
        let mut stack: Vec<Expr> = vec![root.clone()];
        while let Some(e) = stack.pop() {
            if !self.debit(1) {
                return false;
            }
            match &*e.kind {
                ExprKind::Const(c) => {
                    out.insert(*c);
                }
                ExprKind::Apply { op: OpRef::Def(d), .. } | ExprKind::OpArg(OpRef::Def(d)) => {
                    if let Some(cached) = self.def_const_deps.get(d).cloned() {
                        let Some(deps) = cached else {
                            return false;
                        };
                        if !self.debit(deps.len()) {
                            return false;
                        }
                        out.extend(deps.iter().copied());
                    } else if seen_defs.insert(*d) {
                        if let DefKind::Op(body) = &self.program.defs[d.idx()].kind {
                            stack.push(body.clone());
                        }
                    }
                }
                _ => {}
            }
            crate::visit::children(&e, &mut |child| stack.push(child.clone()));
        }
        true
    }

    fn deps_of_def(&mut self, def_id: DefId) -> Option<Arc<[ConstId]>> {
        if let Some(cached) = self.def_const_deps.get(&def_id).cloned() {
            if !self.debit(1) {
                return None;
            }
            return cached;
        }
        let DefKind::Op(body) = &self.program.defs[def_id.idx()].kind else {
            self.def_const_deps.insert(def_id, None);
            return None;
        };
        let mut seen_defs = BTreeSet::from([def_id]);
        let mut refs = BTreeSet::new();
        if !self.collect_expr_const_refs(body, &mut seen_defs, &mut refs) {
            return None;
        }
        let deps: Arc<[ConstId]> = refs.into_iter().collect();
        self.def_const_deps.insert(def_id, Some(deps.clone()));
        Some(deps)
    }

    fn push_frame(&mut self, c: ConstId, visiting: &mut BTreeSet<ConstId>, frames: &mut Vec<ConstFrame>) -> Result<Option<usize>, bool> {
        if !self.debit(1) {
            return Err(false);
        }
        if let Some(&cached) = self.heights.get(&c) {
            return cached.map(Some).ok_or(true);
        }
        if visiting.contains(&c) {
            return Err(true);
        }
        let Some(ConstInfo::Subst(def_id)) = self.info.get(&c) else {
            self.heights.insert(c, Some(0));
            return Ok(Some(0));
        };
        let def_id = *def_id;
        let Some(deps) = self.deps_of_def(def_id) else {
            if self.budget == 0 {
                return Err(false);
            }
            self.heights.insert(c, None);
            return Err(true);
        };
        visiting.insert(c);
        frames.push(ConstFrame { c, deps, next_idx: 0, max_child: 0 });
        Ok(None)
    }

    fn const_height(&mut self, root: ConstId) -> Option<usize> {
        let mut visiting = BTreeSet::new();
        let mut frames = Vec::new();
        match self.push_frame(root, &mut visiting, &mut frames) {
            Ok(Some(h)) => return Some(h),
            Ok(None) => {}
            Err(_) => return None,
        }
        while let Some(top) = frames.last_mut() {
            if top.next_idx < top.deps.len() {
                let dep = top.deps[top.next_idx];
                top.next_idx += 1;
                match self.push_frame(dep, &mut visiting, &mut frames) {
                    Ok(Some(h)) => {
                        let parent = frames.last_mut().unwrap();
                        parent.max_child = parent.max_child.max(h);
                    }
                    Ok(None) => {}
                    Err(permanent) => {
                        // Every ancestor in `frames` reaches this permanently invalid
                        // dependency (cycle, non-op, or height >= MAX_SUBST_DEPTH),
                        // so caching `None` is path-independent. On budget exhaustion
                        // (`!permanent`), leave `heights` untouched.
                        for f in frames.drain(..) {
                            visiting.remove(&f.c);
                            if permanent {
                                self.heights.insert(f.c, None);
                            }
                        }
                        return None;
                    }
                }
            } else {
                let frame = frames.pop().unwrap();
                visiting.remove(&frame.c);
                let height = frame.max_child + 1;
                if height >= MAX_SUBST_DEPTH {
                    self.heights.insert(frame.c, None);
                    for f in frames.drain(..) {
                        visiting.remove(&f.c);
                        self.heights.insert(f.c, None);
                    }
                    return None;
                }
                self.heights.insert(frame.c, Some(height));
                if let Some(parent) = frames.last_mut() {
                    parent.max_child = parent.max_child.max(height);
                } else {
                    return Some(height);
                }
            }
        }
        None
    }

    pub(super) fn is_acyclic(&mut self, c: ConstId) -> bool {
        self.const_height(c).is_some()
    }
}

/// True if `cfg` contains any definition override (`Def = v`, `Def <- Other`, or module-scoped
/// override), operator constant table (`F(a) = v`), nonzero-arity constant substitution,
/// or invalid `CONSTANT C <- target` substitution, which proof normalizers refuse.
///
/// Mirrors `bind_cfg` (`tlx-eval/src/interp/cfg.rs`): detects overrides of operators imported
/// via anonymous `INSTANCE` (visible in root scope) as well as named `INSTANCE` definitions.
pub(crate) fn cfg_overrides_or_tables(program: &Program, cfg: &Config) -> bool {
    !cfg_constants_supported(program, cfg)
}

/// Iteratively verify that `root_def` is transitively pure through all called
/// definitions, `LET` bindings, operator arguments, and referenced substituted
/// constants, with cycle handling and a bounded work budget. `redirect` is the
/// `.cfg` definition-override table: an overridden operator is checked through
/// the body that actually replaces it, so a pure wrapper cannot hide an
/// effectful definition that runs in its place, and a definition bound to a
/// configured literal (`Def = value`) is a pure leaf whose source body never
/// runs.
pub(in crate::optimize::phase) fn def_is_pure(
    program: &Program,
    cfg: &Config,
    redirect: &super::super::CfgRedirects,
    root_def: DefId,
    budget: &mut usize,
) -> bool {
    use crate::builtins::Effect;
    let mut visited_defs = BTreeSet::new();
    let mut visited_consts = BTreeSet::new();
    let mut stack: Vec<Expr> = Vec::new();

    let push_def = |did: DefId, visited_defs: &mut BTreeSet<DefId>, stack: &mut Vec<Expr>| -> bool {
        let did = *redirect.defs.get(&did).unwrap_or(&did);
        // `Def = value` runs the configured literal instead of the body.
        if redirect.values.contains_key(&did) {
            return true;
        }
        let d = &program.defs[did.idx()];
        if let Some(op) = d.builtin {
            return op.metadata().effect == Effect::Pure;
        }
        if !visited_defs.insert(did) {
            return true;
        }
        match &d.kind {
            DefKind::Op(body) => {
                stack.push(body.clone());
                true
            }
            DefKind::Fn { bounds, body } => {
                for b in bounds {
                    stack.push(b.set.clone());
                }
                stack.push(body.clone());
                true
            }
            DefKind::Pending => false,
        }
    };

    if !push_def(root_def, &mut visited_defs, &mut stack) {
        return false;
    }

    while let Some(e) = stack.pop() {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match &*e.kind {
            ExprKind::Builtin { op, .. } => {
                if op.metadata().effect != Effect::Pure {
                    return false;
                }
            }
            ExprKind::Apply { op, .. } | ExprKind::OpArg(op) => match op {
                OpRef::Builtin(b) => {
                    if b.metadata().effect != Effect::Pure {
                        return false;
                    }
                }
                OpRef::Def(d) => {
                    if !push_def(*d, &mut visited_defs, &mut stack) {
                        return false;
                    }
                }
                OpRef::Const(c) => {
                    let arity = program.consts[c.idx()].arity;
                    let name = &program.consts[c.idx()].name;
                    let Some(target) = cfg.last_constant_subst(name) else {
                        return false;
                    };
                    if visited_consts.insert(*c) {
                        match super::super::resolve_override_name(program, target) {
                            // A parameterized `CONSTANT C(...) <- G` accepts only a
                            // definition of exactly that arity.
                            Some(super::super::ConstSubstTarget::Def(d)) if program.defs[d.idx()].params.len() == arity => {
                                if !push_def(d, &mut visited_defs, &mut stack) {
                                    return false;
                                }
                            }
                            Some(super::super::ConstSubstTarget::PureBuiltin(..) | super::super::ConstSubstTarget::Const(_))
                                if arity == 0 => {}
                            _ => return false,
                        }
                    }
                }
                OpRef::Param(_) => {}
            },
            ExprKind::Let { defs, .. } => {
                for &d in defs {
                    if !push_def(d, &mut visited_defs, &mut stack) {
                        return false;
                    }
                }
            }
            ExprKind::Const(c) => {
                if program.consts[c.idx()].arity == 0
                    && visited_consts.insert(*c)
                    && cfg.last_constant_subst(&program.consts[c.idx()].name).is_some()
                {
                    match super::super::resolve_const_subst_target(program, cfg, *c) {
                        Some(super::super::ConstSubstTarget::PureBuiltin(_, _)) => {}
                        Some(super::super::ConstSubstTarget::Def(d)) => {
                            if !push_def(d, &mut visited_defs, &mut stack) {
                                return false;
                            }
                        }
                        Some(super::super::ConstSubstTarget::Const(other)) => {
                            stack.push(Expr::new(ExprKind::Const(other), e.span));
                        }
                        None => return false,
                    }
                }
            }
            _ => {}
        }
        crate::visit::children(&e, &mut |child| stack.push(child.clone()));
    }
    true
}

/// True iff every constant binding in `cfg` is either an unqualified value binding on a
/// non-override constant, an unqualified zero-arity `CONSTANT C <- target` substitution
/// targeting a pure, non-`LET` zero-arity root definition or zero-arity constant, or a
/// pure, non-recursive, arity-preserving definition override (`F <- G`, `F <- [Mod] G`,
/// `CONSTANT C(...) <- G`) that [`super::super::cfg_def_redirects`] resolved.
///
/// Zero-arity definition literal assignments (`Def = value` and `Def = [Mod] value`) are
/// refused here; [`cfg_constants_supported_with_value_defs`] admits them for the
/// certified symmetry families, whose lowering splices the literal in.
pub fn cfg_constants_supported(program: &Program, cfg: &Config) -> bool {
    cfg_constants_supported_inner(program, cfg, false)
}

/// [`cfg_constants_supported`] plus zero-arity `Def = value` and `Def = [Mod] value`
/// literal assignments: the runtime replaces every copy/entry of the definition by the
/// configured value, and the certified equivariant symmetry lowering splices that value
/// in as a `CfgLiteral` leaf with one override obligation per applied use site.
pub fn cfg_constants_supported_with_value_defs(program: &Program, cfg: &Config) -> bool {
    cfg_constants_supported_inner(program, cfg, true)
}

fn cfg_constants_supported_inner(program: &Program, cfg: &Config, value_defs: bool) -> bool {
    let any_non_let_def =
        |target: &str| program.defs.iter().enumerate().any(|(i, d)| &*d.name == target && !program.def_is_let(DefId(i as u32)));
    let Some(redirect) = super::super::const_subst::cfg_def_redirects(program, cfg) else { return false };
    let mut purity_budget = MAX_SUBST_WORK;
    cfg.constants.iter().all(|b| match b {
        ConstBinding::Value { name, module, .. } => {
            if let Some(m) = module {
                if !value_defs {
                    return false;
                }
                let Some(ds) = program.lookup_resolved_in_module(m, name) else { return false };
                return ds.iter().all(|&d| program.def_total_arity(d) == 0 && redirect.values.contains_key(&d));
            }
            match program.lookup_resolved_root(name) {
                Some(RootSymbol::Const(cid)) => program.consts[cid.idx()].arity == 0,
                Some(RootSymbol::Def(d)) => value_defs && program.defs[d.idx()].params.is_empty() && redirect.values.contains_key(&d),
                _ => !any_non_let_def(name),
            }
        }
        ConstBinding::Subst { name, op, module } => {
            if let Some(m) = module {
                let Some(ds) = program.lookup_resolved_in_module(m, name) else { return false };
                return ds.iter().all(|&lhs| {
                    redirect.defs.get(&lhs).is_some_and(|&target| {
                        program.def_inst_arity(lhs) == 0 && program.def_total_arity(target) == program.def_total_arity(lhs)
                    })
                });
            }
            match program.lookup_resolved_root(name) {
                Some(RootSymbol::Const(cid)) if program.consts[cid.idx()].arity == 0 => {
                    match super::super::resolve_const_subst_name(program, op) {
                        Some(super::super::ConstSubstTarget::PureBuiltin(_, _) | super::super::ConstSubstTarget::Const(_)) => true,
                        Some(super::super::ConstSubstTarget::Def(did)) => def_is_pure(program, cfg, &redirect, did, &mut purity_budget),
                        None => false,
                    }
                }
                // `CONSTANT C(...) <- G`: an operator-valued constant replaced by
                // a definition of the same arity.
                Some(RootSymbol::Const(cid)) => {
                    let arity = program.consts[cid.idx()].arity;
                    match super::super::resolve_override_name(program, op) {
                        Some(super::super::ConstSubstTarget::Def(did)) if program.defs[did.idx()].params.len() == arity => {
                            def_is_pure(program, cfg, &redirect, did, &mut purity_budget)
                        }
                        _ => false,
                    }
                }
                // `F <- G` on a root definition: arity and purity were checked
                // while resolving the redirect map.
                Some(RootSymbol::Def(lhs)) => redirect
                    .defs
                    .get(&lhs)
                    .is_some_and(|&target| program.defs[target.idx()].params.len() == program.defs[lhs.idx()].params.len()),
                _ => false,
            }
        }
        ConstBinding::OpValue { .. } => false,
    })
}

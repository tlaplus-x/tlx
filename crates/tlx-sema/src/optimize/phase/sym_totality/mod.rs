//! Shared, conservative totality & finite-shape gate for all automatic symmetry
//! certificate engines (`keyed`, `erased`, `equiv_sym`, and `choose_sym`).
//!
//! In `tlx`/TLC semantics, short-circuiting over a symmetric key set (`\E`, `\A`,
//! `f = g`, `f # g`, `CHOOSE`) makes any runtime evaluation error order-dependent.
//! This module therefore fails closed unless expressions in observations and
//! value-position Boolean contexts are proved total, 32-bit overflow-free,
//! type-comparable, and finitely enumerable from `Init` and `Next` alone
//! (never assuming checked invariants).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config, ConstBinding};

use super::equiv_sym::{GroupInfo, GroupMask, MovedKeys};
use super::sym_norm::{RecOpKind, SymNormalizer};
use super::SymGroupKind;
use crate::{builtins::Builtin as B, hir::*, Program};

mod bags;
mod check;
mod env;
mod folds;
mod infer;
mod map_dag;
mod narrow;
mod progress;
mod shape;

pub(crate) use env::CheckEnv;
use shape::*;
pub(in crate::optimize::phase) use shape::{disjoint_shapes, join_shape as join_shape_pub};

/// Per-occurrence `Init` evaluation mode recorded once by [`TotalityChecker`] and
/// consumed by partial `Init` lowering so checking and certificate emission cannot
/// diverge on enumerative action evaluation vs. short-circuiting predicate evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum InitEvalPlan {
    /// All state variables are definitely assigned (`unassigned == 0`): runtime
    /// `tlx-eval` evaluates this subtree via short-circuiting predicate `self.test`.
    Predicate,
    /// Leaf enumerative formula (assignment, `Bool`, or non-branching guard) while
    /// at least one state variable may still be unassigned.
    ActionLeaf,
    And(Vec<InitEvalPlan>),
    Or(Vec<InitEvalPlan>),
    Exists(Box<InitEvalPlan>),
    If {
        then: Box<InitEvalPlan>,
        els: Box<InitEvalPlan>,
    },
    Case {
        arms: Vec<InitEvalPlan>,
        other: Box<InitEvalPlan>,
    },
}

const MAX_STEPS: usize = 80_000;
const MAX_I32_U32: u32 = i32::MAX as u32;
const MAX_UNION_MEMBERS: usize = 8;
const MAX_STR_SET: usize = 32;
const MAX_UNMOVED_SET: usize = 16;
const MAX_SHAPE_DEPTH: usize = 8;
const MAX_SHAPE_NODES: usize = 128;

/// Model-value typing matching `tlx_value::intern::mv_type_of` and `order::mv_eq`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum MvType {
    /// Untyped model value (no `c_` prefix): comparable with all values.
    Untyped,
    /// Typed model value (single-char prefix `c` before `_`, e.g. `P_1`):
    /// comparable only with untyped model values and same-prefix model values.
    Typed(char),
    /// Mixed or unknown typing: conservatively incomparable with non-model
    /// values and with typed model values.
    Unknown,
}

impl MvType {
    pub(crate) fn of_name(s: &str) -> Self {
        let mut chars = s.chars();
        match (chars.next(), chars.next(), chars.next()) {
            (Some(c0), Some('_'), Some(_)) => Self::Typed(c0),
            _ => Self::Untyped,
        }
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else {
            Self::Unknown
        }
    }
}

/// Abstract value shape inferred strictly from `Init` and `Next`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Shape {
    Bottom,
    Top,
    Bool,
    /// Signed 32-bit integer (`Some((lo, hi))` = guaranteed `lo <= v <= hi` in `i32`).
    Int(Option<(i32, i32)>),
    /// Sort-separated `SymGroupKind::Int` scalarset key, strictly disjoint from
    /// plain integers (`Shape::Int`) and other `Int` scalarset sorts.
    IntKey {
        groups: GroupMask,
    },
    /// Strings: moved `SymGroupKind::Str` symmetry `groups` and optional exact finite
    /// set of unmoved string literals (`None` = widened/unbounded string).
    Str {
        groups: GroupMask,
        unmoved: Option<Arc<BTreeSet<Arc<str>>>>,
    },
    /// Model values: moved symmetry `groups`, typing, and optional exact set of unmoved names.
    Model {
        groups: GroupMask,
        mv_type: MvType,
        unmoved: Option<Arc<BTreeSet<Arc<str>>>>,
    },
    /// Set (`finite == true` iff guaranteed finitely enumerable; `max_card` = optional
    /// verified `<= i32::MAX` upper bound on cardinality).
    Set {
        elem: Box<Shape>,
        finite: bool,
        max_card: Option<u32>,
    },
    /// Sequence of homogeneous elements with optional length bounds.
    Seq {
        elem: Box<Shape>,
        min_len: u32,
        max_len: Option<u32>,
    },
    /// Fixed-length tuple.
    Tuple(Arc<Vec<Shape>>),
    /// Fixed-field record.
    Record(Arc<BTreeMap<Arc<str>, Shape>>),
    /// Finite function with domain shape, exactness flag, range shape, and optional domain-size bound.
    Func {
        dom: Box<Shape>,
        exact_dom: bool,
        range: Box<Shape>,
        max_dom: Option<u32>,
    },
    /// Small finite union of distinct shapes.
    Union(Arc<Vec<Shape>>),
}

impl Shape {
    pub(crate) fn empty_str_set() -> Arc<BTreeSet<Arc<str>>> {
        static EMPTY: std::sync::LazyLock<Arc<BTreeSet<Arc<str>>>> = std::sync::LazyLock::new(|| Arc::new(BTreeSet::new()));
        Arc::clone(&EMPTY)
    }

    pub(super) fn str_unmoved(set: BTreeSet<Arc<str>>) -> Self {
        Self::Str { groups: 0, unmoved: Some(Arc::new(set)) }
    }

    pub(crate) fn record(map: BTreeMap<Arc<str>, Shape>) -> Self {
        Self::Record(Arc::new(map))
    }

    pub(crate) fn tuple(elems: Vec<Shape>) -> Self {
        Self::Tuple(Arc::new(elems))
    }

    pub(super) fn union(members: Vec<Shape>) -> Self {
        Self::Union(Arc::new(members))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum PlaceKey {
    Local(LocalId),
    Var(VarId, bool),
}

/// Externally proved sound `i32` interval hint (from `Init` and `Next` alone, never invariants)
/// used to tighten inferred `Shape::Int(None)` positions without widening any other shape.
#[derive(Clone, Debug)]
pub(crate) enum IntBoundHint {
    Int(i32, i32),
    Map(Box<IntBoundHint>),
    Set(Box<IntBoundHint>),
    Record(BTreeMap<Arc<str>, IntBoundHint>),
}

/// Constant binding values (supports literal `CfgValue`, pure builtin targets
/// such as `C <- Nat`, and non-builtin `C <- Def` substitutions).
#[derive(Clone)]
pub(crate) enum ConstInfo<'a> {
    Value(&'a CfgValue),
    Builtin(B),
    Subst(DefId),
}

fn collect_raw_const_info<'a>(program: &Program, cfg: &'a Config) -> BTreeMap<ConstId, ConstInfo<'a>> {
    use super::ConstSubstTarget;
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
            Some(EffectiveConst::Subst(target)) => match super::resolve_const_subst_name(program, target) {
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

const MAX_SUBST_DEPTH: usize = 32;
const MAX_SUBST_WORK: usize = 100_000;

struct ConstFrame {
    c: ConstId,
    deps: Arc<[ConstId]>,
    next_idx: usize,
    max_child: usize,
}

struct SubstAcyclicity<'a> {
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
    budget: usize,
}

impl<'a> SubstAcyclicity<'a> {
    fn new(program: &'a Program, info: &'a BTreeMap<ConstId, ConstInfo<'a>>) -> Self {
        Self::with_budget(program, info, MAX_SUBST_WORK)
    }

    fn with_budget(program: &'a Program, info: &'a BTreeMap<ConstId, ConstInfo<'a>>, budget: usize) -> Self {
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
    fn work_used(&self) -> usize {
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

    fn is_acyclic(&mut self, c: ConstId) -> bool {
        self.const_height(c).is_some()
    }
}

pub(crate) struct TotalityChecker<'a> {
    program: &'a Program,
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    consts: BTreeMap<ConstId, ConstInfo<'a>>,
    var_shapes: Vec<Shape>,
    allow_choose_folds: Option<&'a HashMap<LocalId, Option<Expr>>>,
    /// Recognized bounded finite `RECURSIVE` operators normalized in `NormMode::Equiv`.
    rec_ops: HashMap<DefId, RecOpKind>,
    /// Scoped to state-projection emitters: allows `Len(seq)`/`1..Len(seq)` on unbounded sequences.
    allow_unbounded_seq_len: bool,
    /// Scoped to certified relative-age clock projections: allows `(stamp + d) cmp clock`.
    age_clock: Option<VarId>,
    /// Scoped to certified threshold-counter/symmetry compositions: allows non-negative Nat increments.
    threshold_counters: BTreeSet<VarId>,
    /// Active subgroup generators (enables orbit-complete `IntKey` lifting on closed subgroup constants).
    subgroup_generators: Option<&'a [Vec<Vec<usize>>]>,
    /// Optional `tlx-eval` constant-evaluation oracle for closed HIR subexpressions.
    const_oracle: Option<&'a dyn super::ConstOracle>,
    /// Inductive `(var, bool_field) -> (when_false, when_true)` record correlations from `Init`+`Next`.
    bool_tags: infer::BoolTagMap,
    /// Inductive `(phase_var, lit) -> [(var, shape)]` correlations from `Init`+`Next`.
    phase_var_shapes: infer::PhaseShapeMap,
    /// Inductive `(phase_var, lit) -> [(counter_var, lo, hi)]` correlations from `Init`+`Next`.
    phase_int_bounds: progress::PhaseIntMap,
    /// Inductive write-once DAG acyclicity facts for finite-domain map variables.
    acyclic_maps: Vec<map_dag::AcyclicMapFact>,
    /// Shared work limit for mutually recursive shape inference and guard refinement.
    inference_work: infer::InferenceWork,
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
    redirect: &super::CfgRedirects,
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
                        match super::resolve_override_name(program, target) {
                            // A parameterized `CONSTANT C(...) <- G` accepts only a
                            // definition of exactly that arity.
                            Some(super::ConstSubstTarget::Def(d)) if program.defs[d.idx()].params.len() == arity => {
                                if !push_def(d, &mut visited_defs, &mut stack) {
                                    return false;
                                }
                            }
                            Some(super::ConstSubstTarget::PureBuiltin(..) | super::ConstSubstTarget::Const(_)) if arity == 0 => {}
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
                    match super::resolve_const_subst_target(program, cfg, *c) {
                        Some(super::ConstSubstTarget::PureBuiltin(_, _)) => {}
                        Some(super::ConstSubstTarget::Def(d)) => {
                            if !push_def(d, &mut visited_defs, &mut stack) {
                                return false;
                            }
                        }
                        Some(super::ConstSubstTarget::Const(other)) => {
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
/// `CONSTANT C(...) <- G`) that [`cfg_def_redirects`] resolved.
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
    let Some(redirect) = super::const_subst::cfg_def_redirects(program, cfg) else { return false };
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
                    match super::resolve_const_subst_name(program, op) {
                        Some(super::ConstSubstTarget::PureBuiltin(_, _) | super::ConstSubstTarget::Const(_)) => true,
                        Some(super::ConstSubstTarget::Def(did)) => def_is_pure(program, cfg, &redirect, did, &mut purity_budget),
                        None => false,
                    }
                }
                // `CONSTANT C(...) <- G`: an operator-valued constant replaced by
                // a definition of the same arity.
                Some(RootSymbol::Const(cid)) => {
                    let arity = program.consts[cid.idx()].arity;
                    match super::resolve_override_name(program, op) {
                        Some(super::ConstSubstTarget::Def(did)) if program.defs[did.idx()].params.len() == arity => {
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

/// Verify totality of constrained observations for state-projection emitters
/// (`phase`, `sequence`, `history`, `ordered`). Permits reading `Len(seq)` and
/// `1..Len(seq)` on unbounded sequences while requiring strict 32-bit safe
/// bounds for all arithmetic (`+`, `-`, `*`, `\div`, `%`, `^`, `Gcd`, unary `-`)
/// and strictly checking indexing, fields, `Head`/`Tail`, `Choose`, and sets.
pub(crate) fn check_projection_observations_total(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: super::CheckSpec<'_>,
) -> bool {
    check_observations_total_inner(program, cfg, init, next, spec, true, None)
}

/// Verify totality of constrained observations for a certified relative-age
/// projection with proven mathematical clock `clock`: permits relative-age
/// deadline comparisons `(stamp + d) cmp clock` while requiring strict 32-bit
/// safe bounds for all other arithmetic.
pub(crate) fn check_age_observations_total(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: super::CheckSpec<'_>,
    clock: VarId,
) -> bool {
    check_observations_total_inner(program, cfg, init, next, spec, true, Some(clock))
}

fn normalize_for_totality<'a>(
    program: &Program,
    cfg: &'a Config,
    init: &Expr,
    next: &Expr,
    spec: super::CheckSpec<'_>,
) -> Option<(Expr, Expr, super::OwnedCheckSpec, BTreeMap<ConstId, ConstInfo<'a>>, HashMap<DefId, RecOpKind>)> {
    if cfg_overrides_or_tables(program, cfg) {
        return None;
    }
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize(next)?;
    let spec_norm = spec.try_map(|e| norm.normalize(e))?;
    let consts = collect_const_info(program, cfg);
    Some((init_norm, next_norm, spec_norm, consts, norm.rec_ops))
}

fn check_observations_total_inner(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: super::CheckSpec<'_>,
    allow_unbounded_seq_len: bool,
    age_clock: Option<VarId>,
) -> bool {
    if !spec.is_constrained() {
        return true;
    }
    let obs_only = super::CheckSpec { invariants: &[], ..spec };
    let Some((init_norm, next_norm, spec_norm, consts, rec_ops)) = normalize_for_totality(program, cfg, init, next, obs_only) else {
        return false;
    };
    let empty_keys = MovedKeys::default();
    let mut checker =
        TotalityChecker::with_const_info_and_rec_ops(program, &[], &empty_keys, consts, &init_norm, &next_norm, None, rec_ops);
    checker.allow_unbounded_seq_len = allow_unbounded_seq_len;
    checker.age_clock = age_clock;
    let obs_env = CheckEnv::default();
    for obs in spec_norm.init_props.iter().chain(spec_norm.constraints.iter()) {
        if !checker.check_form_total(obs, false, false, &obs_env) {
            return false;
        }
    }
    for act in spec_norm.action_constraints.iter().chain(spec_norm.action_props.iter()) {
        if !checker.check_form_total(act, true, false, &obs_env) {
            return false;
        }
    }
    true
}

/// Top-level shared totality gate called before `keyed`, `erased`, and `equiv_sym`.
pub(crate) fn check_model_totality_with_typed_groups(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: super::CheckSpec<'_>,
    typed_groups: &[super::SymGroup],
    omitted: &[VarId],
) -> bool {
    let Some((groups, all_keys)) = super::equiv_sym::validate_typed_groups(typed_groups) else {
        return false;
    };
    let Some((init_norm, next_norm, spec_norm, consts, rec_ops)) = normalize_for_totality(program, cfg, init, next, spec) else {
        return false;
    };
    let checker = TotalityChecker::with_const_info_and_rec_ops(program, &groups, &all_keys, consts, &init_norm, &next_norm, None, rec_ops);
    checker.check_all_with_spec(&init_norm, &next_norm, spec_norm.as_spec(), omitted)
}

/// Build and run the shared `TotalityChecker` for `choose_sym` on its already-normalized
/// trees, returning the checker so `choose_sym` can reuse it on hoisted/rewritten `CHOOSE`
/// predicates without maintaining a second totality engine.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_choose_totality_checker<'a>(
    program: &'a Program,
    cfg: &'a Config,
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    init_norm: &Expr,
    next_norm: &Expr,
    spec_norm: super::CheckSpec<'_>,
    fold_vars: &'a HashMap<LocalId, Option<Expr>>,
    bound_hints: &[Option<IntBoundHint>],
) -> Option<TotalityChecker<'a>> {
    if cfg_overrides_or_tables(program, cfg) {
        return None;
    }
    let consts = collect_const_info(program, cfg);
    let mut checker = TotalityChecker::with_const_info(program, groups, all_keys, consts, init_norm, next_norm, Some(fold_vars));
    for (shape, hint) in checker.var_shapes.iter_mut().zip(bound_hints) {
        if let Some(h) = hint {
            *shape = tighten_shape_with_hint(shape, h);
        }
    }
    checker.check_all_with_spec(init_norm, next_norm, spec_norm, &[]).then_some(checker)
}

impl<'a> TotalityChecker<'a> {
    pub(crate) fn with_const_info(
        program: &'a Program,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: BTreeMap<ConstId, ConstInfo<'a>>,
        init_norm: &Expr,
        next_norm: &Expr,
        allow_choose_folds: Option<&'a HashMap<LocalId, Option<Expr>>>,
    ) -> Self {
        Self::with_const_info_and_rec_ops(program, groups, all_keys, consts, init_norm, next_norm, allow_choose_folds, HashMap::new())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn with_const_info_and_rec_ops(
        program: &'a Program,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: BTreeMap<ConstId, ConstInfo<'a>>,
        init_norm: &Expr,
        next_norm: &Expr,
        allow_choose_folds: Option<&'a HashMap<LocalId, Option<Expr>>>,
        rec_ops: HashMap<DefId, RecOpKind>,
    ) -> Self {
        Self::with_const_info_and_rec_ops_and_subgroup(
            program,
            groups,
            all_keys,
            consts,
            init_norm,
            next_norm,
            allow_choose_folds,
            rec_ops,
            None,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn with_const_info_and_rec_ops_and_subgroup(
        program: &'a Program,
        groups: &'a [GroupInfo],
        all_keys: &'a MovedKeys,
        consts: BTreeMap<ConstId, ConstInfo<'a>>,
        init_norm: &Expr,
        next_norm: &Expr,
        allow_choose_folds: Option<&'a HashMap<LocalId, Option<Expr>>>,
        rec_ops: HashMap<DefId, RecOpKind>,
        subgroup_generators: Option<&'a [Vec<Vec<usize>>]>,
        const_oracle: Option<&'a dyn super::ConstOracle>,
    ) -> Self {
        let mut checker = Self {
            program,
            groups,
            all_keys,
            consts,
            var_shapes: vec![Shape::Bottom; program.vars.len()],
            allow_choose_folds,
            rec_ops,
            allow_unbounded_seq_len: false,
            age_clock: None,
            threshold_counters: BTreeSet::new(),
            subgroup_generators,
            const_oracle,
            bool_tags: BTreeMap::new(),
            phase_var_shapes: BTreeMap::new(),
            phase_int_bounds: BTreeMap::new(),
            acyclic_maps: Vec::new(),
            inference_work: infer::InferenceWork::default(),
        };
        checker.infer_and_store_shapes(init_norm, next_norm);
        checker.acyclic_maps = map_dag::analyze_acyclic_maps(&checker, init_norm, next_norm);
        checker
    }

    pub(super) fn int_groups_mask(&self) -> GroupMask {
        let mut mask: GroupMask = 0;
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == SymGroupKind::Int {
                mask |= 1u16 << gi;
            }
        }
        mask
    }

    pub(crate) fn has_int_groups(&self) -> bool {
        self.int_groups_mask() != 0
    }

    /// Extract certified per-variable [`super::ScalarsetLayout`]s from the converged
    /// `Init`+`Next` variable shapes. Fails closed (`None`) if any variable has `Shape::Top`,
    /// an ambiguous multi-group `IntKey`, or an ambiguous union mixing `IntKey` with plain
    /// integers or overlapping container tags.
    pub(crate) fn extract_var_layouts(&self) -> Option<Vec<super::ScalarsetLayout>> {
        self.var_shapes.iter().map(shape_to_scalarset_layout).collect()
    }

    pub(super) fn str_groups_mask(&self) -> GroupMask {
        let mut mask: GroupMask = 0;
        for (gi, g) in self.groups.iter().enumerate() {
            if g.kind == SymGroupKind::Str {
                mask |= 1u16 << gi;
            }
        }
        mask
    }

    pub(super) fn has_str_groups(&self) -> bool {
        self.str_groups_mask() != 0
    }

    pub(crate) fn rec_op_kind(&self, id: DefId) -> Option<RecOpKind> {
        self.rec_ops.get(&id).copied()
    }

    pub(crate) fn is_shape_key_free(&self, s: &Shape) -> bool {
        shape_is_key_free(s)
    }

    pub(crate) fn fix_set_bound(
        &self,
        init: &Expr,
        s_var: LocalId,
        step: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
    ) -> Option<(u32, Shape)> {
        let mut steps = MAX_STEPS;
        self.compute_fix_set_bound(init, s_var, step, allow_prime, in_prime, env, &mut steps)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn iter_rec_info(
        &self,
        init: &Expr,
        x_var: LocalId,
        cond: &Expr,
        step: &Expr,
        base: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
    ) -> Option<(u32, Shape, CheckEnv)> {
        let mut steps = MAX_STEPS;
        self.compute_iter_rec_info(init, x_var, cond, step, base, allow_prime, in_prime, env, &mut steps)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn let_rec_info(
        &self,
        id: DefId,
        init: &Expr,
        x_var: LocalId,
        body: &Expr,
        allow_prime: bool,
        in_prime: bool,
        env: &CheckEnv,
    ) -> Option<(u32, Shape, CheckEnv)> {
        let mut steps = MAX_STEPS;
        self.compute_let_rec_info(id, init, x_var, body, allow_prime, in_prime, env, &mut steps)
    }

    pub(in crate::optimize::phase::sym_totality) fn find_acyclic_map(&self, map: &Expr) -> Option<&map_dag::AcyclicMapFact> {
        let (var, depth) = map_dag::map_root_of(map)?;
        self.acyclic_maps.iter().find(|f| f.var == var && f.depth == depth)
    }

    pub(in crate::optimize::phase::sym_totality) fn lookup_acyclic_map(
        &self,
        map: &Expr,
        fields: &[map_dag::FieldPath],
    ) -> Option<&map_dag::AcyclicMapFact> {
        let fact = self.find_acyclic_map(map)?;
        if fields.is_empty() {
            fact.direct_ptr.then_some(fact)
        } else {
            fields.iter().all(|f| fact.fields.contains(f)).then_some(fact)
        }
    }

    /// True when `key` is provably allocated in acyclic write-once map `map`:
    /// - In `Sentinel(sent)` mode: `map[key]` has an inferred shape disjoint from `sent`.
    /// - In `PartialDomain` mode: `key \in DOMAIN map` via `local_dom`, `proven_in_dom`,
    ///   or a pointer step from an already-allocated slot of `map`.
    pub(in crate::optimize::phase::sym_totality) fn is_acyclic_slot_allocated(
        &self,
        map: &Expr,
        key: &Expr,
        in_prime: bool,
        env: &CheckEnv,
        fact: &map_dag::AcyclicMapFact,
        depth: usize,
    ) -> bool {
        if depth > 8 {
            return false;
        }
        match &fact.mode {
            map_dag::AllocMode::Sentinel(sent) => {
                let slot = Expr::new(ExprKind::FnApp { func: map.clone(), args: vec![key.clone()] }, key.span);
                let mut steps = 2000;
                let sh = self.infer_expr(&slot, in_prime, &self.var_shapes, env, &mut steps);
                !matches!(sh, Shape::Top) && disjoint_shapes(&sh, sent)
            }
            map_dag::AllocMode::PartialDomain => {
                let direct = match &*key.kind {
                    ExprKind::Local(l) => env.local_is_in_dom(*l, map, in_prime),
                    _ => false,
                } || env
                    .proven_in_dom
                    .iter()
                    .any(|(k, f, fp)| expr_alpha_eq(key, in_prime, k, *fp) && expr_alpha_eq(map, in_prime, f, *fp));
                direct || self.acyclic_pointer_target_inner(map, key, in_prime, env, depth + 1).is_some()
            }
        }
    }

    /// When `arg` is a pointer read from an already-allocated slot of an acyclic
    /// write-once map `map` (`map[r].f` with `f \in fact.fields`, or `map[r]`
    /// for a direct-pointer map) whose value stays within `fact.dom_shape`,
    /// return the permanent upper-bound shape of `map[arg]` (and prove
    /// `arg \in DOMAIN map` even in `PartialDomain` mode).
    pub(super) fn acyclic_pointer_target(&self, map: &Expr, arg: &Expr, in_prime: bool, env: &CheckEnv) -> Option<Shape> {
        self.acyclic_pointer_target_inner(map, arg, in_prime, env, 0)
    }

    fn acyclic_pointer_target_inner(&self, map: &Expr, arg: &Expr, in_prime: bool, env: &CheckEnv, depth: usize) -> Option<Shape> {
        if depth > 8 || self.acyclic_maps.is_empty() {
            return None;
        }
        let fact = self.find_acyclic_map(map)?;
        let (src_key, target_sh) = match map_dag::peel_field_chain(arg) {
            Some((base, path)) => {
                let ExprKind::FnApp { func, args } = &*base.kind else { return None };
                if args.len() != 1 || !expr_alpha_eq(func, in_prime, map, in_prime) || !fact.fields.contains(&path) {
                    return None;
                }
                (&args[0], fact.field_target_shapes.get(&path)?)
            }
            None => match &*arg.kind {
                ExprKind::FnApp { func, args } if args.len() == 1 && fact.direct_ptr => {
                    if !expr_alpha_eq(func, in_prime, map, in_prime) {
                        return None;
                    }
                    (&args[0], fact.direct_target_shape.as_ref()?)
                }
                _ => return None,
            },
        };
        if !self.is_acyclic_slot_allocated(map, src_key, in_prime, env, fact, depth + 1) {
            return None;
        }
        let mut steps = 2000;
        let arg_sh = self.infer_expr(arg, in_prime, &self.var_shapes, env, &mut steps);
        if matches!(arg_sh, Shape::Top) || !shape_leq(&arg_sh, &fact.dom_shape) {
            return None;
        }
        Some(target_sh.clone())
    }

    pub(crate) fn set_threshold_counters(&mut self, counters: BTreeSet<VarId>) {
        self.threshold_counters = counters;
    }

    /// Check complete observations, constraints, action predicates, value-position expressions
    /// in `Init`/`Next`, and runtime orbit-canonicalizer comparability of all retained state variables.
    pub(crate) fn check_all_with_spec(&self, init_norm: &Expr, next_norm: &Expr, spec: super::CheckSpec<'_>, omitted: &[VarId]) -> bool {
        self.check_all_with_spec_mode(init_norm, next_norm, spec, omitted, false, None)
    }

    /// Error-equivariant partial variant of [`Self::check_all_with_spec`] targeting
    /// `EquivRule.PartialModel`: keeps state-variable comparability, set-cardinality
    /// safety, exhaustive `CASE` without `OTHER`, key-free `CHOOSE` domains, and
    /// strict totality inside moved-key quantifiers/comprehensions, while permitting
    /// error-equivariant partial operations and unbounded recursion on key-free control paths.
    ///
    /// Returns the recorded [`InitEvalPlan`] for `init_norm` on success so lowering
    /// consumes the exact enumerative-vs-predicate decisions validated here.
    pub(crate) fn check_all_error_equiv_with_spec(
        &self,
        init_norm: &Expr,
        next_norm: &Expr,
        spec: super::CheckSpec<'_>,
        omitted: &[VarId],
    ) -> Option<InitEvalPlan> {
        let mut init_plan = InitEvalPlan::ActionLeaf;
        self.check_all_with_spec_mode(init_norm, next_norm, spec, omitted, true, Some(&mut init_plan)).then_some(init_plan)
    }

    fn check_all_with_spec_mode(
        &self,
        init_norm: &Expr,
        next_norm: &Expr,
        spec: super::CheckSpec<'_>,
        omitted: &[VarId],
        partial_key_free: bool,
        init_plan: Option<&mut InitEvalPlan>,
    ) -> bool {
        // Runtime orbit canonicalization compares `state` with `π(state)` across all
        // retained state variables; every retained variable must therefore be self-comparable
        // and have safe <= i32::MAX set cardinality bounds.
        for (i, shape) in self.var_shapes.iter().enumerate() {
            if !omitted.contains(&VarId(i as u32))
                && (!shape_self_comparable(shape)
                    || !shape_has_safe_set_cards(shape, self.groups)
                    || (self.has_str_groups() && shape_has_unbounded_str(shape)))
            {
                return false;
            }
        }
        let obs_env = if partial_key_free { CheckEnv::partial_default() } else { CheckEnv::default() };
        for obs in spec.all_state_preds() {
            if !self.check_form_total(obs, false, false, &obs_env) {
                return false;
            }
        }
        for act in spec.action_constraints.iter().chain(spec.action_props.iter()) {
            if !self.check_form_total(act, true, false, &obs_env) {
                return false;
            }
        }
        let mut steps = MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        let num_vars = self.program.vars.len();
        let mut init_env = CheckEnv::with_var_tracking_partial(false, partial_key_free);
        let mut init_bound = BTreeSet::new();
        if !self.check_action_formula(init_norm, false, &mut init_env, &mut init_bound, init_plan, &mut steps)
            || !init_env.has_bound_all_vars(num_vars)
        {
            return false;
        }
        let mut next_env = CheckEnv::with_var_tracking_partial(true, partial_key_free);
        let mut next_bound = BTreeSet::new();
        self.check_action_formula(next_norm, true, &mut next_env, &mut next_bound, None, &mut steps)
            && next_env.has_bound_all_vars(num_vars)
    }

    pub(crate) fn check_form_total(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv) -> bool {
        let mut steps = MAX_STEPS;
        self.check_form(e, allow_prime, in_prime, env, &mut steps)
    }

    /// Check an action expression appearing inside `ENABLED(e)`: verifies strict
    /// action-predicate totality on `e`, checks the unwrapped action body with
    /// `check_action_formula` so unenumerable primed memberships such as
    /// `x' \in Nat` fail closed, and verifies that any subscript `sub` of
    /// `<<A>>_sub` / `[A]_sub` only reads primed variables definitely bound by `A`.
    pub(crate) fn check_enabled_action(&self, e: &Expr) -> bool {
        let obs_env = CheckEnv::default();
        if !self.check_form_total(e, true, false, &obs_env) {
            return false;
        }
        let (inner, sub) = match &*e.kind {
            ExprKind::AngleAction { action, sub } | ExprKind::BoxAction { action, sub } => (action, Some(sub)),
            _ => (e, None),
        };
        let mut steps = MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        let mut act_env = CheckEnv::with_var_tracking(true);
        let mut bound = BTreeSet::new();
        if !self.check_action_formula(inner, true, &mut act_env, &mut bound, None, &mut steps) {
            return false;
        }
        sub.is_none_or(|s| self.check_expr(s, true, true, &act_env, &mut steps).is_some())
    }

    /// Action-level `\E` enumerator check: ONLY called in genuine action-enumeration
    /// position (`Next` disjunction/conjunction/action-`\E`), NEVER in Boolean value position.
    pub(crate) fn check_action_quant_safe(&self, e: &Expr, in_prime: bool, env: &CheckEnv) -> bool {
        if in_prime {
            return false;
        }
        let mut steps = MAX_STEPS;
        let mut bound = BTreeSet::new();
        let mut local_env = env.clone();
        self.check_action_formula(e, true, &mut local_env, &mut bound, None, &mut steps)
    }

    pub(crate) fn check_quant_domains_strict(&self, bounds: &[Bound], allow_prime: bool, in_prime: bool, env: &CheckEnv) -> bool {
        let mut strict_env = env.clone();
        strict_env.partial_key_free = false;
        let mut steps = MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        bounds.iter().all(|b| self.check_quant_domain(&b.set, allow_prime, in_prime, &strict_env, &mut steps).is_some())
    }

    pub(crate) fn is_definitely_seq(&self, e: &Expr, in_prime: bool, env: &CheckEnv) -> bool {
        let mut steps = MAX_STEPS;
        let s = self.infer_expr(e, in_prime, &self.var_shapes, env, &mut steps);
        is_seq_shape(&s)
    }

    /// Infer the `@` shape for each update in an `EXCEPT` expression so lowering
    /// can query `is_definitely_seq(@)` and related predicates inside update RHSs.
    pub(crate) fn except_at_shapes(&self, base: &Expr, updates: &[(Vec<ExceptKey>, Expr)], in_prime: bool, env: &CheckEnv) -> Vec<Shape> {
        let mut steps = MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        let mut cur = self.infer_expr(base, in_prime, &self.var_shapes, env, &mut steps);
        let mut out = Vec::with_capacity(updates.len());
        for (ui, (path, rhs)) in updates.iter().enumerate() {
            let old_at = except_old_at_shape(base, &cur, path, in_prime, env, ui == 0);
            let mut rhs_env = env.clone();
            rhs_env.enter_except_rhs(old_at.clone());
            let val = self.infer_expr(rhs, in_prime, &self.var_shapes, &rhs_env, &mut steps);
            cur = apply_except_shape(&cur, path, &val);
            out.push(old_at);
        }
        out
    }

    /// Infer the accumulator and item shapes for a sequence fold body during lowering.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn seq_fold_body_shapes(
        &self,
        op_lam: &Expr,
        base: &Expr,
        seq: &Expr,
        on_domain: bool,
        acc_first: bool,
        in_prime: bool,
        env: &CheckEnv,
    ) -> (Shape, Shape) {
        let mut steps = MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        let seq_shape = self.infer_expr(seq, in_prime, &self.var_shapes, env, &mut steps);
        let item_shape = if on_domain {
            match seq_elem_bounds(&seq_shape) {
                Some((_, _, Some(hi))) if hi <= MAX_I32_U32 => {
                    if hi == 0 {
                        Shape::Bottom
                    } else {
                        Shape::Int(Some((1, hi as i32)))
                    }
                }
                _ => Shape::Int(None),
            }
        } else {
            seq_elem_bounds(&seq_shape).map_or(Shape::Top, |(e, _, _)| e)
        };
        let acc_shape = self.infer_seq_fold_shape(op_lam, base, seq, on_domain, acc_first, in_prime, &self.var_shapes, env, &mut steps);
        (acc_shape, item_shape)
    }

    pub(crate) fn apply_positive_fact(&self, cond: &Expr, in_prime: bool, env: &mut CheckEnv) {
        self.apply_fact(cond, true, in_prime, env);
    }

    pub(crate) fn apply_negative_fact(&self, cond: &Expr, in_prime: bool, env: &mut CheckEnv) {
        self.apply_fact(cond, false, in_prime, env);
    }

    pub(crate) fn bound_elem_info(&self, set: &Expr, in_prime: bool, env: &CheckEnv) -> (Shape, Option<(Expr, bool)>) {
        let mut steps = MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        let origin = self.dom_origin_of_set(set, in_prime, env);
        let elem = self.set_elem_shape(set, in_prime, env, &mut steps);
        (elem, origin)
    }

    pub(crate) fn bag_dom_shape(&self, bag: &Expr, in_prime: bool, env: &CheckEnv) -> Shape {
        let mut steps = MAX_STEPS;
        let sb = self.infer_expr(bag, in_prime, &self.var_shapes, env, &mut steps);
        bags::bag_fn_info(&sb).map_or(Shape::Top, |(dom, _, _)| dom)
    }

    pub(crate) fn prove_tuple_set_arity(&self, set: &Expr, arity: usize, in_prime: bool, env: &CheckEnv) -> Option<Vec<Shape>> {
        let mut steps = MAX_STEPS;
        let elem = self.set_elem_shape(set, in_prime, env, &mut steps);
        extract_exact_tuple_arity(&elem, arity)
    }

    pub(crate) fn check_expr_total_shape(&self, e: &Expr, env: &CheckEnv) -> Option<Shape> {
        self.check_expr_total_shape_with_prime(e, false, env)
    }

    pub(crate) fn check_expr_total_shape_with_prime(&self, e: &Expr, allow_prime: bool, env: &CheckEnv) -> Option<Shape> {
        let mut steps = MAX_STEPS;
        self.check_expr(e, allow_prime, false, env, &mut steps)
    }

    pub(crate) fn set_elem_of(&self, s: &Shape) -> Option<Shape> {
        set_elem_of_shape(s)
    }

    pub(crate) fn var_elem_shape(&self, v: VarId) -> Option<Shape> {
        set_elem_of_shape(self.var_shapes.get(v.idx())?)
    }

    pub(crate) fn group_key_shape(&self, mask: GroupMask) -> Shape {
        let mut model_mask: GroupMask = 0;
        let mut str_mask: GroupMask = 0;
        let mut int_mask: GroupMask = 0;
        let mut mv_type: Option<MvType> = None;
        for (gi, g) in self.groups.iter().enumerate() {
            let bit = 1u16 << gi;
            if (mask & bit) != 0 {
                match g.kind {
                    SymGroupKind::Model => {
                        model_mask |= bit;
                        for k in &g.keys {
                            let kt = MvType::of_name(k);
                            mv_type = Some(mv_type.map_or(kt, |acc| acc.join(kt)));
                        }
                    }
                    SymGroupKind::Str => {
                        str_mask |= bit;
                    }
                    SymGroupKind::Int => {
                        int_mask |= bit;
                    }
                }
            }
        }
        if int_mask != 0 {
            if model_mask != 0 || str_mask != 0 || int_mask.count_ones() != 1 {
                return Shape::Top;
            }
            return Shape::IntKey { groups: int_mask };
        }
        match (model_mask != 0, str_mask != 0) {
            (true, false) => {
                Shape::Model { groups: model_mask, mv_type: mv_type.unwrap_or(MvType::Unknown), unmoved: Some(Shape::empty_str_set()) }
            }
            (false, true) => Shape::Str { groups: str_mask, unmoved: Some(Shape::empty_str_set()) },
            (true, true) => join_shape(
                &Shape::Model { groups: model_mask, mv_type: mv_type.unwrap_or(MvType::Unknown), unmoved: Some(Shape::empty_str_set()) },
                &Shape::Str { groups: str_mask, unmoved: Some(Shape::empty_str_set()) },
            ),
            (false, false) => Shape::Bottom,
        }
    }

    pub(crate) fn bind_branch_bounds(&self, bounds: &[Bound], env: &mut CheckEnv) -> Option<()> {
        let _scope = self.inference_work.enter(MAX_STEPS);
        for b in bounds {
            let (elem, _) = self.bound_elem_info(&b.set, false, env);
            if self.inference_work.exceeded() {
                return None;
            }
            self.bind_bound_vars_checked(&b.vars, &b.set, elem, false, env)?;
            if self.inference_work.exceeded() {
                return None;
            }
        }
        Some(())
    }

    pub(crate) fn bind_step_bounds(&self, bounds: &[Bound], hints: &HashMap<LocalId, IntBoundHint>) -> Option<CheckEnv> {
        let _scope = self.inference_work.enter(MAX_STEPS);
        let mut env = CheckEnv::default();
        for b in bounds {
            let (elem, _) = self.bound_elem_info(&b.set, false, &env);
            if self.inference_work.exceeded() {
                return None;
            }
            match &b.vars {
                BoundVars::Many(ids) => {
                    for &id in ids {
                        let s = hints.get(&id).map_or_else(|| elem.clone(), |h| tighten_shape_with_hint(&elem, h));
                        self.bind_local_from_set(id, &b.set, s, false, &mut env);
                        if self.inference_work.exceeded() {
                            return None;
                        }
                    }
                }
                BoundVars::Tuple(ids) => {
                    let parts = extract_exact_tuple_arity(&elem, ids.len())?;
                    for (&id, p) in ids.iter().zip(parts) {
                        env.bind_local(id, p, None);
                    }
                }
            }
        }
        Some(env)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tlx_front::cfg::parse_cfg;

    fn raw_subst_map<'a>(program: &Program, cfg: &'a Config) -> BTreeMap<ConstId, ConstInfo<'a>> {
        collect_raw_const_info(program, cfg)
    }

    #[test]
    fn collect_const_info_caches_deep_dag_and_drops_cycles_and_excess_depth() {
        // 30-level acyclic doubling DAG: D_i == C_{i+1} + C_{i+1} (2^29 uncached paths).
        let levels = 30usize;
        let mut tla = String::from("---- MODULE SubstDag ----\nEXTENDS Naturals\nCONSTANT ");
        tla.push_str(&(0..levels).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
        tla.push_str("\nVARIABLE x\n");
        for i in 0..(levels - 1) {
            tla.push_str(&format!("D{i} == C{} + C{}\n", i + 1, i + 1));
        }
        tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", levels - 1));
        let mut cfg_src = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
        for i in 0..levels {
            cfg_src.push_str(&format!("  C{i} <- D{i}\n"));
        }
        let dir = tlx_testkit::TempDir::with_spec("subst-dag", &tla, &cfg_src);
        let program = Program::load(&dir.join("SubstDag.tla"), &[]).unwrap();
        let cfg = parse_cfg(&cfg_src).unwrap();
        let raw = raw_subst_map(&program, &cfg);
        let mut checker = SubstAcyclicity::new(&program, &raw);
        for id in raw.keys().copied() {
            assert!(checker.is_acyclic(id));
        }
        assert!(checker.work_used() < 300, "memoized 30-level DAG should take O(levels) work, got {}", checker.work_used());
        assert_eq!(collect_const_info(&program, &cfg).len(), levels, "all 30 acyclic levels must be retained");

        // Cyclic substitution `A <- DA`, `DA == B`, `B <- DB`, `DB == A` must be dropped.
        let cyc_tla = "---- MODULE SubstCycle ----\nCONSTANT A, B, Good\nVARIABLE x\nDA == B\nDB == A\nDGood == 1\nInit == x = 0\nNext == x' = x\n====\n";
        let cyc_cfg = "INIT Init\nNEXT Next\nCONSTANTS\n  A <- DA\n  B <- DB\n  Good <- DGood\n";
        let dir = tlx_testkit::TempDir::with_spec("subst-cycle", cyc_tla, cyc_cfg);
        let program = Program::load(&dir.join("SubstCycle.tla"), &[]).unwrap();
        let cfg = parse_cfg(cyc_cfg).unwrap();
        let info = collect_const_info(&program, &cfg);
        assert_eq!(info.len(), 1, "only acyclic Good should remain, got {}", info.len());

        // 35-level chain exceeds MAX_SUBST_DEPTH (32): deepest 31 survive, top 4 are dropped.
        let deep = 35usize;
        let mut deep_tla = String::from("---- MODULE SubstDeep ----\nCONSTANT ");
        deep_tla.push_str(&(0..deep).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
        deep_tla.push_str("\nVARIABLE x\n");
        for i in 0..(deep - 1) {
            deep_tla.push_str(&format!("D{i} == C{}\n", i + 1));
        }
        deep_tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", deep - 1));
        let mut deep_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
        for i in 0..deep {
            deep_cfg.push_str(&format!("  C{i} <- D{i}\n"));
        }
        let dir = tlx_testkit::TempDir::with_spec("subst-deep", &deep_tla, &deep_cfg);
        let program = Program::load(&dir.join("SubstDeep.tla"), &[]).unwrap();
        let cfg = parse_cfg(&deep_cfg).unwrap();
        assert_eq!(collect_const_info(&program, &cfg).len(), MAX_SUBST_DEPTH - 1);

        // Long 2,000-level acyclic chain: iterative explicit stack uses O(N) work without
        // stack overflow and preserves the valid MAX_SUBST_DEPTH - 1 shorter suffix.
        let long = 2_000usize;
        let mut long_tla = String::from("---- MODULE SubstLong ----\nCONSTANT ");
        long_tla.push_str(&(0..long).map(|i| format!("C{i}")).collect::<Vec<_>>().join(", "));
        long_tla.push_str("\nVARIABLE x\n");
        for i in 0..(long - 1) {
            long_tla.push_str(&format!("D{i} == C{}\n", i + 1));
        }
        long_tla.push_str(&format!("D{} == 1\nInit == x = 0\nNext == x' = x\n====\n", long - 1));
        let mut long_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
        for i in 0..long {
            long_cfg.push_str(&format!("  C{i} <- D{i}\n"));
        }
        let dir = tlx_testkit::TempDir::with_spec("subst-long", &long_tla, &long_cfg);
        let program = Program::load(&dir.join("SubstLong.tla"), &[]).unwrap();
        let cfg = parse_cfg(&long_cfg).unwrap();
        let raw = raw_subst_map(&program, &cfg);
        let mut checker = SubstAcyclicity::new(&program, &raw);
        let kept = raw.keys().copied().filter(|&id| checker.is_acyclic(id)).count();
        assert_eq!(kept, MAX_SUBST_DEPTH - 1);
        assert!(checker.work_used() < 12_000, "2000-level chain should use linear work, got {}", checker.work_used());
        assert_eq!(collect_const_info(&program, &cfg).len(), MAX_SUBST_DEPTH - 1);
    }

    #[test]
    fn subst_acyclicity_charges_cached_dep_merges_and_cached_height_edges() {
        // 8 leaf constants L0..L7 and 16 constants A0..A15 whose definitions D0..D15
        // all call `Shared` (`<<L0, ..., L7>>`). After D0 scans `Shared` and caches
        // its 8-element dep set + L0..L7 heights, D1..D15 hit cached `def_const_deps`
        // (charging 8 per merge) and cached `heights` (charging 1 per edge).
        let mut tla = String::from("---- MODULE SubstCacheBudget ----\nCONSTANT ");
        let leaves: Vec<String> = (0..8).map(|i| format!("L{i}")).collect();
        let callers: Vec<String> = (0..16).map(|i| format!("A{i}")).collect();
        tla.push_str(&leaves.iter().chain(&callers).cloned().collect::<Vec<_>>().join(", "));
        tla.push_str("\nVARIABLE x\nShared == <<");
        tla.push_str(&leaves.join(", "));
        tla.push_str(">>\n");
        for i in 0..16 {
            tla.push_str(&format!("D{i} == Shared\n"));
        }
        tla.push_str("Init == x = 0\nNext == x' = x\n====\n");
        let mut cfg_src = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
        for l in &leaves {
            cfg_src.push_str(&format!("  {l} = 1\n"));
        }
        for i in 0..16 {
            cfg_src.push_str(&format!("  A{i} <- D{i}\n"));
        }
        let dir = tlx_testkit::TempDir::with_spec("subst-cache-budget", &tla, &cfg_src);
        let program = Program::load(&dir.join("SubstCacheBudget.tla"), &[]).unwrap();
        let cfg = parse_cfg(&cfg_src).unwrap();
        let raw = raw_subst_map(&program, &cfg);

        // Budget 45 suffices to validate `A0` (scanning `Shared`, caching its 8 deps, and
        // caching `L0..L7` heights), then exhausts on subsequent cached merges / cached height edges.
        let mut tight = SubstAcyclicity::with_budget(&program, &raw, 45);
        let a0 = ConstId(8);
        assert!(tight.is_acyclic(a0), "A0 should succeed and populate caches");
        let mut accepted = 1usize;
        for idx in 9..24 {
            if tight.is_acyclic(ConstId(idx)) {
                accepted += 1;
            }
        }
        assert!(accepted < 4, "cached dep merges and cached height edges must consume budget (accepted {accepted}/16)");
        assert_eq!(tight.budget, 0);

        // Sharing `D0` directly across `A0..A15` hits both `deps_of_def` cache and `heights` cache:
        // each `A_i` still charges 1 root + 1 cached `deps_of_def` + 8 cached `heights` edges = 10 work.
        let mut shared_cfg = String::from("INIT Init\nNEXT Next\nCONSTANTS\n");
        for l in &leaves {
            shared_cfg.push_str(&format!("  {l} = 1\n"));
        }
        for i in 0..16 {
            shared_cfg.push_str(&format!("  A{i} <- D0\n"));
        }
        let shared_cfg = parse_cfg(&shared_cfg).unwrap();
        let shared_raw = raw_subst_map(&program, &shared_cfg);
        let mut edge_tight = SubstAcyclicity::with_budget(&program, &shared_raw, 60);
        assert!(edge_tight.is_acyclic(a0));
        let shared_accepted = (9..24).filter(|&idx| edge_tight.is_acyclic(ConstId(idx))).count();
        assert!(shared_accepted < 5, "cached height edges on shared D0 must consume budget (accepted {shared_accepted}/15)");
    }
}

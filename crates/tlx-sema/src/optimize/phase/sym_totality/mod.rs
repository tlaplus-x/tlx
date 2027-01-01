//! Shared, conservative totality & finite-shape gate for all automatic symmetry
//! certificate engines (`equiv_sym`, `choose_sym`, `fresh_alloc_sym`, and
//! composed projection × symmetry certificates).
//!
//! In `tlx`/TLC semantics, short-circuiting over a symmetric key set (`\E`, `\A`,
//! `f = g`, `f # g`, `CHOOSE`) makes any runtime evaluation error order-dependent.
//! This module therefore fails closed unless expressions in observations and
//! value-position Boolean contexts are proved total, 32-bit overflow-free,
//! type-comparable, and finitely enumerable from `Init` and `Next` alone
//! (never assuming checked invariants).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use tlx_front::cfg::Config;

use super::equiv_sym::{GroupInfo, GroupMask, MovedKeys};
use super::sym_norm::{RecOpKind, SymNormalizer};
use super::SymGroupKind;
use crate::{hir::*, Program};

mod bags;
mod check;
mod const_info;
mod env;
mod folds;
mod infer;
mod map_dag;
mod narrow;
mod narrow_util;
mod progress;
mod shape;
#[cfg(test)]
mod tests;

pub(in crate::optimize::phase) use const_info::def_is_pure;
pub use const_info::{cfg_constants_supported, cfg_constants_supported_with_value_defs};
pub(crate) use const_info::{cfg_overrides_or_tables, collect_const_info, ConstInfo};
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
    /// Inductive `(map_var, flag_var) -> (lo, hi)` correlations from `Init`+`Next`.
    flagged_map_bounds: progress::FlaggedMapIntMap,
    /// Inductive write-once DAG acyclicity facts for finite-domain map variables.
    acyclic_maps: Vec<map_dag::AcyclicMapFact>,
    /// Shared work limit for mutually recursive shape inference and guard refinement.
    inference_work: infer::InferenceWork,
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

/// Build a `TotalityChecker` configured for age-projection guarded-filter
/// totality checks (mathematical `clock` comparisons and unbounded sequence
/// lengths) regardless of whether the spec carries `CONSTRAINT` clauses.
pub(crate) fn build_age_totality_checker<'a>(
    program: &'a Program,
    cfg: &'a Config,
    empty_keys: &'a MovedKeys,
    init: &Expr,
    next: &Expr,
    clock: VarId,
) -> Option<TotalityChecker<'a>> {
    let empty_spec = super::CheckSpec::default();
    let (init_norm, next_norm, _, consts, rec_ops) = normalize_for_totality(program, cfg, init, next, empty_spec)?;
    let mut checker = TotalityChecker::with_const_info_and_rec_ops(program, &[], empty_keys, consts, &init_norm, &next_norm, None, rec_ops);
    checker.allow_unbounded_seq_len = true;
    checker.age_clock = Some(clock);
    Some(checker)
}

fn shape_from_atom(atom: &super::domain::Atom) -> Shape {
    use super::domain::Atom;
    match atom {
        Atom::Num(n) => i32::try_from(*n).map_or(Shape::Int(None), |v| Shape::Int(Some((v, v)))),
        Atom::Str(s) => Shape::Str { groups: 0, unmoved: Some(Arc::new([s.clone()].into())) },
        Atom::Bool(_) => Shape::Bool,
        Atom::Model(m) => Shape::Model { groups: 0, mv_type: MvType::of_name(m), unmoved: Some(Arc::new([m.clone()].into())) },
    }
}

fn shape_exact_atom_card(s: &Shape) -> Option<u64> {
    match s {
        Shape::Bottom => Some(0),
        Shape::Bool => Some(2),
        Shape::Int(Some((lo, hi))) if lo <= hi => Some((i64::from(*hi) - i64::from(*lo) + 1) as u64),
        Shape::Str { groups: 0, unmoved: Some(ss) } => Some(ss.len() as u64),
        Shape::Model { groups: 0, unmoved: Some(ms), .. } => Some(ms.len() as u64),
        Shape::Union(ms) => ms.iter().try_fold(0u64, |acc, m| acc.checked_add(shape_exact_atom_card(m)?)),
        _ => None,
    }
}

fn shape_from_domain(dom: &super::domain::Domain) -> Shape {
    use super::domain::Domain;
    match dom {
        Domain::Bottom => Shape::Bottom,
        Domain::Top => Shape::Top,
        Domain::Atoms(atoms) => atoms.iter().fold(Shape::Bottom, |acc, a| join_shape(&acc, &shape_from_atom(a))),
        Domain::Integer(_) => Shape::Int(None),
        Domain::Set(elem) => Shape::Set { elem: Box::new(shape_from_domain(elem)), finite: false, max_card: None },
        Domain::Seq(elem) => Shape::Seq { elem: Box::new(shape_from_domain(elem)), min_len: 0, max_len: None },
        Domain::Record(fs) => Shape::Record(Arc::new(fs.iter().map(|(k, v)| (k.clone(), shape_from_domain(v))).collect())),
        Domain::Records(rs) => rs.iter().fold(Shape::Bottom, |acc, r| {
            let rec = Shape::Record(Arc::new(r.iter().map(|(k, v)| (k.clone(), shape_from_domain(v))).collect()));
            join_shape(&acc, &rec)
        }),
        Domain::Function(ks, r) => {
            let dom_shape = shape_from_domain(&Domain::Atoms(ks.clone()));
            let exact_dom = shape_exact_atom_card(&dom_shape) == Some(ks.len() as u64);
            Shape::Func {
                dom: Box::new(dom_shape),
                exact_dom,
                range: Box::new(shape_from_domain(r)),
                max_dom: u32::try_from(ks.len()).ok(),
            }
        }
        Domain::Mapping(r) => {
            Shape::Func { dom: Box::new(Shape::Top), exact_dom: false, range: Box::new(shape_from_domain(r)), max_dom: None }
        }
    }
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
) -> Option<TotalityChecker<'a>> {
    if cfg_overrides_or_tables(program, cfg) {
        return None;
    }
    let consts = collect_const_info(program, cfg);
    let checker = TotalityChecker::with_const_info(program, groups, all_keys, consts, init_norm, next_norm, Some(fold_vars));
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
            flagged_map_bounds: BTreeMap::new(),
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

    /// Like [`Self::extract_var_layouts`], but requires layout extraction to
    /// succeed only on `retained` variables (used by `ErasedEquivCertificate`
    /// where omitted variables are erased before symmetry acts and may carry
    /// heterogeneous unions such as `Bool ∪ [IntKey -> ...]`).
    pub(crate) fn extract_var_layouts_for_retained(&self, retained: &[VarId]) -> Option<Vec<super::ScalarsetLayout>> {
        let mut out = Vec::with_capacity(self.var_shapes.len());
        for (i, shape) in self.var_shapes.iter().enumerate() {
            let vid = VarId(i as u32);
            if retained.contains(&vid) {
                out.push(shape_to_scalarset_layout(shape)?);
            } else {
                out.push(shape_to_scalarset_layout(shape).unwrap_or(super::ScalarsetLayout::Plain));
            }
        }
        Some(out)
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

    pub(crate) fn set_var_shape(&mut self, var: VarId, shape: Shape) {
        if let Some(slot) = self.var_shapes.get_mut(var.idx()) {
            *slot = shape;
        }
    }

    /// Check complete observations, constraints, action predicates, value-position expressions
    /// in `Init`/`Next`, and runtime orbit-canonicalizer comparability of all retained state variables.
    pub(crate) fn check_all_with_spec(&self, init_norm: &Expr, next_norm: &Expr, spec: super::CheckSpec<'_>, omitted: &[VarId]) -> bool {
        self.check_all_with_spec_mode(init_norm, next_norm, spec, omitted, false, false, None)
    }

    /// Like [`Self::check_all_with_spec`], when `init_norm` and `next_norm`
    /// have already been rewritten to drop `omitted` variables (used by
    /// `GeneratedSequentialSymmetry` after upstream `DerivedState`/`Erasure`).
    pub(crate) fn check_all_retained_with_spec(
        &self,
        init_norm: &Expr,
        next_norm: &Expr,
        spec: super::CheckSpec<'_>,
        omitted: &[VarId],
    ) -> bool {
        self.check_all_with_spec_mode(init_norm, next_norm, spec, omitted, false, true, None)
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
        self.check_all_with_spec_mode(init_norm, next_norm, spec, omitted, true, false, Some(&mut init_plan)).then_some(init_plan)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_all_with_spec_mode(
        &self,
        init_norm: &Expr,
        next_norm: &Expr,
        spec: super::CheckSpec<'_>,
        omitted: &[VarId],
        partial_key_free: bool,
        allow_omitted_unbound: bool,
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
        let unbound_ok: &[VarId] = if allow_omitted_unbound { omitted } else { &[] };
        let mut init_env = CheckEnv::with_var_tracking_partial(false, partial_key_free);
        let mut init_bound = BTreeSet::new();
        if !self.check_action_formula(init_norm, false, &mut init_env, &mut init_bound, init_plan, &mut steps)
            || !init_env.has_bound_all_vars_except(num_vars, unbound_ok)
        {
            return false;
        }
        let mut next_env = CheckEnv::with_var_tracking_partial(true, partial_key_free);
        let mut next_bound = BTreeSet::new();
        self.check_action_formula(next_norm, true, &mut next_env, &mut next_bound, None, &mut steps)
            && next_env.has_bound_all_vars_except(num_vars, unbound_ok)
    }

    pub(crate) fn check_form_total(&self, e: &Expr, allow_prime: bool, in_prime: bool, env: &CheckEnv) -> bool {
        let mut steps = MAX_STEPS;
        self.check_form(e, allow_prime, in_prime, env, &mut steps)
    }

    /// Check whether a guarded `SetFilter` `{local \in bound.set : pred}` (evaluated
    /// across `keys` by age projection's `Test.select`) is strictly total without
    /// any enclosing `IF`/short-circuit guard, reusing `check_form_total` and
    /// `check_expr_total_shape` with the age clock, bound key shapes, and any
    /// age/history-certified total Boolean reads.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_age_guarded_filter(
        &self,
        bound: &Bound,
        pred: &Expr,
        branch_locals: &super::domain::Locals,
        scope: &[(LocalId, super::domain::Atom)],
        keys: &[super::domain::Atom],
        exact: bool,
        mut is_total_bool_read: impl FnMut(&Expr) -> bool,
    ) -> bool {
        let BoundVars::Many(ids) = &bound.vars else { return false };
        let [local] = ids.as_slice() else { return false };
        let mut env = CheckEnv::default();
        let mut fresh_id = local.0.max(super::max_local(pred)).max(super::max_local(&bound.set));
        for (id, dom) in branch_locals {
            fresh_id = fresh_id.max(id.0);
            env.locals.insert(*id, shape_from_domain(dom));
        }
        for (id, atom) in scope {
            fresh_id = fresh_id.max(id.0);
            env.locals.insert(*id, shape_from_atom(atom));
        }
        let Some(bool_local) = fresh_id.checked_add(1).map(LocalId) else { return false };
        env.locals.insert(bool_local, Shape::Bool);
        fn mask_total_reads(e: &Expr, hole: LocalId, is_total: &mut impl FnMut(&Expr) -> bool) -> Expr {
            if is_total(e) {
                return Expr::new(ExprKind::Local(hole), e.span);
            }
            let mut out = e.clone();
            crate::visit::children_mut(&mut out, &mut |c| *c = mask_total_reads(c, hole, is_total));
            out
        }
        let span = pred.span;
        let bound_set = if exact { bound.set.clone() } else { mask_total_reads(&bound.set, bool_local, &mut is_total_bool_read) };
        let pred = mask_total_reads(pred, bool_local, &mut is_total_bool_read);
        if !exact {
            let mut steps = MAX_STEPS;
            if self.check_enumerable_set(&bound_set, false, false, &env, &mut steps).is_none() {
                return false;
            }
        }
        let check_expr = if exact {
            pred
        } else {
            let member = Expr::new(
                ExprKind::Builtin { op: crate::builtins::Builtin::In, args: vec![Expr::new(ExprKind::Local(*local), span), bound_set] },
                span,
            );
            Expr::new(ExprKind::And(vec![member, pred]), span)
        };
        keys.iter().all(|key| {
            let mut key_env = env.clone();
            key_env.locals.insert(*local, shape_from_atom(key));
            self.check_form_total(&check_expr, false, false, &key_env)
        })
    }

    /// Check an action expression appearing inside `ENABLED(e)` or a
    /// `Next`-covered temporal action atom:
    /// - When `partial_key_free == false`: enforces strict totality across the
    ///   action (zero runtime errors possible for any witness), required for
    ///   short-circuiting `Interp::enabled` unless witness-order independence is
    ///   established separately.
    /// - When `partial_key_free == true`: permits error-equivariant partial
    ///   evaluation (`evalActionP`, including `(A_1 \/ ... \/ A_k) /\ P_primed`),
    ///   valid only for exhaustive `Next`-covered enumeration or deterministic
    ///   single-branch `ENABLED` actions.
    pub(crate) fn check_enabled_action_with_mode(&self, e: &Expr, partial_key_free: bool) -> bool {
        let obs_env = if partial_key_free { CheckEnv::partial_default() } else { CheckEnv::default() };
        if !partial_key_free && !self.check_form_total(e, true, false, &obs_env) {
            return false;
        }
        let (inner, sub) = match &*e.kind {
            ExprKind::AngleAction { action, sub } | ExprKind::BoxAction { action, sub } => (action, Some(sub)),
            _ => (e, None),
        };
        let mut steps = MAX_STEPS;
        let _scope = self.inference_work.enter(steps);
        let mut act_env = CheckEnv::with_var_tracking_partial(true, partial_key_free);
        let mut bound = BTreeSet::new();
        if !self.check_action_formula(inner, true, &mut act_env, &mut bound, None, &mut steps) {
            return false;
        }
        let Some(s) = sub else {
            return true;
        };
        // Even when `inner` is covered by exhaustive `Next` enumeration (partial mode),
        // `Next` never evaluates `sub'` on candidate witnesses that `Next`'s post-filter
        // discards, and `LNAction` evaluates `sub'` on every `Next` edge before `inner`.
        // Require strict totality (and comparability + safe set cardinalities) for `sub`
        // across both all candidate witnesses of `inner` (`strict_act_env`) and arbitrary
        // reachable/successor states (`strict_obs_env`).
        let strict_obs_env = CheckEnv::default();
        let mut strict_act_env = act_env.clone();
        strict_act_env.partial_key_free = false;
        let Some(s0) = self.check_expr(s, true, false, &strict_obs_env, &mut steps) else {
            return false;
        };
        let Some(s1_act) = self.check_expr(s, true, true, &strict_act_env, &mut steps) else {
            return false;
        };
        let Some(s1_global) = self.check_expr(s, true, true, &strict_obs_env, &mut steps) else {
            return false;
        };
        shapes_comparable(&s0, &s1_act)
            && shapes_comparable(&s0, &s1_global)
            && shape_has_safe_set_cards(&s0, self.groups)
            && shape_has_safe_set_cards(&s1_act, self.groups)
            && shape_has_safe_set_cards(&s1_global, self.groups)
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
            let old_at = self.except_old_at_shape_with_flags(base, &cur, path, in_prime, env, ui == 0);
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

    pub(crate) fn set_allow_unbounded_seq_len(&mut self, allow: bool) {
        self.allow_unbounded_seq_len = allow;
    }

    /// Bind a quantifier/comprehension `Bound` into `env` using inferred element
    /// shape and exact domain origins.
    pub(crate) fn bind_bound_into_env(&self, b: &Bound, in_prime: bool, env: &mut CheckEnv) -> bool {
        let _scope = self.inference_work.enter(MAX_STEPS);
        let (elem, _) = self.bound_elem_info(&b.set, in_prime, env);
        if self.inference_work.exceeded() {
            return false;
        }
        self.bind_bound_vars_checked(&b.vars, &b.set, elem, in_prime, env).is_some() && !self.inference_work.exceeded()
    }

    /// Tighten a certified finite message-buffer variable's `max_card` override
    /// in `env` without widening its element shape (so sparse large-integer atom
    /// domains stay enumerable while checked arithmetic overflow still fires).
    pub(crate) fn tighten_buf_var_max_card(&self, buf_var: VarId, max_card: u32, env: &mut CheckEnv) {
        let Some(base) = self.var_shapes.get(buf_var.idx()) else { return };
        let tightened = match base {
            Shape::Set { elem, finite: true, max_card: prev } => {
                Shape::Set { elem: elem.clone(), finite: true, max_card: tighten_card(*prev, Some(max_card)) }
            }
            Shape::Func { dom, exact_dom, range, max_dom } => match &**range {
                Shape::Set { elem, finite: true, max_card: prev } => Shape::Func {
                    dom: dom.clone(),
                    exact_dom: *exact_dom,
                    range: Box::new(Shape::Set { elem: elem.clone(), finite: true, max_card: tighten_card(*prev, Some(max_card)) }),
                    max_dom: *max_dom,
                },
                _ => return,
            },
            _ => return,
        };
        env.bind_var_override(buf_var, false, tightened.clone());
        env.bind_var_override(buf_var, true, tightened);
    }

    /// Element shape of a scalar (`Set`) or process-indexed (`Func -> Set`) buffer variable.
    pub(crate) fn var_buf_elem_shape(&self, buf_var: VarId) -> Option<Shape> {
        match self.var_shapes.get(buf_var.idx())? {
            Shape::Set { elem, .. } => Some((**elem).clone()),
            Shape::Func { range, .. } => set_elem_of_shape(range),
            _ => None,
        }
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

    pub(super) fn flagged_map_entry_shape(&self, func: &Expr, key: &Expr, in_prime: bool, env: &CheckEnv) -> Option<Shape> {
        let ExprKind::Var(mv) = &*func.kind else { return None };
        if in_prime || self.flagged_map_bounds.is_empty() {
            return None;
        }
        let mut out: Option<(i32, i32)> = None;
        for (&(m, fv), &(lo, hi)) in &self.flagged_map_bounds {
            if m != *mv {
                continue;
            }
            let flagged = progress::choose_expr_proves_flag(key, fv)
                || env
                    .proven_members
                    .iter()
                    .any(|(e, s, p)| !*p && expr_alpha_eq(e, false, key, false) && progress::set_expr_proves_flag(s, fv))
                || env.positive_facts.iter().any(|(f, p)| !*p && progress::expr_proves_bool_map(f, fv, key, true));
            if flagged {
                out = Some(out.map_or((lo, hi), |(alo, ahi)| (alo.max(lo), ahi.min(hi))));
            }
        }
        out.map(|(lo, hi)| if lo <= hi { Shape::Int(Some((lo, hi))) } else { Shape::Bottom })
    }

    pub(super) fn refine_flagged_fn_app(&self, func: &Expr, args: &[Expr], in_prime: bool, env: &CheckEnv, shape: Shape) -> Shape {
        if let [key] = args {
            if let Some(fsh) = self.flagged_map_entry_shape(func, key, in_prime, env) {
                return narrow_shape(&shape, &fsh);
            }
        }
        shape
    }

    pub(super) fn except_old_at_shape_with_flags(
        &self,
        base: &Expr,
        cur: &Shape,
        path: &[ExceptKey],
        in_prime: bool,
        env: &CheckEnv,
        unmodified: bool,
    ) -> Shape {
        let out = except_old_at_shape(base, cur, path, in_prime, env, unmodified);
        if unmodified {
            if let Some((ExceptKey::Index(ixs), rest)) = path.split_first() {
                if let [key] = ixs.as_slice() {
                    if let Some(fsh) = self.flagged_map_entry_shape(base, key, in_prime, env) {
                        return narrow_shape(&out, &lookup_except_path(&fsh, rest));
                    }
                }
            }
        }
        out
    }

    pub(crate) fn bind_local_from_set_env(&self, id: LocalId, set: &Expr, elem: Shape, env: &mut CheckEnv) {
        let _scope = self.inference_work.enter(MAX_STEPS);
        self.bind_local_from_set(id, set, elem, false, env);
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
}

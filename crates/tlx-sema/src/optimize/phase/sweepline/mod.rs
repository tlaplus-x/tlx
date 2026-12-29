//! Automatic synthesis and Lean 4 certification of zero-regress monotonic
//! sweep-line progress measures (`SweepLineCertificate.lean`).
//!
//! Reuses `phase::action_dep` (`SlotLayout`, `ActionFootprint`, `SlotEffect`)
//! and `phase::nonneg` (`init_establishes_nonneg_path`, `init_establishes_func`)
//! as the single semantic owners (`CODE-08`), emitting a standalone Lean 4
//! `GeneratedSweepLine` certificate proving `progress_monotone`,
//! `no_regress_reachable`, `stratum_closed_unreachable`, and
//! `progress_orbit_invariant` over `System` and `ConstrainedSystem`.

mod analyze;
mod output;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config};

use crate::builtins::Builtin as B;
use crate::hir::{BoundVars, ExceptKey, Expr, ExprKind, LocalId, VarId};
use crate::Program;

use super::action_dep::{normalize_actions, NormalizedAction};
use super::confluence::ConfluenceActionInput;
use super::const_eval::eval_const_exact_set;
use super::domain::{Atom, Domains};
use super::hir_util::is_supported_normalized_hir;
use super::spec::{CheckSpec, ProofCertKind, ScalarsetLayout, SymGroup};
use super::sym_norm::SymNormalizer;
use super::{branches, branches_with_if, cfg_constants_supported, ConstOracle, EvalCtx};

/// Maximum number of pre-split ground actions analyzed individually before
/// falling back to the unsplit `Next` formula.
const MAX_SWEEPLINE_ACTIONS: usize = 256;

/// One certified monotonic non-negative progress component `m_j(s) >= 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProgressTerm {
    /// Inductively non-negative scalar integer variable `v`.
    ScalarVar { var: VarId },
    /// Inductively non-negative integer field `v.field` of a fixed-schema record variable.
    RecordField { var: VarId, field: Arc<str> },
    /// Inductively non-negative integer entry `v[key]` of a fixed-domain map
    /// (emitted only when `key` is fixed by every active symmetry generator).
    MapKey { var: VarId, key: CfgValue },
    /// Sum of inductively non-negative integer entries across all keys of a
    /// fixed-domain 1D (`depth == 1`) or 2D (`depth == 2`) map variable `v`.
    MapSum { var: VarId, depth: u8 },
    /// Sum of an inductively non-negative integer record field across all keys
    /// of a fixed-domain 1D (`depth == 1`) or 2D (`depth == 2`) map of records `v`.
    MapRecordFieldSum { var: VarId, field: Arc<str>, depth: u8 },
    /// Cardinality `|v|` of a monotone append-only set variable (`map_depth == 0`)
    /// or sum of cardinalities across a 1D/2D fixed-domain map of sets
    /// (`map_depth == 1 | 2`).
    SetCard { var: VarId, map_depth: u8 },
    /// Domain cardinality `|DOMAIN v|` of a function or bag variable whose
    /// domain grows monotonically (`@@`, `DOMAIN v \cup S`, `BagCup`, `BagUnion`).
    FuncDomCard { var: VarId },
}

/// Compact certified zero-regress progress measure `Ψ(s) = min(u32::MAX, Σ m_j(s))`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgressPlan {
    pub terms: Vec<ProgressTerm>,
    /// Human-readable term descriptions for the `Optimizations:` banner and
    /// `-stats json` (parallel to `terms`).
    pub descriptions: Vec<String>,
}

/// Result of synthesizing and Lean-certifying a zero-regress sweep-line progress measure.
#[derive(Clone, Debug)]
pub struct SweepLinePlan {
    pub progress: ProgressPlan,
    pub certificate: String,
    pub cert_kind: ProofCertKind,
}

/// Active symmetry group context supplied when synthesizing a `G`-invariant
/// progress measure.
#[derive(Clone, Debug, Default)]
pub struct SweepLineSymContext {
    /// Certified full permutation groups (`Model`, `Str`, `Int`).
    pub groups: Vec<SymGroup>,
    /// Explicit atom-level permutation generators (for constant-stabilizing
    /// subgroups or explicit symmetry groups). Each entry lists `(a, pi(a))`.
    pub extra_generators: Vec<Vec<(CfgValue, CfgValue)>>,
    /// Per-variable `Int`-scalarset layouts when any `SymGroupKind::Int` group
    /// is active (`None` means no `Int` positions permute).
    pub var_layouts: Option<Vec<ScalarsetLayout>>,
}

/// Per-level domain-coverage requirement extracted from a `FnConstruct` `VIEW`.
#[derive(Clone, Debug)]
pub enum MapDomainGuard {
    /// Bound set is literally `DOMAIN v` (depth 0) or `DOMAIN v[l0]` (depth 1),
    /// unconditionally covering every key of the map at that depth.
    FullDomain,
    /// Constant set expression `D`; verified via `eval_const_exact_set` to be a
    /// superset of the map's inferred `SlotTree` domain at that depth.
    SetExpr(Expr),
}

/// Projection-compatibility filter restricting candidate progress terms to
/// components that factor identically through any active `VIEW` projection.
#[derive(Clone, Debug, Default)]
pub struct SweepLineFilter {
    /// When `Some(vars)`, only variables in `vars` may contribute whole-variable
    /// or map-sum progress terms.
    pub allowed_vars: Option<BTreeSet<VarId>>,
    /// Top-level scalar record fields retained verbatim in a `VIEW`
    /// (`[..., f |-> v.f, ...]`), allowing `ProgressTerm::RecordField`.
    pub allowed_record_fields: BTreeSet<(VarId, Arc<str>)>,
    /// Top-level scalar record `PhaseField` views (`[v EXCEPT !.dead = ...]`),
    /// mapping `v` to masked fields; every other field is retained verbatim.
    pub except_masked_record_fields: BTreeMap<VarId, BTreeSet<Arc<str>>>,
    /// Map-of-records `(var, field, depth)` entries retained verbatim inside a
    /// 1D/2D `FnConstruct` `Record` view (`[i \in D |-> [..., f |-> v[i].f, ...]]`
    /// and 2D nested equivalents), paired with per-level domain guards.
    pub allowed_map_fields: BTreeMap<(VarId, Arc<str>, u8), Vec<Vec<MapDomainGuard>>>,
    /// Map-of-records `PhaseField` views (`[i \in D |-> [v[i] EXCEPT !.dead = ...]]`
    /// and 2D nested equivalents), storing per-level domain guards and masked
    /// field sets; every unmasked field of `v` at `depth` is retained verbatim.
    pub except_masked_map_fields: BTreeMap<(VarId, u8), Vec<(Vec<MapDomainGuard>, BTreeSet<Arc<str>>)>>,
}

impl SweepLineFilter {
    /// Extract the exact projection-compatibility filter for an installed `VIEW`
    /// so every term in `Ψ` factors identically through `VIEW` and stratum
    /// eviction never re-explores states collapsed by a certified projection.
    pub fn from_view(view: Option<&Expr>, retains_all: bool) -> Self {
        let Some(view) = view else {
            return Self::default();
        };
        if retains_all {
            return Self::default();
        }
        let mut filter = Self { allowed_vars: Some(BTreeSet::new()), ..Self::default() };
        collect_view_parts(view, &mut filter);
        filter
    }

    pub(super) fn allows_var(&self, var: VarId) -> bool {
        self.allowed_vars.as_ref().is_none_or(|set| set.contains(&var))
    }

    pub(super) fn allows_record_field(&self, var: VarId, field: &Arc<str>) -> bool {
        self.allows_var(var)
            || self.allowed_record_fields.contains(&(var, field.clone()))
            || self.except_masked_record_fields.get(&var).is_some_and(|masked| !masked.contains(field))
    }

    pub(super) fn allows_map_field(
        &self,
        var: VarId,
        field: &Arc<str>,
        depth: u8,
        level_keys: &[BTreeSet<Atom>],
        ctx: EvalCtx<'_>,
    ) -> bool {
        if self.allows_var(var) {
            return true;
        }
        let guards_cover = |guards: &[MapDomainGuard]| {
            guards.len() == level_keys.len()
                && guards.iter().zip(level_keys).all(|(g, keys)| match g {
                    MapDomainGuard::FullDomain => true,
                    MapDomainGuard::SetExpr(set_expr) => {
                        eval_const_exact_set(ctx, set_expr, &BTreeMap::new()).is_some_and(|dom| keys.is_subset(&dom))
                    }
                })
        };
        if self.allowed_map_fields.get(&(var, field.clone(), depth)).is_some_and(|gs| gs.iter().any(|g| guards_cover(g))) {
            return true;
        }
        self.except_masked_map_fields
            .get(&(var, depth))
            .is_some_and(|rules| rules.iter().any(|(guards, masked)| !masked.contains(field) && guards_cover(guards)))
    }
}

fn match_indexed_var(expr: &Expr, locals: &[LocalId]) -> Option<VarId> {
    let Some((&last, prefix)) = locals.split_last() else {
        return match &*expr.kind {
            ExprKind::Var(v) => Some(*v),
            _ => None,
        };
    };
    let ExprKind::FnApp { func, args } = &*expr.kind else { return None };
    if args.len() != 1 || !matches!(&*args[0].kind, ExprKind::Local(l) if *l == last) {
        return None;
    }
    match_indexed_var(func, prefix)
}

fn domain_guards_for_layers(layers: &[(LocalId, &Expr)], var: VarId) -> Vec<MapDomainGuard> {
    let mut prior = Vec::with_capacity(layers.len());
    let mut guards = Vec::with_capacity(layers.len());
    for &(lid, set_expr) in layers {
        let is_full_dom = matches!(
            &*set_expr.kind,
            ExprKind::Builtin { op: B::Domain, args } if args.len() == 1 && match_indexed_var(&args[0], &prior) == Some(var)
        );
        guards.push(if is_full_dom { MapDomainGuard::FullDomain } else { MapDomainGuard::SetExpr(set_expr.clone()) });
        prior.push(lid);
    }
    guards
}

fn except_masked_fields(updates: &[(Vec<ExceptKey>, Expr)]) -> Option<BTreeSet<Arc<str>>> {
    let mut masked = BTreeSet::new();
    for (path, _) in updates {
        if path.len() != 1 {
            return None;
        }
        let ExceptKey::Field(f) = &path[0] else { return None };
        masked.insert(f.clone());
    }
    Some(masked)
}

fn collect_view_parts(expr: &Expr, filter: &mut SweepLineFilter) {
    match &*expr.kind {
        ExprKind::Var(v) => {
            if let Some(vars) = &mut filter.allowed_vars {
                vars.insert(*v);
            }
        }
        ExprKind::Tuple(es) => {
            for e in es {
                collect_view_parts(e, filter);
            }
        }
        ExprKind::Field { record, field } => {
            if let ExprKind::Var(v) = &*record.kind {
                filter.allowed_record_fields.insert((*v, field.clone()));
            }
        }
        ExprKind::Record(fields) => {
            for (_, fexpr) in fields {
                collect_view_parts(fexpr, filter);
            }
        }
        ExprKind::Except { base, updates } => {
            if let (ExprKind::Var(v), Some(masked)) = (&*base.kind, except_masked_fields(updates)) {
                filter.except_masked_record_fields.entry(*v).and_modify(|prev| prev.retain(|f| masked.contains(f))).or_insert(masked);
            }
        }
        ExprKind::FnConstruct { .. } => {
            let mut layers: Vec<(LocalId, &Expr)> = Vec::new();
            let mut cur = expr;
            while layers.len() < 2 {
                let ExprKind::FnConstruct { bounds, body } = &*cur.kind else { break };
                if bounds.len() != 1 {
                    return;
                }
                let BoundVars::Many(ls) = &bounds[0].vars else { return };
                if ls.len() != 1 {
                    return;
                }
                layers.push((ls[0], &bounds[0].set));
                cur = body;
            }
            let Ok(depth) = u8::try_from(layers.len()) else { return };
            if depth == 0 {
                return;
            }
            let locals: Vec<LocalId> = layers.iter().map(|&(l, _)| l).collect();
            match &*cur.kind {
                ExprKind::Record(fields) => {
                    for (_, fexpr) in fields {
                        if let ExprKind::Field { record, field } = &*fexpr.kind {
                            if let Some(v) = match_indexed_var(record, &locals) {
                                let guards = domain_guards_for_layers(&layers, v);
                                filter.allowed_map_fields.entry((v, field.clone(), depth)).or_default().push(guards);
                            }
                        }
                    }
                }
                ExprKind::Except { base, updates } => {
                    if let (Some(v), Some(masked)) = (match_indexed_var(base, &locals), except_masked_fields(updates)) {
                        let guards = domain_guards_for_layers(&layers, v);
                        filter.except_masked_map_fields.entry((v, depth)).or_default().push((guards, masked));
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
}

/// Synthesize and Lean-certify a zero-regress monotonic progress measure
/// `Ψ(s) = min(u32::MAX, Σ m_j(s))` for safety checking (both unconstrained
/// `System` and constrained `ConstrainedSystem`), optionally `G`-invariant
/// under `sym` and projection-compatible under `filter`.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_progress_plan(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    actions: &[ConfluenceActionInput],
    spec: CheckSpec<'_>,
    sym: &SweepLineSymContext,
    filter: &SweepLineFilter,
    oracle: Option<&dyn ConstOracle>,
) -> Option<SweepLinePlan> {
    if program.vars.is_empty() {
        return None;
    }
    if !cfg_constants_supported(program, cfg) {
        return None;
    }
    if !spec_checks_are_pure(program, cfg, spec) {
        return None;
    }

    let mut expand = SymNormalizer::for_phase_with_config(program, cfg);
    let init_norm = expand.normalize(init)?;
    let next_norm = expand.normalize(next)?;
    if !is_supported_normalized_hir(&init_norm) || !is_supported_normalized_hir(&next_norm) {
        return None;
    }

    let norm_actions = build_normalized_actions(&mut expand, &next_norm, actions);
    if norm_actions.is_empty() || !norm_actions.iter().all(|a| is_supported_normalized_hir(&a.expr)) {
        return None;
    }

    let init_branches = branches_with_if(&init_norm).or_else(|| branches(&init_norm))?;
    let next_branches = branches_with_if(&next_norm).or_else(|| branches(&next_norm))?;
    let domains = Domains::infer(program, cfg, &init_branches, &next_branches)?;
    let ctx = EvalCtx::new(&domains, oracle);

    let analysis = analyze::analyze(program, ctx, &init_branches, &norm_actions, sym, filter)?;
    let constrained = spec.is_constrained();
    let open_cert = output::emit(&analysis, constrained)?;
    let certificate = expand.attach_const_subst(open_cert)?;
    Some(SweepLinePlan { progress: analysis.plan, certificate, cert_kind: ProofCertKind::SweepLine })
}

fn build_normalized_actions(expand: &mut SymNormalizer<'_>, next_norm: &Expr, actions: &[ConfluenceActionInput]) -> Vec<NormalizedAction> {
    if !actions.is_empty() && actions.len() <= MAX_SWEEPLINE_ACTIONS {
        if let Some(out) = normalize_actions(expand, actions) {
            return out;
        }
    }
    vec![NormalizedAction { name: "Next".to_owned(), expr: next_norm.clone(), aliases: BTreeMap::new() }]
}

fn spec_checks_are_pure(program: &Program, cfg: &Config, spec: CheckSpec<'_>) -> bool {
    let Some(redirect) = super::cfg_def_redirects(program, cfg) else {
        return false;
    };
    let exprs: Vec<&Expr> =
        [spec.invariants, spec.init_props, spec.constraints, spec.action_constraints, spec.action_props].into_iter().flatten().collect();
    let mut budget = 4096usize;
    super::hir_util::exprs_are_transitively_pure(
        program,
        cfg,
        &redirect,
        &exprs,
        super::hir_util::PurityPolicy { reject_temporal: true },
        &mut budget,
    )
}

pub(super) fn atom_to_cfg(atom: &Atom) -> Option<CfgValue> {
    match atom {
        Atom::Num(n) => i64::try_from(*n).ok().map(CfgValue::Int),
        Atom::Bool(b) => Some(CfgValue::Bool(*b)),
        Atom::Str(s) => Some(CfgValue::Str(s.as_ref().to_owned())),
        Atom::Model(m) => Some(CfgValue::ModelValue(m.as_ref().to_owned())),
    }
}

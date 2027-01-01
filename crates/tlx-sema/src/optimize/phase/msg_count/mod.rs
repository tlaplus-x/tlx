//! Konnov–Widder sender-anonymous message-counting state projection
//! (`MessageCountCertificate.lean`).
//!
//! Discovers a subset-monotone message buffer variable `R` (`SUBSET Elem` or
//! `[Idx -> SUBSET Elem]`) paired with a monotone broadcast pool `B` (state
//! variable or closed pure constant set) where `R ⊆ B` holds inductively,
//! elements `Elem` are flat records or direct-arity flat tuples partitioned
//! into observed tag fields `T` and non-empty unobserved identity fields `U`
//! (`|D_U| >= 2`), and every remaining observation of `R` depends solely on
//! per-tag bucket cardinalities.
//!
//! Projects `R` in the fingerprint `VIEW` to its per-tag count map (nested
//! curried functions over tag domains), preserving safety, constrained safety,
//! deadlocks, and `WF`/`SF` fair temporal liveness (with 2-round periodic
//! concrete lasso lifting) via a connected `GeneratedMessageCount` Lean 4
//! certificate.

mod analyze;
mod emit;
mod observe;
mod rewrite;
mod shape;
pub(in crate::optimize::phase) mod sym;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::Config;

use crate::{builtins::Builtin as B, hir::*, visit, Program};

use super::{
    branches, branches_with_if, cfg_constants_supported,
    domain::{Atom, Domains},
    equiv_sym::MovedKeys,
    expr_alpha_eq, max_local, mentions_local, mentions_phase_var, next_fresh_local, simplify_pure_const_with,
    sym_norm::SymNormalizer,
    sym_totality::{cfg_overrides_or_tables, check_projection_observations_total, collect_const_info, CheckEnv, TotalityChecker},
    temporal_util::{split_angle_step, unwrap_enabled},
    Branch, CheckSpec, FieldProjection, ProofCertKind, ProofCertificate, ScalarsetLayout, TemporalSpec,
};

/// Maximum number of fields/slots in an `Elem` record or flat tuple.
pub(in crate::optimize::phase) const MAX_ELEM_FIELDS: usize = 16;
/// Maximum number of observed tag fields `|T|` in the projected count map.
pub(in crate::optimize::phase) const MAX_TAG_FIELDS: usize = 4;
/// Maximum cardinality of the tag domain `∏_{f ∈ T} |D_f|`.
pub(in crate::optimize::phase) const MAX_TAG_DOMAIN_SIZE: usize = 64;
/// Minimum cardinality of the unobserved identity domain `∏_{f ∈ U} |D_f|`.
pub(in crate::optimize::phase) const MIN_UNOBSERVED_DOMAIN_SIZE: usize = 2;

/// Shape of the projected message buffer variable `R`.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum BufShape {
    /// Scalar buffer `R \in SUBSET Elem`.
    Scalar,
    /// Process-indexed buffer `R \in [Idx -> SUBSET Elem]`.
    Indexed {
        idx_atoms: BTreeSet<Atom>,
        /// Closed `CfgLiteral`-free expression denoting `Idx` (or `DOMAIN R` fallback).
        idx_expr: Expr,
    },
}

impl BufShape {
    pub(in crate::optimize::phase) fn idx_count(&self) -> usize {
        match self {
            Self::Scalar => 1,
            Self::Indexed { idx_atoms, .. } => idx_atoms.len(),
        }
    }

    pub(in crate::optimize::phase) fn idx_pos(&self, atom: &Atom) -> Option<usize> {
        match self {
            Self::Scalar => None,
            Self::Indexed { idx_atoms, .. } => idx_atoms.iter().position(|a| a == atom),
        }
    }
}

/// Broadcast/universe pool `B` bounding `R ⊆ B`.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) enum PoolSpec {
    /// Dynamic state-variable pool `B` (`SUBSET Elem`).
    Var(VarId),
    /// Closed pure non-modal constant set expression.
    ConstExpr(Expr),
}

/// Accessor for one field/slot of a flat record or flat tuple element.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum FieldAccess {
    /// Fixed-schema record field `m.<name>`.
    Record(Arc<str>),
    /// 1-based flat tuple component `m[idx]`.
    Tuple(usize),
}

impl FieldAccess {
    pub(in crate::optimize::phase) fn project_expr(&self, base: Expr, span: Span) -> Expr {
        match self {
            Self::Record(name) => Expr::new(ExprKind::Field { record: base, field: name.clone() }, span),
            Self::Tuple(idx) => Expr::new(ExprKind::FnApp { func: base, args: vec![Expr::new(ExprKind::Num(*idx as i128), span)] }, span),
        }
    }

    pub(in crate::optimize::phase) fn label(&self) -> String {
        match self {
            Self::Record(name) => name.to_string(),
            Self::Tuple(idx) => format!("[{idx}]"),
        }
    }
}

/// One field/slot of `Elem` with its finite atomic domain.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct ElemField {
    pub(in crate::optimize::phase) access: FieldAccess,
    pub(in crate::optimize::phase) atoms: BTreeSet<Atom>,
    /// Closed `CfgLiteral`-free expression denoting `atoms`, when constructible.
    pub(in crate::optimize::phase) dom_expr: Option<Expr>,
}

/// Verified element schema (`Record` or direct-arity flat `Tuple`).
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct ElemShape {
    pub(in crate::optimize::phase) is_record: bool,
    pub(in crate::optimize::phase) fields: Vec<ElemField>,
}

impl ElemShape {
    pub(in crate::optimize::phase) fn field_index_for_record(&self, name: &str) -> Option<usize> {
        if !self.is_record {
            return None;
        }
        self.fields.iter().position(|f| matches!(&f.access, FieldAccess::Record(n) if n.as_ref() == name))
    }

    pub(in crate::optimize::phase) fn field_index_for_tuple(&self, idx_1based: usize) -> Option<usize> {
        if self.is_record || idx_1based == 0 || idx_1based > self.fields.len() {
            return None;
        }
        Some(idx_1based - 1)
    }
}

/// `Init` classification for `R`, matching `MessageCountRule.InitBufKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum InitBufKind {
    Empty,
    EqPool,
    SubsetPool,
}

impl InitBufKind {
    pub(super) fn lean_ctor(self) -> &'static str {
        match self {
            Self::Empty => ".empty",
            Self::EqPool => ".eqPool",
            Self::SubsetPool => ".subsetPool",
        }
    }
}

/// Reset target for `resetIdx` / `resetAll`, matching `MessageCountRule.ResetMode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum ResetMode {
    Empty,
    EqPool,
    SubsetPool,
}

impl ResetMode {
    pub(super) fn lean_ctor(self) -> &'static str {
        match self {
            Self::Empty => ".empty",
            Self::EqPool => ".eqPool",
            Self::SubsetPool => ".subsetPool",
        }
    }
}

/// `Next` branch buffer transition kind, matching `MessageCountRule.StepBufKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum StepBufKind {
    Frame,
    InsertFresh { from_post: bool },
    InsertAny { from_post: bool },
    InsertSubset { from_post: bool },
    ResetIdx(ResetMode),
    ResetAll(ResetMode),
}

impl StepBufKind {
    /// Mirrors `MessageCountRule.stepOk`.
    pub(in crate::optimize::phase) fn step_ok(self, pool_mono: bool) -> bool {
        match self {
            Self::ResetAll(_) => true,
            Self::Frame | Self::InsertFresh { .. } | Self::InsertAny { .. } | Self::InsertSubset { .. } | Self::ResetIdx(_) => pool_mono,
        }
    }

    /// Mirrors `MessageCountRule.stepBufPreservesBufEq`.
    pub(in crate::optimize::phase) fn preserves_buf_eq(self, pool_mono: bool) -> bool {
        match self {
            Self::Frame | Self::InsertFresh { .. } | Self::InsertAny { .. } | Self::InsertSubset { .. } => pool_mono,
            Self::ResetIdx(ResetMode::Empty | ResetMode::EqPool) => pool_mono,
            Self::ResetAll(ResetMode::Empty) => true,
            Self::ResetAll(ResetMode::EqPool) => pool_mono,
            Self::ResetIdx(ResetMode::SubsetPool) | Self::ResetAll(ResetMode::SubsetPool) => false,
        }
    }

    pub(super) fn lean_ctor(self) -> String {
        match self {
            Self::Frame => ".frame".into(),
            Self::InsertFresh { from_post } => format!(".insertFresh {from_post}"),
            Self::InsertAny { from_post } => format!(".insertAny {from_post}"),
            Self::InsertSubset { from_post } => format!(".insertSubset {from_post}"),
            Self::ResetIdx(m) => format!(".resetIdx {}", m.lean_ctor()),
            Self::ResetAll(m) => format!(".resetAll {}", m.lean_ctor()),
        }
    }
}

/// Bare buffer participation in a fairness or action subscript, matching
/// `MessageCountRule.BufSubKind (Fin IdxSize)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::optimize::phase) enum BufSubKind {
    None,
    Whole,
    Indices(Vec<usize>),
}

impl BufSubKind {
    pub(in crate::optimize::phase) fn is_active(&self) -> bool {
        match self {
            Self::None => false,
            Self::Whole => true,
            Self::Indices(ixs) => !ixs.is_empty(),
        }
    }

    pub(super) fn lean_expr(&self) -> String {
        match self {
            Self::None => ".none".into(),
            Self::Whole => ".whole".into(),
            Self::Indices(ixs) => {
                let elems: Vec<String> = ixs.iter().map(|i| format!("⟨{i}, by decide⟩")).collect();
                format!(".indices [{}]", elems.join(", "))
            }
        }
    }
}

/// Classified `Init` branch for `MsgCountPlan`.
#[derive(Clone)]
pub(in crate::optimize::phase) struct InitBranchInfo {
    pub(in crate::optimize::phase) kind: InitBufKind,
    pub(in crate::optimize::phase) branch: Branch,
}

/// Classified `Next` branch for `MsgCountPlan`.
#[derive(Clone)]
pub(in crate::optimize::phase) struct StepBranchInfo {
    pub(in crate::optimize::phase) kind: StepBufKind,
    pub(in crate::optimize::phase) pool_mono: bool,
    /// Element binder (`m`) for `InsertFresh`/`InsertAny` whose references in
    /// `guard_terms` and `extra_tag_preds` may only project tag fields.
    pub(in crate::optimize::phase) elem_binder: Option<LocalId>,
    /// Subset binder (`S`) for `InsertSubset` / `ResetIdx(SubsetPool)`.
    pub(in crate::optimize::phase) subset_binder: Option<LocalId>,
    /// Whether `subset_binder` came from `SUBSET (pool \ base)` (disjoint from `base`).
    pub(in crate::optimize::phase) subset_disjoint: bool,
    /// Remaining `Next` branch terms after stripping the primary `R'` binding,
    /// stripping `R` from ordinary `UNCHANGED` tuples, and consuming an explicit
    /// `m \notin base` freshness guard.
    pub(in crate::optimize::phase) guard_terms: Vec<Expr>,
    /// Remaining `Next` branch existential bounds (preserving both binder vars
    /// and bound set so hoisted state-only existential buffer guards retain
    /// their binder context for tag and totality analysis).
    pub(in crate::optimize::phase) guard_bounds: Vec<Bound>,
    /// Target index expression for indexed point updates (`EXCEPT ![ix] = ...`
    /// or `[j \in Idx |-> IF j = ix THEN ... ELSE R[j]]`), verified tag-only
    /// (and never referencing `subset_binder`) so `![m.sndr]` marks `sndr` observed.
    pub(in crate::optimize::phase) target_idx: Option<Expr>,
    /// Extra predicates extracted from `SetFilter` on the receipt or subset binder,
    /// with the filter binder already substituted by `elem_binder` (or a fresh tag local).
    pub(in crate::optimize::phase) extra_tag_preds: Vec<(Option<LocalId>, Expr)>,
    pub(in crate::optimize::phase) branch: Branch,
}

/// Verified temporal fairness obligation metadata for `GeneratedMessageCount`.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct AnalyzedFair {
    pub(in crate::optimize::phase) strong: bool,
    pub(in crate::optimize::phase) enabled_is_graph: bool,
    pub(in crate::optimize::phase) sub_buf: BufSubKind,
    pub(in crate::optimize::phase) step_expr: Expr,
    pub(in crate::optimize::phase) enabled_expr: Option<Expr>,
}

/// Verified temporal action atom metadata for `GeneratedMessageCount`.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct AnalyzedActionAtom {
    pub(in crate::optimize::phase) sub_buf: BufSubKind,
    pub(in crate::optimize::phase) expr: Expr,
}

/// Complete temporal verification bundle for `MessageCountTemporal`.
#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct PreparedTemporal {
    pub(in crate::optimize::phase) state_atoms: Vec<Expr>,
    pub(in crate::optimize::phase) action_atoms: Vec<AnalyzedActionAtom>,
    pub(in crate::optimize::phase) fairness: Vec<AnalyzedFair>,
}

/// Complete certified Konnov–Widder message-counting projection plan.
#[derive(Clone)]
pub(in crate::optimize::phase) struct MsgCountPlan {
    pub(in crate::optimize::phase) buf_var: VarId,
    pub(in crate::optimize::phase) buf_shape: BufShape,
    pub(in crate::optimize::phase) pool: PoolSpec,
    pub(in crate::optimize::phase) elem_shape: ElemShape,
    /// Indices into `elem_shape.fields` for observed tag fields `T` (`0 <= len <= MAX_TAG_FIELDS`).
    pub(in crate::optimize::phase) tag_indices: Vec<usize>,
    /// Indices into `elem_shape.fields` for unobserved identity fields `U` (non-empty).
    pub(in crate::optimize::phase) unobs_indices: Vec<usize>,
    /// Exact tag-domain cardinality `∏_{f ∈ T} |D_f| <= MAX_TAG_DOMAIN_SIZE`.
    pub(in crate::optimize::phase) tag_domain_size: usize,
    /// Exact unobserved-domain cardinality `∏_{f ∈ U} |D_f| >= MIN_UNOBSERVED_DOMAIN_SIZE`.
    pub(in crate::optimize::phase) unobs_domain_size: usize,
    pub(in crate::optimize::phase) init_branches: Vec<InitBranchInfo>,
    pub(in crate::optimize::phase) step_branches: Vec<StepBranchInfo>,
}

impl MsgCountPlan {
    pub(in crate::optimize::phase) fn field_labels(&self, program: &Program) -> Vec<String> {
        let var_name = &program.vars[self.buf_var.idx()].name;
        self.unobs_indices.iter().map(|&fi| format!("{var_name}.{}", self.elem_shape.fields[fi].access.label())).collect()
    }
}

/// True iff `e` contains any `ExprKind::CfgLiteral` node.
pub(super) fn contains_cfg_literal(e: &Expr) -> bool {
    if matches!(&*e.kind, ExprKind::CfgLiteral(_)) {
        return true;
    }
    let mut found = false;
    visit::children(e, &mut |c| found |= contains_cfg_literal(c));
    found
}

/// Build the projected fingerprint `VIEW` tuple replacing `plan.buf_var` with its
/// nested curried per-tag bucket-count function `[i \in Idx |-> [t_0 \in D_0 |-> ... Cardinality({m \in R[i] : ...})]]`.
///
/// Guarantees zero `ExprKind::CfgLiteral` nodes inside the emitted `VIEW`.
pub(in crate::optimize::phase) fn build_msg_count_view(program: &Program, plan: &MsgCountPlan, span: Span) -> Option<Expr> {
    let mut next_lid = 0u32;
    if let BufShape::Indexed { idx_expr, .. } = &plan.buf_shape {
        if contains_cfg_literal(idx_expr) {
            return None;
        }
        next_lid = next_lid.max(max_local(idx_expr) + 1);
    }
    for &ti in &plan.tag_indices {
        let dom = plan.elem_shape.fields[ti].dom_expr.as_ref()?;
        if contains_cfg_literal(dom) {
            return None;
        }
        next_lid = next_lid.max(max_local(dom) + 1);
    }
    let mut alloc = || {
        let id = LocalId(next_lid);
        next_lid += 1;
        id
    };

    let buf_expr = match &plan.buf_shape {
        BufShape::Scalar => {
            let set_expr = Expr::new(ExprKind::Var(plan.buf_var), span);
            build_bucket_count_nest(plan, set_expr, &mut alloc, span)?
        }
        BufShape::Indexed { idx_expr, .. } => {
            let i_local = alloc();
            let set_expr = Expr::new(
                ExprKind::FnApp {
                    func: Expr::new(ExprKind::Var(plan.buf_var), span),
                    args: vec![Expr::new(ExprKind::Local(i_local), span)],
                },
                span,
            );
            let inner = build_bucket_count_nest(plan, set_expr, &mut alloc, span)?;
            Expr::new(
                ExprKind::FnConstruct { bounds: vec![Bound { vars: BoundVars::Many(vec![i_local]), set: idx_expr.clone() }], body: inner },
                span,
            )
        }
    };

    let tuple_elems: Vec<Expr> = (0..program.vars.len())
        .map(|i| {
            let vid = VarId(i as u32);
            if vid == plan.buf_var {
                buf_expr.clone()
            } else {
                Expr::new(ExprKind::Var(vid), span)
            }
        })
        .collect();
    let view = Expr::new(ExprKind::Tuple(tuple_elems), span);
    (!contains_cfg_literal(&view)).then_some(view)
}

fn build_bucket_count_nest(plan: &MsgCountPlan, set_expr: Expr, alloc: &mut impl FnMut() -> LocalId, span: Span) -> Option<Expr> {
    if plan.tag_indices.is_empty() {
        return Some(Expr::new(ExprKind::Builtin { op: B::Cardinality, args: vec![set_expr] }, span));
    }
    let tag_locals: Vec<(LocalId, Expr)> =
        plan.tag_indices.iter().map(|&ti| Some((alloc(), plan.elem_shape.fields[ti].dom_expr.clone()?))).collect::<Option<_>>()?;
    let m_local = alloc();
    let eqs: Vec<Expr> = plan
        .tag_indices
        .iter()
        .zip(&tag_locals)
        .map(|(&ti, &(tl, _))| {
            let lhs = plan.elem_shape.fields[ti].access.project_expr(Expr::new(ExprKind::Local(m_local), span), span);
            Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![lhs, Expr::new(ExprKind::Local(tl), span)] }, span)
        })
        .collect();
    let pred = if eqs.len() == 1 { eqs.into_iter().next().unwrap() } else { Expr::new(ExprKind::And(eqs), span) };
    let filtered = Expr::new(ExprKind::SetFilter { bound: Bound { vars: BoundVars::Many(vec![m_local]), set: set_expr }, pred }, span);
    let mut acc = Expr::new(ExprKind::Builtin { op: B::Cardinality, args: vec![filtered] }, span);
    for (tl, dom) in tag_locals.into_iter().rev() {
        acc = Expr::new(ExprKind::FnConstruct { bounds: vec![Bound { vars: BoundVars::Many(vec![tl]), set: dom }], body: acc }, span);
    }
    Some(acc)
}

/// Derive the position-directed [`ScalarsetLayout`] for the projected count-map
/// `VIEW` tuple (`CODE-08`: single owner shared between standalone Stage 8
/// `FieldProjection::view_layout` and Stage 9 symmetry composition).
///
/// When `var_layouts` is `Some`, prefers the pool variable's element layout over
/// the buffer variable's layout so `IntKey` tag positions remain intact even
/// when the buffer starts empty (`{}`). Leaf bucket counts are always `Plain`.
pub(in crate::optimize::phase) fn build_count_map_layout(
    program: &Program,
    plan: &MsgCountPlan,
    var_layouts: Option<&[ScalarsetLayout]>,
) -> ScalarsetLayout {
    let Some(vls) = var_layouts else {
        return ScalarsetLayout::Plain;
    };
    let elem_layout = extract_elem_layout(plan, vls);
    let tag_layouts: Vec<ScalarsetLayout> = plan
        .tag_indices
        .iter()
        .map(|&ti| {
            elem_layout
                .as_ref()
                .and_then(|el| extract_field_layout(el, &plan.elem_shape.fields[ti].access))
                .unwrap_or(ScalarsetLayout::Plain)
        })
        .collect();
    let idx_layout = matches!(plan.buf_shape, BufShape::Indexed { .. })
        .then(|| vls.get(plan.buf_var.idx()).and_then(extract_func_dom_layout).unwrap_or(ScalarsetLayout::Plain));
    assemble_count_map_layout(program, plan, vls, idx_layout, &tag_layouts)
}

pub(super) fn assemble_count_map_layout(
    program: &Program,
    plan: &MsgCountPlan,
    var_layouts: &[ScalarsetLayout],
    idx_layout: Option<ScalarsetLayout>,
    tag_layouts: &[ScalarsetLayout],
) -> ScalarsetLayout {
    debug_assert_eq!(tag_layouts.len(), plan.tag_indices.len());
    debug_assert_eq!(idx_layout.is_some(), matches!(plan.buf_shape, BufShape::Indexed { .. }));
    let mut count_layout = ScalarsetLayout::Plain;
    for dom in tag_layouts.iter().rev() {
        count_layout = ScalarsetLayout::Func { dom: Box::new(dom.clone()), range: Box::new(count_layout) };
    }
    if let Some(dom) = idx_layout {
        count_layout = ScalarsetLayout::Func { dom: Box::new(dom), range: Box::new(count_layout) };
    }
    let slots: Vec<ScalarsetLayout> = (0..program.vars.len())
        .map(|i| {
            if VarId(i as u32) == plan.buf_var {
                count_layout.clone()
            } else {
                var_layouts.get(i).cloned().unwrap_or(ScalarsetLayout::Plain)
            }
        })
        .collect();
    ScalarsetLayout::Tuple(slots).normalize()
}

fn unwrap_set_layout(layout: &ScalarsetLayout) -> Option<&ScalarsetLayout> {
    match layout {
        ScalarsetLayout::Set(inner) => Some(inner),
        ScalarsetLayout::Union(arms) => arms.iter().find_map(unwrap_set_layout),
        _ => None,
    }
}

fn extract_func_dom_layout(layout: &ScalarsetLayout) -> Option<ScalarsetLayout> {
    match layout {
        ScalarsetLayout::Func { dom, .. } => Some((**dom).clone()),
        ScalarsetLayout::Union(arms) => arms.iter().find_map(extract_func_dom_layout),
        _ => None,
    }
}

fn extract_func_range_layout(layout: &ScalarsetLayout) -> Option<&ScalarsetLayout> {
    match layout {
        ScalarsetLayout::Func { range, .. } => Some(range),
        ScalarsetLayout::Union(arms) => arms.iter().find_map(extract_func_range_layout),
        _ => None,
    }
}

fn extract_elem_layout(plan: &MsgCountPlan, vls: &[ScalarsetLayout]) -> Option<ScalarsetLayout> {
    if let PoolSpec::Var(pv) = plan.pool {
        if let Some(inner) = vls.get(pv.idx()).and_then(unwrap_set_layout) {
            if inner.has_int_key() {
                return Some(inner.clone());
            }
        }
    }
    let buf_l = vls.get(plan.buf_var.idx())?;
    let set_l = match plan.buf_shape {
        BufShape::Scalar => buf_l,
        BufShape::Indexed { .. } => extract_func_range_layout(buf_l)?,
    };
    unwrap_set_layout(set_l).cloned().or_else(|| {
        if let PoolSpec::Var(pv) = plan.pool {
            vls.get(pv.idx()).and_then(unwrap_set_layout).cloned()
        } else {
            None
        }
    })
}

fn extract_field_layout(elem_layout: &ScalarsetLayout, access: &FieldAccess) -> Option<ScalarsetLayout> {
    match (elem_layout, access) {
        (ScalarsetLayout::Record(fs), FieldAccess::Record(name)) => fs.get(name).cloned(),
        (ScalarsetLayout::Tuple(ts), FieldAccess::Tuple(idx)) => ts.get(idx.checked_sub(1)?).cloned(),
        (ScalarsetLayout::Seq(e), FieldAccess::Tuple(_)) => Some((**e).clone()),
        (ScalarsetLayout::Union(arms), _) => arms.iter().find_map(|a| extract_field_layout(a, access)),
        _ => None,
    }
}

/// Derive a standalone Konnov–Widder message-counting projection for safety and
/// constrained safety (`ProofCertKind::MessageCount`).
pub fn message_count_projection_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
) -> Option<FieldProjection> {
    run_msg_count_pipeline(program, cfg, init, next, spec, None)
}

/// Derive a standalone Konnov–Widder message-counting projection for fair
/// temporal liveness (`ProofCertKind::MessageCountTemporal`), preserving
/// `WF`/`SF` fairness obligations and 2-round concrete lasso lifting.
pub fn message_count_temporal_projection_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
) -> Option<FieldProjection> {
    run_msg_count_pipeline(program, cfg, init, next, spec, Some(temporal))
}

fn run_msg_count_pipeline(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: Option<TemporalSpec<'_>>,
) -> Option<FieldProjection> {
    if !cfg_constants_supported(program, cfg) {
        return None;
    }
    let mut expand = SymNormalizer::for_phase_with_config(program, cfg);
    let const_info = collect_const_info(program, cfg);
    let init_norm = simplify_pure_const_with(&expand.normalize(init)?, &const_info);
    let next_norm = simplify_pure_const_with(&expand.normalize(next)?, &const_info);
    let norm_spec = spec.try_map(|e| expand.normalize(e).map(|x| simplify_pure_const_with(&x, &const_info)))?;
    let norm_temporal = match temporal {
        Some(t) => Some(t.try_map(|e| expand.normalize(e).map(|x| simplify_pure_const_with(&x, &const_info)))?),
        None => None,
    };

    let init_branches = branches_with_if(&init_norm).or_else(|| branches(&init_norm))?;
    let step_branches = branches_with_if(&next_norm).or_else(|| branches(&next_norm))?;
    if init_branches.is_empty() || step_branches.is_empty() {
        return None;
    }
    let domains = Domains::infer_with_bounded_choose(program, cfg, &init_branches, &step_branches)?;
    let empty_keys = MovedKeys::default();
    let totality = (!cfg_overrides_or_tables(program, cfg)).then(|| {
        let mut tc = TotalityChecker::with_const_info(program, &[], &empty_keys, const_info.clone(), &init_norm, &next_norm, None);
        tc.set_allow_unbounded_seq_len(true);
        tc
    });
    let mut best: Option<(MsgCountPlan, Option<PreparedTemporal>)> = None;
    for (plan, prep_temp) in find_verified_plans(
        program,
        &domains,
        totality.as_ref(),
        &init_branches,
        &step_branches,
        &next_norm,
        norm_spec.as_spec(),
        norm_temporal.as_ref(),
        init.span,
    ) {
        let better = match &best {
            None => true,
            Some((prev, _)) => {
                (plan.unobs_domain_size, std::cmp::Reverse(plan.tag_domain_size), std::cmp::Reverse(plan.buf_var.idx()))
                    > (prev.unobs_domain_size, std::cmp::Reverse(prev.tag_domain_size), std::cmp::Reverse(prev.buf_var.idx()))
            }
        };
        if better {
            best = Some((plan, prep_temp));
        }
    }

    let (plan, prep_temp) = best?;
    if spec.is_constrained() && !check_projection_observations_total(program, cfg, init, next, spec) {
        return None;
    }
    let view = build_msg_count_view(program, &plan, init.span)?;
    let view_layout = Some(build_count_map_layout(program, &plan, None));
    let open = emit::emit_standalone(program, &plan, norm_spec.as_spec(), prep_temp.as_ref())?;
    let cert_kind = if prep_temp.is_some() { ProofCertKind::MessageCountTemporal } else { ProofCertKind::MessageCount };
    let certificate = ProofCertificate::new(cert_kind, expand.attach_const_subst(open)?);
    let fields = plan.field_labels(program);
    Some(FieldProjection { ordered: None, view, fields, certificate, mathematical_counter_arithmetic: false, view_layout })
}

/// Discover and verify every sound `(MsgCountPlan, Option<PreparedTemporal>)`
/// candidate over normalized `Init`/`Next` branches (`CODE-08`: shared by
/// standalone `MessageCount` and symmetry-composed `msg_count::sym`).
#[allow(clippy::too_many_arguments)]
pub(super) fn find_verified_plans(
    program: &Program,
    domains: &Domains,
    totality: Option<&TotalityChecker<'_>>,
    init_branches: &[Branch],
    step_branches: &[Branch],
    next_norm: &Expr,
    spec: CheckSpec<'_>,
    temporal: Option<&super::spec::OwnedTemporalSpec>,
    span: Span,
) -> Vec<(MsgCountPlan, Option<PreparedTemporal>)> {
    let candidates = analyze::discover_candidates(program, domains, init_branches, step_branches, span);
    let mut verified = Vec::new();
    for cand in candidates {
        if let Some(pair) = verify_candidate(program, domains, totality, cand, next_norm, spec, temporal) {
            verified.push(pair);
        }
    }
    verified
}

fn verify_candidate(
    program: &Program,
    domains: &Domains,
    totality: Option<&TotalityChecker<'_>>,
    cand: analyze::CandidatePlan,
    next_norm: &Expr,
    spec: CheckSpec<'_>,
    temporal: Option<&super::spec::OwnedTemporalSpec>,
) -> Option<(MsgCountPlan, Option<PreparedTemporal>)> {
    let mut observed: BTreeSet<usize> = BTreeSet::new();
    let all_preserve_eq = cand.step_branches.iter().all(|b| b.kind.preserves_buf_eq(b.pool_mono));
    let mut base_env = CheckEnv::default();
    if let Some(tc) = totality {
        let elem_card = cand
            .elem_shape
            .fields
            .iter()
            .try_fold(1u64, |acc, f| acc.checked_mul(f.atoms.len() as u64))
            .and_then(|n| u32::try_from(n).ok())
            .filter(|&n| n <= i32::MAX as u32);
        if let Some(mc) = elem_card {
            tc.tighten_buf_var_max_card(cand.buf_var, mc, &mut base_env);
        }
    }
    let next_branches: Vec<Branch> = cand.step_branches.iter().map(|sb| sb.branch.clone()).collect();
    let obs_ctx = observe::ObsCtx {
        buf_var: cand.buf_var,
        buf_shape: &cand.buf_shape,
        pool: &cand.pool,
        elem_shape: &cand.elem_shape,
        domains,
        next_branches: &next_branches,
        all_steps_preserve_buf_eq: all_preserve_eq,
        totality,
        base_env,
    };

    // 1. Verify every Next branch guard bound, guard term, target index, and receipt filter predicate.
    for sb in &cand.step_branches {
        if !verify_step_branch(&obs_ctx, sb, &mut observed) {
            return None;
        }
    }

    // 2. Discharge inductive R ⊆ B and TypeOK conjuncts in state predicates, then verify remainders.
    let empty_locals = BTreeMap::new();
    let state_renv =
        observe::ReadEnv { elem_locals: &empty_locals, subset_binder: None, subset_disjoint: false, check_env: &obs_ctx.base_env };
    for pred in spec.all_state_preds() {
        for rem in observe::discharge_state_preds(&obs_ctx, pred) {
            if !observe::verify_tag_only_reads(&obs_ctx, &rem, false, &state_renv, &mut observed) {
                return None;
            }
        }
    }

    // 3. Verify action constraints & action properties (including BoxAction / AngleAction subscripts).
    for act in spec.action_constraints.iter().chain(spec.action_props.iter()) {
        if !observe::verify_action_pred(&obs_ctx, act, next_norm, &mut observed) {
            return None;
        }
    }

    // 4. Verify temporal atoms & WF/SF fairness obligations, tracking computed subscript leaves.
    let mut computed_sub_leaves: Vec<Expr> = Vec::new();
    let prep_temp = match temporal {
        None => None,
        Some(t) => Some(verify_temporal(&obs_ctx, t, next_norm, spec.is_constrained(), &mut observed, &mut computed_sub_leaves)?),
    };

    // 5. Partition fields into tag fields T and unobserved fields U, checking bounds.
    if observed.len() > MAX_TAG_FIELDS {
        return None;
    }
    let tag_indices: Vec<usize> = observed.into_iter().collect();
    let unobs_indices: Vec<usize> = (0..cand.elem_shape.fields.len()).filter(|i| !tag_indices.contains(i)).collect();
    if unobs_indices.is_empty() {
        return None;
    }
    let mut tag_domain_size = 1usize;
    for &ti in &tag_indices {
        cand.elem_shape.fields[ti].dom_expr.as_ref()?;
        tag_domain_size = tag_domain_size.checked_mul(cand.elem_shape.fields[ti].atoms.len())?;
        if tag_domain_size > MAX_TAG_DOMAIN_SIZE {
            return None;
        }
    }
    let mut unobs_domain_size = 1usize;
    for &ui in &unobs_indices {
        unobs_domain_size = unobs_domain_size.saturating_mul(cand.elem_shape.fields[ui].atoms.len());
    }
    if unobs_domain_size < MIN_UNOBSERVED_DOMAIN_SIZE {
        return None;
    }

    let plan = MsgCountPlan {
        buf_var: cand.buf_var,
        buf_shape: cand.buf_shape,
        pool: cand.pool,
        elem_shape: cand.elem_shape,
        tag_indices,
        unobs_indices,
        tag_domain_size,
        unobs_domain_size,
        init_branches: cand.init_branches,
        step_branches: cand.step_branches,
    };

    // 6. Verify every computed fairness/action subscript leaf rewrites cleanly to count expressions.
    let mut fresh = next_fresh_local(program, std::slice::from_ref(next_norm));
    for leaf in &computed_sub_leaves {
        fresh = fresh.max(max_local(leaf) + 1);
        let pre_count = Expr::new(ExprKind::Var(plan.buf_var), leaf.span);
        let post_count = Expr::new(ExprKind::Builtin { op: B::Prime, args: vec![pre_count.clone()] }, leaf.span);
        rewrite::rewrite_to_count_expr(&plan, Some(domains), leaf, &pre_count, &post_count, &mut fresh)?;
    }

    // 7. Ensure VIEW is constructible without CfgLiteral.
    let _ = build_msg_count_view(program, &plan, next_norm.span)?;
    Some((plan, prep_temp))
}

fn verify_step_branch(obs_ctx: &observe::ObsCtx<'_>, sb: &StepBranchInfo, observed: &mut BTreeSet<usize>) -> bool {
    let mut elem_locals = BTreeMap::new();
    let mut buf_guard_locals: BTreeSet<LocalId> = BTreeSet::new();
    let mut sub_b = sb.subset_binder;
    let mut branch_env = obs_ctx.base_env.clone();
    if let Some(m_id) = sb.elem_binder {
        elem_locals.insert(m_id, observe::ElemLocal::Whole);
        if let Some(tc) = obs_ctx.totality {
            if let Some(es) = tc.var_buf_elem_shape(obs_ctx.buf_var) {
                branch_env.bind_local(m_id, es, None);
            }
        }
    }

    for bnd in &sb.guard_bounds {
        let renv = observe::ReadEnv {
            elem_locals: &elem_locals,
            subset_binder: sub_b,
            subset_disjoint: sb.subset_disjoint,
            check_env: &branch_env,
        };
        if let Some(bsr) = shape::match_buf_set_ref(obs_ctx.buf_var, obs_ctx.buf_shape, &bnd.set, false) {
            if !observe::verify_buf_set_ref_top(obs_ctx, &bsr, &bnd.set, true, &renv, observed) {
                return false;
            }
            let Some(tc) = obs_ctx.totality else { return false };
            if !tc.check_quant_domains_strict(std::slice::from_ref(bnd), true, false, &branch_env) {
                return false;
            }
            if !observe::bind_elem_locals(&mut elem_locals, &mut sub_b, &bnd.vars, obs_ctx.elem_shape) {
                return false;
            }
            if !tc.bind_bound_into_env(bnd, false, &mut branch_env) {
                return false;
            }
            for &id in bnd.vars.locals() {
                buf_guard_locals.insert(id);
            }
            continue;
        }
        if !observe::verify_tag_only_reads(obs_ctx, &bnd.set, true, &renv, observed) {
            return false;
        }
        let in_buf_guard_scope = !buf_guard_locals.is_empty();
        if in_buf_guard_scope {
            let Some(tc) = obs_ctx.totality else { return false };
            if !tc.check_quant_domains_strict(std::slice::from_ref(bnd), true, false, &branch_env) {
                return false;
            }
        }
        let (next_elem, next_sub) = observe::shadow_locals(&elem_locals, sub_b, &bnd.vars);
        elem_locals = next_elem;
        sub_b = next_sub;
        if in_buf_guard_scope {
            let Some(tc) = obs_ctx.totality else { return false };
            if !tc.bind_bound_into_env(bnd, false, &mut branch_env) {
                return false;
            }
            for &id in bnd.vars.locals() {
                buf_guard_locals.insert(id);
            }
        } else {
            for id in bnd.vars.locals() {
                buf_guard_locals.remove(id);
            }
            if let Some(tc) = obs_ctx.totality {
                let _ = tc.bind_bound_into_env(bnd, false, &mut branch_env);
            }
        }
    }

    let has_buf_guard = !buf_guard_locals.is_empty();
    for term in &sb.guard_terms {
        let renv = observe::ReadEnv {
            elem_locals: &elem_locals,
            subset_binder: sub_b,
            subset_disjoint: sb.subset_disjoint,
            check_env: &branch_env,
        };
        if !observe::verify_tag_only_reads(obs_ctx, term, true, &renv, observed) {
            return false;
        }
        let is_unprimed = !mentions_phase_var(term, true);
        let needs_strict = has_buf_guard && (is_unprimed || buf_guard_locals.iter().any(|l| mentions_local(term, *l)));
        if needs_strict && !obs_ctx.totality.is_some_and(|tc| tc.check_form_total(term, true, false, &branch_env)) {
            return false;
        }
        if is_unprimed {
            if let Some(tc) = obs_ctx.totality {
                tc.apply_positive_fact(term, false, &mut branch_env);
            }
        }
    }

    if let Some(ix) = &sb.target_idx {
        if sb.subset_binder.is_some_and(|s| mentions_local(ix, s)) {
            return false;
        }
        let ix_renv = observe::ReadEnv { elem_locals: &elem_locals, subset_binder: sub_b, subset_disjoint: false, check_env: &branch_env };
        if !observe::verify_tag_only_reads(obs_ctx, ix, true, &ix_renv, observed) {
            return false;
        }
        if buf_guard_locals.iter().any(|l| mentions_local(ix, *l))
            && obs_ctx.totality.is_none_or(|tc| tc.check_expr_total_shape_with_prime(ix, true, &branch_env).is_none())
        {
            return false;
        }
    }

    for (extra_local, pred) in &sb.extra_tag_preds {
        let mut local_map = elem_locals.clone();
        let mut pred_env = branch_env.clone();
        if let Some(lid) = extra_local {
            local_map.insert(*lid, observe::ElemLocal::Whole);
            if let Some(tc) = obs_ctx.totality {
                if let Some(es) = tc.var_buf_elem_shape(obs_ctx.buf_var) {
                    pred_env.bind_local(*lid, es, None);
                }
            }
        }
        let prenv = observe::ReadEnv { elem_locals: &local_map, subset_binder: sub_b, subset_disjoint: false, check_env: &pred_env };
        if !observe::verify_tag_only_reads(obs_ctx, pred, true, &prenv, observed) {
            return false;
        }
        if !obs_ctx.totality.is_some_and(|tc| tc.check_form_total(pred, true, false, &pred_env)) {
            return false;
        }
    }
    true
}

fn verify_temporal(
    obs_ctx: &observe::ObsCtx<'_>,
    temporal: &super::spec::OwnedTemporalSpec,
    next_norm: &Expr,
    is_constrained: bool,
    observed: &mut BTreeSet<usize>,
    computed_sub_leaves: &mut Vec<Expr>,
) -> Option<PreparedTemporal> {
    let empty_locals = BTreeMap::new();
    let state_renv =
        observe::ReadEnv { elem_locals: &empty_locals, subset_binder: None, subset_disjoint: false, check_env: &obs_ctx.base_env };
    for sa in &temporal.state_atoms {
        for rem in observe::discharge_state_preds(obs_ctx, sa) {
            if !observe::verify_tag_only_reads(obs_ctx, &rem, false, &state_renv, observed) {
                return None;
            }
        }
    }

    let mut action_atoms = Vec::with_capacity(temporal.action_atoms.len());
    for aa in &temporal.action_atoms {
        let (action, sub_opt) = split_angle_step(aa);
        if !observe::verify_step_equiv_next(obs_ctx, action, sub_opt, next_norm, &obs_ctx.base_env, observed)
            && !observe::verify_action_pred(obs_ctx, action, next_norm, observed)
        {
            return None;
        }
        let sub_buf = match sub_opt {
            None => BufSubKind::None,
            Some(sub) => {
                let decomp = observe::decompose_fair_subscript(obs_ctx, sub, observed)?;
                if decomp.buf_sub.is_active() && !obs_ctx.all_steps_preserve_buf_eq {
                    return None;
                }
                computed_sub_leaves.extend(decomp.computed_leaves);
                decomp.buf_sub
            }
        };
        action_atoms.push(AnalyzedActionAtom { sub_buf, expr: aa.clone() });
    }

    let mut fairness = Vec::with_capacity(temporal.fairness.len());
    for f in &temporal.fairness {
        let (action, sub_opt) = split_angle_step(&f.step);
        let is_whole_next = observe::verify_step_equiv_next(obs_ctx, action, sub_opt, next_norm, &obs_ctx.base_env, observed);
        if !is_whole_next && !observe::verify_action_pred(obs_ctx, action, next_norm, observed) {
            return None;
        }
        let sub_buf = match sub_opt {
            None => BufSubKind::None,
            Some(sub) => {
                let decomp = observe::decompose_fair_subscript(obs_ctx, sub, observed)?;
                if decomp.buf_sub.is_active() && !obs_ctx.all_steps_preserve_buf_eq {
                    return None;
                }
                computed_sub_leaves.extend(decomp.computed_leaves);
                decomp.buf_sub
            }
        };
        let enabled_is_graph = match &f.enabled_pred {
            None => true,
            Some(ep) => match unwrap_enabled(ep) {
                Some(inner)
                    if !is_constrained
                        && is_whole_next
                        && (expr_alpha_eq(inner, &f.step)
                            || {
                                let (in_act, in_sub) = split_angle_step(inner);
                                matches!((sub_opt, in_sub), (Some(s1), Some(s2))
                                    if expr_alpha_eq(s1, s2)
                                        && observe::verify_step_equiv_next(obs_ctx, in_act, Some(s2), next_norm, &obs_ctx.base_env, observed))
                            }) =>
                {
                    true
                }
                Some(inner) if !super::mentions_var(inner, obs_ctx.buf_var) => false,
                Some(_) => return None,
                None => {
                    for rem in observe::discharge_state_preds(obs_ctx, ep) {
                        if !observe::verify_tag_only_reads(obs_ctx, &rem, false, &state_renv, observed) {
                            return None;
                        }
                    }
                    false
                }
            },
        };
        fairness.push(AnalyzedFair {
            strong: f.strong,
            enabled_is_graph,
            sub_buf,
            step_expr: f.step.clone(),
            enabled_expr: f.enabled_pred.clone(),
        });
    }

    Some(PreparedTemporal { state_atoms: temporal.state_atoms.clone(), action_atoms, fairness })
}

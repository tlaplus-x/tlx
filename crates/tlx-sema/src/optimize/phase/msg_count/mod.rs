//! Konnov–Widder sender-anonymous message-counting quotient
//! (`MessageCountCertificate.lean`).
//!
//! Discovers state variables `R` of shape `SUBSET Elem` or `[Idx -> SUBSET Elem]`
//! paired with a monotone global pool `B` (`SUBSET Elem`) where `R ⊆ B` holds
//! inductively, every receipt quantifies existentially over `B` (or `B \ R`)
//! without constraining unobserved identity fields `U`, and every remaining read
//! across `Next`, observations, constraints, temporal atoms, and fairness actions
//! depends solely on observed tag fields `T`.

mod analyze;
mod emit;
mod observe;
pub(in crate::optimize::phase) mod sym;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config, ConstBinding};

use crate::{builtins::Builtin as B, hir::*, Program};

use super::{branches, branches_with_if, simplify_pure_const_with};
use super::{
    domain::{cfg_atom, Atom, Domains},
    sym_norm::{desugar_except_at, SymNormalizer},
    sym_totality::{self, ConstInfo},
    Branch, CheckSpec, FieldProjection, ProofCertKind, ProofCertificate, ScalarsetLayout, TemporalSpec,
};

/// Maximum Cartesian size of the projected tag domain `D_T` so the per-bucket
/// count map `[t \in D_T |-> Cardinality(...)]` stays compact.
pub(super) const MAX_TAG_DOMAIN_SIZE: usize = 64;
/// Maximum number of tag fields in `T`.
pub(super) const MAX_TAG_FIELDS: usize = 4;
/// Maximum total fields in a fixed-schema record or fixed-arity tuple `Elem`.
pub(super) const MAX_ELEM_FIELDS: usize = 16;

/// Field selector for either a fixed-schema record or a fixed-arity tuple.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum FieldKey {
    Record(Arc<str>),
    /// 1-based TLA+ tuple position (`m[1]`, `m[2]`, ...).
    TupleIdx(usize),
}

impl FieldKey {
    pub(super) fn project_expr(&self, target: Expr, span: Span) -> Expr {
        match self {
            Self::Record(name) => Expr::new(ExprKind::Field { record: target, field: name.clone() }, span),
            Self::TupleIdx(pos) => {
                Expr::new(ExprKind::FnApp { func: target, args: vec![Expr::new(ExprKind::Num(*pos as i128), span)] }, span)
            }
        }
    }

    pub(super) fn display_name(&self) -> String {
        match self {
            Self::Record(name) => name.to_string(),
            Self::TupleIdx(pos) => format!("[{pos}]"),
        }
    }
}

/// Fixed-schema message element shape (`Record` or `Tuple`) with finite atomic
/// per-field domains.
#[derive(Clone, Debug)]
pub(super) struct ElemShape {
    pub(super) is_tuple: bool,
    pub(super) fields: BTreeMap<FieldKey, BTreeSet<Atom>>,
}

/// Shape of the projected buffer variable `R`.
#[derive(Clone, Debug)]
pub(super) enum BufShape {
    /// Scalar `R \in SUBSET Elem`.
    Scalar,
    /// Indexed `R \in [Idx -> SUBSET Elem]` over finite atomic `idx_atoms`.
    Indexed { idx_atoms: BTreeSet<Atom>, idx_expr: Option<Expr> },
}

/// Pool source `B` paired with buffer `R`.
#[derive(Clone, Debug)]
pub(super) enum PoolSpec {
    /// State variable `B` (`bcastMsg`, `sent`, ...).
    Var(VarId),
    /// Closed constant set expression `B`.
    ConstExpr(Expr),
}

impl PoolSpec {
    pub(super) fn expr(&self, span: Span) -> Expr {
        match self {
            Self::Var(v) => Expr::new(ExprKind::Var(*v), span),
            Self::ConstExpr(e) => e.clone(),
        }
    }

    pub(super) fn matches_expr(&self, e: &Expr) -> bool {
        match self {
            Self::Var(v) => matches!(&*super::unwrap_tlc_eval(e).kind, ExprKind::Var(u) if u == v),
            Self::ConstExpr(c) => super::expr_alpha_eq(super::unwrap_tlc_eval(e), super::unwrap_tlc_eval(c)),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InitBufKind {
    Empty,
    EqPool,
    SubsetPool,
}

impl InitBufKind {
    pub(super) const fn lean_name(self) -> &'static str {
        match self {
            Self::Empty => ".empty",
            Self::EqPool => ".eqPool",
            Self::SubsetPool => ".subsetPool",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StepBufKind {
    Frame,
    InsertFresh,
    InsertAny,
    InsertSubset { from_diff: bool, non_empty: bool },
    ResetIdx,
    ResetAll,
}

impl StepBufKind {
    pub(super) fn lean_name(self) -> String {
        match self {
            Self::Frame => ".frame".into(),
            Self::InsertFresh => ".insertFresh".into(),
            Self::InsertAny => ".insertAny".into(),
            Self::InsertSubset { from_diff, non_empty } => format!(".insertSubset {from_diff} {non_empty}"),
            Self::ResetIdx => ".resetIdx".into(),
            Self::ResetAll => ".resetAll".into(),
        }
    }
}

/// Verified per-`Init` branch classification for `R`.
#[derive(Clone, Debug)]
pub(super) struct InitBranchPlan {
    pub(super) kind: InitBufKind,
    /// Residual guard terms after stripping the `R = ...` / `R \in ...` binding.
    pub(super) residual_terms: Vec<Expr>,
    pub(super) bounds: Vec<Bound>,
}

/// Verified per-`Next` branch classification for `R`.
#[derive(Clone, Debug)]
pub(super) struct StepBranchPlan {
    pub(super) kind: StepBufKind,
    pub(super) pool_monotone: bool,
    /// Actor index expression `i` when `R` is indexed and updated at `i`.
    pub(super) idx_expr: Option<Expr>,
    /// Received element local `msg` when `kind` is `InsertFresh | InsertAny`.
    pub(super) msg_local: Option<LocalId>,
    /// Residual guard terms (excluding the `R' = ...` binding and consumed
    /// `msg \notin R[i]` / `S /= {}` predicates).
    pub(super) residual_terms: Vec<Expr>,
    /// Remaining bounds (excluding the consumed `msg \in ...` / `S \in ...` bound).
    pub(super) residual_bounds: Vec<Bound>,
}

/// Verified fairness obligation for temporal `MessageCountCertificate`.
#[derive(Clone, Debug)]
pub(super) struct AnalyzedFairness {
    pub(super) strong: bool,
    pub(super) action_expr: Expr,
    pub(super) sub_expr: Option<Expr>,
    pub(super) sub_mentions_buf: bool,
    pub(super) enabled_is_graph: bool,
    pub(super) raw_enabled_expr: Option<Expr>,
}

/// Field selector for a message-counting projection's observed tag key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MsgCountTagField {
    Record(Arc<str>),
    TupleIdx(usize),
}

/// Ordered index/tag descriptor retained from a certified [`MessageCountPlan`]
/// so pre-composition runtime `VIEW` layout derivation shares
/// [`build_count_map_layout`] with `msg_count/sym.rs` without reverse-engineering
/// generated HIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MsgCountLayoutPlan {
    pub buf_var: VarId,
    pub pool_var: Option<VarId>,
    pub is_indexed: bool,
    pub tag_fields: Vec<MsgCountTagField>,
}

/// Single owner constructing the nested `ScalarsetLayout` of a message-count
/// map (`[i \in Idx |-> [t0 \in D0 |-> ... Nat]]`), shared by both symmetry
/// certification (`msg_count/sym.rs`) and [`MsgCountLayoutPlan::view_layout`].
pub(super) fn build_count_map_layout(idx_layout: Option<ScalarsetLayout>, tag_layouts: &[ScalarsetLayout]) -> ScalarsetLayout {
    let mut acc = ScalarsetLayout::Plain;
    for tl in tag_layouts.iter().rev() {
        acc = ScalarsetLayout::Func { dom: Box::new(tl.clone()), range: Box::new(acc) };
    }
    if let Some(id) = idx_layout {
        acc = ScalarsetLayout::Func { dom: Box::new(id), range: Box::new(acc) };
    }
    acc.normalize()
}

fn sema_func_dom_and_range(layout: &ScalarsetLayout) -> (&ScalarsetLayout, &ScalarsetLayout) {
    match layout {
        ScalarsetLayout::Func { dom, range } => (dom, range),
        ScalarsetLayout::Union(arms) => {
            for a in arms.iter() {
                if let ScalarsetLayout::Func { dom, range } = a {
                    return (dom, range);
                }
            }
            (&ScalarsetLayout::Plain, &ScalarsetLayout::Plain)
        }
        _ => (&ScalarsetLayout::Plain, &ScalarsetLayout::Plain),
    }
}

fn sema_set_elem(layout: &ScalarsetLayout) -> &ScalarsetLayout {
    match layout {
        ScalarsetLayout::Set(e) => e,
        ScalarsetLayout::Union(arms) => arms
            .iter()
            .find_map(|a| match a {
                ScalarsetLayout::Set(e) => Some(e.as_ref()),
                _ => None,
            })
            .unwrap_or(&ScalarsetLayout::Plain),
        _ => &ScalarsetLayout::Plain,
    }
}

fn sema_record_field(elem_layout: &ScalarsetLayout, field: &str) -> ScalarsetLayout {
    match elem_layout {
        ScalarsetLayout::Record(fs) => fs.iter().find(|(k, _)| k.as_ref() == field).map_or(ScalarsetLayout::Plain, |(_, l)| l.clone()),
        ScalarsetLayout::Union(arms) => arms
            .iter()
            .find_map(|a| match a {
                ScalarsetLayout::Record(fs) => fs.iter().find(|(k, _)| k.as_ref() == field).map(|(_, l)| l.clone()),
                _ => None,
            })
            .unwrap_or(ScalarsetLayout::Plain),
        _ => ScalarsetLayout::Plain,
    }
}

fn sema_tuple_pos(elem_layout: &ScalarsetLayout, pos_one_based: usize) -> ScalarsetLayout {
    let idx = pos_one_based.saturating_sub(1);
    match elem_layout {
        ScalarsetLayout::Tuple(ts) => ts.get(idx).cloned().unwrap_or(ScalarsetLayout::Plain),
        ScalarsetLayout::Seq(e) => (**e).clone(),
        ScalarsetLayout::Union(arms) => arms
            .iter()
            .find_map(|a| match a {
                ScalarsetLayout::Tuple(ts) => ts.get(idx).cloned(),
                ScalarsetLayout::Seq(e) => Some((**e).clone()),
                _ => None,
            })
            .unwrap_or(ScalarsetLayout::Plain),
        _ => ScalarsetLayout::Plain,
    }
}

impl MsgCountLayoutPlan {
    /// Derive the full projected `VIEW` tuple `ScalarsetLayout` from concrete
    /// per-variable layouts, preferring `pool_var` when present (matching
    /// `msg_count/sym.rs`) and delegating to [`build_count_map_layout`].
    pub fn view_layout(&self, var_layouts: &[ScalarsetLayout]) -> Option<ScalarsetLayout> {
        let buf_layout = var_layouts.get(self.buf_var.idx())?;
        let idx_layout = if self.is_indexed { Some(sema_func_dom_and_range(buf_layout).0.clone()) } else { None };
        let elem_layout = match self.pool_var {
            Some(pv) => sema_set_elem(var_layouts.get(pv.idx())?),
            None if self.is_indexed => sema_set_elem(sema_func_dom_and_range(buf_layout).1),
            None => sema_set_elem(buf_layout),
        };
        let mut tag_layouts = Vec::with_capacity(self.tag_fields.len());
        for fk in &self.tag_fields {
            let tl = match fk {
                MsgCountTagField::Record(name) => sema_record_field(elem_layout, name),
                MsgCountTagField::TupleIdx(pos) => sema_tuple_pos(elem_layout, *pos),
            };
            tag_layouts.push(tl);
        }
        let count_map = build_count_map_layout(idx_layout, &tag_layouts);
        let mut parts = var_layouts.to_vec();
        parts[self.buf_var.idx()] = count_map;
        Some(ScalarsetLayout::Tuple(parts).normalize())
    }
}

/// Complete certified Konnov–Widder message-counting projection plan for one
/// buffer variable `R`.
#[derive(Clone, Debug)]
pub(super) struct MessageCountPlan {
    pub(super) buf_var: VarId,
    pub(super) buf_shape: BufShape,
    pub(super) pool: PoolSpec,
    pub(super) elem: ElemShape,
    /// Observed tag fields `T` (in deterministic sorted order).
    pub(super) tag_fields: Vec<FieldKey>,
    /// Unobserved identity fields `U` (`!U.is_empty()`).
    pub(super) hidden_fields: Vec<FieldKey>,
    /// Runtime-evaluable domain expressions for each tag field in `tag_fields`.
    pub(super) tag_dom_exprs: Vec<Expr>,
    pub(super) init_branches: Vec<InitBranchPlan>,
    pub(super) step_branches: Vec<StepBranchPlan>,
    pub(super) discharged_safe: bool,
    pub(super) discharged_init_safe: bool,
    pub(super) discharged_constraint: bool,
    /// Residual non-discharged observations.
    pub(super) residual_invariants: Vec<Expr>,
    pub(super) residual_init_props: Vec<Expr>,
    pub(super) residual_constraints: Vec<Expr>,
    pub(super) action_constraints: Vec<Expr>,
    pub(super) action_props: Vec<Expr>,
    /// Temporal observations & fairness (empty for safety-only runs).
    pub(super) state_atoms: Vec<Expr>,
    pub(super) action_atoms: Vec<Expr>,
    pub(super) fairness: Vec<AnalyzedFairness>,
    pub(super) is_temporal: bool,
}

impl MessageCountPlan {
    pub(super) fn tag_domain_cardinality(&self) -> usize {
        self.tag_fields.iter().fold(1usize, |acc, k| acc.saturating_mul(self.elem.fields.get(k).map_or(1, BTreeSet::len)))
    }

    pub(super) fn hidden_domain_cardinality(&self) -> usize {
        self.hidden_fields.iter().fold(1usize, |acc, k| acc.saturating_mul(self.elem.fields.get(k).map_or(1, BTreeSet::len)))
    }

    pub(super) fn layout_plan(&self) -> MsgCountLayoutPlan {
        let pool_var = match self.pool {
            PoolSpec::Var(v) => Some(v),
            PoolSpec::ConstExpr(_) => None,
        };
        let tag_fields = self
            .tag_fields
            .iter()
            .map(|fk| match fk {
                FieldKey::Record(s) => MsgCountTagField::Record(s.clone()),
                FieldKey::TupleIdx(p) => MsgCountTagField::TupleIdx(*p),
            })
            .collect();
        MsgCountLayoutPlan { buf_var: self.buf_var, pool_var, is_indexed: matches!(self.buf_shape, BufShape::Indexed { .. }), tag_fields }
    }

    pub(super) fn detail_label(&self, program: &Program) -> String {
        let var_name = &program.vars[self.buf_var.idx()].name;
        let hidden: Vec<String> = self.hidden_fields.iter().map(FieldKey::display_name).collect();
        format!("{var_name} (anonymous {})", hidden.join(", "))
    }

    pub(super) fn is_constrained(&self) -> bool {
        !self.residual_init_props.is_empty()
            || !self.residual_constraints.is_empty()
            || !self.action_constraints.is_empty()
            || !self.action_props.is_empty()
            || self.discharged_init_safe
            || self.discharged_constraint
    }
}

/// Convert a finite atomic domain `atoms` into a runtime-evaluable HIR set
/// expression (NEVER emitting `ExprKind::CfgLiteral`, which runtime/compile
/// tiers do not evaluate).
pub(super) fn domain_atoms_to_runtime_expr(program: &Program, cfg: &Config, atoms: &BTreeSet<Atom>, span: Span) -> Option<Expr> {
    if atoms.is_empty() {
        return None;
    }
    let cfg_const_value = |name: &str| -> Option<&CfgValue> {
        cfg.constants.iter().rev().find_map(|b| match b {
            ConstBinding::Value { name: n, value, module: None } if n == name => Some(value),
            _ => None,
        })
    };
    // 1. Prefer an exact `.cfg` set constant (`Values = {v1, v2}`, `Proc = {p1, p2, p3}`, etc.).
    for (i, cdecl) in program.consts.iter().enumerate() {
        if cdecl.arity != 0 {
            continue;
        }
        if let Some(CfgValue::Set(elems)) = cfg_const_value(&cdecl.name) {
            let mut set = BTreeSet::new();
            let mut ok = true;
            for item in elems {
                match cfg_atom(item) {
                    Some(a) => {
                        set.insert(a);
                    }
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && &set == atoms {
                return Some(Expr::new(ExprKind::Const(ConstId(i as u32)), span));
            }
        }
    }
    // 2. Otherwise build `{e1, e2, ...}` from literals and scalar `.cfg` constants.
    let mut exprs = Vec::with_capacity(atoms.len());
    for atom in atoms {
        if let Some(e) = atom.expr(span) {
            exprs.push(e);
            continue;
        }
        if let Atom::Model(name) = atom {
            let mut found = None;
            for (i, cdecl) in program.consts.iter().enumerate() {
                if cdecl.arity != 0 {
                    continue;
                }
                if let Some(CfgValue::ModelValue(mv)) = cfg_const_value(&cdecl.name) {
                    if mv.as_str() == name.as_ref() {
                        found = Some(Expr::new(ExprKind::Const(ConstId(i as u32)), span));
                        break;
                    }
                }
            }
            exprs.push(found?);
        } else {
            return None;
        }
    }
    Some(Expr::new(ExprKind::SetEnum(exprs), span))
}

/// Build the projected `VIEW` tuple replacing `plan.buf_var` with its nested
/// per-tag bucket-cardinality map:
/// - Indexed: `[i \in DOMAIN R |-> [t0 \in D0 |-> ... Cardinality({m \in R[i] : ...}) ...]]`
/// - Scalar: `[t0 \in D0 |-> ... Cardinality({m \in R : ...}) ...]`
pub(super) fn build_msg_count_view(program: &Program, plan: &MessageCountPlan, span: Span) -> Expr {
    let mut next_lid = 0u32;
    let mut alloc_local = || {
        let id = LocalId(next_lid);
        next_lid += 1;
        id
    };

    let build_count_body = |buf_expr: Expr, alloc: &mut dyn FnMut() -> LocalId| -> Expr {
        if plan.tag_fields.is_empty() {
            return Expr::new(ExprKind::Builtin { op: B::Cardinality, args: vec![buf_expr] }, span);
        }
        let tag_locals: Vec<LocalId> = (0..plan.tag_fields.len()).map(|_| alloc()).collect();
        let msg_local = alloc();
        let mut preds = Vec::with_capacity(plan.tag_fields.len());
        for (fk, &tl) in plan.tag_fields.iter().zip(&tag_locals) {
            let proj = fk.project_expr(Expr::new(ExprKind::Local(msg_local), span), span);
            let eq = Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![proj, Expr::new(ExprKind::Local(tl), span)] }, span);
            preds.push(eq);
        }
        let pred = if preds.len() == 1 { preds.pop().unwrap() } else { Expr::new(ExprKind::And(preds), span) };
        let filtered =
            Expr::new(ExprKind::SetFilter { bound: Bound { vars: BoundVars::Many(vec![msg_local]), set: buf_expr }, pred }, span);
        let mut acc = Expr::new(ExprKind::Builtin { op: B::Cardinality, args: vec![filtered] }, span);
        for (&tl, dom_expr) in tag_locals.iter().zip(&plan.tag_dom_exprs).rev() {
            acc = Expr::new(
                ExprKind::FnConstruct { bounds: vec![Bound { vars: BoundVars::Many(vec![tl]), set: dom_expr.clone() }], body: acc },
                span,
            );
        }
        acc
    };

    let buf_view_item = match &plan.buf_shape {
        BufShape::Scalar => build_count_body(Expr::new(ExprKind::Var(plan.buf_var), span), &mut alloc_local),
        BufShape::Indexed { .. } => {
            let idx_local = alloc_local();
            let dom_r = Expr::new(ExprKind::Builtin { op: B::Domain, args: vec![Expr::new(ExprKind::Var(plan.buf_var), span)] }, span);
            let r_at_i = Expr::new(
                ExprKind::FnApp {
                    func: Expr::new(ExprKind::Var(plan.buf_var), span),
                    args: vec![Expr::new(ExprKind::Local(idx_local), span)],
                },
                span,
            );
            let inner = build_count_body(r_at_i, &mut alloc_local);
            Expr::new(
                ExprKind::FnConstruct { bounds: vec![Bound { vars: BoundVars::Many(vec![idx_local]), set: dom_r }], body: inner },
                span,
            )
        }
    };

    let items = (0..program.vars.len())
        .map(|vi| {
            let vid = VarId(vi as u32);
            if vid == plan.buf_var {
                buf_view_item.clone()
            } else {
                Expr::new(ExprKind::Var(vid), program.vars[vi].span)
            }
        })
        .collect();
    Expr::new(ExprKind::Tuple(items), span)
}

/// Shared normalization context for safety and temporal message-count analysis.
pub(super) struct NormalizedInput<'a> {
    pub(super) expand: SymNormalizer<'a>,
    pub(super) const_info: BTreeMap<ConstId, ConstInfo<'a>>,
    pub(super) init_norm: Expr,
    pub(super) init_branches: Vec<Branch>,
    pub(super) step_branches: Vec<Branch>,
    pub(super) next_norm: Expr,
    pub(super) owned_spec: super::OwnedCheckSpec,
    pub(super) domains: Domains,
}

pub(super) fn prepare_normalized<'a>(
    program: &'a Program,
    cfg: &'a Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
) -> Option<NormalizedInput<'a>> {
    if !sym_totality::cfg_constants_supported(program, cfg) {
        return None;
    }
    let mut expand = SymNormalizer::for_phase_with_config(program, cfg);
    let const_info = sym_totality::collect_const_info(program, cfg);
    let norm_expr = |ex: &mut SymNormalizer<'a>, e: &Expr| -> Option<Expr> {
        let n = ex.normalize(e)?;
        let s = simplify_pure_const_with(&n, &const_info);
        desugar_except_at(&s)
    };
    let init_norm = norm_expr(&mut expand, init)?;
    let next_norm = norm_expr(&mut expand, next)?;
    let owned_spec = spec.try_map(|e| norm_expr(&mut expand, e))?;
    let init_branches = branches_with_if(&init_norm).or_else(|| branches(&init_norm))?;
    let step_branches = branches_with_if(&next_norm).or_else(|| branches(&next_norm))?;
    if init_branches.is_empty() || step_branches.is_empty() {
        return None;
    }
    let domains = Domains::infer(program, cfg, &init_branches, &step_branches)?;
    Some(NormalizedInput { expand, const_info, init_norm, init_branches, step_branches, next_norm, owned_spec, domains })
}

/// Derive a standalone safety/constrained `MessageCountCertificate` projection.
pub fn message_count_projection_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
) -> Option<FieldProjection> {
    let input = prepare_normalized(program, cfg, init, next, spec)?;
    if spec.is_constrained() && !sym_totality::check_projection_observations_total(program, cfg, init, next, spec) {
        return None;
    }
    let plan = analyze::analyze_message_count(program, cfg, &input, None)?;
    let view = build_msg_count_view(program, &plan, init.span);
    let open = emit::emit_standalone(program, &plan)?;
    let lean = input.expand.attach_const_subst(open)?;
    let fields = vec![plan.detail_label(program)];
    let msg_count_layout = Some(plan.layout_plan());
    Some(FieldProjection {
        ordered: None,
        msg_count_layout,
        view,
        fields,
        certificate: ProofCertificate::new(ProofCertKind::MessageCount, lean),
        mathematical_counter_arithmetic: false,
    })
}

/// Derive a standalone temporal (`WF`/`SF`/LTL) `MessageCountCertificate` projection.
pub fn message_count_temporal_projection_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
) -> Option<FieldProjection> {
    let mut input = prepare_normalized(program, cfg, init, next, spec)?;
    if spec.is_constrained() && !sym_totality::check_projection_observations_total(program, cfg, init, next, spec) {
        return None;
    }
    let owned_temporal = temporal.try_map(|e| {
        let n = input.expand.normalize(e)?;
        let s = simplify_pure_const_with(&n, &input.const_info);
        desugar_except_at(&s)
    })?;
    let plan = analyze::analyze_message_count(program, cfg, &input, Some(&owned_temporal))?;
    let view = build_msg_count_view(program, &plan, init.span);
    let open = emit::emit_standalone(program, &plan)?;
    let lean = input.expand.attach_const_subst(open)?;
    let fields = vec![plan.detail_label(program)];
    let msg_count_layout = Some(plan.layout_plan());
    Some(FieldProjection {
        ordered: None,
        msg_count_layout,
        view,
        fields,
        certificate: ProofCertificate::new(ProofCertKind::MessageCountTemporal, lean),
        mathematical_counter_arithmetic: false,
    })
}

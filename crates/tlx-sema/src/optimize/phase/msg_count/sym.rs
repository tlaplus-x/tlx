//! Connected `MessageCountSymRule` certificate emitter composing Konnov–Widder
//! sender-anonymous message-counting (`MessageCountCertificate.lean`) with
//! generic recursive equivariant symmetry (`EquivSymCertificate.lean`,
//! `OrbitQuotient.lean`, `TemporalSymCertificate.lean`) over one shared concrete
//! source model.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config};

use crate::{builtins::Builtin as B, hir::*, optimize::lean::literal, Program};

use super::super::{
    branches, branches_with_if,
    cert::OpenCert,
    domain::{Atom, Domains},
    equiv_sym::{
        classify_key_set_for_int_group, collect_const_bindings,
        ir::{ExprId, FormId},
        lower::LowerCtx,
        output as equiv_out, sort_check, validate_typed_groups, AtomKey, ConstOracle, GroupInfo, GroupMask, MovedKeys,
    },
    expr_alpha_eq, max_local, mentions_var,
    spec::{CertifiedSymmetry, CheckSpec, OwnedTemporalSpec, ProofCertKind, ScalarsetLayout, SymGroup, SymGroupKind, TemporalSpec},
    sym_norm::{desugar_except_at, SymNormalizer},
    sym_totality::{self, MvType, Shape, TotalityChecker},
    temporal_sym, unwrap_tlc_eval,
};
use super::analyze::{analyze_message_count, split_angle_step};
use super::observe::{decompose_fair_subscript, push_prime_to_vars, rewrite_to_count_expr, verify_tag_only_reads, ObsCtx};
use super::{build_msg_count_view, BufShape, FieldKey, MessageCountPlan, NormalizedInput, PoolSpec};

const SAFETY_EXTRA_AXIOMS: [&str; 3] = ["msg_count_certificate", "sym_certificate", "orbit_key_equivalent"];

const CONSTRAINED_AXIOMS: [&str; 2] = ["constrained_certificate", "constrained_optimization_correct"];

const TEMPORAL_AXIOMS: [&str; 5] =
    ["trace_projects", "quotient_trace_lifts", "temporal_optimization_correct", "orbit_finite", "quotient_lasso_lifts"];

/// Certify Konnov–Widder message-counting projection followed by generic
/// equivariant full-product symmetry for safety specs.
#[allow(clippy::too_many_arguments)]
pub(in crate::optimize::phase) fn symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    installed_view: &Expr,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    certify_msg_count_sym_core(program, cfg, init, next, spec, None, groups, installed_view, oracle)
}

/// Certify Konnov–Widder message-counting projection followed by Emerson–Sistla
/// full-product temporal symmetry (with two-stage concrete periodic lasso
/// lifting) for liveness specs.
#[allow(clippy::too_many_arguments)]
pub fn temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: TemporalSpec<'_>,
    groups: &[SymGroup],
    installed_view: &Expr,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    certify_msg_count_sym_core(program, cfg, init, next, spec, Some(temporal), groups, installed_view, oracle)
}

#[derive(Clone, Debug)]
struct SymDomSpec {
    lean_def_name: String,
    lean_expr: String,
    shape: Shape,
    layout: ScalarsetLayout,
}

enum LoweredStateAtom {
    Pred(FormId),
    Enabled(FormId),
}

enum LoweredFairAction {
    WholeNext,
    Form(FormId),
    Branches(Vec<usize>),
}

enum LoweredActionAtom {
    Form(FormId),
    Angle { action: LoweredFairAction, sub_mentions_buf: bool, sub_form: FormId },
}

struct LoweredFair {
    action: LoweredFairAction,
    sub_form: FormId,
    raw_enabled_form: FormId,
}

struct LoweredBundle {
    pool_expr: ExprId,
    init_forms: Vec<FormId>,
    step_forms: Vec<FormId>,
    obs_form: FormId,
    init_obs_form: FormId,
    constraint_form: FormId,
    action_constraint_form: FormId,
    action_obs_form: FormId,
    state_atoms: Vec<LoweredStateAtom>,
    action_atoms: Vec<LoweredActionAtom>,
    fairness: Vec<LoweredFair>,
}

fn desugar_owned_temporal(t: &OwnedTemporalSpec) -> Option<OwnedTemporalSpec> {
    Some(OwnedTemporalSpec {
        state_atoms: t.state_atoms.iter().map(desugar_except_at).collect::<Option<_>>()?,
        action_atoms: t.action_atoms.iter().map(desugar_except_at).collect::<Option<_>>()?,
        fairness: t
            .fairness
            .iter()
            .map(|f| {
                Some(super::super::spec::OwnedTemporalFairness {
                    strong: f.strong,
                    step: desugar_except_at(&f.step)?,
                    enabled_pred: match &f.enabled_pred {
                        Some(ep) => Some(desugar_except_at(ep)?),
                        None => None,
                    },
                })
            })
            .collect::<Option<_>>()?,
    })
}

fn build_witness_sorts(
    has_var_sorts: bool,
    idx_dom_opt: Option<&SymDomSpec>,
    tag_doms: &[SymDomSpec],
    ctx: &mut LowerCtx<'_>,
) -> Option<Option<Vec<sort_check::SortTy>>> {
    if !has_var_sorts {
        return Some(None);
    }
    let mut env = Vec::new();
    for td in tag_doms {
        env.push(sort_check::SortTy::from_layout(&td.layout, ctx)?);
    }
    if let Some(id) = idx_dom_opt {
        env.push(sort_check::SortTy::from_layout(&id.layout, ctx)?);
    }
    // `check_form_sort` expects innermost-first env order (De Bruijn 0 at index 0).
    env.reverse();
    Some(Some(env))
}

#[allow(clippy::too_many_arguments)]
fn certify_msg_count_sym_core(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: Option<TemporalSpec<'_>>,
    groups: &[SymGroup],
    installed_view: &Expr,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    if !super::super::cfg_constants_supported(program, cfg) {
        return None;
    }
    let (groups, all_keys) = validate_typed_groups(groups)?;
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(&groups, &const_bindings, oracle)?;
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize_with_current_state(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e))?;
    let norm_spec = owned_spec.as_spec();
    let owned_temporal = match temporal {
        Some(t) => Some(t.try_map(|e| norm.normalize_with_current_state(e))?),
        None => None,
    };

    // Desugar `EXCEPT @` for message-count analysis (mirroring standalone `msg_count`).
    let init_des = desugar_except_at(&init_norm)?;
    let next_des = desugar_except_at(&next_norm)?;
    let owned_spec_des = norm_spec.try_map(desugar_except_at)?;
    let owned_temporal_des = match &owned_temporal {
        Some(t) => Some(desugar_owned_temporal(t)?),
        None => None,
    };
    let init_branches = branches_with_if(&init_des).or_else(|| branches(&init_des))?;
    let step_branches = branches_with_if(&next_des).or_else(|| branches(&next_des))?;
    if init_branches.is_empty() || step_branches.is_empty() {
        return None;
    }
    let domains = Domains::infer(program, cfg, &init_branches, &step_branches)?;
    let input = NormalizedInput {
        expand: SymNormalizer::for_phase_with_config(program, cfg),
        const_info: sym_totality::collect_const_info(program, cfg),
        init_norm: init_des,
        next_norm: next_des,
        init_branches,
        step_branches,
        owned_spec: owned_spec_des,
        domains,
    };
    let plan = analyze_message_count(program, cfg, &input, owned_temporal_des.as_ref())?;
    if !expr_alpha_eq(&build_msg_count_view(program, &plan, init.span), installed_view) {
        return None;
    }

    let const_info = sym_totality::collect_const_info(program, cfg);
    let totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
        program,
        &groups,
        &all_keys,
        const_info,
        &init_norm,
        &next_norm,
        None,
        norm.rec_ops.clone(),
        None,
        oracle,
    );
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]) {
        return None;
    }
    if let Some(ref ot) = owned_temporal {
        if !temporal_sym::check_temporal_totality(&totality, &next_norm, ot, false) {
            return None;
        }
    }
    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let orig_var_layouts = if has_int { Some(totality.extract_var_layouts()?) } else { None };
    let core_vars: Vec<VarId> = (0..program.vars.len()).map(|i| VarId(i as u32)).filter(|&v| v != plan.buf_var).collect();

    let (idx_dom_opt, tag_doms, ident_doms, count_map_shape, count_map_layout) =
        classify_plan_domains(program, cfg, &plan, &groups, &all_keys, &totality, init.span)?;
    let mut totality_red = totality;
    totality_red.override_var_shape(plan.buf_var, count_map_shape);

    let mut plan_lower = plan.clone();
    plan_lower.tag_dom_exprs = tag_doms.iter().map(|d| d.lower_dom_expr.clone()).collect();

    let mut ctx = LowerCtx::new_with_oracle(program, &groups, &all_keys, &const_bindings, &totality_red, oracle);
    let idx_dom_opt = match idx_dom_opt {
        Some(d) => Some(finalize_sym_dom(d, &mut ctx)?),
        None => None,
    };
    let tag_doms: Vec<SymDomSpec> = tag_doms.into_iter().map(|d| finalize_sym_dom(d, &mut ctx)).collect::<Option<_>>()?;
    let ident_doms: Vec<SymDomSpec> = ident_doms.into_iter().map(|d| finalize_sym_dom(d, &mut ctx)).collect::<Option<_>>()?;

    let lowered = lower_all_forms(program, &plan_lower, &core_vars, &input, idx_dom_opt.as_ref(), &tag_doms, &mut ctx, init.span)?;
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let red_var_layouts = orig_var_layouts.as_ref().map(|orig| {
        let mut out = orig.clone();
        out[plan.buf_var.idx()] = count_map_layout.clone();
        out
    });
    let view_layout = red_var_layouts.as_ref().map(|ls| ScalarsetLayout::Tuple(ls.clone()).normalize());
    let var_sorts = equiv_out::build_var_sorts(red_var_layouts.as_deref(), &mut ctx)?;
    let witness_sorts = build_witness_sorts(var_sorts.is_some(), idx_dom_opt.as_ref(), &tag_doms, &mut ctx)?;
    if let (Some(ref vs), Some(ref ws)) = (&var_sorts, &witness_sorts) {
        if !verify_reduced_sorts(&ctx, &groups, vs, ws, &lowered) {
            return None;
        }
    }

    let is_temporal = temporal.is_some();
    let cert_open = render_sym_cert(
        program,
        &plan,
        &core_vars,
        &groups,
        idx_dom_opt.as_ref(),
        &tag_doms,
        &ident_doms,
        &mut ctx,
        &lowered,
        var_sorts.as_deref(),
        witness_sorts.as_deref(),
        &init_norm,
        is_temporal,
    )?;
    let lean = norm.attach_const_subst(cert_open)?;
    let kind = if is_temporal { ProofCertKind::MessageCountTemporalSymmetry } else { ProofCertKind::MessageCountSymmetry };
    Some(CertifiedSymmetry { kind, certificate: lean, var_layouts: orig_var_layouts, view_layout })
}

struct PendingDom {
    sym_groups: Vec<usize>,
    fixed_atoms: Vec<Atom>,
    lean_def_name: String,
    shape: Shape,
    layout: ScalarsetLayout,
    lower_dom_expr: Expr,
}

fn shape_single_int_group(sh: &Shape) -> Option<usize> {
    match sh {
        Shape::IntKey { groups: mask } if mask.count_ones() == 1 => Some(mask.trailing_zeros() as usize),
        _ => None,
    }
}

fn shape_for_classified_dom(sym_groups: &[usize], fixed_atoms: &[Atom], groups: &[GroupInfo]) -> (Shape, ScalarsetLayout) {
    if sym_groups.len() == 1 && fixed_atoms.is_empty() && groups[sym_groups[0]].kind == SymGroupKind::Int {
        let gi = sym_groups[0];
        return (Shape::IntKey { groups: 1u16 << gi }, ScalarsetLayout::IntKey(gi as u16));
    }
    let mut mask: GroupMask = 0;
    let mut has_model = false;
    let mut has_str = false;
    for &gi in sym_groups {
        mask |= 1u16 << gi;
        match groups[gi].kind {
            SymGroupKind::Model => has_model = true,
            SymGroupKind::Str => has_str = true,
            SymGroupKind::Int => {}
        }
    }
    let mut fixed_models = BTreeSet::new();
    let mut fixed_strs = BTreeSet::new();
    for a in fixed_atoms {
        match a {
            Atom::Model(s) => {
                has_model = true;
                fixed_models.insert(s.clone());
            }
            Atom::Str(s) => {
                has_str = true;
                fixed_strs.insert(s.clone());
            }
            Atom::Num(_) | Atom::Bool(_) => {}
        }
    }
    let sh = if has_model && !has_str {
        let mut mv_ty: Option<MvType> = None;
        for &gi in sym_groups {
            for k in &groups[gi].keys {
                let t = MvType::of_name(k);
                mv_ty = Some(match mv_ty {
                    None => t,
                    Some(prev) if prev == t => prev,
                    Some(_) => MvType::Unknown,
                });
            }
        }
        for s in &fixed_models {
            let t = MvType::of_name(s);
            mv_ty = Some(match mv_ty {
                None => t,
                Some(prev) if prev == t => prev,
                Some(_) => MvType::Unknown,
            });
        }
        Shape::Model { groups: mask, mv_type: mv_ty.unwrap_or(MvType::Untyped), unmoved: Some(Arc::new(fixed_models)) }
    } else if has_str && !has_model {
        Shape::Str { groups: mask, unmoved: Some(Arc::new(fixed_strs)) }
    } else if fixed_atoms.iter().all(|a| matches!(a, Atom::Num(_))) && sym_groups.is_empty() {
        let lo = fixed_atoms
            .iter()
            .filter_map(|a| match a {
                Atom::Num(n) => i32::try_from(*n).ok(),
                _ => None,
            })
            .min();
        let hi = fixed_atoms
            .iter()
            .filter_map(|a| match a {
                Atom::Num(n) => i32::try_from(*n).ok(),
                _ => None,
            })
            .max();
        Shape::Int(lo.zip(hi))
    } else if fixed_atoms.iter().all(|a| matches!(a, Atom::Bool(_))) && sym_groups.is_empty() {
        Shape::Bool
    } else {
        Shape::Top
    };
    (sh, ScalarsetLayout::Plain)
}

fn lower_expr_for_dom(
    program: &Program,
    cfg: &Config,
    atoms: &BTreeSet<Atom>,
    sym_groups: &[usize],
    fixed_atoms: &[Atom],
    groups: &[GroupInfo],
    span: Span,
) -> Option<Expr> {
    // If the domain is a single `Int` group, emit `CfgLiteral(Set(int_keys))` so
    // `LowerCtx` lowers it directly to `Expr.groupSet (1 << gi)`.
    if sym_groups.len() == 1 && fixed_atoms.is_empty() && groups[sym_groups[0]].kind == SymGroupKind::Int {
        let g = &groups[sym_groups[0]];
        let lit = Arc::new(CfgValue::Set(g.int_keys.iter().map(|&k| CfgValue::Int(i64::from(k))).collect()));
        return Some(Expr::new(ExprKind::CfgLiteral(lit), span));
    }
    super::domain_atoms_to_runtime_expr(program, cfg, atoms, span)
}

#[allow(clippy::type_complexity)]
fn classify_plan_domains(
    program: &Program,
    cfg: &Config,
    plan: &MessageCountPlan,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    totality: &TotalityChecker<'_>,
    span: Span,
) -> Option<(Option<PendingDom>, Vec<PendingDom>, Vec<PendingDom>, Shape, ScalarsetLayout)> {
    // 1. Index domain (when `R` is `[Idx -> SUBSET Elem]`).
    let idx_dom_opt = match &plan.buf_shape {
        BufShape::Scalar => None,
        BufShape::Indexed { idx_atoms, .. } => {
            let idx_int_group = match totality.var_shapes().get(plan.buf_var.idx()) {
                Some(Shape::Func { dom, .. }) => shape_single_int_group(dom),
                _ => None,
            };
            let (sg, fa) = classify_key_set_for_int_group(idx_atoms, groups, all_keys, idx_int_group)?;
            let (shape, layout) = shape_for_classified_dom(&sg, &fa, groups);
            let lower_dom_expr = lower_expr_for_dom(program, cfg, idx_atoms, &sg, &fa, groups, span)?;
            Some(PendingDom { sym_groups: sg, fixed_atoms: fa, lean_def_name: "idxDom".into(), shape, layout, lower_dom_expr })
        }
    };

    // Helper to look up the verified concrete `Shape` of one element field `fk`.
    let elem_field_shape = |fk: &FieldKey| -> Option<&Shape> {
        let elem_sh = match &plan.pool {
            PoolSpec::Var(bv) => match totality.var_shapes().get(bv.idx()) {
                Some(Shape::Set { elem, .. }) => Some(elem.as_ref()),
                _ => None,
            },
            PoolSpec::ConstExpr(_) => match totality.var_shapes().get(plan.buf_var.idx()) {
                Some(Shape::Func { range, .. }) => match range.as_ref() {
                    Shape::Set { elem, .. } => Some(elem.as_ref()),
                    _ => None,
                },
                Some(Shape::Set { elem, .. }) => Some(elem.as_ref()),
                _ => None,
            },
        }?;
        match (fk, elem_sh) {
            (FieldKey::Record(name), Shape::Record(fs)) => fs.get(name),
            (FieldKey::TupleIdx(pos), Shape::Tuple(ts)) => ts.get(pos.checked_sub(1)?),
            _ => None,
        }
    };

    // 2. Tag field domains.
    let mut tag_doms = Vec::with_capacity(plan.tag_fields.len());
    for (idx, fk) in plan.tag_fields.iter().enumerate() {
        let atoms = plan.elem.fields.get(fk)?;
        let ig = elem_field_shape(fk).and_then(shape_single_int_group);
        let (sg, fa) = classify_key_set_for_int_group(atoms, groups, all_keys, ig)?;
        let (shape, layout) = shape_for_classified_dom(&sg, &fa, groups);
        let lower_dom_expr = lower_expr_for_dom(program, cfg, atoms, &sg, &fa, groups, span)?;
        tag_doms.push(PendingDom { sym_groups: sg, fixed_atoms: fa, lean_def_name: format!("tagDom{idx}"), shape, layout, lower_dom_expr });
    }

    // 3. Hidden identity field domains.
    let mut ident_doms = Vec::with_capacity(plan.hidden_fields.len());
    for (idx, fk) in plan.hidden_fields.iter().enumerate() {
        let atoms = plan.elem.fields.get(fk)?;
        let ig = elem_field_shape(fk).and_then(shape_single_int_group);
        let (sg, fa) = classify_key_set_for_int_group(atoms, groups, all_keys, ig)?;
        let (shape, layout) = shape_for_classified_dom(&sg, &fa, groups);
        let lower_dom_expr = lower_expr_for_dom(program, cfg, atoms, &sg, &fa, groups, span)?;
        ident_doms.push(PendingDom {
            sym_groups: sg,
            fixed_atoms: fa,
            lean_def_name: format!("identDom{idx}"),
            shape,
            layout,
            lower_dom_expr,
        });
    }
    if ident_doms.is_empty() {
        return None;
    }

    // 4. Construct nested count-map `Shape` and `ScalarsetLayout` via the single
    //    shared `build_count_map_layout` owner.
    let max_bucket = i32::try_from(plan.hidden_domain_cardinality()).ok();
    let mut map_shape = Shape::Int(max_bucket.map(|hi| (0, hi)));
    for (td, fk) in tag_doms.iter().zip(&plan.tag_fields).rev() {
        let card = u32::try_from(plan.elem.fields.get(fk).map_or(0, BTreeSet::len)).ok();
        map_shape = Shape::Func { dom: Box::new(td.shape.clone()), exact_dom: true, range: Box::new(map_shape), max_dom: card };
    }
    if let Some(ref id) = idx_dom_opt {
        let idx_card = match &plan.buf_shape {
            BufShape::Indexed { idx_atoms, .. } => u32::try_from(idx_atoms.len()).ok(),
            BufShape::Scalar => None,
        };
        map_shape = Shape::Func { dom: Box::new(id.shape.clone()), exact_dom: true, range: Box::new(map_shape), max_dom: idx_card };
    }
    let tag_layouts: Vec<ScalarsetLayout> = tag_doms.iter().map(|d| d.layout.clone()).collect();
    let map_layout = super::build_count_map_layout(idx_dom_opt.as_ref().map(|d| d.layout.clone()), &tag_layouts);
    Some((idx_dom_opt, tag_doms, ident_doms, map_shape, map_layout))
}

fn finalize_sym_dom(pending: PendingDom, ctx: &mut LowerCtx<'_>) -> Option<SymDomSpec> {
    let mut parts: Vec<String> = Vec::new();
    for &gi in &pending.sym_groups {
        ctx.mark_group_used(1u16 << gi);
        parts.push(format!("(SymDomain.group (sizes := groupSizes) ⟨{gi}, by decide⟩)"));
    }
    let mut fixed_atom_ids = Vec::with_capacity(pending.fixed_atoms.len());
    for fa in &pending.fixed_atoms {
        let ak = AtomKey::from_key_free_atom(fa, ctx.all_keys())?;
        fixed_atom_ids.push(ctx.atom_id_of(ak));
    }
    if !fixed_atom_ids.is_empty() {
        let ids_str = fixed_atom_ids.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
        parts.push(format!("(SymDomain.atoms (sizes := groupSizes) ops [{ids_str}])"));
    }
    if parts.is_empty() {
        return None;
    }
    let lean_expr = parts.into_iter().reduce(|acc, p| format!("(SymDomain.sum {acc} {p})"))?;
    Some(SymDomSpec { lean_def_name: pending.lean_def_name, lean_expr, shape: pending.shape, layout: pending.layout })
}

fn lower_conj_expr(exprs: &[Expr], span: Span) -> Expr {
    match exprs {
        [] => Expr::new(ExprKind::Bool(true), span),
        [one] => one.clone(),
        many => Expr::new(ExprKind::And(many.to_vec()), span),
    }
}

fn lower_step_branch_form(
    sb: &super::StepBranchPlan,
    plan: &MessageCountPlan,
    idx_dom_opt: Option<&SymDomSpec>,
    tag_doms: &[SymDomSpec],
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
    span: Span,
) -> Option<FormId> {
    ctx.with_scope(|scope| {
        let mut tag_lids = Vec::with_capacity(tag_doms.len());
        for td in tag_doms {
            let lid = LocalId(*next_local);
            *next_local += 1;
            scope.bind_local_with_shape(lid, td.shape.clone());
            tag_lids.push(lid);
        }
        let idx_lid_opt = idx_dom_opt.map(|id| {
            let lid = LocalId(*next_local);
            *next_local += 1;
            scope.bind_local_with_shape(lid, id.shape.clone());
            lid
        });

        let active_insert = sb.msg_local.map(|ml| (&sb.idx_expr, ml));
        let mut msg_tag_map: Vec<(LocalId, Vec<(FieldKey, LocalId)>)> = Vec::new();
        if let Some(ml) = sb.msg_local {
            let mapping: Vec<(FieldKey, LocalId)> = plan.tag_fields.iter().cloned().zip(tag_lids.iter().copied()).collect();
            msg_tag_map.push((ml, mapping));
        }
        let mut rewritten = Vec::with_capacity(sb.residual_terms.len() + 1);
        for t in &sb.residual_terms {
            rewritten.push(rewrite_to_count_expr(t, plan, active_insert, &msg_tag_map, next_local)?);
        }
        if let (Some(idx_lid), Some(ref ix_e)) = (idx_lid_opt, &sb.idx_expr) {
            let ix_rew = rewrite_to_count_expr(ix_e, plan, active_insert, &msg_tag_map, next_local)?;
            rewritten.push(Expr::new(ExprKind::Builtin { op: B::Eq, args: vec![ix_rew, Expr::new(ExprKind::Local(idx_lid), span)] }, span));
        }
        let body = lower_conj_expr(&rewritten, span);
        let full = if sb.residual_bounds.is_empty() {
            body
        } else {
            let mut new_bounds = Vec::with_capacity(sb.residual_bounds.len());
            for b in &sb.residual_bounds {
                let ns = rewrite_to_count_expr(&b.set, plan, active_insert, &msg_tag_map, next_local)?;
                new_bounds.push(Bound { vars: b.vars.clone(), set: ns });
            }
            Expr::new(ExprKind::Quant { kind: QuantKind::Exists, bounds: new_bounds, body }, span)
        };
        scope.lower_form_ir(&full, true)
    })
}

fn lower_fair_action_spec(
    action_expr: &Expr,
    plan: &MessageCountPlan,
    input: &NormalizedInput<'_>,
    obs_ctx: &ObsCtx<'_>,
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
) -> Option<LoweredFairAction> {
    if expr_alpha_eq(action_expr, &input.next_norm) {
        return Some(LoweredFairAction::WholeNext);
    }
    let mut dummy_obs = BTreeSet::new();
    if verify_tag_only_reads(action_expr, obs_ctx, &mut dummy_obs, 0) {
        let rew = rewrite_to_count_expr(action_expr, plan, None, &[], next_local)?;
        return Some(LoweredFairAction::Form(ctx.lower_form_ir(&rew, true)?));
    }
    let f_bs = branches_with_if(action_expr).or_else(|| branches(action_expr))?;
    let mut matched = Vec::with_capacity(f_bs.len());
    for fb in &f_bs {
        let pos = input.step_branches.iter().position(|sb| branches_alpha_eq(fb, sb))?;
        matched.push(pos);
    }
    if matched.is_empty() {
        return None;
    }
    Some(LoweredFairAction::Branches(matched))
}

/// Lower an optional action/fairness subscript `sub` using the shared
/// recursive [`decompose_fair_subscript`] decomposition, returning
/// `(has_bare_buf, retained_change_form)`. Fails closed (`None`) whenever any
/// leaf cannot be primed, rewritten to count-map expressions, and lowered.
fn lower_subscript_form(
    sub_opt: Option<&Expr>,
    plan: &MessageCountPlan,
    obs_ctx: &ObsCtx<'_>,
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
    span: Span,
) -> Option<(bool, FormId)> {
    let Some(sub) = sub_opt else {
        return Some((false, ctx.form_truth(true)?));
    };
    let mut dummy_obs = BTreeSet::new();
    let decomp = decompose_fair_subscript(sub, obs_ctx, &mut dummy_obs)?;
    if decomp.retained_leaves.is_empty() {
        return Some((decomp.has_bare_buf, ctx.form_truth(false)?));
    }
    let mut disjuncts = Vec::with_capacity(decomp.retained_leaves.len());
    for leaf in &decomp.retained_leaves {
        let primed_leaf = push_prime_to_vars(leaf)?;
        let rew_primed = rewrite_to_count_expr(&primed_leaf, plan, None, &[], next_local)?;
        let rew_unprimed = rewrite_to_count_expr(leaf, plan, None, &[], next_local)?;
        disjuncts.push(Expr::new(ExprKind::Builtin { op: B::Neq, args: vec![rew_primed, rew_unprimed] }, span));
    }
    let change_expr = match disjuncts.len() {
        1 => disjuncts.pop().unwrap(),
        _ => Expr::new(ExprKind::Or(disjuncts), span),
    };
    let form = ctx.lower_form_ir(&change_expr, true)?;
    Some((decomp.has_bare_buf, form))
}

fn lower_action_atom(
    aa: &Expr,
    plan: &MessageCountPlan,
    input: &NormalizedInput<'_>,
    obs_ctx: &ObsCtx<'_>,
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
    span: Span,
) -> Option<LoweredActionAtom> {
    let (act_expr, sub_opt) = split_angle_step(aa);
    if sub_opt.is_some() {
        let action = lower_fair_action_spec(&act_expr, plan, input, obs_ctx, ctx, next_local)?;
        let (sub_mentions_buf, sub_form) = lower_subscript_form(sub_opt.as_ref(), plan, obs_ctx, ctx, next_local, span)?;
        return Some(LoweredActionAtom::Angle { action, sub_mentions_buf, sub_form });
    }
    let mut dummy_obs = BTreeSet::new();
    if verify_tag_only_reads(aa, obs_ctx, &mut dummy_obs, 0) {
        let rew = rewrite_to_count_expr(aa, plan, None, &[], next_local)?;
        return Some(LoweredActionAtom::Form(ctx.lower_form_ir(&rew, true)?));
    }
    let action = lower_fair_action_spec(&act_expr, plan, input, obs_ctx, ctx, next_local)?;
    let (sub_mentions_buf, sub_form) = lower_subscript_form(None, plan, obs_ctx, ctx, next_local, span)?;
    Some(LoweredActionAtom::Angle { action, sub_mentions_buf, sub_form })
}

fn lower_fairness_obligations(
    plan: &MessageCountPlan,
    input: &NormalizedInput<'_>,
    obs_ctx: &ObsCtx<'_>,
    ctx: &mut LowerCtx<'_>,
    next_local: &mut u32,
    span: Span,
) -> Option<Vec<LoweredFair>> {
    let mut fairness = Vec::with_capacity(plan.fairness.len());
    for f in &plan.fairness {
        let action = lower_fair_action_spec(&f.action_expr, plan, input, obs_ctx, ctx, next_local)?;
        let (has_bare_buf, sub_form) = lower_subscript_form(f.sub_expr.as_ref(), plan, obs_ctx, ctx, next_local, span)?;
        if has_bare_buf != f.sub_mentions_buf {
            return None;
        }
        let raw_enabled_form = if f.enabled_is_graph {
            ctx.form_truth(true)?
        } else {
            let ep = f.raw_enabled_expr.as_ref()?;
            let rew = rewrite_to_count_expr(ep, plan, None, &[], next_local)?;
            ctx.lower_form_ir(&rew, false)?
        };
        fairness.push(LoweredFair { action, sub_form, raw_enabled_form });
    }
    Some(fairness)
}

#[allow(clippy::too_many_arguments)]
fn lower_all_forms(
    _program: &Program,
    plan: &MessageCountPlan,
    core_vars: &[VarId],
    input: &NormalizedInput<'_>,
    idx_dom_opt: Option<&SymDomSpec>,
    tag_doms: &[SymDomSpec],
    ctx: &mut LowerCtx<'_>,
    span: Span,
) -> Option<LoweredBundle> {
    let mut next_local = max_local(&input.init_norm).max(max_local(&input.next_norm)) + 100;
    let pool_e = plan.pool.expr(span);
    if mentions_var(&pool_e, plan.buf_var) {
        return None;
    }
    let pool_expr = ctx.lower_expr_ir_with_vars(&pool_e, core_vars)?;

    let mut init_forms = Vec::with_capacity(plan.init_branches.len());
    for ib in &plan.init_branches {
        let mut rewritten = Vec::with_capacity(ib.residual_terms.len());
        for t in &ib.residual_terms {
            rewritten.push(rewrite_to_count_expr(t, plan, None, &[], &mut next_local)?);
        }
        let body = lower_conj_expr(&rewritten, span);
        let full = if ib.bounds.is_empty() {
            body
        } else {
            let mut new_bounds = Vec::with_capacity(ib.bounds.len());
            for b in &ib.bounds {
                let ns = rewrite_to_count_expr(&b.set, plan, None, &[], &mut next_local)?;
                new_bounds.push(Bound { vars: b.vars.clone(), set: ns });
            }
            Expr::new(ExprKind::Quant { kind: QuantKind::Exists, bounds: new_bounds, body }, span)
        };
        init_forms.push(ctx.lower_form_ir(&full, false)?);
    }

    let step_forms: Vec<FormId> = plan
        .step_branches
        .iter()
        .map(|sb| lower_step_branch_form(sb, plan, idx_dom_opt, tag_doms, ctx, &mut next_local, span))
        .collect::<Option<_>>()?;

    let mut lower_pred_list = |exprs: &[Expr], allow_prime: bool| -> Option<FormId> {
        if exprs.is_empty() {
            return ctx.form_truth(true);
        }
        let rew: Vec<Expr> = exprs.iter().map(|e| rewrite_to_count_expr(e, plan, None, &[], &mut next_local)).collect::<Option<_>>()?;
        ctx.lower_form_ir(&lower_conj_expr(&rew, span), allow_prime)
    };
    let obs_form = lower_pred_list(&plan.residual_invariants, false)?;
    let init_obs_form = lower_pred_list(&plan.residual_init_props, false)?;
    let constraint_form = lower_pred_list(&plan.residual_constraints, false)?;
    let action_constraint_form = lower_pred_list(&plan.action_constraints, true)?;
    let action_obs_form = lower_pred_list(&plan.action_props, true)?;

    let mut state_atoms = Vec::with_capacity(plan.state_atoms.len());
    for sa in &plan.state_atoms {
        let sa_u = unwrap_tlc_eval(sa);
        if let ExprKind::Builtin { op: B::Enabled, args } = &*sa_u.kind {
            if let [arg0] = args.as_slice() {
                let rew = rewrite_to_count_expr(arg0, plan, None, &[], &mut next_local)?;
                state_atoms.push(LoweredStateAtom::Enabled(ctx.lower_form_ir(&rew, true)?));
                continue;
            }
        }
        let rew = rewrite_to_count_expr(sa, plan, None, &[], &mut next_local)?;
        state_atoms.push(LoweredStateAtom::Pred(ctx.lower_form_ir(&rew, false)?));
    }

    let obs_ctx = ObsCtx::new(plan.buf_var, matches!(plan.buf_shape, BufShape::Indexed { .. }), &plan.elem);
    let mut action_atoms = Vec::with_capacity(plan.action_atoms.len());
    for aa in &plan.action_atoms {
        action_atoms.push(lower_action_atom(aa, plan, input, &obs_ctx, ctx, &mut next_local, span)?);
    }

    let fairness = lower_fairness_obligations(plan, input, &obs_ctx, ctx, &mut next_local, span)?;
    Some(LoweredBundle {
        pool_expr,
        init_forms,
        step_forms,
        obs_form,
        init_obs_form,
        constraint_form,
        action_constraint_form,
        action_obs_form,
        state_atoms,
        action_atoms,
        fairness,
    })
}

fn branches_alpha_eq(a: &super::super::Branch, b: &super::super::Branch) -> bool {
    if a.bounds.len() != b.bounds.len() || a.terms.len() != b.terms.len() {
        return false;
    }
    let span = Span::default();
    let wrap = |br: &super::super::Branch| -> Expr {
        let body = lower_conj_expr(&br.terms, span);
        if br.bounds.is_empty() {
            body
        } else {
            Expr::new(ExprKind::Quant { kind: QuantKind::Exists, bounds: br.bounds.clone(), body }, span)
        }
    };
    expr_alpha_eq(&wrap(a), &wrap(b))
}

fn verify_reduced_sorts(
    ctx: &LowerCtx<'_>,
    groups: &[GroupInfo],
    var_sorts: &[sort_check::SortTy],
    witness_sorts: &[sort_check::SortTy],
    lowered: &LoweredBundle,
) -> bool {
    let check_closed = |fid: FormId| sort_check::check_form_sort(&ctx.ir, groups, &ctx.atoms, var_sorts, &[], fid);
    if !lowered.init_forms.iter().all(|&f| check_closed(f)) {
        return false;
    }
    if !lowered.step_forms.iter().all(|&f| sort_check::check_form_sort(&ctx.ir, groups, &ctx.atoms, var_sorts, witness_sorts, f)) {
        return false;
    }
    for fid in [lowered.obs_form, lowered.init_obs_form, lowered.constraint_form, lowered.action_constraint_form, lowered.action_obs_form] {
        if !check_closed(fid) {
            return false;
        }
    }
    for sa in &lowered.state_atoms {
        let fid = match sa {
            LoweredStateAtom::Pred(f) | LoweredStateAtom::Enabled(f) => *f,
        };
        if !check_closed(fid) {
            return false;
        }
    }
    for aa in &lowered.action_atoms {
        match aa {
            LoweredActionAtom::Form(f) => {
                if !check_closed(*f) {
                    return false;
                }
            }
            LoweredActionAtom::Angle { action, sub_form, .. } => {
                if let LoweredFairAction::Form(af) = action {
                    if !check_closed(*af) {
                        return false;
                    }
                }
                if !check_closed(*sub_form) {
                    return false;
                }
            }
        }
    }
    for f in &lowered.fairness {
        if let LoweredFairAction::Form(af) = f.action {
            if !check_closed(af) {
                return false;
            }
        }
        if !check_closed(f.sub_form) || !check_closed(f.raw_enabled_form) {
            return false;
        }
    }
    true
}

fn build_sym_decls_and_axioms(constrained: bool, is_temporal: bool) -> (String, Vec<&'static str>) {
    let mut decls = String::new();
    let mut axioms: Vec<&'static str> = SAFETY_EXTRA_AXIOMS.to_vec();
    decls.push_str(
        "def rawBefore := (model ops).concrete\n\
         def before := (model ops).reachableBefore\n\
         def intermediate := (model ops).intermediate\n\
         def after := (model ops).reduced\n\
         def rawAfter := (model ops).rawReduced\n\
         def stage1Project := (model ops).stage1Project\n\
         def project := (model ops).project\n\
         def rawProject := (model ops).rawProject\n\
         theorem msg_count_certificate : Certificate (before ops) (intermediate ops) (stage1Project ops) :=\n\
         \x20 (model ops).msg_count_certificate\n\
         theorem sym_certificate : Certificate (intermediate ops) (after ops) (model ops).oqReachable.symProject :=\n\
         \x20 (model ops).sym_certificate\n\
         theorem certificate : Certificate (before ops) (after ops) (project ops) :=\n\
         \x20 (model ops).certificate\n\
         theorem optimization_correct :\n\
         \x20 (∀ s, Reachable (rawBefore ops) s → (rawBefore ops).safe s) ↔\n\
         \x20 (∀ q, Reachable (rawAfter ops) q → (rawAfter ops).safe q) :=\n\
         \x20 (model ops).optimization_correct\n\
         theorem specification_correct :\n\
         \x20 (∀ s, Reachable (withStuttering (rawBefore ops)) s → (rawBefore ops).safe s) ↔\n\
         \x20 (∀ q, Reachable (withStuttering (rawAfter ops)) q → (rawAfter ops).safe q) :=\n\
         \x20 (model ops).specification_correct\n\
         theorem counterexample_lifts {q} (hq : Reachable (rawAfter ops) q) (bad : ¬ (rawAfter ops).safe q) :\n\
         \x20 ∃ s, Reachable (rawBefore ops) s ∧ rawProject ops s = q ∧ ¬ (rawBefore ops).safe s :=\n\
         \x20 (model ops).counterexample_lifts hq bad\n\
         theorem deadlock_preserved {s : (model ops).mcModel.ConcreteState} (hs : Reachable (rawBefore ops) s) :\n\
         \x20 (¬ ∃ t, (rawBefore ops).next s t) ↔ (¬ ∃ q, (rawAfter ops).next (rawProject ops s) q) :=\n\
         \x20 (model ops).deadlock_preserved hs\n\
         theorem orbit_key_equivalent (r1 r2 : (model ops).RState) :\n\
         \x20 (model ops).oq.symProject r1 = (model ops).oq.symProject r2 ↔ (model ops).oq.Orbit r1 r2 :=\n\
         \x20 (model ops).orbit_key_equivalent r1 r2\n",
    );
    if constrained {
        decls.push_str(
            "def constrainedBefore := reachableConstrainedSystem (model ops).mcModel.constrainedConcrete\n\
             def constrainedAfter := (model ops).oqReachable.constrainedReduced\n\
             theorem constrained_certificate :\n\
             \x20 ConstrainedCertificate (constrainedBefore ops) (constrainedAfter ops) (project ops) :=\n\
             \x20 (model ops).constrained_certificate\n\
             theorem constrained_optimization_correct :\n\
             \x20 ConstrainedSafe (model ops).mcModel.constrainedConcrete ↔\n\
             \x20 ConstrainedSafe (model ops).oq.constrainedReduced :=\n\
             \x20 (model ops).constrained_optimization_correct\n",
        );
        axioms.extend_from_slice(&CONSTRAINED_AXIOMS);
    }
    if is_temporal {
        decls.push_str(
            "theorem trace_projects (σ : Nat → (model ops).mcModel.ConcreteState)\n\
             \x20 (hσ : (model ops).mcModel.ConcreteFairTrace σ) :\n\
             \x20 let τ : Nat → QState (model ops).oq := fun n => rawProject ops (σ n)\n\
             \x20 let lbl : Nat → StepLabel ActionAtomCount FairCount :=\n\
             \x20   fun n => (model ops).temporalSystem.concreteLabel ((model ops).mcModel.project (σ n)) ((model ops).mcModel.project (σ (n + 1)))\n\
             \x20 (model ops).temporalSystem.QuotientFairTrace τ lbl ∧\n\
             \x20   ∀ φ n, (model ops).mcModel.evalConcreteLtl φ σ n ↔ (model ops).temporalSystem.evalQuotientLtl φ τ lbl n :=\n\
             \x20 (model ops).trace_projects σ hσ\n\
             theorem quotient_trace_lifts (τ : Nat → QState (model ops).oq)\n\
             \x20 (lbl : Nat → StepLabel ActionAtomCount FairCount)\n\
             \x20 (hτ : (model ops).temporalSystem.QuotientFairTrace τ lbl) :\n\
             \x20 ∃ σ : Nat → (model ops).mcModel.ConcreteState,\n\
             \x20   (model ops).mcModel.ConcreteFairTrace σ ∧\n\
             \x20   (∀ n, rawProject ops (σ n) = τ n) ∧\n\
             \x20   (∀ φ n, (model ops).mcModel.evalConcreteLtl φ σ n ↔ (model ops).temporalSystem.evalQuotientLtl φ τ lbl n) :=\n\
             \x20 (model ops).quotient_trace_lifts τ lbl hτ\n\
             theorem temporal_optimization_correct (φ : LtlFormula StateAtomCount ActionAtomCount) :\n\
             \x20 (∀ σ, (model ops).mcModel.ConcreteFairTrace σ → (model ops).mcModel.evalConcreteLtl φ σ 0) ↔\n\
             \x20 (∀ τ lbl, (model ops).temporalSystem.QuotientFairTrace τ lbl → (model ops).temporalSystem.evalQuotientLtl φ τ lbl 0) :=\n\
             \x20 (model ops).temporal_optimization_correct φ\n\
             theorem orbit_finite (q : QState (model ops).oq) :\n\
             \x20 ∃ orbit_cover : List (model ops).RState, ∀ r', (model ops).oq.symProject r' = q → r' ∈ orbit_cover :=\n\
             \x20 (model ops).orbit_finite q\n\
             theorem quotient_lasso_lifts\n\
             \x20 (lasso : QuotientLasso (model ops).temporalSystem)\n\
             \x20 (hfair : (model ops).temporalSystem.QuotientFairTrace lasso.trace lasso.labels)\n\
             \x20 (orbit_cover : List (model ops).RState)\n\
             \x20 (hcover : ∀ r', (model ops).oq.symProject r' = lasso.cycleEntry → r' ∈ orbit_cover) :\n\
             \x20 ∃ (cl : ConcreteLasso (model ops).mcModel.ConcreteState) (i j : Nat),\n\
             \x20   i < j ∧\n\
             \x20   j ≤ orbit_cover.length ∧\n\
             \x20   cl.prefixLen = lasso.pref.length + i * lasso.cyc.length + (j - i) * lasso.cyc.length ∧\n\
             \x20   cl.cycleLen = (j - i) * lasso.cyc.length ∧\n\
             \x20   (model ops).mcModel.ConcreteFairTrace cl.trace ∧\n\
             \x20   (∀ n, rawProject ops (cl.trace n) = lasso.trace n) ∧\n\
             \x20   (∀ φ, (model ops).mcModel.evalConcreteLtl φ cl.trace 0 ↔\n\
             \x20     (model ops).temporalSystem.evalQuotientLtl φ lasso.trace lasso.labels 0) :=\n\
             \x20 (model ops).quotient_lasso_lifts lasso hfair orbit_cover hcover\n",
        );
        axioms.extend_from_slice(&TEMPORAL_AXIOMS);
    }
    (decls, axioms)
}

fn render_fair_action_spec(ctx: &mut LowerCtx<'_>, act: &LoweredFairAction) -> Option<String> {
    Some(match act {
        LoweredFairAction::WholeNext => "FairActionSpec.wholeNext".to_string(),
        LoweredFairAction::Form(fid) => format!("(FairActionSpec.form {})", ctx.render_form_committed(*fid)?),
        LoweredFairAction::Branches(bs) => {
            let items: Vec<String> = bs.iter().map(|&b| format!("⟨{b}, by decide⟩")).collect();
            format!("(FairActionSpec.branches [{}])", items.join(", "))
        }
    })
}

#[allow(clippy::too_many_arguments)]
fn render_sym_cert(
    program: &Program,
    plan: &MessageCountPlan,
    core_vars: &[VarId],
    groups: &[GroupInfo],
    idx_dom_opt: Option<&SymDomSpec>,
    tag_doms: &[SymDomSpec],
    ident_doms: &[SymDomSpec],
    ctx: &mut LowerCtx<'_>,
    lowered: &LoweredBundle,
    var_sorts: Option<&[sort_check::SortTy]>,
    witness_sorts: Option<&[sort_check::SortTy]>,
    initial: &Expr,
    is_temporal: bool,
) -> Option<OpenCert> {
    let var_count = program.vars.len();
    let core_count = core_vars.len();
    let constrained = plan.is_constrained();
    let namespace = if is_temporal { "GeneratedMessageCountTemporalSymmetry" } else { "GeneratedMessageCountSymmetry" };

    let mut field_atom_ids: BTreeMap<FieldKey, usize> = BTreeMap::new();
    if !plan.elem.is_tuple {
        for fk in plan.elem.fields.keys() {
            if let FieldKey::Record(name) = fk {
                let id = ctx.atom_id_of(AtomKey::Str(name.clone()));
                field_atom_ids.insert(fk.clone(), id);
            }
        }
    }

    let mut var_to_core = vec![None; var_count];
    for (ci, &v) in core_vars.iter().enumerate() {
        var_to_core[v.idx()] = Some(ci);
    }

    let pool_rendered = ctx.render_expr_committed(lowered.pool_expr)?;
    let init_rendered: Vec<String> = lowered.init_forms.iter().map(|&f| ctx.render_form_committed(f)).collect::<Option<_>>()?;
    let step_rendered: Vec<String> = lowered.step_forms.iter().map(|&f| ctx.render_form_committed(f)).collect::<Option<_>>()?;
    let obs_rendered = ctx.render_form_committed(lowered.obs_form)?;
    let init_obs_rendered = ctx.render_form_committed(lowered.init_obs_form)?;
    let constraint_rendered = ctx.render_form_committed(lowered.constraint_form)?;
    let action_constraint_rendered = ctx.render_form_committed(lowered.action_constraint_form)?;
    let action_obs_rendered = ctx.render_form_committed(lowered.action_obs_form)?;

    let mut state_atoms_rendered = Vec::with_capacity(lowered.state_atoms.len());
    for sa in &lowered.state_atoms {
        match sa {
            LoweredStateAtom::Pred(f) => state_atoms_rendered.push(format!("(StateAtomForm.pred {})", ctx.render_form_committed(*f)?)),
            LoweredStateAtom::Enabled(f) => {
                state_atoms_rendered.push(format!("(StateAtomForm.enabled {})", ctx.render_form_committed(*f)?))
            }
        }
    }
    let mut action_atoms_rendered = Vec::with_capacity(lowered.action_atoms.len());
    for aa in &lowered.action_atoms {
        match aa {
            LoweredActionAtom::Form(f) => {
                action_atoms_rendered.push(format!("(ActionAtomSpec.form {})", ctx.render_form_committed(*f)?));
            }
            LoweredActionAtom::Angle { action, sub_mentions_buf, sub_form } => {
                let act_s = render_fair_action_spec(ctx, action)?;
                let sub_s = ctx.render_form_committed(*sub_form)?;
                action_atoms_rendered.push(format!("(ActionAtomSpec.angle {act_s} {sub_mentions_buf} {sub_s})"));
            }
        }
    }
    let mut fair_action_rendered = Vec::with_capacity(lowered.fairness.len());
    let mut fair_sub_rendered = Vec::with_capacity(lowered.fairness.len());
    let mut fair_raw_enabled_rendered = Vec::with_capacity(lowered.fairness.len());
    for f in &lowered.fairness {
        fair_action_rendered.push(render_fair_action_spec(ctx, &f.action)?);
        fair_sub_rendered.push(ctx.render_form_committed(f.sub_form)?);
        fair_raw_enabled_rendered.push(ctx.render_form_committed(f.raw_enabled_form)?);
    }

    let mut out = String::new();
    for src in [
        include_str!("../../PipelineCertificate.lean"),
        include_str!("../../TemporalLogic.lean"),
        include_str!("../../MessageCountCertificate.lean"),
        include_str!("../../EquivSymCertificate.lean"),
        include_str!("../../OrbitQuotient.lean"),
        include_str!("../../TemporalSymCertificate.lean"),
        include_str!("../../MessageCountSymCertificate.lean"),
    ] {
        out.push('\n');
        out.push_str(src);
    }
    writeln!(
        out,
        "\nnamespace TlxOptimization.{namespace}\n\
         open TlxOptimization PipelineRule MessageCountRule EquivRule TemporalSymRule MessageCountSymRule\n\
         noncomputable section\n"
    )
    .unwrap();

    equiv_out::write_common_header(&mut out, groups, var_count, ctx, initial);
    writeln!(out, "abbrev VarCount : Nat := {var_count}").unwrap();
    writeln!(out, "abbrev CoreCount : Nat := {core_count}").unwrap();
    writeln!(out, "abbrev InitCount : Nat := {}", plan.init_branches.len()).unwrap();
    writeln!(out, "abbrev StepCount : Nat := {}", plan.step_branches.len()).unwrap();
    writeln!(out, "abbrev StateAtomCount : Nat := {}", state_atoms_rendered.len()).unwrap();
    writeln!(out, "abbrev ActionAtomCount : Nat := {}", action_atoms_rendered.len()).unwrap();
    writeln!(out, "abbrev FairCount : Nat := {}", lowered.fairness.len()).unwrap();
    writeln!(out, "def bufferVarName : String := {}", literal(&program.vars[plan.buf_var.idx()].name)).unwrap();

    write_var_map(&mut out, var_count, &var_to_core);
    super::emit::write_plan_tables(&mut out, plan);
    write_forms_sym(
        &mut out,
        &pool_rendered,
        &init_rendered,
        &step_rendered,
        &obs_rendered,
        &init_obs_rendered,
        &constraint_rendered,
        &action_constraint_rendered,
        &action_obs_rendered,
        &state_atoms_rendered,
        &action_atoms_rendered,
        &fair_action_rendered,
        &fair_sub_rendered,
        &fair_raw_enabled_rendered,
    );

    if let (Some(vs), Some(ws)) = (var_sorts, witness_sorts) {
        equiv_out::write_sort_defs(&mut out, groups, vs, &ctx.atoms);
        write_sorts_valid_sym(
            &mut out,
            ws,
            plan.init_branches.len(),
            plan.step_branches.len(),
            state_atoms_rendered.len(),
            action_atoms_rendered.len(),
            lowered.fairness.len(),
        );
    }

    write_domains_and_model(&mut out, plan, idx_dom_opt, tag_doms, ident_doms, &field_atom_ids);
    let (decls, axioms) = build_sym_decls_and_axioms(constrained, is_temporal);
    Some(OpenCert::derived(out, &decls, &axioms, namespace, constrained))
}

fn write_var_map(out: &mut String, var_count: usize, var_to_core: &[Option<usize>]) {
    out.push_str("\ndef varMap (v : Fin ");
    writeln!(out, "{var_count}) : Fin CoreCount ⊕ Unit :=\n  match v.val with").unwrap();
    for (vi, mapped) in var_to_core.iter().enumerate() {
        match mapped {
            Some(ci) => writeln!(out, "  | {vi} => .inl ⟨{ci}, by decide⟩").unwrap(),
            None => writeln!(out, "  | {vi} => .inr ()").unwrap(),
        }
    }
    out.push_str("  | _ => .inr ()\n\n");
}

#[allow(clippy::too_many_arguments)]
fn write_forms_sym(
    out: &mut String,
    pool_rendered: &str,
    init_rendered: &[String],
    step_rendered: &[String],
    obs_rendered: &str,
    init_obs_rendered: &str,
    constraint_rendered: &str,
    action_constraint_rendered: &str,
    action_obs_rendered: &str,
    state_atoms_rendered: &[String],
    action_atoms_rendered: &[String],
    fair_action_rendered: &[String],
    fair_sub_rendered: &[String],
    fair_raw_enabled_rendered: &[String],
) {
    writeln!(out, "def poolExpr : EquivRule.Expr GroupCount (Fin CoreCount) := {pool_rendered}").unwrap();
    out.push_str("def initForm (ib : Fin InitCount) : Form GroupCount VarId :=\n  match ib.val with\n");
    for (i, s) in init_rendered.iter().enumerate() {
        writeln!(out, "  | {i} => {s}").unwrap();
    }
    out.push_str("  | _ => Form.truth false\n");

    out.push_str("def stepForm (sb : Fin StepCount) : Form GroupCount VarId :=\n  match sb.val with\n");
    for (i, s) in step_rendered.iter().enumerate() {
        writeln!(out, "  | {i} => {s}").unwrap();
    }
    out.push_str("  | _ => Form.truth false\n");

    writeln!(out, "def obsForm : Form GroupCount VarId := {obs_rendered}").unwrap();
    writeln!(out, "def initObsForm : Form GroupCount VarId := {init_obs_rendered}").unwrap();
    writeln!(out, "def constraintForm : Form GroupCount VarId := {constraint_rendered}").unwrap();
    writeln!(out, "def actionConstraintForm : Form GroupCount VarId := {action_constraint_rendered}").unwrap();
    writeln!(out, "def actionObsForm : Form GroupCount VarId := {action_obs_rendered}").unwrap();

    out.push_str("def stateAtomForm (i : Fin StateAtomCount) : StateAtomForm GroupCount VarId :=\n  match i.val with\n");
    for (i, s) in state_atoms_rendered.iter().enumerate() {
        writeln!(out, "  | {i} => {s}").unwrap();
    }
    out.push_str("  | _ => StateAtomForm.pred (Form.truth true)\n");

    out.push_str("def actionAtomForm (j : Fin ActionAtomCount) : ActionAtomSpec GroupCount VarCount StepCount :=\n  match j.val with\n");
    for (i, s) in action_atoms_rendered.iter().enumerate() {
        writeln!(out, "  | {i} => {s}").unwrap();
    }
    out.push_str("  | _ => ActionAtomSpec.form (Form.truth true)\n");

    out.push_str("def fairActionSpec (k : Fin FairCount) : FairActionSpec GroupCount VarCount StepCount :=\n  match k.val with\n");
    for (i, s) in fair_action_rendered.iter().enumerate() {
        writeln!(out, "  | {i} => {s}").unwrap();
    }
    out.push_str("  | _ => FairActionSpec.wholeNext\n");

    out.push_str("def fairSubForm (k : Fin FairCount) : Form GroupCount VarId :=\n  match k.val with\n");
    for (i, s) in fair_sub_rendered.iter().enumerate() {
        writeln!(out, "  | {i} => {s}").unwrap();
    }
    out.push_str("  | _ => Form.truth true\n");

    out.push_str("def fairRawEnabledForm (k : Fin FairCount) : Form GroupCount VarId :=\n  match k.val with\n");
    for (i, s) in fair_raw_enabled_rendered.iter().enumerate() {
        writeln!(out, "  | {i} => {s}").unwrap();
    }
    out.push_str("  | _ => Form.truth true\n\n");
}

fn write_sorts_valid_sym(
    out: &mut String,
    witness_sorts: &[sort_check::SortTy],
    init_count: usize,
    step_count: usize,
    state_atom_count: usize,
    action_atom_count: usize,
    fair_count: usize,
) {
    let ws_list = witness_sorts.iter().map(sort_check::SortTy::to_lean).collect::<Vec<_>>().join(", ");
    writeln!(out, "def witnessEnvSorts : List (SortTy GroupCount) := [{ws_list}]").unwrap();
    writeln!(
        out,
        "theorem sorts_valid :\n\
         \x20 (List.finRange {init_count}).all (fun ib => checkFormSort groupIsInt atomPos varSort [] (initForm ib)) &&\n\
         \x20 (List.finRange {step_count}).all (fun sb => checkFormSort groupIsInt atomPos varSort witnessEnvSorts (stepForm sb)) &&\n\
         \x20 checkFormSort groupIsInt atomPos varSort [] obsForm &&\n\
         \x20 checkFormSort groupIsInt atomPos varSort [] initObsForm &&\n\
         \x20 checkFormSort groupIsInt atomPos varSort [] constraintForm &&\n\
         \x20 checkFormSort groupIsInt atomPos varSort [] actionConstraintForm &&\n\
         \x20 checkFormSort groupIsInt atomPos varSort [] actionObsForm &&\n\
         \x20 (List.finRange {state_atom_count}).all (fun i => checkStateAtomFormSort groupIsInt atomPos varSort (stateAtomForm i)) &&\n\
         \x20 (List.finRange {action_atom_count}).all (fun j =>\n\
         \x20   match actionAtomForm j with\n\
         \x20   | .form f => checkFormSort groupIsInt atomPos varSort [] f\n\
         \x20   | .angle act _ sub =>\n\
         \x20       (match act with | .form f => checkFormSort groupIsInt atomPos varSort [] f | _ => true) &&\n\
         \x20       checkFormSort groupIsInt atomPos varSort [] sub) &&\n\
         \x20 (List.finRange {fair_count}).all (fun k =>\n\
         \x20   (match fairActionSpec k with | .form f => checkFormSort groupIsInt atomPos varSort [] f | _ => true) &&\n\
         \x20   checkFormSort groupIsInt atomPos varSort [] (fairSubForm k) &&\n\
         \x20   checkFormSort groupIsInt atomPos varSort [] (fairRawEnabledForm k)) = true := by decide\n\
         #print axioms sorts_valid\n"
    )
    .unwrap();
}

fn write_domains_and_model(
    out: &mut String,
    plan: &MessageCountPlan,
    idx_dom_opt: Option<&SymDomSpec>,
    tag_doms: &[SymDomSpec],
    ident_doms: &[SymDomSpec],
    field_atom_ids: &BTreeMap<FieldKey, usize>,
) {
    out.push_str("\nvariable {A : Type} [HasNatAtom A]\n\n");
    let ops_binder = |expr: &str| if expr.contains("ops") { "(ops : AtomOps A)" } else { "(_ops : AtomOps A)" };
    if let Some(id) = idx_dom_opt {
        writeln!(out, "abbrev {} {} : SymDomain groupSizes A := {}", id.lean_def_name, ops_binder(&id.lean_expr), id.lean_expr).unwrap();
    }
    for td in tag_doms {
        writeln!(out, "abbrev {} {} : SymDomain groupSizes A := {}", td.lean_def_name, ops_binder(&td.lean_expr), td.lean_expr).unwrap();
    }
    for ud in ident_doms {
        writeln!(out, "abbrev {} {} : SymDomain groupSizes A := {}", ud.lean_def_name, ops_binder(&ud.lean_expr), ud.lean_expr).unwrap();
    }

    // Build `tagNest`.
    let mut tag_nest_expr = "TagNest.nil".to_string();
    for td in tag_doms.iter().rev() {
        tag_nest_expr = format!("(TagNest.cons ({} ops) {tag_nest_expr})", td.lean_def_name);
    }
    writeln!(out, "abbrev tagNest {} : TagNest groupSizes A := {tag_nest_expr}", ops_binder(&tag_nest_expr)).unwrap();

    // Build `identDom` as right-nested `SymDomain.prod`.
    let mut ident_expr = format!("({} ops)", ident_doms.last().unwrap().lean_def_name);
    for ud in ident_doms[..ident_doms.len() - 1].iter().rev() {
        ident_expr = format!("(SymDomain.prod ({} ops) {ident_expr})", ud.lean_def_name);
    }
    writeln!(out, "abbrev identDom (ops : AtomOps A) : SymDomain groupSizes A := {ident_expr}").unwrap();

    // Build `elemVal` and `elemVal_rename`.
    let tag_accessor = |k: usize| -> String {
        let mut s = "e.1".to_string();
        for _ in 0..k {
            s.push_str(".2");
        }
        s.push_str(".1");
        s
    };
    let ident_accessor = |j: usize, total: usize| -> String {
        let mut s = "e.2".to_string();
        for _ in 0..j {
            s.push_str(".2");
        }
        if j + 1 < total {
            s.push_str(".1");
        }
        s
    };

    let field_raw = |fk: &FieldKey| -> String {
        if let Some(k) = plan.tag_fields.iter().position(|f| f == fk) {
            format!("({} ops).rawOf ({})", tag_doms[k].lean_def_name, tag_accessor(k))
        } else {
            let j = plan.hidden_fields.iter().position(|f| f == fk).unwrap();
            format!("({} ops).rawOf ({})", ident_doms[j].lean_def_name, ident_accessor(j, ident_doms.len()))
        }
    };

    let (elem_body, raw_simp_helper) = if plan.elem.is_tuple {
        let elems: Vec<String> = plan.elem.fields.keys().map(field_raw).collect();
        (format!("mkVal (.seq [{}])", elems.join(", ")), "renameRawList")
    } else {
        let pairs: Vec<String> = plan
            .elem
            .fields
            .keys()
            .map(|fk| {
                let aid = field_atom_ids[fk];
                format!("(.atom (ops.atomVal {aid}), {})", field_raw(fk))
            })
            .collect();
        (format!("mkVal (.fn [{}])", pairs.join(", ")), "renameRawPairs")
    };
    writeln!(
        out,
        "def elemVal (ops : AtomOps A) (e : (tagNest ops).Dom × (identDom ops).Dom) : Val groupSizes A :=\n  {elem_body}\n\
         theorem elemVal_rename (ops : AtomOps A) (p : GroupPerm groupSizes) (e : (tagNest ops).Dom × (identDom ops).Dom) :\n\
         \x20 renameVal p (elemVal ops e) = elemVal ops ((tagNest ops).toSymDomain.rename p e.1, (identDom ops).rename p e.2) := by\n\
         \x20 simp only [elemVal, renameVal_mk, renameRaw, {raw_simp_helper}, SymDomain.rawOf_rename]\n\n\
         variable (ops : AtomOps A)\n"
    )
    .unwrap();

    let idx_spec_expr = match idx_dom_opt {
        None => "none".to_string(),
        Some(id) => format!("some ({} ops)", id.lean_def_name),
    };
    writeln!(
        out,
        "def model : MessageCountSymRule.SymModel groupSizes {} CoreCount InitCount StepCount StateAtomCount ActionAtomCount FairCount A where\n\
         \x20 ops := ops\n\
         \x20 idxSpec := {idx_spec_expr}\n\
         \x20 tagNest := tagNest ops\n\
         \x20 identDom := identDom ops\n\
         \x20 elemVal := elemVal ops\n\
         \x20 elemVal_rename := elemVal_rename ops\n\
         \x20 varMap := varMap\n\
         \x20 poolExpr := poolExpr\n\
         \x20 initKind := initKind\n\
         \x20 stepKind := stepKind\n\
         \x20 poolMonotone := poolMonotone\n\
         \x20 initPreserved := initPreserved\n\
         \x20 stepPreserved := stepPreserved\n\
         \x20 initForm := initForm\n\
         \x20 stepForm := stepForm\n\
         \x20 obsForm := obsForm\n\
         \x20 initObsForm := initObsForm\n\
         \x20 constraintForm := constraintForm\n\
         \x20 actionConstraintForm := actionConstraintForm\n\
         \x20 actionObsForm := actionObsForm\n\
         \x20 dischargedSafe := {}\n\
         \x20 dischargedInitSafe := {}\n\
         \x20 dischargedConstraint := {}\n\
         \x20 stateAtoms := stateAtomForm\n\
         \x20 actionAtoms := actionAtomForm\n\
         \x20 fairStrong := fairStrong\n\
         \x20 fairSubMentionsBuf := fairSubMentionsBuf\n\
         \x20 fairEnabledIsGraph := fairEnabledIsGraph\n\
         \x20 fairActionSpec := fairActionSpec\n\
         \x20 fairSubForm := fairSubForm\n\
         \x20 fairRawEnabledForm := fairRawEnabledForm\n",
        var_count_literal(plan, field_atom_ids),
        plan.discharged_safe,
        plan.discharged_init_safe,
        plan.discharged_constraint,
    )
    .unwrap();
}

fn var_count_literal(_plan: &MessageCountPlan, _field_atom_ids: &BTreeMap<FieldKey, usize>) -> &'static str {
    "VarCount"
}

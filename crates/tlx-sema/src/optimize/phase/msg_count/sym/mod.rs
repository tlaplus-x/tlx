//! Connected `MessageCountSymRule` certificate emitter composing Konnov–Widder
//! sender-anonymous message-counting projection (`MessageCountCertificate.lean`)
//! with generic recursive equivariant symmetry (`EquivSymCertificate.lean`,
//! `OrbitQuotient.lean`) and fair temporal symmetry (`TemporalSymCertificate.lean`,
//! `TemporalSymBridge.lean`) over one shared concrete source model.
//!
//! Responsibilities are split cleanly across:
//! - this module: safety & temporal entrypoints, installed-`VIEW` verification,
//!   `SymDom` domain classification across `Model`/`Str`/`Int` groups, totality &
//!   `sort_check` validation, and projected `ScalarsetLayout` construction;
//! - [`lower`]: `RuleIr` lowering of pool, `Init`/`Next` residual branches,
//!   observations, state atoms, and unified `SymActionSpec` / `lower_subscript_form`;
//! - [`output`]: standalone `GeneratedMessageCountSymmetry` and
//!   `GeneratedMessageCountTemporalSymmetry` Lean 4 rendering.

mod lower;
mod output;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config};

use crate::{builtins::Builtin as B, hir::*, Program};

use super::super::{
    branches, branches_with_if, cfg_constants_supported,
    domain::{Atom, Domains},
    equiv_sym::{
        classify_key_set_for_int_group, collect_const_bindings,
        ir::{RuleIr, SetPredId},
        lower::LowerCtx,
        sort_check::{self, SortTy},
        validate_typed_groups, AtomKey, ConstOracle, GroupInfo, GroupMask, MovedKeys,
    },
    expr_alpha_eq, expr_alpha_eq_with_locals, next_fresh_local, simplify_pure_const_with,
    spec::{CertifiedSymmetry, OwnedTemporalSpec, ProofCertKind, ScalarsetLayout, SymGroup, SymGroupKind, TemporalSpec},
    sym_norm::{desugar_except_at, SymNormalizer},
    sym_totality::{self, MvType, Shape, TotalityChecker},
    temporal_sym::check_temporal_totality,
    temporal_util::LoweredStateAtom,
    CheckSpec,
};
use super::{build_msg_count_view, find_verified_plans, BufShape, FieldAccess, MsgCountPlan, PoolSpec};

/// Equivariant finite domain partitioned into symmetric-group factors and fixed
/// key-free atoms, matching Lean's `MessageCountSymRule.SymDomSpec`.
#[derive(Clone, Debug)]
pub(super) struct SymDom {
    pub(super) mask: GroupMask,
    pub(super) sym_groups: Vec<usize>,
    pub(super) fixed_atoms: Vec<Atom>,
    pub(super) fixed_atom_ids: Vec<usize>,
    pub(super) int_group: Option<usize>,
}

/// Element field metadata matching Lean's `MessageCountSymRule.ElemFieldSpec`.
#[derive(Clone, Debug)]
pub(super) struct ElemFieldMeta {
    pub(super) is_tag: bool,
    pub(super) field_idx: usize,
    pub(super) name_atom: usize,
}

/// Certify Konnov–Widder message-counting projection composed with equivariant
/// full-product symmetry for the exact `installed_view` (`ProofCertKind::MessageCountSymmetry`).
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

/// Certify fair temporal Konnov–Widder message-counting projection composed with
/// Emerson–Sistla equivariant temporal symmetry for the exact `installed_view`
/// (`ProofCertKind::MessageCountTemporalSymmetry`).
#[allow(clippy::too_many_arguments)]
pub(in crate::optimize::phase) fn temporal_symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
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

struct PreparedSymInputs<'a> {
    const_bindings: BTreeMap<ConstId, &'a CfgValue>,
    norm: SymNormalizer<'a>,
    totality: TotalityChecker<'a>,
    var_layouts: Option<Vec<ScalarsetLayout>>,
    next_desugared: Expr,
    owned_spec: super::super::OwnedCheckSpec,
    domains: Domains,
    plan: MsgCountPlan,
    prep_temp: Option<super::PreparedTemporal>,
}

#[allow(clippy::too_many_arguments)]
fn prepare_sym_inputs<'a>(
    program: &'a Program,
    cfg: &'a Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    temporal: Option<TemporalSpec<'_>>,
    groups: &'a [GroupInfo],
    all_keys: &'a MovedKeys,
    installed_view: &Expr,
    oracle: Option<&'a dyn ConstOracle>,
) -> Option<PreparedSymInputs<'a>> {
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(groups, &const_bindings, oracle)?;
    let const_info = sym_totality::collect_const_info(program, cfg);

    let norm_desugar = |norm: &mut SymNormalizer<'a>, e: &Expr| -> Option<Expr> {
        let s = simplify_pure_const_with(&norm.normalize(e)?, &const_info);
        desugar_except_at(&s)
    };
    let init_desugared = norm_desugar(&mut norm, init)?;
    let next_desugared = norm_desugar(&mut norm, next)?;
    let owned_spec = spec.try_map(|e| norm_desugar(&mut norm, e))?;
    let norm_spec = owned_spec.as_spec();
    let owned_temporal: Option<OwnedTemporalSpec> = match temporal {
        Some(t) => Some(t.try_map(|e| norm_desugar(&mut norm, e))?),
        None => None,
    };

    let mut totality = TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
        program,
        groups,
        all_keys,
        const_info,
        &init_desugared,
        &next_desugared,
        None,
        norm.rec_ops.clone(),
        None,
        oracle,
    );
    totality.set_allow_unbounded_seq_len(true);
    if !totality.check_all_with_spec(&init_desugared, &next_desugared, norm_spec, &[]) {
        return None;
    }
    if let Some(ref temp) = owned_temporal {
        if !check_temporal_totality(&totality, &next_desugared, temp, false) {
            return None;
        }
    }

    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts = if has_int { Some(totality.extract_var_layouts()?) } else { None };
    let init_branches = branches_with_if(&init_desugared).or_else(|| branches(&init_desugared))?;
    let step_branches = branches_with_if(&next_desugared).or_else(|| branches(&next_desugared))?;
    if init_branches.is_empty() || step_branches.is_empty() {
        return None;
    }
    let domains = Domains::infer_with_bounded_choose(program, cfg, &init_branches, &step_branches)?;
    let verified = find_verified_plans(
        program,
        &domains,
        Some(&totality),
        &init_branches,
        &step_branches,
        &next_desugared,
        norm_spec,
        owned_temporal.as_ref(),
        init.span,
    );
    let (plan, prep_temp) = verified.into_iter().find(|(p, _)| view_matches_plan(program, cfg, &domains, p, installed_view, init.span))?;

    Some(PreparedSymInputs { const_bindings, norm, totality, var_layouts, next_desugared, owned_spec, domains, plan, prep_temp })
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
    if !cfg_constants_supported(program, cfg) {
        return None;
    }
    let (groups, all_keys) = validate_typed_groups(groups)?;
    let mut prep = prepare_sym_inputs(program, cfg, init, next, spec, temporal, &groups, &all_keys, installed_view, oracle)?;
    let norm_spec = prep.owned_spec.as_spec();

    let (idx_int_group, field_int_groups) = extract_int_groups_from_shapes(&prep.plan, &prep.totality);
    let (idx_dom_tmp, tag_doms_tmp) = classify_domains_preview(&prep.plan, &groups, &all_keys, idx_int_group, &field_int_groups)?;
    let count_shape = build_count_map_shape(&prep.plan, &idx_dom_tmp, &tag_doms_tmp, &groups)?;
    prep.totality.set_var_shape(prep.plan.buf_var, count_shape);

    let mut ctx = LowerCtx::new_with_oracle(program, &groups, &all_keys, &prep.const_bindings, &prep.totality, oracle);
    let idx_dom = classify_idx_domain(&prep.plan.buf_shape, &groups, &all_keys, idx_int_group, &mut ctx)?;
    let tag_doms: Vec<SymDom> = prep
        .plan
        .tag_indices
        .iter()
        .map(|&ti| classify_domain(&prep.plan.elem_shape.fields[ti].atoms, &groups, &all_keys, field_int_groups[ti], &mut ctx))
        .collect::<Option<_>>()?;
    let unobs_doms: Vec<SymDom> = prep
        .plan
        .unobs_indices
        .iter()
        .map(|&ui| classify_domain(&prep.plan.elem_shape.fields[ui].atoms, &groups, &all_keys, field_int_groups[ui], &mut ctx))
        .collect::<Option<_>>()?;
    let elem_fields = build_elem_field_metas(&prep.plan, &mut ctx);
    let rewrite_plan = build_equiv_rewrite_plan(&prep.plan, &idx_dom, &tag_doms, &groups, init.span)?;

    let mut fresh = next_fresh_local(program, std::slice::from_ref(&prep.next_desugared));
    let lowered = lower::lower_model(
        &prep.plan,
        &rewrite_plan,
        &prep.domains,
        &prep.totality,
        &idx_dom,
        &tag_doms,
        &groups,
        &prep.next_desugared,
        norm_spec,
        prep.prep_temp.as_ref(),
        &mut ctx,
        &mut fresh,
    )?;

    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let is_indexed = matches!(prep.plan.buf_shape, BufShape::Indexed { .. });
    let group_is_int: Vec<bool> = groups.iter().map(|g| g.kind == SymGroupKind::Int).collect();
    let var_sorts: Option<Vec<SortTy>> = match prep.var_layouts.as_deref() {
        Some(vls) => {
            if vls.len() != program.vars.len() {
                return None;
            }
            let mut vs: Vec<SortTy> = vls.iter().map(|l| SortTy::from_layout(l, &mut ctx)).collect::<Option<Vec<_>>>()?;
            vs[prep.plan.buf_var.idx()] = buf_count_sort(&group_is_int, is_indexed, &idx_dom, &tag_doms);
            Some(vs)
        }
        None => None,
    };
    if let Some(ref vs) = var_sorts {
        if !verify_sorts(&ctx.ir, &groups, &ctx.atoms, vs, prep.plan.buf_var, is_indexed, &idx_dom, &tag_doms, &unobs_doms, &lowered) {
            return None;
        }
    }

    let view_layout: Option<ScalarsetLayout> = prep.var_layouts.as_deref().map(|vls| {
        let dom_layout = |d: &SymDom| d.int_group.map_or(ScalarsetLayout::Plain, |g| ScalarsetLayout::IntKey(g as u16));
        let idx_layout = is_indexed.then(|| dom_layout(&idx_dom));
        let tag_layouts: Vec<ScalarsetLayout> = tag_doms.iter().map(dom_layout).collect();
        super::assemble_count_map_layout(program, &prep.plan, vls, idx_layout, &tag_layouts)
    });
    let is_temporal = prep.prep_temp.is_some();
    let open = output::render(&mut output::RenderSpec {
        program,
        plan: &prep.plan,
        groups: &groups,
        ctx: &mut ctx,
        orig_init: init,
        idx_dom: &idx_dom,
        tag_doms: &tag_doms,
        unobs_doms: &unobs_doms,
        elem_fields: &elem_fields,
        lowered: &lowered,
        constrained: norm_spec.is_constrained(),
        is_temporal,
        var_sorts: var_sorts.as_deref(),
    })?;
    let certificate = prep.norm.attach_const_subst(open)?;
    let kind = if is_temporal { ProofCertKind::MessageCountTemporalSymmetry } else { ProofCertKind::MessageCountSymmetry };
    Some(CertifiedSymmetry { kind, certificate, var_layouts: prep.var_layouts, view_layout })
}

fn classify_domains_preview(
    plan: &MsgCountPlan,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    idx_int_group: Option<usize>,
    field_int_groups: &[Option<usize>],
) -> Option<(SymDom, Vec<SymDom>)> {
    let idx = match &plan.buf_shape {
        BufShape::Scalar => {
            SymDom { mask: 0, sym_groups: Vec::new(), fixed_atoms: vec![Atom::Num(0)], fixed_atom_ids: Vec::new(), int_group: None }
        }
        BufShape::Indexed { idx_atoms, .. } => classify_domain_no_ctx(idx_atoms, groups, all_keys, idx_int_group)?,
    };
    let tags = plan
        .tag_indices
        .iter()
        .map(|&ti| classify_domain_no_ctx(&plan.elem_shape.fields[ti].atoms, groups, all_keys, field_int_groups[ti]))
        .collect::<Option<Vec<_>>>()?;
    Some((idx, tags))
}

fn classify_domain_no_ctx(atoms: &BTreeSet<Atom>, groups: &[GroupInfo], all_keys: &MovedKeys, int_group: Option<usize>) -> Option<SymDom> {
    let (sym_groups, fixed_atoms) = classify_key_set_for_int_group(atoms, groups, all_keys, int_group)?;
    if sym_groups.is_empty() && fixed_atoms.is_empty() {
        return None;
    }
    let mut mask: GroupMask = 0;
    for &gi in &sym_groups {
        mask |= 1u16 << gi;
    }
    Some(SymDom { mask, sym_groups, fixed_atoms, fixed_atom_ids: Vec::new(), int_group })
}

fn classify_domain(
    atoms: &BTreeSet<Atom>,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    int_group: Option<usize>,
    ctx: &mut LowerCtx<'_>,
) -> Option<SymDom> {
    let mut dom = classify_domain_no_ctx(atoms, groups, all_keys, int_group)?;
    if dom.mask != 0 {
        ctx.mark_group_used(dom.mask);
    }
    let mut ids = Vec::with_capacity(dom.fixed_atoms.len());
    for a in &dom.fixed_atoms {
        let ak = AtomKey::from_key_free_atom(a, all_keys)?;
        ids.push(ctx.atom_id_of(ak));
    }
    dom.fixed_atom_ids = ids;
    Some(dom)
}

fn classify_idx_domain(
    buf_shape: &BufShape,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    idx_int_group: Option<usize>,
    ctx: &mut LowerCtx<'_>,
) -> Option<SymDom> {
    match buf_shape {
        BufShape::Scalar => {
            let aid = ctx.atom_id_of(AtomKey::Int(0));
            Some(SymDom { mask: 0, sym_groups: Vec::new(), fixed_atoms: vec![Atom::Num(0)], fixed_atom_ids: vec![aid], int_group: None })
        }
        BufShape::Indexed { idx_atoms, .. } => classify_domain(idx_atoms, groups, all_keys, idx_int_group, ctx),
    }
}

fn build_elem_field_metas(plan: &MsgCountPlan, ctx: &mut LowerCtx<'_>) -> Vec<ElemFieldMeta> {
    let mut out = Vec::with_capacity(plan.elem_shape.fields.len());
    for (fi, f) in plan.elem_shape.fields.iter().enumerate() {
        let (is_tag, field_idx) = if let Some(tp) = plan.tag_indices.iter().position(|&t| t == fi) {
            (true, tp)
        } else {
            let up = plan.unobs_indices.iter().position(|&u| u == fi).expect("field in tag or unobs");
            (false, up)
        };
        let name_atom = match &f.access {
            FieldAccess::Record(name) => ctx.atom_id_of(AtomKey::Str(name.clone())),
            FieldAccess::Tuple(_) => 0,
        };
        out.push(ElemFieldMeta { is_tag, field_idx, name_atom });
    }
    out
}

fn single_int_group(shape: &Shape) -> Option<usize> {
    match shape {
        Shape::IntKey { groups } if groups.count_ones() == 1 => Some(groups.trailing_zeros() as usize),
        _ => None,
    }
}

fn extract_int_groups_from_shapes(plan: &MsgCountPlan, totality: &TotalityChecker<'_>) -> (Option<usize>, Vec<Option<usize>>) {
    let vshapes = totality.var_shapes();
    let idx_int_group = match plan.buf_shape {
        BufShape::Scalar => None,
        BufShape::Indexed { .. } => match vshapes.get(plan.buf_var.idx()) {
            Some(Shape::Func { dom, .. }) => single_int_group(dom),
            _ => None,
        },
    };
    let elem_shape = extract_elem_shape_from_totality(plan, totality);
    let field_int_groups = plan
        .elem_shape
        .fields
        .iter()
        .map(|f| {
            let fs = match (elem_shape.as_ref()?, &f.access) {
                (Shape::Record(map), FieldAccess::Record(name)) => map.get(name)?,
                (Shape::Tuple(ts), FieldAccess::Tuple(idx)) => ts.get(idx.checked_sub(1)?)?,
                (Shape::Seq { elem, .. }, FieldAccess::Tuple(_)) => elem.as_ref(),
                _ => return None,
            };
            single_int_group(fs)
        })
        .collect();
    (idx_int_group, field_int_groups)
}

fn extract_elem_shape_from_totality(plan: &MsgCountPlan, totality: &TotalityChecker<'_>) -> Option<Shape> {
    let vshapes = totality.var_shapes();
    let pool_elem = match &plan.pool {
        PoolSpec::Var(pv) => match vshapes.get(pv.idx()) {
            Some(Shape::Set { elem, .. }) => Some((**elem).clone()),
            _ => None,
        },
        PoolSpec::ConstExpr(pe) => match totality.infer_expr_shape(pe, false, &sym_totality::CheckEnv::default()) {
            Shape::Set { elem, .. } => Some((*elem).clone()),
            _ => None,
        },
    };
    if let Some(ref pe) = pool_elem {
        if !matches!(pe, Shape::Bottom | Shape::Top) {
            return pool_elem;
        }
    }
    let buf_sh = vshapes.get(plan.buf_var.idx())?;
    let set_sh = match (&plan.buf_shape, buf_sh) {
        (BufShape::Scalar, s) => s,
        (BufShape::Indexed { .. }, Shape::Func { range, .. }) => range.as_ref(),
        _ => return pool_elem,
    };
    match set_sh {
        Shape::Set { elem, .. } => Some((**elem).clone()),
        _ => pool_elem,
    }
}

pub(super) fn build_sym_dom_shape(dom: &SymDom, groups: &[GroupInfo]) -> Option<Shape> {
    if let Some(gi) = dom.int_group {
        return Some(Shape::IntKey { groups: 1u16 << gi });
    }
    let mut is_model = false;
    let mut is_str = false;
    let mut is_int = false;
    let mut is_bool = false;
    let mut unmoved_names: BTreeSet<Arc<str>> = BTreeSet::new();
    let mut mv_type: Option<MvType> = None;
    let mut int_lo = i32::MAX;
    let mut int_hi = i32::MIN;
    for &gi in &dom.sym_groups {
        match groups[gi].kind {
            SymGroupKind::Model => {
                is_model = true;
                for k in &groups[gi].keys {
                    let t = MvType::of_name(k);
                    mv_type = Some(match mv_type {
                        None => t,
                        Some(p) if p == t => p,
                        Some(_) => MvType::Unknown,
                    });
                }
            }
            SymGroupKind::Str => is_str = true,
            SymGroupKind::Int => return None,
        }
    }
    for a in &dom.fixed_atoms {
        match a {
            Atom::Model(m) => {
                is_model = true;
                unmoved_names.insert(m.clone());
                let t = MvType::of_name(m);
                mv_type = Some(match mv_type {
                    None => t,
                    Some(p) if p == t => p,
                    Some(_) => MvType::Unknown,
                });
            }
            Atom::Str(s) => {
                is_str = true;
                unmoved_names.insert(s.clone());
            }
            Atom::Num(n) => {
                is_int = true;
                let k = i32::try_from(*n).ok()?;
                int_lo = int_lo.min(k);
                int_hi = int_hi.max(k);
            }
            Atom::Bool(_) => is_bool = true,
        }
    }
    let kind_count = usize::from(is_model) + usize::from(is_str) + usize::from(is_int) + usize::from(is_bool);
    if kind_count != 1 {
        return None;
    }
    if is_model {
        Some(Shape::Model { groups: dom.mask, mv_type: mv_type.unwrap_or(MvType::Untyped), unmoved: Some(Arc::new(unmoved_names)) })
    } else if is_str {
        Some(Shape::Str { groups: dom.mask, unmoved: Some(Arc::new(unmoved_names)) })
    } else if is_int {
        Some(Shape::Int(Some((int_lo, int_hi))))
    } else {
        Some(Shape::Bool)
    }
}

fn build_count_map_shape(plan: &MsgCountPlan, idx_dom: &SymDom, tag_doms: &[SymDom], groups: &[GroupInfo]) -> Option<Shape> {
    let max_bucket = i32::try_from(plan.unobs_domain_size).ok()?;
    let mut cur = Shape::Int(Some((0, max_bucket)));
    for (&ti, tdom) in plan.tag_indices.iter().zip(tag_doms).rev() {
        let dom_sh = build_sym_dom_shape(tdom, groups)?;
        let dom_len = u32::try_from(plan.elem_shape.fields[ti].atoms.len()).ok()?;
        cur = Shape::Func { dom: Box::new(dom_sh), exact_dom: true, range: Box::new(cur), max_dom: Some(dom_len) };
    }
    if let BufShape::Indexed { idx_atoms, .. } = &plan.buf_shape {
        let idx_sh = build_sym_dom_shape(idx_dom, groups)?;
        let idx_len = u32::try_from(idx_atoms.len()).ok()?;
        cur = Shape::Func { dom: Box::new(idx_sh), exact_dom: true, range: Box::new(cur), max_dom: Some(idx_len) };
    }
    Some(cur)
}

fn build_sym_dom_expr(dom: &SymDom, groups: &[GroupInfo], span: Span) -> Option<Expr> {
    let mut parts: Vec<Expr> = Vec::new();
    for &gi in &dom.sym_groups {
        let g = &groups[gi];
        let set_val = match g.kind {
            SymGroupKind::Int => CfgValue::Set(g.int_keys.iter().map(|&k| CfgValue::Int(i64::from(k))).collect()),
            SymGroupKind::Model => CfgValue::Set(g.keys.iter().map(|k| CfgValue::ModelValue(k.to_string())).collect()),
            SymGroupKind::Str => CfgValue::Set(g.keys.iter().map(|k| CfgValue::Str(k.to_string())).collect()),
        };
        parts.push(Expr::new(ExprKind::CfgLiteral(Arc::new(set_val)), span));
    }
    if !dom.fixed_atoms.is_empty() {
        let elems: Vec<Expr> = dom
            .fixed_atoms
            .iter()
            .map(|a| match a {
                Atom::Num(n) => Expr::new(ExprKind::Num(*n), span),
                Atom::Bool(b) => Expr::new(ExprKind::Bool(*b), span),
                Atom::Str(s) => Expr::new(ExprKind::Str(s.clone()), span),
                Atom::Model(m) => Expr::new(ExprKind::CfgLiteral(Arc::new(CfgValue::ModelValue(m.to_string()))), span),
            })
            .collect();
        parts.push(Expr::new(ExprKind::SetEnum(elems), span));
    }
    let mut it = parts.into_iter();
    let first = it.next()?;
    Some(it.fold(first, |acc, p| Expr::new(ExprKind::Builtin { op: B::Cup, args: vec![acc, p] }, span)))
}

fn build_equiv_rewrite_plan(
    plan: &MsgCountPlan,
    idx_dom: &SymDom,
    tag_doms: &[SymDom],
    groups: &[GroupInfo],
    span: Span,
) -> Option<MsgCountPlan> {
    let mut rp = plan.clone();
    if let BufShape::Indexed { idx_expr, .. } = &mut rp.buf_shape {
        *idx_expr = build_sym_dom_expr(idx_dom, groups, span)?;
    }
    for (&ti, tdom) in plan.tag_indices.iter().zip(tag_doms) {
        rp.elem_shape.fields[ti].dom_expr = Some(build_sym_dom_expr(tdom, groups, span)?);
    }
    Some(rp)
}

/// Verify that `installed_view` matches `build_msg_count_view(program, plan)`,
/// permitting domain-set expressions in `FnConstruct` bounds of `plan.buf_var`
/// to differ syntactically (e.g. `1..3` vs `{1, 2, 3}` for `Int` source defs)
/// iff both normalize to the exact same finite atom set.
fn view_matches_plan(program: &Program, cfg: &Config, domains: &Domains, plan: &MsgCountPlan, installed_view: &Expr, span: Span) -> bool {
    let Some(expected) = build_msg_count_view(program, plan, span) else {
        return false;
    };
    if expr_alpha_eq(&expected, installed_view) {
        return true;
    }
    let (ExprKind::Tuple(exp_items), ExprKind::Tuple(inst_items)) = (&*expected.kind, &*installed_view.kind) else {
        return false;
    };
    if exp_items.len() != program.vars.len() || inst_items.len() != program.vars.len() {
        return false;
    }
    for (i, (ev, iv)) in exp_items.iter().zip(inst_items).enumerate() {
        if VarId(i as u32) != plan.buf_var {
            if !expr_alpha_eq(ev, iv) {
                return false;
            }
            continue;
        }
        let mut phase_norm = SymNormalizer::for_phase_with_config(program, cfg);
        let const_info = sym_totality::collect_const_info(program, cfg);
        if !fn_nest_matches(ev, iv, domains, &mut phase_norm, &const_info, &[]) {
            return false;
        }
    }
    true
}

fn fn_nest_matches(
    expected: &Expr,
    installed: &Expr,
    domains: &Domains,
    norm: &mut SymNormalizer<'_>,
    const_info: &BTreeMap<ConstId, sym_totality::ConstInfo<'_>>,
    locals: &[(LocalId, LocalId)],
) -> bool {
    if expr_alpha_eq_with_locals(expected, installed, locals) {
        return true;
    }
    let (ExprKind::FnConstruct { bounds: eb, body: ebody }, ExprKind::FnConstruct { bounds: ib, body: ibody }) =
        (&*expected.kind, &*installed.kind)
    else {
        return false;
    };
    let ([eb0], [ib0]) = (eb.as_slice(), ib.as_slice()) else {
        return false;
    };
    let (BoundVars::Many(el), BoundVars::Many(il)) = (&eb0.vars, &ib0.vars) else {
        return false;
    };
    let ([e_id], [i_id]) = (el.as_slice(), il.as_slice()) else {
        return false;
    };
    if !expr_alpha_eq(&eb0.set, &ib0.set) {
        let Some(en) = norm.normalize(&eb0.set).map(|x| simplify_pure_const_with(&x, const_info)) else {
            return false;
        };
        let Some(in_) = norm.normalize(&ib0.set).map(|x| simplify_pure_const_with(&x, const_info)) else {
            return false;
        };
        let (Some(es), Some(is)) = (domains.exact_set(&en), domains.exact_set(&in_)) else {
            return false;
        };
        if es != is {
            return false;
        }
    }
    let mut next_locals = locals.to_vec();
    next_locals.push((*e_id, *i_id));
    fn_nest_matches(ebody, ibody, domains, norm, const_info, &next_locals)
}

fn sym_dom_sort(group_is_int: &[bool], dom: &SymDom) -> SortTy {
    let gm = sort_check::group_mask_sort(group_is_int, dom.mask);
    if dom.fixed_atom_ids.is_empty() {
        gm
    } else {
        sort_check::sort_join(group_is_int, &gm, &SortTy::Atom)
    }
}

fn buf_count_sort(group_is_int: &[bool], indexed: bool, idx_dom: &SymDom, tag_doms: &[SymDom]) -> SortTy {
    let mut cur = SortTy::AnyKeyFree;
    for td in tag_doms.iter().rev() {
        cur = SortTy::Fn(Box::new(sym_dom_sort(group_is_int, td)), Box::new(cur));
    }
    if indexed {
        cur = SortTy::Fn(Box::new(sym_dom_sort(group_is_int, idx_dom)), Box::new(cur));
    }
    cur
}

fn check_bounds_env(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    bounds: &[SetPredId],
) -> Option<Vec<SortTy>> {
    let mut env = Vec::new();
    for &sp in bounds {
        let elem = sort_check::eval_set_pred_sort(ir, groups, atoms, var_sorts, None, &env, sp)?;
        env.insert(0, elem);
    }
    Some(env)
}

/// Exact Rust mirror of Lean's `checkMessageCountSymModelSorts`.
#[allow(clippy::too_many_arguments)]
fn verify_sorts(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    buf_var: VarId,
    indexed: bool,
    idx_dom: &SymDom,
    tag_doms: &[SymDom],
    unobs_doms: &[SymDom],
    lowered: &lower::LoweredModel,
) -> bool {
    let group_is_int: Vec<bool> = groups.iter().map(|g| g.kind == SymGroupKind::Int).collect();

    let idx_s = sym_dom_sort(&group_is_int, idx_dom);
    let tag_sorts: Vec<SortTy> = tag_doms.iter().map(|d| sym_dom_sort(&group_is_int, d)).collect();
    if idx_s.is_top() || tag_sorts.iter().any(SortTy::is_top) || unobs_doms.iter().any(|d| sym_dom_sort(&group_is_int, d).is_top()) {
        return false;
    }
    let exp_buf = buf_count_sort(&group_is_int, indexed, idx_dom, tag_doms);
    let Some(buf_sort) = var_sorts.get(buf_var.idx()) else {
        return false;
    };
    if !sort_check::sort_compatible(&group_is_int, buf_sort, &exp_buf) {
        return false;
    }
    if !sort_check::check_expr_sort(ir, groups, atoms, var_sorts, None, &[], lowered.pool_expr) {
        return false;
    }
    for ib in &lowered.init_branches {
        let Some(env) = check_bounds_env(ir, groups, atoms, var_sorts, &ib.bounds) else {
            return false;
        };
        if !sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &env, ib.guard) {
            return false;
        }
    }
    for sb in &lowered.step_branches {
        let Some(env) = check_bounds_env(ir, groups, atoms, var_sorts, &sb.bounds) else {
            return false;
        };
        if !sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &env, sb.guard) {
            return false;
        }
        if sb.uses_idx {
            let Some(ix_s) = sort_check::eval_expr_sort(ir, groups, atoms, var_sorts, None, &env, sb.idx_expr) else {
                return false;
            };
            if !sort_check::sort_compatible(&group_is_int, &ix_s, &idx_s) {
                return false;
            }
        }
        let mut tag_env = env;
        for ts in &tag_sorts {
            tag_env.insert(0, ts.clone());
        }
        if !sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &tag_env, sb.tag_filter)
            || !sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &tag_env, sb.subset_filter)
        {
            return false;
        }
    }
    for fid in [lowered.obs_form, lowered.init_obs_form, lowered.constraint_form, lowered.action_constraint_form, lowered.action_obs_form] {
        if !sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &[], fid) {
            return false;
        }
    }
    if let Some(ref temp) = lowered.temporal {
        for &sa in &temp.state_atoms {
            if !sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &[], LoweredStateAtom::form_id(sa)) {
                return false;
            }
        }
        for aa in &temp.action_atoms {
            if !check_sym_action_sort(ir, groups, atoms, var_sorts, aa) {
                return false;
            }
        }
        for f in &temp.fairness {
            if !check_sym_action_sort(ir, groups, atoms, var_sorts, &f.spec) {
                return false;
            }
            if let Some(eid) = f.enabled.form_id() {
                if !sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &[], eid) {
                    return false;
                }
            }
        }
    }
    true
}

fn check_sym_action_sort(
    ir: &RuleIr,
    groups: &[GroupInfo],
    atoms: &[AtomKey],
    var_sorts: &[SortTy],
    spec: &lower::LoweredSymAction,
) -> bool {
    match spec {
        lower::LoweredSymAction::Form(a) => sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &[], *a),
        lower::LoweredSymAction::Angle { act, core_sub, .. } => {
            sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &[], *act)
                && sort_check::check_form_sort(ir, groups, atoms, var_sorts, None, &[], *core_sub)
        }
    }
}

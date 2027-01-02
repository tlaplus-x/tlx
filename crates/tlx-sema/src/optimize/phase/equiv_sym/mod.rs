//! Generic recursive finite equivariant value & expression symmetry certificate.
//!
//! Covers arbitrary finite combinations of symmetric keys, key-free atoms,
//! sequences/tuples, finite sets, finite functions, and records over disjoint
//! products of full permutation groups (order <= 5040) and constant-stabilizing
//! subgroups (order <= 720).

pub(in crate::optimize::phase) mod const_eval;
pub use const_eval::{is_closed_expr, ConstOracle, IntLeafCollector, PosStep, RawConst, MAX_CONST_DEPTH, MAX_CONST_NODES, MAX_SET_CARD};
pub(in crate::optimize::phase) mod ir;
pub(in crate::optimize::phase) mod lower;
pub(in crate::optimize::phase) mod output;
pub(in crate::optimize::phase) mod sort_check;

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config, EffectiveConst};

use super::domain::Atom;
use super::sym_norm::SymNormalizer;
use super::{CertifiedSymmetry, CheckSpec, ScalarsetLayout, SymGroup, SymGroupKind, SymSubgroup};
use crate::{hir::*, Program};

pub(in crate::optimize::phase) type GroupMask = u16;

#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct GroupInfo {
    pub(in crate::optimize::phase) kind: SymGroupKind,
    pub(in crate::optimize::phase) keys: Vec<Arc<str>>,
    pub(in crate::optimize::phase) key_set: BTreeSet<Arc<str>>,
    pub(in crate::optimize::phase) int_keys: Vec<i32>,
    pub(in crate::optimize::phase) int_key_set: BTreeSet<i32>,
    pub(in crate::optimize::phase) source_def: Option<Arc<str>>,
}

/// Kind-separated sets of all moved symmetry keys so `ModelValue("a")`,
/// `Str("a")`, and sort-separated `Int` keys can never alias across kinds.
#[derive(Clone, Debug, Default)]
pub(in crate::optimize::phase) struct MovedKeys {
    pub(in crate::optimize::phase) model: BTreeSet<Arc<str>>,
    pub(in crate::optimize::phase) str: BTreeSet<Arc<str>>,
    pub(in crate::optimize::phase) int: BTreeSet<i32>,
}

impl MovedKeys {
    pub(in crate::optimize::phase) fn contains_model(&self, m: &str) -> bool {
        self.model.contains(m)
    }

    pub(in crate::optimize::phase) fn contains_str(&self, s: &str) -> bool {
        self.str.contains(s)
    }

    pub(in crate::optimize::phase) fn all_names(&self) -> BTreeSet<Arc<str>> {
        self.model.union(&self.str).cloned().collect()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::optimize::phase) enum AtomKey {
    Int(i128),
    Str(Arc<str>),
    Bool(bool),
    Model(Arc<str>),
    Decimal(Arc<str>),
}

impl AtomKey {
    pub(in crate::optimize::phase) fn from_key_free_atom(a: &Atom, all_keys: &MovedKeys) -> Option<Self> {
        match a {
            Atom::Num(n) => Some(Self::Int(*n)),
            Atom::Bool(b) => Some(Self::Bool(*b)),
            Atom::Str(s) => (!all_keys.contains_str(s)).then(|| Self::Str(s.clone())),
            Atom::Model(m) => (!all_keys.contains_model(m)).then(|| Self::Model(m.clone())),
        }
    }

    pub(in crate::optimize::phase) fn describe(&self) -> String {
        match self {
            Self::Int(n) => format!("int:{n}"),
            Self::Str(s) => format!("str:{s:?}"),
            Self::Bool(b) => format!("bool:{b}"),
            Self::Model(m) => format!("model:{m}"),
            Self::Decimal(d) => format!("decimal:{d}"),
        }
    }
}

/// Extract a key-free constant `AtomKey` from a `.cfg` value, rejecting moved
/// `Model` / `Str` scalarset keys and compound sets/tuples.
pub(in crate::optimize::phase) fn cfg_value_as_key_free_atom(v: &CfgValue, all_keys: &MovedKeys) -> Option<AtomKey> {
    match v {
        CfgValue::Int(n) => Some(AtomKey::Int(i128::from(*n))),
        CfgValue::Bool(b) => Some(AtomKey::Bool(*b)),
        CfgValue::Str(s) => (!all_keys.contains_str(s.as_str())).then(|| AtomKey::Str(Arc::from(s.as_str()))),
        CfgValue::ModelValue(m) => (!all_keys.contains_model(m.as_str())).then(|| AtomKey::Model(Arc::from(m.as_str()))),
        CfgValue::Set(_) | CfgValue::Tuple(_) => None,
    }
}

/// Extract a key-free constant `AtomKey` from an HIR literal, `.cfg` literal, or `.cfg` constant.
pub(in crate::optimize::phase) fn expr_as_key_free_atom(
    e: &Expr,
    consts: &BTreeMap<ConstId, &CfgValue>,
    all_keys: &MovedKeys,
) -> Option<AtomKey> {
    match &*e.kind {
        ExprKind::Num(n) => Some(AtomKey::Int(*n)),
        ExprKind::Bool(b) => Some(AtomKey::Bool(*b)),
        ExprKind::Str(s) => (!all_keys.contains_str(s)).then(|| AtomKey::Str(s.clone())),
        ExprKind::CfgLiteral(v) => cfg_value_as_key_free_atom(v, all_keys),
        ExprKind::Const(cid) => cfg_value_as_key_free_atom(consts.get(cid)?, all_keys),
        _ => None,
    }
}

/// Evaluate a bounded constant literal/`.cfg`-only HIR expression into a `CfgValue`.
pub(in crate::optimize::phase) fn try_const_cfg_value(e: &Expr, consts: &BTreeMap<ConstId, &CfgValue>) -> Option<CfgValue> {
    fn rec(e: &Expr, consts: &BTreeMap<ConstId, &CfgValue>, depth: usize) -> Option<CfgValue> {
        if depth == 0 {
            return None;
        }
        match &*e.kind {
            ExprKind::Bool(b) => Some(CfgValue::Bool(*b)),
            ExprKind::Num(n) => i64::try_from(*n).ok().map(CfgValue::Int),
            ExprKind::Str(s) => Some(CfgValue::Str(s.to_string())),
            ExprKind::Const(cid) => Some((*consts.get(cid)?).clone()),
            ExprKind::CfgLiteral(v) => Some((**v).clone()),
            ExprKind::Tuple(es) => es.iter().map(|x| rec(x, consts, depth - 1)).collect::<Option<_>>().map(CfgValue::Tuple),
            ExprKind::SetEnum(es) => es.iter().map(|x| rec(x, consts, depth - 1)).collect::<Option<_>>().map(CfgValue::Set),
            ExprKind::Builtin { op: crate::builtins::Builtin::TLCEval, args } if args.len() == 1 => rec(&args[0], consts, depth - 1),
            _ => None,
        }
    }
    rec(e, consts, 32)
}

/// Partition a `.cfg` set value into exact moved symmetry groups (`GroupMask`) and
/// remaining fixed elements. Returns `None` if any moved group is only partially present.
pub(in crate::optimize::phase) fn match_cfg_group_set<'b>(
    val: &'b CfgValue,
    groups: &[GroupInfo],
    allow_int_groups: bool,
) -> Option<(GroupMask, Vec<&'b CfgValue>)> {
    let CfgValue::Set(elems) = val else { return None };
    if allow_int_groups && !elems.is_empty() {
        if let Some(ints) = elems
            .iter()
            .map(|e| match e {
                CfgValue::Int(n) => i32::try_from(*n).ok(),
                _ => None,
            })
            .collect::<Option<BTreeSet<i32>>>()
        {
            if let Some(gi) = groups.iter().position(|g| g.kind == SymGroupKind::Int && g.int_key_set == ints) {
                return Some((1 << gi, Vec::new()));
            }
        }
    }
    let mut hits: Vec<BTreeSet<&str>> = vec![BTreeSet::new(); groups.len()];
    let mut fixed = Vec::new();
    for elem in elems {
        let hit = match elem {
            CfgValue::ModelValue(m) => {
                groups.iter().position(|g| g.kind == SymGroupKind::Model && g.key_set.contains(m.as_str())).map(|gi| (gi, m.as_str()))
            }
            CfgValue::Str(s) => {
                groups.iter().position(|g| g.kind == SymGroupKind::Str && g.key_set.contains(s.as_str())).map(|gi| (gi, s.as_str()))
            }
            _ => None,
        };
        if let Some((gi, name)) = hit {
            hits[gi].insert(name);
        } else {
            fixed.push(elem);
        }
    }
    let mut mask: GroupMask = 0;
    for (gi, (g, seen)) in groups.iter().zip(&hits).enumerate() {
        if g.kind != SymGroupKind::Int && !seen.is_empty() && seen.len() == g.key_set.len() {
            mask |= 1 << gi;
        } else if !seen.is_empty() {
            return None;
        }
    }
    Some((mask, fixed))
}

/// Match an HIR set expression representing a non-empty exact union of `Model`/`Str`
/// symmetry groups (no fixed residual elements), optionally allowing `\cup`.
pub(in crate::optimize::phase) fn exact_sym_mask_of_set_expr(
    e: &Expr,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
    allow_cup: bool,
) -> Option<GroupMask> {
    if allow_cup {
        if let ExprKind::Builtin { op: crate::builtins::Builtin::Cup, args } = &*e.kind {
            if args.len() == 2 {
                let m1 = exact_sym_mask_of_set_expr(&args[0], groups, consts, true)?;
                let m2 = exact_sym_mask_of_set_expr(&args[1], groups, consts, true)?;
                return Some(m1 | m2);
            }
        }
    }
    let val = try_const_cfg_value(e, consts)?;
    let (mask, fixed) = match_cfg_group_set(&val, groups, false)?;
    (mask != 0 && fixed.is_empty()).then_some(mask)
}

/// Match an HIR set expression representing the exact key set of a single `Model`/`Str` group.
pub(in crate::optimize::phase) fn expr_as_single_group(
    e: &Expr,
    groups: &[GroupInfo],
    consts: &BTreeMap<ConstId, &CfgValue>,
) -> Option<usize> {
    let mask = exact_sym_mask_of_set_expr(e, groups, consts, false)?;
    (mask.count_ones() == 1).then_some(mask.trailing_zeros() as usize)
}

/// Fold lowered `EquivRule.Form` conjuncts into one formula, defaulting to
/// `(Form.truth true)` when empty.
pub(in crate::optimize::phase) fn fold_form_conj(forms: impl IntoIterator<Item = String>) -> String {
    let mut it = forms.into_iter();
    let Some(first) = it.next() else {
        return "(Form.truth true)".to_string();
    };
    it.fold(first, |acc, f| format!("(Form.conj {acc} {f})"))
}

/// Lower a slice of normalized state (`action = false`) or action (`action = true`)
/// predicates into one conjoined [`ir::FormId`] in `ctx.ir`, defaulting to `Truth(true)`.
pub(in crate::optimize::phase) fn lower_form_conj_ir(ctx: &mut lower::LowerCtx<'_>, es: &[Expr], action: bool) -> Option<ir::FormId> {
    let forms: Vec<ir::FormId> =
        es.iter().map(|e| if action { ctx.lower_action_pred_ir(e) } else { ctx.lower_form_ir(e, false) }).collect::<Option<_>>()?;
    ctx.ir.fold_form_conj(forms)
}

/// Lower a slice of normalized state (`action = false`) or action (`action = true`)
/// predicates into one conjoined `EquivRule.Form`, defaulting to `(Form.truth true)`.
pub(in crate::optimize::phase) fn lower_form_conj(ctx: &mut lower::LowerCtx<'_>, es: &[Expr], action: bool) -> Option<String> {
    let id = lower_form_conj_ir(ctx, es, action)?;
    ctx.render_form_committed(id)
}

/// Lower `Init`, `Next`, and all five `CheckSpec` safety/admission predicate lists
/// through one shared owner into [`output::SafetyFormIds`], routing state vs. action
/// predicates uniformly.
pub(in crate::optimize::phase) fn lower_safety_forms(
    ctx: &mut lower::LowerCtx<'_>,
    init_norm: &Expr,
    next_norm: &Expr,
    norm_spec: CheckSpec<'_>,
) -> Option<output::SafetyFormIds> {
    Some(output::SafetyFormIds {
        init: ctx.lower_init_form_ir(init_norm)?,
        next: ctx.lower_form_ir(next_norm, true)?,
        obs: lower_form_conj_ir(ctx, norm_spec.invariants, false)?,
        init_obs: lower_form_conj_ir(ctx, norm_spec.init_props, false)?,
        constraint: lower_form_conj_ir(ctx, norm_spec.constraints, false)?,
        action_constraint: lower_form_conj_ir(ctx, norm_spec.action_constraints, true)?,
        action_obs: lower_form_conj_ir(ctx, norm_spec.action_props, true)?,
        constrained: norm_spec.is_constrained(),
    })
}

/// Generate a connected `EquivRule` certificate covering invariants, init properties,
/// constraints, action constraints, and action properties for typed `Model`, opaque
/// `Str`, and sort-separated `Int` scalarset permutation groups.
#[cfg(test)]
pub(super) fn symmetry_certificate_with_typed_groups(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
) -> Option<String> {
    symmetry_certificate_with_typed_groups_and_layout_with_oracle(program, cfg, init, next, spec, groups, None).map(|c| c.certificate)
}

/// Generate a connected `EquivRule` certificate covering invariants, init properties,
/// constraints, action constraints, and action properties for typed `Model`, opaque
/// `Str`, and sort-separated `Int` scalarset permutation groups, returning the
/// certified per-variable [`ScalarsetLayout`] whenever any `SymGroupKind::Int`
/// group is present and using `oracle` when provided to evaluate closed constant
/// subexpressions via `tlx-eval`.
pub(in crate::optimize::phase) fn symmetry_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    symmetry_certificate_inner(program, cfg, init, next, spec, groups, oracle, false)
}

/// Error-equivariant partial variant of [`symmetry_certificate_with_typed_groups_and_layout_with_oracle`]
/// targeting `EquivRule.PartialModel` (`PartialEquivSymCertificate.lean`).
pub fn partial_symmetry_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    symmetry_certificate_inner(program, cfg, init, next, spec, groups, oracle, true)
}

#[allow(clippy::too_many_arguments)]
fn symmetry_certificate_inner(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    oracle: Option<&dyn ConstOracle>,
    partial: bool,
) -> Option<CertifiedSymmetry> {
    let (groups, all_keys) = validate_typed_groups(groups)?;
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(&groups, &const_bindings, oracle)?;
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize_with_current_state(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e))?;
    let norm_spec = owned_spec.as_spec();

    let const_info = super::sym_totality::collect_const_info(program, cfg);
    let totality = super::sym_totality::TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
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
    let init_plan = if partial {
        Some(totality.check_all_error_equiv_with_spec(&init_norm, &next_norm, norm_spec, &[])?)
    } else {
        if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]) {
            return None;
        }
        None
    };
    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts: Option<Vec<ScalarsetLayout>> = if has_int { Some(totality.extract_var_layouts()?) } else { None };
    let mut ctx = lower::LowerCtx::new_with_oracle(program, &groups, &all_keys, &const_bindings, &totality, oracle);
    if let Some(plan) = init_plan {
        ctx.enable_partial_mode(plan);
    }
    let form_ids = lower_safety_forms(&mut ctx, &init_norm, &next_norm, norm_spec)?;

    // Refuse if any group in the product is never referenced by the spec.
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let open = if partial {
        output::render_partial(program, &groups, &mut ctx, init, &form_ids, var_layouts.as_deref())?
    } else {
        output::render(program, &groups, &mut ctx, init, &form_ids, var_layouts.as_deref())?
    };
    let cert = norm.attach_const_subst(open)?;
    Some(CertifiedSymmetry { kind: super::ProofCertKind::EquivSymmetry, certificate: cert, var_layouts, view_layout: None })
}

/// Generate a connected `SubgroupSymRule` certificate covering invariants,
/// init properties, constraints, action constraints, and action properties for
/// a constant-stabilizing permutation subgroup `G <= prod_i Sym(S_i)`,
/// returning the certified per-variable [`ScalarsetLayout`] whenever any
/// `SymGroupKind::Int` group is present and using `oracle` when provided to
/// evaluate closed constant subexpressions via `tlx-eval`.
///
/// Closed constant expressions referencing moved keys (such as coupled maps
/// `c1 :> k1 @@ c2 :> k2` or ring adjacency tables) are evaluated to `ConstVal`
/// entries in `consts`, checked against every generator in `subgroup.generators`,
/// and re-verified decidably inside Lean (`generatorsValid consts generators = true`).
/// Unsupported constructs or non-automorphic generators fail closed (`None`).
pub fn subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    subgroup: &SymSubgroup,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    let (groups, all_keys, generators) = validate_subgroup(subgroup)?;
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(&groups, &const_bindings, oracle)?;
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize_with_current_state(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e))?;
    let norm_spec = owned_spec.as_spec();

    let const_info = super::sym_totality::collect_const_info(program, cfg);
    let totality = super::sym_totality::TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
        program,
        &groups,
        &all_keys,
        const_info,
        &init_norm,
        &next_norm,
        None,
        norm.rec_ops.clone(),
        Some(&generators),
        oracle,
    );
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]) {
        return None;
    }
    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts: Option<Vec<ScalarsetLayout>> = if has_int { Some(totality.extract_var_layouts()?) } else { None };
    let mut ctx = lower::LowerCtx::for_subgroup(program, &groups, &all_keys, &const_bindings, &totality, &generators, oracle);
    let form_ids = lower_safety_forms(&mut ctx, &init_norm, &next_norm, norm_spec)?;

    // Refuse if any sort in the subgroup is never referenced by the spec.
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let open = output::render_subgroup(program, &groups, &generators, &mut ctx, init, &form_ids, var_layouts.as_deref())?;
    let cert = norm.attach_const_subst(open)?;
    Some(CertifiedSymmetry { kind: super::ProofCertKind::SubgroupSymmetry, certificate: cert, var_layouts, view_layout: None })
}

fn validate_group_info(g: &SymGroup, all_keys: &mut MovedKeys, seen_source_defs: &mut HashSet<Arc<str>>) -> Option<GroupInfo> {
    if !g.has_valid_keys() {
        return None;
    }
    let source_def = match &g.source_def {
        Some(name) => {
            let arc: Arc<str> = Arc::from(name.as_str());
            if !seen_source_defs.insert(arc.clone()) {
                return None;
            }
            Some(arc)
        }
        None => None,
    };
    let keys: Vec<Arc<str>> = g.keys.iter().map(|s| Arc::from(s.as_str())).collect();
    let key_set: BTreeSet<Arc<str>> = keys.iter().cloned().collect();
    let (int_keys, int_key_set) = match g.kind {
        SymGroupKind::Model => {
            if !all_keys.model.is_disjoint(&key_set) {
                return None;
            }
            all_keys.model.extend(key_set.iter().cloned());
            (Vec::new(), BTreeSet::new())
        }
        SymGroupKind::Str => {
            if !all_keys.str.is_disjoint(&key_set) {
                return None;
            }
            all_keys.str.extend(key_set.iter().cloned());
            (Vec::new(), BTreeSet::new())
        }
        SymGroupKind::Int => {
            let ik = g.parsed_int_keys()?;
            let iks: BTreeSet<i32> = ik.iter().copied().collect();
            if !all_keys.int.is_disjoint(&iks) {
                return None;
            }
            all_keys.int.extend(iks.iter().copied());
            (ik, iks)
        }
    };
    Some(GroupInfo { kind: g.kind, keys, key_set, int_keys, int_key_set, source_def })
}

pub(in crate::optimize::phase) fn validate_subgroup(subgroup: &SymSubgroup) -> Option<(Vec<GroupInfo>, MovedKeys, Vec<Vec<Vec<usize>>>)> {
    if subgroup.groups.is_empty() || subgroup.groups.len() > super::AUTOSYM_MAX_GROUPS || subgroup.generators.is_empty() {
        return None;
    }
    let mut groups = Vec::with_capacity(subgroup.groups.len());
    let mut all_keys = MovedKeys::default();
    let mut seen_source_defs = HashSet::new();
    let mut universe = 0usize;
    for g in &subgroup.groups {
        if g.keys.len() < 2 {
            return None;
        }
        universe = universe.checked_add(g.keys.len())?;
        if universe > super::SUBGROUP_MAX_UNIVERSE {
            return None;
        }
        groups.push(validate_group_info(g, &mut all_keys, &mut seen_source_defs)?);
    }
    // Validate every generator is a sort-preserving bijection and every sort is moved.
    let mut sort_moved = vec![false; groups.len()];
    let mut flat_gens: Vec<Vec<usize>> = Vec::with_capacity(subgroup.generators.len());
    for gen in &subgroup.generators {
        if gen.len() != groups.len() {
            return None;
        }
        let mut flat = Vec::with_capacity(universe);
        let mut offset = 0usize;
        for (gi, (table, g)) in gen.iter().zip(&groups).enumerate() {
            let n = g.keys.len();
            if table.len() != n {
                return None;
            }
            let mut seen = vec![false; n];
            for (i, &img) in table.iter().enumerate() {
                if img >= n || seen[img] {
                    return None;
                }
                seen[img] = true;
                if img != i {
                    sort_moved[gi] = true;
                }
                flat.push(offset + img);
            }
            offset += n;
        }
        flat_gens.push(flat);
    }
    if !sort_moved.iter().all(|&m| m) {
        return None;
    }
    // Verify 2 <= |<generators>| <= SUBGROUP_MAX_ORDER via shared bounded BFS closure.
    let order = super::bounded_perm_group_order(universe, &flat_gens, super::SUBGROUP_MAX_ORDER as usize)?;
    if order < 2 {
        return None;
    }
    Some((groups, all_keys, subgroup.generators.clone()))
}

/// Generate a connected `ErasedEquivRule` certificate composing unobserved-variable
/// and unobserved fixed-schema record-field erasure with recursive equivariant
/// symmetry over the exact retained `VIEW` tuple (including sort-separated
/// `SymGroupKind::Int` scalarset groups).
#[allow(clippy::too_many_arguments)]
pub(in crate::optimize::phase) fn symmetry_projection_certificate_with_typed_groups_and_layout_with_oracle(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    view: &Expr,
    oracle: Option<&dyn ConstOracle>,
) -> Option<CertifiedSymmetry> {
    use super::erasure::record_fields::{parse_erased_view, rewrite_record_domains};
    use super::simplify_pure_const_with;

    let parsed = parse_erased_view(program, view)?;
    let (groups, all_keys) = validate_typed_groups(groups)?;
    let const_bindings = collect_const_bindings(program, cfg)?;
    let const_info = super::sym_totality::collect_const_info(program, cfg);
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    norm.install_int_source_defs(&groups, &const_bindings, oracle)?;
    let init_norm = simplify_pure_const_with(&norm.normalize(init)?, &const_info);
    let next_norm = simplify_pure_const_with(&norm.normalize_with_current_state(next)?, &const_info);
    let owned_spec = spec.try_map(|e| norm.normalize_with_current_state(e).map(|x| simplify_pure_const_with(&x, &const_info)))?;
    let norm_spec = owned_spec.as_spec();

    let totality = super::sym_totality::TotalityChecker::with_const_info_and_rec_ops_and_subgroup(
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
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &parsed.omitted_vars) {
        return None;
    }

    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts: Option<Vec<ScalarsetLayout>> =
        if has_int { Some(totality.extract_var_layouts_for_retained(&parsed.retained_vars)?) } else { None };

    let init_raw = super::branches_with_if(&init_norm)?;
    let step_raw = super::branches_with_if(&next_norm)?;
    if init_raw.is_empty() || step_raw.is_empty() {
        return None;
    }

    let (partial, all_coarsened_schemas, schemas, slots) =
        build_erased_equiv_plan(program, &parsed, &all_keys, &totality, &init_raw, &step_raw)?;

    let retained_var_layouts: Option<Vec<ScalarsetLayout>> = var_layouts.as_ref().map(|full| {
        parsed
            .retained_vars
            .iter()
            .map(|&v| {
                let lay = &full[v.idx()];
                if let Some(plan) = partial.get(&v) {
                    return super::erasure::record_fields::narrow_sema_scalarset_layout(lay, &plan.tree);
                }
                lay.clone()
            })
            .collect()
    });

    let mut ctx =
        lower::LowerCtx::with_retained_and_oracle(program, &groups, &all_keys, &const_bindings, &totality, &parsed.retained_vars, oracle);
    let mut hidden_atoms: Vec<String> = Vec::new();

    let mut init_ir = Vec::with_capacity(init_raw.len());
    let mut init_branches = Vec::with_capacity(init_raw.len());
    for (bi, b) in init_raw.iter().enumerate() {
        let (guard_id, hidden, shadowed, rewritten) = prepare_erased_equiv_branch(
            bi,
            b,
            &slots,
            &parsed.omitted_vars,
            &partial,
            &all_coarsened_schemas,
            &schemas,
            false,
            &mut hidden_atoms,
        )?;
        let (doms, body_id) = ctx.lower_erased_branch_ir(&rewritten, &parsed.omitted_vars, false)?;
        let bounds: Vec<String> = doms.iter().map(|&d| ctx.render_set_pred_committed(d)).collect::<Option<_>>()?;
        let body = ctx.render_form_committed(body_id)?;
        init_ir.push((doms, body_id));
        init_branches.push(output::ErasedBranch { guard_id, bounds, body, hidden, shadowed });
    }
    let mut step_ir = Vec::with_capacity(step_raw.len());
    let mut step_branches = Vec::with_capacity(step_raw.len());
    for (bi, b) in step_raw.iter().enumerate() {
        let (guard_id, hidden, shadowed, rewritten) = prepare_erased_equiv_branch(
            bi,
            b,
            &slots,
            &parsed.omitted_vars,
            &partial,
            &all_coarsened_schemas,
            &schemas,
            true,
            &mut hidden_atoms,
        )?;
        let (doms, body_id) = ctx.lower_erased_branch_ir(&rewritten, &parsed.omitted_vars, true)?;
        let bounds: Vec<String> = doms.iter().map(|&d| ctx.render_set_pred_committed(d)).collect::<Option<_>>()?;
        let body = ctx.render_form_committed(body_id)?;
        step_ir.push((doms, body_id));
        step_branches.push(output::ErasedBranch { guard_id, bounds, body, hidden, shadowed });
    }

    let rewrite_obs = |es: &[Expr]| -> Option<Vec<Expr>> {
        if schemas.is_empty() {
            return Some(es.to_vec());
        }
        let mut out = Vec::with_capacity(es.len());
        for e in es {
            if !expr_independent_of_partial(e, &partial, &schemas) {
                return None;
            }
            out.push(rewrite_record_domains(e, &schemas));
        }
        Some(out)
    };
    let invs = rewrite_obs(norm_spec.invariants)?;
    let init_props = rewrite_obs(norm_spec.init_props)?;
    let constraints = rewrite_obs(norm_spec.constraints)?;
    let action_constraints = rewrite_obs(norm_spec.action_constraints)?;
    let action_props = rewrite_obs(norm_spec.action_props)?;

    let init_form_id = ctx.branches_to_form_id(&init_ir)?;
    let next_form_id = ctx.branches_to_form_id(&step_ir)?;
    let obs_id = lower_form_conj_ir(&mut ctx, &invs, false)?;
    let init_obs_id = lower_form_conj_ir(&mut ctx, &init_props, false)?;
    let constraint_id = lower_form_conj_ir(&mut ctx, &constraints, false)?;
    let action_constraint_id = lower_form_conj_ir(&mut ctx, &action_constraints, true)?;
    let action_obs_id = lower_form_conj_ir(&mut ctx, &action_props, true)?;

    let obs_form = ctx.render_form_committed(obs_id)?;
    let init_obs_form = ctx.render_form_committed(init_obs_id)?;
    let constraint_form = ctx.render_form_committed(constraint_id)?;
    let action_constraint_form = ctx.render_form_committed(action_constraint_id)?;
    let action_obs_form = ctx.render_form_committed(action_obs_id)?;

    // Refuse if any group in the product is never referenced by the retained spec.
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    render_erased_equiv_cert(
        &groups,
        &mut ctx,
        init,
        &parsed,
        &partial,
        &slots,
        &init_branches,
        &step_branches,
        &hidden_atoms,
        &[&obs_form, &init_obs_form, &constraint_form, &action_constraint_form, &action_obs_form],
        retained_var_layouts.as_deref(),
        var_layouts,
        &output::SafetyFormIds {
            init: init_form_id,
            next: next_form_id,
            obs: obs_id,
            init_obs: init_obs_id,
            constraint: constraint_id,
            action_constraint: action_constraint_id,
            action_obs: action_obs_id,
            constrained: spec.is_constrained(),
        },
        &norm,
    )
}

#[allow(clippy::too_many_arguments)]
fn render_erased_equiv_cert(
    groups: &[GroupInfo],
    ctx: &mut lower::LowerCtx<'_>,
    init: &Expr,
    parsed: &super::erasure::record_fields::ParsedErasedView,
    partial: &BTreeMap<VarId, super::erasure::record_fields::PartialRecordPlan>,
    slots: &[super::erasure::record_fields::HiddenSlot],
    init_branches: &[output::ErasedBranch],
    step_branches: &[output::ErasedBranch],
    hidden_atoms: &[String],
    obs_forms: &[&str; 5],
    retained_var_layouts: Option<&[ScalarsetLayout]>,
    var_layouts: Option<Vec<ScalarsetLayout>>,
    form_ids: &output::SafetyFormIds,
    norm: &SymNormalizer<'_>,
) -> Option<CertifiedSymmetry> {
    let partial_vars: Vec<(VarId, &super::erasure::record_fields::PartialRecordPlan)> = partial.iter().map(|(&v, p)| (v, p)).collect();
    let partial_retained_idx: Vec<usize> =
        partial_vars.iter().map(|&(v, _)| parsed.retained_vars.iter().position(|&rv| rv == v)).collect::<Option<Vec<_>>>()?;
    let erased_desc = format!(
        "omitted variable indices {:?}; partial record fields {:?}; retained variables stay in source order",
        parsed.omitted_vars,
        partial.iter().map(|(v, p)| (v.idx(), p.dead_leaves())).collect::<Vec<_>>()
    );
    let erased = output::ErasedSpec {
        retained_count: parsed.retained_vars.len(),
        whole_hidden: parsed.omitted_vars.len(),
        partial_vars: &partial_vars,
        partial_retained_idx: &partial_retained_idx,
        slots,
        erased_desc: &erased_desc,
        init_branches,
        step_branches,
        hidden_atoms,
        obs: obs_forms[0],
        init_obs: obs_forms[1],
        constraint: obs_forms[2],
        action_constraint: obs_forms[3],
        action_obs: obs_forms[4],
        constrained: form_ids.constrained,
    };
    let open = output::render_erased(groups, ctx, init, &erased, retained_var_layouts, form_ids)?;
    let cert = norm.attach_const_subst(open)?;
    Some(CertifiedSymmetry { kind: super::ProofCertKind::ErasedEquivSymmetry, certificate: cert, var_layouts, view_layout: None })
}

#[allow(clippy::type_complexity)]
fn build_erased_equiv_plan(
    program: &Program,
    parsed: &super::erasure::record_fields::ParsedErasedView,
    all_keys: &MovedKeys,
    totality: &super::sym_totality::TotalityChecker<'_>,
    init_raw: &[super::Branch],
    step_raw: &[super::Branch],
) -> Option<(
    BTreeMap<VarId, super::erasure::record_fields::PartialRecordPlan>,
    BTreeMap<VarId, super::erasure::record_fields::RecordSchema>,
    BTreeMap<VarId, super::erasure::record_fields::RecordSchema>,
    Vec<super::erasure::record_fields::HiddenSlot>,
)> {
    use super::erasure::record_fields::{discover_fixed_record_schemas, HiddenSlot, PartialRecordPlan};

    let raw_schemas = discover_fixed_record_schemas(program, init_raw, step_raw);
    let mut all_coarsened = BTreeMap::new();
    for (v, raw_schema) in raw_schemas {
        let schema = if all_keys.str.is_empty() { raw_schema } else { raw_schema.coarsen_avoiding_keys(&all_keys.str) };
        if schema.is_record() {
            all_coarsened.insert(v, schema);
        }
    }
    let mut partial = BTreeMap::new();
    let mut erased_schemas = BTreeMap::new();
    for (&v, pview) in &parsed.partial_views {
        let schema = all_coarsened.get(&v)?.clone();
        let tree = pview.to_retention_tree(&schema)?;
        if !(tree.has_live() && tree.has_dead()) {
            return None;
        }
        erased_schemas.insert(v, schema);
        partial.insert(v, PartialRecordPlan { var: v, tree });
    }
    for &v in &parsed.omitted_vars {
        if let Some(schema) = all_coarsened.get(&v) {
            erased_schemas.insert(v, schema.clone());
        }
    }

    let mut slots: Vec<HiddenSlot> = parsed.omitted_vars.iter().copied().map(HiddenSlot::WholeVar).collect();
    for (&v, plan) in &partial {
        let schema = plan.schema();
        for path in plan.dead_leaves() {
            if !super::erasure::record_leaf_certifiable(
                totality,
                v,
                &schema,
                &all_coarsened,
                &path,
                &parsed.omitted_vars,
                &partial,
                init_raw,
                step_raw,
            ) {
                return None;
            }
            slots.push(HiddenSlot::RecordLeaf(v, path));
        }
    }
    if slots.is_empty() {
        return None;
    }
    Some((partial, all_coarsened, erased_schemas, slots))
}

fn expr_independent_of_partial(
    e: &Expr,
    partial: &BTreeMap<VarId, super::erasure::record_fields::PartialRecordPlan>,
    schemas: &BTreeMap<VarId, super::erasure::record_fields::RecordSchema>,
) -> bool {
    if partial.is_empty() {
        return true;
    }
    let empty_opaque = std::collections::HashMap::new();
    super::erasure::record_fields::expr_reads_independent_of_hidden(e, &[], partial, schemas, &empty_opaque, false)
}

#[allow(clippy::too_many_arguments)]
fn prepare_erased_equiv_branch(
    branch_idx: usize,
    branch: &super::Branch,
    slots: &[super::erasure::record_fields::HiddenSlot],
    omitted_vars: &[VarId],
    partial: &BTreeMap<VarId, super::erasure::record_fields::PartialRecordPlan>,
    all_schemas: &BTreeMap<VarId, super::erasure::record_fields::RecordSchema>,
    schemas: &BTreeMap<VarId, super::erasure::record_fields::RecordSchema>,
    primed: bool,
    hidden_atoms: &mut Vec<String>,
) -> Option<(usize, Vec<String>, Vec<super::erasure::emit::ShadowedOblSpec>, super::Branch)> {
    use super::erasure::emit::ShadowedOblSpec;
    use super::erasure::record_fields::{
        extract_var_field_path, prepare_erased_branch_hir, ErasedBranchHirPolicy, HiddenSlot, RecordBranchBinding,
    };
    use super::erasure::{branch_hidden_binding, HiddenBinding};
    use crate::builtins::Builtin as B;

    let empty_opaque = std::collections::HashMap::new();
    let policy = ErasedBranchHirPolicy {
        omitted_whole: omitted_vars,
        partial,
        all_schemas,
        schemas,
        opaque_vars: &empty_opaque,
        primed,
        allow_output: false,
        reject_omitted_in_retained: false,
        keep_omitted_eq: true,
        validate_partial_shadowed_indep: true,
    };
    let hir = prepare_erased_branch_hir(branch, None, &policy, |term| {
        let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind else { return None };
        (args.len() == 1 && super::ordinary_unchanged(&args[0])).then(|| term.clone())
    })?;

    let kind = if primed { "step" } else { "init" };
    let guard_id = hidden_atoms.len();
    hidden_atoms.push(format!(
        "Erased {kind} branch {branch_idx} guard HIR:\nbounds: {:#?}\nterms: {:#?}",
        hir.rewritten_branch.bounds, hir.rewritten_branch.terms
    ));

    let mut shadowed_out = Vec::with_capacity(hir.shadowed.len());
    for sh in &hir.shadowed {
        let term_id = hidden_atoms.len();
        hidden_atoms.push(format!("Shadowed {kind} expr (guard {guard_id}) HIR: {sh:#?}"));
        shadowed_out.push(ShadowedOblSpec { branch: branch_idx, guard_id, term_id });
    }

    let mut hidden_out = Vec::with_capacity(slots.len());
    for (slot_idx, slot) in slots.iter().enumerate() {
        let term = match slot {
            HiddenSlot::WholeVar(v) => match branch_hidden_binding(branch, *v, primed)? {
                HiddenBinding::Unchanged => format!("h ⟨{slot_idx}, by decide⟩"),
                HiddenBinding::Assign { rhs, .. } => format_erased_equiv_rhs(slots, &rhs, primed, hidden_atoms),
            },
            HiddenSlot::RecordLeaf(v, path) => match &hir.partial_bindings[v] {
                RecordBranchBinding::Unchanged => format!("h ⟨{slot_idx}, by decide⟩"),
                RecordBranchBinding::Assign { decomposed, .. } => {
                    let rhs = decomposed.get_leaf(path)?;
                    if primed {
                        if let Some((u, p)) = extract_var_field_path(rhs) {
                            if let Some(j) = slots.iter().position(|s| *s == HiddenSlot::RecordLeaf(u, p.clone())) {
                                hidden_out.push(format!("h ⟨{j}, by decide⟩"));
                                continue;
                            }
                        }
                    }
                    format_erased_equiv_rhs(slots, rhs, primed, hidden_atoms)
                }
            },
        };
        hidden_out.push(term);
    }

    Some((guard_id, hidden_out, shadowed_out, hir.rewritten_branch))
}

fn format_erased_equiv_rhs(
    slots: &[super::erasure::record_fields::HiddenSlot],
    rhs: &Expr,
    primed: bool,
    hidden_atoms: &mut Vec<String>,
) -> String {
    use super::erasure::record_fields::HiddenSlot;
    use crate::optimize::lean::literal;
    match &*rhs.kind {
        ExprKind::Num(n) if i32::try_from(*n).is_ok() => format!("sem.number ({n})"),
        ExprKind::Str(s) => format!("sem.string {}", literal(s)),
        ExprKind::Bool(b) => format!("sem.boolean {b}"),
        ExprKind::Var(u) if primed => {
            if let Some(i) = slots.iter().position(|s| *s == HiddenSlot::WholeVar(*u)) {
                format!("h ⟨{i}, by decide⟩")
            } else {
                let id = hidden_atoms.len();
                hidden_atoms.push(format!("Hidden update expr HIR: {rhs:#?}"));
                format!("sem.hiddenUpdate {id} s t ws h")
            }
        }
        _ if !primed => {
            let id = hidden_atoms.len();
            hidden_atoms.push(format!("Hidden init expr HIR: {rhs:#?}"));
            format!("sem.hiddenSeed {id} s ws")
        }
        _ => {
            let id = hidden_atoms.len();
            hidden_atoms.push(format!("Hidden update expr HIR: {rhs:#?}"));
            format!("sem.hiddenUpdate {id} s t ws h")
        }
    }
}

pub(in crate::optimize::phase) fn validate_typed_groups(raw: &[SymGroup]) -> Option<(Vec<GroupInfo>, MovedKeys)> {
    if raw.is_empty() || raw.len() > super::AUTOSYM_MAX_GROUPS {
        return None;
    }
    let mut groups = Vec::with_capacity(raw.len());
    let mut all_keys = MovedKeys::default();
    let mut seen_source_defs = HashSet::new();
    let mut order: u128 = 1;
    for g in raw {
        if !(2..=super::AUTOSYM_MAX_KEYS).contains(&g.keys.len()) {
            return None;
        }
        let info = validate_group_info(g, &mut all_keys, &mut seen_source_defs)?;
        let fact: u128 = (1..=g.keys.len() as u128).product();
        order = order.checked_mul(fact)?;
        if order > super::AUTOSYM_MAX_ORDER {
            return None;
        }
        groups.push(info);
    }
    Some((groups, all_keys))
}

/// Partition an exact finite atom set into complete symmetric-group indices and
/// key-free fixed atoms, using `int_group` (derived from `Shape::IntKey`) to
/// distinguish a sort-separated `SymGroupKind::Int` domain from plain integers.
pub(in crate::optimize::phase) fn classify_key_set_for_int_group(
    keys: &BTreeSet<Atom>,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
    int_group: Option<usize>,
) -> Option<(Vec<usize>, Vec<Atom>)> {
    if let Some(gi) = int_group {
        let g = groups.get(gi)?;
        if g.kind != SymGroupKind::Int {
            return None;
        }
        let ints: BTreeSet<i32> = keys
            .iter()
            .map(|k| match k {
                Atom::Num(n) => i32::try_from(*n).ok(),
                _ => None,
            })
            .collect::<Option<_>>()?;
        if ints != g.int_key_set {
            return None;
        }
        return Some((vec![gi], Vec::new()));
    }
    let mut sym_groups = Vec::new();
    let mut covered_model: BTreeSet<Arc<str>> = BTreeSet::new();
    let mut covered_str: BTreeSet<Arc<str>> = BTreeSet::new();
    for (gi, g) in groups.iter().enumerate() {
        let present = match g.kind {
            SymGroupKind::Model => g.keys.iter().filter(|k| keys.contains(&Atom::Model((*k).clone()))).count(),
            SymGroupKind::Str => g.keys.iter().filter(|k| keys.contains(&Atom::Str((*k).clone()))).count(),
            SymGroupKind::Int => 0,
        };
        if present == g.keys.len() {
            sym_groups.push(gi);
            match g.kind {
                SymGroupKind::Model => covered_model.extend(g.keys.iter().cloned()),
                SymGroupKind::Str => covered_str.extend(g.keys.iter().cloned()),
                SymGroupKind::Int => unreachable!(),
            }
        } else if present != 0 {
            return None;
        }
    }
    let mut fixed_keys = Vec::new();
    for k in keys {
        match k {
            Atom::Model(m) => {
                if covered_model.contains(m) {
                    continue;
                }
                if all_keys.contains_model(m) {
                    return None;
                }
            }
            Atom::Str(s) => {
                if covered_str.contains(s) {
                    continue;
                }
                if all_keys.contains_str(s) {
                    return None;
                }
            }
            _ => {}
        }
        fixed_keys.push(k.clone());
    }
    Some((sym_groups, fixed_keys))
}

pub(in crate::optimize::phase) fn collect_const_bindings<'a>(
    program: &Program,
    cfg: &'a Config,
) -> Option<BTreeMap<ConstId, &'a CfgValue>> {
    if !super::sym_totality::cfg_constants_supported_with_value_defs(program, cfg) {
        return None;
    }
    let mut out = BTreeMap::new();
    for (i, c) in program.consts.iter().enumerate() {
        if c.arity != 0 {
            continue;
        }
        if let Some(EffectiveConst::Value(val)) = cfg.effective_constant(&c.name) {
            out.insert(ConstId(i as u32), val);
        }
    }
    Some(out)
}

#[cfg(test)]
mod subgroup_tests {
    use super::*;
    use tlx_front::cfg::parse_cfg;

    fn load_and_resolve(name: &str, tla: &str, cfg_src: &str) -> (Program, Config, Expr, Expr, Vec<Expr>) {
        let dir = tlx_testkit::TempDir::new(name);
        let path = dir.write(&format!("{name}.tla"), tla);
        let mut p = Program::load(&path, &[]).unwrap();
        p.resolve_all_root();
        let cfg = parse_cfg(cfg_src).unwrap();
        let mut resolve = |op: &str| {
            let Some(RootSymbol::Def(id)) = p.lookup_root(op) else { panic!("missing {op}") };
            Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
        };
        let init = resolve("Init");
        let next = resolve("Next");
        let invs: Vec<Expr> = cfg.invariants.iter().map(|i| resolve(i)).collect();
        (p, cfg, init, next, invs)
    }

    #[test]
    fn certifies_literal_undirected_ring_subgroup_and_rejects_broken_generator() {
        let cfg_src = "CONSTANTS Node = {n1, n2, n3, n4}\n n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        let d4 = SymSubgroup {
            groups: vec![SymGroup::model(vec!["n1".into(), "n2".into(), "n3".into(), "n4".into()])],
            generators: vec![vec![vec![1, 2, 3, 0]], vec![vec![3, 2, 1, 0]]],
        };
        // Literal set-of-sets constant certifies without a `tlx-eval` ConstOracle.
        let tla_undir = r#"---- MODULE UndirRing ----
EXTENDS Naturals
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == cur \in Node
Next == \E m \in Node : {cur, m} \in Edges /\ cur' = m
Inv == cur \in Node
====
"#;
        let (pu, cfgu, initu, nextu, invsu) = load_and_resolve("UndirRing", tla_undir, cfg_src);
        let cert_d4 = subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
            &pu,
            &cfgu,
            &initu,
            &nextu,
            CheckSpec::invariants_only(&invsu),
            &d4,
            None,
        )
        .expect("undirected D_4 ring with literal Edges should certify")
        .certificate;
        assert!(cert_d4.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"));
        assert!(cert_d4.contains("theorem generators_valid"));

        // Transposition `(n1 n2)` breaks Edges (`{n2, n3}` -> `{n1, n3}`) and must fail closed.
        let bad = SymSubgroup { groups: d4.groups.clone(), generators: vec![vec![vec![1, 0, 2, 3]]] };
        assert!(subgroup_symmetry_certificate_with_spec_and_layout_with_oracle(
            &pu,
            &cfgu,
            &initu,
            &nextu,
            CheckSpec::invariants_only(&invsu),
            &bad,
            None,
        )
        .is_none());
    }

    #[test]
    fn int_scalarset_full_certifies_with_sorts_valid() {
        let full_tla = include_str!("../../../../../../proofs/symmetry/IntScalarset.tla");
        let full_cfg = include_str!("../../../../../../proofs/symmetry/IntScalarset.cfg");
        let (p, cfg, init, next, invs) = load_and_resolve("IntScalarset", full_tla, full_cfg);
        let certified = symmetry_certificate_with_typed_groups_and_layout_with_oracle(
            &p,
            &cfg,
            &init,
            &next,
            CheckSpec::invariants_only(&invs),
            &[SymGroup::int(vec![1, 2, 3])],
            None,
        )
        .expect("full Int scalarset should certify");
        assert!(certified.certificate.contains("namespace TlxOptimization.GeneratedEquivSymmetry"));
        assert!(certified.certificate.contains("def groupIsInt (g : Fin GroupCount) : Bool :="));
        assert!(certified.certificate.contains("theorem sorts_valid"));
        let layouts = certified.var_layouts.expect("Int scalarset must emit var_layouts");
        assert_eq!(layouts.len(), 3);
        assert!(layouts[0].has_int_key(), "owner should carry IntKey");
        assert!(layouts[1].has_int_key(), "count domain should carry IntKey");
        assert!(!layouts[2].has_int_key(), "ts must stay Plain");
    }

    #[test]
    fn int_scalarset_cross_sort_negatives_fail_closed() {
        let base_cfg = "CONSTANTS\n  Key = {1, 2}\n  Limit = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let groups = [SymGroup::int(vec![1, 2])];
        let bad_specs: &[(&str, &str)] = &[
            (
                "CrossEq",
                "---- MODULE CrossEq ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
                 Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = ts + 1 /\\ k' = k\nInv == k = ts \\/ k # ts\n====\n",
            ),
            (
                "CrossArith",
                "---- MODULE CrossArith ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
                 Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = k + 1 /\\ k' = k\nInv == ts <= Limit + 2\n====\n",
            ),
            (
                "CrossOrder",
                "---- MODULE CrossOrder ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
                 Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = ts + 1 /\\ k' = k\nInv == k < ts \\/ ts <= k\n====\n",
            ),
            (
                "CrossInNat",
                "---- MODULE CrossInNat ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
                 Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = ts + 1 /\\ k' = k\nInv == k \\in Nat\n====\n",
            ),
            (
                "CrossPlainInKey",
                "---- MODULE CrossPlainInKey ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES k, ts\n\
                 Init == k \\in Key /\\ ts = 0\nNext == ts < Limit /\\ ts' = ts + 1 /\\ k' = k\nInv == ts \\in Key \\/ ts \\notin Key\n====\n",
            ),
            (
                "CrossSeqIndex",
                "---- MODULE CrossSeqIndex ----\nEXTENDS Naturals, Sequences\nCONSTANTS Key, Limit\nVARIABLES k, s\n\
                 Init == k \\in Key /\\ s = <<10, 20>>\nNext == k' \\in Key /\\ s' = s\nInv == s[k] > 0\n====\n",
            ),
            (
                "CrossIsABag",
                "---- MODULE CrossIsABag ----\nEXTENDS Bags, Naturals\nCONSTANTS Key, Limit\nVARIABLES m, bad\n\
                 Init == \\E k \\in Key : m = [a |-> k] /\\ bad = FALSE\n\
                 Next == IsABag(m) /\\ bad' = TRUE /\\ UNCHANGED m\nInv == ~bad\n====\n",
            ),
            (
                "UnionIntKey",
                "---- MODULE UnionIntKey ----\nEXTENDS Naturals\nCONSTANTS Key, Limit\nVARIABLES st, step\n\
                 Init == st = [tag |-> \"idle\"] /\\ step = 0\n\
                 Next == step < Limit /\\ step' = step + 1 /\\ \\E k \\in Key : st' = [tag |-> \"busy\", key |-> k]\n\
                 Inv == st.tag \\in {\"idle\", \"busy\"}\n====\n",
            ),
        ];
        for (name, tla) in bad_specs {
            let (p, cfg, init, next, invs) = load_and_resolve(name, tla, base_cfg);
            let res = symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                &p,
                &cfg,
                &init,
                &next,
                CheckSpec::invariants_only(&invs),
                &groups,
                None,
            );
            assert!(res.is_none(), "{name} must fail closed in sym_totality/equiv_sym");
        }

        // Mixing two distinct Int sorts (`Key1 \cup Key2` or `k1 = k2`) must fail closed.
        let two_cfg = "CONSTANTS\n  Key1 = {1, 2}\n  Key2 = {3, 4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let two_groups = [SymGroup::int(vec![1, 2]), SymGroup::int(vec![3, 4])];
        for (name, tla) in [
            (
                "MixTwoIntUnion",
                "---- MODULE MixTwoIntUnion ----\nCONSTANTS Key1, Key2\nVARIABLES s\n\
                 Init == s = Key1 \\cup Key2\nNext == s' = s\nInv == Key1 \\subseteq s\n====\n",
            ),
            (
                "MixTwoIntEq",
                "---- MODULE MixTwoIntEq ----\nCONSTANTS Key1, Key2\nVARIABLES a, b\n\
                 Init == a \\in Key1 /\\ b \\in Key2\nNext == a' \\in Key1 /\\ b' \\in Key2\nInv == a # b\n====\n",
            ),
        ] {
            let (p, cfg, init, next, invs) = load_and_resolve(name, tla, two_cfg);
            let res = symmetry_certificate_with_typed_groups_and_layout_with_oracle(
                &p,
                &cfg,
                &init,
                &next,
                CheckSpec::invariants_only(&invs),
                &two_groups,
                None,
            );
            assert!(res.is_none(), "{name} must fail closed when mixing two Int sorts");
        }
    }
}

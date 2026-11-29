//! Generic recursive finite equivariant value & expression symmetry certificate.
//!
//! Covers arbitrary finite combinations of symmetric keys, key-free atoms,
//! sequences/tuples, finite sets, finite functions, and records over disjoint
//! products of full permutation groups (order <= 5040). Used as a certified
//! fallback when the narrower `keyed` certificate does not apply.

pub(in crate::optimize::phase) mod const_eval;
pub(in crate::optimize::phase) mod lower;
pub(in crate::optimize::phase) mod output;

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::sync::Arc;

use tlx_front::cfg::{CfgValue, Config, EffectiveConst};

use super::domain::Atom;
use super::sym_norm::SymNormalizer;
use super::{model_groups, CertifiedSymmetry, CheckSpec, ScalarsetLayout, SymGroup, SymGroupKind, SymSubgroup};
use crate::{hir::*, Program};

pub(in crate::optimize::phase) type GroupMask = u16;

#[derive(Clone, Debug)]
pub(in crate::optimize::phase) struct GroupInfo {
    pub(in crate::optimize::phase) kind: SymGroupKind,
    pub(in crate::optimize::phase) keys: Vec<Arc<str>>,
    pub(in crate::optimize::phase) key_set: BTreeSet<Arc<str>>,
    pub(in crate::optimize::phase) int_keys: Vec<i32>,
    pub(in crate::optimize::phase) int_key_set: BTreeSet<i32>,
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

/// Fold lowered `EquivRule.Form` conjuncts into one formula, defaulting to
/// `(Form.truth true)` when empty.
pub(in crate::optimize::phase) fn fold_form_conj(forms: impl IntoIterator<Item = String>) -> String {
    let mut it = forms.into_iter();
    let Some(first) = it.next() else {
        return "(Form.truth true)".to_string();
    };
    it.fold(first, |acc, f| format!("(Form.conj {acc} {f})"))
}

/// Generate a connected `EquivRule` certificate for a disjoint product of full
/// permutation groups. Unsupported constructs fail closed (`None`).
pub fn symmetry_certificate(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    observations: &[Expr],
    groups: &[Vec<String>],
) -> Option<String> {
    symmetry_certificate_with_spec(program, cfg, init, next, CheckSpec::invariants_only(observations), groups)
}

/// Generate a connected `EquivRule` certificate covering invariants, init properties,
/// constraints, action constraints, and action properties for `ModelValue` groups.
pub fn symmetry_certificate_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[Vec<String>],
) -> Option<String> {
    let typed = model_groups(groups);
    symmetry_certificate_with_typed_groups(program, cfg, init, next, spec, &typed)
}

/// Generate a connected `EquivRule` certificate covering invariants, init properties,
/// constraints, action constraints, and action properties for typed `Model`, opaque
/// `Str`, and sort-separated `Int` scalarset permutation groups.
pub fn symmetry_certificate_with_typed_groups(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
) -> Option<String> {
    symmetry_certificate_with_typed_groups_and_layout(program, cfg, init, next, spec, groups).map(|c| c.certificate)
}

/// Like [`symmetry_certificate_with_typed_groups`], also returning the certified
/// per-variable [`ScalarsetLayout`] whenever any `SymGroupKind::Int` group is present.
pub fn symmetry_certificate_with_typed_groups_and_layout(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
) -> Option<CertifiedSymmetry> {
    let (groups, all_keys) = validate_typed_groups(groups)?;
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize(e))?;
    let norm_spec = owned_spec.as_spec();

    let const_info = super::sym_totality::collect_const_info(program, cfg);
    let totality = super::sym_totality::TotalityChecker::with_const_info_and_rec_ops(
        program,
        &groups,
        &all_keys,
        const_info,
        &init_norm,
        &next_norm,
        None,
        norm.rec_ops.clone(),
    );
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]) {
        return None;
    }
    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts: Option<Vec<ScalarsetLayout>> = if has_int { Some(totality.extract_var_layouts()?) } else { None };
    let mut ctx = lower::LowerCtx::new(program, &groups, &all_keys, &const_bindings, &totality);
    let init_form = ctx.lower_form(&init_norm, false)?;
    let next_form = ctx.lower_form(&next_norm, true)?;
    let lower_conj = |ctx: &mut lower::LowerCtx<'_>, es: &[Expr], action: bool| -> Option<String> {
        let mut acc = String::from("(Form.truth true)");
        for e in es {
            let f = if action { ctx.lower_action_pred(e)? } else { ctx.lower_form(e, false)? };
            acc = if acc == "(Form.truth true)" { f } else { format!("(Form.conj {acc} {f})") };
        }
        Some(acc)
    };
    let obs_form = lower_conj(&mut ctx, norm_spec.invariants, false)?;
    let init_obs_form = lower_conj(&mut ctx, norm_spec.init_props, false)?;
    let constraint_form = lower_conj(&mut ctx, norm_spec.constraints, false)?;
    let action_constraint_form = lower_conj(&mut ctx, norm_spec.action_constraints, true)?;
    let action_obs_form = lower_conj(&mut ctx, norm_spec.action_props, true)?;

    // Refuse if any group in the product is never referenced by the spec.
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let forms = output::Forms {
        init: &init_form,
        next: &next_form,
        obs: &obs_form,
        init_obs: &init_obs_form,
        constraint: &constraint_form,
        action_constraint: &action_constraint_form,
        action_obs: &action_obs_form,
        constrained: spec.is_constrained(),
    };
    let open = output::render(program, &groups, &mut ctx, init, &forms, var_layouts.as_deref())?;
    let cert = norm.attach_const_subst(open)?;
    Some(CertifiedSymmetry { certificate: cert, var_layouts })
}

/// Generate a connected `SubgroupSymRule` certificate covering invariants,
/// init properties, constraints, action constraints, and action properties for
/// a constant-stabilizing permutation subgroup `G <= prod_i Sym(S_i)`.
///
/// Closed constant expressions referencing moved keys (such as coupled maps
/// `c1 :> k1 @@ c2 :> k2` or ring adjacency tables) are evaluated to `ConstVal`
/// entries in `consts`, checked against every generator in `subgroup.generators`,
/// and re-verified decidably inside Lean (`generatorsValid consts generators = true`).
/// Unsupported constructs or non-automorphic generators fail closed (`None`).
pub fn subgroup_symmetry_certificate_with_spec(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    subgroup: &SymSubgroup,
) -> Option<String> {
    subgroup_symmetry_certificate_with_spec_and_layout(program, cfg, init, next, spec, subgroup).map(|c| c.certificate)
}

/// Like [`subgroup_symmetry_certificate_with_spec`], also returning the certified
/// per-variable [`ScalarsetLayout`] whenever any `SymGroupKind::Int` group is present.
pub fn subgroup_symmetry_certificate_with_spec_and_layout(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    subgroup: &SymSubgroup,
) -> Option<CertifiedSymmetry> {
    let (groups, all_keys, generators) = validate_subgroup(subgroup)?;
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize(e))?;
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
    );
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &[]) {
        return None;
    }
    let has_int = groups.iter().any(|g| g.kind == SymGroupKind::Int);
    let var_layouts: Option<Vec<ScalarsetLayout>> = if has_int { Some(totality.extract_var_layouts()?) } else { None };
    let mut ctx = lower::LowerCtx::for_subgroup(program, &groups, &all_keys, &const_bindings, &totality, &generators);
    let init_form = ctx.lower_form(&init_norm, false)?;
    let next_form = ctx.lower_form(&next_norm, true)?;
    let lower_conj = |ctx: &mut lower::LowerCtx<'_>, es: &[Expr], action: bool| -> Option<String> {
        let mut acc = String::from("(Form.truth true)");
        for e in es {
            let f = if action { ctx.lower_action_pred(e)? } else { ctx.lower_form(e, false)? };
            acc = if acc == "(Form.truth true)" { f } else { format!("(Form.conj {acc} {f})") };
        }
        Some(acc)
    };
    let obs_form = lower_conj(&mut ctx, norm_spec.invariants, false)?;
    let init_obs_form = lower_conj(&mut ctx, norm_spec.init_props, false)?;
    let constraint_form = lower_conj(&mut ctx, norm_spec.constraints, false)?;
    let action_constraint_form = lower_conj(&mut ctx, norm_spec.action_constraints, true)?;
    let action_obs_form = lower_conj(&mut ctx, norm_spec.action_props, true)?;

    // Refuse if any sort in the subgroup is never referenced by the spec.
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let forms = output::Forms {
        init: &init_form,
        next: &next_form,
        obs: &obs_form,
        init_obs: &init_obs_form,
        constraint: &constraint_form,
        action_constraint: &action_constraint_form,
        action_obs: &action_obs_form,
        constrained: spec.is_constrained(),
    };
    let open = output::render_subgroup(program, &groups, &generators, &mut ctx, init, &forms, var_layouts.as_deref())?;
    let cert = norm.attach_const_subst(open)?;
    Some(CertifiedSymmetry { certificate: cert, var_layouts })
}

pub(in crate::optimize::phase) fn validate_subgroup(subgroup: &SymSubgroup) -> Option<(Vec<GroupInfo>, MovedKeys, Vec<Vec<Vec<usize>>>)> {
    if subgroup.groups.is_empty() || subgroup.groups.len() > super::AUTOSYM_MAX_GROUPS || subgroup.generators.is_empty() {
        return None;
    }
    let mut groups = Vec::with_capacity(subgroup.groups.len());
    let mut all_keys = MovedKeys::default();
    let mut universe = 0usize;
    for g in &subgroup.groups {
        if g.keys.len() < 2 {
            return None;
        }
        universe = universe.checked_add(g.keys.len())?;
        if universe > super::SUBGROUP_MAX_UNIVERSE {
            return None;
        }
        let keys: Vec<Arc<str>> = g.keys.iter().map(|s| Arc::from(s.as_str())).collect();
        let key_set: BTreeSet<Arc<str>> = keys.iter().cloned().collect();
        let (int_keys, int_key_set) = match g.kind {
            SymGroupKind::Model => {
                if key_set.len() != g.keys.len() || !all_keys.model.is_disjoint(&key_set) {
                    return None;
                }
                all_keys.model.extend(key_set.iter().cloned());
                (Vec::new(), BTreeSet::new())
            }
            SymGroupKind::Str => {
                if key_set.len() != g.keys.len() || !all_keys.str.is_disjoint(&key_set) {
                    return None;
                }
                all_keys.str.extend(key_set.iter().cloned());
                (Vec::new(), BTreeSet::new())
            }
            SymGroupKind::Int => {
                let ik: Vec<i32> = g.keys.iter().map(|s| s.parse::<i32>().ok()).collect::<Option<_>>()?;
                let iks: BTreeSet<i32> = ik.iter().copied().collect();
                if iks.len() != g.keys.len() || !all_keys.int.is_disjoint(&iks) {
                    return None;
                }
                all_keys.int.extend(iks.iter().copied());
                (ik, iks)
            }
        };
        groups.push(GroupInfo { kind: g.kind, keys, key_set, int_keys, int_key_set });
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
    // Verify 2 <= |<generators>| <= SUBGROUP_MAX_ORDER via bounded BFS closure.
    let id: Vec<usize> = (0..universe).collect();
    let mut visited: HashSet<Vec<usize>> = HashSet::new();
    let mut queue: VecDeque<Vec<usize>> = VecDeque::new();
    visited.insert(id.clone());
    queue.push_back(id);
    while let Some(cur) = queue.pop_front() {
        for gen in &flat_gens {
            let next: Vec<usize> = cur.iter().map(|&x| gen[x]).collect();
            if visited.insert(next.clone()) {
                if (visited.len() as u128) > super::SUBGROUP_MAX_ORDER {
                    return None;
                }
                queue.push_back(next);
            }
        }
    }
    if visited.len() < 2 {
        return None;
    }
    Some((groups, all_keys, subgroup.generators.clone()))
}

/// Generate a connected `ErasedEquivRule` certificate composing unobserved-variable
/// erasure with recursive equivariant symmetry over the exact retained-variable tuple.
pub fn symmetry_projection_certificate_with_typed_groups(
    program: &Program,
    cfg: &Config,
    init: &Expr,
    next: &Expr,
    spec: CheckSpec<'_>,
    groups: &[SymGroup],
    view: &Expr,
) -> Option<String> {
    if groups.iter().any(|g| g.kind == SymGroupKind::Int) {
        return None;
    }
    let (retained, omitted) = super::parse_retained_view(program, view)?;
    let (groups, all_keys) = validate_typed_groups(groups)?;
    let const_bindings = collect_const_bindings(program, cfg)?;
    let mut norm = SymNormalizer::for_equiv_with_config(program, cfg);
    let init_norm = norm.normalize(init)?;
    let next_norm = norm.normalize(next)?;
    let owned_spec = spec.try_map(|e| norm.normalize(e))?;
    let norm_spec = owned_spec.as_spec();

    let const_info = super::sym_totality::collect_const_info(program, cfg);
    let totality = super::sym_totality::TotalityChecker::with_const_info_and_rec_ops(
        program,
        &groups,
        &all_keys,
        const_info,
        &init_norm,
        &next_norm,
        None,
        norm.rec_ops.clone(),
    );
    if !totality.check_all_with_spec(&init_norm, &next_norm, norm_spec, &omitted) {
        return None;
    }

    let init_raw = super::branches_with_if(&init_norm)?;
    let step_raw = super::branches_with_if(&next_norm)?;
    if init_raw.is_empty() || step_raw.is_empty() {
        return None;
    }

    let mut ctx = lower::LowerCtx::with_retained(program, &groups, &all_keys, &const_bindings, &totality, &retained);
    let mut hidden_atoms: Vec<String> = Vec::new();

    let mut init_branches = Vec::with_capacity(init_raw.len());
    for b in &init_raw {
        let hidden = extract_hidden_transfers(b, &omitted, false, &mut hidden_atoms)?;
        let (bounds, body) = ctx.lower_erased_branch(b, &omitted, false)?;
        init_branches.push(output::ErasedBranch { bounds, body, hidden });
    }
    let mut step_branches = Vec::with_capacity(step_raw.len());
    for b in &step_raw {
        let hidden = extract_hidden_transfers(b, &omitted, true, &mut hidden_atoms)?;
        let (bounds, body) = ctx.lower_erased_branch(b, &omitted, true)?;
        step_branches.push(output::ErasedBranch { bounds, body, hidden });
    }

    let lower_conj = |ctx: &mut lower::LowerCtx<'_>, es: &[Expr], action: bool| -> Option<String> {
        let mut acc = String::from("(Form.truth true)");
        for e in es {
            let f = if action { ctx.lower_action_pred(e)? } else { ctx.lower_form(e, false)? };
            acc = if acc == "(Form.truth true)" { f } else { format!("(Form.conj {acc} {f})") };
        }
        Some(acc)
    };
    let obs_form = lower_conj(&mut ctx, norm_spec.invariants, false)?;
    let init_obs_form = lower_conj(&mut ctx, norm_spec.init_props, false)?;
    let constraint_form = lower_conj(&mut ctx, norm_spec.constraints, false)?;
    let action_constraint_form = lower_conj(&mut ctx, norm_spec.action_constraints, true)?;
    let action_obs_form = lower_conj(&mut ctx, norm_spec.action_props, true)?;

    // Refuse if any group in the product is never referenced by the retained spec.
    let full_mask: GroupMask = ((1u32 << groups.len()) - 1) as GroupMask;
    if ctx.used_groups != full_mask {
        return None;
    }

    let erased = output::ErasedSpec {
        retained_count: retained.len(),
        omitted: &omitted,
        init_branches: &init_branches,
        step_branches: &step_branches,
        hidden_atoms: &hidden_atoms,
        obs: &obs_form,
        init_obs: &init_obs_form,
        constraint: &constraint_form,
        action_constraint: &action_constraint_form,
        action_obs: &action_obs_form,
        constrained: spec.is_constrained(),
    };
    norm.attach_const_subst(output::render_erased(&groups, &ctx, init, &erased))
}

fn extract_hidden_transfers(
    branch: &super::Branch,
    omitted: &[VarId],
    primed: bool,
    hidden_atoms: &mut Vec<String>,
) -> Option<Vec<String>> {
    use super::erasure::{branch_hidden_binding, HiddenBinding};
    use crate::optimize::lean::literal;
    let mut out = Vec::with_capacity(omitted.len());
    for &v in omitted {
        let bind = branch_hidden_binding(branch, v, primed)?;
        let term = match bind {
            HiddenBinding::Unchanged => {
                let i = omitted.iter().position(|x| *x == v)?;
                format!("h ⟨{i}, by decide⟩")
            }
            HiddenBinding::Assign { rhs, .. } => match &*rhs.kind {
                ExprKind::Num(n) if i32::try_from(*n).is_ok() => format!("sem.number ({n})"),
                ExprKind::Str(s) => format!("sem.string {}", literal(s)),
                ExprKind::Bool(b) => format!("sem.boolean {b}"),
                ExprKind::Var(u) if primed => {
                    if let Some(i) = omitted.iter().position(|x| x == u) {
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
            },
        };
        out.push(term);
    }
    Some(out)
}

pub(in crate::optimize::phase) fn validate_typed_groups(raw: &[SymGroup]) -> Option<(Vec<GroupInfo>, MovedKeys)> {
    if raw.is_empty() || raw.len() > super::AUTOSYM_MAX_GROUPS {
        return None;
    }
    let mut groups = Vec::with_capacity(raw.len());
    let mut all_keys = MovedKeys::default();
    let mut order: u128 = 1;
    for g in raw {
        if !(2..=super::AUTOSYM_MAX_KEYS).contains(&g.keys.len()) {
            return None;
        }
        let keys: Vec<Arc<str>> = g.keys.iter().map(|s| Arc::from(s.as_str())).collect();
        let key_set: BTreeSet<Arc<str>> = keys.iter().cloned().collect();
        let (int_keys, int_key_set) = match g.kind {
            SymGroupKind::Model => {
                if key_set.len() != g.keys.len() || !all_keys.model.is_disjoint(&key_set) {
                    return None;
                }
                all_keys.model.extend(key_set.iter().cloned());
                (Vec::new(), BTreeSet::new())
            }
            SymGroupKind::Str => {
                if key_set.len() != g.keys.len() || !all_keys.str.is_disjoint(&key_set) {
                    return None;
                }
                all_keys.str.extend(key_set.iter().cloned());
                (Vec::new(), BTreeSet::new())
            }
            SymGroupKind::Int => {
                let ik: Vec<i32> = g.keys.iter().map(|s| s.parse::<i32>().ok()).collect::<Option<_>>()?;
                let iks: BTreeSet<i32> = ik.iter().copied().collect();
                if iks.len() != g.keys.len() || !all_keys.int.is_disjoint(&iks) {
                    return None;
                }
                all_keys.int.extend(iks.iter().copied());
                (ik, iks)
            }
        };
        let fact: u128 = (1..=g.keys.len() as u128).product();
        order = order.checked_mul(fact)?;
        if order > super::AUTOSYM_MAX_ORDER {
            return None;
        }
        groups.push(GroupInfo { kind: g.kind, keys, key_set, int_keys, int_key_set });
    }
    Some((groups, all_keys))
}

/// Partition an exact finite atom set into complete symmetric-group indices and
/// key-free fixed atoms. Fails closed (`None`) if any symmetric group overlaps
/// partially or if an uncovered moved key remains.
pub(in crate::optimize::phase) fn classify_key_set(
    keys: &BTreeSet<Atom>,
    groups: &[GroupInfo],
    all_keys: &MovedKeys,
) -> Option<(Vec<usize>, Vec<Atom>)> {
    let mut sym_groups = Vec::new();
    let mut covered_model: BTreeSet<Arc<str>> = BTreeSet::new();
    let mut covered_str: BTreeSet<Arc<str>> = BTreeSet::new();
    for (gi, g) in groups.iter().enumerate() {
        let present = match g.kind {
            SymGroupKind::Model => g.keys.iter().filter(|k| keys.contains(&Atom::Model((*k).clone()))).count(),
            SymGroupKind::Str => g.keys.iter().filter(|k| keys.contains(&Atom::Str((*k).clone()))).count(),
            SymGroupKind::Int => return None,
        };
        if present == g.keys.len() {
            sym_groups.push(gi);
            match g.kind {
                SymGroupKind::Model => covered_model.extend(g.keys.iter().cloned()),
                SymGroupKind::Str => covered_str.extend(g.keys.iter().cloned()),
                SymGroupKind::Int => return None,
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
    fn certifies_coupled_model_and_str_subgroups_and_rejects_broken_generators() {
        let tla = r#"---- MODULE CoupledSub ----
EXTENDS TLC, Naturals
CONSTANTS Client, Key, c1, c2, k1, k2
VARIABLE owned
ClientPrimary == c1 :> k1 @@ c2 :> k2
Init == owned = [c \in Client |-> ClientPrimary[c]]
Next == \E c \in Client : owned' = [owned EXCEPT ![c] = ClientPrimary[c]]
Inv == \A c \in Client : owned[c] \in Key
====
"#;
        let cfg_src =
            "CONSTANTS Client = {c1, c2}\n Key = {k1, k2}\n c1 = c1\n c2 = c2\n k1 = k1\n k2 = k2\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (p, cfg, init, next, invs) = load_and_resolve("CoupledSub", tla, cfg_src);
        let spec = CheckSpec::invariants_only(&invs);
        let good = SymSubgroup {
            groups: vec![SymGroup::model(vec!["c1".into(), "c2".into()]), SymGroup::model(vec!["k1".into(), "k2".into()])],
            generators: vec![vec![vec![1, 0], vec![1, 0]]],
        };
        let cert =
            subgroup_symmetry_certificate_with_spec(&p, &cfg, &init, &next, spec, &good).expect("coupled (c1 c2)(k1 k2) should certify");
        assert!(cert.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"));
        assert!(cert.contains("def consts : List (ConstVal groupSizes)"));
        assert!(cert.contains("theorem generators_valid"));
        assert!(cert.contains("theorem generated_subgroup_sound"));

        // Uncoupled generator `(c1 c2)` alone breaks ClientPrimary and must be refused.
        let bad = SymSubgroup { groups: good.groups.clone(), generators: vec![vec![vec![1, 0], vec![0, 1]]] };
        assert!(subgroup_symmetry_certificate_with_spec(&p, &cfg, &init, &next, spec, &bad).is_none());

        // String scalarset variant.
        let tla_str = r#"---- MODULE CoupledStr ----
EXTENDS TLC, Naturals
CONSTANTS Client, Key
VARIABLE owned
ClientPrimary == "c1" :> "k1" @@ "c2" :> "k2"
Init == owned = [c \in Client |-> ClientPrimary[c]]
Next == \E c \in Client : owned' = [owned EXCEPT ![c] = ClientPrimary[c]]
Inv == \A c \in Client : owned[c] \in Key
====
"#;
        let cfg_str = "CONSTANTS Client = {\"c1\", \"c2\"}\n Key = {\"k1\", \"k2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (ps, cfgs, inits, nexts, invss) = load_and_resolve("CoupledStr", tla_str, cfg_str);
        let good_str = SymSubgroup {
            groups: vec![SymGroup::str(vec!["c1".into(), "c2".into()]), SymGroup::str(vec!["k1".into(), "k2".into()])],
            generators: vec![vec![vec![1, 0], vec![1, 0]]],
        };
        let cert_str = subgroup_symmetry_certificate_with_spec(&ps, &cfgs, &inits, &nexts, CheckSpec::invariants_only(&invss), &good_str)
            .expect("coupled opaque String subgroup should certify");
        assert!(cert_str.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"));
    }

    #[test]
    fn certifies_directed_and_undirected_ring_subgroups_and_constrained_spec() {
        let tla = r#"---- MODULE RingSub ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2, n3, n4
VARIABLE tok, step
NextNode == [n \in Node |-> CASE n = n1 -> n2 [] n = n2 -> n3 [] n = n3 -> n4 [] n = n4 -> n1]
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == tok \in Node /\ step = 0
Next == step < 3 /\ tok' = NextNode[tok] /\ step' = step + 1
Inv == tok \in Node
StateConstraint == step <= 2
ActProp == [step' >= step]_<<tok, step>>
====
"#;
        let cfg_src = "CONSTANTS Node = {n1, n2, n3, n4}\n n1 = n1\n n2 = n2\n n3 = n3\n n4 = n4\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (mut p, cfg, init, next, invs) = load_and_resolve("RingSub", tla, cfg_src);
        let mut resolve = |op: &str| {
            let Some(RootSymbol::Def(id)) = p.lookup_root(op) else { panic!("missing {op}") };
            Expr::new(ExprKind::Apply { op: OpRef::Def(id), args: vec![] }, p.defs[id.idx()].span)
        };
        let constraints = [resolve("StateConstraint")];
        let action_props = [resolve("ActProp")];
        let spec = CheckSpec { invariants: &invs, constraints: &constraints, action_props: &action_props, ..CheckSpec::default() };

        // Directed Z_4 rotation fixes NextNode.
        let z4 = SymSubgroup {
            groups: vec![SymGroup::model(vec!["n1".into(), "n2".into(), "n3".into(), "n4".into()])],
            generators: vec![vec![vec![1, 2, 3, 0]]],
        };
        let cert = subgroup_symmetry_certificate_with_spec(&p, &cfg, &init, &next, spec, &z4)
            .expect("directed Z_4 constrained ring should certify");
        assert!(cert.contains("theorem constrained_optimization_correct"));
        assert!(cert.contains("theorem generators_valid"));

        // Reflection `(n1 n4)(n2 n3)` breaks directed NextNode and must be refused.
        let d4 = SymSubgroup { groups: z4.groups.clone(), generators: vec![vec![vec![1, 2, 3, 0]], vec![vec![3, 2, 1, 0]]] };
        assert!(subgroup_symmetry_certificate_with_spec(&p, &cfg, &init, &next, spec, &d4).is_none());

        // Undirected ring using Edges certifies full D_4.
        let tla_undir = r#"---- MODULE UndirRing ----
EXTENDS TLC, Naturals
CONSTANTS Node, n1, n2, n3, n4
VARIABLE cur
Edges == {{n1, n2}, {n2, n3}, {n3, n4}, {n4, n1}}
Init == cur \in Node
Next == \E m \in Node : {cur, m} \in Edges /\ cur' = m
Inv == cur \in Node
====
"#;
        let (pu, cfgu, initu, nextu, invsu) = load_and_resolve("UndirRing", tla_undir, cfg_src);
        let cert_d4 = subgroup_symmetry_certificate_with_spec(&pu, &cfgu, &initu, &nextu, CheckSpec::invariants_only(&invsu), &d4)
            .expect("undirected D_4 ring should certify");
        assert!(cert_d4.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"));
    }

    #[test]
    fn int_scalarset_full_and_coupled_certify_with_sorts_valid() {
        let full_tla = include_str!("../../../../../../proofs/symmetry/IntScalarset.tla");
        let full_cfg = include_str!("../../../../../../proofs/symmetry/IntScalarset.cfg");
        let (p, cfg, init, next, invs) = load_and_resolve("IntScalarset", full_tla, full_cfg);
        let certified = symmetry_certificate_with_typed_groups_and_layout(
            &p,
            &cfg,
            &init,
            &next,
            CheckSpec::invariants_only(&invs),
            &[SymGroup::int(vec![1, 2, 3])],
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

        let coupled_tla = include_str!("../../../../../../proofs/symmetry/CoupledIntKey.tla");
        let coupled_cfg = include_str!("../../../../../../proofs/symmetry/CoupledIntKey.cfg");
        let (pc, cfgc, initc, nextc, invsc) = load_and_resolve("CoupledIntKey", coupled_tla, coupled_cfg);
        let sg = SymSubgroup {
            groups: vec![SymGroup::model(vec!["c1".into(), "c2".into()]), SymGroup::int(vec![1, 2])],
            generators: vec![vec![vec![1, 0], vec![1, 0]]],
        };
        let cert_c =
            subgroup_symmetry_certificate_with_spec_and_layout(&pc, &cfgc, &initc, &nextc, CheckSpec::invariants_only(&invsc), &sg)
                .expect("coupled (Model, Int) subgroup should certify");
        assert!(cert_c.certificate.contains("namespace TlxOptimization.GeneratedSubgroupSymmetry"));
        assert!(cert_c.certificate.contains("def groupIsInt (g : Fin GroupCount) : Bool :="));
        assert!(cert_c.certificate.contains("theorem sorts_valid"));
        let clayouts = cert_c.var_layouts.expect("coupled Int subgroup must emit var_layouts");
        assert!(!clayouts[0].has_int_key(), "next_ts must stay Plain");
        assert!(!clayouts[1].has_int_key(), "client_ts must stay Plain");
        assert!(clayouts[2].has_int_key(), "locks must carry IntKey");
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
            let res = symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&invs), &groups);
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
            let res =
                symmetry_certificate_with_typed_groups_and_layout(&p, &cfg, &init, &next, CheckSpec::invariants_only(&invs), &two_groups);
            assert!(res.is_none(), "{name} must fail closed when mixing two Int sorts");
        }
    }
}

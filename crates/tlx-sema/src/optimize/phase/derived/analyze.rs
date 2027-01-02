//! Candidate discovery and inductive verification for inductively determined
//! derived state (`DerivedStateCertificate.lean`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit, Program};

use super::super::{
    collect_phase_vars,
    domain::{Domain, Domains},
    erasure::{
        record_fields::{
            branch_record_binding, collect_reads, discover_fixed_record_schemas_with_depth, extract_var_field_read, is_var_field_read,
            FieldLivenessGraph, ReadCoord, RecordBranchBinding, RecordSchema,
        },
        HiddenBinding,
    },
    expr_alpha_eq, expr_alpha_eq_with_locals, mentions_phase_var, mentions_var, ordinary_unchanged, scan_unique_branch_binding,
    sym_totality::{CheckEnv, ConstInfo, TotalityChecker},
    try_subst_local, unchanged, variable, Branch, CheckSpec, ReversedEqPolicy, UniqueBranchBinding,
};
use super::simplify::{
    build_next_var_map, domains_from_bounds, env_from_bounds, simplify_derived_expr, simplify_total_derived_expr, subst_keyed_point_update,
    subst_record_field, subst_state_vars, subst_state_vars_with, SubstOpts, MAX_EVAL_DEPTH,
};
use super::{CoreCoord, DerivedBranchInfo, DerivedKind, DerivedPlan, DerivedSlot, DerivedSpecEntry, MapStepKind, ScalarStepKind};

const MAX_DERIVED_SLOTS: usize = 32;

/// Candidate derived equation mined from `Init` or `INVARIANT` hints (never
/// trusted — always verified inductively on every `Init` and `Next` branch).
#[derive(Clone, Debug)]
struct Candidate {
    slot: DerivedSlot,
    kind: DerivedKind,
}

fn flatten_conj(e: &Expr, out: &mut Vec<Expr>) {
    match &*e.kind {
        ExprKind::And(es) => {
            for item in es {
                flatten_conj(item, out);
            }
        }
        _ => out.push(e.clone()),
    }
}

fn try_extract_keyed_fn(e: &Expr) -> Option<(Expr, LocalId, Expr)> {
    let ExprKind::FnConstruct { bounds, body } = &*e.kind else { return None };
    let [bound] = bounds.as_slice() else { return None };
    let BoundVars::Many(ids) = &bound.vars else { return None };
    let [id] = ids.as_slice() else { return None };
    Some((bound.set.clone(), *id, body.clone()))
}

/// Extract the unique deterministic binding of `v` on `branch`, accepting both
/// `v = rhs` and swapped `rhs = v` (when `rhs` is not itself a binding of
/// another variable at the same phase).
fn branch_derived_binding(branch: &Branch, v: VarId, primed: bool) -> Option<HiddenBinding> {
    match scan_unique_branch_binding(branch, v, primed, ReversedEqPolicy::AcceptNonVarLhs)? {
        UniqueBranchBinding::Unchanged { ordinary } => ordinary.then_some(HiddenBinding::Unchanged),
        UniqueBranchBinding::Assign { term_idx, rhs, .. } => {
            if primed {
                let mut pvars = BTreeSet::new();
                collect_phase_vars(&rhs, true, &mut pvars);
                if pvars.contains(&v) {
                    return None;
                }
            } else if mentions_phase_var(&rhs, true) || mentions_var(&rhs, v) {
                return None;
            }
            Some(HiddenBinding::Assign { term_idx, rhs })
        }
    }
}

fn push_unique_candidate(out: &mut Vec<Candidate>, cand: Candidate) {
    if out.len() >= MAX_DERIVED_SLOTS * 4 {
        return;
    }
    let dup = out.iter().any(|existing| {
        existing.slot == cand.slot
            && match (&existing.kind, &cand.kind) {
                (DerivedKind::Scalar(a), DerivedKind::Scalar(b)) => expr_alpha_eq(a, b),
                (
                    DerivedKind::KeyedMap { domain_set: d1, key_local: l1, body: b1 },
                    DerivedKind::KeyedMap { domain_set: d2, key_local: l2, body: b2 },
                ) => expr_alpha_eq(d1, d2) && expr_alpha_eq_with_locals(b1, b2, &[(*l1, *l2)]),
                _ => false,
            }
    });
    if !dup {
        out.push(cand);
    }
}

fn mine_candidates(
    program: &Program,
    initial: &[Branch],
    spec: CheckSpec<'_>,
    schemas: &BTreeMap<VarId, RecordSchema>,
    avoid_str_keys: &BTreeSet<Arc<str>>,
    excluded_vars: &BTreeSet<VarId>,
) -> Vec<Candidate> {
    let mut out = Vec::new();
    // 1. Mine from first Init branch deterministic bindings.
    if let Some(first_init) = initial.first() {
        for vi in 0..program.vars.len() {
            let v = VarId(vi as u32);
            if excluded_vars.contains(&v) {
                continue;
            }
            if let Some(schema) = schemas.get(&v) {
                if let Some(RecordBranchBinding::Assign { decomposed, .. }) = branch_record_binding(first_init, v, schema, None, false) {
                    for (path, rhs) in decomposed.leaves() {
                        if let [field] = path.as_slice() {
                            if !avoid_str_keys.contains(field) && !mentions_phase_var(rhs, true) && !mentions_var(rhs, v) {
                                push_unique_candidate(
                                    &mut out,
                                    Candidate { slot: DerivedSlot::RecordField(v, field.clone()), kind: DerivedKind::Scalar(rhs.clone()) },
                                );
                            }
                        }
                    }
                }
                continue;
            }
            if let Some(HiddenBinding::Assign { rhs, .. }) = branch_derived_binding(first_init, v, false) {
                if let Some((domain_set, key_local, body)) = try_extract_keyed_fn(&rhs) {
                    if !mentions_var(&domain_set, v) && !mentions_var(&body, v) {
                        push_unique_candidate(
                            &mut out,
                            Candidate { slot: DerivedSlot::WholeVar(v), kind: DerivedKind::KeyedMap { domain_set, key_local, body } },
                        );
                    }
                }
                push_unique_candidate(&mut out, Candidate { slot: DerivedSlot::WholeVar(v), kind: DerivedKind::Scalar(rhs) });
            }
        }
    }

    // 2. Mine hints from `INVARIANT` and `Init` conjuncts (never trusted!).
    let mut hints = Vec::new();
    for inv in spec.invariants {
        flatten_conj(inv, &mut hints);
    }
    for b in initial {
        for t in &b.terms {
            flatten_conj(t, &mut hints);
        }
    }
    for c in &hints {
        mine_hint_conjunct(c, schemas, avoid_str_keys, excluded_vars, &mut out);
    }
    out
}

fn mine_hint_conjunct(
    c: &Expr,
    schemas: &BTreeMap<VarId, RecordSchema>,
    avoid_str_keys: &BTreeSet<Arc<str>>,
    excluded_vars: &BTreeSet<VarId>,
    out: &mut Vec<Candidate>,
) {
    match &*c.kind {
        ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
            for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                if mentions_phase_var(rhs, true) {
                    continue;
                }
                if let Some(v) = variable(lhs, false) {
                    if excluded_vars.contains(&v) || schemas.contains_key(&v) || mentions_var(rhs, v) {
                        continue;
                    }
                    if let Some((domain_set, key_local, body)) = try_extract_keyed_fn(rhs) {
                        if !mentions_var(&domain_set, v) && !mentions_var(&body, v) {
                            push_unique_candidate(
                                out,
                                Candidate { slot: DerivedSlot::WholeVar(v), kind: DerivedKind::KeyedMap { domain_set, key_local, body } },
                            );
                        }
                    }
                    push_unique_candidate(out, Candidate { slot: DerivedSlot::WholeVar(v), kind: DerivedKind::Scalar(rhs.clone()) });
                } else if let Some((v, field)) = extract_var_field_read(lhs) {
                    if !excluded_vars.contains(&v)
                        && !avoid_str_keys.contains(&field)
                        && schemas.get(&v).is_some_and(|s| s.direct_fields().is_some_and(|m| m.contains_key(&field)))
                        && !mentions_var(rhs, v)
                    {
                        push_unique_candidate(
                            out,
                            Candidate { slot: DerivedSlot::RecordField(v, field), kind: DerivedKind::Scalar(rhs.clone()) },
                        );
                    }
                }
            }
        }
        ExprKind::Quant { kind: QuantKind::Forall, bounds, body } if bounds.len() == 1 => {
            let bound = &bounds[0];
            let BoundVars::Many(ids) = &bound.vars else { return };
            let [key_local] = ids.as_slice() else { return };
            let mut body_conjs = Vec::new();
            flatten_conj(body, &mut body_conjs);
            for bc in &body_conjs {
                let ExprKind::Builtin { op: B::Eq, args } = &*bc.kind else { continue };
                if args.len() != 2 {
                    continue;
                }
                for (lhs, rhs) in [(&args[0], &args[1]), (&args[1], &args[0])] {
                    if mentions_phase_var(rhs, true) {
                        continue;
                    }
                    if let ExprKind::FnApp { func, args: fargs } = &*lhs.kind {
                        if fargs.len() == 1 && matches!(&*fargs[0].kind, ExprKind::Local(l) if *l == *key_local) {
                            if let Some(v) = variable(func, false) {
                                if !excluded_vars.contains(&v)
                                    && !schemas.contains_key(&v)
                                    && !mentions_var(&bound.set, v)
                                    && !mentions_var(rhs, v)
                                {
                                    push_unique_candidate(
                                        out,
                                        Candidate {
                                            slot: DerivedSlot::WholeVar(v),
                                            kind: DerivedKind::KeyedMap {
                                                domain_set: bound.set.clone(),
                                                key_local: *key_local,
                                                body: rhs.clone(),
                                            },
                                        },
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

fn extract_init_bindings(program: &Program, branch: &Branch, schemas: &BTreeMap<VarId, RecordSchema>) -> BTreeMap<VarId, Expr> {
    let mut map = BTreeMap::new();
    for vi in 0..program.vars.len() {
        let v = VarId(vi as u32);
        if let Some(schema) = schemas.get(&v) {
            if let Some(RecordBranchBinding::Assign { term_idx, .. }) = branch_record_binding(branch, v, schema, None, false) {
                if let ExprKind::Builtin { op: B::Eq, args } = &*branch.terms[term_idx].kind {
                    map.insert(v, args[1].clone());
                }
            }
        } else if let Some(HiddenBinding::Assign { rhs, .. }) = branch_derived_binding(branch, v, false) {
            map.insert(v, rhs);
        }
    }
    map
}

/// Per-branch deterministic `Next` bindings for core variables, plus actor-keyed
/// `EXCEPT` detection for `kmapWritesActor` vs `kmapWritesGlobal`.
#[derive(Clone, Debug)]
pub(super) struct NextBranchBindings {
    pub(super) next_exprs: BTreeMap<VarId, Expr>,
    unchanged_vars: BTreeSet<VarId>,
    unchanged_fields: BTreeSet<(VarId, Arc<str>)>,
    single_key_except: BTreeMap<VarId, (Expr, Expr)>,
}

pub(super) fn extract_next_bindings(program: &Program, branch: &Branch, schemas: &BTreeMap<VarId, RecordSchema>) -> NextBranchBindings {
    let mut next_exprs = BTreeMap::new();
    let mut unchanged_vars = BTreeSet::new();
    let mut unchanged_fields = BTreeSet::new();
    let mut single_key_except = BTreeMap::new();

    for vi in 0..program.vars.len() {
        let v = VarId(vi as u32);
        if let Some(schema) = schemas.get(&v) {
            let field_names = schema.direct_field_names();
            match branch_record_binding(branch, v, schema, Some(schemas), true) {
                Some(RecordBranchBinding::Unchanged) => {
                    unchanged_vars.insert(v);
                    for f in &field_names {
                        unchanged_fields.insert((v, f.clone()));
                    }
                    next_exprs.insert(v, Expr::new(ExprKind::Var(v), program.vars[vi].span));
                }
                Some(RecordBranchBinding::Assign { term_idx, decomposed }) => {
                    if let ExprKind::Builtin { op: B::Eq, args } = &*branch.terms[term_idx].kind {
                        next_exprs.insert(v, args[1].clone());
                    }
                    let mut all_unch = true;
                    for f in &field_names {
                        if let Some(rhs) = decomposed.get_leaf(std::slice::from_ref(f)) {
                            if is_var_field_read(rhs, Some(v), f) {
                                unchanged_fields.insert((v, f.clone()));
                            } else {
                                all_unch = false;
                            }
                        } else {
                            all_unch = false;
                        }
                    }
                    if all_unch {
                        unchanged_vars.insert(v);
                    }
                }
                None => {}
            }
            continue;
        }
        match branch_derived_binding(branch, v, true) {
            Some(HiddenBinding::Unchanged) => {
                unchanged_vars.insert(v);
                next_exprs.insert(v, Expr::new(ExprKind::Var(v), program.vars[vi].span));
            }
            Some(HiddenBinding::Assign { rhs, .. }) => {
                if variable(&rhs, false) == Some(v) {
                    unchanged_vars.insert(v);
                } else if let ExprKind::Except { base, updates } = &*rhs.kind {
                    if variable(base, false) == Some(v) && updates.len() == 1 {
                        if let ([ExceptKey::Index(iargs)], new_val) = (updates[0].0.as_slice(), &updates[0].1) {
                            if iargs.len() == 1 && !mentions_phase_var(&iargs[0], true) {
                                single_key_except.insert(v, (iargs[0].clone(), new_val.clone()));
                            }
                        }
                    }
                }
                next_exprs.insert(v, rhs);
            }
            None => {}
        }
    }

    NextBranchBindings { next_exprs, unchanged_vars, unchanged_fields, single_key_except }
}

fn collect_keyed_deps(
    e: &Expr,
    key_local: LocalId,
    schemas: &BTreeMap<VarId, RecordSchema>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    same_key_kmaps: &mut BTreeSet<VarId>,
    global_vars: &mut BTreeSet<ReadCoord>,
    depth: usize,
) -> bool {
    if depth >= MAX_EVAL_DEPTH {
        return false;
    }
    if let Some((v, field)) = extract_var_field_read(e) {
        if schemas.get(&v).is_some_and(|s| s.direct_fields().is_some_and(|m| m.contains_key(&field))) {
            global_vars.insert(ReadCoord::field(v, field));
            return true;
        }
    }
    if let ExprKind::FnApp { func, args } = &*e.kind {
        if args.len() == 1 && matches!(&*args[0].kind, ExprKind::Local(l) if *l == key_local) {
            if let Some(v) = variable(func, false) {
                if !schemas.contains_key(&v) {
                    same_key_kmaps.insert(v);
                    return true;
                }
            }
        }
    }
    match &*e.kind {
        ExprKind::Var(v) => {
            global_vars.insert(ReadCoord::whole(*v));
            true
        }
        ExprKind::Apply { op: OpRef::Def(d), args } => {
            let Some(Some(vs)) = opaque_vars.get(d) else { return false };
            for &v in vs {
                global_vars.insert(ReadCoord::whole(v));
            }
            args.iter().all(|a| collect_keyed_deps(a, key_local, schemas, opaque_vars, same_key_kmaps, global_vars, depth + 1))
        }
        ExprKind::Builtin { op, .. } if op.metadata().effect != crate::builtins::Effect::Pure => false,
        ExprKind::Builtin { op: B::Prime | B::Enabled | B::Unchanged, .. } | ExprKind::At => false,
        _ => {
            let mut ok = true;
            visit::children(e, &mut |c| {
                ok &= collect_keyed_deps(c, key_local, schemas, opaque_vars, same_key_kmaps, global_vars, depth + 1);
            });
            ok
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn record_field_has_no_bare_reads(
    v: VarId,
    schema: &RecordSchema,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    schemas: &BTreeMap<VarId, RecordSchema>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    totality: &TotalityChecker<'_>,
) -> bool {
    let check_expr = |e: &Expr| -> bool {
        let mut reads = BTreeSet::new();
        collect_reads(e, schemas, opaque_vars, true, &mut reads) && !reads.contains(&ReadCoord::whole(v))
    };
    if !spec.all_exprs().all(check_expr) {
        return false;
    }
    let env = CheckEnv::default();
    for (branches, primed) in [(initial, false), (steps, true)] {
        for b in branches {
            if !b.bounds.iter().all(|bnd| check_expr(&bnd.set)) {
                return false;
            }
            let Some(bind) = branch_record_binding(b, v, schema, primed.then_some(schemas), primed) else { return false };
            let assign_idx = match &bind {
                RecordBranchBinding::Unchanged => None,
                RecordBranchBinding::Assign { term_idx, decomposed } => {
                    for sh in &decomposed.shadowed {
                        if totality.check_expr_total_shape_with_prime(sh, primed, &env).is_none() {
                            return false;
                        }
                    }
                    for cond in &decomposed.conds {
                        if !totality.check_form_total(cond, primed, false, &env) {
                            return false;
                        }
                    }
                    for (_, val) in decomposed.leaves() {
                        if !check_expr(val) {
                            return false;
                        }
                    }
                    for val in decomposed.conds.iter().chain(&decomposed.shadowed) {
                        if !check_expr(val) {
                            return false;
                        }
                    }
                    Some(*term_idx)
                }
            };
            for (idx, term) in b.terms.iter().enumerate() {
                if Some(idx) == assign_idx {
                    continue;
                }
                if primed {
                    if let ExprKind::Builtin { op: B::Unchanged, args } = &*term.kind {
                        if args.len() == 1 && unchanged(&args[0], v) > 0 {
                            if !ordinary_unchanged(&args[0]) {
                                return false;
                            }
                            continue;
                        }
                    }
                }
                if !check_expr(term) {
                    return false;
                }
            }
        }
    }
    true
}

#[derive(Clone, Debug)]
struct CandidateDeps {
    scalar_deps: BTreeSet<ReadCoord>,
    same_key_kmaps: BTreeSet<VarId>,
    global_kmaps: BTreeSet<VarId>,
}

fn collect_and_check_deps(
    cand: &Candidate,
    schemas: &BTreeMap<VarId, RecordSchema>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    totality: &TotalityChecker<'_>,
) -> Option<CandidateDeps> {
    let mut scalar_deps = BTreeSet::new();
    let mut same_key_kmaps = BTreeSet::new();
    let mut global_kmaps = BTreeSet::new();
    match &cand.kind {
        DerivedKind::Scalar(expr) => {
            if !collect_reads(expr, schemas, opaque_vars, false, &mut scalar_deps) {
                return None;
            }
            totality.check_expr_total_shape_with_prime(expr, false, &CheckEnv::default())?;
        }
        DerivedKind::KeyedMap { domain_set, key_local, body } => {
            if mentions_phase_var(domain_set, false) || mentions_phase_var(domain_set, true) {
                return None;
            }
            let mut global_reads = BTreeSet::new();
            if !collect_keyed_deps(body, *key_local, schemas, opaque_vars, &mut same_key_kmaps, &mut global_reads, 0) {
                return None;
            }
            for r in global_reads {
                if r.is_whole() && same_key_kmaps.contains(&r.var) {
                    global_kmaps.insert(r.var);
                } else {
                    scalar_deps.insert(r);
                }
            }
            totality.check_expr_total_shape_with_prime(&cand.kind.as_expr(), false, &CheckEnv::default())?;
        }
    }
    let self_dep = match &cand.slot {
        DerivedSlot::WholeVar(v) => scalar_deps.iter().any(|r| r.var == *v) || same_key_kmaps.contains(v) || global_kmaps.contains(v),
        DerivedSlot::RecordField(v, f) => {
            scalar_deps.contains(&ReadCoord::whole(*v)) || scalar_deps.contains(&ReadCoord::field(*v, f.clone()))
        }
    };
    (!self_dep).then_some(CandidateDeps { scalar_deps, same_key_kmaps, global_kmaps })
}

#[allow(clippy::too_many_arguments)]
fn verify_init_branches(
    cand: &Candidate,
    initial: &[Branch],
    init_bindings: &[BTreeMap<VarId, Expr>],
    schemas: &BTreeMap<VarId, RecordSchema>,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    proved_consts: &ProvedConstants,
    totality: &TotalityChecker<'_>,
) -> bool {
    for (ib, b) in initial.iter().enumerate() {
        let init_rhs = match &cand.slot {
            DerivedSlot::WholeVar(v) => match branch_derived_binding(b, *v, false) {
                Some(HiddenBinding::Assign { rhs, .. }) => rhs,
                _ => return false,
            },
            DerivedSlot::RecordField(v, field) => {
                let Some(schema) = schemas.get(v) else { return false };
                let Some(RecordBranchBinding::Assign { decomposed, .. }) = branch_record_binding(b, *v, schema, None, false) else {
                    return false;
                };
                if !decomposed.shadowed.is_empty() {
                    return false;
                }
                let Some(f_rhs) = decomposed.get_leaf(std::slice::from_ref(field)) else { return false };
                f_rhs.clone()
            }
        };
        let ibinds = &init_bindings[ib];
        let b_domains = domains_from_bounds(&b.bounds);
        let b_env = env_from_bounds(totality, &b.bounds);
        // Eliminating `v = init_rhs` (or `r.f = f_rhs`) drops evaluation of
        // `init_rhs`, so it must be proved total before we accept the branch.
        if totality.check_expr_total_shape_with_prime(&init_rhs, false, &b_env).is_none() {
            return false;
        }
        let b_opts = SubstOpts { const_info, initial_domains: &b_domains, verified_except_vars: None };
        let lhs_norm = proved_consts.apply(&init_rhs, const_info, totality, &b_env);
        let lhs_sub = subst_state_vars_with(&init_rhs, ibinds, &BTreeMap::new(), &b_opts)
            .map(|e| proved_consts.apply(&e, const_info, totality, &b_env));
        let matches = match &cand.kind {
            DerivedKind::Scalar(f_expr) => {
                let direct = proved_consts.apply(f_expr, const_info, totality, &b_env);
                expr_alpha_eq(&lhs_norm, &direct)
                    || subst_state_vars_with(f_expr, ibinds, &BTreeMap::new(), &b_opts).is_some_and(|sub| {
                        let sub_norm = proved_consts.apply(&sub, const_info, totality, &b_env);
                        expr_alpha_eq(&lhs_norm, &sub_norm) || lhs_sub.as_ref().is_some_and(|ls| expr_alpha_eq(ls, &sub_norm))
                    })
            }
            DerivedKind::KeyedMap { domain_set, key_local, body } => {
                let direct = proved_consts.apply(&cand.kind.as_expr(), const_info, totality, &b_env);
                if expr_alpha_eq(&lhs_norm, &direct) {
                    true
                } else if let Some((init_dom, init_k, init_body)) = try_extract_keyed_fn(&lhs_norm) {
                    let mut map_domains = b_domains.clone();
                    map_domains.push((init_k, Some(init_dom.clone())));
                    let mut map_env = b_env.clone();
                    if let Some(super::super::sym_totality::Shape::Set { elem, .. }) =
                        totality.check_expr_total_shape_with_prime(&init_dom, false, &map_env)
                    {
                        map_env.bind_local(init_k, (*elem).clone(), None);
                    }
                    let map_opts = SubstOpts { const_info, initial_domains: &map_domains, verified_except_vars: None };
                    expr_alpha_eq(&simplify_derived_expr(&init_dom, const_info), &simplify_derived_expr(domain_set, const_info))
                        && try_subst_local(body, *key_local, &Expr::new(ExprKind::Local(init_k), init_body.span))
                            .and_then(|bk| subst_state_vars_with(&bk, ibinds, &BTreeMap::new(), &map_opts))
                            .is_some_and(|sub| {
                                let sub_norm = proved_consts.apply(&sub, const_info, totality, &map_env);
                                let init_b_norm = proved_consts.apply(&init_body, const_info, totality, &map_env);
                                expr_alpha_eq(&init_b_norm, &sub_norm)
                                    || subst_state_vars_with(&init_body, ibinds, &BTreeMap::new(), &map_opts).is_some_and(|isub| {
                                        expr_alpha_eq(&proved_consts.apply(&isub, const_info, totality, &map_env), &sub_norm)
                                    })
                            })
                } else {
                    false
                }
            }
        };
        if !matches {
            return false;
        }
    }
    true
}

/// Proved inductive constants (zero-dependency derived slots) available for
/// simplifying both sides of an equivalence check during refinement.
#[derive(Default)]
struct ProvedConstants {
    whole: BTreeMap<VarId, Expr>,
    fields: Vec<(VarId, Arc<str>, Expr)>,
}

impl ProvedConstants {
    fn is_empty(&self) -> bool {
        self.whole.is_empty() && self.fields.is_empty()
    }

    fn apply(&self, e: &Expr, const_info: &BTreeMap<ConstId, ConstInfo<'_>>, totality: &TotalityChecker<'_>, env: &CheckEnv) -> Expr {
        if self.is_empty() {
            return simplify_total_derived_expr(e, const_info, totality, env);
        }
        let mut cur = subst_state_vars(e, &self.whole, &self.whole).unwrap_or_else(|| e.clone());
        for (v, f, rep) in &self.fields {
            if let Some(next) = subst_record_field(&cur, *v, f, Some(rep), Some(rep)) {
                cur = next;
            }
        }
        simplify_total_derived_expr(&cur, const_info, totality, env)
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_scalar_step(
    program: &Program,
    cand: &Candidate,
    f_expr: &Expr,
    b: &Branch,
    nb: &NextBranchBindings,
    deps: &CandidateDeps,
    schemas: &BTreeMap<VarId, RecordSchema>,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    proved_consts: &ProvedConstants,
    totality: &TotalityChecker<'_>,
    all_deps_unchanged: bool,
) -> Option<ScalarStepKind> {
    let (is_unchanged, opt_rhs) = match &cand.slot {
        DerivedSlot::WholeVar(v) => match branch_derived_binding(b, *v, true)? {
            HiddenBinding::Unchanged => (true, None),
            HiddenBinding::Assign { rhs, .. } => {
                if variable(&rhs, false) == Some(*v) {
                    (true, None)
                } else {
                    (false, Some(rhs))
                }
            }
        },
        DerivedSlot::RecordField(v, field) => {
            let schema = schemas.get(v)?;
            match branch_record_binding(b, *v, schema, Some(schemas), true)? {
                RecordBranchBinding::Unchanged => (true, None),
                RecordBranchBinding::Assign { decomposed, .. } => {
                    if !decomposed.shadowed.is_empty() {
                        return None;
                    }
                    let rhs = decomposed.get_leaf(std::slice::from_ref(field))?.clone();
                    if is_var_field_read(&rhs, Some(*v), field) {
                        (true, None)
                    } else {
                        (false, Some(rhs))
                    }
                }
            }
        }
    };
    if is_unchanged {
        return all_deps_unchanged.then_some(ScalarStepKind::Frame);
    }
    let rhs = opt_rhs?;
    let next_map = build_next_var_map(program, &nb.next_exprs, rhs.span);
    let b_domains = domains_from_bounds(&b.bounds);
    let b_env = env_from_bounds(totality, &b.bounds);
    // Eliminating `v' = rhs` (or `r'.f = rhs`) drops evaluation of `rhs`, so
    // `rhs` itself must be proved total under the branch bounds.
    totality.check_expr_total_shape_with_prime(&rhs, true, &b_env)?;
    let rhs_opts = SubstOpts { const_info, initial_domains: &b_domains, verified_except_vars: None };
    let rhs_exp = subst_state_vars_with(&rhs, &BTreeMap::new(), &nb.next_exprs, &rhs_opts)?;
    let rhs_norm = proved_consts.apply(&rhs_exp, const_info, totality, &b_env);
    let mut f_except_vars = BTreeSet::new();
    for r in &deps.scalar_deps {
        if r.is_whole() {
            f_except_vars.insert(r.var);
        }
    }
    f_except_vars.extend(deps.same_key_kmaps.iter().copied());
    f_except_vars.extend(deps.global_kmaps.iter().copied());
    let f_opts = SubstOpts { const_info, initial_domains: &b_domains, verified_except_vars: Some(&f_except_vars) };
    let f_next = subst_state_vars_with(f_expr, &next_map, &BTreeMap::new(), &f_opts)?;
    let f_next_norm = proved_consts.apply(&f_next, const_info, totality, &b_env);
    expr_alpha_eq(&rhs_norm, &f_next_norm).then_some(ScalarStepKind::Recompute)
}

#[allow(clippy::too_many_arguments)]
fn verify_map_step(
    program: &Program,
    v: VarId,
    domain_set: &Expr,
    key_local: LocalId,
    body: &Expr,
    b: &Branch,
    nb: &NextBranchBindings,
    deps: &CandidateDeps,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    proved_consts: &ProvedConstants,
    totality: &TotalityChecker<'_>,
    all_scalar_unchanged: bool,
    all_same_key_unchanged: bool,
    all_global_kmaps_unchanged: bool,
) -> Option<(MapStepKind, Option<Expr>)> {
    let all_deps_unchanged = all_scalar_unchanged && all_same_key_unchanged && all_global_kmaps_unchanged;
    match branch_derived_binding(b, v, true)? {
        HiddenBinding::Unchanged => all_deps_unchanged.then_some((MapStepKind::FrameAll, None)),
        HiddenBinding::Assign { rhs, .. } => {
            if variable(&rhs, false) == Some(v) {
                return all_deps_unchanged.then_some((MapStepKind::FrameAll, None));
            }
            let next_map = build_next_var_map(program, &nb.next_exprs, rhs.span);
            let b_domains = domains_from_bounds(&b.bounds);
            let b_env = env_from_bounds(totality, &b.bounds);
            // Eliminating `v' = rhs` drops evaluation of the entire RHS
            // (including any `EXCEPT` index expression and value), so `rhs`
            // must be proved total before we accept the branch.
            totality.check_expr_total_shape_with_prime(&rhs, true, &b_env)?;
            if let Some((rhs_dom, rhs_k, rhs_body)) = try_extract_keyed_fn(&rhs) {
                if !expr_alpha_eq(&simplify_derived_expr(&rhs_dom, const_info), &simplify_derived_expr(domain_set, const_info)) {
                    return None;
                }
                let mut map_domains = b_domains.clone();
                map_domains.push((rhs_k, Some(rhs_dom.clone())));
                let mut map_env = b_env.clone();
                if let Some(super::super::sym_totality::Shape::Set { elem, .. }) =
                    totality.check_expr_total_shape_with_prime(&rhs_dom, false, &map_env)
                {
                    map_env.bind_local(rhs_k, (*elem).clone(), None);
                }
                let rhs_opts = SubstOpts { const_info, initial_domains: &map_domains, verified_except_vars: None };
                let rhs_exp = subst_state_vars_with(&rhs_body, &BTreeMap::new(), &nb.next_exprs, &rhs_opts)?;
                let rhs_norm = proved_consts.apply(&rhs_exp, const_info, totality, &map_env);
                let body_k = try_subst_local(body, key_local, &Expr::new(ExprKind::Local(rhs_k), rhs_body.span))?;
                let body_opts = SubstOpts { const_info, initial_domains: &map_domains, verified_except_vars: None };
                let body_next = subst_state_vars_with(&body_k, &next_map, &BTreeMap::new(), &body_opts)?;
                let body_norm = proved_consts.apply(&body_next, const_info, totality, &map_env);
                return expr_alpha_eq(&rhs_norm, &body_norm).then_some((MapStepKind::RecomputeAll, None));
            }
            if let ExprKind::Except { base, updates } = &*rhs.kind {
                if variable(base, false) != Some(v) || updates.len() != 1 {
                    return None;
                }
                let ([ExceptKey::Index(iargs)], new_val) = (updates[0].0.as_slice(), &updates[0].1) else {
                    return None;
                };
                let [actor_expr] = iargs.as_slice() else { return None };
                if mentions_phase_var(actor_expr, true) || !all_scalar_unchanged || !all_global_kmaps_unchanged {
                    return None;
                }
                let km_opts = SubstOpts { const_info, initial_domains: &b_domains, verified_except_vars: None };
                let mut kmap_new_vals = BTreeMap::new();
                for &km in &deps.same_key_kmaps {
                    if nb.unchanged_vars.contains(&km) {
                        continue;
                    }
                    let (km_actor, km_new_val) = nb.single_key_except.get(&km)?;
                    if !expr_alpha_eq(km_actor, actor_expr) {
                        return None;
                    }
                    let expanded = subst_state_vars_with(km_new_val, &BTreeMap::new(), &nb.next_exprs, &km_opts)?;
                    kmap_new_vals.insert(km, expanded);
                }
                let point_opts = SubstOpts { const_info, initial_domains: &b_domains, verified_except_vars: Some(&deps.same_key_kmaps) };
                let new_val_exp = subst_state_vars_with(new_val, &BTreeMap::new(), &nb.next_exprs, &point_opts)?;
                let new_val_norm = proved_consts.apply(&new_val_exp, const_info, totality, &b_env);
                // Keep `actor_expr` evaluated in the pre-state while replacing
                // only `km[key_local]` with `km'` at `actor_expr` (all other
                // scalar/global dependencies are already proved unchanged).
                let body_next = subst_keyed_point_update(body, key_local, actor_expr, &kmap_new_vals)?;
                let body_norm = proved_consts.apply(&body_next, const_info, totality, &b_env);
                if expr_alpha_eq(&new_val_norm, &body_norm) {
                    return Some((MapStepKind::PointUpdate, Some(actor_expr.clone())));
                }
            }
            None
        }
    }
}

#[derive(Clone, Debug)]
struct VerifiedCandidate {
    slot: DerivedSlot,
    kind: DerivedKind,
    deps: CandidateDeps,
    scalar_updates: Vec<ScalarStepKind>,
    map_updates: Vec<MapStepKind>,
    branch_actors: Vec<Option<Expr>>,
}

impl VerifiedCandidate {
    fn depends_on_slot(&self, slot: &DerivedSlot) -> bool {
        match slot {
            DerivedSlot::WholeVar(v) => {
                self.deps.scalar_deps.iter().any(|r| r.var == *v)
                    || self.deps.same_key_kmaps.contains(v)
                    || self.deps.global_kmaps.contains(v)
            }
            DerivedSlot::RecordField(v, f) => {
                self.deps.scalar_deps.contains(&ReadCoord::whole(*v)) || self.deps.scalar_deps.contains(&ReadCoord::field(*v, f.clone()))
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_candidate(
    program: &Program,
    cand: &Candidate,
    initial: &[Branch],
    init_bindings: &[BTreeMap<VarId, Expr>],
    steps: &[Branch],
    next_bindings: &[NextBranchBindings],
    schemas: &BTreeMap<VarId, RecordSchema>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    proved_consts: &ProvedConstants,
    totality: &TotalityChecker<'_>,
    spec: CheckSpec<'_>,
) -> Option<VerifiedCandidate> {
    if let DerivedSlot::RecordField(v, _) = &cand.slot {
        let schema = schemas.get(v)?;
        if !record_field_has_no_bare_reads(*v, schema, initial, steps, spec, schemas, opaque_vars, totality) {
            return None;
        }
    }
    let deps = collect_and_check_deps(cand, schemas, opaque_vars, totality)?;
    if !verify_init_branches(cand, initial, init_bindings, schemas, const_info, proved_consts, totality) {
        return None;
    }

    let mut scalar_updates = Vec::with_capacity(steps.len());
    let mut map_updates = Vec::with_capacity(steps.len());
    let mut branch_actors = vec![None; steps.len()];
    for (sb, b) in steps.iter().enumerate() {
        let nb = &next_bindings[sb];
        let all_scalar = deps.scalar_deps.iter().all(|r| match r.path.as_slice() {
            [] => nb.unchanged_vars.contains(&r.var),
            [f] => nb.unchanged_vars.contains(&r.var) || nb.unchanged_fields.contains(&(r.var, f.clone())),
            _ => nb.unchanged_vars.contains(&r.var),
        });
        let all_same = deps.same_key_kmaps.iter().all(|u| nb.unchanged_vars.contains(u));
        let all_glob = deps.global_kmaps.iter().all(|u| nb.unchanged_vars.contains(u));
        match &cand.kind {
            DerivedKind::Scalar(f_expr) => {
                scalar_updates.push(verify_scalar_step(
                    program,
                    cand,
                    f_expr,
                    b,
                    nb,
                    &deps,
                    schemas,
                    const_info,
                    proved_consts,
                    totality,
                    all_scalar && all_same && all_glob,
                )?);
            }
            DerivedKind::KeyedMap { domain_set, key_local, body } => {
                let DerivedSlot::WholeVar(v) = cand.slot else { return None };
                let (upd, actor) = verify_map_step(
                    program,
                    v,
                    domain_set,
                    *key_local,
                    body,
                    b,
                    nb,
                    &deps,
                    const_info,
                    proved_consts,
                    totality,
                    all_scalar,
                    all_same,
                    all_glob,
                )?;
                map_updates.push(upd);
                branch_actors[sb] = actor;
            }
        }
    }
    Some(VerifiedCandidate { slot: cand.slot.clone(), kind: cand.kind.clone(), deps, scalar_updates, map_updates, branch_actors })
}

fn assemble_plan(
    selected: Vec<VerifiedCandidate>,
    schemas: BTreeMap<VarId, RecordSchema>,
    next_bindings: &[NextBranchBindings],
) -> DerivedPlan {
    let step_count = next_bindings.len();
    let mut core_coords: Vec<CoreCoord> = Vec::new();
    let mut kmap_vars: Vec<VarId> = Vec::new();
    for vc in &selected {
        for r in &vc.deps.scalar_deps {
            let coord = match r.path.as_slice() {
                [] => CoreCoord::WholeVar(r.var),
                [f] => CoreCoord::RecordField(r.var, f.clone()),
                _ => CoreCoord::WholeVar(r.var),
            };
            if !core_coords.contains(&coord) {
                core_coords.push(coord);
            }
        }
        for &v in vc.deps.same_key_kmaps.iter().chain(&vc.deps.global_kmaps) {
            if !kmap_vars.contains(&v) {
                kmap_vars.push(v);
            }
        }
    }

    let mut scalar_entries = Vec::new();
    let mut map_entries = Vec::new();
    let mut branch_actors: Vec<Option<Expr>> = vec![None; step_count];
    for vc in &selected {
        for (slot, cand_actor) in branch_actors.iter_mut().zip(&vc.branch_actors) {
            if slot.is_none() {
                *slot = cand_actor.clone();
            }
        }
        let sdeps: Vec<bool> = core_coords
            .iter()
            .map(|cc| match cc {
                CoreCoord::WholeVar(v) => vc.deps.scalar_deps.contains(&ReadCoord::whole(*v)),
                CoreCoord::RecordField(v, f) => vc.deps.scalar_deps.contains(&ReadCoord::field(*v, f.clone())),
            })
            .collect();
        match &vc.kind {
            DerivedKind::Scalar(_) => {
                let kdeps = kmap_vars.iter().map(|v| vc.deps.same_key_kmaps.contains(v) || vc.deps.global_kmaps.contains(v)).collect();
                scalar_entries.push(DerivedSpecEntry {
                    slot: vc.slot.clone(),
                    kind: vc.kind.clone(),
                    core_deps: sdeps,
                    kmap_keyed_deps: kdeps,
                    kmap_global_deps: vec![false; kmap_vars.len()],
                    scalar_updates: vc.scalar_updates.clone(),
                    map_updates: Vec::new(),
                });
            }
            DerivedKind::KeyedMap { .. } => {
                let kkeyed = kmap_vars.iter().map(|v| vc.deps.same_key_kmaps.contains(v)).collect();
                let kglob = kmap_vars.iter().map(|v| vc.deps.global_kmaps.contains(v)).collect();
                map_entries.push(DerivedSpecEntry {
                    slot: vc.slot.clone(),
                    kind: vc.kind.clone(),
                    core_deps: sdeps,
                    kmap_keyed_deps: kkeyed,
                    kmap_global_deps: kglob,
                    scalar_updates: Vec::new(),
                    map_updates: vc.map_updates.clone(),
                });
            }
        }
    }

    let mut branches = Vec::with_capacity(step_count);
    for (sb, nb) in next_bindings.iter().enumerate() {
        let core_writes = core_coords
            .iter()
            .map(|cc| match cc {
                CoreCoord::WholeVar(v) => !nb.unchanged_vars.contains(v),
                CoreCoord::RecordField(v, f) => !nb.unchanged_vars.contains(v) && !nb.unchanged_fields.contains(&(*v, f.clone())),
            })
            .collect();
        let mut kmap_writes_actor = vec![false; kmap_vars.len()];
        let mut kmap_writes_global = vec![false; kmap_vars.len()];
        for (mi, &kv) in kmap_vars.iter().enumerate() {
            if nb.unchanged_vars.contains(&kv) {
                continue;
            }
            if let Some((km_actor, _)) = nb.single_key_except.get(&kv) {
                if branch_actors[sb].as_ref().is_some_and(|ba| expr_alpha_eq(ba, km_actor)) {
                    kmap_writes_actor[mi] = true;
                    continue;
                }
            }
            kmap_writes_global[mi] = true;
        }
        branches.push(DerivedBranchInfo { core_writes, kmap_writes_actor, kmap_writes_global });
    }

    let mut partial_records: BTreeMap<VarId, (BTreeSet<Arc<str>>, BTreeSet<Arc<str>>)> = BTreeMap::new();
    let mut derived_whole_vars: BTreeSet<VarId> = BTreeSet::new();
    for entry in scalar_entries.iter().chain(&map_entries) {
        match &entry.slot {
            DerivedSlot::WholeVar(v) => {
                derived_whole_vars.insert(*v);
            }
            DerivedSlot::RecordField(v, f) => {
                let fields = schemas[v].direct_field_names();
                partial_records.entry(*v).or_insert_with(|| (fields, BTreeSet::new())).1.insert(f.clone());
            }
        }
    }
    let all_derived_records: Vec<VarId> = partial_records.iter().filter(|(_, (s, d))| d.len() == s.len()).map(|(&v, _)| v).collect();
    for v in all_derived_records {
        partial_records.remove(&v);
        derived_whole_vars.insert(v);
    }

    DerivedPlan { schemas, core_coords, kmap_vars, scalar_entries, map_entries, branches, derived_whole_vars, partial_records }
}

#[allow(clippy::too_many_arguments)]
fn refine_with_constants(
    program: &Program,
    candidates: &[Candidate],
    verified: &mut Vec<VerifiedCandidate>,
    initial: &[Branch],
    init_bindings: &[BTreeMap<VarId, Expr>],
    steps: &[Branch],
    next_bindings: &[NextBranchBindings],
    schemas: &BTreeMap<VarId, RecordSchema>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    totality: &TotalityChecker<'_>,
    spec: CheckSpec<'_>,
) {
    let mut proved = ProvedConstants::default();
    for vc in verified.iter() {
        if vc.deps.scalar_deps.is_empty() && vc.deps.same_key_kmaps.is_empty() && vc.deps.global_kmaps.is_empty() {
            match &vc.slot {
                DerivedSlot::WholeVar(v) => {
                    proved.whole.insert(*v, vc.kind.as_expr());
                }
                DerivedSlot::RecordField(v, f) => {
                    proved.fields.push((*v, f.clone(), vc.kind.as_expr()));
                }
            }
        }
    }
    if proved.is_empty() {
        return;
    }
    let mut extra_verified = Vec::new();
    for cand in candidates {
        let already_const = verified.iter().any(|v| {
            v.slot == cand.slot && v.deps.scalar_deps.is_empty() && v.deps.same_key_kmaps.is_empty() && v.deps.global_kmaps.is_empty()
        });
        if already_const {
            continue;
        }
        let empty_env = CheckEnv::default();
        let subst_kind = match &cand.kind {
            DerivedKind::Scalar(e) => DerivedKind::Scalar(proved.apply(e, const_info, totality, &empty_env)),
            DerivedKind::KeyedMap { domain_set, key_local, body } => {
                let mut map_env = CheckEnv::default();
                if let Some(super::super::sym_totality::Shape::Set { elem, .. }) =
                    totality.check_expr_total_shape_with_prime(domain_set, false, &map_env)
                {
                    map_env.bind_local(*key_local, (*elem).clone(), None);
                }
                DerivedKind::KeyedMap {
                    domain_set: domain_set.clone(),
                    key_local: *key_local,
                    body: proved.apply(body, const_info, totality, &map_env),
                }
            }
        };
        let new_cand = Candidate { slot: cand.slot.clone(), kind: subst_kind };
        if let Some(vc) = verify_candidate(
            program,
            &new_cand,
            initial,
            init_bindings,
            steps,
            next_bindings,
            schemas,
            opaque_vars,
            const_info,
            &proved,
            totality,
            spec,
        ) {
            extra_verified.push(vc);
        }
    }
    for vc in extra_verified {
        if let Some(pos) = verified.iter().position(|existing| existing.slot == vc.slot) {
            verified[pos] = vc;
        } else {
            verified.push(vc);
        }
    }
}

fn replace_alpha_subexpr(e: &Expr, target: &Expr, replacement: &Expr) -> Expr {
    if expr_alpha_eq(e, target) {
        return replacement.clone();
    }
    let kind = match &*e.kind {
        ExprKind::Builtin { op, args } => {
            ExprKind::Builtin { op: *op, args: args.iter().map(|a| replace_alpha_subexpr(a, target, replacement)).collect() }
        }
        ExprKind::Apply { op, args } => {
            ExprKind::Apply { op: *op, args: args.iter().map(|a| replace_alpha_subexpr(a, target, replacement)).collect() }
        }
        ExprKind::FnApp { func, args } => ExprKind::FnApp {
            func: replace_alpha_subexpr(func, target, replacement),
            args: args.iter().map(|a| replace_alpha_subexpr(a, target, replacement)).collect(),
        },
        ExprKind::Field { record, field } => {
            ExprKind::Field { record: replace_alpha_subexpr(record, target, replacement), field: field.clone() }
        }
        ExprKind::And(es) => ExprKind::And(es.iter().map(|x| replace_alpha_subexpr(x, target, replacement)).collect()),
        ExprKind::Or(es) => ExprKind::Or(es.iter().map(|x| replace_alpha_subexpr(x, target, replacement)).collect()),
        ExprKind::SetEnum(es) => ExprKind::SetEnum(es.iter().map(|x| replace_alpha_subexpr(x, target, replacement)).collect()),
        ExprKind::Tuple(es) => ExprKind::Tuple(es.iter().map(|x| replace_alpha_subexpr(x, target, replacement)).collect()),
        ExprKind::If { cond, then, els } => ExprKind::If {
            cond: replace_alpha_subexpr(cond, target, replacement),
            then: replace_alpha_subexpr(then, target, replacement),
            els: replace_alpha_subexpr(els, target, replacement),
        },
        _ => return e.clone(),
    };
    Expr::new(kind, e.span)
}

fn free_locals_subset(e: &Expr, allowed: LocalId) -> bool {
    let mut free = BTreeSet::new();
    super::super::collect_free_locals(e, &mut free);
    free.into_iter().all(|l| l == allowed)
}

fn mine_next_keyed_candidates(
    steps: &[Branch],
    next_bindings: &[NextBranchBindings],
    schemas: &BTreeMap<VarId, RecordSchema>,
    excluded_vars: &BTreeSet<VarId>,
    out: &mut Vec<Candidate>,
) {
    for (b, nb) in steps.iter().zip(next_bindings) {
        for (&v, (actor, rhs)) in &nb.single_key_except {
            if excluded_vars.contains(&v) || schemas.contains_key(&v) || mentions_phase_var(rhs, true) {
                continue;
            }
            let ExprKind::Local(key_local) = &*actor.kind else { continue };
            let Some(domain_set) = b.bounds.iter().find_map(|bd| match &bd.vars {
                BoundVars::Many(ids) if ids.contains(key_local) => Some(bd.set.clone()),
                _ => None,
            }) else {
                continue;
            };
            if mentions_var(&domain_set, v) || mentions_phase_var(&domain_set, false) || mentions_phase_var(&domain_set, true) {
                continue;
            }
            let mut gen_rhs = rhs.clone();
            for (&u, (u_actor, u_new)) in &nb.single_key_except {
                if u != v && expr_alpha_eq(u_actor, actor) {
                    let u_read =
                        Expr::new(ExprKind::FnApp { func: Expr::new(ExprKind::Var(u), u_new.span), args: vec![actor.clone()] }, u_new.span);
                    gen_rhs = replace_alpha_subexpr(&gen_rhs, u_new, &u_read);
                }
            }
            if !mentions_var(&gen_rhs, v) && !mentions_phase_var(&gen_rhs, true) && free_locals_subset(&gen_rhs, *key_local) {
                push_unique_candidate(
                    out,
                    Candidate {
                        slot: DerivedSlot::WholeVar(v),
                        kind: DerivedKind::KeyedMap { domain_set, key_local: *key_local, body: gen_rhs },
                    },
                );
            }
        }
    }
}

/// Analyze normalized `Init`, `Next`, and `CheckSpec` to synthesize a certified
/// [`DerivedPlan`] of inductively determined derived variables and fixed-schema
/// record fields.
#[allow(clippy::too_many_arguments)]
pub(in crate::optimize::phase) fn analyze_derived(
    program: &Program,
    initial: &[Branch],
    steps: &[Branch],
    spec: CheckSpec<'_>,
    const_info: &BTreeMap<ConstId, ConstInfo<'_>>,
    opaque_vars: &HashMap<DefId, Option<BTreeSet<VarId>>>,
    totality: &TotalityChecker<'_>,
    avoid_str_keys: &BTreeSet<Arc<str>>,
    excluded_vars: &BTreeSet<VarId>,
) -> Option<DerivedPlan> {
    if initial.is_empty() || steps.is_empty() {
        return None;
    }
    let mut schemas = discover_fixed_record_schemas_with_depth(program, initial, steps, 1);
    schemas.retain(|v, _| !excluded_vars.contains(v));
    if !avoid_str_keys.is_empty() {
        schemas.retain(|_, s| !s.mentions_any_field_name(&|f| avoid_str_keys.contains(f)));
    }
    let init_bindings: Vec<BTreeMap<VarId, Expr>> = initial.iter().map(|b| extract_init_bindings(program, b, &schemas)).collect();
    let next_bindings: Vec<NextBranchBindings> = steps.iter().map(|b| extract_next_bindings(program, b, &schemas)).collect();
    let mut candidates = mine_candidates(program, initial, spec, &schemas, avoid_str_keys, excluded_vars);
    mine_next_keyed_candidates(steps, &next_bindings, &schemas, excluded_vars, &mut candidates);
    // Leave completely unobserved/dead coordinates to `Erasure` (which proves
    // elimination with a simpler non-subtype `ErasureCertificate` and composes
    // with `ErasedEquiv`, `ErasedTemporal`, and uncertified declared symmetry).
    let all_obs: Vec<Expr> = spec.all_exprs().cloned().collect();
    if let Some(graph) = FieldLivenessGraph::build(program, initial, steps, &all_obs, schemas.clone(), opaque_vars) {
        let (dead_whole, dead_partial) = graph.dead_plan(&BTreeSet::new());
        candidates.retain(|c| match &c.slot {
            DerivedSlot::WholeVar(v) => !dead_whole.contains(v),
            DerivedSlot::RecordField(v, f) => {
                !dead_whole.contains(v) && !dead_partial.get(v).is_some_and(|p| p.subtree_has_dead(std::slice::from_ref(f)))
            }
        });
    }
    if candidates.is_empty() {
        return None;
    }

    let no_consts = ProvedConstants::default();
    let mut verified: Vec<VerifiedCandidate> = Vec::new();
    for cand in &candidates {
        if verified.iter().any(|v| v.slot == cand.slot) {
            continue;
        }
        if let Some(vc) = verify_candidate(
            program,
            cand,
            initial,
            &init_bindings,
            steps,
            &next_bindings,
            &schemas,
            opaque_vars,
            const_info,
            &no_consts,
            totality,
            spec,
        ) {
            verified.push(vc);
        }
    }
    if verified.is_empty() {
        return None;
    }
    refine_with_constants(
        program,
        &candidates,
        &mut verified,
        initial,
        &init_bindings,
        steps,
        &next_bindings,
        &schemas,
        opaque_vars,
        const_info,
        totality,
        spec,
    );

    let mut selected: Vec<VerifiedCandidate> = Vec::new();
    for cand in verified {
        if selected.len() >= MAX_DERIVED_SLOTS {
            break;
        }
        if selected.iter().any(|s| s.depends_on_slot(&cand.slot) || cand.depends_on_slot(&s.slot)) {
            continue;
        }
        let conflict_actor = (0..steps.len()).any(|sb| {
            let Some(ca) = &cand.branch_actors[sb] else { return false };
            selected.iter().any(|s| s.branch_actors[sb].as_ref().is_some_and(|sa| !expr_alpha_eq(sa, ca)))
        });
        if conflict_actor {
            continue;
        }
        selected.push(cand);
    }
    if selected.is_empty() {
        return None;
    }
    Some(assemble_plan(selected, schemas, &next_bindings))
}

/// Whether a [`DerivedPlan`] eliminates at least one record field or
/// state-dependent compound/heap-allocated whole variable (function/map, set,
/// sequence, record, or unknown `Top`), justifying standalone installation
/// without a downstream state-merging reduction. Unchanged zero-dependency
/// constant whole variables are already interned once across all states, so
/// omitting them standalone adds `VIEW` overhead without saving heap
/// allocations; they still feed downstream `Erasure` / `PhaseField` stages
/// when they unlock additional reductions.
pub(in crate::optimize::phase) fn plan_eliminates_compound_slot(plan: &DerivedPlan, domains: Option<&Domains>) -> bool {
    if !plan.partial_records.is_empty() || plan.map_entries.iter().any(DerivedSpecEntry::is_state_dependent) {
        return true;
    }
    for entry in &plan.scalar_entries {
        if matches!(entry.slot, DerivedSlot::RecordField(_, _)) {
            return true;
        }
        if !entry.is_state_dependent() {
            continue;
        }
        if let DerivedSlot::WholeVar(v) = entry.slot {
            if let Some(doms) = domains {
                if matches!(
                    doms.vars.get(v.idx()),
                    Some(
                        Domain::Function(_, _)
                            | Domain::Set(_)
                            | Domain::Seq(_)
                            | Domain::Record(_)
                            | Domain::Records(_)
                            | Domain::Mapping(_)
                            | Domain::Top
                    )
                ) {
                    return true;
                }
            } else {
                let expr = match &entry.kind {
                    DerivedKind::Scalar(e) => e,
                    DerivedKind::KeyedMap { body, .. } => body,
                };
                if matches!(
                    &*expr.kind,
                    ExprKind::FnConstruct { .. }
                        | ExprKind::Record(_)
                        | ExprKind::SetEnum(_)
                        | ExprKind::SetMap { .. }
                        | ExprKind::SetFilter { .. }
                        | ExprKind::Tuple(_)
                ) {
                    return true;
                }
            }
        }
    }
    false
}

//! Candidate discovery, inductive subset (`R ⊆ B`) & pool-monotonicity
//! checking, `Init`/`Next`/fairness branch classification, and `(T, U)`
//! tag-vs-identity partitioning for `MessageCountCertificate`.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use tlx_front::cfg::Config;

use crate::{builtins::Builtin as B, hir::*, Program};

use super::super::{
    branches, branches_with_if, collect_unchanged_excluding,
    domain::{Atom, Domain, Domains},
    expr_alpha_eq, mentions_local, mentions_var, scan_unique_branch_binding,
    spec::OwnedTemporalSpec,
    try_subst_local, unwrap_tlc_eval, Branch, ReversedEqPolicy, UniqueBranchBinding,
};
use super::observe::{
    decompose_fair_subscript, discharge_state_preds, is_empty_set_expr, is_pure_non_modal_builtin, match_plain_buf_ref,
    verify_tag_only_reads, ObsCtx,
};
use super::{
    domain_atoms_to_runtime_expr, AnalyzedFairness, BufShape, ElemShape, FieldKey, InitBranchPlan, InitBufKind, MessageCountPlan,
    NormalizedInput, PoolSpec, StepBranchPlan, StepBufKind, MAX_ELEM_FIELDS, MAX_TAG_DOMAIN_SIZE, MAX_TAG_FIELDS,
};

/// Discover and verify the best Konnov–Widder message-counting projection plan
/// across all candidate `(R, B)` variable pairs.
pub(super) fn analyze_message_count(
    program: &Program,
    cfg: &Config,
    input: &NormalizedInput<'_>,
    temporal: Option<&OwnedTemporalSpec>,
) -> Option<MessageCountPlan> {
    let mut best: Option<MessageCountPlan> = None;
    for r_idx in 0..program.vars.len() {
        let r_var = VarId(r_idx as u32);
        let Some(buf_shape) = detect_buf_shape(&input.domains.vars[r_idx]) else { continue };
        let pool_cands = discover_pool_candidates(program, r_var, &buf_shape, input);
        for pool in pool_cands {
            let Some(elem) = infer_pool_elem_shape(&pool, input) else { continue };
            let Some(plan) = verify_candidate(program, cfg, r_var, buf_shape.clone(), pool, elem, input, temporal) else {
                continue;
            };
            let better = best.as_ref().is_none_or(|old| plan.hidden_domain_cardinality() > old.hidden_domain_cardinality());
            if better {
                best = Some(plan);
            }
        }
    }
    best
}

fn detect_buf_shape(dom: &Domain) -> Option<BufShape> {
    match dom {
        Domain::Function(idx_atoms, range) if !idx_atoms.is_empty() && matches!(&**range, Domain::Set(_)) => {
            Some(BufShape::Indexed { idx_atoms: idx_atoms.clone(), idx_expr: None })
        }
        Domain::Set(_) => Some(BufShape::Scalar),
        _ => None,
    }
}

fn discover_pool_candidates(program: &Program, r_var: VarId, buf_shape: &BufShape, input: &NormalizedInput<'_>) -> Vec<PoolSpec> {
    let mut out = Vec::new();
    let mut seen_vars = BTreeSet::new();
    // 1. State variables of set domain (most common: `bcastMsg`, `sent`, `msgs`).
    for b_idx in 0..program.vars.len() {
        let b_var = VarId(b_idx as u32);
        if b_var == r_var {
            continue;
        }
        if matches!(&input.domains.vars[b_idx], Domain::Set(_)) && seen_vars.insert(b_var) {
            out.push(PoolSpec::Var(b_var));
        }
    }
    // 2. Closed, pure, state- and modal-independent constant set pools
    //    appearing directly in `Next` existential bounds for `r_var`
    //    (e.g., `m \in AllMsgs \ R[i]`).
    let is_indexed = matches!(buf_shape, BufShape::Indexed { .. });
    for b in &input.step_branches {
        for bnd in &b.bounds {
            let base = unwrap_bound_pool_base(&bnd.set, r_var, is_indexed);
            if is_closed_pure_const_pool(&base) {
                let already = out.iter().any(|p| p.matches_expr(&base));
                if !already {
                    out.push(PoolSpec::ConstExpr(base));
                }
            }
        }
    }
    out
}

/// Fail-closed check that `e` is a closed, pure, state-independent constant
/// pool expression (no `Var`, `InstVar`, `Enabled`, `Prime`, `Unchanged`,
/// `Lambda`, `Choose`, `@`, temporal/volatile builtins, unexpanded `Apply`,
/// or free `Local`s), using the shared `phase::const_eval::is_closed_pure_expr`
/// traversal.
fn is_closed_pure_const_pool(e: &Expr) -> bool {
    const POLICY: super::super::const_eval::ClosedExprPolicy = super::super::const_eval::ClosedExprPolicy {
        max_depth: Some(64),
        unwrap_tlc_eval: true,
        allow_lambda: false,
        allow_choose: false,
        allow_except_at: false,
    };
    super::super::const_eval::is_closed_pure_expr(e, POLICY, is_pure_non_modal_builtin)
}

fn unwrap_bound_pool_base(e: &Expr, r_var: VarId, is_indexed: bool) -> Expr {
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => unwrap_bound_pool_base(&args[0], r_var, is_indexed),
        ExprKind::SetFilter { bound, .. } => unwrap_bound_pool_base(&bound.set, r_var, is_indexed),
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
            if match_plain_buf_ref(&args[1], r_var, is_indexed).is_some() {
                unwrap_tlc_eval(&args[0]).clone()
            } else {
                e.clone()
            }
        }
        _ => e.clone(),
    }
}

/// Infer fixed-schema record or fixed-arity tuple `ElemShape` for pool `B`
/// across ALL `Init` and `Next` definitions (sound over-approximation).
fn infer_pool_elem_shape(pool: &PoolSpec, input: &NormalizedInput<'_>) -> Option<ElemShape> {
    match pool {
        PoolSpec::Var(b_var) => match &input.domains.vars[b_var.idx()] {
            Domain::Set(inner) => match &**inner {
                Domain::Record(fields) => record_fields_to_elem(fields),
                Domain::Seq(_) => infer_tuple_elem_shape_for_var(*b_var, input),
                _ => None,
            },
            _ => None,
        },
        PoolSpec::ConstExpr(e) => {
            let d = input.domains.eval(e, &HashMap::new(), 0);
            match d {
                Domain::Set(inner) => match &*inner {
                    Domain::Record(fields) => record_fields_to_elem(fields),
                    Domain::Seq(_) => infer_tuple_elem_from_set_expr(e, &HashMap::new(), &input.domains),
                    _ => None,
                },
                _ => None,
            }
        }
    }
}

fn record_fields_to_elem(fields: &BTreeMap<std::sync::Arc<str>, Domain>) -> Option<ElemShape> {
    if fields.len() < 2 || fields.len() > MAX_ELEM_FIELDS {
        return None;
    }
    let mut out = BTreeMap::new();
    for (name, dom) in fields {
        let Domain::Atoms(atoms) = dom else { return None };
        if atoms.is_empty() {
            return None;
        }
        out.insert(FieldKey::Record(name.clone()), atoms.clone());
    }
    Some(ElemShape { is_tuple: false, fields: out })
}

fn infer_tuple_elem_shape_for_var(b_var: VarId, input: &NormalizedInput<'_>) -> Option<ElemShape> {
    let mut arity: Option<usize> = None;
    let mut slots: Vec<Domain> = Vec::new();
    let mut merge = |new_doms: Vec<Domain>| -> Option<()> {
        if new_doms.len() < 2 || new_doms.len() > MAX_ELEM_FIELDS {
            return None;
        }
        if let Some(a) = arity {
            if a != new_doms.len() {
                return None;
            }
            for (s, d) in slots.iter_mut().zip(new_doms) {
                *s = s.join(&d);
            }
        } else {
            arity = Some(new_doms.len());
            slots = new_doms;
        }
        Some(())
    };

    for b in &input.init_branches {
        let locals = bind_branch_locals(b, &input.domains);
        match scan_unique_branch_binding(b, b_var, false, ReversedEqPolicy::AcceptNonVarLhs)? {
            UniqueBranchBinding::Assign { rhs, .. } => {
                collect_tuple_set_writes(&rhs, b_var, &locals, &input.domains, &mut merge)?;
            }
            UniqueBranchBinding::Unchanged { .. } => return None,
        }
    }
    for b in &input.step_branches {
        let locals = bind_branch_locals(b, &input.domains);
        match scan_unique_branch_binding(b, b_var, true, ReversedEqPolicy::AcceptNonVarLhs)? {
            UniqueBranchBinding::Unchanged { ordinary: true } => {}
            UniqueBranchBinding::Unchanged { ordinary: false } => return None,
            UniqueBranchBinding::Assign { rhs, .. } => {
                collect_tuple_set_writes(&rhs, b_var, &locals, &input.domains, &mut merge)?;
            }
        }
    }
    let _ = arity?;
    tuple_slots_to_elem(&slots)
}

fn infer_tuple_elem_from_set_expr(e: &Expr, locals: &HashMap<LocalId, Domain>, domains: &Domains) -> Option<ElemShape> {
    let mut slots: Option<Vec<Domain>> = None;
    let mut merge = |new_doms: Vec<Domain>| -> Option<()> {
        if new_doms.len() < 2 || new_doms.len() > MAX_ELEM_FIELDS {
            return None;
        }
        if let Some(ref mut cur) = slots {
            if cur.len() != new_doms.len() {
                return None;
            }
            for (s, d) in cur.iter_mut().zip(new_doms) {
                *s = s.join(&d);
            }
        } else {
            slots = Some(new_doms);
        }
        Some(())
    };
    collect_tuple_set_writes_rec(e, None, locals, domains, &mut merge, 0)?;
    tuple_slots_to_elem(&slots?)
}

fn tuple_slots_to_elem(slots: &[Domain]) -> Option<ElemShape> {
    let mut fields = BTreeMap::new();
    for (idx, dom) in slots.iter().enumerate() {
        let Domain::Atoms(atoms) = dom else { return None };
        if atoms.is_empty() {
            return None;
        }
        fields.insert(FieldKey::TupleIdx(idx + 1), atoms.clone());
    }
    Some(ElemShape { is_tuple: true, fields })
}

fn bind_branch_locals(branch: &Branch, domains: &Domains) -> HashMap<LocalId, Domain> {
    let mut locals = HashMap::new();
    for bnd in &branch.bounds {
        domains.bind_bound(bnd, &mut locals, 0);
    }
    locals
}

fn collect_tuple_set_writes(
    e: &Expr,
    b_var: VarId,
    locals: &HashMap<LocalId, Domain>,
    domains: &Domains,
    merge: &mut impl FnMut(Vec<Domain>) -> Option<()>,
) -> Option<()> {
    collect_tuple_set_writes_rec(e, Some(b_var), locals, domains, merge, 0)
}

fn collect_tuple_set_writes_rec(
    e: &Expr,
    self_var: Option<VarId>,
    locals: &HashMap<LocalId, Domain>,
    domains: &Domains,
    merge: &mut impl FnMut(Vec<Domain>) -> Option<()>,
    depth: usize,
) -> Option<()> {
    if depth >= 32 {
        return None;
    }
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::Var(v) if self_var == Some(*v) => Some(()),
        ExprKind::SetEnum(es) => {
            for item in es {
                let ExprKind::Tuple(ts) = &*unwrap_tlc_eval(item).kind else { return None };
                let doms = ts.iter().map(|t| domains.eval(t, locals, 0)).collect();
                merge(doms)?;
            }
            Some(())
        }
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            collect_tuple_set_writes_rec(&args[0], self_var, locals, domains, merge, depth + 1)?;
            collect_tuple_set_writes_rec(&args[1], self_var, locals, domains, merge, depth + 1)
        }
        ExprKind::Builtin { op: B::Times, args } if args.len() >= 2 => {
            // Preserve the direct HIR product arity so nested products like
            // `(A \X B) \X C` keep their non-atomic left slot and fail closed
            // in `tuple_slots_to_elem`, while flat `A \X B \X C` keeps 3 slots.
            let mut doms = Vec::with_capacity(args.len());
            for part in args {
                match domains.eval(part, locals, 0) {
                    Domain::Set(inner) => doms.push(*inner),
                    _ => return None,
                }
            }
            merge(doms)
        }
        ExprKind::SetFilter { bound, .. } => collect_tuple_set_writes_rec(&bound.set, self_var, locals, domains, merge, depth + 1),
        ExprKind::SetMap { expr, bounds } => {
            let ExprKind::Tuple(ts) = &*unwrap_tlc_eval(expr).kind else { return None };
            let mut scope = locals.clone();
            for b in bounds {
                domains.bind_bound(b, &mut scope, 0);
            }
            let doms = ts.iter().map(|t| domains.eval(t, &scope, 0)).collect();
            merge(doms)
        }
        ExprKind::If { then, els, .. } => {
            collect_tuple_set_writes_rec(then, self_var, locals, domains, merge, depth + 1)?;
            collect_tuple_set_writes_rec(els, self_var, locals, domains, merge, depth + 1)
        }
        _ => None,
    }
}

/// Check whether `pool` is guaranteed monotone (`B ⊆ B'`) on `branch`.
fn is_pool_monotone_on_branch(pool: &PoolSpec, branch: &Branch, domains: &Domains) -> bool {
    let PoolSpec::Var(b_var) = pool else { return true };
    let Some(bind) = scan_unique_branch_binding(branch, *b_var, true, ReversedEqPolicy::AcceptNonVarLhs) else {
        return false;
    };
    match bind {
        UniqueBranchBinding::Unchanged { ordinary } => ordinary,
        UniqueBranchBinding::Assign { rhs, .. } => {
            let locals = bind_branch_locals(branch, domains);
            is_monotone_set_rhs(&rhs, *b_var, &locals, domains, 0)
        }
    }
}

fn is_monotone_set_rhs(e: &Expr, b_var: VarId, locals: &HashMap<LocalId, Domain>, domains: &Domains, depth: usize) -> bool {
    if depth >= 32 {
        return false;
    }
    let e = unwrap_tlc_eval(e);
    match &*e.kind {
        ExprKind::Var(v) => *v == b_var,
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            let left_ok = is_monotone_set_rhs(&args[0], b_var, locals, domains, depth + 1)
                && matches!(domains.eval(&args[1], locals, 0), Domain::Set(_));
            let right_ok = is_monotone_set_rhs(&args[1], b_var, locals, domains, depth + 1)
                && matches!(domains.eval(&args[0], locals, 0), Domain::Set(_));
            left_ok || right_ok
        }
        ExprKind::If { then, els, .. } => {
            is_monotone_set_rhs(then, b_var, locals, domains, depth + 1) && is_monotone_set_rhs(els, b_var, locals, domains, depth + 1)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_candidate(
    program: &Program,
    cfg: &Config,
    buf_var: VarId,
    mut buf_shape: BufShape,
    pool: PoolSpec,
    elem: ElemShape,
    input: &NormalizedInput<'_>,
    temporal: Option<&OwnedTemporalSpec>,
) -> Option<MessageCountPlan> {
    let is_indexed = matches!(buf_shape, BufShape::Indexed { .. });
    let mut observed = BTreeSet::new();

    // 1. Classify and verify every `Init` branch.
    let mut init_branches = Vec::with_capacity(input.init_branches.len());
    for b in &input.init_branches {
        let plan = classify_init_branch(b, buf_var, &mut buf_shape, &pool, &elem, &input.domains, &mut observed)?;
        init_branches.push(plan);
    }

    // 2. Classify and verify every `Next` branch.
    let mut step_branches = Vec::with_capacity(input.step_branches.len());
    let mut has_insert = false;
    for b in &input.step_branches {
        let pool_mono = is_pool_monotone_on_branch(&pool, b, &input.domains);
        let plan = classify_step_branch(b, buf_var, &buf_shape, &pool, &elem, pool_mono, &input.domains, &mut observed)?;
        if !step_kind_preserves_invariant(plan.kind, plan.pool_monotone) {
            return None;
        }
        if matches!(plan.kind, StepBufKind::InsertFresh | StepBufKind::InsertAny | StepBufKind::InsertSubset { .. }) {
            has_insert = true;
        }
        step_branches.push(plan);
    }
    if !has_insert {
        return None;
    }

    // 3. Discharge inductive invariants (`R ⊆ B`, `R ∈ [Idx -> SUBSET Elem]`, etc.)
    //    and verify all remaining safety observations & constraints.
    let spec = input.owned_spec.as_spec();
    let (discharged_safe, residual_invariants) = discharge_state_preds(spec.invariants, buf_var, &buf_shape, &pool, &elem, &input.domains);
    let (discharged_init_safe, residual_init_props) =
        discharge_state_preds(spec.init_props, buf_var, &buf_shape, &pool, &elem, &input.domains);
    let (discharged_constraint, residual_constraints) =
        discharge_state_preds(spec.constraints, buf_var, &buf_shape, &pool, &elem, &input.domains);

    let obs_ctx = ObsCtx::new(buf_var, is_indexed, &elem);
    for e in residual_invariants
        .iter()
        .chain(&residual_init_props)
        .chain(&residual_constraints)
        .chain(spec.action_constraints)
        .chain(spec.action_props)
    {
        if !verify_tag_only_reads(e, &obs_ctx, &mut observed, 0) {
            return None;
        }
    }

    // 4. Verify temporal state/action atoms and `WF`/`SF` fairness obligations.
    let mut state_atoms = Vec::new();
    let mut action_atoms = Vec::new();
    let mut fairness = Vec::new();
    let is_temporal = temporal.is_some();
    if let Some(ts) = temporal {
        for sa in &ts.state_atoms {
            if !verify_tag_only_reads(sa, &obs_ctx, &mut observed, 0) {
                return None;
            }
            state_atoms.push(sa.clone());
        }
        for aa in &ts.action_atoms {
            if !verify_action_atom_or_fair_step(aa, buf_var, &buf_shape, &pool, &elem, input, &mut observed) {
                return None;
            }
            action_atoms.push(aa.clone());
        }
        for f in &ts.fairness {
            let analyzed = verify_fairness_obligation(f, buf_var, &buf_shape, &pool, &elem, input, &mut observed)?;
            fairness.push(analyzed);
        }
    }

    // 5. Partition `Elem` fields into observed tag fields `T` and unobserved
    //    identity fields `U`, enforcing `U ≠ ∅` and `|D_U| ≥ 2` and bounded `|D_T|`.
    let tag_fields: Vec<FieldKey> = observed.into_iter().collect();
    let hidden_fields: Vec<FieldKey> = elem.fields.keys().filter(|k| !tag_fields.contains(k)).cloned().collect();
    if hidden_fields.is_empty() || tag_fields.len() > MAX_TAG_FIELDS {
        return None;
    }
    let tag_card = tag_fields.iter().fold(1usize, |acc, k| acc.saturating_mul(elem.fields[k].len()));
    let hidden_card = hidden_fields.iter().fold(1usize, |acc, k| acc.saturating_mul(elem.fields[k].len()));
    if tag_card == 0 || tag_card > MAX_TAG_DOMAIN_SIZE || hidden_card < 2 {
        return None;
    }

    // 6. Construct runtime-evaluable domain expressions for each tag field.
    let span = program.vars[buf_var.idx()].span;
    let tag_dom_exprs: Vec<Expr> =
        tag_fields.iter().map(|k| domain_atoms_to_runtime_expr(program, cfg, &elem.fields[k], span)).collect::<Option<_>>()?;

    Some(MessageCountPlan {
        buf_var,
        buf_shape,
        pool,
        elem,
        tag_fields,
        hidden_fields,
        tag_dom_exprs,
        init_branches,
        step_branches,
        discharged_safe,
        discharged_init_safe,
        discharged_constraint,
        residual_invariants,
        residual_init_props,
        residual_constraints,
        action_constraints: spec.action_constraints.to_vec(),
        action_props: spec.action_props.to_vec(),
        state_atoms,
        action_atoms,
        fairness,
        is_temporal,
    })
}

fn step_kind_preserves_invariant(kind: StepBufKind, pool_monotone: bool) -> bool {
    match kind {
        StepBufKind::ResetAll => true,
        StepBufKind::Frame
        | StepBufKind::InsertFresh
        | StepBufKind::InsertAny
        | StepBufKind::InsertSubset { .. }
        | StepBufKind::ResetIdx => pool_monotone,
    }
}

fn classify_init_branch(
    branch: &Branch,
    buf_var: VarId,
    buf_shape: &mut BufShape,
    pool: &PoolSpec,
    elem: &ElemShape,
    domains: &Domains,
    observed: &mut BTreeSet<FieldKey>,
) -> Option<InitBranchPlan> {
    let mut matched: Option<(usize, InitBufKind)> = None;
    for (ti, term) in branch.terms.iter().enumerate() {
        let t = unwrap_tlc_eval(term);
        let candidate = match &*t.kind {
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                let rhs = if matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == buf_var) {
                    Some(&args[1])
                } else if matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::Var(v) if *v == buf_var) {
                    Some(&args[0])
                } else {
                    None
                };
                rhs.and_then(|r| classify_init_rhs_eq(r, buf_shape, pool, domains))
            }
            ExprKind::Builtin { op: B::In, args } if args.len() == 2 => {
                if matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == buf_var) {
                    classify_init_rhs_in(&args[1], buf_shape, pool, domains)
                } else {
                    None
                }
            }
            ExprKind::Builtin { op: B::SubsetEq, args } if args.len() == 2 => {
                if matches!(buf_shape, BufShape::Scalar)
                    && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == buf_var)
                    && pool.matches_expr(&args[1])
                {
                    Some(InitBufKind::SubsetPool)
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(kind) = candidate {
            if matched.is_some() {
                return None;
            }
            matched = Some((ti, kind));
        }
    }
    let (consumed_idx, kind) = matched?;
    let residual_terms: Vec<Expr> = branch.terms.iter().enumerate().filter(|&(i, _)| i != consumed_idx).map(|(_, t)| t.clone()).collect();
    let ctx = ObsCtx::new(buf_var, matches!(buf_shape, BufShape::Indexed { .. }), elem);
    for bnd in &branch.bounds {
        if !verify_tag_only_reads(&bnd.set, &ctx, observed, 0) {
            return None;
        }
    }
    for term in &residual_terms {
        if !verify_tag_only_reads(term, &ctx, observed, 0) {
            return None;
        }
    }
    Some(InitBranchPlan { kind, residual_terms, bounds: branch.bounds.clone() })
}

fn classify_init_rhs_eq(rhs: &Expr, buf_shape: &mut BufShape, pool: &PoolSpec, domains: &Domains) -> Option<InitBufKind> {
    let rhs = unwrap_tlc_eval(rhs);
    match buf_shape {
        BufShape::Scalar => {
            if is_empty_set_expr(rhs) {
                Some(InitBufKind::Empty)
            } else if pool.matches_expr(rhs) {
                Some(InitBufKind::EqPool)
            } else {
                None
            }
        }
        BufShape::Indexed { idx_atoms, idx_expr } => {
            let ExprKind::FnConstruct { bounds, body } = &*rhs.kind else { return None };
            let [bnd] = bounds.as_slice() else { return None };
            if !matches!(&bnd.vars, BoundVars::Many(ids) if ids.len() == 1) {
                return None;
            }
            let dom_atoms = domains.exact_set(&bnd.set)?;
            if &dom_atoms != idx_atoms {
                return None;
            }
            if idx_expr.is_none() {
                *idx_expr = Some(bnd.set.clone());
            }
            if is_empty_set_expr(body) {
                Some(InitBufKind::Empty)
            } else if pool.matches_expr(body) {
                Some(InitBufKind::EqPool)
            } else {
                None
            }
        }
    }
}

fn classify_init_rhs_in(rhs: &Expr, buf_shape: &mut BufShape, pool: &PoolSpec, domains: &Domains) -> Option<InitBufKind> {
    let rhs = unwrap_tlc_eval(rhs);
    match buf_shape {
        BufShape::Scalar => match &*rhs.kind {
            ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 && pool.matches_expr(&args[0]) => Some(InitBufKind::SubsetPool),
            _ => None,
        },
        BufShape::Indexed { idx_atoms, idx_expr } => {
            let ExprKind::FnSet { domain, range } = &*rhs.kind else { return None };
            let dom_atoms = domains.exact_set(domain)?;
            if &dom_atoms != idx_atoms {
                return None;
            }
            if idx_expr.is_none() {
                *idx_expr = Some(domain.clone());
            }
            match &*unwrap_tlc_eval(range).kind {
                ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 && pool.matches_expr(&args[0]) => {
                    Some(InitBufKind::SubsetPool)
                }
                _ => None,
            }
        }
    }
}

/// Extract a point update on `buf_var` from `rhs` (`[R EXCEPT ![i] = body]` or
/// `[j \in DOMAIN R |-> IF j = i THEN body ELSE R[j]]`), returning `(idx_expr, body)`.
fn extract_indexed_point_update(rhs: &Expr, buf_var: VarId, idx_atoms: &BTreeSet<Atom>, domains: &Domains) -> Option<(Expr, Expr)> {
    let rhs = unwrap_tlc_eval(rhs);
    match &*rhs.kind {
        ExprKind::Except { base, updates } if updates.len() == 1 => {
            if !matches!(&*unwrap_tlc_eval(base).kind, ExprKind::Var(v) if *v == buf_var) {
                return None;
            }
            let (path, val) = &updates[0];
            let [ExceptKey::Index(ks)] = path.as_slice() else { return None };
            let [idx_e] = ks.as_slice() else { return None };
            Some((idx_e.clone(), val.clone()))
        }
        ExprKind::FnConstruct { bounds, body } if bounds.len() == 1 => {
            let BoundVars::Many(ids) = &bounds[0].vars else { return None };
            let [j_id] = ids.as_slice() else { return None };
            let dom_ok = matches!(
                &*unwrap_tlc_eval(&bounds[0].set).kind,
                ExprKind::Builtin { op: B::Domain, args }
                    if args.len() == 1 && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == buf_var)
            ) || domains.exact_set(&bounds[0].set).is_some_and(|s| &s == idx_atoms);
            if !dom_ok {
                return None;
            }
            let ExprKind::If { cond, then, els } = &*unwrap_tlc_eval(body).kind else { return None };
            let ExprKind::Builtin { op: B::Eq, args } = &*unwrap_tlc_eval(cond).kind else { return None };
            if args.len() != 2 {
                return None;
            }
            let idx_e = if matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == *j_id) {
                args[1].clone()
            } else if matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::Local(l) if *l == *j_id) {
                args[0].clone()
            } else {
                return None;
            };
            // `idx_e` must not depend on the function binder `j_id`, otherwise
            // `j = idx_e` can match multiple receivers simultaneously (e.g. fixed
            // points of a routing map `j = route[j]`).
            if mentions_local(&idx_e, *j_id) {
                return None;
            }
            let els_ok = matches!(
                &*unwrap_tlc_eval(els).kind,
                ExprKind::FnApp { func, args: fargs }
                    if fargs.len() == 1
                        && matches!(&*unwrap_tlc_eval(func).kind, ExprKind::Var(v) if *v == buf_var)
                        && matches!(&*unwrap_tlc_eval(&fargs[0]).kind, ExprKind::Local(l) if *l == *j_id)
            );
            if !els_ok {
                return None;
            }
            // Substitute `j_id -> idx_e` if `then` references the binder (e.g.
            // `IF j = i THEN rcvd[j] \cup {m} ELSE rcvd[j]`), so `j_id` never
            // escapes its binder scope.
            let body = if mentions_local(then, *j_id) { try_subst_local(then, *j_id, &idx_e)? } else { then.clone() };
            Some((idx_e, body))
        }
        _ => None,
    }
}

/// Extract an update rhs `buf \cup {Local(msg)}` (single element) or
/// `buf \cup Local(S)` (subset), accepting either operand order of `\cup`.
enum BufUpdateRhs {
    Frame,
    Reset,
    InsertElem(LocalId),
    InsertSubset(LocalId),
}

fn classify_slot_update_rhs(rhs: &Expr, buf_var: VarId, idx_expr: Option<&Expr>) -> Option<BufUpdateRhs> {
    let rhs = unwrap_tlc_eval(rhs);
    if is_empty_set_expr(rhs) {
        return Some(BufUpdateRhs::Reset);
    }
    let is_same_buf = |e: &Expr| -> bool {
        let Some(bref) = match_plain_buf_ref(e, buf_var, idx_expr.is_some()) else { return false };
        if bref.primed {
            return false;
        }
        match (idx_expr, bref.idx_expr) {
            (None, None) => true,
            (Some(a), Some(b)) => expr_alpha_eq(a, b),
            _ => false,
        }
    };
    if is_same_buf(rhs) {
        return Some(BufUpdateRhs::Frame);
    }
    let ExprKind::Builtin { op: B::Cup, args } = &*rhs.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let added = if is_same_buf(&args[0]) {
        unwrap_tlc_eval(&args[1])
    } else if is_same_buf(&args[1]) {
        unwrap_tlc_eval(&args[0])
    } else {
        return None;
    };
    match &*added.kind {
        ExprKind::SetEnum(es) if es.len() == 1 => match &*unwrap_tlc_eval(&es[0]).kind {
            ExprKind::Local(lid) => Some(BufUpdateRhs::InsertElem(*lid)),
            _ => None,
        },
        ExprKind::Local(lid) => Some(BufUpdateRhs::InsertSubset(*lid)),
        _ => None,
    }
}

/// Prove that indexed point-update target `ix` always evaluates to a member of
/// `idx_atoms` whenever `branch` fires, via either its forward may-value domain
/// (`domains.eval`) or an explicit top-level membership/equality conjunct in
/// `residual_terms`. Otherwise an out-of-domain index (`i \notin DOMAIN R`)
/// acts as a no-op frame on `R` while changing core variables, which the
/// in-domain `stepIdx` / `idxDom` witness in the certificate would omit.
fn is_idx_guaranteed_in_domain(
    ix: &Expr,
    branch: &Branch,
    residual_terms: &[Expr],
    buf_var: VarId,
    idx_atoms: &BTreeSet<Atom>,
    domains: &Domains,
) -> bool {
    let locals = bind_branch_locals(branch, domains);
    let in_dom =
        |e: &Expr| -> bool { matches!(domains.eval(e, &locals, 0), Domain::Atoms(ref s) if !s.is_empty() && s.is_subset(idx_atoms)) };
    if in_dom(ix) {
        return true;
    }
    for term in residual_terms {
        let t = unwrap_tlc_eval(term);
        match &*t.kind {
            ExprKind::Builtin { op: B::In, args } if args.len() == 2 && expr_alpha_eq(&args[0], ix) => {
                let rhs = unwrap_tlc_eval(&args[1]);
                let is_dom_r = matches!(
                    &*rhs.kind,
                    ExprKind::Builtin { op: B::Domain, args: dargs }
                        if dargs.len() == 1 && matches!(&*unwrap_tlc_eval(&dargs[0]).kind, ExprKind::Var(v) if *v == buf_var)
                );
                if is_dom_r || domains.exact_set(rhs).is_some_and(|s| s.is_subset(idx_atoms)) {
                    return true;
                }
            }
            ExprKind::Builtin { op: B::Eq, args } if args.len() == 2 => {
                if (expr_alpha_eq(&args[0], ix) && in_dom(&args[1])) || (expr_alpha_eq(&args[1], ix) && in_dom(&args[0])) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Extract `(idx_expr, slot_rhs)` for a scalar or indexed point update,
/// rejecting indexed targets that mention `buf_var` or are not proved to lie
/// inside `idx_atoms`.
fn extract_point_update_target(
    rhs: &Expr,
    branch: &Branch,
    residual_terms: &[Expr],
    buf_var: VarId,
    buf_shape: &BufShape,
    domains: &Domains,
) -> Option<(Option<Expr>, Expr)> {
    match buf_shape {
        BufShape::Scalar => Some((None, rhs.clone())),
        BufShape::Indexed { idx_atoms, .. } => {
            let (ix, body) = extract_indexed_point_update(rhs, buf_var, idx_atoms, domains)?;
            if mentions_var(&ix, buf_var) || !is_idx_guaranteed_in_domain(&ix, branch, residual_terms, buf_var, idx_atoms, domains) {
                return None;
            }
            Some((Some(ix), body))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn classify_step_branch(
    branch: &Branch,
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem: &ElemShape,
    pool_monotone: bool,
    domains: &Domains,
    observed: &mut BTreeSet<FieldKey>,
) -> Option<StepBranchPlan> {
    let is_indexed = matches!(buf_shape, BufShape::Indexed { .. });
    let bind = scan_unique_branch_binding(branch, buf_var, true, ReversedEqPolicy::AcceptNonVarLhs)?;
    let (consumed_term_idx, rhs_opt) = match bind {
        UniqueBranchBinding::Unchanged { ordinary: true } => (None, None),
        UniqueBranchBinding::Unchanged { ordinary: false } => return None,
        UniqueBranchBinding::Assign { term_idx, rhs, .. } => (Some(term_idx), Some(rhs)),
    };

    let mut base_residual_terms = Vec::with_capacity(branch.terms.len());
    for (i, t) in branch.terms.iter().enumerate() {
        if Some(i) == consumed_term_idx {
            continue;
        }
        if rhs_opt.is_none() {
            if let Some(stripped) = strip_buf_from_unchanged_term(t, buf_var)? {
                base_residual_terms.push(stripped);
            }
        } else {
            base_residual_terms.push(t.clone());
        }
    }

    // Frame via `UNCHANGED R`.
    let Some(rhs) = rhs_opt else {
        let ctx = ObsCtx::new(buf_var, is_indexed, elem);
        verify_residual_branch(&branch.bounds, &base_residual_terms, &ctx, observed)?;
        return Some(StepBranchPlan {
            kind: StepBufKind::Frame,
            pool_monotone,
            idx_expr: None,
            msg_local: None,
            residual_terms: base_residual_terms,
            residual_bounds: branch.bounds.clone(),
        });
    };

    let rhs = unwrap_tlc_eval(&rhs);
    // Whole-variable frame `R' = R`.
    if matches!(&*rhs.kind, ExprKind::Var(v) if *v == buf_var) {
        let ctx = ObsCtx::new(buf_var, is_indexed, elem);
        verify_residual_branch(&branch.bounds, &base_residual_terms, &ctx, observed)?;
        return Some(StepBranchPlan {
            kind: StepBufKind::Frame,
            pool_monotone,
            idx_expr: None,
            msg_local: None,
            residual_terms: base_residual_terms,
            residual_bounds: branch.bounds.clone(),
        });
    }

    // Whole-variable reset (`R' = {}` or `R' = [i \in Idx |-> {}]`).
    if is_whole_reset(rhs, buf_var, buf_shape, domains) {
        let ctx = ObsCtx::new(buf_var, is_indexed, elem);
        verify_residual_branch(&branch.bounds, &base_residual_terms, &ctx, observed)?;
        return Some(StepBranchPlan {
            kind: StepBufKind::ResetAll,
            pool_monotone,
            idx_expr: None,
            msg_local: None,
            residual_terms: base_residual_terms,
            residual_bounds: branch.bounds.clone(),
        });
    }

    // Extract `(idx_expr, slot_rhs)` for either scalar or indexed point update.
    let (idx_expr, slot_rhs) = extract_point_update_target(rhs, branch, &base_residual_terms, buf_var, buf_shape, domains)?;

    match classify_slot_update_rhs(&slot_rhs, buf_var, idx_expr.as_ref())? {
        BufUpdateRhs::Frame => {
            let ctx = ObsCtx::new(buf_var, is_indexed, elem);
            verify_residual_branch(&branch.bounds, &base_residual_terms, &ctx, observed)?;
            Some(StepBranchPlan {
                kind: StepBufKind::Frame,
                pool_monotone,
                idx_expr: None,
                msg_local: None,
                residual_terms: base_residual_terms,
                residual_bounds: branch.bounds.clone(),
            })
        }
        BufUpdateRhs::Reset => {
            let ctx = ObsCtx::new(buf_var, is_indexed, elem);
            if let Some(ref ix) = idx_expr {
                if !verify_tag_only_reads(ix, &ctx, observed, 0) {
                    return None;
                }
            }
            verify_residual_branch(&branch.bounds, &base_residual_terms, &ctx, observed)?;
            Some(StepBranchPlan {
                kind: if is_indexed { StepBufKind::ResetIdx } else { StepBufKind::ResetAll },
                pool_monotone,
                idx_expr,
                msg_local: None,
                residual_terms: base_residual_terms,
                residual_bounds: branch.bounds.clone(),
            })
        }
        BufUpdateRhs::InsertElem(msg_id) => classify_insert_elem_branch(
            branch,
            buf_var,
            is_indexed,
            idx_expr,
            msg_id,
            pool,
            elem,
            pool_monotone,
            base_residual_terms,
            observed,
        ),
        BufUpdateRhs::InsertSubset(sub_id) => classify_insert_subset_branch(
            branch,
            buf_var,
            is_indexed,
            idx_expr,
            sub_id,
            pool,
            elem,
            pool_monotone,
            base_residual_terms,
            observed,
        ),
    }
}

/// Recursively strip `buf_var` from an `UNCHANGED` frame term via the shared
/// `collect_unchanged_excluding` walker, preserving every retained variable
/// even inside nested tuples (e.g. `UNCHANGED <<<<sent, rcvd>>>>`) and failing
/// closed (`None`) on non-variable `UNCHANGED` expressions.
fn strip_buf_from_unchanged_term(term: &Expr, buf_var: VarId) -> Option<Option<Expr>> {
    let u = unwrap_tlc_eval(term);
    let ExprKind::Builtin { op: B::Unchanged, args } = &*u.kind else {
        return Some(Some(term.clone()));
    };
    if args.len() != 1 {
        return None;
    }
    if !mentions_var(&args[0], buf_var) {
        return Some(Some(term.clone()));
    }
    let mut kept = Vec::new();
    collect_unchanged_excluding(&args[0], &mut |v| v == buf_var, &mut kept)?;
    let new_inner = match kept.as_slice() {
        [] => return Some(None),
        [one] => one.clone(),
        _ => Expr::new(ExprKind::Tuple(kept), args[0].span),
    };
    Some(Some(Expr::new(ExprKind::Builtin { op: B::Unchanged, args: vec![new_inner] }, u.span)))
}

fn is_whole_reset(rhs: &Expr, buf_var: VarId, buf_shape: &BufShape, domains: &Domains) -> bool {
    match buf_shape {
        BufShape::Scalar => is_empty_set_expr(rhs),
        BufShape::Indexed { idx_atoms, .. } => {
            let ExprKind::FnConstruct { bounds, body } = &*rhs.kind else { return false };
            let [bnd] = bounds.as_slice() else { return false };
            if !matches!(&bnd.vars, BoundVars::Many(ids) if ids.len() == 1) || !is_empty_set_expr(body) {
                return false;
            }
            matches!(
                &*unwrap_tlc_eval(&bnd.set).kind,
                ExprKind::Builtin { op: B::Domain, args }
                    if args.len() == 1 && matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Var(v) if *v == buf_var)
            ) || domains.exact_set(&bnd.set).is_some_and(|s| &s == idx_atoms)
        }
    }
}

fn remove_local_from_bounds(bounds: &[Bound], target: LocalId) -> Option<(Expr, Vec<Bound>)> {
    let mut found_set: Option<Expr> = None;
    let mut remaining = Vec::with_capacity(bounds.len());
    for b in bounds {
        if let BoundVars::Many(ids) = &b.vars {
            if ids.contains(&target) {
                if found_set.is_some() {
                    return None;
                }
                found_set = Some(b.set.clone());
                let kept: Vec<LocalId> = ids.iter().copied().filter(|&id| id != target).collect();
                if !kept.is_empty() {
                    remaining.push(Bound { vars: BoundVars::Many(kept), set: b.set.clone() });
                }
                continue;
            }
        }
        remaining.push(b.clone());
    }
    Some((found_set?, remaining))
}

fn is_same_unprimed_buf(e: &Expr, buf_var: VarId, idx_expr: Option<&Expr>) -> bool {
    let Some(bref) = match_plain_buf_ref(e, buf_var, idx_expr.is_some()) else { return false };
    if bref.primed {
        return false;
    }
    match (idx_expr, bref.idx_expr) {
        (None, None) => true,
        (Some(a), Some(b)) => expr_alpha_eq(a, b),
        _ => false,
    }
}

/// Match `~(msg \in buf)` or `msg \notin buf`.
fn is_not_in_buf(term: &Expr, msg_id: LocalId, buf_var: VarId, idx_expr: Option<&Expr>) -> bool {
    let term = unwrap_tlc_eval(term);
    match &*term.kind {
        ExprKind::Builtin { op: B::NotIn, args } if args.len() == 2 => {
            matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == msg_id)
                && is_same_unprimed_buf(&args[1], buf_var, idx_expr)
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => match &*unwrap_tlc_eval(&args[0]).kind {
            ExprKind::Builtin { op: B::In, args: iargs } if iargs.len() == 2 => {
                matches!(&*unwrap_tlc_eval(&iargs[0]).kind, ExprKind::Local(l) if *l == msg_id)
                    && is_same_unprimed_buf(&iargs[1], buf_var, idx_expr)
            }
            _ => false,
        },
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn classify_insert_elem_branch(
    branch: &Branch,
    buf_var: VarId,
    is_indexed: bool,
    idx_expr: Option<Expr>,
    msg_id: LocalId,
    pool: &PoolSpec,
    elem: &ElemShape,
    pool_monotone: bool,
    mut residual_terms: Vec<Expr>,
    observed: &mut BTreeSet<FieldKey>,
) -> Option<StepBranchPlan> {
    let (bound_set, residual_bounds) = remove_local_from_bounds(&branch.bounds, msg_id)?;
    let (base_set, extra_filter_pred) = match &*unwrap_tlc_eval(&bound_set).kind {
        ExprKind::SetFilter { bound, pred } => {
            let BoundVars::Many(ids) = &bound.vars else { return None };
            let [flid] = ids.as_slice() else { return None };
            let subst = super::super::try_subst_local(pred, *flid, &Expr::new(ExprKind::Local(msg_id), pred.span))?;
            (bound.set.clone(), Some(subst))
        }
        _ => (bound_set, None),
    };
    if let Some(ep) = extra_filter_pred {
        let mut flat = Vec::new();
        super::super::flatten_conjuncts(&ep, &mut flat);
        residual_terms.extend(flat.into_iter().cloned());
    }

    let mut is_fresh = false;
    let base_set_u = unwrap_tlc_eval(&base_set);
    if pool.matches_expr(base_set_u) {
        // Bound over `B`; check if a conjunct asserts `~(msg \in R[i])` / `msg \notin R[i]`.
    } else if let ExprKind::Builtin { op: B::SetMinus, args } = &*base_set_u.kind {
        if args.len() == 2 && pool.matches_expr(&args[0]) && is_same_unprimed_buf(&args[1], buf_var, idx_expr.as_ref()) {
            is_fresh = true;
        } else {
            return None;
        }
    } else {
        return None;
    }

    // Consume any `~(msg \in R[i])` / `msg \notin R[i]` conjunct in `residual_terms`.
    let mut kept_terms = Vec::with_capacity(residual_terms.len());
    for term in residual_terms {
        if is_not_in_buf(&term, msg_id, buf_var, idx_expr.as_ref()) {
            is_fresh = true;
        } else {
            kept_terms.push(term);
        }
    }

    // Verify every residual term, bound, and `idx_expr` only observes tag fields of `msg_id` and `R`.
    let mut ctx = ObsCtx::new(buf_var, is_indexed, elem).with_msg_local(msg_id);
    ctx.active_insert = Some((&idx_expr, msg_id));
    if let Some(ref ix) = idx_expr {
        let idx_ctx = ObsCtx::new(buf_var, is_indexed, elem).with_msg_local(msg_id);
        if !verify_tag_only_reads(ix, &idx_ctx, observed, 0) {
            return None;
        }
        if super::super::mentions_local(ix, msg_id) {
            return None;
        }
    }
    verify_residual_branch(&residual_bounds, &kept_terms, &ctx, observed)?;

    Some(StepBranchPlan {
        kind: if is_fresh { StepBufKind::InsertFresh } else { StepBufKind::InsertAny },
        pool_monotone,
        idx_expr,
        msg_local: Some(msg_id),
        residual_terms: kept_terms,
        residual_bounds,
    })
}

fn is_subset_nonempty_term(term: &Expr, sub_id: LocalId) -> bool {
    let term = unwrap_tlc_eval(term);
    match &*term.kind {
        ExprKind::Builtin { op: B::Neq, args } if args.len() == 2 => {
            (matches!(&*unwrap_tlc_eval(&args[0]).kind, ExprKind::Local(l) if *l == sub_id) && is_empty_set_expr(&args[1]))
                || (matches!(&*unwrap_tlc_eval(&args[1]).kind, ExprKind::Local(l) if *l == sub_id) && is_empty_set_expr(&args[0]))
        }
        ExprKind::Builtin { op: B::Not, args } if args.len() == 1 => match &*unwrap_tlc_eval(&args[0]).kind {
            ExprKind::Builtin { op: B::Eq, args: eargs } if eargs.len() == 2 => {
                (matches!(&*unwrap_tlc_eval(&eargs[0]).kind, ExprKind::Local(l) if *l == sub_id) && is_empty_set_expr(&eargs[1]))
                    || (matches!(&*unwrap_tlc_eval(&eargs[1]).kind, ExprKind::Local(l) if *l == sub_id) && is_empty_set_expr(&eargs[0]))
            }
            _ => false,
        },
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn classify_insert_subset_branch(
    branch: &Branch,
    buf_var: VarId,
    is_indexed: bool,
    idx_expr: Option<Expr>,
    sub_id: LocalId,
    pool: &PoolSpec,
    elem: &ElemShape,
    pool_monotone: bool,
    residual_terms: Vec<Expr>,
    observed: &mut BTreeSet<FieldKey>,
) -> Option<StepBranchPlan> {
    let (bound_set, residual_bounds) = remove_local_from_bounds(&branch.bounds, sub_id)?;
    let ExprKind::Builtin { op: B::Subset, args } = &*unwrap_tlc_eval(&bound_set).kind else { return None };
    if args.len() != 1 {
        return None;
    }
    let inner = unwrap_tlc_eval(&args[0]);
    let from_diff = if pool.matches_expr(inner) {
        false
    } else if let ExprKind::Builtin { op: B::SetMinus, args: margs } = &*inner.kind {
        if margs.len() == 2 && pool.matches_expr(&margs[0]) && is_same_unprimed_buf(&margs[1], buf_var, idx_expr.as_ref()) {
            true
        } else {
            return None;
        }
    } else {
        return None;
    };

    let mut non_empty = false;
    let mut kept_terms = Vec::with_capacity(residual_terms.len());
    for term in residual_terms {
        if is_subset_nonempty_term(&term, sub_id) {
            non_empty = true;
        } else {
            kept_terms.push(term);
        }
    }

    // `sub_id` must not be inspected anywhere else in the branch.
    if idx_expr.as_ref().is_some_and(|ix| super::super::mentions_local(ix, sub_id))
        || residual_bounds.iter().any(|b| super::super::mentions_local(&b.set, sub_id))
        || kept_terms.iter().any(|t| super::super::mentions_local(t, sub_id))
    {
        return None;
    }

    let ctx = ObsCtx::new(buf_var, is_indexed, elem);
    if let Some(ref ix) = idx_expr {
        if !verify_tag_only_reads(ix, &ctx, observed, 0) {
            return None;
        }
    }
    verify_residual_branch(&residual_bounds, &kept_terms, &ctx, observed)?;

    Some(StepBranchPlan {
        kind: StepBufKind::InsertSubset { from_diff, non_empty },
        pool_monotone,
        idx_expr,
        msg_local: None,
        residual_terms: kept_terms,
        residual_bounds,
    })
}

fn verify_residual_branch(bounds: &[Bound], terms: &[Expr], ctx: &ObsCtx<'_>, observed: &mut BTreeSet<FieldKey>) -> Option<()> {
    for b in bounds {
        if !verify_tag_only_reads(&b.set, ctx, observed, 0) {
            return None;
        }
    }
    for t in terms {
        if !verify_tag_only_reads(t, ctx, observed, 0) {
            return None;
        }
    }
    Some(())
}

/// Split `<<Act>>_sub` (or `Act /\ ~(UNCHANGED sub)`) into `(Act, Some(sub))`.
pub(super) fn split_angle_step(step: &Expr) -> (Expr, Option<Expr>) {
    let step = unwrap_tlc_eval(step);
    if let ExprKind::AngleAction { action, sub } = &*step.kind {
        return (action.clone(), Some(sub.clone()));
    }
    if let ExprKind::And(es) = &*step.kind {
        if es.len() == 2 {
            if let Some(sub) = extract_not_unchanged(&es[1]) {
                return (es[0].clone(), Some(sub));
            }
            if let Some(sub) = extract_not_unchanged(&es[0]) {
                return (es[1].clone(), Some(sub));
            }
        }
    }
    (step.clone(), None)
}

fn extract_not_unchanged(e: &Expr) -> Option<Expr> {
    let e = unwrap_tlc_eval(e);
    if let ExprKind::Builtin { op: B::Not, args } = &*e.kind {
        if args.len() == 1 {
            if let ExprKind::Builtin { op: B::Unchanged, args: uargs } = &*unwrap_tlc_eval(&args[0]).kind {
                if uargs.len() == 1 {
                    return Some(uargs[0].clone());
                }
            }
        }
    }
    None
}

fn unwrap_enabled(e: &Expr) -> Option<&Expr> {
    let e = unwrap_tlc_eval(e);
    if let ExprKind::Builtin { op: B::Enabled, args } = &*e.kind {
        if args.len() == 1 {
            return Some(&args[0]);
        }
    }
    None
}

fn verify_action_expr(
    act: &Expr,
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem: &ElemShape,
    input: &NormalizedInput<'_>,
    observed: &mut BTreeSet<FieldKey>,
) -> bool {
    if expr_alpha_eq(act, &input.next_norm) || !mentions_var(act, buf_var) {
        return true;
    }
    let ctx = ObsCtx::new(buf_var, matches!(buf_shape, BufShape::Indexed { .. }), elem);
    if verify_tag_only_reads(act, &ctx, observed, 0) {
        return true;
    }
    let Some(bs) = branches_with_if(act).or_else(|| branches(act)) else { return false };
    if bs.is_empty() {
        return false;
    }
    for b in &bs {
        let pool_mono = is_pool_monotone_on_branch(pool, b, &input.domains);
        let Some(plan) = classify_step_branch(b, buf_var, buf_shape, pool, elem, pool_mono, &input.domains, observed) else {
            return false;
        };
        if !step_kind_preserves_invariant(plan.kind, plan.pool_monotone) {
            return false;
        }
    }
    true
}

fn verify_action_atom_or_fair_step(
    e: &Expr,
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem: &ElemShape,
    input: &NormalizedInput<'_>,
    observed: &mut BTreeSet<FieldKey>,
) -> bool {
    let (act, sub_opt) = split_angle_step(e);
    let ctx = ObsCtx::new(buf_var, matches!(buf_shape, BufShape::Indexed { .. }), elem);
    if let Some(ref sub) = sub_opt {
        if decompose_fair_subscript(sub, &ctx, observed).is_none() {
            return false;
        }
    }
    verify_action_expr(&act, buf_var, buf_shape, pool, elem, input, observed)
}

fn verify_fairness_obligation(
    f: &super::super::spec::OwnedTemporalFairness,
    buf_var: VarId,
    buf_shape: &BufShape,
    pool: &PoolSpec,
    elem: &ElemShape,
    input: &NormalizedInput<'_>,
    observed: &mut BTreeSet<FieldKey>,
) -> Option<AnalyzedFairness> {
    let (act_expr, sub_opt) = split_angle_step(&f.step);
    let ctx = ObsCtx::new(buf_var, matches!(buf_shape, BufShape::Indexed { .. }), elem);
    let sub_mentions_buf = match &sub_opt {
        Some(sub) => decompose_fair_subscript(sub, &ctx, observed)?.has_bare_buf,
        None => false,
    };
    if !verify_action_expr(&act_expr, buf_var, buf_shape, pool, elem, input, observed) {
        return None;
    }
    let is_whole_next = expr_alpha_eq(&act_expr, &input.next_norm);
    let (enabled_is_graph, raw_enabled_expr) = match &f.enabled_pred {
        None => (true, None),
        Some(ep) => match unwrap_enabled(ep) {
            Some(inner) if is_whole_next && expr_alpha_eq(inner, &f.step) => (true, None),
            Some(inner) => {
                if !verify_action_atom_or_fair_step(inner, buf_var, buf_shape, pool, elem, input, observed) {
                    return None;
                }
                (false, Some(ep.clone()))
            }
            None => {
                if !verify_tag_only_reads(ep, &ctx, observed, 0) {
                    return None;
                }
                (false, Some(ep.clone()))
            }
        },
    };
    Some(AnalyzedFairness {
        strong: f.strong,
        action_expr: act_expr,
        sub_expr: sub_opt,
        sub_mentions_buf,
        enabled_is_graph,
        raw_enabled_expr,
    })
}

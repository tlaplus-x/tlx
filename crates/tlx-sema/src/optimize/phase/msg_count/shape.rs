//! Buffer shape discovery (`Scalar` / `Indexed`), candidate pool collection
//! (state variables and `STRICT_POOL_POLICY`-checked closed constant sets), and
//! fixed-record / direct-arity flat-tuple element shape inference.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::{builtins::Builtin as B, hir::*, visit, Program};

use super::super::{
    const_eval::{is_closed_pure_expr, ClosedExprPolicy},
    domain::{atoms_mutually_comparable, Atom, Domain, Domains, Locals},
    expr_alpha_eq,
    hir_util::is_ordinary_unchanged_of,
    unwrap_tlc_eval, variable, Branch,
};
use super::{contains_cfg_literal, BufShape, ElemField, ElemShape, FieldAccess, PoolSpec, MAX_ELEM_FIELDS};

/// Strict closed-pure-expression policy for constant pools (`PoolSpec::ConstExpr`):
/// rejects state variables, primed/action/modal (`ENABLED`) operators, lambdas,
/// `CHOOSE`, `@`, volatile builtins, unexpanded `Apply`/`Let`, and free locals.
pub(in crate::optimize::phase) const STRICT_POOL_POLICY: ClosedExprPolicy =
    ClosedExprPolicy { max_depth: Some(64), unwrap_tlc_eval: true, allow_lambda: false, allow_choose: false, allow_except_at: false };

type TupleSlotDomains = Vec<(BTreeSet<Atom>, Option<Expr>)>;

/// Resolve a finite comparable atom set to a closed `CfgLiteral`-free HIR set
/// expression suitable for `VIEW` and `MapThenFoldSet`.
pub(super) fn resolve_atoms_to_view_expr(
    program: &Program,
    domains: &Domains,
    atoms: &BTreeSet<Atom>,
    preferred: Option<&Expr>,
    span: Span,
) -> Option<Expr> {
    if let Some(pref) = preferred {
        let pref = unwrap_tlc_eval(pref);
        if !contains_cfg_literal(pref)
            && is_closed_pure_expr(pref, STRICT_POOL_POLICY, |_| true)
            && domains.exact_set(pref).as_ref() == Some(atoms)
        {
            return Some(pref.clone());
        }
    }
    for (ci, c) in program.consts.iter().enumerate() {
        if c.arity != 0 {
            continue;
        }
        let ce = Expr::new(ExprKind::Const(ConstId(ci as u32)), span);
        if domains.exact_set(&ce).as_ref() == Some(atoms) {
            return Some(ce);
        }
    }
    let elems: Option<Vec<Expr>> = atoms.iter().map(|a| domains.atom_expr(a, span)).collect();
    let elems = elems?;
    let set_expr = Expr::new(ExprKind::SetEnum(elems), span);
    (!contains_cfg_literal(&set_expr)).then_some(set_expr)
}

pub(super) fn infer_buf_shape(
    program: &Program,
    domains: &Domains,
    buf_var: VarId,
    init_branches: &[Branch],
    step_branches: &[Branch],
    span: Span,
) -> Option<BufShape> {
    match domains.vars.get(buf_var.idx())? {
        Domain::Set(_) => Some(BufShape::Scalar),
        Domain::Function(idx_atoms, range)
            if matches!(**range, Domain::Set(_))
                && !idx_atoms.is_empty()
                && idx_atoms.len() <= 64
                && atoms_mutually_comparable(idx_atoms) =>
        {
            let pref = find_preferred_idx_expr(buf_var, idx_atoms, domains, init_branches, step_branches);
            let idx_expr = resolve_atoms_to_view_expr(program, domains, idx_atoms, pref.as_ref(), span).unwrap_or_else(|| {
                Expr::new(ExprKind::Builtin { op: B::Domain, args: vec![Expr::new(ExprKind::Var(buf_var), span)] }, span)
            });
            Some(BufShape::Indexed { idx_atoms: idx_atoms.clone(), idx_expr })
        }
        _ => None,
    }
}

fn find_preferred_idx_expr(
    buf_var: VarId,
    idx_atoms: &BTreeSet<Atom>,
    domains: &Domains,
    init_branches: &[Branch],
    step_branches: &[Branch],
) -> Option<Expr> {
    for b in init_branches.iter().chain(step_branches.iter()) {
        for t in &b.terms {
            if let Some(dom) = extract_buf_idx_dom_expr(t, buf_var, idx_atoms, domains) {
                return Some(dom);
            }
        }
    }
    None
}

fn extract_buf_idx_dom_expr(term: &Expr, buf_var: VarId, idx_atoms: &BTreeSet<Atom>, domains: &Domains) -> Option<Expr> {
    let t = unwrap_tlc_eval(term);
    let ExprKind::Builtin { op, args } = &*t.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let rhs = match op {
        B::Eq if variable(&args[0], false) == Some(buf_var) || variable(&args[0], true) == Some(buf_var) => &args[1],
        B::Eq if variable(&args[1], false) == Some(buf_var) || variable(&args[1], true) == Some(buf_var) => &args[0],
        B::In if variable(&args[0], false) == Some(buf_var) || variable(&args[0], true) == Some(buf_var) => &args[1],
        _ => return None,
    };
    let dom = match &*unwrap_tlc_eval(rhs).kind {
        ExprKind::FnConstruct { bounds, .. } if bounds.len() == 1 => &bounds[0].set,
        ExprKind::FnSet { domain, .. } => domain,
        _ => return None,
    };
    let dom = unwrap_tlc_eval(dom);
    (!contains_cfg_literal(dom)
        && is_closed_pure_expr(dom, STRICT_POOL_POLICY, |_| true)
        && domains.exact_set(dom).as_ref() == Some(idx_atoms))
    .then(|| dom.clone())
}

pub(super) fn collect_pool_candidates(
    program: &Program,
    domains: &Domains,
    buf_var: VarId,
    init_branches: &[Branch],
    step_branches: &[Branch],
) -> Vec<PoolSpec> {
    let mut pools: Vec<PoolSpec> = Vec::new();
    for vi in 0..program.vars.len() {
        let pv = VarId(vi as u32);
        if pv != buf_var && matches!(domains.vars.get(vi), Some(Domain::Set(_))) {
            pools.push(PoolSpec::Var(pv));
        }
    }
    let mut const_exprs: Vec<Expr> = Vec::new();
    let mut push_const = |e: &Expr| {
        let e = unwrap_tlc_eval(e);
        if !is_closed_pure_expr(e, STRICT_POOL_POLICY, |_| true) {
            return;
        }
        if matches!(&*e.kind, ExprKind::SetEnum(es) if es.is_empty()) {
            return;
        }
        if !const_exprs.iter().any(|prev| expr_alpha_eq(prev, e)) {
            const_exprs.push(e.clone());
        }
    };
    for b in init_branches.iter().chain(step_branches.iter()) {
        for bnd in &b.bounds {
            collect_pool_exprs_from_set(&bnd.set, &mut push_const);
        }
        for term in &b.terms {
            collect_pool_exprs_from_term(term, &mut push_const);
        }
    }
    pools.extend(const_exprs.into_iter().map(PoolSpec::ConstExpr));
    pools
}

fn collect_pool_exprs_from_set(e: &Expr, push: &mut impl FnMut(&Expr)) {
    let e = unwrap_tlc_eval(e);
    push(e);
    match &*e.kind {
        ExprKind::Builtin { op: B::Subset, args } if args.len() == 1 => collect_pool_exprs_from_set(&args[0], push),
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => collect_pool_exprs_from_set(&args[0], push),
        ExprKind::SetFilter { bound, .. } => collect_pool_exprs_from_set(&bound.set, push),
        ExprKind::FnSet { range, .. } => collect_pool_exprs_from_set(range, push),
        _ => {}
    }
}

fn collect_pool_exprs_from_term(e: &Expr, push: &mut impl FnMut(&Expr)) {
    let e = unwrap_tlc_eval(e);
    if let ExprKind::Builtin { op: op @ (B::In | B::SubsetEq | B::Eq), args } = &*e.kind {
        if args.len() == 2 {
            let sides: &[&Expr] = if *op == B::Eq { &[&args[0], &args[1]] } else { &[&args[1]] };
            for side in sides {
                collect_pool_exprs_from_set(side, push);
                if let ExprKind::FnConstruct { body, .. } = &*unwrap_tlc_eval(side).kind {
                    collect_pool_exprs_from_set(body, push);
                }
            }
        }
    }
}

pub(super) fn infer_elem_shape(
    program: &Program,
    domains: &Domains,
    buf_var: VarId,
    pool: &PoolSpec,
    init_branches: &[Branch],
    step_branches: &[Branch],
    span: Span,
) -> Option<ElemShape> {
    if let Some(rec) = infer_record_elem_shape(program, domains, buf_var, pool, init_branches, step_branches, span) {
        return Some(rec);
    }
    infer_tuple_elem_shape(program, domains, pool, init_branches, step_branches, span)
}

fn infer_record_elem_shape(
    program: &Program,
    domains: &Domains,
    buf_var: VarId,
    pool: &PoolSpec,
    init_branches: &[Branch],
    step_branches: &[Branch],
    span: Span,
) -> Option<ElemShape> {
    let buf_elem = match domains.vars.get(buf_var.idx())? {
        Domain::Set(e) => (**e).clone(),
        Domain::Function(_, r) => match &**r {
            Domain::Set(e) => (**e).clone(),
            _ => return None,
        },
        _ => return None,
    };
    let pool_elem = match pool {
        PoolSpec::Var(pv) => match domains.vars.get(pv.idx())? {
            Domain::Set(e) => (**e).clone(),
            _ => return None,
        },
        PoolSpec::ConstExpr(e) => domains.element_domain(e, &Locals::new(), 0),
    };
    let Domain::Record(field_map) = buf_elem.join(&pool_elem) else {
        return None;
    };
    if field_map.len() < 2 || field_map.len() > MAX_ELEM_FIELDS {
        return None;
    }
    let key_set: BTreeSet<Arc<str>> = field_map.keys().cloned().collect();
    let mut preferred_field_exprs: BTreeMap<Arc<str>, Expr> = BTreeMap::new();
    collect_record_set_field_exprs(pool, init_branches, step_branches, &key_set, &mut preferred_field_exprs);

    let mut fields = Vec::with_capacity(field_map.len());
    for (name, dom) in field_map {
        let Domain::Atoms(atoms) = dom else { return None };
        if atoms.is_empty() || atoms.len() > 64 || !atoms_mutually_comparable(&atoms) {
            return None;
        }
        let dom_expr = resolve_atoms_to_view_expr(program, domains, &atoms, preferred_field_exprs.get(&name), span);
        fields.push(ElemField { access: FieldAccess::Record(name), atoms, dom_expr });
    }
    Some(ElemShape { is_record: true, fields })
}

fn collect_record_set_field_exprs(
    pool: &PoolSpec,
    init_branches: &[Branch],
    step_branches: &[Branch],
    key_set: &BTreeSet<Arc<str>>,
    out: &mut BTreeMap<Arc<str>, Expr>,
) {
    fn walk(e: &Expr, key_set: &BTreeSet<Arc<str>>, out: &mut BTreeMap<Arc<str>, Expr>) {
        if let ExprKind::RecordSet(fs) = &*e.kind {
            if fs.len() == key_set.len() && fs.iter().all(|(k, _)| key_set.contains(k)) {
                for (k, v) in fs {
                    out.entry(k.clone()).or_insert_with(|| v.clone());
                }
            }
        }
        visit::children(e, &mut |c| walk(c, key_set, out));
    }
    if let PoolSpec::ConstExpr(pe) = pool {
        walk(pe, key_set, out);
    }
    for b in init_branches.iter().chain(step_branches.iter()) {
        for bnd in &b.bounds {
            walk(&bnd.set, key_set, out);
        }
        for t in &b.terms {
            walk(t, key_set, out);
        }
    }
}

/// Direct-arity flat tuple element shape inference (`2 <= m <= MAX_ELEM_FIELDS`).
///
/// Preserves direct `Builtin::Times` arity so flat `A \X B \X C` yields 3 slots
/// while nested `(A \X B) \X C` fails `domains.exact_set` on the inner `Times`
/// and is cleanly refused.
fn infer_tuple_elem_shape(
    program: &Program,
    domains: &Domains,
    pool: &PoolSpec,
    init_branches: &[Branch],
    step_branches: &[Branch],
    span: Span,
) -> Option<ElemShape> {
    let slots = match pool {
        PoolSpec::ConstExpr(pe) => extract_flat_tuple_set_slots_opt(pe, None, domains, &Locals::new(), &BTreeMap::new())??,
        PoolSpec::Var(pv) => infer_var_pool_tuple_slots(*pv, domains, init_branches, step_branches)?,
    };
    if slots.len() < 2 || slots.len() > MAX_ELEM_FIELDS {
        return None;
    }
    let mut fields = Vec::with_capacity(slots.len());
    for (idx, (atoms, pref)) in slots.into_iter().enumerate() {
        if atoms.is_empty() || atoms.len() > 64 || !atoms_mutually_comparable(&atoms) {
            return None;
        }
        let dom_expr = resolve_atoms_to_view_expr(program, domains, &atoms, pref.as_ref(), span);
        fields.push(ElemField { access: FieldAccess::Tuple(idx + 1), atoms, dom_expr });
    }
    Some(ElemShape { is_record: false, fields })
}

fn join_tuple_slots(acc: Option<TupleSlotDomains>, next: Option<TupleSlotDomains>) -> Option<Option<TupleSlotDomains>> {
    match (acc, next) {
        (None, other) | (other, None) => Some(other),
        (Some(mut a), Some(b)) => {
            if a.len() != b.len() {
                return None;
            }
            for ((sa, pa), (sb, pb)) in a.iter_mut().zip(b) {
                sa.extend(sb);
                if sa.len() > 64 || !atoms_mutually_comparable(sa) {
                    return None;
                }
                if pa.is_none() {
                    *pa = pb;
                }
            }
            Some(Some(a))
        }
    }
}

fn extract_flat_tuple_set_slots_opt(
    set_expr: &Expr,
    self_var: Option<VarId>,
    domains: &Domains,
    locals: &Locals,
    tuple_locals: &BTreeMap<LocalId, TupleSlotDomains>,
) -> Option<Option<TupleSlotDomains>> {
    let e = unwrap_tlc_eval(set_expr);
    match &*e.kind {
        ExprKind::Var(v) if self_var == Some(*v) => Some(None),
        ExprKind::SetEnum(es) if es.is_empty() => Some(None),
        ExprKind::SetEnum(es) => {
            let mut acc: Option<TupleSlotDomains> = None;
            for elem in es {
                let slots = extract_flat_tuple_elem_slots(elem, domains, locals, tuple_locals)?;
                acc = join_tuple_slots(acc, Some(slots))?;
            }
            Some(acc)
        }
        ExprKind::Builtin { op: B::Times, args } => {
            if args.len() < 2 || args.len() > MAX_ELEM_FIELDS {
                return None;
            }
            let mut slots = Vec::with_capacity(args.len());
            for a in args {
                let atoms = domains.exact_set(a)?;
                if atoms.is_empty() || atoms.len() > 64 || !atoms_mutually_comparable(&atoms) {
                    return None;
                }
                slots.push((atoms, Some(unwrap_tlc_eval(a).clone())));
            }
            Some(Some(slots))
        }
        ExprKind::SetFilter { bound, .. } => extract_flat_tuple_set_slots_opt(&bound.set, self_var, domains, locals, tuple_locals),
        ExprKind::SetMap { expr, bounds } => {
            let mut inner = locals.clone();
            bind_branch_bounds(bounds, domains, &mut inner);
            let mut inner_tuples = tuple_locals.clone();
            collect_tuple_locals(bounds, domains, &inner, &mut inner_tuples);
            Some(Some(extract_flat_tuple_elem_slots(expr, domains, &inner, &inner_tuples)?))
        }
        ExprKind::Builtin { op: B::Cup, args } if args.len() == 2 => {
            let a = extract_flat_tuple_set_slots_opt(&args[0], self_var, domains, locals, tuple_locals)?;
            let b = extract_flat_tuple_set_slots_opt(&args[1], self_var, domains, locals, tuple_locals)?;
            join_tuple_slots(a, b)
        }
        ExprKind::Builtin { op: B::SetMinus, args } if args.len() == 2 => {
            extract_flat_tuple_set_slots_opt(&args[0], self_var, domains, locals, tuple_locals)
        }
        ExprKind::Builtin { op: B::Cap, args } if args.len() == 2 => {
            extract_flat_tuple_set_slots_opt(&args[0], self_var, domains, locals, tuple_locals)
                .or_else(|| extract_flat_tuple_set_slots_opt(&args[1], self_var, domains, locals, tuple_locals))
        }
        ExprKind::If { then, els, .. } => {
            let a = extract_flat_tuple_set_slots_opt(then, self_var, domains, locals, tuple_locals)?;
            let b = extract_flat_tuple_set_slots_opt(els, self_var, domains, locals, tuple_locals)?;
            join_tuple_slots(a, b)
        }
        _ => None,
    }
}

fn collect_tuple_locals(bounds: &[Bound], domains: &Domains, locals: &Locals, out: &mut BTreeMap<LocalId, TupleSlotDomains>) {
    for b in bounds {
        if let BoundVars::Many(ids) = &b.vars {
            if let Some(Some(slots)) = extract_flat_tuple_set_slots_opt(&b.set, None, domains, locals, out) {
                for &id in ids {
                    out.insert(id, slots.clone());
                }
            }
        }
    }
}

fn extract_flat_tuple_elem_slots(
    elem: &Expr,
    domains: &Domains,
    locals: &Locals,
    tuple_locals: &BTreeMap<LocalId, TupleSlotDomains>,
) -> Option<TupleSlotDomains> {
    let u = unwrap_tlc_eval(elem);
    if let ExprKind::Local(id) = &*u.kind {
        return tuple_locals.get(id).cloned();
    }
    let ExprKind::Tuple(ts) = &*u.kind else {
        return None;
    };
    if ts.len() < 2 || ts.len() > MAX_ELEM_FIELDS {
        return None;
    }
    let mut slots = Vec::with_capacity(ts.len());
    for t in ts {
        let Domain::Atoms(atoms) = domains.value(t, locals) else {
            return None;
        };
        if atoms.is_empty() || atoms.len() > 64 || !atoms_mutually_comparable(&atoms) {
            return None;
        }
        slots.push((atoms, None));
    }
    Some(slots)
}

fn infer_var_pool_tuple_slots(
    pv: VarId,
    domains: &Domains,
    init_branches: &[Branch],
    step_branches: &[Branch],
) -> Option<TupleSlotDomains> {
    let mut acc: Option<TupleSlotDomains> = None;
    for (primed, list) in [(false, init_branches), (true, step_branches)] {
        for b in list {
            let locals = branch_locals(b, domains);
            let mut tuple_locals = BTreeMap::new();
            collect_tuple_locals(&b.bounds, domains, &locals, &mut tuple_locals);
            let mut bound_found = false;
            for t in &b.terms {
                if primed && is_ordinary_unchanged_of(t, pv) {
                    bound_found = true;
                    continue;
                }
                if let Some(slots_opt) = match_set_var_write(t, pv, primed, domains, &locals, &tuple_locals) {
                    bound_found = true;
                    acc = join_tuple_slots(acc, slots_opt)?;
                }
            }
            if !bound_found {
                return None;
            }
        }
    }
    acc
}

fn match_set_var_write(
    term: &Expr,
    pv: VarId,
    primed: bool,
    domains: &Domains,
    locals: &Locals,
    tuple_locals: &BTreeMap<LocalId, TupleSlotDomains>,
) -> Option<Option<TupleSlotDomains>> {
    let t = unwrap_tlc_eval(term);
    let ExprKind::Builtin { op, args } = &*t.kind else { return None };
    if args.len() != 2 {
        return None;
    }
    let self_var = primed.then_some(pv);
    match op {
        B::Eq if variable(&args[0], primed) == Some(pv) => {
            extract_flat_tuple_set_slots_opt(&args[1], self_var, domains, locals, tuple_locals)
        }
        B::Eq if variable(&args[1], primed) == Some(pv) => {
            extract_flat_tuple_set_slots_opt(&args[0], self_var, domains, locals, tuple_locals)
        }
        B::SubsetEq if variable(&args[0], primed) == Some(pv) => {
            extract_flat_tuple_set_slots_opt(&args[1], self_var, domains, locals, tuple_locals)
        }
        B::In if variable(&args[0], primed) == Some(pv) => match &*unwrap_tlc_eval(&args[1]).kind {
            ExprKind::Builtin { op: B::Subset, args: sargs } if sargs.len() == 1 => {
                extract_flat_tuple_set_slots_opt(&sargs[0], self_var, domains, locals, tuple_locals)
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn bind_branch_bounds(bounds: &[Bound], domains: &Domains, locals: &mut Locals) {
    for b in bounds {
        match &b.vars {
            BoundVars::Many(ids) => {
                let elem = domains.element_domain(&b.set, locals, 0);
                for &id in ids {
                    locals.insert(id, elem.clone());
                }
            }
            BoundVars::Tuple(ids) => {
                let elem = domains.element_domain(&b.set, locals, 0);
                let inner = match elem {
                    Domain::Seq(e) => *e,
                    Domain::Bottom => Domain::Bottom,
                    _ => Domain::Top,
                };
                for &id in ids {
                    locals.insert(id, inner.clone());
                }
            }
        }
    }
}

pub(super) fn branch_locals(b: &Branch, domains: &Domains) -> Locals {
    let mut locals = Locals::new();
    bind_branch_bounds(&b.bounds, domains, &mut locals);
    locals
}

/// Parsed buffer set reference `R`, `R'`, `R[ix]`, or `R'[ix]` plus optional
/// nested `SetFilter` predicates.
pub(super) struct BufSetRef<'a> {
    pub(super) primed: bool,
    pub(super) idx: Option<&'a Expr>,
    /// Filter layers from outermost to innermost: `(bound_vars, pred)`.
    pub(super) filters: Vec<(&'a BoundVars, &'a Expr)>,
}

/// Match a (possibly nested `SetFilter`-wrapped) reference to buffer `buf_var`
/// with shape `buf_shape`, honoring `allow_prime`.
pub(super) fn match_buf_set_ref<'a>(buf_var: VarId, buf_shape: &BufShape, e: &'a Expr, allow_prime: bool) -> Option<BufSetRef<'a>> {
    let mut cur = unwrap_tlc_eval(e);
    let mut filters = Vec::new();
    while let ExprKind::SetFilter { bound, pred } = &*cur.kind {
        filters.push((&bound.vars, pred));
        cur = unwrap_tlc_eval(&bound.set);
    }
    match buf_shape {
        BufShape::Scalar => {
            if variable(cur, false) == Some(buf_var) {
                Some(BufSetRef { primed: false, idx: None, filters })
            } else if allow_prime && variable(cur, true) == Some(buf_var) {
                Some(BufSetRef { primed: true, idx: None, filters })
            } else {
                None
            }
        }
        BufShape::Indexed { .. } => {
            let ExprKind::FnApp { func, args } = &*cur.kind else { return None };
            if args.len() != 1 {
                return None;
            }
            let f = unwrap_tlc_eval(func);
            if variable(f, false) == Some(buf_var) {
                Some(BufSetRef { primed: false, idx: Some(&args[0]), filters })
            } else if allow_prime && variable(f, true) == Some(buf_var) {
                Some(BufSetRef { primed: true, idx: Some(&args[0]), filters })
            } else {
                None
            }
        }
    }
}

/// Recognize a whole-element field or tuple-slot projection (`m.field` or `m[i]`)
/// on a local binder `m`, returning `(local_id, field_index)`.
///
/// Tuple selectors resolve via `Domains::atom_value` when `domains` is `Some`
/// (supporting constant expressions such as `CONST` slots), or restrict to a
/// literal integer `ExprKind::Num` when `domains` is `None`.
pub(super) fn match_elem_field_access(e: &Expr, elem_shape: &ElemShape, domains: Option<&Domains>) -> Option<(LocalId, usize)> {
    match &*unwrap_tlc_eval(e).kind {
        ExprKind::Field { record, field } => {
            let ExprKind::Local(l) = &*unwrap_tlc_eval(record).kind else { return None };
            let fi = elem_shape.field_index_for_record(field)?;
            Some((*l, fi))
        }
        ExprKind::FnApp { func, args } if args.len() == 1 => {
            let ExprKind::Local(l) = &*unwrap_tlc_eval(func).kind else { return None };
            let n = match domains {
                Some(d) => match d.atom_value(&args[0])? {
                    Atom::Num(n) => n,
                    _ => return None,
                },
                None => match &*unwrap_tlc_eval(&args[0]).kind {
                    ExprKind::Num(n) => *n,
                    _ => return None,
                },
            };
            let fi = elem_shape.field_index_for_tuple(usize::try_from(n).ok()?)?;
            Some((*l, fi))
        }
        _ => None,
    }
}
